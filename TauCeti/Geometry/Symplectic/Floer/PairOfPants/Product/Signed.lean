/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.AsymptoticMap.Orientation
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Product.Basic
public import TauCeti.LinearAlgebra.Determinant.Sign
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.Algebra.BigOperators.Ring.Int
import TauCeti.Analysis.SpecialFunctions.Exp.Limits
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Orbit
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Regularity
import TauCeti.Topology.UniformSpace.UniformConvergence.Rate

/-!
# Counting Floer pairs of pants with signs

The mod-two pair-of-pants product (`TauCeti.SymplecticForm.pairOfPantsProduct`) counts the solutions
of the Floer equation on the pair of pants `S = ℂ ∖ {0, 1}` with values in a set `B` and ends at
given one-periodic orbits. This file lifts the count to the integers. The datum needed is, for every
choice `x` of orbits at the three ends, a continuous orientation `o x` of the linearized Floer
operators along the maps of the pair of pants asymptotic to `x`
(`TauCeti.SymplecticForm.PairOfPantsOrientations`). When the linearized operator `D_u` of a solution
`u` is bijective, its determinant line has a preferred orientation, and the sign of `u` is `1` if
`o x` agrees with it at `u` and `-1` if not (`Module.Ray.detLineSign`). The entry of the integral
matrix `TauCeti.SymplecticForm.signedPairOfPantsMatrix` at `(z, (x, y))` is the sum of the signs of
the solutions with inputs `x`, `y` and output `z`, if `deg x + deg y = deg z + n`, for `2n` the
dimension, and zero otherwise.

**Standing assumptions.** The count, the matrix and the product are defined for any data on a
symplectic vector space. The results below assume that the perturbation `K` and the almost complex
structures `J(z, x)` are smooth on `S` and cylindrical on the ends: far out on the end `q`, `K` is
`H_q(t) dt` for a Hamiltonian `H_q` of period one in `t`, and `J(z, x)` depends only on `t` and `x`.
Except for the comparison of two choices of orientations, they also assume that the symplectic
vector space is a complex inner product space with `ω = Im ⟪·, ·⟫`, that `J` is compatible with `ω`,
that the one-periodic orbits of the `H_q` in `B` are nondegenerate, and that the suspended
Hamiltonian vector fields `(t, x) ↦ (1, X_{H_q(t)}(x))` are globally Lipschitz, so that the
evolutions of the `H_q` are defined for all times. This excludes, for example, Hamiltonians of
superquadratic growth. All results about the solutions themselves, that is the finiteness of the
sums, the identification of solutions with asymptotic maps and the reductions modulo two, assume
moreover that `B` is compact.

**Regular data.** The pairs of pants are *regular* if the linearized operator of every finite-energy
Floer pair of pants in `B` is surjective (the hypothesis `hreg`), and the ends are *regular* if that
of every nonstationary connecting trajectory in `B` for `(H_q, J_q)` is surjective, at every end `q`
(the hypothesis `hregC`). Finiteness needs both, and the reductions modulo two need only the former.

* Orientations exist under these assumptions, without compactness of `B` or regularity
  (`TauCeti.SymplecticForm.nonempty_pairOfPantsOrientations`).
* For `K` and `J` smooth on `S` and cylindrical on the ends, two choices of orientations give the
  same entries up to sign
  (`TauCeti.SymplecticForm.signedPairOfPantsMatrix_apply_eq_or_eq_neg`), and changing them by signs
  `σ x * τ y * υ z` multiplies the matrix by diagonal matrices of signs
  (`TauCeti.SymplecticForm.signedPairOfPantsMatrix_eq_diagonal_mul_mul_diagonal`).
* If the pairs of pants and the ends are regular, the solutions counted are finite in number
  (`TauCeti.SymplecticForm.finite_setOfPred_coe_mem_floerPairsOfPantsWithEnds`).
* If the pairs of pants are regular, each solution counted has sign `1` or `-1`, so the integral
  matrix and the integral product reduce modulo two to the mod-two ones
  (`TauCeti.SymplecticForm.signedPairOfPantsMatrix_map_castRingHom`,
  `TauCeti.SymplecticForm.intCast_signedPairOfPantsProduct_apply`).

For an arbitrary choice of orientations the integral product need not satisfy a signed Leibniz rule.
That needs the orientations to be compatible with the gluing of cylinders to the ends, which is not
assumed here.

## References

* A. Floer and H. Hofer, *Coherent orientations for periodic orbit problems in symplectic
  geometry*, Math. Z. 212 (1993), 13–38.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the pair-of-pants product with integral coefficients.
* A. Abbondandolo and M. Schwarz, *Floer homology of cotangent bundles and the loop product*,
  Geom. Topol. 14 (2010), 1569–1722.

## Provenance

The signed count, its integral matrix, their dependence on the orientations and the reduction modulo
two are adapted from the signed count of connecting trajectories in
`TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.SignedCount`.
-/

public section

noncomputable section

open Filter Function Matrix MeasureTheory Set Topology TauCeti.ThricePuncturedSphere
open TauCeti.ThricePuncturedSphere.Puncture TauCeti.Floer
open scoped NNReal Manifold

namespace TauCeti.SymplecticForm

section Defs

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {K : ℂ → V → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → V → ℝ}
  {J : ℝ × ℝ → V → AlmostComplexStructure V} {B : Set V}

variable (ω K H J B) in
/-- A choice of **orientations for the pair of pants**: for every choice `x` of one-periodic orbits
in `B` at the three ends, a continuous orientation of the linearized Floer operators along the maps
of the pair of pants asymptotic to `x`. In the positive end chart of the end `r` the orbit `x_r` is
read as `t ↦ x_r(±t)`, with the sign of the end. -/
abbrev PairOfPantsOrientations : Type _ :=
  ∀ x : ∀ r, ω.periodicOrbitsIn (H r) B,
    PairOfPantsAsymptoticMap.FloerOrientation ω K J fun r t ↦ (x r).val (r.endSign * t)

/-- **The signed number of Floer pairs of pants** in `B` with ends `x`, for a continuous orientation
`o` of the linearized Floer operators along the maps asymptotic to `x`: the sum of the signs
`Module.Ray.detLineSign` of `o` at the solutions. A solution whose linearized operator is
not bijective has sign zero. The sum is a `finsum`, which is zero if infinitely many solutions have
a nonzero sign; if the pairs of pants and the ends are regular and the solutions have index zero,
there are finitely many solutions
(`TauCeti.SymplecticForm.finite_setOfPred_coe_mem_floerPairsOfPantsWithEnds`). -/
def signedPairOfPantsCount (x : ∀ r, ω.periodicOrbitsIn (H r) B)
    (o : PairOfPantsAsymptoticMap.FloerOrientation ω K J
      fun r t ↦ (x r).val (r.endSign * t)) : ℤ :=
  ∑ᶠ u : {u : PairOfPantsAsymptoticMap fun r t ↦ (x r).val (r.endSign * t) //
    ⇑u ∈ ω.floerPairsOfPantsWithEnds K J positiveEndChart x}, ((o u.val).detLineSign : ℤ)

/-- The signed number of Floer pairs of pants is the sum of the signs of the solutions. -/
theorem signedPairOfPantsCount_def (x : ∀ r, ω.periodicOrbitsIn (H r) B)
    (o : PairOfPantsAsymptoticMap.FloerOrientation ω K J
      fun r t ↦ (x r).val (r.endSign * t)) :
    ω.signedPairOfPantsCount x o =
      ∑ᶠ u : {u : PairOfPantsAsymptoticMap fun r t ↦ (x r).val (r.endSign * t) //
        ⇑u ∈ ω.floerPairsOfPantsWithEnds K J positiveEndChart x}, ((o u.val).detLineSign : ℤ) :=
  (rfl)

/-- The opposite orientation gives the opposite signed number. -/
@[simp]
theorem signedPairOfPantsCount_neg (x : ∀ r, ω.periodicOrbitsIn (H r) B)
    (o : PairOfPantsAsymptoticMap.FloerOrientation ω K J
      fun r t ↦ (x r).val (r.endSign * t)) :
    ω.signedPairOfPantsCount x (-o) = -ω.signedPairOfPantsCount x o := by
  simp only [signedPairOfPantsCount_def, DetLineFamilyOrientation.neg_apply,
    Module.Ray.detLineSign_neg, SignType.coe_neg, finsum_neg_distrib]

/-- If the signed number of Floer pairs of pants with given ends is not zero, there is one. -/
theorem nonempty_floerPairsOfPantsWithEnds_of_signedPairOfPantsCount_ne_zero
    {x : ∀ r, ω.periodicOrbitsIn (H r) B}
    {o : PairOfPantsAsymptoticMap.FloerOrientation ω K J fun r t ↦ (x r).val (r.endSign * t)}
    (h : ω.signedPairOfPantsCount x o ≠ 0) :
    (ω.floerPairsOfPantsWithEnds K J positiveEndChart x).Nonempty := by
  obtain ⟨u, -⟩ := exists_ne_zero_of_finsum_ne_zero h
  exact ⟨u.val, u.property⟩

/-- **The matrix of the integral pair-of-pants product**, for a choice of orientations `o`. The
entry at `(z, (x, y))` is the signed number of Floer pairs of pants in `B` with inputs `x` and `y`
and output `z`, the ends being read in the positive end charts, if `deg x + deg y = deg z + n`, for
`2n` the dimension of `V`, and zero otherwise. Solutions which leave `B` are not counted. As for the
mod-two matrix `TauCeti.SymplecticForm.pairOfPantsMatrix`, the counts are meant for regular data
which satisfy an a priori bound. -/
def signedPairOfPantsMatrix (hH : ∀ r, ContDiff ℝ 2 (uncurry (H r)))
    (o : ω.PairOfPantsOrientations K H J B) :
    Matrix (ω.periodicOrbitsIn (H inf) B)
      (ω.periodicOrbitsIn (H zero) B × ω.periodicOrbitsIn (H one) B) ℤ :=
  Matrix.of fun z p ↦ if floerDegree (hH zero) p.1 + floerDegree (hH one) p.2 =
      floerDegree (hH inf) z + (Module.finrank ℝ V / 2 : ℕ) then
    ω.signedPairOfPantsCount _ (o (Puncture.rec p.1 p.2 z)) else 0

variable {hH : ∀ r, ContDiff ℝ 2 (uncurry (H r))} {o o' : ω.PairOfPantsOrientations K H J B}
  {x : ω.periodicOrbitsIn (H zero) B} {y : ω.periodicOrbitsIn (H one) B}
  {z : ω.periodicOrbitsIn (H inf) B}

/-- The entry of the integral product matrix at `(z, (x, y))`, for orbits of any degrees. -/
theorem signedPairOfPantsMatrix_apply
    {p : ω.periodicOrbitsIn (H zero) B × ω.periodicOrbitsIn (H one) B} :
    ω.signedPairOfPantsMatrix hH o z p =
      if floerDegree (hH zero) p.1 + floerDegree (hH one) p.2 =
        floerDegree (hH inf) z + (Module.finrank ℝ V / 2 : ℕ) then
      ω.signedPairOfPantsCount _ (o (Puncture.rec p.1 p.2 z)) else 0 :=
  (rfl)

/-- If the degrees satisfy `deg x + deg y = deg z + n`, the entry of the integral product matrix is
the signed number of Floer pairs of pants. -/
theorem signedPairOfPantsMatrix_apply_of_floerDegree_eq
    (h : floerDegree (hH zero) x + floerDegree (hH one) y =
      floerDegree (hH inf) z + (Module.finrank ℝ V / 2 : ℕ)) :
    ω.signedPairOfPantsMatrix hH o z (x, y) =
      ω.signedPairOfPantsCount _ (o (Puncture.rec x y z)) := by
  rw [signedPairOfPantsMatrix_apply, ite_eq_left h]

/-- The entry of the integral product matrix vanishes unless `deg x + deg y = deg z + n`. -/
theorem signedPairOfPantsMatrix_apply_of_floerDegree_ne
    (h : floerDegree (hH zero) x + floerDegree (hH one) y ≠
      floerDegree (hH inf) z + (Module.finrank ℝ V / 2 : ℕ)) :
    ω.signedPairOfPantsMatrix hH o z (x, y) = 0 := by
  rw [signedPairOfPantsMatrix_apply, ite_eq_right h]

/-- **The integral product has degree `-n`**: if the entry of the product matrix at `(z, (x, y))` is
nonzero, then `deg x + deg y = deg z + n`. -/
theorem floerDegree_add_floerDegree_eq_of_signedPairOfPantsMatrix_ne_zero
    (h : ω.signedPairOfPantsMatrix hH o z (x, y) ≠ 0) :
    floerDegree (hH zero) x + floerDegree (hH one) y =
      floerDegree (hH inf) z + (Module.finrank ℝ V / 2 : ℕ) :=
  not_imp_comm.1 signedPairOfPantsMatrix_apply_of_floerDegree_ne h

/-- A nonzero entry of the integral product matrix at `(z, (x, y))` gives a Floer pair of pants with
inputs `x` and `y` and output `z`. -/
theorem nonempty_floerPairsOfPantsWithEnds_of_signedPairOfPantsMatrix_ne_zero
    (h : ω.signedPairOfPantsMatrix hH o z (x, y) ≠ 0) :
    (ω.floerPairsOfPantsWithEnds K J positiveEndChart
      (Puncture.rec x y z : ∀ r, ω.periodicOrbitsIn (H r) B)).Nonempty := by
  rw [signedPairOfPantsMatrix_apply_of_floerDegree_eq
    (floerDegree_add_floerDegree_eq_of_signedPairOfPantsMatrix_ne_zero h)] at h
  exact nonempty_floerPairsOfPantsWithEnds_of_signedPairOfPantsCount_ne_zero h

/-! ### The dependence on the orientations -/

/-- Replacing the orientation for the ends `x`, `y` and `z` by its opposite negates the entry of the
integral product matrix at `(z, (x, y))`. -/
theorem signedPairOfPantsMatrix_apply_of_eq_neg
    (ho : o' (Puncture.rec x y z) = -o (Puncture.rec x y z)) :
    ω.signedPairOfPantsMatrix hH o' z (x, y) = -ω.signedPairOfPantsMatrix hH o z (x, y) := by
  rw [signedPairOfPantsMatrix_apply, signedPairOfPantsMatrix_apply, ho, signedPairOfPantsCount_neg]
  split_ifs <;> simp

/-- **A sign change `σ x * τ y * υ z` of the orientations** multiplies the integral product matrix
by diagonal matrices. Let `σ`, `τ` and `υ` be choices of a sign for every orbit in `B` of the two
input Hamiltonians and of the output Hamiltonian. Reversing the orientation for the ends `x`, `y`
and `z` when `σ x * τ y * υ z = -1` multiplies the matrix on the left by the diagonal matrix of `υ`,
and on the right by that of `(x, y) ↦ σ x * τ y`. These are the matrices which change the signs of
the basis vectors in the chain groups. -/
theorem signedPairOfPantsMatrix_eq_diagonal_mul_mul_diagonal
    [Fintype (ω.periodicOrbitsIn (H zero) B)] [DecidableEq (ω.periodicOrbitsIn (H zero) B)]
    [Fintype (ω.periodicOrbitsIn (H one) B)] [DecidableEq (ω.periodicOrbitsIn (H one) B)]
    [Fintype (ω.periodicOrbitsIn (H inf) B)] [DecidableEq (ω.periodicOrbitsIn (H inf) B)]
    (σ : ω.periodicOrbitsIn (H zero) B → ℤˣ) (τ : ω.periodicOrbitsIn (H one) B → ℤˣ)
    (υ : ω.periodicOrbitsIn (H inf) B → ℤˣ)
    (ho : ∀ x, o' x = if σ (x zero) * τ (x one) * υ (x inf) = 1 then o x else -o x) :
    ω.signedPairOfPantsMatrix hH o' = diagonal (fun z ↦ (υ z : ℤ)) *
      ω.signedPairOfPantsMatrix hH o * diagonal fun p ↦ (pairSigns σ τ p : ℤ) := by
  ext z ⟨x, y⟩
  rw [mul_diagonal, diagonal_mul, pairSigns_apply]
  have ho' := ho (Puncture.rec x y z)
  have hmul : (υ z : ℤ) * ω.signedPairOfPantsMatrix hH o z (x, y) * (σ x * τ y : ℤˣ) =
      (σ x * τ y * υ z : ℤˣ) * ω.signedPairOfPantsMatrix hH o z (x, y) := by
    push_cast
    ring
  rw [hmul]
  split_ifs at ho' with h
  · rw [h, Units.val_one, one_mul, signedPairOfPantsMatrix_apply, signedPairOfPantsMatrix_apply,
      ho']
  · rw [(Int.units_eq_one_or _).resolve_left h, signedPairOfPantsMatrix_apply_of_eq_neg ho',
      Units.val_neg, Units.val_one, neg_one_mul]

/-- **The entries do not depend on the orientations, up to sign.** If the perturbation `K` and the
structures `J` are smooth on `S` and cylindrical on the ends, the entries at `(z, (x, y))` of the
integral product matrices of two choices of orientations are equal or opposite. -/
theorem signedPairOfPantsMatrix_apply_eq_or_eq_neg {T₀ : ℝ}
    {Je : Puncture → ℝ → V → AlmostComplexStructure V}
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hHp : ∀ q, Periodic (H q) 1)
    (hJeq : ∀ r, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart r ζ) = Je r (r.endSign * ζ.2))
    (hKs : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (thricePuncturedSphereReal ×ˢ univ))
    (hKt : ContDiffOn ℝ (⊤ : ℕ∞)
      (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I)
      (thricePuncturedSphereReal ×ˢ univ))
    (hJ : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    (o o' : ω.PairOfPantsOrientations K H J B) (x : ω.periodicOrbitsIn (H zero) B)
    (y : ω.periodicOrbitsIn (H one) B) (z : ω.periodicOrbitsIn (H inf) B) :
    ω.signedPairOfPantsMatrix hH o' z (x, y) = ω.signedPairOfPantsMatrix hH o z (x, y) ∨
      ω.signedPairOfPantsMatrix hH o' z (x, y) =
        -ω.signedPairOfPantsMatrix hH o z (x, y) := by
  refine (PairOfPantsAsymptoticMap.FloerOrientation.eq_or_eq_neg hKH hHp
    (Je := fun r t ↦ Je r (r.endSign * t)) hJeq hKs hKt hJ (o' (Puncture.rec x y z))
      (o (Puncture.rec x y z))).imp (fun ho ↦ ?_) signedPairOfPantsMatrix_apply_of_eq_neg
  rw [signedPairOfPantsMatrix_apply, signedPairOfPantsMatrix_apply, ho]

/-! ### The product on chains -/

section Product

variable [Fintype (ω.periodicOrbitsIn (H zero) B)] [Fintype (ω.periodicOrbitsIn (H one) B)]

variable (hH o) in
/-- **The integral pair-of-pants product**, for a choice of orientations `o`: the bilinear map which
takes integral chains `a` and `b` on the one-periodic orbits in `B` of the input Hamiltonians `H_0`
and `H_1` to an integral chain on those of the output Hamiltonian `H_∞`. Its coefficients are the
entries of `TauCeti.SymplecticForm.signedPairOfPantsMatrix`. -/
def signedPairOfPantsProduct : (ω.periodicOrbitsIn (H zero) B → ℤ) →ₗ[ℤ]
    (ω.periodicOrbitsIn (H one) B → ℤ) →ₗ[ℤ] ω.periodicOrbitsIn (H inf) B → ℤ :=
  (ω.signedPairOfPantsMatrix hH o).mulVecLin₂

variable (hH o) in
/-- The integral product is the bilinear map with the integral product matrix. -/
theorem signedPairOfPantsProduct_def :
    ω.signedPairOfPantsProduct hH o = (ω.signedPairOfPantsMatrix hH o).mulVecLin₂ :=
  (rfl)

/-- The integral product of two chains is the product matrix applied to their tensor product. -/
theorem signedPairOfPantsProduct_apply {a : ω.periodicOrbitsIn (H zero) B → ℤ}
    {b : ω.periodicOrbitsIn (H one) B → ℤ} :
    ω.signedPairOfPantsProduct hH o a b =
      ω.signedPairOfPantsMatrix hH o *ᵥ fun p ↦ a p.1 * b p.2 := by
  rw [signedPairOfPantsProduct_def, mulVecLin₂_apply]

/-- The coefficient of `z` in the integral product of the orbits `x` and `y`. -/
@[simp]
theorem signedPairOfPantsProduct_single_single [DecidableEq (ω.periodicOrbitsIn (H zero) B)]
    [DecidableEq (ω.periodicOrbitsIn (H one) B)] :
    ω.signedPairOfPantsProduct hH o (Pi.single x 1) (Pi.single y 1) z =
      ω.signedPairOfPantsMatrix hH o z (x, y) := by
  rw [signedPairOfPantsProduct_def, mulVecLin₂_single_one_single_one]

end Product

end Defs

/-! ### Solutions as asymptotic maps -/

section Solutions

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {K : ℂ → V → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → V → ℝ}
  {J : ℝ × ℝ → V → AlmostComplexStructure V} {B : Set V}

variable {T₀ : ℝ} {Je : Puncture → ℝ → V → AlmostComplexStructure V} {L : Puncture → ℝ≥0}

/-- **Floer pairs of pants are asymptotic maps.** Let `K` and `J` be smooth on `S` and cylindrical
on the ends, with end structures tamed by `ω` over a compact set `B`. Suppose that the suspended
Hamiltonian vector fields of the end Hamiltonians are globally Lipschitz and that their one-periodic
orbits in `B` are nondegenerate. Then a Floer pair of pants in `B` with ends `x` agrees on `S` with
a map of the space `TauCeti.Floer.PairOfPantsAsymptoticMap` over the loops `x`: its first
derivatives converge uniformly along the ends, by exponential decay. -/
theorem exists_eqOn_of_mem_floerPairsOfPantsWithEnds
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hHp : ∀ q, Periodic (H q) 1) (hB : IsCompact B)
    (hJet : ∀ r t, ∀ x ∈ B, ω.Tames (Je r t x))
    (hJeq : ∀ r, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart r ζ) = Je r (r.endSign * ζ.2))
    (hL : ∀ q, LipschitzWith (L q) (ω.timeDependentHamiltonianSuspension (H q)))
    (hnd : ∀ q, ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H q t) (y t)) t) → (∀ t, y t ∈ B) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow (H q) (hL q) 0 1) (y 0))
    (hKs : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (thricePuncturedSphereReal ×ˢ univ))
    (hKt : ContDiffOn ℝ (⊤ : ℕ∞)
      (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I)
      (thricePuncturedSphereReal ×ˢ univ))
    (hJ : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    {x : ∀ r, ω.periodicOrbitsIn (H r) B} {u : ℝ × ℝ → V}
    (hu : u ∈ ω.floerPairsOfPantsWithEnds K J positiveEndChart x) :
    ∃ w : PairOfPantsAsymptoticMap fun r t ↦ (x r).val (r.endSign * t),
      EqOn w u thricePuncturedSphereReal := by
  have hle {n : ℕ} : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  have hHs (q : Puncture) : ContDiff ℝ 2 (uncurry (H q)) :=
    contDiff_uncurry_of_forall_eq_smul_endAngularForm (hKH q) (hHp q)
      (hKs.of_le (hle (n := 2))) (hKt.of_le (hle (n := 2)))
  obtain ⟨⟨E, hE⟩, hux⟩ := mem_floerPairsOfPantsWithEnds_positiveEndChart.1 hu
  have hS (r : Puncture) {ζ : ℝ × ℝ} (hζ : 0 < ζ.1) :
      positiveEndChart r ζ ∈ thricePuncturedSphereReal :=
    positiveEndChart_mem_thricePuncturedSphereReal hζ
  have heq : EqOn (thricePuncturedSphereReal.indicator u) u thricePuncturedSphereReal :=
    eqOn_indicator
  obtain ⟨κ, hκ, C, hC⟩ :=
    exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_exp_of_mem_floerPairsOfPants
      hKH hHp hB (Je := fun r t ↦ Je r (r.endSign * t)) (fun r t ↦ hJet r _) hJeq
      (fun r ↦ lipschitzWith_timeDependentHamiltonianSuspension_positiveEndHamiltonian (hL r))
      (fun r _ ↦
        isNondegenerateFixedPt_timeDependentHamiltonianFlow_positiveEndHamiltonian_of_forall_mem
          (hHs r) (hHp r) (hL r) _ (hnd r)) hKs hKt hJ hE hux
  refine ⟨⟨thricePuncturedSphereReal.indicator u,
    (contDiffOn_one_of_mem_floerPairsOfPants hE).congr heq, fun z hz ↦ indicator_of_notMem hz u,
    fun r ↦ tendstoUniformlyOn_univ.1 ((tendstoUniformlyOn_univ.2 (hux r)).congr ?_),
    fun r ↦ ?_⟩, heq⟩
  · filter_upwards [eventually_gt_atTop 0] with s hs t _
    exact (heq (hS r hs)).symm
  · refine tendstoUniformly_of_eventually_norm_sub_le
      (Real.tendsto_const_mul_exp_neg_mul_atTop C hκ) ?_
    filter_upwards [hC, eventually_gt_atTop 0] with s hs hs₀ t
    have hev : thricePuncturedSphereReal.indicator u ∘ positiveEndChart r =ᶠ[𝓝 (s, t)]
        u ∘ positiveEndChart r := by
      filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hs₀] with ζ hζ
      exact heq (hS r hζ)
    rw [hev.fderiv_eq, (hasDerivAt_comp_endSign_mul_positiveEndHamiltonian (H := H)
      (periodicOrbitsIn.hasDerivAt (x r)) t).deriv]
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans (hs r t)

end Solutions

section Regular

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {ω : SymplecticForm F} {K : ℂ → F → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → F → ℝ} {T₀ : ℝ}
  {J : ℝ × ℝ → F → AlmostComplexStructure F} {Je : Puncture → ℝ → F → AlmostComplexStructure F}
  {B : Set F} {L : Puncture → ℝ≥0}
  (hω : ∀ v w, ω v w = (inner ℂ v w).im)
  (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
    K w x = H q (q.endCoord w).im x • q.endAngularForm w)
  (hH : ∀ q, Periodic (H q) 1) (hB : IsCompact B)
  (hJeq : ∀ r, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart r ζ) = Je r (r.endSign * ζ.2))
  (hL : ∀ q, LipschitzWith (L q) (ω.timeDependentHamiltonianSuspension (H q)))
  (hnd : ∀ q, ∀ y : ℝ → F, Periodic y 1 →
    (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H q t) (y t)) t) → (∀ t, y t ∈ B) →
    IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow (H q) (hL q) 0 1) (y 0))
  (hKs : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
    (thricePuncturedSphereReal ×ˢ univ))
  (hKt : ContDiffOn ℝ (⊤ : ℕ∞)
    (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I)
    (thricePuncturedSphereReal ×ˢ univ))
  (hJ : ContDiffOn ℝ (⊤ : ℕ∞)
    (fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (thricePuncturedSphereReal ×ˢ univ))
  (hJc : ∀ z ∈ thricePuncturedSphereReal, ∀ x, ω.Compatible (J z x))
  {hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q))}

include hω hKH hH hJeq hnd hKs hKt hJ hJc

/-- **Orientations exist.** Under the standing assumptions of this file, in particular for `J`
compatible with `ω = Im ⟪·, ·⟫`, globally Lipschitz suspended Hamiltonian vector fields of the end
Hamiltonians `H_q` and nondegenerate one-periodic orbits of the `H_q` in `B`, the linearized Floer
operators along the maps of the pair of pants asymptotic to `x` have a continuous orientation, for
every choice `x` of orbits in `B` at the ends. The set `B` need not be compact. -/
theorem nonempty_pairOfPantsOrientations : Nonempty (ω.PairOfPantsOrientations K H J B) := by
  have hle {n : ℕ} : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  have hHs (q : Puncture) : ContDiff ℝ 2 (uncurry (H q)) :=
    contDiff_uncurry_of_forall_eq_smul_endAngularForm (hKH q) (hH q)
      (hKs.of_le (hle (n := 2))) (hKt.of_le (hle (n := 2)))
  exact ⟨fun x ↦ (PairOfPantsAsymptoticMap.FloerOrientation.nonempty hω hKH hH
    (Je := fun r t ↦ Je r (r.endSign * t)) hJeq hKs hKt hJ hJc
    (fun r ↦ lipschitzWith_timeDependentHamiltonianSuspension_positiveEndHamiltonian (hL r))
    (fun r ↦ hasDerivAt_comp_endSign_mul_positiveEndHamiltonian (periodicOrbitsIn.hasDerivAt (x r)))
    (fun r ↦
      isNondegenerateFixedPt_timeDependentHamiltonianFlow_positiveEndHamiltonian_of_forall_mem
      (hHs r) (hH r) (hL r) _ (hnd r)
      (periodic_comp_endSign_mul (periodicOrbitsIn.periodic (x r)))
      (hasDerivAt_comp_endSign_mul_positiveEndHamiltonian (periodicOrbitsIn.hasDerivAt (x r)))
      fun _ ↦ periodicOrbitsIn.apply_mem (x r) _)).some⟩

include hB

omit hω in
/-- The Floer pairs of pants with given ends correspond to their restrictions to `S`. -/
private theorem bijective_domRestrict (x : ∀ r, ω.periodicOrbitsIn (H r) B) :
    Bijective fun u : {u : PairOfPantsAsymptoticMap fun r t ↦ (x r).val (r.endSign * t) //
        ⇑u ∈ ω.floerPairsOfPantsWithEnds K J positiveEndChart x} ↦
      (⟨thricePuncturedSphereReal.domRestrict u.val, mem_image_of_mem _ u.property⟩ :
        thricePuncturedSphereReal.domRestrict ''
          ω.floerPairsOfPantsWithEnds K J positiveEndChart x) := by
  refine ⟨fun u v h ↦ Subtype.ext (PairOfPantsAsymptoticMap.ext
    (domRestrict_eq_domRestrict_iff.1 (congrArg Subtype.val h))), ?_⟩
  rintro ⟨_, v, hv, rfl⟩
  let : InnerProductSpace ℝ F := InnerProductSpace.complexToReal
  have hend (r : Puncture) := contDiff_and_periodic_and_compatible_endData hKH hH hJeq hKs hKt hJ
    hJc r
  obtain ⟨w, hw⟩ := exists_eqOn_of_mem_floerPairsOfPantsWithEnds hKH hH hB
    (fun r t x _ ↦ ((hend r).2.2.2 t x).tames) hJeq hL hnd hKs hKt hJ hv
  exact ⟨⟨w, (mem_floerPairsOfPantsWithEnds_congr hw).2 hv⟩,
    Subtype.ext (domRestrict_eq_domRestrict_iff.2 hw)⟩

variable (hreg : ∀ E b, ∀ u ∈ ω.floerPairsOfPants K J H B E b, Surjective
  (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
    (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
    (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
    (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u))

include hreg

/-- **The signed sums are finite.** Under the standing assumptions of this file, let `B` be compact,
and let the linearized operators of the finite-energy Floer pairs of pants in `B` (`hreg`) and those
of the nonstationary connecting trajectories in `B` at every end (`hregC`) be surjective. If
`deg x_0 + deg x_1 = deg x_∞ + dim_ℂ F`, there are finitely many solutions in the sum
`TauCeti.SymplecticForm.signedPairOfPantsCount`. -/
theorem finite_setOfPred_coe_mem_floerPairsOfPantsWithEnds
    (hregC : ∀ r y₀ y₁ v, ω.IsConnectingTrajectory (H r) (Je r) B y₀ y₁ v →
      (∃ s t, v (s, t) ≠ v (0, t)) → Surjective (ω.floerSobolevOperator 2
        (fun w y ↦ (Je r w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun w ↦ H r w.2) v))
    {x : ∀ r, ω.periodicOrbitsIn (H r) B}
    (hdeg : floerDegree (hHs zero) (x zero) + floerDegree (hHs one) (x one) =
      floerDegree (hHs inf) (x inf) + Module.finrank ℂ F) :
    {u : PairOfPantsAsymptoticMap fun r t ↦ (x r).val (r.endSign * t) |
      ⇑u ∈ ω.floerPairsOfPantsWithEnds K J positiveEndChart x}.Finite :=
  have := (finite_image_domRestrict_floerPairsOfPantsWithEnds hω hKH hH hB hJeq hL hnd hKs hKt hJ
    hJc hreg hregC hdeg).to_subtype
  finite_coe_iff.1 <| Finite.of_injective _
    (bijective_domRestrict hKH hH hB hJeq hL hnd hKs hKt hJ hJc x).injective

/-- **The signed number of pairs of pants reduces modulo two to their number**, for every
orientation, if `deg x_0 + deg x_1 = deg x_∞ + dim_ℂ F`. Besides the standing assumptions of this
file, this needs `B` to be compact and the linearized operators of the finite-energy Floer pairs of
pants in `B` to be surjective (`hreg`), but no regularity of the connecting trajectories at the
ends. -/
theorem intCast_signedPairOfPantsCount
    {x : ω.periodicOrbitsIn (H zero) B} {y : ω.periodicOrbitsIn (H one) B}
    {z : ω.periodicOrbitsIn (H inf) B}
    (hdeg : floerDegree (hHs zero) x + floerDegree (hHs one) y =
      floerDegree (hHs inf) z + Module.finrank ℂ F)
    (o : PairOfPantsAsymptoticMap.FloerOrientation ω K J fun r t ↦
      ((Puncture.rec x y z : ∀ r, ω.periodicOrbitsIn (H r) B) r).val (r.endSign * t)) :
    (ω.signedPairOfPantsCount _ o : ZMod 2) = ω.pairOfPantsCount K J positiveEndChart x y z := by
  -- Every solution has a nonzero sign, since its linearized operator is bijective.
  have hsign (u : {u : PairOfPantsAsymptoticMap fun r t ↦
      ((Puncture.rec x y z : ∀ r, ω.periodicOrbitsIn (H r) B) r).val (r.endSign * t) //
        ⇑u ∈ ω.floerPairsOfPantsWithEnds K J positiveEndChart (Puncture.rec x y z)}) :
      ∃ s : ℤˣ, ((o u.val).detLineSign : ℤ) = s := by
    obtain ⟨E, hE⟩ := (mem_floerPairsOfPantsWithEnds_positiveEndChart.1 u.property).1
    have h0 : (o u.val).detLineSign ≠ 0 := fun h ↦ (Module.Ray.detLineSign_eq_zero_iff _).1 h
      (bijective_floerConformalSobolevOperator_of_mem_floerPairsOfPantsWithEnds (hHs := hHs) hω hKH
        hH hB hJeq hL hnd hKs hKt hJ hJc u.property (hreg E _ _ hE) hdeg)
    rcases SignType.trichotomy (o u.val).detLineSign with h | h | h
    · exact ⟨-1, by simp [h]⟩
    · exact absurd h h0
    · exact ⟨1, by simp [h]⟩
  choose s hs using hsign
  rw [signedPairOfPantsCount_def, finsum_congr hs, Int.cast_finsum_units_eq_natCard,
    pairOfPantsCount_def, ← Nat.card_coe_set_eq, Nat.card_congr (Equiv.ofBijective _
      (bijective_domRestrict hKH hH hB hJeq hL hnd hKs hKt hJ hJc (Puncture.rec x y z)))]

/-- **The integral product matrix reduces modulo two to the mod-two product matrix**, for every
choice of orientations, under the assumptions of
`TauCeti.SymplecticForm.intCast_signedPairOfPantsCount`: compact `B` and surjective linearized
operators of the pairs of pants (`hreg`). -/
theorem signedPairOfPantsMatrix_map_castRingHom (o : ω.PairOfPantsOrientations K H J B) :
    (ω.signedPairOfPantsMatrix hHs o).map (Int.castRingHom (ZMod 2)) =
      ω.pairOfPantsMatrix K J positiveEndChart hHs := by
  ext z ⟨x, y⟩
  rw [Matrix.map_apply, signedPairOfPantsMatrix_apply, pairOfPantsMatrix_apply]
  split_ifs with h
  · rw [finrank_real_of_complex, Nat.mul_div_cancel_left _ two_pos] at h
    exact intCast_signedPairOfPantsCount hω hKH hH hB hJeq hL hnd hKs hKt hJ hJc hreg h _
  · simp

/-- **The integral product reduces modulo two to the mod-two product**, for every choice of
orientations, under the assumptions of `TauCeti.SymplecticForm.intCast_signedPairOfPantsCount`:
compact `B` and surjective linearized operators of the pairs of pants (`hreg`). -/
theorem intCast_signedPairOfPantsProduct_apply [Fintype (ω.periodicOrbitsIn (H zero) B)]
    [Fintype (ω.periodicOrbitsIn (H one) B)] (o : ω.PairOfPantsOrientations K H J B)
    (a : ω.periodicOrbitsIn (H zero) B → ℤ) (b : ω.periodicOrbitsIn (H one) B → ℤ)
    (z : ω.periodicOrbitsIn (H inf) B) :
    (ω.signedPairOfPantsProduct hHs o a b z : ZMod 2) =
      ω.pairOfPantsProduct K J positiveEndChart B hHs (fun x ↦ a x) (fun y ↦ b y) z := by
  rw [signedPairOfPantsProduct_apply, pairOfPantsProduct_apply,
    ← signedPairOfPantsMatrix_map_castRingHom hω hKH hH hB hJeq hL hnd hKs hKt hJ hJc hreg o]
  refine ((Int.castRingHom (ZMod 2)).map_mulVec _ _ z).trans ?_
  congr 2
  ext p
  simp

end Regular

end TauCeti.SymplecticForm
