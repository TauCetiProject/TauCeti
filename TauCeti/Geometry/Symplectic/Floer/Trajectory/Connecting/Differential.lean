/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.OrbitDegree
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Realization
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.ModuliSpace
import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet.Connecting
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Finite

/-!
# The mod-two Floer differential in a symplectic vector space

Let `H` be a one-periodic Hamiltonian on a finite-dimensional complex inner product space `F`, with
the symplectic form `ω = Im ⟪·, ·⟫`, let `J` be a one-periodic family of compatible almost complex
structures, and let `K` be a compact set in which all one-periodic orbits of `H` are nondegenerate.
This file defines the matrix over `ZMod 2` whose rows and columns are the one-periodic orbits in `K`
and whose entries count the connecting trajectories in `K` between orbits of consecutive index,
modulo translation, and proves what the counts give without a gluing theorem. The data are called
*regular* below if the linearized operator of every nonstationary connecting trajectory in `K` is
surjective.

**The role of `K`.** Only trajectories with values in `K` are counted. For regular data, the matrix
is meant as the differential of a Floer complex when `K` satisfies an a priori bound: every
finite-energy Floer trajectory between orbits in `K` has all its values in `K`. For an arbitrary
compact set `K`, a one-dimensional family of trajectories may leave `K`, and then it has ends in `K`
which are not broken trajectories. So without the bound the numbers of once-broken trajectories
below need not be even, and the matrix need not square to zero. No result of this file assumes the
bound. The matrix squares to zero
(`TauCeti.SymplecticForm.floerMatrix_mul_self_eq_zero`) under a bound of a related form: the
trajectories in `K` between orbits in `K` lie in a compact set `K₀` of which `K` is a neighbourhood.

* **Generators.** `TauCeti.SymplecticForm.periodicOrbitsIn` is the set of one-periodic orbits in
  `K`. It is finite (`TauCeti.SymplecticForm.finite_periodicOrbitsIn`). The degree
  `TauCeti.SymplecticForm.floerDegree` of an orbit is its Conley–Zehnder index, an integer for a
  nondegenerate orbit (`TauCeti.SymplecticForm.intCast_floerDegree`).
* **Differential.** The entry of `TauCeti.SymplecticForm.floerMatrix` at `(x, y)` is the number
  modulo two of points of the moduli space `TauCeti.SymplecticForm.ConnectingModuliSpace` of
  trajectories from `x` to `y` if the degree of `y` is that of `x` plus one, and zero otherwise.
  For smooth regular data there are finitely many such trajectories modulo translation
  (`TauCeti.SymplecticForm.exists_finite_isConnectingTrajectory_of_orbitConleyZehnderIndex_eq`,
  and `TauCeti.SymplecticForm.finite_connectingModuliSpace_of_floerDegree_eq_add_one` in terms of
  the degree), so the entry is a true count. The entries depend only on the Hamiltonian
  vector fields, the almost complex structures on `K` and the loops of the orbits
  (`TauCeti.SymplecticForm.floerMatrix_congr`). So the matrix of `H + c(t)`, for a function `c` of
  time, is that of `H` (`TauCeti.SymplecticForm.floerMatrix_submatrix_addConst`), and it squares to
  zero exactly when that of `H` does
  (`TauCeti.SymplecticForm.floerMatrix_add_const_mul_self_eq_zero_iff`).
* **Degree and action.** A nonzero entry raises the degree by one
  (`TauCeti.SymplecticForm.floerDegree_eq_add_one_of_floerMatrix_ne_zero`) and strictly raises the
  symplectic action (`TauCeti.SymplecticForm.hamiltonianAction_lt_of_floerMatrix_ne_zero`). So the
  chains supported on the orbits of action larger than a given number are preserved by the
  differential (`TauCeti.SymplecticForm.vecMul_floerMatrix_apply_eq_zero`). For regular data, every
  trajectory between different orbits raises the degree
  (`TauCeti.SymplecticForm.floerDegree_add_one_le`), and so does every nontrivial chain of
  trajectories (`TauCeti.SymplecticForm.eq_or_floerDegree_add_one_le_of_reflTransGen`).
* **Square.** For regular data, the entry at `(x, z)` of the square of the matrix, for `z` of degree
  two more than `x`, is the number modulo two of once-broken trajectories from `x` to `z`: pairs of
  trajectories modulo translation, from `x` to `y` and from `y` to `z`, for an orbit `y` different
  from `x` and `z` (`TauCeti.SymplecticForm.floerMatrix_mul_self_apply`). So `∂² = 0` holds exactly
  when all these numbers are even (`TauCeti.SymplecticForm.floerMatrix_mul_self_eq_zero_iff`).
  Sorted by the intermediate orbit, these pairs are the once-broken trajectories
  (`TauCeti.SymplecticForm.natCard_brokenModuliSpace`). That their numbers are even is a statement
  about the ends of the one-dimensional moduli spaces. It is proved in
  `TauCeti.Geometry.Symplectic.Floer.Gluing.Differential` when the trajectories in `K` between
  orbits in `K` lie in a compact set `K₀` of which `K` is a neighbourhood.

* **Chains of counts.** Let a chain `c` count, modulo two, solutions with an output, such as the
  Floer planes of the unit chain. For regular data the coefficient of `M *ᵥ c` at `x`, for the
  matrix `M`, counts the pairs of a trajectory from `x` to an orbit `y ≠ x` and a solution with
  output `y` (`TauCeti.SymplecticForm.finite_sigma_and_floerMatrix_mulVec_apply`).

The matrix is read by rows, `∂x = ∑ y, floerMatrix x y • y`, as in `TauCeti.gradedMatrixComplex`:
the differential goes from the orbit at the negative end of a trajectory to the orbit at its
positive end, and the grading is cohomological.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Section 3.2, on the Floer complex and `∂² = 0`.
* M. Audin and M. Damian, *Morse theory and Floer homology*, Springer Universitext (2014),
  Chapter 9.
-/

public section

noncomputable section

open Function Matrix Set
open scoped NNReal Manifold

namespace TauCeti.SymplecticForm

section Defs

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

variable {ω : SymplecticForm V} {H : ℝ → V → ℝ} {J : ℝ → V → AlmostComplexStructure V}
  {K : Set V}

variable (ω J K) in
/-- **The matrix of the mod-two Floer differential** on the one-periodic orbits in `K`, read by
rows. The entry at `(x, y)` is the number modulo two of connecting trajectories in `K` from `x` to
`y`, up to translation, if the degree of `y` is that of `x` plus one, and zero otherwise.

Trajectories which leave `K` are not counted. For regular data, the matrix is meant as the
differential of a Floer complex when `K` satisfies an a priori bound: every finite-energy Floer
trajectory between orbits in `K` has all its values in `K`. For an arbitrary compact set `K` it need
not square to zero.

The number is `Nat.card`, which is zero for an infinite moduli space; for smooth regular data the
moduli spaces counted here are finite, by
`TauCeti.SymplecticForm.exists_finite_isConnectingTrajectory_of_orbitConleyZehnderIndex_eq`. -/
def floerMatrix (hH : ContDiff ℝ 2 (uncurry H)) :
    Matrix (ω.periodicOrbitsIn H K) (ω.periodicOrbitsIn H K) (ZMod 2) :=
  Matrix.of fun x y ↦ if floerDegree hH y = floerDegree hH x + 1 then
    (Nat.card (ω.ConnectingModuliSpace H J K x y) : ZMod 2) else 0

variable {hH : ContDiff ℝ 2 (uncurry H)} {x y z : ω.periodicOrbitsIn H K}

/-- The entry of the Floer matrix at `(x, y)`, for orbits `x` and `y` of any degrees. -/
theorem floerMatrix_apply :
    ω.floerMatrix J K hH x y = if floerDegree hH y = floerDegree hH x + 1 then
      (Nat.card (ω.ConnectingModuliSpace H J K x y) : ZMod 2) else 0 :=
  (rfl)

/-- Between orbits of consecutive degree, the entry of the Floer matrix is the number of connecting
trajectories modulo translation, modulo two. -/
theorem floerMatrix_apply_of_floerDegree_eq (h : floerDegree hH y = floerDegree hH x + 1) :
    ω.floerMatrix J K hH x y = (Nat.card (ω.ConnectingModuliSpace H J K x y) : ZMod 2) := by
  rw [floerMatrix_apply, ite_eq_left h]

/-- The entry of the Floer matrix vanishes unless the degree increases by one. -/
theorem floerMatrix_apply_of_floerDegree_ne (h : floerDegree hH y ≠ floerDegree hH x + 1) :
    ω.floerMatrix J K hH x y = 0 := by
  rw [floerMatrix_apply, ite_eq_right h]

/-- The diagonal entries of the Floer matrix vanish. -/
@[simp]
theorem floerMatrix_apply_self : ω.floerMatrix J K hH x x = 0 :=
  floerMatrix_apply_of_floerDegree_ne (by omega)

/-- **The Floer differential raises the degree by one.** This is the hypothesis on degrees of
`TauCeti.gradedMatrixComplex`. -/
theorem floerDegree_eq_add_one_of_floerMatrix_ne_zero (h : ω.floerMatrix J K hH x y ≠ 0) :
    floerDegree hH y = floerDegree hH x + 1 :=
  not_imp_comm.1 floerMatrix_apply_of_floerDegree_ne h

/-- A nonzero entry of the Floer matrix at `(x, y)` gives a connecting trajectory from `x` to
`y`. -/
theorem exists_isConnectingTrajectory_of_floerMatrix_ne_zero (h : ω.floerMatrix J K hH x y ≠ 0) :
    ∃ u, ω.IsConnectingTrajectory H J K x y u := by
  rw [floerMatrix_apply_of_floerDegree_eq (floerDegree_eq_add_one_of_floerMatrix_ne_zero h)] at h
  obtain ⟨⟨u⟩⟩ := (Nat.card_ne_zero.1 fun h0 ↦ h (by rw [h0, Nat.cast_zero])).1
  exact ⟨u.val, isConnectingTrajectory_val u⟩

/-- The entries of the Floer matrix depend only on the Hamiltonian vector fields, the almost complex
structures at the points of `K`, and the loops of the two orbits. In particular they are the same
for `H` and `H + c(t)`. -/
theorem floerMatrix_congr {H' : ℝ → V → ℝ} {J' : ℝ → V → AlmostComplexStructure V}
    (hH' : ContDiff ℝ 2 (uncurry H'))
    (h : ∀ t, ω.hamiltonianVectorField (H t) = ω.hamiltonianVectorField (H' t))
    (hJ : ∀ t, EqOn (J t) (J' t) K)
    {x' y' : ω.periodicOrbitsIn H' K} (hx : x.val = x'.val) (hy : y.val = y'.val) :
    ω.floerMatrix J K hH x y = ω.floerMatrix J' K hH' x' y' := by
  have hS : ω.connectingTrajectorySpace H J K x y =
      ω.connectingTrajectorySpace H' J' K x' y' := by
    ext u
    rw [mem_connectingTrajectorySpace, mem_connectingTrajectorySpace,
      isConnectingTrajectory_iff_of_hamiltonianVectorField_eq h, hx, hy]
    exact ⟨fun hu ↦ { hu with isComplexLinearMap z := hJ z.2 (hu.mem z) ▸ hu.isComplexLinearMap z },
      fun hu ↦ { hu with isComplexLinearMap z := hJ z.2 (hu.mem z) ▸ hu.isComplexLinearMap z }⟩
  rw [floerMatrix_apply, floerMatrix_apply, ConnectingModuliSpace, ConnectingModuliSpace, hS,
    floerDegree_congr hH hH' h hx,
    floerDegree_congr hH hH' h hy]

/-- The Floer matrix of `H + c(t)` is that of `H`, on the same orbits. -/
theorem floerMatrix_submatrix_addConst {c : ℝ → ℝ} (hH : ContDiff ℝ 2 (uncurry H))
    (hHc : ContDiff ℝ 2 (uncurry fun t x ↦ H t x + c t)) :
    (ω.floerMatrix J K hHc).submatrix (periodicOrbitsIn.addConst c)
      (periodicOrbitsIn.addConst c) = ω.floerMatrix J K hH :=
  Matrix.ext fun x y ↦ floerMatrix_congr hH
    (fun t ↦ ω.hamiltonianVectorField_add_const (H t) (c t)) (fun _ ↦ eqOn_refl _ _)
    (periodicOrbitsIn.coe_addConst c x) (periodicOrbitsIn.coe_addConst c y)

/-- The Floer matrix of `H + c(t)` squares to zero if and only if that of `H` does. -/
theorem floerMatrix_add_const_mul_self_eq_zero_iff {c : ℝ → ℝ} {hH : ContDiff ℝ 2 (uncurry H)}
    {hHc : ContDiff ℝ 2 (uncurry fun t x ↦ H t x + c t)} [Fintype (ω.periodicOrbitsIn H K)]
    [Fintype (ω.periodicOrbitsIn (fun t x ↦ H t x + c t) K)] :
    ω.floerMatrix J K hHc * ω.floerMatrix J K hHc = 0 ↔
      ω.floerMatrix J K hH * ω.floerMatrix J K hH = 0 := by
  rw [← floerMatrix_submatrix_addConst hH hHc, submatrix_mul_equiv]
  exact ((submatrix_injective (periodicOrbitsIn.addConst c).surjective
    (periodicOrbitsIn.addConst c).surjective).eq_iff' (by simp)).symm

/-- Once-broken trajectories in a closed set `K` between orbits in `K`, sorted by their intermediate
orbit, which is a one-periodic orbit in `K`. -/
private def brokenModuliSpaceEquiv (hK : IsClosed K) (x z : ω.periodicOrbitsIn H K) :
    ω.BrokenModuliSpace H J K x z ≃
      Σ y : {y : ω.periodicOrbitsIn H K // y ≠ x ∧ y ≠ z},
        ω.ConnectingModuliSpace H J K x y.val × ω.ConnectingModuliSpace H J K y.val z where
  toFun b := ⟨⟨⟨b.1.val, by
      obtain ⟨u, -⟩ := Quotient.exists_rep b.2.1
      have hu := isConnectingTrajectory_val u
      exact mem_periodicOrbitsIn.2 ⟨hu.right_periodic, b.1.property.1, hu.right_mem hK⟩⟩,
    fun h ↦ b.1.property.2.1 (congrArg Subtype.val h).symm,
    fun h ↦ b.1.property.2.2 (congrArg Subtype.val h)⟩, b.2⟩
  invFun b := ⟨⟨b.1.val.val, periodicOrbitsIn.hasDerivAt b.1.val,
    fun h ↦ b.1.property.1 (Subtype.ext h.symm), fun h ↦ b.1.property.2 (Subtype.ext h)⟩, b.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Counting once-broken trajectories by their intermediate orbit.** The number of once-broken
trajectories in a closed set `K` between two one-periodic orbits `x` and `z` in `K` is the sum, over
the other one-periodic orbits `y` in `K`, of the numbers of pairs of trajectories modulo translation
from `x` to `y` and from `y` to `z`. -/
theorem natCard_brokenModuliSpace (hK : IsClosed K) (x z : ω.periodicOrbitsIn H K)
    [Fintype (ω.periodicOrbitsIn H K)] [DecidableEq (ω.periodicOrbitsIn H K)]
    [Finite (ω.BrokenModuliSpace H J K x z)] :
    Nat.card (ω.BrokenModuliSpace H J K x z) = ∑ y with y ≠ x ∧ y ≠ z,
      Nat.card (ω.ConnectingModuliSpace H J K x y × ω.ConnectingModuliSpace H J K y z) := by
  have e := brokenModuliSpaceEquiv (J := J) hK x z
  have := Finite.of_equiv _ e
  have (y : {y : ω.periodicOrbitsIn H K // y ≠ x ∧ y ≠ z}) :
      Finite (ω.ConnectingModuliSpace H J K x y.val × ω.ConnectingModuliSpace H J K y.val z) :=
    Finite.of_injective (fun p ↦ (⟨y, p⟩ : Σ y : {y : ω.periodicOrbitsIn H K // y ≠ x ∧ y ≠ z},
      ω.ConnectingModuliSpace H J K x y.val × ω.ConnectingModuliSpace H J K y.val z))
      fun _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2
  rw [Nat.card_congr e, Nat.card_sigma]
  exact (Finset.sum_subtype (Finset.univ.filter fun y ↦ y ≠ x ∧ y ≠ z) (by simp) fun y ↦
    Nat.card (ω.ConnectingModuliSpace H J K x y × ω.ConnectingModuliSpace H J K y z)).symm

end Defs

section Action

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {H : ℝ → V → ℝ} {J : ℝ → V → AlmostComplexStructure V} {K : Set V}
  {hH : ContDiff ℝ 2 (uncurry H)}

/-- **The Floer differential raises the action.** If the entry of the Floer matrix at `(x, y)` is
nonzero, the action of `x` is less than that of `y`. -/
theorem hamiltonianAction_lt_of_floerMatrix_ne_zero (hHper : Periodic H 1)
    (hJ : ContDiff ℝ 2 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hK : IsCompact K) (hJt : ∀ t, ∀ x ∈ K, ω.Tames (J t x)) {x y : ω.periodicOrbitsIn H K}
    (h : ω.floerMatrix J K hH x y ≠ 0) :
    ω.hamiltonianAction H x < ω.hamiltonianAction H y := by
  have hdeg := floerDegree_eq_add_one_of_floerMatrix_ne_zero h
  obtain ⟨u, hu⟩ := exists_isConnectingTrajectory_of_floerMatrix_ne_zero h
  refine hu.hamiltonianAction_lt hH hHper hJ hK hJt (periodicOrbitsIn.hasDerivAt x)
    (periodicOrbitsIn.hasDerivAt y) (hu.exists_apply_ne_apply_zero fun hxy ↦ ?_)
  rw [Subtype.ext hxy] at hdeg
  omega

/-- **The action filtration.** The chains supported on the orbits of action larger than `a` are
preserved by the Floer differential `c ↦ c ᵥ* ω.floerMatrix J K hH`: if a chain vanishes on the
orbits of action at most `a`, so does its differential. -/
theorem vecMul_floerMatrix_apply_eq_zero [Fintype (ω.periodicOrbitsIn H K)] (hHper : Periodic H 1)
    (hJ : ContDiff ℝ 2 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hK : IsCompact K) (hJt : ∀ t, ∀ x ∈ K, ω.Tames (J t x)) {a : ℝ}
    {c : ω.periodicOrbitsIn H K → ZMod 2}
    (hc : ∀ x : ω.periodicOrbitsIn H K, ω.hamiltonianAction H x ≤ a → c x = 0)
    {y : ω.periodicOrbitsIn H K} (hy : ω.hamiltonianAction H y ≤ a) :
    (c ᵥ* ω.floerMatrix J K hH) y = 0 := by
  rw [vecMul, dotProduct]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  by_cases h : ω.floerMatrix J K hH x y = 0
  · rw [h, mul_zero]
  · rw [hc x ((hamiltonianAction_lt_of_floerMatrix_ne_zero hHper hJ hK hJt h).le.trans hy),
      zero_mul]

end Action

section Regular

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {ω : SymplecticForm F} {H : ℝ → F → ℝ} {J : ℝ → F → AlmostComplexStructure F}
  {K : Set F} {L : ℝ≥0}
  (hω : ∀ v w, ω v w = (inner ℂ v w).im)
  (hHper : Periodic H 1) (hJper : Periodic J 1)
  (hJc : ∀ t x, ω.Compatible (J t x))
  (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
  (hnd : ∀ y : ℝ → F, Periodic y 1 →
    (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ K) →
    IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
  (hreg : ∀ y₀ y₁ v, ω.IsConnectingTrajectory H J K y₀ y₁ v → (∃ s t, v (s, t) ≠ v (0, t)) →
    Surjective (ω.floerSobolevOperator 2
      (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ H w.2) v))
  {hH₂ : ContDiff ℝ 2 (uncurry H)} {x y z : ω.periodicOrbitsIn H K}

include hω hHper hJper hJc hnd hreg

/-- **The degree increases along regular trajectories.** Suppose that all one-periodic orbits in the
set `K` are nondegenerate and that the linearized operator of every nonstationary connecting
trajectory in `K` is surjective. If there is a connecting trajectory in `K` from `x` to a different
orbit `y`, the degree of `y` is at least that of `x` plus one. -/
theorem floerDegree_add_one_le
    (hH : ContDiff ℝ 3 (uncurry H))
    (hJ : ContDiff ℝ 2 (fun p : ℝ × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hxy : x ≠ y) [Nonempty (ω.ConnectingModuliSpace H J K x y)] :
    floerDegree hH₂ x + 1 ≤ floerDegree hH₂ y := by
  obtain ⟨⟨u⟩⟩ := ‹Nonempty (ω.ConnectingModuliSpace H J K x y)›
  have hu := isConnectingTrajectory_val u
  have hndw (w : ω.periodicOrbitsIn H K) := hnd _ (periodicOrbitsIn.periodic w)
    (periodicOrbitsIn.hasDerivAt w) (periodicOrbitsIn.apply_mem w)
  have hns := hu.exists_apply_ne_apply_zero fun h ↦ hxy (Subtype.ext h)
  have h := hu.orbitConleyZehnderIndex_add_one_le hns hω hH hHper hJ hJper hJc hL
    (periodicOrbitsIn.hasDerivAt x) (hndw x) (periodicOrbitsIn.hasDerivAt y) (hndw y)
    (hreg _ _ _ hu hns)
  rw [← intCast_floerDegree hH₂ hL x (hndw x), ← intCast_floerDegree hH₂ hL y (hndw y)] at h
  exact_mod_cast h

/-- **The degree increases along chains of regular trajectories.** Suppose that all one-periodic
orbits in the closed set `K` are nondegenerate and that the linearized operator of every
nonstationary connecting trajectory in `K` is surjective. If the orbits `x` and `y` are joined by a
finite chain of connecting trajectories in `K`, along each of which the action increases strictly,
then `x = y` or the degree of `y` is at least that of `x` plus one. -/
theorem eq_or_floerDegree_add_one_le_of_reflTransGen (hK : IsClosed K)
    (hH : ContDiff ℝ 3 (uncurry H))
    (hJ : ContDiff ℝ 2 (fun p : ℝ × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (h : Relation.ReflTransGen (ω.IsActionIncreasingConnection H J K) x y) :
    x = y ∨ floerDegree hH₂ x + 1 ≤ floerDegree hH₂ y := by
  have hndw (w : ω.periodicOrbitsIn H K) := hnd _ (periodicOrbitsIn.periodic w)
    (periodicOrbitsIn.hasDerivAt w) (periodicOrbitsIn.apply_mem w)
  refine (eq_or_orbitConleyZehnderIndex_add_one_le_of_reflTransGen hω hH hHper hJ hJper hK hJc hL
    hnd hreg (periodicOrbitsIn.hasDerivAt y) (periodicOrbitsIn.hasDerivAt x) h).imp Subtype.ext
    fun h ↦ ?_
  rw [← intCast_floerDegree hH₂ hL x (hndw x), ← intCast_floerDegree hH₂ hL y (hndw y)] at h
  exact_mod_cast h

/-- **Finiteness of the trajectories of index one, in terms of the degree.** For smooth regular
data and a compact set `K`, if the degree of `y` is that of `x` plus one, the moduli space of
connecting trajectories in `K` from `x` to `y` modulo translation is finite. This is
`TauCeti.SymplecticForm.finite_connectingModuliSpace_of_orbitConleyZehnderIndex_eq`, with the
Conley–Zehnder indices of the nondegenerate orbits `x` and `y` replaced by their degrees. -/
theorem finite_connectingModuliSpace_of_floerDegree_eq_add_one
    (hK : IsCompact K) (hH : ContDiff ℝ (⊤ : ℕ∞) (uncurry H))
    (hJ : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (h : floerDegree hH₂ y = floerDegree hH₂ x + 1) :
    Finite (ω.ConnectingModuliSpace H J K x y) := by
  have hndw (w : ω.periodicOrbitsIn H K) := hnd _ (periodicOrbitsIn.periodic w)
    (periodicOrbitsIn.hasDerivAt w) (periodicOrbitsIn.apply_mem w)
  refine finite_connectingModuliSpace_of_orbitConleyZehnderIndex_eq hω hH hHper hJ hJper hK hJc hL
    hnd hreg (periodicOrbitsIn.hasDerivAt x) (periodicOrbitsIn.hasDerivAt y) ?_
  have h' : (floerDegree hH₂ y : ℝ) = floerDegree hH₂ x + 1 := mod_cast h
  rwa [intCast_floerDegree hH₂ hL x (hndw x), intCast_floerDegree hH₂ hL y (hndw y)] at h'

/-- **Trajectories followed by solutions of a rigid space.** Let `S` be a space which is finite with
`m` elements modulo two if `deg y = deg x + 1`, and which is empty if `deg y > deg x + 1`. For
regular data and `x ≠ y`, the pairs of a trajectory from `x` to `y` modulo translation and an
element of `S` are finite in number, and the entry of the Floer matrix at `(x, y)` times `m` counts
them. -/
theorem finite_connectingModuliSpace_prod_and_floerMatrix_mul {S : Type*} {m : ZMod 2}
    (hK : IsCompact K) (hH : ContDiff ℝ (⊤ : ℕ∞) (uncurry H))
    (hJ : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hxy : x ≠ y) (hS : floerDegree hH₂ y = floerDegree hH₂ x + 1 → Finite S ∧ m = Nat.card S)
    (hS' : Nonempty S → floerDegree hH₂ y ≤ floerDegree hH₂ x + 1) :
    Finite (ω.ConnectingModuliSpace H J K x y × S) ∧
      ω.floerMatrix J K hH₂ x y * m =
        (Nat.card (ω.ConnectingModuliSpace H J K x y × S) : ZMod 2) := by
  by_cases h : floerDegree hH₂ y = floerDegree hH₂ x + 1
  · obtain ⟨_, rfl⟩ := hS h
    have := finite_connectingModuliSpace_of_floerDegree_eq_add_one (hH₂ := hH₂) hω hHper hJper hJc
      hL hnd hreg hK hH hJ h
    exact ⟨inferInstance, by
      rw [floerMatrix_apply_of_floerDegree_eq h, Nat.card_prod, Nat.cast_mul]⟩
  · -- Otherwise there is no trajectory, or `S` is empty.
    have : IsEmpty (ω.ConnectingModuliSpace H J K x y × S) := by
      refine ⟨fun p ↦ h (le_antisymm (hS' ⟨p.2⟩) ?_)⟩
      have : Nonempty (ω.ConnectingModuliSpace H J K x y) := ⟨p.1⟩
      exact floerDegree_add_one_le hω hHper hJper hJc hL hnd hreg (hH.of_le (by simp))
        (hJ.of_le (by simp)) hxy
    exact ⟨inferInstance, by
      rw [floerMatrix_apply_of_floerDegree_ne h, zero_mul, Nat.card_of_isEmpty, Nat.cast_zero]⟩

/-- **The differential of a chain of counts counts once-broken solutions.** Let `S y` be spaces of
solutions with output the orbit `y`, and let `c` be a chain which counts them: if
`deg y = deg x + 1`, then `S y` is finite and `c y` is its cardinality modulo two (`hS`), and if
`deg y > deg x + 1`, then `S y` is empty (`hS'`). For regular data, the pairs of a trajectory from
`x` to an orbit `y ≠ x`, modulo translation, and an element of `S y` are finite in number, and the
coefficient at `x` of the differential `M *ᵥ c`, for the Floer matrix `M`, is their number modulo
two. -/
theorem finite_sigma_and_floerMatrix_mulVec_apply [Fintype (ω.periodicOrbitsIn H K)]
    {S : ω.periodicOrbitsIn H K → Type*} {c : ω.periodicOrbitsIn H K → ZMod 2}
    (hK : IsCompact K) (hH : ContDiff ℝ (⊤ : ℕ∞) (uncurry H))
    (hJ : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hS : ∀ y, floerDegree hH₂ y = floerDegree hH₂ x + 1 → Finite (S y) ∧ c y = Nat.card (S y))
    (hS' : ∀ y, Nonempty (S y) → floerDegree hH₂ y ≤ floerDegree hH₂ x + 1) :
    Finite (Σ y : {y : ω.periodicOrbitsIn H K // y ≠ x},
        ω.ConnectingModuliSpace H J K x y.val × S y.val) ∧
      (ω.floerMatrix J K hH₂ *ᵥ c) x =
        (Nat.card (Σ y : {y : ω.periodicOrbitsIn H K // y ≠ x},
          ω.ConnectingModuliSpace H J K x y.val × S y.val) : ZMod 2) := by
  classical
  have h (y : {y : ω.periodicOrbitsIn H K // y ≠ x}) :=
    finite_connectingModuliSpace_prod_and_floerMatrix_mul (hH₂ := hH₂) hω hHper hJper hJc hL hnd
      hreg hK hH hJ y.property.symm (hS y) (hS' y)
  have := fun y ↦ (h y).1
  refine ⟨inferInstance, ?_⟩
  -- The term with `y = x` vanishes, since a diagonal entry of the Floer matrix does.
  rw [mulVec_apply_eq_sum, Fintype.sum_eq_add_sum_subtype_ne _ x, floerMatrix_apply_self, zero_mul,
    zero_add, Nat.card_sigma, Nat.cast_sum]
  exact Finset.sum_congr rfl fun y _ ↦ (h y).2

/-- For regular data, the intermediate orbit of a once-broken trajectory from `x` to `z`, for `z` of
degree two more than `x`, has the intermediate degree. -/
theorem floerDegree_eq_add_one_of_nonempty
    (hH : ContDiff ℝ 3 (uncurry H))
    (hJ : ContDiff ℝ 2 (fun p : ℝ × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hxy : x ≠ y) (hyz : y ≠ z) (h : floerDegree hH₂ z = floerDegree hH₂ x + 2)
    [Nonempty (ω.ConnectingModuliSpace H J K x y)] [Nonempty (ω.ConnectingModuliSpace H J K y z)] :
    floerDegree hH₂ y = floerDegree hH₂ x + 1 := by
  have h₁ := floerDegree_add_one_le (hH₂ := hH₂) hω hHper hJper hJc hL hnd hreg hH hJ hxy
  have h₂ := floerDegree_add_one_le (hH₂ := hH₂) hω hHper hJper hJc hL hnd hreg hH hJ hyz
  omega

/-- For regular data, the product of two entries of the Floer matrix along `x`, `y`, `z`, for `z` of
degree two more than `x`, counts the pairs of trajectories from `x` to `y` and from `y` to `z`. -/
private theorem floerMatrix_mul_floerMatrix_apply
    (hH : ContDiff ℝ 3 (uncurry H))
    (hJ : ContDiff ℝ 2 (fun p : ℝ × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hxy : x ≠ y) (hyz : y ≠ z) (h : floerDegree hH₂ z = floerDegree hH₂ x + 2) :
    ω.floerMatrix J K hH₂ x y * ω.floerMatrix J K hH₂ y z =
      (Nat.card (ω.ConnectingModuliSpace H J K x y × ω.ConnectingModuliSpace H J K y z) :
        ZMod 2) := by
  by_cases hy : floerDegree hH₂ y = floerDegree hH₂ x + 1
  · rw [floerMatrix_apply_of_floerDegree_eq hy, floerMatrix_apply_of_floerDegree_eq (by omega),
      Nat.card_prod, Nat.cast_mul]
  · rw [floerMatrix_apply_of_floerDegree_ne hy, zero_mul]
    -- Otherwise one of the two moduli spaces is empty.
    rcases isEmpty_or_nonempty (ω.ConnectingModuliSpace H J K x y) with _ | _
    · simp
    rcases isEmpty_or_nonempty (ω.ConnectingModuliSpace H J K y z) with _ | _
    · simp
    exact absurd (floerDegree_eq_add_one_of_nonempty hω hHper hJper hJc hL hnd hreg
      hH hJ hxy hyz h) hy

/-- **`∂²` counts once-broken trajectories.** For regular data, if the degree of `z` is that of `x`
plus two, the entry at `(x, z)` of the square of the Floer matrix is the number modulo two of
once-broken trajectories in `K` from `x` to `z`: the sum, over the orbits `y` in `K` different from
`x` and `z`, of the numbers of pairs of trajectories modulo translation from `x` to `y` and from `y`
to `z`. The numbers are `Nat.card`, as in `TauCeti.SymplecticForm.floerMatrix`. The orbits `x` and
`z` are excluded as intermediate orbits, since the stationary cylinder over an orbit connects it to
itself. -/
theorem floerMatrix_mul_self_apply
    (hH : ContDiff ℝ 3 (uncurry H))
    (hJ : ContDiff ℝ 2 (fun p : ℝ × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    [Fintype (ω.periodicOrbitsIn H K)] [DecidableEq (ω.periodicOrbitsIn H K)]
    (h : floerDegree hH₂ z = floerDegree hH₂ x + 2) :
    (ω.floerMatrix J K hH₂ * ω.floerMatrix J K hH₂) x z =
      ((∑ y with y ≠ x ∧ y ≠ z,
        Nat.card (ω.ConnectingModuliSpace H J K x y × ω.ConnectingModuliSpace H J K y z) : ℕ) :
          ZMod 2) := by
  rw [Matrix.mul_apply, Nat.cast_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  split_ifs with hy
  · exact floerMatrix_mul_floerMatrix_apply hω hHper hJper hJc hL hnd hreg hH hJ hy.1.symm hy.2 h
  · -- The terms with `y = x` or `y = z` vanish, since an entry on the diagonal does.
    rcases not_and_or.1 hy with hy | hy <;> simp [not_not.1 hy]

/-- **`∂² = 0` reduces to a parity of once-broken trajectories.** For regular data, the Floer matrix
squares to zero exactly when, for all orbits `x` and `z` in `K` such that the degree of `z` is that
of `x` plus two, the number of once-broken trajectories in `K` from `x` to `z` is even. For an
arbitrary compact set `K` these numbers need not be even, since trajectories may leave `K`; see
`TauCeti.SymplecticForm.floerMatrix`. -/
theorem floerMatrix_mul_self_eq_zero_iff
    (hH : ContDiff ℝ 3 (uncurry H))
    (hJ : ContDiff ℝ 2 (fun p : ℝ × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    [Fintype (ω.periodicOrbitsIn H K)] [DecidableEq (ω.periodicOrbitsIn H K)] :
    ω.floerMatrix J K hH₂ * ω.floerMatrix J K hH₂ = 0 ↔
      ∀ x z : ω.periodicOrbitsIn H K, floerDegree hH₂ z = floerDegree hH₂ x + 2 →
        Even (∑ y with y ≠ x ∧ y ≠ z,
          Nat.card (ω.ConnectingModuliSpace H J K x y × ω.ConnectingModuliSpace H J K y z)) := by
  simp_rw [← ZMod.natCast_eq_zero_iff_even]
  refine ⟨fun h0 x z h ↦ ?_, fun h0 ↦ Matrix.ext fun x z ↦ ?_⟩
  · rw [← floerMatrix_mul_self_apply hω hHper hJper hJc hL hnd hreg hH hJ h, h0,
      Matrix.zero_apply]
  · by_cases h : floerDegree hH₂ z = floerDegree hH₂ x + 2
    · rw [floerMatrix_mul_self_apply hω hHper hJper hJc hL hnd hreg hH hJ h, h0 x z h,
        Matrix.zero_apply]
    · -- A composite of two entries raises the degree by two.
      rw [Matrix.mul_apply, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun y _ ↦ by_contra fun hne ↦ h ?_
      have h₁ := floerDegree_eq_add_one_of_floerMatrix_ne_zero (left_ne_zero_of_mul hne)
      have h₂ := floerDegree_eq_add_one_of_floerMatrix_ne_zero (right_ne_zero_of_mul hne)
      omega

end Regular

end TauCeti.SymplecticForm
