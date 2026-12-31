/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Continuation.Matrix
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.AsymptoticMap.CylinderSign
import TauCeti.Algebra.BigOperators.Ring.Int
import TauCeti.Geometry.Symplectic.Complex.InnerProductSpace
import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet.Ends
import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet.Rigid.Index
import TauCeti.Geometry.Symplectic.Floer.Sobolev.UnitaryFrame

/-!
# Counting continuation cylinders with signs

Let `(J, K_s, K_t)` be Floer data on the cylinder, meant to interpolate between the data of two
Hamiltonians `H₋` and `H₊`, and let `B` be a set in a symplectic vector space. The continuation
matrix `TauCeti.SymplecticForm.continuationMatrix` counts modulo two the Floer cylinders in `B`
between one-periodic orbits of `H₋` and `H₊` of the same Conley–Zehnder index. This file lifts the
count to the integers. The datum needed is, for every orbit `x` of `H₋` and `y` of `H₊`, a
continuous orientation `o x y` of the linearized Floer operators along the maps of the cylinder from
`x` to `y` (`TauCeti.SymplecticForm.AsymptoticMap.CylinderOrientation`). For regular data the
operator `D_u` of a cylinder `u` between orbits of the same index is bijective, so its determinant
line has a canonical orientation, and `u` has a sign, which compares `o x y` at `u` with it
(`TauCeti.SymplecticForm.AsymptoticMap.cylinderSign`). The entry of the integral matrix
`TauCeti.SymplecticForm.signedContinuationMatrix` at `(x, y)` is the sum of the signs.

For every choice of orientations, the reduction of the integral matrix modulo two is the
continuation matrix (`TauCeti.SymplecticForm.signedContinuationMatrix_map_castRingHom`). For regular
data and nondegenerate orbits:

* orientations `o x y` exist
  (`TauCeti.SymplecticForm.nonempty_cylinderOrientation_periodicOrbitsIn`);
* the opposite orientation gives the cylinders the opposite sign
  (`TauCeti.SymplecticForm.cylinderSign_neg_of_mem_connectingCylinderSet`), so two choices of
  orientations give the same entries up to sign
  (`TauCeti.SymplecticForm.signedContinuationMatrix_apply_eq_or_eq_neg`);
* for signs `σ x` of the orbits of `H₋` and `τ y` of those of `H₊`, changing the orientations
  `o x y` by `σ x * τ y` multiplies the matrix by the diagonal matrices of `σ` and `τ`
  (`TauCeti.SymplecticForm.signedContinuationMatrix_eq_diagonal_mul_mul_diagonal`).

**Constant homotopy.** For data `(J_t, 0, H_t)` that do not depend on `s`, the orientations are
those that give signs to the Floer trajectories
(`TauCeti.SymplecticForm.AsymptoticMap.FloerOrientation`). The integral matrix is diagonal, and its
entry at `(x, x)` is the sign of the stationary cylinder `(s, t) ↦ x(t)`
(`TauCeti.SymplecticForm.signedContinuationMatrix_comp_snd_eq_diagonal`). So it is the identity
exactly when all stationary cylinders have sign `1`
(`TauCeti.SymplecticForm.signedContinuationMatrix_comp_snd_eq_one_iff`), and orientations with this
property exist
(`TauCeti.SymplecticForm.exists_forall_cylinderSign_comp_snd_eq_one`).

For an arbitrary choice of orientations the integral matrix need not commute with the integral Floer
matrices `TauCeti.SymplecticForm.signedFloerMatrix`. That needs the orientations to be compatible
with gluing, which is not assumed here.

## References

* A. Floer and H. Hofer, *Coherent orientations for periodic orbit problems in symplectic
  geometry*, Math. Z. 212 (1993), 13–38.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Section 3.4, on continuation maps.
-/

public section

noncomputable section

open Filter Function Set Matrix
open scoped ENNReal NNReal Manifold

namespace TauCeti.SymplecticForm

open Floer AsymptoticMap

section Defs

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ}
  {Hm Hp : ℝ → V → ℝ} {B : Set V} {p : ℝ≥0∞} [Fact (1 ≤ p)]

open scoped Classical in
/-- **The integral continuation matrix** of Floer data `(J, K_s, K_t)` from the Hamiltonian `H₋` to
the Hamiltonian `H₊`, for solutions with values in `B` and a choice of continuous orientations
`o x y` of the linearized Floer operators. The rows are indexed by the one-periodic orbits of `H₋`
in `B` and the columns by those of `H₊`. The entry at `(x, y)` is the sum of the signs of the Floer
cylinders in `B` from `x` to `y` if `x` and `y` have the same Conley–Zehnder index, and zero
otherwise.

The sum is a `finsum`, which is zero for an infinite set of cylinders; under the hypotheses of
`TauCeti.SymplecticForm.finite_connectingCylinderSet_of_orbitConleyZehnderIndex_eq` the set is
finite. -/
def signedContinuationMatrix (hHm : ContDiff ℝ 2 (uncurry Hm)) (hHp : ContDiff ℝ 2 (uncurry Hp))
    (o : ∀ (x : ω.periodicOrbitsIn Hm B) (y : ω.periodicOrbitsIn Hp B),
      CylinderOrientation ω J Ks Kt Hm Hp x y p) :
    Matrix (ω.periodicOrbitsIn Hm B) (ω.periodicOrbitsIn Hp B) ℤ :=
  Matrix.of fun x y ↦
    if ω.orbitConleyZehnderIndex hHm (periodicOrbitsIn.continuous x) =
      ω.orbitConleyZehnderIndex hHp (periodicOrbitsIn.continuous y)
    then ∑ᶠ u : ω.connectingCylinderSet J Ks Kt B x y, (cylinderSign (o x y) u.val : ℤ) else 0

variable {hHm : ContDiff ℝ 2 (uncurry Hm)} {hHp : ContDiff ℝ 2 (uncurry Hp)}
  {o : ∀ (x : ω.periodicOrbitsIn Hm B) (y : ω.periodicOrbitsIn Hp B),
    CylinderOrientation ω J Ks Kt Hm Hp x y p}
  {x : ω.periodicOrbitsIn Hm B} {y : ω.periodicOrbitsIn Hp B}

/-- Between orbits of the same Conley–Zehnder index, the entry of the integral continuation matrix
is the sum of the signs of the Floer cylinders. -/
theorem signedContinuationMatrix_apply_of_eq
    (h : ω.orbitConleyZehnderIndex hHm (periodicOrbitsIn.continuous x) =
      ω.orbitConleyZehnderIndex hHp (periodicOrbitsIn.continuous y)) :
    signedContinuationMatrix hHm hHp o x y =
      ∑ᶠ u : ω.connectingCylinderSet J Ks Kt B x y, (cylinderSign (o x y) u.val : ℤ) := by
  rw [signedContinuationMatrix, Matrix.of_apply, ite_eq_left h]

/-- Between orbits of different Conley–Zehnder indices, the entry of the integral continuation
matrix is zero. -/
theorem signedContinuationMatrix_apply_of_ne
    (h : ω.orbitConleyZehnderIndex hHm (periodicOrbitsIn.continuous x) ≠
      ω.orbitConleyZehnderIndex hHp (periodicOrbitsIn.continuous y)) :
    signedContinuationMatrix hHm hHp o x y = 0 := by
  rw [signedContinuationMatrix, Matrix.of_apply, ite_eq_right h]

/-- **The integral continuation map preserves the degree.** A nonzero entry of the integral
continuation matrix joins orbits of the same Conley–Zehnder index. -/
theorem orbitConleyZehnderIndex_eq_of_signedContinuationMatrix_ne_zero
    (h : signedContinuationMatrix hHm hHp o x y ≠ 0) :
    ω.orbitConleyZehnderIndex hHm (periodicOrbitsIn.continuous x) =
      ω.orbitConleyZehnderIndex hHp (periodicOrbitsIn.continuous y) :=
  not_imp_comm.1 signedContinuationMatrix_apply_of_ne h

/-- If an entry of the integral continuation matrix is not zero, there is a Floer cylinder between
the two orbits. -/
theorem nonempty_connectingCylinderSet_of_signedContinuationMatrix_ne_zero
    (h : signedContinuationMatrix hHm hHp o x y ≠ 0) :
    (ω.connectingCylinderSet J Ks Kt B x y).Nonempty := by
  rw [signedContinuationMatrix_apply_of_eq
    (orbitConleyZehnderIndex_eq_of_signedContinuationMatrix_ne_zero h)] at h
  exact nonempty_coe_sort.1 (not_isEmpty_iff.1 fun _ ↦ h (finsum_of_isEmpty _))

/-- **The integral continuation matrix reduces modulo two to the continuation matrix**, for every
choice of orientations. -/
theorem signedContinuationMatrix_map_castRingHom :
    (signedContinuationMatrix hHm hHp o).map (Int.castRingHom (ZMod 2)) =
      ω.continuationMatrix J Ks Kt hHm hHp B := by
  ext x y
  rw [Matrix.map_apply]
  by_cases h : ω.orbitConleyZehnderIndex hHm (periodicOrbitsIn.continuous x) =
      ω.orbitConleyZehnderIndex hHp (periodicOrbitsIn.continuous y)
  · rw [signedContinuationMatrix_apply_of_eq h, continuationMatrix_apply_of_eq h]
    exact Int.cast_finsum_units_eq_natCard (ZMod 2) _
  · rw [signedContinuationMatrix_apply_of_ne h, continuationMatrix_apply_of_ne h, map_zero]

/-- **The integral continuation map of data that do not depend on `s` keeps every loop.** A nonzero
entry of the integral continuation matrix of the data `(J_t, 0, H_t)` joins two orbits with the same
loop. No regularity of the data is needed: between different loops there are no cylinders or
infinitely many, and the `finsum` of the signs is zero in both cases. -/
theorem coe_eq_coe_of_signedContinuationMatrix_comp_snd_ne_zero
    {J : ℝ → V → AlmostComplexStructure V} {H : ℝ → V → ℝ}
    {o : ∀ (x : ω.periodicOrbitsIn Hm B) (y : ω.periodicOrbitsIn Hp B),
      CylinderOrientation ω (fun z ↦ J z.2) (fun _ _ ↦ 0) (fun z ↦ H z.2) Hm Hp x y p}
    (h : signedContinuationMatrix hHm hHp o x y ≠ 0) : (x : ℝ → V) = y := by
  by_contra hne
  have := (infinite_connectingCylinderSet_comp_snd hne
    (nonempty_connectingCylinderSet_of_signedContinuationMatrix_ne_zero h)).to_subtype
  rw [signedContinuationMatrix_apply_of_eq
    (orbitConleyZehnderIndex_eq_of_signedContinuationMatrix_ne_zero h),
    finsum_of_infinite_support] at h
  · exact h rfl
  · rw [support_eq_univ fun u ↦ Units.ne_zero _]
    exact infinite_univ

end Defs

/-- **Continuation cylinders are asymptotic maps.** Let the Floer data be smooth and cylindrical
near the ends, with `K_s` and `K_t` of period one in `t` and `J` tamed by `ω` on the compact set
`B`. Then a Floer cylinder in `B` from an orbit of `H₋` to an orbit of `H₊` is an asymptotic map:
its slice defects tend to zero at both ends. -/
theorem exists_asymptoticMap_of_mem_connectingCylinderSet {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {ω : SymplecticForm V}
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ}
    {Jm Jp : ℝ → V → AlmostComplexStructure V} {Hm Hp : ℝ → V → ℝ} {R : ℝ} {u₀ : ℝ × ℝ → V}
    {B : Set V} (hcyl : IsCylindricalNearEnds J Ks Kt Jm Jp Hm Hp R u₀)
    (hKs : ContDiff ℝ (⊤ : ℕ∞) (uncurry Ks)) (hKt : ContDiff ℝ (⊤ : ℕ∞) (uncurry Kt))
    (hJ : ContDiff ℝ (⊤ : ℕ∞)
      fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hKsper : ∀ s t, Ks (s, t + 1) = Ks (s, t)) (hKtper : ∀ s t, Kt (s, t + 1) = Kt (s, t))
    (hB : IsCompact B) (hJt : ∀ z, ∀ x ∈ B, ω.Tames (J z x)) {xm xp : ℝ → V}
    (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (Hm t) (xm t)) t)
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (Hp t) (xp t)) t) {u : ℝ × ℝ → V}
    (hu : u ∈ ω.connectingCylinderSet J Ks Kt B xm xp) :
    ∃ w : AsymptoticMap ω Hm Hp xm xp, ⇑w = u := by
  obtain ⟨⟨E, hE⟩, hum, hup⟩ := mem_connectingCylinderSet.1 hu
  exact ⟨⟨u, contDiff_of_mem_floerCylinderSet (n := 2) hE, periodic_of_mem_floerCylinderSet hE,
    hum, hup,
    tendstoUniformlyOn_sliceDefect_atBot_of_mem_floerCylinderSet hcyl hKs hKt hJ hKsper hKtper hB
      hJt hE hxm hum,
    tendstoUniformlyOn_sliceDefect_atTop_of_mem_floerCylinderSet hcyl hKs hKt hJ hKsper hKtper hB
      hJt hE hxp hup⟩, rfl⟩

section Regular

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {ω : SymplecticForm F} {B : Set F} {p : ℝ≥0∞} [Fact (1 ≤ p)]

attribute [local instance] InnerProductSpace.complexToReal

section Cylindrical

variable {J : ℝ × ℝ → F → AlmostComplexStructure F} {Ks Kt : ℝ × ℝ → F → ℝ}
  {Jm Jp : ℝ → F → AlmostComplexStructure F} {Hm Hp : ℝ → F → ℝ} {R : ℝ} {u₀ : ℝ × ℝ → F}
  {Lm Lp : ℝ≥0}

/-- **Orientations exist.** Let `ω = Im ⟪·, ·⟫`, let the Floer data be of period one in `t` and
cylindrical near the ends, with `J` compatible with `ω`, and let the suspended vector fields of `H₋`
and `H₊` be globally Lipschitz. If the one-periodic orbits of `H₋` and `H₊` in `B` are
nondegenerate, the linearized Floer operators along the maps from `x` to `y` have a continuous
orientation for all orbits `x` of `H₋` and `y` of `H₊` in `B`. -/
theorem nonempty_cylinderOrientation_periodicOrbitsIn
    (hω : ∀ v w, ω v w = (inner ℂ v w).im)
    (hcyl : IsCylindricalNearEnds J Ks Kt Jm Jp Hm Hp R u₀)
    (hKs : ContDiff ℝ 2 (uncurry Ks)) (hKt : ContDiff ℝ 3 (uncurry Kt))
    (hJ : ContDiff ℝ 2 fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hKtper : ∀ s t, Kt (s, t + 1) = Kt (s, t)) (hJper : ∀ s t, J (s, t + 1) = J (s, t))
    (hJc : ∀ z x, ω.Compatible (J z x))
    (hLm : LipschitzWith Lm (ω.timeDependentHamiltonianSuspension Hm))
    (hLp : LipschitzWith Lp (ω.timeDependentHamiltonianSuspension Hp))
    (hndm : ∀ y : ℝ → F, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hm t) (y t)) t) → (∀ t, y t ∈ B) →
      IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hm hLm 0 1) (y 0))
    (hndp : ∀ y : ℝ → F, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hp t) (y t)) t) → (∀ t, y t ∈ B) →
      IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hp hLp 0 1) (y 0))
    (hp : 2 ≤ p) (hpt : p ≠ ∞) :
    Nonempty (∀ (x : ω.periodicOrbitsIn Hm B) (y : ω.periodicOrbitsIn Hp B),
      CylinderOrientation ω J Ks Kt Hm Hp x y p) :=
  ⟨fun x y ↦ (CylinderOrientation.nonempty hω hcyl hKs hKt hKtper hJ hJper hJc hLm hLp
    (periodicOrbitsIn.hasDerivAt x)
    (hndm _ (periodicOrbitsIn.periodic x) (periodicOrbitsIn.hasDerivAt x)
      (periodicOrbitsIn.apply_mem x))
    (periodicOrbitsIn.hasDerivAt y)
    (hndp _ (periodicOrbitsIn.periodic y) (periodicOrbitsIn.hasDerivAt y)
      (periodicOrbitsIn.apply_mem y)) hp hpt).some⟩

variable (hω : ∀ v w, ω v w = (inner ℂ v w).im)
  (hcyl : IsCylindricalNearEnds J Ks Kt Jm Jp Hm Hp R u₀)
  (hKs : ContDiff ℝ (⊤ : ℕ∞) (uncurry Ks)) (hKt : ContDiff ℝ (⊤ : ℕ∞) (uncurry Kt))
  (hJ : ContDiff ℝ (⊤ : ℕ∞) fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
  (hKsper : ∀ s t, Ks (s, t + 1) = Ks (s, t)) (hKtper : ∀ s t, Kt (s, t + 1) = Kt (s, t))
  (hJper : ∀ s t, J (s, t + 1) = J (s, t)) (hB : IsCompact B)
  (hJc : ∀ z x, ω.Compatible (J z x))

variable (hLm : LipschitzWith Lm (ω.timeDependentHamiltonianSuspension Hm))
  (hLp : LipschitzWith Lp (ω.timeDependentHamiltonianSuspension Hp))
  (hndm : ∀ y : ℝ → F, Periodic y 1 →
    (∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hm t) (y t)) t) → (∀ t, y t ∈ B) →
    IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hm hLm 0 1) (y 0))
  (hndp : ∀ y : ℝ → F, Periodic y 1 →
    (∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hp t) (y t)) t) → (∀ t, y t ∈ B) →
    IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hp hLp 0 1) (y 0))
  (hreg : ∀ E, ∀ u ∈ ω.floerCylinderSet J Ks Kt B E, Surjective (ω.floerSobolevOperator 2
    (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u))
  (hp : 2 ≤ p) (hpt : p ≠ ∞)
  {hHm : ContDiff ℝ 2 (uncurry Hm)} {hHp : ContDiff ℝ 2 (uncurry Hp)}

include hω hcyl hKs hKt hJ hKsper hKtper hJper hB hJc hndm hndp hreg hp hpt

/-- **The opposite orientation gives a continuation cylinder the opposite sign.** Let
`ω = Im ⟪·, ·⟫`. Let the Floer data be smooth, of period one in `t` and cylindrical near the ends,
with `J` compatible with `ω`, let the suspended vector fields of `H₋` and `H₊` be globally
Lipschitz, and let their one-periodic orbits in the compact set `B` be nondegenerate. Suppose that
the linearized operator on `W^{1,2}` of every finite-energy Floer cylinder in `B` is surjective.
Then reversing the orientation reverses the sign of every Floer cylinder in `B` between orbits of
the same Conley–Zehnder index. -/
theorem cylinderSign_neg_of_mem_connectingCylinderSet
    {x : ω.periodicOrbitsIn Hm B} {y : ω.periodicOrbitsIn Hp B}
    (h : ω.orbitConleyZehnderIndex hHm (periodicOrbitsIn.continuous x) =
      ω.orbitConleyZehnderIndex hHp (periodicOrbitsIn.continuous y))
    (o : CylinderOrientation ω J Ks Kt Hm Hp x y p) {u : ℝ × ℝ → F}
    (hu : u ∈ ω.connectingCylinderSet J Ks Kt B x y) :
    cylinderSign (-o) u = -cylinderSign o u := by
  obtain ⟨w, rfl⟩ := exists_asymptoticMap_of_mem_connectingCylinderSet hcyl hKs hKt hJ hKsper hKtper
    hB (fun z x _ ↦ (hJc z x).tames) (periodicOrbitsIn.hasDerivAt x) (periodicOrbitsIn.hasDerivAt y)
    hu
  obtain ⟨⟨E, hE⟩, hum, hup⟩ := mem_connectingCylinderSet.1 hu
  exact cylinderSign_neg o (bijective_floerSobolevOperator_of_mem_floerCylinderSet_of_two_le hω hcyl
    hKs hKt hJ hKsper hKtper hJper hHm hHp hB hJc hLm hLp (periodicOrbitsIn.hasDerivAt x)
    (periodicOrbitsIn.hasDerivAt y)
    (hndm _ (periodicOrbitsIn.periodic x) (periodicOrbitsIn.hasDerivAt x)
      (periodicOrbitsIn.apply_mem x))
    (hndp _ (periodicOrbitsIn.periodic y) (periodicOrbitsIn.hasDerivAt y)
      (periodicOrbitsIn.apply_mem y)) hE hum hup (hreg E _ hE) h hp hpt)

/-- For regular data, replacing the orientation for the ends `x`, `y` by its opposite negates the
entry of the integral continuation matrix at `(x, y)`. -/
theorem signedContinuationMatrix_apply_of_eq_neg
    {o o' : ∀ (x : ω.periodicOrbitsIn Hm B) (y : ω.periodicOrbitsIn Hp B),
      CylinderOrientation ω J Ks Kt Hm Hp x y p}
    {x : ω.periodicOrbitsIn Hm B} {y : ω.periodicOrbitsIn Hp B} (ho : o' x y = -o x y) :
    signedContinuationMatrix hHm hHp o' x y = -signedContinuationMatrix hHm hHp o x y := by
  by_cases h : ω.orbitConleyZehnderIndex hHm (periodicOrbitsIn.continuous x) =
      ω.orbitConleyZehnderIndex hHp (periodicOrbitsIn.continuous y)
  · rw [signedContinuationMatrix_apply_of_eq h, signedContinuationMatrix_apply_of_eq h, ho,
      ← finsum_neg_distrib]
    refine finsum_congr fun u ↦ ?_
    rw [cylinderSign_neg_of_mem_connectingCylinderSet hω hcyl hKs hKt hJ hKsper hKtper hJper hB hJc
      hLm hLp hndm hndp hreg hp hpt h (o x y) u.property, Units.val_neg]
  · rw [signedContinuationMatrix_apply_of_ne h, signedContinuationMatrix_apply_of_ne h, neg_zero]

/-- **The entries do not depend on the orientations, up to sign.** For regular data, the entries at
`(x, y)` of the integral continuation matrices of two choices of orientations are equal or
opposite. -/
theorem signedContinuationMatrix_apply_eq_or_eq_neg
    (o o' : ∀ (x : ω.periodicOrbitsIn Hm B) (y : ω.periodicOrbitsIn Hp B),
      CylinderOrientation ω J Ks Kt Hm Hp x y p)
    (x : ω.periodicOrbitsIn Hm B) (y : ω.periodicOrbitsIn Hp B) :
    signedContinuationMatrix hHm hHp o' x y = signedContinuationMatrix hHm hHp o x y ∨
      signedContinuationMatrix hHm hHp o' x y = -signedContinuationMatrix hHm hHp o x y := by
  refine (CylinderOrientation.eq_or_eq_neg hcyl (hJ.of_le (by simp)) (hKs.of_le (by simp))
    (hKt.of_le (by simp)) (o' x y) (o x y)).imp (fun ho ↦ ?_)
    (signedContinuationMatrix_apply_of_eq_neg hω hcyl hKs hKt hJ hKsper hKtper hJper hB hJc hLm hLp
      hndm hndp hreg hp hpt)
  simp only [signedContinuationMatrix, Matrix.of_apply, ho]

/-- **A sign change `σ x * τ y` of the orientations multiplies the integral continuation matrix by
diagonal matrices.** Let `σ` be a choice of a sign for every orbit of `H₋` in `B`, and `τ` one for
the orbits of `H₊`. For regular data, changing every orientation `o x y` by the sign `σ x * τ y`,
that is, reversing it when `σ x ≠ τ y`, multiplies the integral continuation matrix by the diagonal
matrix of `σ` on the left and by that of `τ` on the right.

With `TauCeti.SymplecticForm.signedFloerMatrix_eq_diagonal_mul_mul_diagonal`, for `σ` and `τ`, this
describes the effect of changing the signs of the generators of both Floer complexes. -/
theorem signedContinuationMatrix_eq_diagonal_mul_mul_diagonal
    [Fintype (ω.periodicOrbitsIn Hm B)] [DecidableEq (ω.periodicOrbitsIn Hm B)]
    [Fintype (ω.periodicOrbitsIn Hp B)] [DecidableEq (ω.periodicOrbitsIn Hp B)]
    {o o' : ∀ (x : ω.periodicOrbitsIn Hm B) (y : ω.periodicOrbitsIn Hp B),
      CylinderOrientation ω J Ks Kt Hm Hp x y p}
    (σ : ω.periodicOrbitsIn Hm B → ℤˣ) (τ : ω.periodicOrbitsIn Hp B → ℤˣ)
    (ho : ∀ x y, o' x y = if σ x = τ y then o x y else -o x y) :
    signedContinuationMatrix hHm hHp o' = diagonal (fun x ↦ (σ x : ℤ)) *
      signedContinuationMatrix hHm hHp o * diagonal fun y ↦ (τ y : ℤ) := by
  ext x y
  rw [mul_diagonal, diagonal_mul]
  have ho' := ho x y
  have hττ : (τ y : ℤ) * τ y = 1 := by rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  split_ifs at ho' with hσ
  · rw [hσ, mul_right_comm, hττ, one_mul]
    simp only [signedContinuationMatrix, Matrix.of_apply, ho']
  · rw [signedContinuationMatrix_apply_of_eq_neg hω hcyl hKs hKt hJ hKsper hKtper hJper hB hJc hLm
        hLp hndm hndp hreg hp hpt ho', Int.units_ne_iff_eq_neg.1 hσ, Units.val_neg, neg_mul,
      neg_mul, mul_right_comm, hττ, one_mul]

end Cylindrical

section Constant

/-! ### The constant homotopy -/

variable {J : ℝ → F → AlmostComplexStructure F} {H : ℝ → F → ℝ}
  (hω : ∀ v w, ω v w = (inner ℂ v w).im) (hH : ContDiff ℝ (⊤ : ℕ∞) (uncurry H))
  (hHper : Periodic H 1)
  (hJ : ContDiff ℝ 2 fun p : ℝ × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
  (hJper : Periodic J 1) (hJc : ∀ t x, ω.Compatible (J t x)) {L : ℝ≥0}
  (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
  (hnd : ∀ y : ℝ → F, Periodic y 1 →
    (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ B) →
    IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))

include hω hH hHper hJ hJper hJc hnd in
/-- **Orientations for which the stationary cylinders have sign `1`.** Let `ω = Im ⟪·, ·⟫`. Let `H`
be smooth and `J` jointly `C²`, both of period one in time, with `J` compatible with `ω` and the
suspended vector field of `H` globally Lipschitz, and let the one-periodic orbits of `H` in `B` be
nondegenerate. Then the linearized Floer operators of the data `(J_t, 0, H_t)` along the maps
between the orbits in `B` have continuous orientations for which the stationary cylinder over every
orbit has sign `1`. -/
theorem exists_forall_cylinderSign_comp_snd_eq_one (hp : 2 ≤ p) (hpt : p ≠ ∞) :
    ∃ o : ∀ x y : ω.periodicOrbitsIn H B, FloerOrientation ω H J x y p,
      ∀ x, cylinderSign (o x x) (fun z ↦ (x : ℝ → F) z.2) = 1 := by
  have hle {n : ℕ} : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  have hndw (w : ω.periodicOrbitsIn H B) := hnd _ (periodicOrbitsIn.periodic w)
    (periodicOrbitsIn.hasDerivAt w) (periodicOrbitsIn.apply_mem w)
  have o (x y : ω.periodicOrbitsIn H B) : FloerOrientation ω H J x y p :=
    (FloerOrientation.nonempty hω (hH.of_le (hle (n := 3))) hHper hJ hJper hJc hL
      (periodicOrbitsIn.hasDerivAt x) (hndw x) (periodicOrbitsIn.hasDerivAt y) (hndw y) hp hpt).some
  -- Reverse the orientations for the ends `x`, `x` that give the stationary cylinder the sign `-1`.
  classical
  refine ⟨fun x y ↦ if cylinderSign (o x x) (fun z ↦ (x : ℝ → F) z.2) = 1 then o x y else -o x y,
    fun x ↦ ?_⟩
  beta_reduce
  split_ifs with h
  · exact h
  · have hw := coe_ofOrbit (hH.of_le (hle (n := 2))) (periodicOrbitsIn.periodic x)
      (periodicOrbitsIn.hasDerivAt x)
    rw [← hw] at h ⊢
    rw [cylinderSign_neg, (Int.units_eq_one_or _).resolve_left h, neg_neg]
    have hx₂ : ContDiff ℝ 2 (x : ℝ → F) := (ω.contDiff_of_hasDerivAt_hamiltonianVectorField
      (n := ⊤) hH (periodicOrbitsIn.hasDerivAt x)).of_le (hle (n := 2))
    exact hw ▸ (ω.isInvertible_floerSobolevOperator_of_isNondegenerateFixedPt_of_compatible hL
      (hH.of_le (hle (n := 3))) hHper (periodicOrbitsIn.hasDerivAt x)
      (periodicOrbitsIn.periodic x) (J := J) (J₀ := AlmostComplexStructure.ofComplexModule F)
      (ω.apply_ofComplexModule_eq_inner hω) (Φ := ContinuousLinearEquiv.refl ℝ F)
      (fun v ↦ by simp [AlmostComplexStructure.ofComplexModule_apply]) (fun v w ↦ by simp [hω])
      (fun t ↦ hJc _ _) (hJ.comp (contDiff_id.prodMk hx₂))
      (fun t ↦ by simp only [hJper t, periodicOrbitsIn.periodic x t]) hp hpt (hndw x)).bijective

variable [DecidableEq (ω.periodicOrbitsIn H B)]
  (hreg : ∀ y₀ y₁ v, ω.IsConnectingTrajectory H J B y₀ y₁ v →
    (∃ s t, v (s, t) ≠ v (0, t)) → Surjective (ω.floerSobolevOperator 2
      (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ H w.2) v))
  {hH₀ hH₁ : ContDiff ℝ 2 (uncurry H)}
  (o : ∀ x y : ω.periodicOrbitsIn H B, FloerOrientation ω H J x y p)

include hω hH hHper hJ hJper hJc hnd hreg

/-- **The integral continuation map of a constant homotopy is diagonal.** Let `ω = Im ⟪·, ·⟫`. Let
`H` be smooth and `J` jointly `C²`, both of period one in time, with `J` compatible with `ω` and the
suspended vector field of `H` globally Lipschitz, and let the one-periodic orbits of `H` in `B` be
nondegenerate. Suppose that the linearized operator on `W^{1,2}` of every nonstationary connecting
trajectory in `B` is surjective. Then the integral continuation matrix of the data `(J_t, 0, H_t)`
is diagonal, and its entry at `(x, x)` is the sign of the stationary cylinder `(s, t) ↦ x(t)`. -/
theorem signedContinuationMatrix_comp_snd_eq_diagonal :
    signedContinuationMatrix hH₀ hH₁ o =
      diagonal fun x ↦ (cylinderSign (o x x) (fun z ↦ (x : ℝ → F) z.2) : ℤ) := by
  ext x y
  by_cases hxy : x = y
  · -- From an orbit to itself there is only the stationary cylinder.
    subst hxy
    rw [diagonal_apply_eq, signedContinuationMatrix_apply_of_eq rfl,
      connectingCylinderSet_comp_snd_self hω hH hHper hJ hJper hJc hL hnd hreg x]
    exact finsum_unique _
  · -- A nonzero entry keeps the loop.
    rw [diagonal_apply_ne _ hxy]
    by_contra hne
    exact hxy (Subtype.ext (coe_eq_coe_of_signedContinuationMatrix_comp_snd_ne_zero hne))

/-- **The integral continuation map of a constant homotopy is the identity exactly when the
stationary cylinders have sign `1`**, under the hypotheses of
`TauCeti.SymplecticForm.signedContinuationMatrix_comp_snd_eq_diagonal`. Orientations with this
property exist by `TauCeti.SymplecticForm.exists_forall_cylinderSign_comp_snd_eq_one`. -/
theorem signedContinuationMatrix_comp_snd_eq_one_iff :
    signedContinuationMatrix hH₀ hH₁ o = 1 ↔
      ∀ x, cylinderSign (o x x) (fun z ↦ (x : ℝ → F) z.2) = 1 := by
  rw [signedContinuationMatrix_comp_snd_eq_diagonal hω hH hHper hJ hJper hJc hL hnd hreg,
    ← diagonal_one, diagonal_injective.eq_iff, funext_iff]
  exact forall_congr' fun x ↦ Units.val_eq_one

end Constant

end Regular

end TauCeti.SymplecticForm
