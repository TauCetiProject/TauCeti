/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.LinearAlgebra.Determinant
public import TauCeti.Analysis.Normed.Module.Bases.Auerbach
public import TauCeti.Analysis.Normed.Ring.CoordinateIntegral
import TauCeti.Analysis.Matrix.DeterminantBound
import TauCeti.LinearAlgebra.Finsupp.Supported

/-!
# Coordinate lattices and Auerbach bases

The existing `TauCeti.IsCoordinateIntegralAt` predicate describes vectors whose coordinate images
have norm at most one. For a finite-dimensional subspace, an Auerbach basis makes the coordinate
functionals of a suitable subset dual to this basis, with all its vectors coordinate-integral.
An endomorphism preserving the unit bounds of a compact separating family has determinant
norm at most one. The coordinate lattice of a subspace is the finite-coordinate case.

## Main results

* `RingHom.exists_auerbachBasis_submodule_coord`: a basis and dual coordinate functionals on a
  subspace.
* `RingHom.norm_det_le_one_of_preserves_eval_unitBall`: determinant bound for a map preserving
  the simultaneous unit bounds of a compact separating family.
* `RingHom.norm_det_le_one_of_preserves_coordinateIntegralLattice`: determinant bound for a map
  that preserves the lattice on the subspace.
* `RingHom.norm_det_le_inv_of_comp_preserves_coordinateIntegralLattice`: determinant bound when
  composition with an auxiliary endomorphism preserves the lattice.

## References

* L. Sernau, `lsernau/grh-lean` at commit `72fead1`, `New/OneLift/LiftVolumeHeight.lean`.
-/

public section

namespace RingHom

universe u v w

open TauCeti

/-- A finite family of restricted coordinate functionals has an Auerbach basis whose vectors are
coordinate-integral at `place`. -/
theorem exists_auerbachBasis_submodule_coord {ι : Type u} {𝕜 : Type*} {E : Type v} {K : Type w}
    [Field 𝕜] [AddCommGroup E] [Module 𝕜 E] [FiniteDimensional 𝕜 E] [NormedField K]
    (place : 𝕜 →+* K) (b : Module.Basis ι 𝕜 E) (Z : Submodule 𝕜 E) :
    ∃ (a : Fin (Module.finrank 𝕜 Z) → ι)
      (z : Module.Basis (Fin (Module.finrank 𝕜 Z)) 𝕜 Z),
      (∀ i k, b.repr ((z k : Z) : E) (a i) = if i = k then 1 else 0) ∧
      ∀ k, IsCoordinateIntegralAt place b ((z k : Z) : E) := by
  classical
  let : _root_.Finite ι := Module.Finite.finite_basis b
  let : TopologicalSpace ι := ⊥
  let : DiscreteTopology ι := ⟨rfl⟩
  let : CompactSpace ι := inferInstance
  let ℓ : ι → Module.Dual 𝕜 Z := fun j ↦ (b.coord j).comp Z.subtype
  have hsep : ∀ v : Z, (∀ j, ℓ j v = 0) → v = 0 := by
    intro v hv
    apply Subtype.ext
    apply b.repr.injective
    ext j
    simpa [ℓ, Module.Basis.coord_apply] using hv j
  obtain ⟨a, z, hdual, hz⟩ := place.exists_auerbachBasis ℓ
    (fun _ ↦ continuous_of_discreteTopology) hsep
  exact ⟨a, z, by simpa [ℓ, Module.Basis.coord_apply] using hdual,
    fun k ↦ isCoordinateIntegralAt_def.mpr fun j ↦ by
      simpa [ℓ, Module.Basis.coord_apply] using hz j k⟩

/-- An endomorphism preserving the simultaneous unit bounds of a compact separating family
of linear forms has determinant norm at most one. In an Auerbach basis all powers of the
endomorphism have entries bounded by one. The determinant bound on the powers then gives the
bound on the original determinant. -/
theorem norm_det_le_one_of_preserves_eval_unitBall {ι E 𝕜 K : Type*}
    [Field 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [NormedField K] [TopologicalSpace ι] [CompactSpace ι]
    (place : 𝕜 →+* K) (ℓ : ι → Module.Dual 𝕜 E)
    (hcont : ∀ x : E, Continuous fun i ↦ place (ℓ i x))
    (hsep : ∀ x : E, (∀ i, ℓ i x = 0) → x = 0) (T : Module.End 𝕜 E)
    (hT : ∀ x : E, (∀ i, ‖place (ℓ i x)‖ ≤ 1) → ∀ i, ‖place (ℓ i (T x))‖ ≤ 1) :
    ‖place (LinearMap.det T)‖ ≤ 1 := by
  classical
  by_cases hfinite : ¬ Module.Finite 𝕜 E
  · simp [LinearMap.det_eq_one_of_not_module_finite hfinite T]
  let : Module.Finite 𝕜 E := not_not.mp hfinite
  obtain ⟨a, z, hdual, hz⟩ := place.exists_auerbachBasis ℓ hcont hsep
  have hcoord (i) : z.coord i = ℓ (a i) := by
    apply z.ext
    intro k
    simp [Module.Basis.coord_apply, hdual, Finsupp.single_apply]
  have hentry (n : ℕ) (i k) : ‖(place.mapMatrix (LinearMap.toMatrix z z (T ^ n))) i k‖ ≤ 1 := by
    have hiter : ∀ j, ‖place (ℓ j ((T ^ n) (z k)))‖ ≤ 1 := by
      induction n with
      | zero => simpa using fun j ↦ hz j k
      | succ n ih =>
        rw [pow_succ']
        exact hT _ ih
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, LinearMap.toMatrix_apply]
    change ‖place (z.coord i ((T ^ n) (z k)))‖ ≤ 1
    rw [hcoord]
    exact hiter (a i)
  by_contra! h
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((Module.finrank 𝕜 E).factorial : ℝ) h
  have hbound := Matrix.norm_det_le_factorial_mul_pow (hentry n)
  rw [← RingHom.map_det, LinearMap.det_toMatrix, map_pow, map_pow, norm_pow] at hbound
  exact hn.not_ge (by simpa using hbound)

/-- An endomorphism preserving the local coordinate lattice on a subspace has determinant norm at
most one. For a finite-dimensional subspace, only finitely many ambient coordinates are needed. -/
theorem norm_det_le_one_of_preserves_coordinateIntegralLattice {ι : Type u} {𝕜 : Type*}
    {E : Type v} {K : Type w} [Field 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [NormedField K] [IsUltrametricDist K]
    (place : 𝕜 →+* K) (b : Module.Basis ι 𝕜 E) (Z : Submodule 𝕜 E) (T : Module.End 𝕜 Z)
    (hT : ∀ x : Z, (x : E) ∈ coordinateIntegralLattice place b →
      ((T x : Z) : E) ∈ coordinateIntegralLattice place b) :
    ‖place (LinearMap.det T)‖ ≤ 1 := by
  classical
  by_cases hfinite : ¬ Module.Finite 𝕜 Z
  · simp [LinearMap.det_eq_one_of_not_module_finite hfinite T]
  let : Module.Finite 𝕜 Z := not_not.mp hfinite
  obtain ⟨s, hs⟩ := (b.repr.toLinearMap.comp Z.subtype).exists_finset_support_subset
  have hzero (x : Z) (i : ι) (hi : i ∉ s) : b.repr (x : E) i = 0 :=
    Finsupp.notMem_support_iff.mp fun h ↦ hi (hs x h)
  let : TopologicalSpace ↥s := ⊥
  let : DiscreteTopology ↥s := ⟨rfl⟩
  let : CompactSpace ↥s := inferInstance
  let ℓ : s → Module.Dual 𝕜 Z := fun i ↦ (b.coord (i : ι)).comp Z.subtype
  have hsep : ∀ x : Z, (∀ i, ℓ i x = 0) → x = 0 := by
    intro x hx
    apply Subtype.ext
    apply b.repr.injective
    ext i
    rw [Submodule.coe_zero, map_zero]
    change b.repr (x : E) i = 0
    by_cases hi : i ∈ s
    · simpa [ℓ, Module.Basis.coord_apply] using hx ⟨i, hi⟩
    · exact hzero x i hi
  refine place.norm_det_le_one_of_preserves_eval_unitBall ℓ
    (fun _ ↦ continuous_of_discreteTopology) hsep T ?_
  intro x hx i
  have hx' : (x : E) ∈ coordinateIntegralLattice place b :=
    mem_coordinateIntegralLattice.mpr (isCoordinateIntegralAt_def.mpr fun j ↦ by
      by_cases hj : j ∈ s
      · simpa [ℓ, Module.Basis.coord_apply] using hx ⟨j, hj⟩
      · simp [hzero x j hj])
  simpa [ℓ, Module.Basis.coord_apply] using
    (isCoordinateIntegralAt_def.mp (mem_coordinateIntegralLattice.mp (hT x hx'))) (i : ι)

/-- If an auxiliary operator `Λ` with determinant norm at least `c > 0` clears `T` into the
local coordinate lattice on `Z`, then `‖place (det T)‖ ≤ c⁻¹`. -/
theorem norm_det_le_inv_of_comp_preserves_coordinateIntegralLattice {ι : Type u} {𝕜 : Type*}
    {E : Type v} {K : Type w} [Field 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [NormedField K] [IsUltrametricDist K]
    (place : 𝕜 →+* K) (b : Module.Basis ι 𝕜 E) (Z : Submodule 𝕜 E) (T Λ : Module.End 𝕜 Z)
    {c : ℝ} (hc : 0 < c)
    (hdet : c ≤ ‖place (LinearMap.det Λ)‖)
    (hcomp : ∀ z : Z, (z : E) ∈ coordinateIntegralLattice place b →
      ((Λ (T z) : Z) : E) ∈ coordinateIntegralLattice place b) :
    ‖place (LinearMap.det T)‖ ≤ c⁻¹ := by
  have hle : ‖place (LinearMap.det (Λ ∘ₗ T))‖ ≤ 1 :=
    norm_det_le_one_of_preserves_coordinateIntegralLattice place b Z (Λ ∘ₗ T) hcomp
  rw [LinearMap.det_comp, map_mul, norm_mul] at hle
  have hmul := (mul_le_mul_of_nonneg_right hdet (norm_nonneg _)).trans hle
  rwa [← le_div_iff₀' hc, one_div] at hmul

end RingHom
