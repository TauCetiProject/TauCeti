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
import TauCeti.Analysis.Matrix.Ultra.Basic

/-!
# Coordinate lattices and Auerbach bases

The existing `TauCeti.IsCoordinateIntegralAt` predicate describes vectors whose coordinate images
have norm at most one. For a finite-dimensional subspace, an Auerbach basis makes the coordinate
functionals of a suitable subset dual to this basis, with all its vectors coordinate-integral.
Over an ultrametric normed field, a subspace endomorphism preserving the existing
`TauCeti.coordinateIntegralLattice` has determinant norm at most one.

## Main results

* `RingHom.exists_auerbachBasis_submodule_coord`: a basis and dual coordinate functionals on a
  subspace.
* `RingHom.norm_det_le_one_of_preserves_coordinateIntegralLattice`: determinant bound for a map
  that preserves the lattice on the subspace.
* `RingHom.norm_det_le_inv_of_norm_det_comp_le_one`: determinant bound from a determinant norm
  lower bound on `Λ` and `‖place (det (Λ ∘ T))‖ ≤ 1`.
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

/-- An endomorphism preserving the local coordinate lattice on a subspace has determinant norm at
most one. No basis of the subspace needs to be supplied. -/
theorem norm_det_le_one_of_preserves_coordinateIntegralLattice {ι : Type u} {𝕜 : Type*}
    {E : Type v} {K : Type w} [Field 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [FiniteDimensional 𝕜 E] [NormedField K] [IsUltrametricDist K]
    (place : 𝕜 →+* K) (b : Module.Basis ι 𝕜 E) (Z : Submodule 𝕜 E) (T : Module.End 𝕜 Z)
    (hT : ∀ x : Z, (x : E) ∈ coordinateIntegralLattice place b →
      ((T x : Z) : E) ∈ coordinateIntegralLattice place b) :
    ‖place (LinearMap.det T)‖ ≤ 1 := by
  classical
  obtain ⟨a, z, hdual, hz⟩ := exists_auerbachBasis_submodule_coord place b Z
  have hTz (k) : ((T (z k) : Z) : E) ∈ coordinateIntegralLattice place b :=
    hT (z k) (mem_coordinateIntegralLattice.mpr (hz k))
  have hcoordmap (i) : z.coord i = (b.coord (a i)).comp Z.subtype := by
    apply z.ext
    intro k
    simp [Module.Basis.coord_apply, hdual, Finsupp.single_apply]
  have hcoord (i k) : z.repr (T (z k)) i = b.repr ((T (z k) : Z) : E) (a i) := by
    have h := DFunLike.congr_fun (hcoordmap i) (T (z k))
    simpa only [Module.Basis.coord_apply, LinearMap.comp_apply, Submodule.coe_subtype] using h
  rw [← LinearMap.det_toMatrix z T, RingHom.map_det]
  have hM (i k) : ‖(place.mapMatrix (LinearMap.toMatrix z z T)) i k‖ ≤ 1 := by
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, LinearMap.toMatrix_apply, hcoord]
    exact (isCoordinateIntegralAt_def.mp (mem_coordinateIntegralLattice.mp (hTz k))) (a i)
  simpa only [Finset.prod_const_one] using
    Matrix.norm_det_le_prod_of_norm_le (c := fun _ ↦ 1) hM

/-- If `‖place (det (Λ ∘ T))‖ ≤ 1` and `c ≤ ‖place (det Λ)‖` with `0 < c`, then
`‖place (det T)‖ ≤ c⁻¹`. -/
theorem norm_det_le_inv_of_norm_det_comp_le_one {𝕜 E K : Type*} [CommRing 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [SeminormedRing K] [NormMulClass K] (place : 𝕜 →+* K) {T Λ : Module.End 𝕜 E}
    {c : ℝ} (hc : 0 < c) (hdet : c ≤ ‖place (LinearMap.det Λ)‖)
    (hcomp : ‖place (LinearMap.det (Λ ∘ₗ T))‖ ≤ 1) :
    ‖place (LinearMap.det T)‖ ≤ c⁻¹ := by
  rw [LinearMap.det_comp, map_mul, norm_mul] at hcomp
  have hmul := (mul_le_mul_of_nonneg_right hdet (norm_nonneg _)).trans hcomp
  rwa [← le_div_iff₀' hc, one_div] at hmul

/-- If an auxiliary operator `Λ` with determinant norm at least `c > 0` clears `T` into the
local coordinate lattice on `Z`, then `‖place (det T)‖ ≤ c⁻¹`. -/
theorem norm_det_le_inv_of_comp_preserves_coordinateIntegralLattice {ι : Type u} {𝕜 : Type*}
    {E : Type v} {K : Type w} [Field 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [FiniteDimensional 𝕜 E] [NormedField K] [IsUltrametricDist K]
    (place : 𝕜 →+* K) (b : Module.Basis ι 𝕜 E) (Z : Submodule 𝕜 E) (T Λ : Module.End 𝕜 Z)
    {c : ℝ} (hc : 0 < c)
    (hdet : c ≤ ‖place (LinearMap.det Λ)‖)
    (hcomp : ∀ z : Z, (z : E) ∈ coordinateIntegralLattice place b →
      ((Λ (T z) : Z) : E) ∈ coordinateIntegralLattice place b) :
    ‖place (LinearMap.det T)‖ ≤ c⁻¹ :=
  place.norm_det_le_inv_of_norm_det_comp_le_one hc hdet <|
    norm_det_le_one_of_preserves_coordinateIntegralLattice place b Z (Λ ∘ₗ T) hcomp

end RingHom
