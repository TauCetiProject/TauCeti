/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.Bases.Auerbach
public import TauCeti.Analysis.Normed.Ring.CoordinateIntegral

/-!
# Coordinate lattices and Auerbach bases

The existing `TauCeti.IsCoordinateIntegralAt` predicate describes vectors whose coordinate images
have norm at most one. For a finite-dimensional subspace, an Auerbach basis makes the coordinate
functionals of a suitable subset dual to this basis, with all its vectors coordinate-integral.

## Main results

* `RingHom.exists_auerbachBasis_submodule_coord`: a basis and dual coordinate functionals on a
  subspace.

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

end RingHom
