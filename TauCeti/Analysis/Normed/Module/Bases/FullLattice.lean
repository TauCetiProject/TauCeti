/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Lattice.ValuationRing
public import TauCeti.Analysis.Normed.Ring.IntegralScalars
import TauCeti.Analysis.Normed.Module.Bases.CoordinateLattice

/-!
# Full lattices over the integral scalars of a place

Let `place : 𝕜 →+* K` be a ring homomorphism from a field `𝕜` into an ultrametric normed field `K`,
with valuation ring `𝒪 = place.integralScalarSubring` of elements `a ∈ 𝕜` satisfying
`‖place a‖ ≤ 1`. Every full `𝒪`-lattice `L` in a `𝕜`-vector space `E` is free of finite rank over
`𝒪` (`Submodule.IsLattice.free_of_valuationRing`), and extending an `𝒪`-basis of `L` to `E`
expresses `L` as the coordinate-integral submodule `TauCeti.coordinateIntegralSubmodule place b`
of a finite `𝕜`-basis `b` of `E`.

This bridges basis-dependent coordinate-lattice theorems to arbitrary full `𝒪`-lattices (such as
gauge-based lattices of integral algebraic modular forms):

* `RingHom.exists_basis_coordinateIntegralSubmodule_eq`: every full `𝒪`-lattice is the
  coordinate-integral submodule of a finite `𝕜`-basis of `E`.
* `RingHom.exists_smul_mem_fullLattice_maximal`: every nonzero vector `x ∈ E` has a nonzero scalar
  multiple `c • x ∈ L` that is maximal in `L` at `place` (`α • c • x ∈ L → ‖place α‖ ≤ 1`).
* `RingHom.norm_det_le_one_of_preserves_fullLattice`: an endomorphism of a subspace `Z ≤ E`
  preserving `L` on `Z` has determinant norm at most `1` at `place`.
* `RingHom.norm_det_le_inv_of_comp_preserves_fullLattice`: if `Λ` has determinant norm at least
  `c > 0` and `Λ ∘ T` preserves `L` on `Z`, then `‖place (det T)‖ ≤ c⁻¹`.

## Attribution

Adapted from `New.DescentPair.exists_smul_mem_integralForms_maximal` and
`New.Data.IsComparisonOperator.norm_padic_det_liftCompression_le` in
`src/New/OneLift/LiftVolumeHeight.lean` of
[leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis)
(commit `bc0e48a9c6`, Apache 2.0, descended from `lsernau/grh-lean`, Copyright 2026 Anthropic, PBC).
-/

public section

open Module TauCeti

namespace RingHom

variable {𝕜 E K : Type*} [Field 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [NormedField K] [IsUltrametricDist K]

/-- Every full lattice over the integral scalars `place.integralScalarSubring` is the
coordinate-integral submodule of a finite `𝕜`-basis of `E`. -/
theorem exists_basis_coordinateIntegralSubmodule_eq (place : 𝕜 →+* K)
    (L : Submodule place.integralScalarSubring E) [L.IsFullLattice 𝕜] :
    ∃ b : Basis (Fin (finrank 𝕜 E)) 𝕜 E, coordinateIntegralSubmodule place b = L := by
  have := Submodule.IsLattice.free_of_valuationRing 𝕜 L
  have : Module.Finite place.integralScalarSubring L :=
    Module.Finite.of_fg (Submodule.IsLattice.fg 𝕜 L)
  let b₀ := Module.Free.chooseBasis place.integralScalarSubring L
  let b := b₀.extendOfIsFullLattice 𝕜
  have : _root_.Finite (Module.Free.ChooseBasisIndex place.integralScalarSubring L) :=
    Module.Finite.finite_basis b₀
  let := Fintype.ofFinite (Module.Free.ChooseBasisIndex place.integralScalarSubring L)
  let e := Fintype.equivFinOfCardEq (by rw [← Module.finrank_eq_card_basis b])
  refine ⟨b.reindex e, ?_⟩
  rw [coordinateIntegralSubmodule_eq_span, Basis.coe_reindex, e.symm.surjective.range_comp,
    b₀.span_range_extendOfIsFullLattice (K := 𝕜)]

/-- Every nonzero vector `x` in a `𝕜`-vector space with a full `place.integralScalarSubring`-lattice
`L` can be scaled to valuation `0` at `place`: there is `c ≠ 0` such that `c • x ∈ L`, and
`α • c • x ∈ L` implies `‖place α‖ ≤ 1`. -/
theorem exists_smul_mem_fullLattice_maximal (place : 𝕜 →+* K)
    (L : Submodule place.integralScalarSubring E) [L.IsFullLattice 𝕜] {x : E} (hx : x ≠ 0) :
    ∃ c : 𝕜, c ≠ 0 ∧ c • x ∈ L ∧ ∀ α : 𝕜, α • c • x ∈ L → ‖place α‖ ≤ 1 := by
  obtain ⟨b, hb⟩ := place.exists_basis_coordinateIntegralSubmodule_eq L
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin (finrank 𝕜 E), b.repr x i ≠ 0 := by
    by_contra! h
    exact hx (b.repr.injective (by ext i; simpa using h i))
  have : Nonempty (Fin (finrank 𝕜 E)) := ⟨i₀⟩
  obtain ⟨i, hmax⟩ := _root_.Finite.exists_max fun j : Fin (finrank 𝕜 E) ↦ ‖place (b.repr x j)‖
  have hi_pos : 0 < ‖place (b.repr x i)‖ :=
    lt_of_lt_of_le (norm_pos_iff.mpr (map_ne_zero_iff place place.injective |>.mpr hi₀)) (hmax i₀)
  have hi_ne : b.repr x i ≠ 0 := fun h ↦ by simp [h] at hi_pos
  refine ⟨(b.repr x i)⁻¹, inv_ne_zero hi_ne, ?_, fun α hα ↦ ?_⟩
  · rw [← hb, mem_coordinateIntegralSubmodule, isCoordinateIntegralAt_def]
    intro j
    rw [map_smul, smul_apply, smul_eq_mul, map_mul, map_inv₀, norm_mul, norm_inv,
      ← div_eq_inv_mul]
    exact (div_le_one hi_pos).mpr (hmax j)
  · rw [← hb, mem_coordinateIntegralSubmodule, isCoordinateIntegralAt_def] at hα
    have hi := hα i
    rw [map_smul, map_smul, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      inv_mul_cancel₀ hi_ne, mul_one] at hi
    exact hi

/-- An endomorphism of a subspace `Z ≤ E` preserving a full `place.integralScalarSubring`-lattice
`L` on `Z` has determinant norm at most `1` at `place`. -/
theorem norm_det_le_one_of_preserves_fullLattice (place : 𝕜 →+* K)
    (L : Submodule place.integralScalarSubring E) [L.IsFullLattice 𝕜]
    (Z : Submodule 𝕜 E) (T : Module.End 𝕜 Z)
    (hT : ∀ x : Z, (x : E) ∈ L → ((T x : Z) : E) ∈ L) :
    ‖place (LinearMap.det T)‖ ≤ 1 := by
  obtain ⟨b, hb⟩ := place.exists_basis_coordinateIntegralSubmodule_eq L
  have : FiniteDimensional 𝕜 E := Module.Finite.of_basis b
  refine place.norm_det_le_one_of_preserves_coordinateIntegralLattice b Z T fun x hx ↦ ?_
  rw [mem_coordinateIntegralLattice, ← mem_coordinateIntegralSubmodule, hb] at hx ⊢
  exact hT x hx

/-- If an auxiliary operator `Λ` with determinant norm at least `c > 0` clears `T` into a full
`place.integralScalarSubring`-lattice `L` on `Z`, then `‖place (det T)‖ ≤ c⁻¹`. -/
theorem norm_det_le_inv_of_comp_preserves_fullLattice (place : 𝕜 →+* K)
    (L : Submodule place.integralScalarSubring E) [L.IsFullLattice 𝕜]
    (Z : Submodule 𝕜 E) (T Λ : Module.End 𝕜 Z) {c : ℝ} (hc : 0 < c)
    (hdet : c ≤ ‖place (LinearMap.det Λ)‖)
    (hcomp : ∀ z : Z, (z : E) ∈ L → ((Λ (T z) : Z) : E) ∈ L) :
    ‖place (LinearMap.det T)‖ ≤ c⁻¹ := by
  obtain ⟨b, hb⟩ := place.exists_basis_coordinateIntegralSubmodule_eq L
  have : FiniteDimensional 𝕜 E := Module.Finite.of_basis b
  refine place.norm_det_le_inv_of_comp_preserves_coordinateIntegralLattice b Z T Λ hc hdet
    fun z hz ↦ ?_
  rw [mem_coordinateIntegralLattice, ← mem_coordinateIntegralSubmodule, hb] at hz ⊢
  exact hcomp z hz

end RingHom
