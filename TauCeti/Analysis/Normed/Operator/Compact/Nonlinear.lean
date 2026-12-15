/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-!
# Compact nonlinear maps

A map `N : X → Y` between normed spaces is compact if it is continuous and sends bounded sets to
relatively compact sets (`TauCeti.IsCompactMap`). For continuous linear maps this is Mathlib's
`IsCompactOperator` (`TauCeti.isCompactMap_iff_isCompactOperator`).

## Main definitions

* `TauCeti.IsCompactMap N`: `N` is continuous and maps bounded sets to relatively compact sets.

## Main results

* `IsCompactOperator.isCompactMap`, `TauCeti.isCompactMap_iff_isCompactOperator`: a continuous
  linear map is a compact map exactly when it is a compact operator.
* `TauCeti.isCompactMap_const`, `TauCeti.IsCompactMap.add`,
  `TauCeti.IsCompactMap.continuous_comp`: constants, sums of compact maps, and compositions of a
  compact map with a continuous map applied afterwards are compact maps.
* `TauCeti.IsCompactMap.isCompactOperator_fderiv`: the derivative of a compact map with values in
  a Banach space is a compact operator.

## References

* M. T. Nakao, M. Plum and Y. Watanabe, *Numerical Verification Methods and Computer-Assisted
  Proofs for Partial Differential Equations*, Springer, 2019, Definition 12.3, p. 425 (compact
  maps), and p. 182 (the derivative of a compact map is compact).
-/

public section

open Metric Set Filter Topology

namespace TauCeti

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y] [NormedAddCommGroup Z]

/-- A compact map: continuous, and sending bounded sets to relatively compact sets. -/
def IsCompactMap (N : X → Y) : Prop :=
  Continuous N ∧ ∀ s : Set X, Bornology.IsBounded s → IsCompact (closure (N '' s))

/-- Unfolding `IsCompactMap`. -/
theorem isCompactMap_iff {N : X → Y} :
    IsCompactMap N ↔
      Continuous N ∧ ∀ s : Set X, Bornology.IsBounded s → IsCompact (closure (N '' s)) :=
  Iff.rfl

namespace IsCompactMap

variable {N : X → Y}

/-- A compact map is continuous. -/
theorem continuous (hN : IsCompactMap N) : Continuous N :=
  hN.1

/-- A compact map sends bounded sets to sets with compact closure. -/
theorem isCompact_closure_image (hN : IsCompactMap N) {s : Set X}
    (hs : Bornology.IsBounded s) : IsCompact (closure (N '' s)) :=
  hN.2 s hs

/-- The sum of two compact maps is compact. -/
theorem add {N₁ N₂ : X → Y} (h₁ : IsCompactMap N₁) (h₂ : IsCompactMap N₂) :
    IsCompactMap (N₁ + N₂) := by
  refine ⟨h₁.continuous.add h₂.continuous, fun s hs ↦
    ((h₁.isCompact_closure_image hs).add (h₂.isCompact_closure_image hs)).closure_of_subset ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact add_mem_add (subset_closure (mem_image_of_mem N₁ hx))
    (subset_closure (mem_image_of_mem N₂ hx))

/-- Applying a continuous map after a compact map gives a compact map. -/
theorem continuous_comp (hN : IsCompactMap N) {f : Y → Z} (hf : Continuous f) :
    IsCompactMap (f ∘ N) := by
  refine ⟨hf.comp hN.continuous, fun s hs ↦
    ((hN.isCompact_closure_image hs).image hf).closure_of_subset ?_⟩
  rw [image_comp]
  exact image_mono subset_closure

variable [NormedSpace ℝ X] [NormedSpace ℝ Y]

/-- **Derivatives of compact maps are compact.** If a compact map `N` into a Banach space has
derivative `N'` at `ω`, then `N'` is a compact operator. -/
theorem isCompactOperator_fderiv [CompleteSpace Y] (hN : IsCompactMap N) {ω : X}
    {N' : X →L[ℝ] Y} (hN' : HasFDerivAt N N' ω) : IsCompactOperator N' := by
  -- On the unit ball, `N'` is uniformly within `ε` of the difference quotients
  -- `(N(ω + ρ x) - N ω) / ρ` for small `ρ`, which form a totally bounded set.
  refine (isCompactOperator_iff_exists_mem_nhds_isCompact_closure_image _).2
    ⟨ball 0 1, ball_mem_nhds _ one_pos, ?_⟩
  refine TotallyBounded.isCompact_of_isClosed ?_ isClosed_closure
  refine TotallyBounded.closure (Metric.totallyBounded_iff.2 fun ε hε ↦ ?_)
  obtain ⟨ρ, hρ, hrem⟩ := Metric.eventually_nhds_iff_ball.1
    ((hasFDerivAt_iff_isLittleO_nhds_zero.1 hN').def (half_pos hε))
  -- the difference quotients on the ball of radius `ρ` form a totally bounded set
  set q : Y → Y := fun y ↦ ρ⁻¹ • (y - N ω)
  have hq : UniformContinuous q :=
    (uniformContinuous_id.sub uniformContinuous_const).const_smul ρ⁻¹
  have htb : TotallyBounded (q '' (N '' ball ω ρ)) :=
    ((hN.isCompact_closure_image isBounded_ball).totallyBounded.subset subset_closure).image hq
  obtain ⟨t, ht, hcover⟩ := Metric.totallyBounded_iff.1 htb (ε / 2) (half_pos hε)
  refine ⟨t, ht, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hx1 : ‖x‖ < 1 := by simpa using hx
  have hρx : ρ • x ∈ ball (0 : X) ρ := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hρ.le]
    exact mul_lt_of_lt_one_right hρ hx1
  have hmem : q (N (ω + ρ • x)) ∈ q '' (N '' ball ω ρ) :=
    mem_image_of_mem q (mem_image_of_mem N (by simpa using hρx))
  obtain ⟨y, hy, hdist⟩ := mem_iUnion₂.1 (hcover hmem)
  refine mem_iUnion₂.2 ⟨y, hy, ?_⟩
  -- `N' x - q (N (ω + ρ x)) = -ρ⁻¹ (N (ω + ρ x) - N ω - N' (ρ x))`
  have hclose : dist (N' x) (q (N (ω + ρ • x))) < ε / 2 := by
    have heq : N' x - q (N (ω + ρ • x)) = -(ρ⁻¹ • (N (ω + ρ • x) - N ω - N' (ρ • x))) := by
      simp only [q, map_smul, smul_sub, inv_smul_smul₀ hρ.ne']
      abel
    rw [dist_eq_norm, heq, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hρ.le)]
    have hb := hrem (ρ • x) hρx
    rw [norm_smul, Real.norm_of_nonneg hρ.le] at hb
    calc ρ⁻¹ * ‖N (ω + ρ • x) - N ω - N' (ρ • x)‖ ≤ ρ⁻¹ * (ε / 2 * (ρ * ‖x‖)) :=
          mul_le_mul_of_nonneg_left hb (inv_nonneg.2 hρ.le)
      _ = ε / 2 * ‖x‖ := by field_simp
      _ < ε / 2 := mul_lt_of_lt_one_right (half_pos hε) hx1
  rw [mem_ball] at hdist ⊢
  linarith [dist_triangle (N' x) (q (N (ω + ρ • x))) y]

end IsCompactMap

/-- A constant map is compact. -/
theorem isCompactMap_const (y : Y) : IsCompactMap fun _ : X ↦ y :=
  ⟨continuous_const, fun _ _ ↦ isCompact_singleton.closure_of_subset
    (image_subset_iff.2 fun _ _ ↦ rfl)⟩

section Linear

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 X] [NormedSpace 𝕜 Y]

/-- A continuous linear map that is a compact operator is a compact map. -/
theorem _root_.IsCompactOperator.isCompactMap {f : X →L[𝕜] Y} (hf : IsCompactOperator f) :
    IsCompactMap f :=
  ⟨f.continuous, fun _ hs ↦ hf.isCompact_closure_image_of_bounded (f := (f : X →ₗ[𝕜] Y)) hs⟩

/-- A continuous linear map is a compact map exactly when it is a compact operator. -/
theorem isCompactMap_iff_isCompactOperator {f : X →L[𝕜] Y} :
    IsCompactMap f ↔ IsCompactOperator f :=
  ⟨fun hf ↦ (isCompactOperator_iff_exists_mem_nhds_isCompact_closure_image f).2
    ⟨ball 0 1, ball_mem_nhds 0 one_pos, hf.isCompact_closure_image isBounded_ball⟩,
    fun hf ↦ hf.isCompactMap⟩

end Linear

end TauCeti
