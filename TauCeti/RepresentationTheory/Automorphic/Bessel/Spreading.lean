/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.NearIsometry.SecondMoment
public import TauCeti.RepresentationTheory.Subrepresentation.ProjectedTranslate

/-!
# Spreading from normalized Bessel compression moments

The compression second moment is estimated on a normalized coordinate space, before projecting
onto the good subspace. The near-isometry estimate is instead for the projected map. Together
they bound the preimage dimension of any target subspace under one translate of the original
Poincaré map. Neither the source coordinate equivalence nor nonzero scalar normalization affects
this preimage bound, so the resulting spreading estimate can be used to select a small spanning
family of unnormalized translates.

The estimates are those of `New.Data.isSpread_goodPoincare` in
`New/Spanning/SecondMoment/SpanningTheorem.lean` of [lsernau/grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh
-/

public section

open Module LinearMap TauCeti.UnitarilyInvariantSeminorm

namespace TauCeti

variable {𝕜 V S T G : Type*} [RCLike 𝕜] [AddCommGroup V] [Module 𝕜 V]
  [NormedAddCommGroup S] [InnerProductSpace 𝕜 S] [FiniteDimensional 𝕜 S]
  [NormedAddCommGroup T] [InnerProductSpace 𝕜 T] [FiniteDimensional 𝕜 T]
  [Group G] [Fintype G]

/-- For `72 ≤ b²`, a projected near-isometry error `5/b⁴` and an unprojected compression
moment excess `9/b⁴` for the normalized map imply spreading with error `3/(16*b²)` for the
projected translates on the original source at any nonzero scale `c`. The target is the range
of the orthogonal projection `p`. -/
theorem isSpread_projected_poincare {ρ : Representation 𝕜 G T}
    (hρ : ∀ s x, ‖ρ s x‖ = ‖x‖) (p : ρ.IntertwiningMap ρ)
    (hp : p.toLinearMap.IsSymmetricProjection) (P : V →ₗ[𝕜] T) (e : V ≃ₗ[𝕜] S)
    {a c : 𝕜} (hc : c ≠ 0) {b : ℝ} (hb : 72 ≤ b ^ 2)
    (hnear : (p.normalizedProjectedTranslate (P ∘ₗ e.symm.toLinearMap) a 1).IsNearIsometry
      (5 / b ^ 4))
    (hmoment : let Q := a • (P ∘ₗ e.symm.toLinearMap)
      finrank 𝕜 p.range.toSubmodule * ∑ s : G, frobenius 𝕜 S S (Q.adjoint ∘ₗ ρ s ∘ₗ Q) ^ 2 ≤
        Fintype.card G * ((1 + 9 / b ^ 4) * finrank 𝕜 S ^ 2)) :
    IsSpread (p.normalizedProjectedTranslate P c) (3 / (16 * b ^ 2)) := by
  let T₀ := p.range.toSubmodule
  let pr : T →ₗ[𝕜] T₀ := T₀.orthogonalProjectionOnto.toLinearMap
  let Q := a • (P ∘ₗ e.symm.toLinearMap)
  obtain ⟨_, hproj⟩ := isSymmetricProjection_iff_eq_coe_starProjection_range.mp hp
  have hp' : p.toLinearMap = T₀.starProjection.toLinearMap := by
    simpa only [T₀, Representation.IntertwiningMap.range_toSubmodule] using hproj
  have happly (x : T) : p x = T₀.starProjection x := DFunLike.congr_fun hp' x
  have hcomm (s : G) (x : T) : T₀.starProjection (ρ s x) = ρ s (T₀.starProjection x) := by
    simpa only [happly] using Representation.IntertwiningMap.isIntertwining ρ ρ p s x
  have hnear' : (pr ∘ₗ Q).IsNearIsometry (5 / b ^ 4) := by
    convert hnear using 1
    ext x
    rw [Representation.IntertwiningMap.coe_normalizedProjectedTranslate_apply]
    simp [Q, pr, happly]
  have hb₂ : 0 < b ^ 2 := by linarith
  have hpow : b ^ 4 = b ^ 2 * b ^ 2 := by ring
  have hb₄ : 0 < b ^ 4 := by rw [hpow]; exact mul_pos hb₂ hb₂
  by_cases hS : finrank 𝕜 S = 0
  · have : FiniteDimensional 𝕜 V := e.symm.finiteDimensional
    have hV : finrank 𝕜 V = 0 := e.finrank_eq.trans hS
    refine isSpread_iff.mpr fun F ↦ ⟨1, ?_⟩
    have hF := Nat.eq_zero_of_le_zero ((F.comap
      (p.normalizedProjectedTranslate P c 1)).finrank_le.trans_eq hV)
    simp [hV, hF]
  have : Nontrivial S := Module.nontrivial_of_finrank_pos (Nat.pos_of_ne_zero hS)
  have ha : a ≠ 0 := by
    have hb' : (5 : ℝ) / b ^ 4 < 1 := by
      rw [div_lt_iff₀ hb₄, one_mul, hpow]
      nlinarith [mul_le_mul_of_nonneg_right hb hb₂.le]
    rintro rfl
    exact hnear'.ne_zero hb' (by simp [Q])
  have hspread := isSpread_of_sum_sq_frobenius_le hρ hcomm (by positivity : 0 ≤ 9 / b ^ 4)
    (hnear'.mono (div_le_div_of_nonneg_right (by norm_num) hb₄.le)) hmoment
  have herr : 3 / 2 * (9 / b ^ 4) ≤ 3 / (16 * b ^ 2) := by
    rw [← mul_div_assoc, div_le_div_iff₀ hb₄ (mul_pos (by norm_num) hb₂), hpow]
    nlinarith [mul_le_mul_of_nonneg_right hb hb₂.le]
  apply (p.isSpread_normalizedProjectedTranslate_iff P hc).mpr
  apply (p.isSpread_normalizedProjectedTranslate_iff P ha).mp
  convert ((hspread.mono herr).comp_linearEquiv e) using 1
  funext s
  ext x
  simp [Q, happly]

end TauCeti
