/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.NearIsometry.SecondMoment
public import TauCeti.RepresentationTheory.Subrepresentation.ProjectedTranslate

/-!
# Spreading of projected translates from a second moment

Let a finite group act unitarily on `T`, let `p` be an intertwining symmetric projection of `T`,
and let `P : V → T` be linear. The second-moment bound `isSpread_of_sum_sq_frobenius_le` is stated
for a map `Q : S → T` on an inner product space `S` and for the orthogonal projection onto a
subspace commuting with the action. Here it is transported to the normalized projected translates
`p.normalizedProjectedTranslate P c` of the original source `V`, at any nonzero scale `c`: the
estimates are made for `Q = a • P ∘ e⁻¹`, with `e : V ≃ S` a choice of coordinates and `a` a
normalization, and neither `e` nor the scales change the preimage dimensions.

## Main results

* `Representation.IntertwiningMap.apply_eq_starProjection_range`: an intertwining symmetric
  projection is the orthogonal projection onto its range, which commutes with the action
  (`starProjection_range_apply_comm`).
* `Representation.IntertwiningMap.normalizedProjectedTranslate_eq_orthogonalProjectionOnto_comp`:
  the normalized projected translates as orthogonal projections of translates.
* `Representation.IntertwiningMap.isSpread_normalizedProjectedTranslate_of_isNearIsometry`: a
  near isometry with error `ε` and moment excess `ε` give spreading with error `3ε/2`.
* `Representation.IntertwiningMap.isSpread_normalizedProjectedTranslate_of_seventyTwo_le_sq`: the
  constants `5/b⁴`, `9/b⁴` and `3/(16 b²)` of the spanning theorem, for `72 ≤ b²`.

## Provenance

The estimates are those of `New.Data.isSpread_goodPoincare` in
`New/Spanning/SecondMoment/SpanningTheorem.lean` of
[grh-lean at `72fead1`](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026
Anthropic, PBC). This file ports TauCetiProject/TauCeti#50604 by sqrt-of-2.
-/

public section

open Module LinearMap TauCeti TauCeti.UnitarilyInvariantSeminorm

namespace Representation.IntertwiningMap

variable {𝕜 V S T G : Type*} [RCLike 𝕜] [AddCommGroup V] [Module 𝕜 V]
  [NormedAddCommGroup S] [InnerProductSpace 𝕜 S] [FiniteDimensional 𝕜 S]
  [NormedAddCommGroup T] [InnerProductSpace 𝕜 T] [FiniteDimensional 𝕜 T]
  [Group G] {ρ : Representation 𝕜 G T} {p : ρ.IntertwiningMap ρ}

omit [FiniteDimensional 𝕜 S] in
/-- An intertwining symmetric projection is the orthogonal projection onto its range. -/
theorem apply_eq_starProjection_range (hp : p.toLinearMap.IsSymmetricProjection) (x : T) :
    p x = p.range.toSubmodule.starProjection x := by
  obtain ⟨_, hproj⟩ := isSymmetricProjection_iff_eq_coe_starProjection_range.mp hp
  have hp' : p.toLinearMap = p.range.toSubmodule.starProjection.toLinearMap := by
    simpa only [range_toSubmodule] using hproj
  exact DFunLike.congr_fun hp' x

omit [FiniteDimensional 𝕜 S] in
/-- The orthogonal projection onto the range of an intertwining symmetric projection commutes with
the action. -/
theorem starProjection_range_apply_comm (hp : p.toLinearMap.IsSymmetricProjection) (g : G)
    (x : T) :
    p.range.toSubmodule.starProjection (ρ g x) = ρ g (p.range.toSubmodule.starProjection x) := by
  simpa only [apply_eq_starProjection_range hp] using isIntertwining ρ ρ p g x

omit [FiniteDimensional 𝕜 S] in
/-- For an intertwining symmetric projection `p`, the normalized projected translate of `P` at
scale `c` by `g` is the orthogonal projection onto the range of `p` after `ρ g ∘ c • P`. -/
theorem normalizedProjectedTranslate_eq_orthogonalProjectionOnto_comp
    (hp : p.toLinearMap.IsSymmetricProjection) (P : V →ₗ[𝕜] T) (c : 𝕜) (g : G) :
    p.normalizedProjectedTranslate P c g =
      (p.range.toSubmodule.orthogonalProjectionOnto : T →ₗ[𝕜] p.range.toSubmodule) ∘ₗ
        ρ g ∘ₗ (c • P) := by
  refine LinearMap.ext fun v ↦ Subtype.ext ?_
  rw [coe_normalizedProjectedTranslate_apply, apply_eq_starProjection_range hp,
    Submodule.starProjection_apply]
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, ContinuousLinearMap.coe_coe,
    Submodule.coe_smul]

variable [Fintype G]

/-- **Spreading of projected translates from a second moment.** Let `p` be an intertwining
symmetric projection for a unitary action of a finite group, `e : V ≃ S` coordinates, `a` a
normalization and `Q = a • P ∘ e⁻¹`. If the projected map at `1` is a near isometry with error
`ε ≥ 0` and `dim (range p) · ∑_g ‖Q† ρ(g) Q‖² ≤ #G (1 + ε) (dim S)²`, then the projected translates
of `P` at any nonzero scale spread with error `3ε/2`. -/
theorem isSpread_normalizedProjectedTranslate_of_isNearIsometry (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖)
    (hp : p.toLinearMap.IsSymmetricProjection) (P : V →ₗ[𝕜] T) (e : V ≃ₗ[𝕜] S) {a c : 𝕜}
    (hc : c ≠ 0) {ε : ℝ} (hε : 0 ≤ ε)
    (hnear : (p.normalizedProjectedTranslate (P ∘ₗ e.symm.toLinearMap) a 1).IsNearIsometry ε)
    (hmoment : finrank 𝕜 p.range.toSubmodule * ∑ g : G,
      frobenius 𝕜 S S ((a • (P ∘ₗ e.symm.toLinearMap)).adjoint ∘ₗ ρ g ∘ₗ
        (a • (P ∘ₗ e.symm.toLinearMap))) ^ 2 ≤ Fintype.card G * ((1 + ε) * finrank 𝕜 S ^ 2)) :
    IsSpread (p.normalizedProjectedTranslate P c) (3 / 2 * ε) := by
  by_cases hS : finrank 𝕜 S = 0
  · -- With a zero source every translate has full preimage `0`.
    have : FiniteDimensional 𝕜 V := e.symm.finiteDimensional
    have hV : finrank 𝕜 V = 0 := e.finrank_eq.trans hS
    refine isSpread_iff.mpr fun F ↦ ⟨1, ?_⟩
    have hF := Nat.eq_zero_of_le_zero ((F.comap
      (p.normalizedProjectedTranslate P c 1)).finrank_le.trans_eq hV)
    simp [hV, hF]
  have : FiniteDimensional 𝕜 V := e.symm.finiteDimensional
  -- For `ε ≥ 1/3` the error `3ε/2` is at least `1/2`, and spreading holds trivially.
  rcases le_or_gt (1 / 3) ε with hε₃ | hε₃
  · exact isSpread_of_one_half_le _ (by linarith)
  have : Nontrivial S := Module.nontrivial_of_finrank_pos (Nat.pos_of_ne_zero hS)
  have hnear' := hnear
  rw [normalizedProjectedTranslate_eq_orthogonalProjectionOnto_comp hp, map_one,
    Module.End.one_eq_id, LinearMap.id_comp] at hnear'
  have ha : a ≠ 0 := by
    rintro rfl
    exact hnear'.ne_zero (by linarith) (by rw [zero_smul, LinearMap.comp_zero])
  have hspread := (isSpread_of_sum_sq_frobenius_le hρ (starProjection_range_apply_comm hp) hε
    hnear' hmoment).comp_linearEquiv e
  rw [isSpread_normalizedProjectedTranslate_iff p P hc,
    ← isSpread_normalizedProjectedTranslate_iff p P ha]
  convert hspread using 2 with g
  rw [normalizedProjectedTranslate_eq_orthogonalProjectionOnto_comp hp, LinearMap.comp_assoc,
    LinearMap.comp_assoc, LinearMap.smul_comp, LinearMap.comp_assoc,
    LinearEquiv.symm_comp, LinearMap.comp_id]

/-- **The constants of the spanning theorem.** For `72 ≤ b²`, a projected near-isometry error
`5/b⁴` and a moment excess `9/b⁴` give spreading with error `3/(16 b²)`. -/
theorem isSpread_normalizedProjectedTranslate_of_seventyTwo_le_sq (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖)
    (hp : p.toLinearMap.IsSymmetricProjection) (P : V →ₗ[𝕜] T) (e : V ≃ₗ[𝕜] S) {a c : 𝕜}
    (hc : c ≠ 0) {b : ℝ} (hb : 72 ≤ b ^ 2)
    (hnear : (p.normalizedProjectedTranslate (P ∘ₗ e.symm.toLinearMap) a 1).IsNearIsometry
      (5 / b ^ 4))
    (hmoment : finrank 𝕜 p.range.toSubmodule * ∑ g : G,
      frobenius 𝕜 S S ((a • (P ∘ₗ e.symm.toLinearMap)).adjoint ∘ₗ ρ g ∘ₗ
        (a • (P ∘ₗ e.symm.toLinearMap))) ^ 2 ≤
        Fintype.card G * ((1 + 9 / b ^ 4) * finrank 𝕜 S ^ 2)) :
    IsSpread (p.normalizedProjectedTranslate P c) (3 / (16 * b ^ 2)) := by
  have hb₂ : 0 < b ^ 2 := by linarith
  have hpow : b ^ 4 = b ^ 2 * b ^ 2 := by ring
  have hb₄ : 0 < b ^ 4 := by rw [hpow]; exact mul_pos hb₂ hb₂
  refine (isSpread_normalizedProjectedTranslate_of_isNearIsometry hρ hp P e hc (by positivity)
    (hnear.mono (div_le_div_of_nonneg_right (by norm_num) hb₄.le)) hmoment).mono ?_
  rw [← mul_div_assoc, div_le_div_iff₀ hb₄ (mul_pos (by norm_num) hb₂), hpow]
  nlinarith [mul_le_mul_of_nonneg_right hb hb₂.le]

end Representation.IntertwiningMap
