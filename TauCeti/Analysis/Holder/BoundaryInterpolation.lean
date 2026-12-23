/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Holder.Interpolation
public import TauCeti.Analysis.InnerProductSpace.Graph.Patch

/-!
# Interpolation inequalities up to the boundary of a domain

The interpolation inequalities of `TauCeti.Analysis.Holder.Interpolation` bound the gradient and the
Hessian of a `C²` function at the centre `x` of a ball in a set `s` by the supremum `M` of the
function and the Hölder constant `H` of its Hessian on `s`. At a point of the closure of a domain
there is no such ball. It suffices, however, to have a ball `B(y, 2 ε) ⊆ s` nearby, joined to `x`
by a segment in `s` (`HolderOnWith.norm_iteratedFDeriv_two_le_of_contDiffOn_of_mem` and
`HolderOnWith.norm_fderiv_le_of_contDiffOn_of_segment_subset`), giving

`‖D²u(x)‖ ≤ 2 M / ε² + 3 H ε^α + H ‖x - y‖^α`,
`‖Du(x)‖ ≤ M / ε + H ε^(1 + α) + ‖x - y‖ (2 M / ε² + 3 H ε^α + H ‖x - y‖^α)`.

On a bounded domain whose boundary is locally the graph of a Lipschitz function, for instance a
bounded domain with `C^{2,α}` boundary, such balls exist at every point of the closure with
`‖x - y‖ ≤ κ ε` for all small `ε` (`TauCeti.exists_closedBall_subset_segment_subset_closure`). This
gives the interpolation inequalities on the closure of the domain,

`‖Du‖ ≤ C (M / ε + H ε^(1 + α))` and `‖D²u‖ ≤ C (M / ε² + H ε^α)`,

with `C` depending only on the domain. They reduce the lower-order norms on the right of a global
Schauder estimate to the supremum of the function.

## Main declarations

* `TauCeti.exists_norm_fderiv_le_and_norm_iteratedFDeriv_two_le_of_isBounded`: the interpolation
  inequalities on the closure of a bounded domain with Lipschitz graph boundary.
* `TauCeti.exists_norm_fderiv_le_and_norm_iteratedFDeriv_two_le_mul_add_of_isBounded`: the same at
  a fixed scale, `‖Du‖, ‖D²u‖ ≤ C (M + H)`.
* `HolderOnWith.norm_fderiv_le_and_norm_iteratedFDeriv_two_le_of_halfSpace`: the interpolation
  inequalities up to a flat boundary, at a point of a closed half-space `{z | c ≤ ⟪z, ν⟫}` whose
  `4 ε`-neighbourhood in the half-space lies in `s`.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Section 6.8 (interpolation inequalities on domains, Lemma 6.35).
-/

public section

open Set
open scoped NNReal InnerProductSpace

variable {E F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace TauCeti

/-- **Interpolation inequalities up to the boundary of a domain.** Let `Ω` be a bounded subset of a
finite-dimensional (more generally, proper) real inner product space such that near each frontier
point `x`, `ball x r ∩ Ω = ball x r ∩ {z | γ z < ⟪z, ν⟫}` for a unit vector `ν`, a radius `r > 0`
and a Lipschitz function `γ` invariant along `ν`; for instance a bounded domain with `C^{2,α}`
boundary. Then there are `C` and `ε₀ > 0` such that for every `0 < ε ≤ ε₀`, every `u` which is
`C²` on an open set `U ⊇ closure Ω` with `‖u‖ ≤ M` on `closure Ω` and `D²u` `α`-Hölder with
constant `H` on `closure Ω` satisfies, at every point of `closure Ω`,

`‖Du‖ ≤ C (M / ε + H ε^(1 + α))` and `‖D²u‖ ≤ C (M / ε² + H ε^α)`.

The constants depend only on `Ω`, through the constants of its uniform interior ball condition
(`TauCeti.exists_closedBall_subset_segment_subset_closure`), and on `α`. -/
theorem exists_norm_fderiv_le_and_norm_iteratedFDeriv_two_le_of_isBounded
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E] {Ω : Set E}
    (hbdry : ∀ x ∈ frontier Ω, ∃ (ν : E) (γ : E → ℝ) (G : ℝ≥0) (r : ℝ), ‖ν‖ = 1 ∧
      LipschitzWith G γ ∧ (∀ z (t : ℝ), γ (z + t • ν) = γ z) ∧ 0 < r ∧
      Metric.ball x r ∩ Ω = Metric.ball x r ∩ {z | γ z < ⟪z, ν⟫_ℝ})
    (hΩ : Bornology.IsBounded Ω) (α : ℝ≥0) :
    ∃ (C : ℝ≥0) (ε₀ : ℝ), 0 < ε₀ ∧ ∀ ε, 0 < ε → ε ≤ ε₀ →
      ∀ {U : Set E} {u : E → F} {M : ℝ} {H : ℝ≥0}, IsOpen U → closure Ω ⊆ U →
        ContDiffOn ℝ 2 u U → (∀ z ∈ closure Ω, ‖u z‖ ≤ M) →
        HolderOnWith H α (iteratedFDeriv ℝ 2 u) (closure Ω) → ∀ z ∈ closure Ω,
          ‖fderiv ℝ u z‖ ≤ C * (M / ε + H * ε ^ (1 + (α : ℝ))) ∧
            ‖iteratedFDeriv ℝ 2 u z‖ ≤ C * (M / ε ^ 2 + H * ε ^ (α : ℝ)) := by
  obtain ⟨κ, ε₀, hε₀, hgeo⟩ := exists_closedBall_subset_segment_subset_closure hbdry hΩ
  set k : ℝ := max κ 0
  have hk : 0 ≤ k := le_max_right _ _
  -- The constant `C = (1 + 4 k) (3 + (2 k)^α)`.
  set A : ℝ := 3 + (2 * k) ^ (α : ℝ)
  have hA : 3 ≤ A := le_add_of_nonneg_right (by positivity)
  refine ⟨((1 + 4 * k) * A).toNNReal, ε₀ / 2, half_pos hε₀,
    fun ε hε hεε₀ {U u M H} hU hΩU hu hM hH z hz => ?_⟩
  -- A closed ball of radius `2 ε` in `Ω` at distance at most `2 k ε` from `z`.
  obtain ⟨y, hy, hseg, hzy⟩ := hgeo z hz (2 * ε) (by positivity) (by linarith)
  have hys : Metric.closedBall y (2 * ε) ⊆ closure Ω := hy.trans subset_closure
  have hzy' : dist z y ≤ 2 * k * ε := hzy.trans (by nlinarith [le_max_left κ 0])
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM z hz)
  have hpow : dist z y ^ (α : ℝ) ≤ (2 * k) ^ (α : ℝ) * ε ^ (α : ℝ) := by
    rw [← Real.mul_rpow (by positivity) hε.le]
    exact Real.rpow_le_rpow dist_nonneg (by linarith) α.coe_nonneg
  have hH0 : 0 ≤ (H : ℝ) * ε ^ (α : ℝ) := by positivity
  have hD2 := hH.norm_iteratedFDeriv_two_le_of_contDiffOn_of_mem hU hu hΩU hM hz hε hys
  have hD1 := hH.norm_fderiv_le_of_contDiffOn_of_segment_subset hU hu hΩU hM hseg hε hys
  rw [mul_div_assoc] at hD1 hD2
  -- The Hessian bound near `y`, moved to `z` with the Hölder bound.
  have hB : 2 * (M / ε ^ 2) + 3 * H * ε ^ (α : ℝ) + H * dist z y ^ (α : ℝ) ≤
      2 * (M / ε ^ 2) + A * (H * ε ^ (α : ℝ)) := by
    have := mul_le_mul_of_nonneg_left hpow H.coe_nonneg
    simp only [A]
    linarith
  have hA1 : 0 ≤ A - 1 := by linarith
  rw [Real.coe_toNNReal _ (by positivity)]
  constructor
  · -- Along the segment, of length at most `2 k ε`, the gradient changes by at most
    -- `4 k M / ε + 2 k A H ε^(1 + α)`.
    have hε1 : ε ^ (1 + (α : ℝ)) = ε * ε ^ (α : ℝ) := by
      rw [Real.rpow_add' hε.le (by positivity), Real.rpow_one]
    have hP : 0 ≤ M / ε := by positivity
    have hQ : 0 ≤ (H : ℝ) * (ε * ε ^ (α : ℝ)) := by positivity
    have hdB := mul_le_mul hzy' hB (by positivity) (by positivity)
    have hk2 : 2 * k * ε * (2 * (M / ε ^ 2) + A * (H * ε ^ (α : ℝ))) =
        4 * k * (M / ε) + 2 * k * A * (H * (ε * ε ^ (α : ℝ))) := by
      field_simp
      ring
    rw [hε1] at hD1 ⊢
    nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + 4 * k) hA1) hP,
      mul_nonneg (add_nonneg hA1 (mul_nonneg (mul_nonneg zero_le_two hk) (by linarith : 0 ≤ A)))
        hQ]
  · have hCA : A ≤ (1 + 4 * k) * A := le_mul_of_one_le_left (by linarith) (by linarith)
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (1 + 4 * k) * A - 2)
      (by positivity : (0 : ℝ) ≤ M / ε ^ 2), mul_nonneg (by positivity : (0 : ℝ) ≤ 4 * k * A) hH0]

/-- **Interpolation inequalities up to the boundary at a fixed scale.** For `Ω` as in
`TauCeti.exists_norm_fderiv_le_and_norm_iteratedFDeriv_two_le_of_isBounded`, there is a constant
`C` such that every `u` which is `C²` on an open set `U ⊇ closure Ω` with `‖u‖ ≤ M` on
`closure Ω` and `D²u` `α`-Hölder with constant `H` on `closure Ω` satisfies, at every point of
`closure Ω`,

`‖Du‖ ≤ C (M + H)` and `‖D²u‖ ≤ C (M + H)`.

So `sup |u| + [D²u]_α` controls the sup norms of `Du` and `D²u` on `closure Ω`. -/
theorem exists_norm_fderiv_le_and_norm_iteratedFDeriv_two_le_mul_add_of_isBounded
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E] {Ω : Set E}
    (hbdry : ∀ x ∈ frontier Ω, ∃ (ν : E) (γ : E → ℝ) (G : ℝ≥0) (r : ℝ), ‖ν‖ = 1 ∧
      LipschitzWith G γ ∧ (∀ z (t : ℝ), γ (z + t • ν) = γ z) ∧ 0 < r ∧
      Metric.ball x r ∩ Ω = Metric.ball x r ∩ {z | γ z < ⟪z, ν⟫_ℝ})
    (hΩ : Bornology.IsBounded Ω) (α : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ {U : Set E} {u : E → F} {M : ℝ} {H : ℝ≥0}, IsOpen U → closure Ω ⊆ U →
      ContDiffOn ℝ 2 u U → (∀ z ∈ closure Ω, ‖u z‖ ≤ M) →
      HolderOnWith H α (iteratedFDeriv ℝ 2 u) (closure Ω) → ∀ z ∈ closure Ω,
        ‖fderiv ℝ u z‖ ≤ C * (M + H) ∧ ‖iteratedFDeriv ℝ 2 u z‖ ≤ C * (M + H) := by
  obtain ⟨C₂, ε₀, hε₀, hint⟩ := exists_norm_fderiv_le_and_norm_iteratedFDeriv_two_le_of_isBounded
    (F := F) hbdry hΩ α
  -- The scale `ε = min ε₀ 1`, at which `1 / ε ≤ 1 / ε²` and `ε ^ α, ε ^ (1 + α) ≤ 1`.
  set ε : ℝ := min ε₀ 1
  have hε : 0 < ε := lt_min hε₀ one_pos
  have hε1 : ε ≤ 1 := min_le_right _ _
  have hinv : ε⁻¹ ≤ (ε ^ 2)⁻¹ := inv_anti₀ (by positivity) (by nlinarith)
  have hr1 : ε ^ (1 + (α : ℝ)) ≤ 1 := Real.rpow_le_one hε.le hε1 (by positivity)
  have hr2 : ε ^ (α : ℝ) ≤ 1 := Real.rpow_le_one hε.le hε1 α.coe_nonneg
  set A : ℝ≥0 := ⟨C₂ * ((ε ^ 2)⁻¹ + 1), by positivity⟩
  have hA : (A : ℝ) = C₂ * ((ε ^ 2)⁻¹ + 1) := rfl
  refine ⟨A, fun {U u M H} hU hΩU hu hM hH z hz => ?_⟩
  obtain ⟨h1, h2⟩ := hint ε hε (min_le_left _ _) hU hΩU hu hM hH z hz
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM z hz)
  have hH0 : (0 : ℝ) ≤ H := H.coe_nonneg
  have hC₂ : (0 : ℝ) ≤ C₂ := C₂.coe_nonneg
  have hε2 : 0 ≤ (ε ^ 2)⁻¹ := by positivity
  rw [hA]
  rw [div_eq_mul_inv] at h1 h2
  constructor
  · refine h1.trans ?_
    have : M * ε⁻¹ + H * ε ^ (1 + (α : ℝ)) ≤ ((ε ^ 2)⁻¹ + 1) * (M + H) := by
      nlinarith [mul_le_mul_of_nonneg_left hinv hM0, mul_le_mul_of_nonneg_left hr1 hH0]
    nlinarith [mul_le_mul_of_nonneg_left this hC₂]
  · refine h2.trans ?_
    have : M * (ε ^ 2)⁻¹ + H * ε ^ (α : ℝ) ≤ ((ε ^ 2)⁻¹ + 1) * (M + H) := by
      nlinarith [mul_le_mul_of_nonneg_left hr2 hH0]
    nlinarith [mul_le_mul_of_nonneg_left this hC₂]

end TauCeti

namespace HolderOnWith

/-- **Interpolation up to a flat boundary.** Let `ν ≠ 0`, and let `u` be `C²` on an open set
`U ⊇ s`, with `D²u` `α`-Hölder with constant `H` on `s`, `α ≤ 1`, and `‖u‖ ≤ M` on `s`. If `x`
lies in the closed half-space `{z | c ≤ ⟪z, ν⟫}` and the part of the closed ball of radius `4 ε`
about `x` in that half-space lies in `s`, then `‖Du(x)‖ ≤ 5 M / ε + 11 H ε^(1 + α)` and
`‖D²u(x)‖ ≤ 2 M / ε² + 5 H ε^α`, since the closed ball of radius `2 ε` about `x + (2 ε / ‖ν‖) ν`
lies in that part. -/
theorem norm_fderiv_le_and_norm_iteratedFDeriv_two_le_of_halfSpace [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {U s : Set E} {u : E → F} (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U)
    (hsU : s ⊆ U) {H α : ℝ≥0} (hα1 : α ≤ 1) (hH : HolderOnWith H α (iteratedFDeriv ℝ 2 u) s)
    {M : ℝ} (hM : ∀ y ∈ s, ‖u y‖ ≤ M) {ν x : E} {c ε : ℝ} (hν : ν ≠ 0) (hxν : c ≤ ⟪x, ν⟫_ℝ)
    (hε : 0 < ε) (hs : Metric.closedBall x (4 * ε) ∩ {z | c ≤ ⟪z, ν⟫_ℝ} ⊆ s) :
    ‖fderiv ℝ u x‖ ≤ 5 * M / ε + 11 * H * ε ^ (1 + (α : ℝ)) ∧
      ‖iteratedFDeriv ℝ 2 u x‖ ≤ 2 * M / ε ^ 2 + 5 * H * ε ^ (α : ℝ) := by
  have hνn : 0 < ‖ν‖ := norm_pos_iff.2 hν
  set y : E := x + (2 * ε / ‖ν‖) • ν
  have hxy : dist x y = 2 * ε := by
    rw [dist_eq_norm, show x - y = -((2 * ε / ‖ν‖) • ν) by simp [y], norm_neg, norm_smul,
      Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hνn.ne']
  have hyν : ⟪y, ν⟫_ℝ = ⟪x, ν⟫_ℝ + 2 * ε * ‖ν‖ := by
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp
  refine hH.norm_fderiv_le_and_norm_iteratedFDeriv_two_le_of_closedBall_subset hU hu hsU hα1 hM
    hε (fun w hw => hs ⟨?_, ?_⟩) hxy.le
  · have hw' : dist w y ≤ 2 * ε := Metric.mem_closedBall.1 hw
    rw [Metric.mem_closedBall]
    linarith [dist_triangle w y x, dist_comm x y]
  · have h := real_inner_le_norm (y - w) ν
    rw [inner_sub_left, ← dist_eq_norm, dist_comm] at h
    have h' : dist w y * ‖ν‖ ≤ 2 * ε * ‖ν‖ :=
      mul_le_mul_of_nonneg_right (Metric.mem_closedBall.1 hw) hνn.le
    exact mem_ofPred.2 (by linarith)

end HolderOnWith
