/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.RoughPath.Control
public import TauCeti.Analysis.RoughPath.Sewing.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# The sewing lemma with a control

Let `ω` be a control on `[a, b]` and `θ > 1`. If the defect of a germ `Ξ` is bounded by
`ω(s, t) ^ θ` on the simplex of `[a, b]`, then `sewing Ξ` is additive there, it is within
`1 / (1 - 2 ^ (1 - θ)) * ω(s, t) ^ θ` of `Ξ s t`, and it is the limit of the Riemann sums of `Ξ`
as the mesh tends to zero.

The proof reduces to the Hölder form of the sewing lemma by a change of time. On `[c, d]` the
clock `τ r = ω(c, r) + ε r`, `ε > 0`, is continuous and strictly increasing, and superadditivity
gives `ω(x, y) + ε (y - x) ≤ τ y - τ x`. Read on the clock (through the inverse of `τ`), `Ξ`
becomes a germ `Ξ'` with defect at most `(ρ - σ) ^ θ`, so the Hölder form applies to `Ξ'`; partition
limits pass back through the change of time (`TauCeti.HasPartitionLimit.of_comp`), which identifies
`sewing Ξ` with the sewing map of `Ξ'` read on the clock. On `[s, t]` with `c = s` the Hölder bound
reads `‖sewing Ξ s t - Ξ s t‖ ≤ K (ω(s, t) + ε (t - s)) ^ θ`, and `ε → 0` gives the sharp
constant `K = 1 / (1 - 2 ^ (1 - θ))`.

## Main results

* `TauCeti.sewing_add_adjacent_control`: `sewing Ξ` is additive.
* `TauCeti.norm_sewing_sub_le_control`: the error bound
  `‖sewing Ξ s t - Ξ s t‖ ≤ 1 / (1 - 2 ^ (1 - θ)) * ω(s, t) ^ θ`.
* `TauCeti.hasPartitionLimit_sewing_control`: the Riemann sums of `Ξ` converge to `sewing Ξ`.
* `TauCeti.sewing_spec_control`: the three statements together.
* `TauCeti.ControlOn.eq_zero_of_norm_le_mul_rpow`: uniqueness; an additive map bounded by
  `C ω(s, t) ^ θ` vanishes, by halving the control (`TauCeti.ControlOn.exists_toFun_le_half`).

## References

* T. J. Lyons, M. Caruana and T. Lévy, *Differential Equations Driven by Rough Paths*, Springer,
  2007, Theorem 4.3.
* P. K. Friz and N. B. Victoir, *Multidimensional Stochastic Processes as Rough Paths*, Cambridge
  University Press, 2010, Lemma 6.2 (the constant `1 / (1 - 2 ^ (1 - θ))`).
-/

public section

noncomputable section

open Set Filter Topology
open scoped NNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] {θ c d : ℝ} {τ : ℝ → ℝ} {Ξ : ℝ → ℝ → E}

/-- **The sewing lemma for a germ read on a clock.** Let `τ` be continuous and monotone on
`[c, d]`, `θ > 1`, let `Ξ'` have defect at most `C (ρ - σ) ^ θ` for `τ c ≤ σ ≤ μ ≤ ρ ≤ τ d`, and
let `Ξ x y = Ξ' (τ x) (τ y)` for `c ≤ x ≤ y ≤ d`. Then `sewing Ξ` is additive on the simplex of
`[c, d]`, it is within `C / (1 - 2 ^ (1 - θ)) * (τ t - τ s) ^ θ` of `Ξ s t`, and it is the limit of
the Riemann sums of `Ξ` along partitions of `[s, t]` of vanishing mesh. -/
private theorem sewing_spec_comp [CompleteSpace E] {C : ℝ} {Ξ' : ℝ → ℝ → E} (hθ : 1 < θ)
    (hτ : MonotoneOn τ (Icc c d)) (hτc : ContinuousOn τ (Icc c d))
    (hδ : ∀ σ μ ρ, τ c ≤ σ → σ ≤ μ → μ ≤ ρ → ρ ≤ τ d →
      ‖Ξ' σ ρ - Ξ' σ μ - Ξ' μ ρ‖ ≤ C * (ρ - σ) ^ θ)
    (hΞ : ∀ x y, c ≤ x → x ≤ y → y ≤ d → Ξ' (τ x) (τ y) = Ξ x y) :
    (∀ s u t, c ≤ s → s ≤ u → u ≤ t → t ≤ d →
      sewing Ξ s t = sewing Ξ s u + sewing Ξ u t) ∧
    (∀ s t, c ≤ s → s ≤ t → t ≤ d →
      ‖sewing Ξ s t - Ξ s t‖ ≤ C / (1 - 2 ^ (1 - θ)) * (τ t - τ s) ^ θ) ∧
    (∀ s t, c ≤ s → s ≤ t → t ≤ d → HasPartitionLimit Ξ s t (sewing Ξ s t)) := by
  have hτmem : ∀ x, c ≤ x → x ≤ d → τ c ≤ τ x ∧ τ x ≤ τ d := fun x hx hx' ↦
    ⟨hτ ⟨le_rfl, hx.trans hx'⟩ ⟨hx, hx'⟩ hx, hτ ⟨hx, hx'⟩ ⟨hx.trans hx', le_rfl⟩ hx'⟩
  -- The sewing map of `Ξ'`, read back on `[s, t]`, is a partition limit of `Ξ`.
  have hP : ∀ s t, c ≤ s → s ≤ t → t ≤ d → HasPartitionLimit Ξ s t (sewing Ξ' (τ s) (τ t)) := by
    intro s t hs hst ht
    have hsub : Icc s t ⊆ Icc c d := Icc_subset_Icc hs ht
    exact HasPartitionLimit.of_comp (hτ.mono hsub)
      (isCompact_Icc.uniformContinuousOn_of_continuous (hτc.mono hsub))
      (fun x y hx hxy hy ↦ hΞ x y (hs.trans hx) hxy (hy.trans ht))
      (hasPartitionLimit_sewing hθ hδ (hτmem s hs (hst.trans ht)).1
        (hτmem t (hs.trans hst) ht).2)
  have heq : ∀ s t, c ≤ s → s ≤ t → t ≤ d → sewing Ξ s t = sewing Ξ' (τ s) (τ t) :=
    fun s t hs hst ht ↦ (hP s t hs hst ht).sewing_eq hst
  refine ⟨fun s u t hs hsu hut ht ↦ ?_, fun s t hs hst ht ↦ ?_,
    fun s t hs hst ht ↦ heq s t hs hst ht ▸ hP s t hs hst ht⟩
  · rw [heq s t hs (hsu.trans hut) ht, heq s u hs hsu (hut.trans ht),
      heq u t (hs.trans hsu) hut ht]
    exact (sewing_add_adjacent hθ hδ (hτmem s hs (hsu.trans (hut.trans ht))).1
      (hτ ⟨hs, hsu.trans (hut.trans ht)⟩ ⟨hs.trans hsu, hut.trans ht⟩ hsu)
      (hτ ⟨hs.trans hsu, hut.trans ht⟩ ⟨hs.trans (hsu.trans hut), ht⟩ hut)
      (hτmem t (hs.trans (hsu.trans hut)) ht).2).symm
  · have h := norm_sewing_sub_le hθ hδ (hτmem s hs (hst.trans ht)).1
      (hτ ⟨hs, hst.trans ht⟩ ⟨hs.trans hst, ht⟩ hst) (hτmem t (hs.trans hst) ht).2
    rwa [hΞ s t hs hst ht, ← heq s t hs hst ht] at h

/-- **Reading a germ on the clock of a control.** Let `ω` be a control on `[a, b]`, `θ ≥ 0`,
`[c, d] ⊆ [a, b]` and `ε > 0`, and let the defect of `Ξ` be at most `ω(s, t) ^ θ` for
`a ≤ s ≤ u ≤ t ≤ b`. The clock `τ r = ω(c, r) + ε r` is strictly increasing and continuous on
`[c, d]`, and some germ `Ξ'` with defect at most `(ρ - σ) ^ θ` for `τ c ≤ σ ≤ μ ≤ ρ ≤ τ d`
satisfies `Ξ' (τ s) (τ t) = Ξ s t` for `c ≤ s ≤ t ≤ d`. -/
private theorem ControlOn.exists_germ_comp_clock {a b : ℝ} (ω : ControlOn ℝ (Icc a b))
    (hθ : 0 ≤ θ)
    (hδ : ∀ s u t, a ≤ s → s ≤ u → u ≤ t → t ≤ b →
      ‖Ξ s t - Ξ s u - Ξ u t‖ ≤ (ω.toFun s t : ℝ) ^ θ)
    (hac : a ≤ c) (hdb : d ≤ b) {ε : ℝ} (hε : 0 < ε) :
    StrictMonoOn (fun r ↦ (ω.toFun c r : ℝ) + ε * r) (Icc c d) ∧
    ContinuousOn (fun r ↦ (ω.toFun c r : ℝ) + ε * r) (Icc c d) ∧
    ∃ Ξ' : ℝ → ℝ → E, (∀ σ μ ρ, (ω.toFun c c : ℝ) + ε * c ≤ σ → σ ≤ μ → μ ≤ ρ →
      ρ ≤ (ω.toFun c d : ℝ) + ε * d → ‖Ξ' σ ρ - Ξ' σ μ - Ξ' μ ρ‖ ≤ (ρ - σ) ^ θ) ∧
      ∀ s t, c ≤ s → s ≤ t → t ≤ d →
        Ξ' ((ω.toFun c s : ℝ) + ε * s) ((ω.toFun c t : ℝ) + ε * t) = Ξ s t := by
  have hmem : ∀ {x}, x ∈ Icc c d → x ∈ Icc a b := fun hx ↦ ⟨hac.trans hx.1, hx.2.trans hdb⟩
  set τ : ℝ → ℝ := fun r ↦ (ω.toFun c r : ℝ) + ε * r with hτ
  -- The clock dominates the control.
  have hωτ : ∀ x y, x ∈ Icc c d → y ∈ Icc c d → x ≤ y →
      (ω.toFun x y : ℝ) + ε * (y - x) ≤ τ y - τ x := by
    intro x y hx hy hxy
    have := ω.superadd (hmem (left_mem_Icc.2 (hx.1.trans hx.2))) (hmem hx) (hmem hy) hx.1 hxy
    have h : (ω.toFun c x : ℝ) + ω.toFun x y ≤ ω.toFun c y := by exact_mod_cast this
    simp only [hτ]
    linarith
  have hmono : StrictMonoOn τ (Icc c d) := fun x hx y hy hxy ↦ by
    have : 0 < ε * (y - x) := mul_pos hε (sub_pos.2 hxy)
    linarith [(ω.toFun x y).coe_nonneg, hωτ x y hx hy hxy.le]
  have hcont : ContinuousOn τ (Icc c d) :=
    (NNReal.continuous_coe.comp_continuousOn (ω.continuous.comp
      (continuousOn_const.prodMk continuousOn_id) fun r (hr : r ∈ Icc c d) ↦
        ⟨⟨hmem (left_mem_Icc.2 (hr.1.trans hr.2)), hmem hr⟩, hr.1⟩)).add
      (continuous_const.mul continuous_id).continuousOn
  refine ⟨hmono, hcont, ?_⟩
  rcases lt_or_ge d c with hdc | hcd
  · refine ⟨0, fun σ μ ρ _ hσμ hμρ _ ↦ ?_, fun s t hs hst ht ↦ absurd hdc (by linarith)⟩
    simpa using Real.rpow_nonneg (sub_nonneg.2 (hσμ.trans hμρ)) θ
  -- The inverse clock `g`.
  set g := Function.invFunOn τ (Icc c d)
  have hgτ : ∀ x ∈ Icc c d, g (τ x) = x := fun x hx ↦ hmono.injOn.leftInvOn_invFunOn hx
  have himg : ∀ σ ∈ Icc (τ c) (τ d), g σ ∈ Icc c d ∧ τ (g σ) = σ := fun σ hσ ↦ by
    have hσ' : σ ∈ τ '' Icc c d := intermediate_value_Icc hcd hcont hσ
    exact ⟨Function.invFunOn_mem hσ', Function.invFunOn_eq hσ'⟩
  have hgmono : ∀ σ ρ, σ ∈ Icc (τ c) (τ d) → ρ ∈ Icc (τ c) (τ d) → σ ≤ ρ → g σ ≤ g ρ :=
    fun σ ρ hσ hρ hσρ ↦ (hmono.le_iff_le (himg σ hσ).1 (himg ρ hρ).1).1
      (by rw [(himg σ hσ).2, (himg ρ hρ).2]; exact hσρ)
  refine ⟨fun σ ρ ↦ Ξ (g σ) (g ρ), fun σ μ ρ hσ hσμ hμρ hρ ↦ ?_, fun s t hs hst ht ↦ ?_⟩
  · have hσ' : σ ∈ Icc (τ c) (τ d) := ⟨hσ, hσμ.trans (hμρ.trans hρ)⟩
    have hμ' : μ ∈ Icc (τ c) (τ d) := ⟨hσ.trans hσμ, hμρ.trans hρ⟩
    have hρ' : ρ ∈ Icc (τ c) (τ d) := ⟨hσ.trans (hσμ.trans hμρ), hρ⟩
    have hxz := hgmono σ ρ hσ' hρ' (hσμ.trans hμρ)
    have h := hωτ _ _ (himg σ hσ').1 (himg ρ hρ').1 hxz
    rw [(himg σ hσ').2, (himg ρ hρ').2] at h
    exact (hδ _ _ _ (hmem (himg σ hσ').1).1 (hgmono σ μ hσ' hμ' hσμ) (hgmono μ ρ hμ' hρ' hμρ)
      (hmem (himg ρ hρ').1).2).trans (Real.rpow_le_rpow (ω.toFun _ _).coe_nonneg
        (by nlinarith [hε, sub_nonneg.2 hxz]) hθ)
  · exact congrArg₂ Ξ (hgτ s ⟨hs, hst.trans ht⟩) (hgτ t ⟨hs.trans hst, ht⟩)

section Control

variable [CompleteSpace E] {a b : ℝ}

/-- The sewing lemma with a control, on `[c, d] ⊆ [a, b]` with the clock `ω(c, ·) + ε id`:
additivity and partition limits on the simplex of `[c, d]`, and the error bound at `(c, d)` with
`ω(c, d) + ε (d - c)` in place of `ω(c, d)`. -/
private theorem sewing_spec_clock (hθ : 1 < θ) (ω : ControlOn ℝ (Icc a b))
    (hδ : ∀ s u t, a ≤ s → s ≤ u → u ≤ t → t ≤ b →
      ‖Ξ s t - Ξ s u - Ξ u t‖ ≤ (ω.toFun s t : ℝ) ^ θ)
    (hac : a ≤ c) (hdb : d ≤ b) (hcd : c ≤ d) {ε : ℝ} (hε : 0 < ε) :
    (∀ s u t, c ≤ s → s ≤ u → u ≤ t → t ≤ d →
      sewing Ξ s t = sewing Ξ s u + sewing Ξ u t) ∧
    ‖sewing Ξ c d - Ξ c d‖ ≤ 1 / (1 - 2 ^ (1 - θ)) * ((ω.toFun c d : ℝ) + ε * (d - c)) ^ θ ∧
    (∀ s t, c ≤ s → s ≤ t → t ≤ d → HasPartitionLimit Ξ s t (sewing Ξ s t)) := by
  obtain ⟨hm, hc, Ξ', hδ', hΞ⟩ := ω.exists_germ_comp_clock (by linarith) hδ hac hdb hε
  have h := sewing_spec_comp (C := 1) hθ hm.monotoneOn hc
    (fun σ μ ρ h₁ h₂ h₃ h₄ ↦ (hδ' σ μ ρ h₁ h₂ h₃ h₄).trans_eq (one_mul _).symm) hΞ
  have hb := h.2.1 c d le_rfl hcd le_rfl
  simp only [ω.zero_diag, NNReal.coe_zero, zero_add] at hb
  rw [add_sub_assoc, ← mul_sub] at hb
  exact ⟨h.1, hb, h.2.2⟩

/-- **The sewing lemma with a control**, additivity: if `ω` is a control on `[a, b]`, `θ > 1`,
and `‖Ξ s t - Ξ s u - Ξ u t‖ ≤ ω(s, t) ^ θ` for `a ≤ s ≤ u ≤ t ≤ b`, then
`sewing Ξ s u + sewing Ξ u t = sewing Ξ s t` for `a ≤ s ≤ u ≤ t ≤ b`. -/
theorem sewing_add_adjacent_control (hθ : 1 < θ) (ω : ControlOn ℝ (Icc a b))
    (hδ : ∀ s u t, a ≤ s → s ≤ u → u ≤ t → t ≤ b →
      ‖Ξ s t - Ξ s u - Ξ u t‖ ≤ (ω.toFun s t : ℝ) ^ θ)
    {s u t : ℝ} (hs : a ≤ s) (hsu : s ≤ u) (hut : u ≤ t) (ht : t ≤ b) :
    sewing Ξ s u + sewing Ξ u t = sewing Ξ s t :=
  ((sewing_spec_clock hθ ω hδ hs ht (hsu.trans hut) one_pos).1 s u t le_rfl hsu hut le_rfl).symm

/-- **The sewing lemma with a control**, error bound (Friz–Victoir, Lemma 6.2, for the constant):
if `ω` is a control on `[a, b]`, `θ > 1`, and `‖Ξ s t - Ξ s u - Ξ u t‖ ≤ ω(s, t) ^ θ` for
`a ≤ s ≤ u ≤ t ≤ b`, then `‖sewing Ξ s t - Ξ s t‖ ≤ 1 / (1 - 2 ^ (1 - θ)) * ω(s, t) ^ θ` for
`a ≤ s ≤ t ≤ b`. -/
theorem norm_sewing_sub_le_control (hθ : 1 < θ) (ω : ControlOn ℝ (Icc a b))
    (hδ : ∀ s u t, a ≤ s → s ≤ u → u ≤ t → t ≤ b →
      ‖Ξ s t - Ξ s u - Ξ u t‖ ≤ (ω.toFun s t : ℝ) ^ θ)
    {s t : ℝ} (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) :
    ‖sewing Ξ s t - Ξ s t‖ ≤ 1 / (1 - 2 ^ (1 - θ)) * (ω.toFun s t : ℝ) ^ θ := by
  -- The bound holds with `ω(s, t) + ε (t - s)` for every `ε > 0`; let `ε → 0`.
  have hcont : ContinuousAt (fun ε : ℝ ↦
      1 / (1 - 2 ^ (1 - θ)) * ((ω.toFun s t : ℝ) + ε * (t - s)) ^ θ) 0 :=
    ((continuous_const.add (continuous_id.mul continuous_const)).continuousAt.rpow_const
      (Or.inr (by linarith))).const_mul _
  have h := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  simp only [zero_mul, add_zero] at h
  exact ge_of_tendsto h (eventually_nhdsWithin_of_forall fun ε hε ↦
    (sewing_spec_clock hθ ω hδ hs ht hst hε).2.1)

/-- **The sewing lemma with a control**, partition sums: if `ω` is a control on `[a, b]`, `θ > 1`,
and `‖Ξ s t - Ξ s u - Ξ u t‖ ≤ ω(s, t) ^ θ` for `a ≤ s ≤ u ≤ t ≤ b`, then the Riemann sums of `Ξ`
along partitions of `[s, t]` converge to `sewing Ξ s t` as the mesh tends to zero, for
`a ≤ s` and `t ≤ b`. -/
theorem hasPartitionLimit_sewing_control (hθ : 1 < θ) (ω : ControlOn ℝ (Icc a b))
    (hδ : ∀ s u t, a ≤ s → s ≤ u → u ≤ t → t ≤ b →
      ‖Ξ s t - Ξ s u - Ξ u t‖ ≤ (ω.toFun s t : ℝ) ^ θ)
    {s t : ℝ} (hs : a ≤ s) (ht : t ≤ b) : HasPartitionLimit Ξ s t (sewing Ξ s t) := by
  rcases lt_or_ge t s with hts | hst
  · -- When `t < s` there are no partitions of `[s, t]`.
    refine hasPartitionLimit_iff.2 fun _ _ ↦
      ⟨1, one_pos, fun _ u hu hu0 hun _ ↦ absurd ?_ hts.not_ge⟩
    rw [← hu0, ← hun]
    exact hu (Fin.zero_le _)
  · exact (sewing_spec_clock hθ ω hδ hs ht hst one_pos).2.2 s t le_rfl hst le_rfl

/-- **The sewing lemma with a control** (Lyons–Caruana–Lévy, Theorem 4.3; Friz–Victoir,
Lemma 6.2, for the constant). Let `ω` be a control on `[a, b]`, `θ > 1`, and let the defect of
`Ξ` satisfy `‖Ξ s t - Ξ s u - Ξ u t‖ ≤ ω(s, t) ^ θ` for `a ≤ s ≤ u ≤ t ≤ b`. Then `sewing Ξ` is
additive on the simplex of `[a, b]`, `‖sewing Ξ s t - Ξ s t‖ ≤ 1 / (1 - 2 ^ (1 - θ)) * ω(s, t) ^ θ`,
and the Riemann sums of `Ξ` along partitions of `[s, t]` converge to `sewing Ξ s t` as the mesh
tends to zero. -/
theorem sewing_spec_control (hθ : 1 < θ) (ω : ControlOn ℝ (Icc a b))
    (hδ : ∀ s u t, a ≤ s → s ≤ u → u ≤ t → t ≤ b →
      ‖Ξ s t - Ξ s u - Ξ u t‖ ≤ (ω.toFun s t : ℝ) ^ θ) :
    (∀ s u t, a ≤ s → s ≤ u → u ≤ t → t ≤ b →
      sewing Ξ s t = sewing Ξ s u + sewing Ξ u t) ∧
    (∀ s t, a ≤ s → s ≤ t → t ≤ b →
      ‖sewing Ξ s t - Ξ s t‖ ≤ 1 / (1 - 2 ^ (1 - θ)) * (ω.toFun s t : ℝ) ^ θ) ∧
    (∀ s t, a ≤ s → s ≤ t → t ≤ b → HasPartitionLimit Ξ s t (sewing Ξ s t)) :=
  ⟨fun _ _ _ hs hsu hut ht ↦ (sewing_add_adjacent_control hθ ω hδ hs hsu hut ht).symm,
    fun _ _ hs hst ht ↦ norm_sewing_sub_le_control hθ ω hδ hs hst ht,
    fun _ _ hs _ ht ↦ hasPartitionLimit_sewing_control hθ ω hδ hs ht⟩

end Control

section Uniqueness

variable {a b : ℝ}

/-- A control on `[a, b]` can be split in halves: for `a ≤ s ≤ t ≤ b` there is `u ∈ [s, t]` with
`ω(s, u) ≤ ω(s, t) / 2` and `ω(u, t) ≤ ω(s, t) / 2`. -/
theorem ControlOn.exists_toFun_le_half (ω : ControlOn ℝ (Icc a b)) {s t : ℝ} (hs : a ≤ s)
    (hst : s ≤ t) (ht : t ≤ b) :
    ∃ u, s ≤ u ∧ u ≤ t ∧ (ω.toFun s u : ℝ) ≤ ω.toFun s t / 2 ∧
      (ω.toFun u t : ℝ) ≤ ω.toFun s t / 2 := by
  -- The intermediate value theorem for `r ↦ ω(s, r) - ω(r, t)` gives `ω(s, u) = ω(u, t)`.
  have hmem {r : ℝ} (hr : r ∈ Icc s t) : r ∈ Icc a b := ⟨hs.trans hr.1, hr.2.trans ht⟩
  have hf : ContinuousOn (fun r ↦ (ω.toFun s r : ℝ) - ω.toFun r t) (Icc s t) := by
    refine (NNReal.continuous_coe.comp_continuousOn (ω.continuous.comp
      (continuousOn_const.prodMk continuousOn_id) fun r hr ↦ ⟨⟨⟨hs, hst.trans ht⟩, hmem hr⟩,
        hr.1⟩)).sub (NNReal.continuous_coe.comp_continuousOn (ω.continuous.comp
      (continuousOn_id.prodMk continuousOn_const) fun r hr ↦ ⟨⟨hmem hr, ⟨hs.trans hst, ht⟩⟩,
        hr.2⟩))
  obtain ⟨u, hu, hu0⟩ := intermediate_value_Icc hst hf
    (show (0 : ℝ) ∈ Icc _ _ by simp [ω.zero_diag])
  have hsup := ω.superadd ⟨hs, hst.trans ht⟩ (hmem hu) ⟨hs.trans hst, ht⟩ hu.1 hu.2
  rw [← NNReal.coe_le_coe, NNReal.coe_add] at hsup
  exact ⟨u, hu.1, hu.2, by linarith [sub_eq_zero.mp hu0], by linarith [sub_eq_zero.mp hu0]⟩

/-- **Uniqueness in the sewing lemma with a control.** Let `ω` be a control on `[a, b]` and
`θ > 1`. A map `D` that is additive on the simplex of `[a, b]` and satisfies
`‖D s t‖ ≤ C ω(s, t) ^ θ` there vanishes on that simplex. -/
theorem ControlOn.eq_zero_of_norm_le_mul_rpow (ω : ControlOn ℝ (Icc a b)) (hθ : 1 < θ)
    {C : ℝ} {D : ℝ → ℝ → E}
    (hD : ∀ s u t, a ≤ s → s ≤ u → u ≤ t → t ≤ b → D s t = D s u + D u t)
    (hDω : ∀ s t, a ≤ s → s ≤ t → t ≤ b → ‖D s t‖ ≤ C * (ω.toFun s t : ℝ) ^ θ)
    {s t : ℝ} (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) : D s t = 0 := by
  -- Halving the control `k` times gives `‖D s t‖ ≤ C⁺ (2 ^ (1 - θ)) ^ k ω(s, t) ^ θ`.
  set r : ℝ := 2 ^ (1 - θ) with hr
  have hr0 : 0 ≤ r := by positivity
  have hk (k : ℕ) : ∀ s t, a ≤ s → s ≤ t → t ≤ b →
      ‖D s t‖ ≤ max C 0 * r ^ k * (ω.toFun s t : ℝ) ^ θ := by
    induction k with
    | zero =>
      intro s t hs hst ht
      rw [pow_zero, mul_one]
      exact (hDω s t hs hst ht).trans (by gcongr; exact le_max_left _ _)
    | succ k ih =>
      intro s t hs hst ht
      obtain ⟨u, hsu, hut, h₁, h₂⟩ := ω.exists_toFun_le_half hs hst ht
      have h₁' := Real.rpow_le_rpow (NNReal.coe_nonneg _) h₁ (by linarith : 0 ≤ θ)
      have h₂' := Real.rpow_le_rpow (NNReal.coe_nonneg _) h₂ (by linarith : 0 ≤ θ)
      have hhalf : 2 * ((ω.toFun s t : ℝ) / 2) ^ θ = r * (ω.toFun s t : ℝ) ^ θ := by
        rw [Real.div_rpow (NNReal.coe_nonneg _) zero_le_two, hr,
          Real.rpow_sub zero_lt_two, Real.rpow_one]
        ring
      have hC : 0 ≤ max C 0 * r ^ k := by positivity
      rw [hD s u t hs hsu hut ht]
      calc ‖D s u + D u t‖ ≤ ‖D s u‖ + ‖D u t‖ := norm_add_le _ _
        _ ≤ max C 0 * r ^ k * (ω.toFun s u : ℝ) ^ θ +
            max C 0 * r ^ k * (ω.toFun u t : ℝ) ^ θ :=
          add_le_add (ih s u hs hsu (hut.trans ht)) (ih u t (hs.trans hsu) hut ht)
        _ ≤ max C 0 * r ^ k * (2 * ((ω.toFun s t : ℝ) / 2) ^ θ) := by
          rw [two_mul, mul_add]
          exact add_le_add (mul_le_mul_of_nonneg_left h₁' hC) (mul_le_mul_of_nonneg_left h₂' hC)
        _ = max C 0 * r ^ (k + 1) * (ω.toFun s t : ℝ) ^ θ := by rw [hhalf, pow_succ]; ring
  have hlim : Tendsto (fun k : ℕ ↦ max C 0 * r ^ k * (ω.toFun s t : ℝ) ^ θ) atTop (𝓝 0) := by
    have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul (max C 0)).mul_const
      ((ω.toFun s t : ℝ) ^ θ)
  exact norm_le_zero_iff.mp (ge_of_tendsto' hlim fun k ↦ hk k s t hs hst ht)

end Uniqueness

end TauCeti
