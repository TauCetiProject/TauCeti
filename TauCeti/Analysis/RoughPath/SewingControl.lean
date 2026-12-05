/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.RoughPath.Control
public import TauCeti.Analysis.RoughPath.Sewing
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# The sewing lemma with a control

Let `ω` be a control on `[a, b]` and `θ > 1`. If the defect of a germ `Ξ` is bounded by
`ω(s, t) ^ θ` on the simplex of `[a, b]`, then `sewing Ξ` is additive there, it is within
`1 / (1 - 2 ^ (1 - θ)) * ω(s, t) ^ θ` of `Ξ s t`, and it is the limit of the Riemann sums of `Ξ`
as the mesh tends to zero.

The proof reduces to the Hölder form of the sewing lemma by a change of time. If the defect of
`Ξ` is at most `(τ t - τ s) ^ θ` for a continuous strictly increasing clock `τ`, then read on the
clock (through the inverse of `τ`) `Ξ` has defect at most `(ρ - σ) ^ θ`, so the Hölder form
applies; partition limits pass back through the change of time
(`TauCeti.HasPartitionLimit.of_comp`), which identifies the result with `sewing Ξ`. A monotone
clock `τ` is handled through the strictly increasing clocks `τ + ε id` and `ε → 0`. For a control,
the clock `ω(c, ·)` on `[c, d]` is monotone and continuous, and superadditivity gives
`ω(s, t) ≤ ω(c, t) - ω(c, s)`; on `[s, t]` with `c = s` the bound reads `K ω(s, t) ^ θ`.

## Main results

* `TauCeti.exists_germ_comp_eq`: a germ with defect at most `(τ t - τ s) ^ θ` for a continuous
  strictly increasing `τ` is a germ of Hölder type read on the clock `τ`.
* `TauCeti.sewing_spec_of_strictMonoOn`, `TauCeti.sewing_spec_of_monotoneOn`: the sewing lemma for
  a defect bounded by `(τ t - τ s) ^ θ`, `θ > 1`, with `τ` continuous and strictly increasing,
  respectively monotone.
* `TauCeti.sewing_spec_control`: the sewing lemma with a control: additivity, the error bound
  `‖sewing Ξ s t - Ξ s t‖ ≤ 1 / (1 - 2 ^ (1 - θ)) * ω(s, t) ^ θ`, and convergence of the Riemann
  sums.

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

/-- **Reading a germ on a clock.** Let `τ` be continuous and strictly increasing on `[c, d]`, and
let the defect of `Ξ` be at most `(τ t - τ s) ^ θ` on the simplex of `[c, d]`. Then there is a germ
`Ξ'` with defect at most `(ρ - σ) ^ θ` on the simplex of `[τ c, τ d]` such that
`Ξ' (τ s) (τ t) = Ξ s t` for `c ≤ s ≤ t ≤ d`. -/
theorem exists_germ_comp_eq (hτ : StrictMonoOn τ (Icc c d))
    (hτc : ContinuousOn τ (Icc c d))
    (hδ : ∀ s u t, c ≤ s → s ≤ u → u ≤ t → t ≤ d →
      ‖Ξ s t - Ξ s u - Ξ u t‖ ≤ (τ t - τ s) ^ θ) :
    ∃ Ξ' : ℝ → ℝ → E, (∀ σ μ ρ, τ c ≤ σ → σ ≤ μ → μ ≤ ρ → ρ ≤ τ d →
      ‖Ξ' σ ρ - Ξ' σ μ - Ξ' μ ρ‖ ≤ (ρ - σ) ^ θ) ∧
      ∀ s t, c ≤ s → s ≤ t → t ≤ d → Ξ' (τ s) (τ t) = Ξ s t := by
  rcases lt_or_ge d c with hdc | hcd
  · refine ⟨0, fun σ μ ρ _ hσμ hμρ _ ↦ ?_, fun s t hs hst ht ↦ absurd hdc (by linarith)⟩
    simpa using Real.rpow_nonneg (sub_nonneg.2 (hσμ.trans hμρ)) θ
  -- The inverse clock `g`.
  set g := Function.invFunOn τ (Icc c d)
  have hgτ : ∀ x ∈ Icc c d, g (τ x) = x := fun x hx ↦ hτ.injOn.leftInvOn_invFunOn hx
  have himg : ∀ σ ∈ Icc (τ c) (τ d), g σ ∈ Icc c d ∧ τ (g σ) = σ := fun σ hσ ↦ by
    have hσ' : σ ∈ τ '' Icc c d := intermediate_value_Icc hcd hτc hσ
    exact ⟨Function.invFunOn_mem hσ', Function.invFunOn_eq hσ'⟩
  have hgmono : ∀ σ ρ, σ ∈ Icc (τ c) (τ d) → ρ ∈ Icc (τ c) (τ d) → σ ≤ ρ → g σ ≤ g ρ :=
    fun σ ρ hσ hρ hσρ ↦ (hτ.le_iff_le (himg σ hσ).1 (himg ρ hρ).1).1
      (by rw [(himg σ hσ).2, (himg ρ hρ).2]; exact hσρ)
  refine ⟨fun σ ρ ↦ Ξ (g σ) (g ρ), fun σ μ ρ hσ hσμ hμρ hρ ↦ ?_, fun s t hs hst ht ↦ ?_⟩
  · have hσ' : σ ∈ Icc (τ c) (τ d) := ⟨hσ, hσμ.trans (hμρ.trans hρ)⟩
    have hμ' : μ ∈ Icc (τ c) (τ d) := ⟨hσ.trans hσμ, hμρ.trans hρ⟩
    have hρ' : ρ ∈ Icc (τ c) (τ d) := ⟨hσ.trans (hσμ.trans hμρ), hρ⟩
    have h := hδ _ _ _ (himg σ hσ').1.1 (hgmono σ μ hσ' hμ' hσμ) (hgmono μ ρ hμ' hρ' hμρ)
      (himg ρ hρ').1.2
    rwa [(himg σ hσ').2, (himg ρ hρ').2] at h
  · simp only [hgτ s ⟨hs, hst.trans ht⟩, hgτ t ⟨hs.trans hst, ht⟩]

/-- **The sewing lemma on a clock.** Let `τ` be continuous and strictly increasing on `[c, d]`,
`θ > 1`, and let the defect of `Ξ` be at most `(τ t - τ s) ^ θ` for `c ≤ s ≤ u ≤ t ≤ d`. Then
`sewing Ξ` is additive on the simplex of `[c, d]`, it is within
`1 / (1 - 2 ^ (1 - θ)) * (τ t - τ s) ^ θ` of `Ξ s t`, and it is the limit of the Riemann sums of
`Ξ` along partitions of `[s, t]` of vanishing mesh. -/
theorem sewing_spec_of_strictMonoOn [CompleteSpace E] (hθ : 1 < θ)
    (hτ : StrictMonoOn τ (Icc c d)) (hτc : ContinuousOn τ (Icc c d))
    (hδ : ∀ s u t, c ≤ s → s ≤ u → u ≤ t → t ≤ d →
      ‖Ξ s t - Ξ s u - Ξ u t‖ ≤ (τ t - τ s) ^ θ) :
    (∀ s u t, c ≤ s → s ≤ u → u ≤ t → t ≤ d →
      sewing Ξ s t = sewing Ξ s u + sewing Ξ u t) ∧
    (∀ s t, c ≤ s → s ≤ t → t ≤ d →
      ‖sewing Ξ s t - Ξ s t‖ ≤ 1 / (1 - 2 ^ (1 - θ)) * (τ t - τ s) ^ θ) ∧
    (∀ s t, c ≤ s → s ≤ t → t ≤ d → HasPartitionLimit Ξ s t (sewing Ξ s t)) := by
  rcases lt_or_ge d c with hdc | hcd
  · refine ⟨fun s u t hs hsu hut ht ↦ ?_, fun s t hs hst ht ↦ ?_, fun s t hs hst ht ↦ ?_⟩ <;>
      exact absurd hdc (by linarith)
  obtain ⟨Ξ', hδ', hΞ'⟩ := exists_germ_comp_eq hτ hτc hδ
  have hδ'' : ∀ σ μ ρ, τ c ≤ σ → σ ≤ μ → μ ≤ ρ → ρ ≤ τ d →
      ‖Ξ' σ ρ - Ξ' σ μ - Ξ' μ ρ‖ ≤ 1 * (ρ - σ) ^ θ := fun σ μ ρ h₁ h₂ h₃ h₄ ↦
    (hδ' σ μ ρ h₁ h₂ h₃ h₄).trans_eq (one_mul _).symm
  have hτmem : ∀ x, c ≤ x → x ≤ d → τ c ≤ τ x ∧ τ x ≤ τ d := fun x hx hx' ↦
    ⟨hτ.monotoneOn (left_mem_Icc.2 hcd) ⟨hx, hx'⟩ hx,
      hτ.monotoneOn ⟨hx, hx'⟩ (right_mem_Icc.2 hcd) hx'⟩
  -- The sewing map of `Ξ'`, read back on `[s, t]`, is a partition limit of `Ξ`.
  have hP : ∀ s t, c ≤ s → s ≤ t → t ≤ d → HasPartitionLimit Ξ s t (sewing Ξ' (τ s) (τ t)) := by
    intro s t hs hst ht
    have hsub : Icc s t ⊆ Icc c d := Icc_subset_Icc hs ht
    exact HasPartitionLimit.of_comp (hτ.monotoneOn.mono hsub)
      (isCompact_Icc.uniformContinuousOn_of_continuous (hτc.mono hsub))
      (fun x y hx hxy hy ↦ hΞ' x y (hs.trans hx) hxy (hy.trans ht))
      (hasPartitionLimit_sewing hθ hδ'' (hτmem s hs (hst.trans ht)).1
        (hτmem t (hs.trans hst) ht).2)
  have heq : ∀ s t, c ≤ s → s ≤ t → t ≤ d → sewing Ξ s t = sewing Ξ' (τ s) (τ t) :=
    fun s t hs hst ht ↦ (hP s t hs hst ht).sewing_eq hst
  refine ⟨fun s u t hs hsu hut ht ↦ ?_, fun s t hs hst ht ↦ ?_,
    fun s t hs hst ht ↦ heq s t hs hst ht ▸ hP s t hs hst ht⟩
  · rw [heq s t hs (hsu.trans hut) ht, heq s u hs hsu (hut.trans ht),
      heq u t (hs.trans hsu) hut ht]
    exact (sewing_add_adjacent hθ hδ'' (hτmem s hs (hsu.trans (hut.trans ht))).1
      (hτ.monotoneOn ⟨hs, hsu.trans (hut.trans ht)⟩ ⟨hs.trans hsu, hut.trans ht⟩ hsu)
      (hτ.monotoneOn ⟨hs.trans hsu, hut.trans ht⟩ ⟨hs.trans (hsu.trans hut), ht⟩ hut)
      (hτmem t (hs.trans (hsu.trans hut)) ht).2).symm
  · have h := norm_sewing_sub_le hθ hδ'' (hτmem s hs (hst.trans ht)).1
      (hτ.monotoneOn ⟨hs, hst.trans ht⟩ ⟨hs.trans hst, ht⟩ hst) (hτmem t (hs.trans hst) ht).2
    rwa [hΞ' s t hs hst ht, ← heq s t hs hst ht] at h

/-- **The sewing lemma on a monotone clock.** Let `τ` be continuous and monotone on `[c, d]`,
`θ > 1`, and let the defect of `Ξ` be at most `(τ t - τ s) ^ θ` for `c ≤ s ≤ u ≤ t ≤ d`. Then
`sewing Ξ` is additive on the simplex of `[c, d]`, it is within
`1 / (1 - 2 ^ (1 - θ)) * (τ t - τ s) ^ θ` of `Ξ s t`, and it is the limit of the Riemann sums of
`Ξ` along partitions of `[s, t]` of vanishing mesh. -/
theorem sewing_spec_of_monotoneOn [CompleteSpace E] (hθ : 1 < θ)
    (hτ : MonotoneOn τ (Icc c d)) (hτc : ContinuousOn τ (Icc c d))
    (hδ : ∀ s u t, c ≤ s → s ≤ u → u ≤ t → t ≤ d →
      ‖Ξ s t - Ξ s u - Ξ u t‖ ≤ (τ t - τ s) ^ θ) :
    (∀ s u t, c ≤ s → s ≤ u → u ≤ t → t ≤ d →
      sewing Ξ s t = sewing Ξ s u + sewing Ξ u t) ∧
    (∀ s t, c ≤ s → s ≤ t → t ≤ d →
      ‖sewing Ξ s t - Ξ s t‖ ≤ 1 / (1 - 2 ^ (1 - θ)) * (τ t - τ s) ^ θ) ∧
    (∀ s t, c ≤ s → s ≤ t → t ≤ d → HasPartitionLimit Ξ s t (sewing Ξ s t)) := by
  -- The strictly increasing clocks `τ + ε id` dominate `τ`.
  have key (ε : ℝ) (hε : 0 < ε) :=
    sewing_spec_of_strictMonoOn (τ := fun r ↦ τ r + ε * r) hθ
      (fun x hx y hy hxy ↦ add_lt_add_of_le_of_lt (hτ hx hy hxy.le)
        (mul_lt_mul_of_pos_left hxy hε))
      (hτc.add (continuous_const.mul continuous_id).continuousOn) fun s u t hs hsu hut ht ↦
      (hδ s u t hs hsu hut ht).trans (Real.rpow_le_rpow
        (sub_nonneg.2 (hτ ⟨hs, (hsu.trans hut).trans ht⟩ ⟨hs.trans (hsu.trans hut), ht⟩
          (hsu.trans hut)))
        (by nlinarith [hsu.trans hut]) (by linarith))
  refine ⟨(key 1 one_pos).1, fun s t hs hst ht ↦ ?_, (key 1 one_pos).2.2⟩
  -- The bound holds with `τ t - τ s + ε (t - s)` for every `ε > 0`; let `ε → 0`.
  have hcont : ContinuousAt (fun ε : ℝ ↦
      1 / (1 - 2 ^ (1 - θ)) * (τ t + ε * t - (τ s + ε * s)) ^ θ) 0 :=
    ((((continuous_const.add (continuous_id.mul continuous_const)).sub
      (continuous_const.add (continuous_id.mul continuous_const))).continuousAt).rpow_const
        (Or.inr (by linarith))).const_mul _
  have h := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  simp only [zero_mul, add_zero] at h
  exact ge_of_tendsto h (eventually_nhdsWithin_of_forall fun ε hε ↦
    (key ε hε).2.1 s t hs hst ht)

/-- **The sewing lemma with a control** (Lyons–Caruana–Lévy, Theorem 4.3; Friz–Victoir,
Lemma 6.2, for the constant). Let `ω` be a control on `[a, b]`, `θ > 1`, and let the defect of
`Ξ` satisfy `‖Ξ s t - Ξ s u - Ξ u t‖ ≤ ω(s, t) ^ θ` for `a ≤ s ≤ u ≤ t ≤ b`. Then `sewing Ξ` is
additive on the simplex of `[a, b]`, `‖sewing Ξ s t - Ξ s t‖ ≤ 1 / (1 - 2 ^ (1 - θ)) * ω(s, t) ^ θ`,
and the Riemann sums of `Ξ` along partitions of `[s, t]` converge to `sewing Ξ s t` as the mesh
tends to zero. -/
theorem sewing_spec_control [CompleteSpace E] {a b : ℝ} (hθ : 1 < θ)
    (ω : ControlOn ℝ (Icc a b))
    (hδ : ∀ s u t, a ≤ s → s ≤ u → u ≤ t → t ≤ b →
      ‖Ξ s t - Ξ s u - Ξ u t‖ ≤ (ω.toFun s t : ℝ) ^ θ) :
    (∀ s u t, a ≤ s → s ≤ u → u ≤ t → t ≤ b →
      sewing Ξ s t = sewing Ξ s u + sewing Ξ u t) ∧
    (∀ s t, a ≤ s → s ≤ t → t ≤ b →
      ‖sewing Ξ s t - Ξ s t‖ ≤ 1 / (1 - 2 ^ (1 - θ)) * (ω.toFun s t : ℝ) ^ θ) ∧
    (∀ s t, a ≤ s → s ≤ t → t ≤ b → HasPartitionLimit Ξ s t (sewing Ξ s t)) := by
  -- On `[c, d] ⊆ [a, b]`, the clock `ω(c, ·)` is continuous and monotone and dominates `ω`.
  have hclock (c d : ℝ) (hac : a ≤ c) (hdb : d ≤ b) :=
    sewing_spec_of_monotoneOn (τ := fun r ↦ (ω.toFun c r : ℝ)) (c := c) (d := d) hθ
      (fun x hx y hy hxy ↦ NNReal.coe_le_coe.2 (ω.toFun_le_toFun_right
        ⟨hac, hx.1.trans (hx.2.trans hdb)⟩ ⟨hac.trans hx.1, hx.2.trans hdb⟩
        ⟨hac.trans hy.1, hy.2.trans hdb⟩ hx.1 hxy))
      (NNReal.continuous_coe.comp_continuousOn (ω.continuous.comp
        (continuousOn_const.prodMk continuousOn_id) fun r hr ↦
          ⟨⟨⟨hac, hr.1.trans (hr.2.trans hdb)⟩, ⟨hac.trans hr.1, hr.2.trans hdb⟩⟩, hr.1⟩))
      fun s u t hs hsu hut ht ↦ (hδ s u t (hac.trans hs) hsu hut (ht.trans hdb)).trans
        (Real.rpow_le_rpow (ω.toFun s t).coe_nonneg (by
          have := ω.superadd ⟨hac, hs.trans ((hsu.trans hut).trans (ht.trans hdb))⟩
            ⟨hac.trans hs, (hsu.trans hut).trans (ht.trans hdb)⟩
            ⟨hac.trans (hs.trans (hsu.trans hut)), ht.trans hdb⟩ hs (hsu.trans hut)
          have h : (ω.toFun c s : ℝ) + ω.toFun s t ≤ ω.toFun c t := by exact_mod_cast this
          linarith) (by linarith))
  refine ⟨(hclock a b le_rfl le_rfl).1, fun s t hs hst ht ↦ ?_, (hclock a b le_rfl le_rfl).2.2⟩
  simpa [ω.zero_diag] using (hclock s t hs ht).2.1 s t le_rfl hst le_rfl

end TauCeti
