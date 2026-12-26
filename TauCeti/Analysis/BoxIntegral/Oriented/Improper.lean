/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoxIntegral.Oriented.Hake
import TauCeti.Topology.Algebra.IsUniformGroup.SeparatedLimits
import Mathlib.Analysis.Normed.Module.Completion

/-!
# Two-sided improper Henstock integrals

Hake's theorem identifies the integral on a compact interval with the limit of integrals
over interior intervals as the two endpoints approach the boundary independently.
The product filter is essential here, since linked cutoffs can allow cancellation between
divergent contributions at opposite endpoints.

In particular, a convergent improper integral of a locally interval-integrable function
gives its Henstock integral without requiring absolute integrability up to the endpoints.

See V. I. Bogachev, *Measure Theory*, Vol. 1, Theorem 5.7.8, p. 357.
-/

public section

open Filter Set Topology MeasureTheory

namespace TauCeti.BoxIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : ℝ → E} {G : ℝ → ℝ → E} {a b : ℝ} {y : E}

private theorem iff_tendsto_of_completeSpace [CompleteSpace E] (hab : a < b)
    (hG : ∀ ⦃c d⦄, a < c → c < d → d < b → HasHenstockIntervalIntegral f c d (G c d)) :
    HasHenstockIntervalIntegral f a b y ↔
      Tendsto (fun p : ℝ × ℝ ↦ G p.1 p.2) (𝓝[>] a ×ˢ 𝓝[<] b) (𝓝 y) := by
  obtain ⟨m, ham, hmb⟩ := exists_between hab
  have hL (c) (hc : c ∈ Ioo a m) := hG hc.1 hc.2 hmb
  have hR (d) (hd : d ∈ Ioo m b) := hG ham hd.1 hd.2
  -- On a whole product neighborhood the two summands depend on separate cutoffs.
  have heq : (fun p : ℝ × ℝ ↦ G p.1 m + G m p.2) =ᶠ[𝓝[>] a ×ˢ 𝓝[<] b]
      fun p ↦ G p.1 p.2 := by
    filter_upwards [prod_mem_prod (Ioo_mem_nhdsGT ham) (Ioo_mem_nhdsLT hmb)] with p hp
    exact (hG hp.1.1 (hp.1.2.trans hp.2.1) hp.2.2).add_eq (hL _ hp.1) (hR _ hp.2)
  constructor
  · intro h
    obtain ⟨u, v, hu, hv, rfl⟩ := h.split_of_le ham.le hmb.le
    have hl := (hasHenstockIntervalIntegral_iff_tendsto_left ham hL).mp hu
    have hr := (hasHenstockIntervalIntegral_iff_tendsto_right hmb hR).mp hv
    exact ((hl.comp tendsto_fst).add (hr.comp tendsto_snd)).congr' heq
  · intro h
    obtain ⟨u, v, hu, hv, rfl⟩ :=
      (h.congr' heq.symm).exists_tendsto_add_prod (u := fun c ↦ G c m) (v := G m)
    exact ((hasHenstockIntervalIntegral_iff_tendsto_left ham hL).mpr hu).trans
      ((hasHenstockIntervalIntegral_iff_tendsto_right hmb hR).mpr hv)

/-- **Two-sided Hake theorem**. If `G c d` is the Henstock integral on each interior interval
`[c, d]`, then the integral on `[a, b]` is `y` exactly when `G c d` tends to `y` as `c → a⁺`
and `d → b⁻` independently. The target space need not be complete. -/
theorem hasHenstockIntervalIntegral_iff_tendsto_prod (hab : a < b)
    (hG : ∀ ⦃c d⦄, a < c → c < d → d < b → HasHenstockIntervalIntegral f c d (G c d)) :
    HasHenstockIntervalIntegral f a b y ↔
      Tendsto (fun p : ℝ × ℝ ↦ G p.1 p.2) (𝓝[>] a ×ˢ 𝓝[<] b) (𝓝 y) := by
  -- The limits of the separate pieces may only exist in the completion.
  let e := UniformSpace.Completion.toComplₗᵢ (𝕜 := ℝ) (E := E)
  rw [← e.hasHenstockIntervalIntegral_comp_iff, e.isometry.tendsto_nhds_iff]
  exact iff_tendsto_of_completeSpace (G := fun c d ↦ e (G c d)) hab fun _ _ hc hcd hd ↦
    e.hasHenstockIntervalIntegral_comp_iff.mpr (hG hc hcd hd)

/-- For a function interval integrable on every interior interval, the Henstock integral
on `[a, b]` is characterized by the two-sided improper limit of the interval integrals. -/
theorem hasHenstockIntervalIntegral_iff_tendsto_intervalIntegral [CompleteSpace E] (hab : a < b)
    (hf : ∀ ⦃c d⦄, a < c → c < d → d < b → IntervalIntegrable f volume c d) :
    HasHenstockIntervalIntegral f a b y ↔
      Tendsto (fun p : ℝ × ℝ ↦ ∫ t in p.1..p.2, f t) (𝓝[>] a ×ˢ 𝓝[<] b) (𝓝 y) :=
  hasHenstockIntervalIntegral_iff_tendsto_prod (G := fun c d ↦ ∫ t in c..d, f t) hab
    fun _ _ hc hcd hd ↦ (hf hc hcd hd).hasHenstockIntervalIntegral

end TauCeti.BoxIntegral
