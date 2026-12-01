/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L1Space.AEEqFun
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Identifying `Lᵖ` limits with almost-everywhere limits

When a family `f i` converges to `F` in `Lp E p μ` (`1 ≤ p`) along a countably generated
nontrivial filter `l` and representatives `h i` of `f i` converge almost everywhere to `h_lim`
along `l`, convergence in `Lᵖ` gives convergence in measure, hence an almost-everywhere convergent
subsequence, so `F` agrees almost everywhere with `h_lim`
(`MeasureTheory.Lp.ae_eq_of_tendsto_of_ae_tendsto`). For `p = 1`, this yields integrability of
`h_lim` and identifies `F` with its `L¹` class (`MeasureTheory.integrable_and_eq_toL1_of_tendsto`).

## Main results

* `MeasureTheory.Lp.ae_eq_of_tendsto_of_ae_tendsto`: an `Lᵖ` limit agrees almost everywhere with
  the almost-everywhere limit of its representatives.
* `MeasureTheory.integrable_and_eq_toL1_of_tendsto`: an `L¹` limit of integrable functions
  converging almost everywhere to `h_lim` shows `h_lim` is integrable and equals its `L¹` class.
-/

public section

open Filter Topology
open scoped ENNReal

namespace MeasureTheory

/-- If `f i` converges to `F` in `Lp E p μ` along a countably generated nontrivial filter `l`,
and representatives `h i` of `f i` converge almost everywhere to `h_lim` along `l`, then `F`
agrees almost everywhere with `h_lim`. -/
theorem Lp.ae_eq_of_tendsto_of_ae_tendsto {α ι E : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup E] {p : ℝ≥0∞} [Fact (1 ≤ p)] {l : Filter ι}
    [l.NeBot] [l.IsCountablyGenerated] {f : ι → Lp E p μ} {F : Lp E p μ}
    {h : ι → α → E} {h_lim : α → E}
    (hcoe : ∀ i, (f i : α → E) =ᵐ[μ] h i) (hLp : Tendsto f l (𝓝 F))
    (hae : ∀ᵐ x ∂μ, Tendsto (fun i => h i x) l (𝓝 (h_lim x))) :
    (F : α → E) =ᵐ[μ] h_lim := by
  obtain ⟨ns, hns, hns_ae⟩ :=
    ((tendstoInMeasure_of_tendsto_Lp hLp).congr_left hcoe).exists_seq_tendsto_ae'
  filter_upwards [hns_ae, hae] with x hx_lim hlim_x
  exact tendsto_nhds_unique hx_lim (hlim_x.comp hns)

/-- If integrable functions `h i` converge almost everywhere to `h_lim` along a countably generated
nontrivial filter `l` while their `L¹` classes converge to `F`, then `h_lim` is integrable and its
`L¹` class equals `F`. -/
theorem integrable_and_eq_toL1_of_tendsto {α ι E : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup E] {l : Filter ι} [l.NeBot]
    [l.IsCountablyGenerated] {h : ι → α → E} {h_lim : α → E} {F : Lp E 1 μ}
    (hh : ∀ i, Integrable (h i) μ)
    (hL1 : Tendsto (fun i => (hh i).toL1 (h i)) l (𝓝 F))
    (hae : ∀ᵐ x ∂μ, Tendsto (fun i => h i x) l (𝓝 (h_lim x))) :
    ∃ hh_lim : Integrable h_lim μ, F = hh_lim.toL1 h_lim := by
  have h_eq : (F : α → E) =ᵐ[μ] h_lim :=
    Lp.ae_eq_of_tendsto_of_ae_tendsto (fun i => (hh i).coeFn_toL1) hL1 hae
  have hh_lim : Integrable h_lim μ := (L1.integrable_coeFn F).congr h_eq
  exact ⟨hh_lim, Lp.ext (h_eq.trans hh_lim.coeFn_toL1.symm)⟩

end MeasureTheory
