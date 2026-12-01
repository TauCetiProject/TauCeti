/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.InverseFunctionTheorem.Family
public import Mathlib.Topology.OpenPartialHomeomorph.IsImage
import TauCeti.Analysis.Calculus.FDeriv.Hyperplane

/-!
# Common inverse charts at a flat seam

A family of maps preserving a flat seam and converging in `Cⁿ`, whose limit derivative is
invertible with positive transverse component, has common ambient inverse charts around a seam
point. The common source is open and straddles the seam, and each chart maps the closed side
`0 ≤ ρ` onto `0 ≤ σ` and the seam onto the seam. The ambient inverse jets converge on one common
target across the seam. Side preservation is stated with `OpenPartialHomeomorph.IsImage`, so
`IsImage.symm_apply_mem_iff` gives it for the inverses on their targets.
-/

public section

open Filter Metric Set Topology
open scoped ContDiff

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem exists_common_open_flatSeam_preserved {ι : Type*} {l : Filter ι} {n : ℕ∞}
    {ρ : E →L[ℝ] ℝ} {σ : F →L[ℝ] ℝ} {v x₀ : E} (hv : ρ v = 1)
    {s : Set E} (hs : IsOpen s) (hx₀ : x₀ ∈ s) (hρ₀ : ρ x₀ = 0) (hn : 1 ≤ n)
    {Φ : ι → E → F} {Φ₀ : E → F}
    (hΦ : ∀ᶠ i in l, ContDiffOn ℝ n (Φ i) s) (hΦ₀ : ContDiffOn ℝ n Φ₀ s)
    (hseam : ∀ᶠ i in l, ∀ x ∈ s, ρ x = 0 → σ (Φ i x) = 0)
    (hseam₀ : ∀ x ∈ s, ρ x = 0 → σ (Φ₀ x) = 0)
    (hconv : TendstoContDiffAt ℝ n Φ Φ₀ l x₀)
    (hpos₀ : 0 < σ (fderiv ℝ Φ₀ x₀ v)) :
    ∃ U : Set E, IsOpen U ∧ x₀ ∈ U ∧ U ⊆ s ∧
      (∀ x ∈ U, (0 ≤ σ (Φ₀ x) ↔ 0 ≤ ρ x) ∧ (σ (Φ₀ x) = 0 ↔ ρ x = 0)) ∧
      ∀ᶠ i in l, ∀ x ∈ U, (0 ≤ σ (Φ i x) ↔ 0 ≤ ρ x) ∧ (σ (Φ i x) = 0 ↔ ρ x = 0) := by
  have hn' : (n : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (zero_lt_one.trans_le hn).ne'
  have hEval : Continuous (fun A : E →L[ℝ] F => σ (A v)) :=
    σ.continuous.comp (ContinuousLinearMap.apply ℝ F v).continuous
  have hePos : ∀ᶠ p in l ×ˢ 𝓝 x₀, 0 < σ (fderiv ℝ (Φ p.1) p.2 v) :=
    (hEval.continuousAt.tendsto.comp (hconv.tendsto_fderiv hn)).eventually
      (isOpen_Ioi.mem_nhds hpos₀)
  have hePos₀ : ∀ᶠ x in 𝓝 x₀, 0 < σ (fderiv ℝ Φ₀ x v) :=
    (hEval.continuousAt.tendsto.comp
      ((hΦ₀.contDiffAt (hs.mem_nhds hx₀)).continuousAt_fderiv hn').tendsto).eventually
      (isOpen_Ioi.mem_nhds hpos₀)
  obtain ⟨pa, hpa, pb, hpb, hpab⟩ := eventually_prod_iff.mp hePos
  obtain ⟨r, hr, hrB⟩ := Metric.eventually_nhds_iff_ball.mp
    ((hpb.and hePos₀).and (hs.mem_nhds hx₀))
  let p : E → E := fun x => x - ρ x • v
  let U := ball x₀ r ∩ p ⁻¹' ball x₀ r
  have hp : Continuous p := continuous_id.sub (ρ.continuous.smul continuous_const)
  have hOpen : IsOpen U := isOpen_ball.inter (isOpen_ball.preimage hp)
  have hxU : x₀ ∈ U := by simp [U, p, hρ₀, hr]
  have hBs : ball x₀ r ⊆ s := fun x hx => (hrB x hx).2
  have hUs : U ⊆ s := inter_subset_left.trans hBs
  have hxsign (f : E → F) (hd : ContDiffOn ℝ n f s)
      (hse : ∀ x ∈ s, ρ x = 0 → σ (f x) = 0)
      (hz : ∀ x ∈ ball x₀ r, 0 < σ (fderiv ℝ f x v)) :
      ∀ x ∈ U, (0 ≤ σ (f x) ↔ 0 ≤ ρ x) ∧ (σ (f x) = 0 ↔ ρ x = 0) :=
    fun x hx => transverse_nonneg_and_eq_zero_iff_of_mem_convex hv isOpen_ball (convex_ball x₀ r)
      ((hd.mono hBs).differentiableOn hn') (fun z hz => hse z (hBs hz)) hz hx.1 hx.2
  refine ⟨U, hOpen, hxU, hUs, hxsign Φ₀ hΦ₀ hseam₀ (fun x hx => (hrB x hx).1.2), ?_⟩
  filter_upwards [hpa, hΦ, hseam] with i hi hc hse
  exact hxsign (Φ i) hc hse fun x hx => hpab hi (hrB x hx).1.1

/-- The inverse function theorem at a flat seam. Let `Φ i` converge to `Φ₀` in `Cⁿ` (`n ≥ 1`)
at every point of an open set `s` along a nontrivial filter, let each eventual `Φ i` send the
seam `ρ = 0` in `s` into the seam `σ = 0`, and let `x₀ ∈ s` lie on the seam, with `DΦ₀ x₀`
invertible and positive transverse derivative `σ (DΦ₀ x₀ v)` for some `v` with `ρ v = 1`.
Then the limit and all eventual maps are charts with one common open source around `x₀`, which
straddles the seam, and one common open target `T` around `Φ₀ x₀`. Each chart maps the closed
side `0 ≤ ρ` onto the closed side `0 ≤ σ` and the seam `ρ = 0` onto the seam `σ = 0`, in the
sense of `OpenPartialHomeomorph.IsImage`, and the inverse jets converge through order `n` on
`T`. -/
theorem exists_openPartialHomeomorph_tendstoContDiffAt_symm_of_flatSeam [CompleteSpace E]
    {ι : Type*} {l : Filter ι} [l.NeBot] {n : ℕ∞}
    {ρ : E →L[ℝ] ℝ} {σ : F →L[ℝ] ℝ} {v x₀ : E} (hv : ρ v = 1)
    {s : Set E} (hs : IsOpen s) (hx₀ : x₀ ∈ s) (hρ₀ : ρ x₀ = 0) (hn : 1 ≤ n)
    {Φ : ι → E → F} {Φ₀ : E → F}
    (hΦ : ∀ᶠ i in l, ContDiffOn ℝ n (Φ i) s) (hΦ₀ : ContDiffOn ℝ n Φ₀ s)
    (hseam : ∀ᶠ i in l, ∀ x ∈ s, ρ x = 0 → σ (Φ i x) = 0)
    (hconv : ∀ x ∈ s, TendstoContDiffAt ℝ n Φ Φ₀ l x)
    (hinv : (fderiv ℝ Φ₀ x₀).IsInvertible)
    (hpos₀ : 0 < σ (fderiv ℝ Φ₀ x₀ v)) :
    ∃ (e₀ : OpenPartialHomeomorph E F) (e : ι → OpenPartialHomeomorph E F) (T : Set F),
      IsOpen T ∧ Φ₀ x₀ ∈ T ∧ σ (Φ₀ x₀) = 0 ∧ ⇑e₀ = Φ₀ ∧ x₀ ∈ e₀.source ∧ e₀.source ⊆ s ∧
      T ⊆ e₀.target ∧ ContDiffOn ℝ n e₀.symm e₀.target ∧
      e₀.IsImage {x | 0 ≤ ρ x} {y | 0 ≤ σ y} ∧ e₀.IsImage {x | ρ x = 0} {y | σ y = 0} ∧
      (∀ᶠ i in l, ⇑(e i) = Φ i ∧ (e i).source = e₀.source ∧ T ⊆ (e i).target ∧
        Φ i x₀ ∈ T ∧ ContDiffOn ℝ n (e i).symm (e i).target ∧
        (e i).IsImage {x | 0 ≤ ρ x} {y | 0 ≤ σ y} ∧
        (e i).IsImage {x | ρ x = 0} {y | σ y = 0}) ∧
      ∀ y ∈ T, TendstoContDiffAt ℝ n (fun i => ⇑(e i).symm) e₀.symm l y := by
  have hseam₀ : ∀ x ∈ s, ρ x = 0 → σ (Φ₀ x) = 0 := fun x hx hρ =>
    (isClosed_eq σ.continuous continuous_const).mem_of_tendsto
      ((hconv x hx).tendsto.comp (tendsto_id.prodMk tendsto_const_nhds))
      (hseam.mono fun _ hi => hi x hx hρ)
  obtain ⟨U, hU, hxU, hUs, hs₀, hsF⟩ :=
    exists_common_open_flatSeam_preserved hv hs hx₀ hρ₀ hn hΦ hΦ₀ hseam hseam₀
      (hconv x₀ hx₀) hpos₀
  obtain ⟨e₀, e, T, hT, hy₀, he₀, hxE, hEU, hT₀, hc₀, hE, hInv⟩ :=
    exists_openPartialHomeomorph_tendstoContDiffAt_symm hU hxU hn
      (hΦ.mono fun _ hi => hi.mono hUs) (hΦ₀.mono hUs) (fun x hx => hconv x (hUs hx)) hinv
  have hf₀ : ∀ x ∈ e₀.source, (0 ≤ σ (e₀ x) ↔ 0 ≤ ρ x) ∧ (σ (e₀ x) = 0 ↔ ρ x = 0) :=
    fun x hx => by rw [show e₀ x = Φ₀ x from congrFun he₀ x]; exact hs₀ x (hEU hx)
  refine ⟨e₀, e, T, hT, hy₀, hseam₀ x₀ hx₀ hρ₀, he₀, hxE, hEU.trans hUs, hT₀,
    hc₀, fun x hx => (hf₀ x hx).1, fun x hx => (hf₀ x hx).2, ?_, hInv⟩
  have hcentres : ∀ᶠ i in l, Φ i x₀ ∈ T :=
    ((hconv x₀ hx₀).tendsto.comp (tendsto_id.prodMk tendsto_const_nhds)).eventually
      (hT.mem_nhds hy₀)
  filter_upwards [hE, hsF, hcentres] with i ⟨hei, his, hiT, hic⟩ hi hi₀
  have hfi : ∀ x ∈ (e i).source,
      (0 ≤ σ (e i x) ↔ 0 ≤ ρ x) ∧ (σ (e i x) = 0 ↔ ρ x = 0) :=
    fun x hx => by rw [show e i x = Φ i x from congrFun hei x]; exact hi x (hEU (his ▸ hx))
  exact ⟨hei, his, hiT, hi₀, hic, fun x hx => (hfi x hx).1, fun x hx => (hfi x hx).2⟩

end TauCeti
