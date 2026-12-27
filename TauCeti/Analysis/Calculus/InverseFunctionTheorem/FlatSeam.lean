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

For a single map sending the seam into the seam with injective derivative and positive
transverse derivative, `exists_openPartialHomeomorph_apply_eq_of_flatSeam` straightens it: some
side-preserving `Cⁿ` chart of the target turns it into a linear inclusion near the seam point.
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
      (hconv x hx).tendsto_apply (hseam.mono fun _ hi => hi x hx hρ)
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
    (hconv x₀ hx₀).tendsto_apply.eventually (hT.mem_nhds hy₀)
  filter_upwards [hE, hsF, hcentres] with i ⟨hei, his, hiT, hic⟩ hi hi₀
  have hfi : ∀ x ∈ (e i).source,
      (0 ≤ σ (e i x) ↔ 0 ≤ ρ x) ∧ (σ (e i x) = 0 ↔ ρ x = 0) :=
    fun x hx => by rw [show e i x = Φ i x from congrFun hei x]; exact hi x (hEU (his ▸ hx))
  exact ⟨hei, his, hiT, hi₀, hic, fun x hx => (hfi x hx).1, fun x hx => (hfi x hx).2⟩

/-! ### Immersion normal form at a flat seam -/

/-- If `D : E → F` is injective and its range is not contained in the hyperplane `ker σ`, then the
range has a complement `C` inside `ker σ`, and `(x, c) ↦ D x + c` is an equivalence `E × C ≃ F`. -/
private theorem exists_equiv_prod_ker_of_injective [FiniteDimensional ℝ F] {σ : F →L[ℝ] ℝ}
    {D : E →L[ℝ] F} (hinj : Function.Injective D) {v : E} (hv : σ (D v) ≠ 0) :
    ∃ (C : Submodule ℝ F) (L : (E × C) ≃L[ℝ] F),
      (∀ c : C, σ c = 0) ∧ ∀ p : E × C, L p = D p.1 + p.2 := by
  have : FiniteDimensional ℝ E := FiniteDimensional.of_injective D.toLinearMap hinj
  have hcod : Codisjoint σ.ker D.range := by
    rw [codisjoint_iff, eq_top_iff,
      ← LinearMap.span_singleton_sup_ker_eq_top (σ : F →ₗ[ℝ] ℝ) hv, sup_comm]
    exact sup_le_sup_left
      ((Submodule.span_singleton_le_iff_mem _ _).2 (LinearMap.mem_range_self _ v)) _
  obtain ⟨C, hCK, hC⟩ := hcod.exists_isCompl
  exact ⟨C, D.coprodSubtypeLEquivOfIsCompl hC.symm
    (LinearMap.ker_eq_bot (f := (D : E →ₗ[ℝ] F)).2 hinj),
    fun c ↦ LinearMap.mem_ker.1 (hCK c.property),
    fun p ↦ by simp [ContinuousLinearMap.coprodSubtypeLEquivOfIsCompl]⟩

/-- **Immersion normal form at a flat seam.** Let `f : E → F` be `Cⁿ`, `n ≥ 1`, on an open set
`s`, into a finite-dimensional space, and send the seam `ρ = 0` in `s` into the seam `σ = 0`.
At a seam point `x₀` where `Df` is injective with positive transverse derivative `σ (Df v)`,
`ρ v = 1`, there are a complement `C` of `E` in `F`, a continuous linear equivalence
`L : E × C ≃ F` and a `Cⁿ` chart `κ` of `F` with `Cⁿ` inverse, preserving the closed side
`0 ≤ σ`, in which `f` is the inclusion `x ↦ L (x, 0)` near `x₀`. -/
theorem exists_openPartialHomeomorph_apply_eq_of_flatSeam [FiniteDimensional ℝ F] {n : ℕ∞}
    (hn : 1 ≤ n) {ρ : E →L[ℝ] ℝ} {σ : F →L[ℝ] ℝ} {v x₀ : E} (hv : ρ v = 1) {s : Set E}
    (hs : IsOpen s) (hx₀ : x₀ ∈ s) (hρ₀ : ρ x₀ = 0) {f : E → F} (hf : ContDiffOn ℝ n f s)
    (hseam : ∀ x ∈ s, ρ x = 0 → σ (f x) = 0) (hinj : Function.Injective (fderiv ℝ f x₀))
    (hpos : 0 < σ (fderiv ℝ f x₀ v)) :
    ∃ (C : Submodule ℝ F) (L : (E × C) ≃L[ℝ] F) (κ : OpenPartialHomeomorph F F),
      κ.IsImage {y | 0 ≤ σ y} {y | 0 ≤ σ y} ∧ ContDiffOn ℝ n κ κ.source ∧
        ContDiffOn ℝ n κ.symm κ.target ∧ ∀ᶠ x in 𝓝 x₀, f x ∈ κ.source ∧ κ (f x) = L (x, 0) := by
  have hn' : (n : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (zero_lt_one.trans_le hn).ne'
  have : FiniteDimensional ℝ E := FiniteDimensional.of_injective (fderiv ℝ f x₀).toLinearMap hinj
  set D := fderiv ℝ f x₀
  have hfd : HasFDerivAt f D x₀ :=
    ((hf.differentiableOn hn').differentiableAt (hs.mem_nhds hx₀)).hasFDerivAt
  have hD := hfd.apply_eq_mul_of_flatSeam hv (hs.mem_nhds hx₀) hρ₀ hseam
  obtain ⟨C, L, hσC, hL⟩ := exists_equiv_prod_ker_of_injective hinj hpos.ne'
  -- The map `Ψ (x, c) = f x + c` has invertible derivative `L` at `(x₀, 0)`.
  let Ψ : E × C → F := fun p ↦ f p.1 + p.2
  have hΨ : ContDiffOn ℝ n Ψ (Prod.fst ⁻¹' s) :=
    (hf.comp contDiffOn_fst fun _ h ↦ h).add (C.subtypeL.contDiff.comp contDiff_snd).contDiffOn
  have hΨd : HasFDerivAt Ψ (L : E × C →L[ℝ] F) (x₀, 0) := by
    convert (hfd.comp (x₀, (0 : C)) hasFDerivAt_fst).add
      (C.subtypeL.hasFDerivAt.comp (x₀, (0 : C)) hasFDerivAt_snd) using 1
    · exact funext fun p ↦ by simp [Ψ]
    · exact ContinuousLinearMap.ext fun p ↦ by simp [hL]
  obtain ⟨e, -, -, -, -, -, he, hxe, hes, -, hsymm, hside, -, -, -⟩ :=
    exists_openPartialHomeomorph_tendstoContDiffAt_symm_of_flatSeam (l := (⊤ : Filter Unit))
      (ρ := ρ.comp (ContinuousLinearMap.fst ℝ E C)) (σ := σ) (v := (v, 0)) (by simpa using hv)
      (hs.preimage continuous_fst) hx₀ (by simpa using hρ₀) hn (Φ := fun _ ↦ Ψ)
      (Eventually.of_forall fun _ ↦ hΨ) hΨ
      (Eventually.of_forall fun _ p _ hp ↦ by simpa [Ψ, hσC] using hseam p.1 ‹_› hp)
      (fun p hp ↦
        (hΨ.contDiffAt ((hs.preimage continuous_fst).mem_nhds hp)).tendstoContDiffAt_const)
      ⟨L, hΨd.fderiv.symm⟩ (by simpa [hΨd.fderiv, hL] using hpos)
  -- The chart is the inverse of `Ψ` followed by `L`, which reads the side `0 ≤ ρ` as `0 ≤ σ`.
  refine ⟨C, L, e.symm.transHomeomorph L.toHomeomorph, fun y hy ↦ ?_, ?_, ?_, ?_⟩
  · have hy' : y ∈ e.target := by
      rwa [OpenPartialHomeomorph.transHomeomorph_source, OpenPartialHomeomorph.symm_source] at hy
    simp only [OpenPartialHomeomorph.transHomeomorph_apply, Function.comp_apply,
      ContinuousLinearEquiv.coe_toHomeomorph, mem_ofPred_eq, hL, map_add, hσC, add_zero]
    -- `hD` is not a `simp` lemma: its right-hand side contains an instance of its left-hand side.
    rw [hD, mul_nonneg_iff_of_pos_left hpos]
    simpa using hside.symm_apply_mem_iff hy'
  · exact L.contDiff.comp_contDiffOn hsymm
  · rw [OpenPartialHomeomorph.transHomeomorph_symm_apply,
      OpenPartialHomeomorph.transHomeomorph_target, OpenPartialHomeomorph.symm_symm,
      OpenPartialHomeomorph.symm_target, he]
    exact (hΨ.mono hes).comp L.symm.contDiff.contDiffOn fun _ hy ↦ hy
  · have hcont : Continuous fun x : E ↦ ((x, 0) : E × C) := by fun_prop
    filter_upwards [hcont.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hxe)] with x hx
    have hfx : e (x, 0) = f x := by simp [he, Ψ]
    refine ⟨hfx ▸ e.map_source hx, ?_⟩
    rw [OpenPartialHomeomorph.transHomeomorph_apply, Function.comp_apply, ← hfx, e.left_inv hx,
      ContinuousLinearEquiv.coe_toHomeomorph]

end TauCeti
