/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Local.Little
public import TauCeti.Analysis.Holder.Distribution
public import TauCeti.Analysis.Holder.Little.Basic
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.Holder.CompLinear
import TauCeti.Analysis.Holder.Little.Cutoff
import TauCeti.Analysis.Holder.Localization
import TauCeti.Analysis.Holder.Zygmund.Little
import TauCeti.Topology.MetricSpace.Holder

/-!
# Distributions that are little `C^{k,α}` near a point

Let `T` be a complex distribution on an open subset `Ω` of a finite-dimensional real inner product
space `E`, let `k : ℕ` and `0 < α < 1`. The little Hölder–Zygmund space `c^{k+α} = b^{k+α}_{∞,∞}`
is the closure of the Schwartz functions in the Hölder–Zygmund space `𝒞^{k+α} = B^{k+α}_{∞,∞}`,
and `T` is `c^{k+α}` near `x` (`Distribution.IsLocallyMemLittleBesovAt`) when its cut-offs by test
functions supported near `x` lie in `c^{k+α}`. This file identifies this local regularity with
local membership in the little Hölder space `h^{k,α}`
(`TauCeti.CkHolderSpace.littleHolder`): the elements of `C_b^{k,α}` whose `k`-th derivative has
`α`-Hölder difference quotients tending to zero at small scales. It is the little counterpart of
`Distribution.isLocallyMemBesovAt_iff_isLocallyCkHolderAt`, and the local form of the
characterization `TauCeti.BesovSpace.mem_littleBesov_iff_memLittleHolder_and_tendsto_cocompact` of
`c^{k+α}`, in which vanishing at infinity no longer enters.

* `T` is `c^{k+α}` near `x` exactly when, near `x`, it is integration against an element of
  `h^{k,α}` (`Distribution.isLocallyMemLittleBesovAt_iff_exists_mem_littleHolder`).
* Local data suffice: if `T` is integration on an open convex neighbourhood `s` of `x` against a
  function that is `C^k` on `s` with bounded derivatives there and whose `k`-th derivative has
  vanishing small-scale `α`-Hölder quotients on `s`, then `T` is `c^{k+α}` near `x`
  (`Distribution.isLocallyMemLittleBesovAt_of_contDiffOn`).
* A function with values in a finite-dimensional space, continuous near `x`, has all its real
  components `c^{k+α}` near `x`, as distributions, exactly when it is `C^k` on a neighbourhood of
  `x` on which its `k`-th derivative is little `α`-Hölder
  (`Distribution.forall_isLocallyMemLittleBesovAt_ofFun_iff`). This reads local little
  Hölder–Zygmund regularity off the function itself, as needed for sections of vector bundles read
  in charts.

The arguments are those of the `C^{k,α}` case. If `χ T ∈ c^{k+α}` for a test function `χ` equal
to one near `x`, then `T` agrees near `x` with the `C^{k,α}` representative of `χ T`
(`Distribution.apply_eq_integral_toCkHolderSpace_of_memBesov_cutoffTempered`), whose `k`-th
derivative is little `α`-Hölder. Conversely, a compactly supported element of `h^{k,α}` vanishes at
infinity, so it lies in `c^{k+α}`; a local function is turned into one by a smooth cutoff, which
keeps the `k`-th derivative little Hölder
(`TauCeti.memLittleHolder_iteratedFDeriv_cutoff_smul_of_thickening_subset`).

## References

* M. E. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI*, September 2008,
  Lecture I, (3.32)–(3.34) (the Zygmund spaces and the Hölder spaces).
* A. Lunardi, *Analytic Semigroups and Optimal Regularity in Parabolic Problems*, Birkhäuser
  (1995), Chapter 0 (little Hölder spaces).
-/

public section

noncomputable section

open MeasureTheory Filter Set TopologicalSpace TemperedDistribution BoundedContinuousFunction
open TauCeti Complex
open scoped ENNReal NNReal Topology SchwartzMap Distributions ContDiff

namespace Distribution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Opens E} {k : ℕ} {α : ℝ≥0} {T : 𝓓'(Ω, ℂ)} {x : E}

/-- **Local little Hölder–Zygmund regularity gives a little Hölder representative.** For
`0 < α < 1`, a complex distribution that is `c^{k+α} = b^{k+α}_{∞,∞}` near `x` is, near `x`,
integration against an element of the little Hölder space `h^{k,α}`. -/
theorem IsLocallyMemLittleBesovAt.exists_mem_littleHolder {φ : ContDiffBump (0 : E)}
    (hα0 : 0 < α) (hα1 : α < 1) (h : T.IsLocallyMemLittleBesovAt φ (k + α) ∞ x) :
    ∃ U ∈ 𝓝 x, U ⊆ Ω ∧ ∃ f ∈ CkHolderSpace.littleHolder k α E ℂ,
      ∀ ψ : 𝓓(Ω, ℝ), tsupport ψ ⊆ U → T ψ = ∫ y, ψ y • f y := by
  -- `χ T ∈ c^{k+α}` is represented by `f ∈ C_b^{k,α}`, and `T = χ T` where `χ = 1`.
  obtain ⟨χ, hχ, hχT⟩ := isLocallyMemLittleBesovAt_iff_exists_memLittleBesov_cutoffTempered.1 h
  refine ⟨{y | χ y = 1} ∩ Ω, inter_mem hχ (Ω.isOpen.mem_nhds h.mem), inter_subset_right, _, ?_,
    fun ψ hψ ↦ apply_eq_integral_toCkHolderSpace_of_memBesov_cutoffTempered hα0 hα1 hχT.memBesov
      (hψ.trans inter_subset_left)⟩
  rw [CkHolderSpace.mem_littleHolder_iff]
  exact ((BesovSpace.mem_littleBesov_iff_memLittleHolder_and_tendsto_cocompact φ k hα0 hα1).1
    (hχT.memBesov.toBesovSpace_mem_littleBesov_iff.2 hχT)).1

/-- A distribution that agrees near `x` with a compactly supported element of `h^{k,α}` is
`c^{k+α}` near `x`: such an element vanishes at infinity, so it lies in `c^{k+α}`. -/
private theorem isLocallyMemLittleBesovAt_of_hasCompactSupport (φ : ContDiffBump (0 : E))
    (hα0 : 0 < α) (hα1 : α < 1) {U : Set E} (hU : U ∈ 𝓝 x) (hUΩ : U ⊆ Ω)
    {f : CkHolderSpace k α E ℂ} (hf : f ∈ CkHolderSpace.littleHolder k α E ℂ)
    (hfc : HasCompactSupport f) (hT : ∀ ψ : 𝓓(Ω, ℝ), tsupport ψ ⊆ U → T ψ = ∫ y, ψ y • f y) :
    T.IsLocallyMemLittleBesovAt φ (k + α) ∞ x := by
  have hu : (toLpTop volume ℂ f.toBoundedContinuousFunction : 𝓢'(E, ℂ)).MemLittleBesov φ
      (k + α) ∞ := by
    rw [← BesovSpace.toDistr_ofCkHolderSpace φ k f, BesovSpace.memLittleBesov_toDistr_iff,
      BesovSpace.ofCkHolderSpace_mem_littleBesov_iff φ hα0 hα1]
    exact ⟨CkHolderSpace.mem_littleHolder_iff.1 hf, hfc.is_zero_at_infty⟩
  -- For `χ` supported in `U` and equal to one near `x`, `χ T = χ f ∈ c^{k+α}`.
  obtain ⟨χ, hχ1, hχU⟩ := TestFunction.exists_complex_cutoff_tsupport_subset (n := ⊤)
    isCompact_singleton isOpen_interior
    (singleton_subset_iff.2 (mem_interior_iff_mem_nhds.2 hU)) (interior_subset.trans hUΩ)
  rw [nhdsSet_singleton] at hχ1
  refine isLocallyMemLittleBesovAt_iff_exists_memLittleBesov_cutoffTempered.2 ⟨χ, hχ1, ?_⟩
  rw [cutoffTempered_eq_smulLeftCLM_toLpTop hT (hχU.trans interior_subset)]
  exact hu.smulLeftCLM_testFunction χ

/-- **Local data suffice.** Let `0 < α < 1` and let `s ⊆ Ω` be an open convex neighbourhood of
`x`. If `T` is integration on `s` against a function `f` that is `C^k` on `s`, with derivatives
through order `k` bounded on `s` and with `k`-th derivative whose `α`-Hölder quotients on `s`
tend to zero at small scales, then `T` is `c^{k+α} = b^{k+α}_{∞,∞}` near `x`. -/
theorem isLocallyMemLittleBesovAt_of_contDiffOn (φ : ContDiffBump (0 : E)) (hα0 : 0 < α)
    (hα1 : α < 1) {s : Set E} {f : E → ℂ} {M : ℝ≥0} (hs : IsOpen s) (hc : Convex ℝ s)
    (hxs : x ∈ s) (hsΩ : s ⊆ Ω) (hf : ContDiffOn ℝ k f s)
    (hfb : ∀ i ≤ k, ∀ y ∈ s, ‖iteratedFDeriv ℝ i f y‖ ≤ M)
    (hfl : MemLittleHolder α (s.domRestrict (iteratedFDeriv ℝ k f)))
    (hT : ∀ ψ : 𝓓(Ω, ℝ), tsupport ψ ⊆ s → T ψ = ∫ y, ψ y • f y) :
    T.IsLocallyMemLittleBesovAt φ (k + α) ∞ x := by
  -- The `k`-th derivative is bounded and little Hölder on `s`, hence Hölder there.
  obtain ⟨δ, hδ, hδf⟩ := memLittleHolder_iff.1 hfl 1 one_pos
  have hfH : HolderOnWith (1 + 2 * M * δ.toNNReal ^ (-(α : ℝ))) α (iteratedFDeriv ℝ k f) s := by
    refine HolderOnWith.of_dist_lt_of_dist_le (Real.toNNReal_pos.2 hδ)
      (fun y hy z hz hyz ↦ ?_) fun y hy z hz ↦ ?_
    · rw [Real.coe_toNNReal _ hδ.le] at hyz
      simpa [Subtype.dist_eq] using hδf ⟨y, hy⟩ ⟨z, hz⟩ hyz
    · refine (dist_le_norm_add_norm _ _).trans ?_
      push_cast
      linarith [hfb k le_rfl y hy, hfb k le_rfl z hz]
  -- A bump `χ` equal to one on `ball x (r / 4)` and supported well inside `s` turns `f` into
  -- `χ f`, a compactly supported element of `h^{k,α}` which agrees with `f` on `ball x (r / 4)`.
  obtain ⟨r, hr, hrs⟩ := Metric.isOpen_iff.1 hs x hxs
  let χ : ContDiffBump x := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have hχs : tsupport χ ⊆ s := by
    rw [χ.tsupport_eq]
    exact (Metric.closedBall_subset_ball (show r / 2 < r by linarith)).trans hrs
  have hχδ : Metric.thickening (r / 4).toNNReal (tsupport χ) ⊆ s := by
    rw [χ.tsupport_eq, Real.coe_toNNReal _ (by positivity)]
    exact (thickening_closedBall (by positivity) (show (0 : ℝ) ≤ r / 2 by positivity) x
      ).trans_subset ((Metric.ball_subset_ball (show r / 4 + r / 2 ≤ r by linarith)).trans hrs)
  obtain ⟨N, hN0, hN⟩ := χ.hasCompactSupport.exists_bound_iteratedFDeriv χ.contDiff (k + 1)
  have hχb (i : ℕ) (hi : i ≤ k + 1) (y : E) : ‖iteratedFDeriv ℝ i χ y‖ ≤ (⟨N, hN0⟩ : ℝ≥0) :=
    hN i hi y
  let g := CkHolderSpace.cutoff hf χ.contDiff hs hc hχs hα1.le hfb hχb hfH
  have hg (y : E) : g y = χ y • f y :=
    CkHolderSpace.cutoff_apply hf χ.contDiff hs hc hχs hα1.le hfb hχb hfH y
  have hgl : g ∈ CkHolderSpace.littleHolder k α E ℂ := by
    rw [CkHolderSpace.mem_littleHolder_iff, show (g : E → ℂ) = fun y ↦ χ y • f y from funext hg]
    refine memLittleHolder_iteratedFDeriv_cutoff_smul_of_thickening_subset hf χ.contDiff
      (Real.toNNReal_pos.2 (by positivity)) hχδ hα1 hfb hχb fun ε hε ↦ ?_
    obtain ⟨η, hη, h⟩ := memLittleHolder_iff.1 hfl ε hε
    exact ⟨η, hη, fun y hy z hz hyz ↦ h ⟨y, hy⟩ ⟨z, hz⟩ hyz⟩
  have hgc : HasCompactSupport g := by
    rw [show (g : E → ℂ) = fun y ↦ χ y • f y from funext hg]
    exact χ.hasCompactSupport.smul_right
  refine isLocallyMemLittleBesovAt_of_hasCompactSupport φ hα0 hα1
    (Metric.ball_mem_nhds x (by positivity : 0 < r / 4))
    ((Metric.ball_subset_ball (by linarith)).trans (hrs.trans hsΩ)) hgl hgc fun ψ hψ ↦ ?_
  rw [hT ψ (hψ.trans ((Metric.ball_subset_ball (by linarith)).trans hrs))]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [hg]
  by_cases hy : y ∈ tsupport ψ
  · simp [χ.one_of_mem_closedBall (Metric.ball_subset_closedBall (hψ hy))]
  · simp [image_eq_zero_of_notMem_tsupport hy]

/-- **A little Hölder function is little Hölder–Zygmund.** For `0 < α < 1`, a complex
distribution that is, near `x`, integration against an element of the little Hölder space
`h^{k,α}` is `c^{k+α} = b^{k+α}_{∞,∞}` near `x`. -/
theorem isLocallyMemLittleBesovAt_of_mem_littleHolder (φ : ContDiffBump (0 : E)) (hα0 : 0 < α)
    (hα1 : α < 1) {U : Set E} (hU : U ∈ 𝓝 x) (hUΩ : U ⊆ Ω) {f : CkHolderSpace k α E ℂ}
    (hf : f ∈ CkHolderSpace.littleHolder k α E ℂ)
    (hT : ∀ ψ : 𝓓(Ω, ℝ), tsupport ψ ⊆ U → T ψ = ∫ y, ψ y • f y) :
    T.IsLocallyMemLittleBesovAt φ (k + α) ∞ x := by
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 hU
  rw [CkHolderSpace.mem_littleHolder_iff] at hf
  exact isLocallyMemLittleBesovAt_of_contDiffOn φ hα0 hα1 (M := ‖f‖₊) Metric.isOpen_ball
    (convex_ball x r) (Metric.mem_ball_self hr) (hrU.trans hUΩ) f.contDiff.contDiffOn
    (fun i hi y _ ↦ f.norm_iteratedFDeriv_apply_le hi y)
    (hf.comp_lipschitzWith (LipschitzWith.subtypeVal _)) fun ψ hψ ↦ hT ψ (hψ.trans hrU)

/-- **Local little Hölder–Zygmund regularity is local little Hölder regularity.** For
`0 < α < 1`, a complex distribution is `c^{k+α} = b^{k+α}_{∞,∞}` near `x` exactly when, near
`x`, it is integration against an element of the little Hölder space `h^{k,α}`. -/
theorem isLocallyMemLittleBesovAt_iff_exists_mem_littleHolder (φ : ContDiffBump (0 : E))
    (hα0 : 0 < α) (hα1 : α < 1) :
    T.IsLocallyMemLittleBesovAt φ (k + α) ∞ x ↔
      ∃ U ∈ 𝓝 x, U ⊆ Ω ∧ ∃ f ∈ CkHolderSpace.littleHolder k α E ℂ,
        ∀ ψ : 𝓓(Ω, ℝ), tsupport ψ ⊆ U → T ψ = ∫ y, ψ y • f y :=
  ⟨IsLocallyMemLittleBesovAt.exists_mem_littleHolder hα0 hα1,
    fun ⟨_, hU, hUΩ, _, hf, hT⟩ ↦ isLocallyMemLittleBesovAt_of_mem_littleHolder φ hα0 hα1 hU hUΩ
      hf hT⟩

/-! ### Vector-valued functions read through their components -/

section Components

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The direction of `Distribution.forall_isLocallyMemLittleBesovAt_ofFun_iff` from the
components to the function. -/
private theorem exists_contDiffOn_memLittleHolder_of_forall_isLocallyMemLittleBesovAt
    [FiniteDimensional ℝ F] (hα0 : 0 < α) (hα1 : α < 1) {φ : ContDiffBump (0 : E)} {g : E → F}
    (hg : LocallyIntegrableOn g Ω) {U : Set E} (hU : U ∈ 𝓝 x) (hgU : ContinuousOn g U)
    (hx : x ∈ Ω)
    (h : ∀ v : F →L[ℝ] ℝ,
      (ofFun Ω (fun y ↦ (v (g y) : ℂ)) volume ⊤).IsLocallyMemLittleBesovAt φ (k + α) ∞ x) :
    ∃ N ∈ 𝓝 x, ContDiffOn ℝ k g N ∧ MemLittleHolder α (N.domRestrict (iteratedFDeriv ℝ k g)) := by
  -- The components `y ↦ b.coord j (g y)` in a basis `b` agree near `x` with functions
  -- `f j ∈ h^{k,α}`, so near `x` the map `g` is `∑ j, Re (f j y) • b j`.
  choose V hV _ f hfl hf using fun j ↦
    (h (LinearMap.toContinuousLinearMap ((Module.finBasis ℝ F).coord j))).exists_mem_littleHolder
      hα0 hα1
  obtain ⟨r, hr, heq⟩ := exists_ball_eqOn_sum_reCLM_smulRight hg hU hgU hx hV
    (fun j ↦ (f j).contDiff.continuous) hf
  set A : Fin (Module.finrank ℝ F) → ℂ →L[ℝ] F := fun j ↦ reCLM.smulRight (Module.finBasis ℝ F j)
  have hcd : ContDiff ℝ k fun y ↦ ∑ j, A j (f j y) :=
    ContDiff.sum fun j _ ↦ (A j).contDiff.comp (f j).contDiff
  have hD : (Metric.ball x r).domRestrict (iteratedFDeriv ℝ k g) =
      (iteratedFDeriv ℝ k fun y ↦ ∑ j, A j (f j y)) ∘ Subtype.val := by
    ext1 z
    exact ((heq.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds z.property)).iteratedFDeriv ℝ
      k).eq_of_nhds
  refine ⟨Metric.ball x r, Metric.ball_mem_nhds x hr, hcd.contDiffOn.congr heq, ?_⟩
  rw [hD]
  exact (memLittleHolder_iteratedFDeriv_sum_comp_left A (fun j ↦ (f j).contDiff)
    fun j ↦ CkHolderSpace.mem_littleHolder_iff.1 (hfl j)).comp_lipschitzWith
    (LipschitzWith.subtypeVal _)

/-- The direction of `Distribution.forall_isLocallyMemLittleBesovAt_ofFun_iff` from the function
to the components. -/
private theorem isLocallyMemLittleBesovAt_ofFun_of_contDiffOn
    (φ : ContDiffBump (0 : E)) (hα0 : 0 < α) (hα1 : α < 1) {g : E → F}
    (hg : LocallyIntegrableOn g Ω) (hx : x ∈ Ω) {N : Set E} (hN : N ∈ 𝓝 x)
    (hgN : ContDiffOn ℝ k g N) (hgl : MemLittleHolder α (N.domRestrict (iteratedFDeriv ℝ k g)))
    (v : F →L[ℝ] ℝ) :
    (ofFun Ω (fun y ↦ (v (g y) : ℂ)) volume ⊤).IsLocallyMemLittleBesovAt φ (k + α) ∞ x := by
  -- On a small ball around `x`, the component `v ∘ g` has bounded derivatives and a little
  -- `α`-Hölder `k`-th derivative.
  set T : F →L[ℝ] ℂ := ofRealCLM.comp v
  obtain ⟨r, hr, C, hC⟩ :=
    ((hgN.contDiffAt hN).continuousLinearMap_comp T).exists_ball_bound_iteratedFDeriv
  obtain ⟨ρ, hρ, hρN⟩ := Metric.mem_nhds_iff.1
    (inter_mem (inter_mem hN (Ω.isOpen.mem_nhds hx)) (Metric.ball_mem_nhds x hr))
  have hDT (z : Metric.ball x ρ) : iteratedFDeriv ℝ k (fun y ↦ T (g y)) z =
      ContinuousLinearMap.compContinuousMultilinearMapL ℝ _ F ℂ T
        (iteratedFDeriv ℝ k g z) :=
    T.iteratedFDeriv_comp_left (hgN.contDiffAt (mem_of_superset
      (Metric.isOpen_ball.mem_nhds z.property) fun y hy ↦ (hρN hy).1.1)) le_rfl
  have hl : MemLittleHolder α ((Metric.ball x ρ).domRestrict
      (iteratedFDeriv ℝ k fun y ↦ T (g y))) := by
    rw [show (Metric.ball x ρ).domRestrict (iteratedFDeriv ℝ k fun y ↦ T (g y)) =
        ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin k ↦ E) F ℂ T ∘
          (Metric.ball x ρ).domRestrict (iteratedFDeriv ℝ k g) from funext hDT]
    exact (ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin k ↦ E) F ℂ
      T).lipschitzWith.comp_memLittleHolder
        (hgl.domRestrict_of_subset (fun y hy ↦ (hρN hy).1.1 : Metric.ball x ρ ⊆ N))
  refine isLocallyMemLittleBesovAt_of_contDiffOn φ hα0 hα1 (f := fun y ↦ T (g y))
    (M := C.toNNReal) Metric.isOpen_ball (convex_ball x ρ) (Metric.mem_ball_self hρ)
    (fun y hy ↦ (hρN hy).1.2) (T.contDiff.comp_contDiffOn (hgN.mono fun y hy ↦ (hρN hy).1.1))
    (fun i hi y hy ↦ (hC i hi y (hρN hy).2).trans (Real.le_coe_toNNReal C)) hl fun ψ _ ↦ ?_
  have hTg : LocallyIntegrableOn (fun y ↦ (v (g y) : ℂ)) Ω :=
    T.locallyIntegrableOn_comp hg
  rw [ofFun_apply hTg]
  simp [T]

/-- **Local little Hölder–Zygmund regularity through the components.** Let `g` be a function with
values in a finite-dimensional space `F`, locally integrable on `Ω` and continuous on a
neighbourhood of `x ∈ Ω`, and let `0 < α < 1`. Every real component `y ↦ v (g y)` of `g`, as a
complex distribution on `Ω`, is `c^{k+α} = b^{k+α}_{∞,∞}` near `x` exactly when `g` is `C^k` on a
neighbourhood `N` of `x` on which its `k`-th derivative has `α`-Hölder quotients tending to zero at
small scales. -/
theorem forall_isLocallyMemLittleBesovAt_ofFun_iff [FiniteDimensional ℝ F]
    (φ : ContDiffBump (0 : E)) (hα0 : 0 < α) (hα1 : α < 1) {g : E → F}
    (hg : LocallyIntegrableOn g Ω) {U : Set E} (hU : U ∈ 𝓝 x) (hgU : ContinuousOn g U)
    (hx : x ∈ Ω) :
    (∀ v : F →L[ℝ] ℝ,
        (ofFun Ω (fun y ↦ (v (g y) : ℂ)) volume ⊤).IsLocallyMemLittleBesovAt φ (k + α) ∞ x) ↔
      ∃ N ∈ 𝓝 x, ContDiffOn ℝ k g N ∧ MemLittleHolder α (N.domRestrict (iteratedFDeriv ℝ k g)) :=
  ⟨exists_contDiffOn_memLittleHolder_of_forall_isLocallyMemLittleBesovAt hα0 hα1 hg hU hgU hx,
    fun ⟨_, hN, hgN, hgl⟩ ↦ isLocallyMemLittleBesovAt_ofFun_of_contDiffOn φ hα0 hα1 hg hx hN hgN
      hgl⟩

end Components

end Distribution
