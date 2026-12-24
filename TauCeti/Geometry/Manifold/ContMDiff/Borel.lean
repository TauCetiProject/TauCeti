/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Geometry.Manifold.Algebra.SMul
import TauCeti.Analysis.Calculus.ContDiff.Borel
import TauCeti.Analysis.Calculus.SmoothSeries.Comp
import TauCeti.Geometry.Manifold.ContMDiff.ChartCutoff
import TauCeti.Geometry.Manifold.PartitionOfUnity.ChartCutoffs

/-!
# Borel's lemma with parameters in a manifold

Let `N` be a σ-compact Hausdorff manifold without boundary and let `a m : N → F` be smooth
functions, for `m : ℕ`, with values in a Banach space. Borel's lemma with parameters produces a
smooth function `f` on `ℝ × N` whose derivative of order `m` in the first variable at `t = 0` is
`a m`, and which vanishes for `|t| ≥ δ`, for any prescribed `δ > 0`
(`TauCeti.exists_contMDiff_iteratedDeriv_fst_eq`).

The solution also inherits the flatness of the data: if all the functions `a m` have vanishing
derivatives of every order along a smooth curve `γ` at time `s`, then so do the functions
`f (t, ·)`. This is what allows the lemma to be applied to several hypersurfaces in turn, without
destroying at one of them what was achieved at the others.

The proof sums Borel's series (`TauCeti.exists_contDiff_hasSum_iteratedFDeriv_smul`) in charts, and
patches the sums with smooth cutoffs subordinate to the charts.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, Theorem 1.2.6.
-/

public section

open Filter Function Set
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E H N F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- A function all of whose derivatives vanish at `s` keeps this property after multiplication by
a smooth function. -/
private theorem iteratedDeriv_smul_eq_zero {u : ℝ → ℝ} {v : ℝ → F} {s : ℝ}
    (hu : ContDiffAt ℝ ∞ u s) (hv : ContDiffAt ℝ ∞ v s) (h : ∀ k, iteratedDeriv k v s = 0)
    (k : ℕ) : iteratedDeriv k (fun r ↦ u r • v r) s = 0 := by
  have hk : (k : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
  have := iteratedDerivWithin_smul (mem_univ s) uniqueDiffOn_univ
    (hu.of_le hk).contDiffWithinAt (hv.of_le hk).contDiffWithinAt
  simp only [iteratedDerivWithin_univ, h, smul_zero, Finset.sum_const_zero] at this
  exact this

section Chart

variable {e : OpenPartialHomeomorph N E} {ρ : N → ℝ}

/-- A smooth function supported in a compact subset of the domain of a chart is, read in the chart,
the restriction of a smooth compactly supported function on the model space. -/
private theorem exists_contDiff_hasCompactSupport_apply_eq_smul
    (he : ContMDiffOn I 𝓘(ℝ, E) ∞ e e.source) (he' : ContMDiffOn 𝓘(ℝ, E) I ∞ e.symm e.target)
    (hρ : ContMDiff I 𝓘(ℝ) ∞ ρ) (hρc : IsCompact (tsupport ρ)) (hρe : tsupport ρ ⊆ e.source)
    {a : N → F} (ha : ContMDiff I 𝓘(ℝ, F) ∞ a) :
    ∃ b : E → F, ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧ ∀ x ∈ e.source, b (e x) = ρ x • a x := by
  let κ : PartialDiffeomorph 𝓘(ℝ, E) I E N ∞ :=
    { e.symm.toPartialEquiv with
      open_source := e.open_target
      open_target := e.open_source
      contMDiffOn_toFun := he'
      contMDiffOn_invFun := he }
  have hsub : tsupport (fun x ↦ ρ x • a x) ⊆ tsupport ρ := tsupport_smul_subset_left ρ a
  refine ⟨e.target.indicator ((fun x ↦ ρ x • a x) ∘ e.symm),
    (κ.contMDiff_indicator_comp (hρ.smul ha) (hρc.of_isClosed_subset (isClosed_tsupport _) hsub)
      (hsub.trans hρe)).contDiff,
    .intro (hρc.image_of_continuousOn (e.continuousOn.mono hρe)) fun y hy ↦ ?_,
    fun x hx ↦ by simp [hx]⟩
  by_cases hyt : y ∈ e.target
  · have : e.symm y ∉ tsupport ρ := fun h ↦ hy ⟨_, h, e.right_inv hyt⟩
    simp [hyt, image_eq_zero_of_notMem_tsupport this]
  · exact indicator_of_notMem hyt _

/-- A function on `ℝ × N` which is smooth when read in a chart, and which vanishes over the
complement of a closed subset of the domain of the chart, is smooth. -/
private theorem contMDiff_of_apply_eq_comp_chart (he : ContMDiffOn I 𝓘(ℝ, E) ∞ e e.source)
    (hρe : tsupport ρ ⊆ e.source) {G : ℝ × E → F} (hG : ContDiff ℝ ∞ G) {g : ℝ × N → F}
    (hgG : ∀ t, ∀ x ∈ e.source, g (t, x) = G (t, e x)) (hg0 : ∀ t, ∀ x ∉ tsupport ρ, g (t, x) = 0) :
    ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ, F) ∞ g := by
  intro p
  by_cases hp : p.2 ∈ e.source
  · refine ContMDiffAt.congr_of_eventuallyEq (f := fun q : ℝ × N ↦ G (q.1, e q.2)) ?_ ?_
    · exact hG.contMDiff.contMDiffAt.comp p (contMDiffAt_fst.prodMk_space
        ((he.contMDiffAt (e.open_source.mem_nhds hp)).comp p contMDiffAt_snd))
    · filter_upwards [continuousAt_snd.preimage_mem_nhds (e.open_source.mem_nhds hp)] with q hq
      exact hgG q.1 q.2 hq
  · refine (contMDiffAt_const (c := (0 : F))).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_snd.preimage_mem_nhds
      ((isClosed_tsupport ρ).isOpen_compl.mem_nhds fun h ↦ hp (hρe h))] with q hq
    exact hg0 q.1 q.2 hq

/-- **Borel's lemma in a chart.** The conclusion of `TauCeti.exists_contMDiff_iteratedDeriv_fst_eq`
for the functions `ρ • a m`, where `ρ` is smooth with compact support in the domain of a chart. -/
private theorem exists_contMDiff_iteratedDeriv_eq_smul [CompleteSpace F]
    (he : ContMDiffOn I 𝓘(ℝ, E) ∞ e e.source) (he' : ContMDiffOn 𝓘(ℝ, E) I ∞ e.symm e.target)
    (hρ : ContMDiff I 𝓘(ℝ) ∞ ρ) (hρc : IsCompact (tsupport ρ)) (hρe : tsupport ρ ⊆ e.source)
    {a : ℕ → N → F} (ha : ∀ m, ContMDiff I 𝓘(ℝ, F) ∞ (a m)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : ℝ × N → F, ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ, F) ∞ g ∧
      (∀ j x, iteratedDeriv j (fun t ↦ g (t, x)) 0 = ρ x • a j x) ∧
      (∀ t x, δ ≤ |t| → g (t, x) = 0) ∧ (∀ t, ∀ x ∉ tsupport ρ, g (t, x) = 0) ∧
      ∀ (γ : ℝ → N) (s : ℝ), ContMDiffAt 𝓘(ℝ) I ∞ γ s →
        (∀ m k, iteratedDeriv k (a m ∘ γ) s = 0) →
        ∀ t k, iteratedDeriv k (fun r ↦ g (t, γ r)) s = 0 := by
  choose b hb hbs hbe using fun m ↦
    exists_contDiff_hasCompactSupport_apply_eq_smul he he' hρ hρc hρe (ha m)
  obtain ⟨c, hc, hcδ, hcj, hG, hGs⟩ := exists_contDiff_hasSum_iteratedFDeriv_smul hb hbs hδ
  have hle (k : ℕ) : (k : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
  -- Along a curve the derivatives of the series are the sums of the derivatives of its terms.
  have hcurve {h : ℝ → ℝ × E} {s : ℝ} (hh : ContDiffAt ℝ ∞ h s) (k : ℕ) :
      HasSum (fun m ↦ iteratedDeriv k (fun r ↦ c m (h r).1 • b m (h r).2) s)
        (iteratedDeriv k (fun r ↦ ∑' m, c m (h r).1 • b m (h r).2) s) :=
    HasSum.iteratedDeriv_comp (fun k _ ↦ hGs k _) (fun m ↦ ((((hc m).comp contDiff_fst).smul
      ((hb m).comp contDiff_snd)).of_le (hle k)).contDiffAt) (hG.of_le (hle k)).contDiffAt
      (hh.of_le (hle k))
  let g : ℝ × N → F := fun p ↦ ∑' m, c m p.1 • ρ p.2 • a m p.2
  have hgG (t : ℝ) (x : N) (hx : x ∈ e.source) : g (t, x) = ∑' m, c m t • b m (e x) :=
    tsum_congr fun m ↦ by rw [hbe m x hx]
  have hg0 (t : ℝ) (x : N) (hx : x ∉ tsupport ρ) : g (t, x) = 0 := by
    simp [g, image_eq_zero_of_notMem_tsupport hx]
  refine ⟨g, contMDiff_of_apply_eq_comp_chart he hρe hG hgG hg0, fun j x ↦ ?_,
    fun t x ht ↦ by simp [g, hcδ _ t ht], hg0, fun γ s hγ hflat t k ↦ ?_⟩
  · by_cases hx : x ∈ e.source
    · simp only [hgG _ x hx]
      refine (hcurve (h := fun t ↦ (t, e x)) (s := 0) (contDiffAt_id.prodMk contDiffAt_const)
        j).unique ((hasSum_ite_eq j (ρ x • a j x)).congr_fun fun m ↦ ?_)
      dsimp only
      rw [iteratedDeriv_smul_const ((hc m).of_le (hle j)).contDiffAt, hcj, hbe m x hx]
      rcases eq_or_ne m j with rfl | h <;> simp [*, Ne.symm]
    · have hx' : x ∉ tsupport ρ := fun h ↦ hx (hρe h)
      simp [hg0 _ x hx', image_eq_zero_of_notMem_tsupport hx']
  · by_cases hx : γ s ∈ e.source
    · have hmem : ∀ᶠ r in 𝓝 s, γ r ∈ e.source :=
        hγ.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hx)
      have heγ : ContDiffAt ℝ ∞ (fun r ↦ e (γ r)) s :=
        ((he.contMDiffAt (e.open_source.mem_nhds hx)).comp s hγ).contDiffAt
      rw [EventuallyEq.iteratedDeriv_eq k (hmem.mono fun r hr ↦ hgG t _ hr)]
      refine (hcurve (h := fun r ↦ (t, e (γ r))) (contDiffAt_const.prodMk heγ) k).unique
        (hasSum_zero.congr_fun fun m ↦ ?_)
      rw [EventuallyEq.iteratedDeriv_eq (g := fun r ↦ (c m t * ρ (γ r)) • a m (γ r)) k
        (hmem.mono fun r hr ↦ by simp only [hbe m _ hr, smul_smul])]
      exact iteratedDeriv_smul_eq_zero (contDiffAt_const.mul (hρ.contMDiffAt.comp s hγ).contDiffAt)
        ((ha m).contMDiffAt.comp s hγ).contDiffAt (hflat m) k
    · have hmem : ∀ᶠ r in 𝓝 s, γ r ∉ tsupport ρ := hγ.continuousAt.preimage_mem_nhds
        ((isClosed_tsupport ρ).isOpen_compl.mem_nhds fun h ↦ hx (hρe h))
      rw [EventuallyEq.iteratedDeriv_eq (g := fun _ ↦ (0 : F)) k
        (hmem.mono fun r hr ↦ hg0 t _ hr)]
      simp

end Chart

variable [I.Boundaryless] [IsManifold I ∞ N] [FiniteDimensional ℝ E] [T2Space N]
  [SigmaCompactSpace N] [CompleteSpace F]

/-- **Borel's lemma with parameters in a manifold.** Let `N` be a σ-compact Hausdorff manifold
without boundary, `F` a Banach space, and `a m : N → F` smooth functions for `m : ℕ`. For every
`δ > 0` there is a smooth function `f` on `ℝ × N` such that

* the derivative of order `m` of `t ↦ f (t, x)` at `t = 0` is `a m x`;
* `f (t, x) = 0` for `|t| ≥ δ`;
* `f` is flat wherever the data are: if `γ` is a curve in `N`, smooth at `s`, along which all
  derivatives of every `a m` vanish at `s`, then all derivatives of `f (t, ·)` along `γ` vanish at
  `s`, for every `t`. -/
theorem exists_contMDiff_iteratedDeriv_fst_eq {a : ℕ → N → F}
    (ha : ∀ m, ContMDiff I 𝓘(ℝ, F) ∞ (a m)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ f : ℝ × N → F, ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ, F) ∞ f ∧
      (∀ m x, iteratedDeriv m (fun t ↦ f (t, x)) 0 = a m x) ∧
      (∀ t x, δ ≤ |t| → f (t, x) = 0) ∧
      ∀ (γ : ℝ → N) (s : ℝ), ContMDiffAt 𝓘(ℝ) I ∞ γ s →
        (∀ m k, iteratedDeriv k (a m ∘ γ) s = 0) →
        ∀ t k, iteratedDeriv k (fun r ↦ f (t, γ r)) s = 0 := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace H N
  obtain ⟨A⟩ := ChartCutoffs.nonempty (I := I) (P := N) (n := ⊤)
  choose g hg hgj hgδ hg0 hgγ using fun i ↦ exists_contMDiff_iteratedDeriv_eq_smul
    (A.contMDiffOn_chart i) (A.contMDiffOn_chart_symm i) (A.cutoff i).contMDiff
    (A.isCompact_tsupport i) (A.tsupport_subset i) ha hδ
  have hle (k : ℕ) : (k : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
  -- Over a compact set only finitely many of the functions `g i` are nonzero.
  have hfin {K : Set N} (hK : IsCompact K) (t : ℝ) {x : N} (hx : x ∈ K) :
      ∑ᶠ i, g i (t, x) = ∑ i ∈ A.meeting K hK, g i (t, x) := by
    refine finsum_eq_sum_of_support_subset _ fun i hi ↦ ?_
    exact A.mem_meeting.2 ⟨x, by_contra fun h ↦ hi (hg0 i t x h), hx⟩
  refine ⟨fun p ↦ ∑ᶠ i, g i p, fun p ↦ ?_, fun m x ↦ ?_, fun t x ht ↦ ?_, fun γ s hγ hflat t k ↦ ?_⟩
  · obtain ⟨K, hK, hpK⟩ := exists_compact_mem_nhds p.2
    refine (contMDiffAt_finsetSum fun i (_ : i ∈ A.meeting K hK) ↦ (hg i).contMDiffAt)
      |>.congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_snd.preimage_mem_nhds hpK] with q hq
    exact hfin hK q.1 hq
  · have hx := mem_singleton x
    simp only [hfin isCompact_singleton _ hx]
    rw [iteratedDeriv_fun_sum fun i _ ↦ ?_]
    · simp only [hgj, ← Finset.sum_smul, A.sum_meeting_eq_one isCompact_singleton hx, one_smul]
    · exact (((hg i).comp (contMDiff_id.prodMk contMDiff_const)).contDiff.of_le
        (hle m)).contDiffAt
  · simp [hgδ _ t x ht]
  · obtain ⟨K, hK, hsK⟩ := exists_compact_mem_nhds (γ s)
    have hmem : ∀ᶠ r in 𝓝 s, γ r ∈ K := hγ.continuousAt.preimage_mem_nhds hsK
    rw [EventuallyEq.iteratedDeriv_eq (g := fun r ↦ ∑ i ∈ A.meeting K hK, g i (t, γ r)) k
      (hmem.mono fun r hr ↦ hfin hK t hr),
      iteratedDeriv_fun_sum fun i _ ↦ ?_]
    · exact Finset.sum_eq_zero fun i _ ↦ hgγ i γ s hγ hflat t k
    · exact (((hg i).contMDiffAt.comp s (contMDiffAt_const.prodMk hγ)).contDiffAt).of_le (hle k)

end TauCeti
