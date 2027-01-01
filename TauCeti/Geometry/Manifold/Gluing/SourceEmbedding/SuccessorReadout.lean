/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Gluing.SourceEmbedding.InverseChartReadout
public import TauCeti.Geometry.Manifold.Gluing.SourceEmbedding.ChartReadout
import TauCeti.Analysis.Calculus.ContDiff.Compact
import TauCeti.Analysis.Calculus.ContDiff.TendstoAt
import TauCeti.Topology.UniformSpace.UniformConvergence.Comp

/-! # First-order readouts on retained corrected-chart overlaps

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Chapter 5.
* [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions).
* [Poincaré Conjecture in Lean](https://github.com/frenzymath/PoincareConjecture).
-/

open Set Filter Topology TopologicalSpace TauCeti
open scoped ContDiff Topology

namespace TauCeti.SourceEmbedding

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem eventually_mapsTo_contDiffAt_comp {U V K : Set E} (hV : IsOpen V)
    (hK : IsCompact K) (hKU : K ⊆ U) {g₀ : E → E} {f g : ℕ → E → E}
    (hg₀ : ContDiffOn ℝ ∞ g₀ U) (hgV : MapsTo g₀ U V)
    (hf : ∀ L, IsCompact L → L ⊆ V → ∀ᶠ n in atTop, ∀ x ∈ L, ContDiffAt ℝ ∞ (f n) x)
    (hg : ∀ᶠ n in atTop, ∀ x ∈ K, ContDiffAt ℝ ∞ (g n) x)
    (hgv : TendstoUniformlyOn g g₀ atTop K) :
    ∀ᶠ n in atTop, MapsTo (g n) K V ∧ ∀ x ∈ K, ContDiffAt ℝ ∞ (f n ∘ g n) x := by
  have hgcont := hg₀.continuousOn.mono hKU
  obtain ⟨L, hL, hKL, hLV⟩ := exists_compact_between
    (hK.image_of_continuousOn hgcont) hV (image_subset_iff.mpr fun _ hx ↦ hgV (hKU hx))
  have heL : ∀ᶠ n in atTop, MapsTo (g n) K L :=
    (hgv.eventually_mapsTo_of_isOpen hK hgcont isOpen_interior
      (fun _ hx ↦ hKL (mem_image_of_mem _ hx))).mono fun _ hn _ hx ↦ interior_subset (hn hx)
  filter_upwards [heL, hf L hL hLV, hg] with n hn hf' hg'
  exact ⟨fun _ hx ↦ hLV (hn hx), fun x hx ↦ (hf' _ (hn hx)).comp x (hg' _ hx)⟩

private theorem compact_corrected_transition
    (T : OpenPartialHomeomorph E E) (hT : ContDiffOn ℝ ∞ T T.source)
    (hI : ContDiffOn ℝ ∞ T.symm T.target)
    (f a : ℕ → E → E)
    (ha : ∀ᶠ n in atTop, ContDiff ℝ ∞ (a n)) (hav : TendstoUniformlyOn a id atTop univ)
    (had : TendstoUniformlyOn (fun n ↦ fderiv ℝ (a n))
      (fun _ ↦ ContinuousLinearMap.id ℝ E) atTop univ)
    (hs : ∀ y ∈ T.target, ∃ A, IsOpen A ∧ y ∈ A ∧
      ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (f n ∘ T.symm) A)
    (hv : TendstoLocallyUniformlyOn (fun n ↦ f n ∘ T.symm) id atTop T.target)
    (hd : ∀ C, IsCompact C → C ⊆ T.target → TendstoUniformlyOn
      (fun n ↦ fderiv ℝ (f n ∘ T.symm)) (fun _ ↦ ContinuousLinearMap.id ℝ E) atTop C)
    {L : Set E} (hL : IsCompact L) (hLT : L ⊆ T.target) :
    let p := fun n ↦ a n ∘ T.symm
    let d := fun n ↦ T ∘ p n
    let g := fun n ↦ (f n ∘ T.symm) ∘ d n
    (∀ᶠ n in atTop, MapsTo (p n) L T.source) ∧ TendstoUniformlyOn d id atTop L ∧
      (∀ᶠ n in atTop, ∀ x ∈ L, ContDiffAt ℝ ∞ (g n) x) ∧
      TendstoUniformlyOn g id atTop L ∧ TendstoUniformlyOn (fun n ↦ fderiv ℝ (g n))
        (fun _ ↦ ContinuousLinearMap.id ℝ E) atTop L := by
  let p := fun n ↦ a n ∘ T.symm
  let d := fun n ↦ T ∘ p n
  let r := fun n ↦ f n ∘ T.symm
  have hid : fderiv ℝ (id : E → E) = fun _ ↦ ContinuousLinearMap.id ℝ E :=
    funext fun _ ↦ fderiv_id
  have hTI : EqOn (T ∘ T.symm) id T.target := fun _ ↦ T.right_inv
  have hId : ContinuousOn (fderiv ℝ (id : E → E)) T.target := by rw [hid]; exact continuousOn_const
  have hId' : ContinuousOn (fderiv ℝ (id : E → E)) univ := by rw [hid]; exact continuousOn_const
  have ha' : TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (a n)) (fderiv ℝ id) atTop univ := by
    rw [hid]
    exact had.tendstoLocallyUniformlyOn
  have hr' : TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (r n)) (fderiv ℝ id) atTop T.target := by
    rw [hid]
    exact (tendstoLocallyUniformlyOn_iff_forall_isCompact T.open_target).mpr
      fun C hCT hC ↦ hd C hC hCT
  -- First compose the correction with the fixed inverse, then the forward chart with that family.
  have hp : ∀ x ∈ T.target, TendstoContDiffAt ℝ 1 p T.symm atTop x := by
    intro x hx
    have hIx : ContDiffAt ℝ 1 T.symm x :=
      (hI.contDiffAt (T.open_target.mem_nhds hx)).of_le (by simp)
    have hax : TendstoContDiffAt ℝ 1 a id atTop (T.symm x) :=
      TendstoContDiffAt.one_of_tendsto_fderiv
        ((isOpen_univ.tendstoLocallyUniformlyOn_iff_forall_tendsto_of_continuousOn
          continuousOn_id).mp hav.tendstoLocallyUniformlyOn _ (mem_univ _))
        ((isOpen_univ.tendstoLocallyUniformlyOn_iff_forall_tendsto_of_continuousOn hId').mp
          ha' _ (mem_univ _))
    refine hax.comp hIx.tendstoContDiffAt_const ?_ ?_ contDiffAt_id hIx
    · filter_upwards [tendsto_fst.eventually ha] with z hz using hz.contDiffAt.of_le (by simp)
    · filter_upwards [tendsto_snd.eventually (T.open_target.mem_nhds hx)] with z hz
      exact (hI.contDiffAt (T.open_target.mem_nhds hz)).of_le (by simp)
  have hsrc : MapsTo T.symm T.target T.source := fun _ ↦ T.map_target
  have hpv := (T.open_target.tendstoLocallyUniformlyOn_iff_forall_tendsto_of_continuousOn
    hI.continuousOn).mpr fun x hx ↦ (hp x hx).tendsto
  have hdS := eventually_mapsTo_contDiffAt_comp T.open_source hL hLT
    (f := fun _ ↦ T) (g := p) hI hsrc
    (fun _ _ hS ↦ .of_forall fun _ _ hx ↦ hT.contDiffAt (T.open_source.mem_nhds (hS hx)))
    (ha.mono fun _ hn x hx ↦ hn.contDiffAt.comp x (hI.contDiffAt (T.open_target.mem_nhds (hLT hx))))
    ((hpv.mono hLT).tendstoUniformlyOn hL)
  have hdp (x : E) (hx : x ∈ T.target) : ∀ᶠ z : ℕ × E in atTop ×ˢ 𝓝 x,
      ContDiffAt ℝ 1 (p z.1) z.2 := by
    filter_upwards [tendsto_fst.eventually ha, tendsto_snd.eventually (T.open_target.mem_nhds hx)]
      with z hz hzt
    exact (hz.contDiffAt.comp _ (hI.contDiffAt (T.open_target.mem_nhds hzt))).of_le (by simp)
  have hdC : ∀ x ∈ T.target, TendstoContDiffAt ℝ 1 d id atTop x := by
    intro x hx
    have hTs : ContDiffAt ℝ 1 T (T.symm x) :=
      (hT.contDiffAt (T.open_source.mem_nhds (hsrc hx))).of_le (by simp)
    refine TendstoContDiffAt.congr_of_eqOn (f := d) (g := d) (g₀ := id) ?_
      (T.open_target.mem_nhds hx)
      (.of_forall fun _ _ _ ↦ rfl) hTI
    refine hTs.tendstoContDiffAt_const.comp (hp x hx) ?_ (hdp x hx) hTs
      ((hI.contDiffAt (T.open_target.mem_nhds hx)).of_le (by simp))
    filter_upwards [(hp x hx).tendsto.eventually (T.open_source.mem_nhds (hsrc hx))] with z hz
    exact (hT.contDiffAt (T.open_source.mem_nhds hz)).of_le (by simp)
  have hdv' := ((T.open_target.tendstoLocallyUniformlyOn_iff_forall_tendsto_of_continuousOn
    continuousOn_id).mpr fun x hx ↦ (hdC x hx).tendsto).mono hLT |>.tendstoUniformlyOn hL
  have hgS := eventually_mapsTo_contDiffAt_comp T.open_target hL hLT
    (f := r) (g := d) contDiff_id.contDiffOn (fun _ hx ↦ hx)
    (fun C hC hCT ↦ hC.eventually_forall_contDiffAt_of_eventually_contDiffOn
      (fun y hy ↦ hs y (hCT hy)))
    (hdS.mono fun _ hn ↦ hn.2) hdv'
  -- The final moving outer map is smooth eventually on a neighborhood of each limit point.
  have hgC (x : E) (hx : x ∈ T.target) :
      TendstoContDiffAt ℝ 1 (fun n ↦ r n ∘ d n) id atTop x := by
    have hrx : TendstoContDiffAt ℝ 1 r id atTop x := TendstoContDiffAt.one_of_tendsto_fderiv
      ((T.open_target.tendstoLocallyUniformlyOn_iff_forall_tendsto_of_continuousOn
        continuousOn_id).mp hv _ hx)
      ((T.open_target.tendstoLocallyUniformlyOn_iff_forall_tendsto_of_continuousOn hId).mp hr' _ hx)
    refine hrx.comp (hdC x hx) ?_ ?_ contDiffAt_id contDiffAt_id
    · obtain ⟨A, hA, hxA, hsA⟩ := hs x hx
      filter_upwards [tendsto_fst.eventually hsA, (hdC x hx).tendsto.eventually (hA.mem_nhds hxA)]
        with z hz hzy
      exact (hz.contDiffAt (hA.mem_nhds hzy)).of_le (by simp)
    · filter_upwards [hdp x hx, (hp x hx).tendsto.eventually (T.open_source.mem_nhds (hsrc hx))]
        with z hz hzy
      exact ((hT.contDiffAt (T.open_source.mem_nhds hzy)).of_le (by simp)).comp _ hz
  refine ⟨hdS.mono fun _ hn ↦ hn.1, hdv', hgS.mono fun _ hn ↦ hn.2, ?_, ?_⟩
  · exact (((T.open_target.tendstoLocallyUniformlyOn_iff_forall_tendsto_of_continuousOn
      continuousOn_id).mpr fun x hx ↦ (hgC x hx).tendsto).mono hLT).tendstoUniformlyOn hL
  · rw [← hid]
    exact (((T.open_target.tendstoLocallyUniformlyOn_iff_forall_tendsto_of_continuousOn hId).mpr
      fun x hx ↦ (hgC x hx).tendsto_fderiv le_rfl).mono hLT).tendstoUniformlyOn hL

/-- On a neighborhood of a compact retained overlap, the moving corrected transition is the real
new-chart inverse readout. The comparison is eventually in the new source chart, and the actual
readout converges uniformly on the compact set in values and first Fréchet derivatives. -/
public theorem exists_isOpen_tendstoUniformlyOn_inverseChartReadout
    {U V : Opens E} {B : Set U} {W : Set V}
    (hB : IsOpen B) (hW : IsOpen W) {D : Type*} {Y : ℕ → Type*}
    (j : B → D) (i : W → D) (F : ∀ n, D → Y n) (e : ∀ n, U → Y n) (e' : ∀ n, V → Y n)
    (hinj : ∀ᶠ n in atTop, Function.Injective (e' n))
    (T : OpenPartialHomeomorph E E) (hT : ContDiffOn ℝ ∞ T T.source)
    (hI : ContDiffOn ℝ ∞ T.symm T.target)
    (hmatch : ∀ y : W, ∀ u : U, (u : E) = T.symm y → ∀ hu : u ∈ B, i y = j ⟨u, hu⟩)
    (f a : ℕ → E → E)
    (ha : ∀ᶠ n in atTop, ContDiff ℝ ∞ (a n)) (hav : TendstoUniformlyOn a id atTop univ)
    (had : TendstoUniformlyOn (fun n ↦ fderiv ℝ (a n))
      (fun _ ↦ ContinuousLinearMap.id ℝ E) atTop univ)
    (hF : ∀ᶠ n in atTop, ∀ (u : B) (v : U), (v : E) = a n (u : U) → F n (j u) = e n v)
    (hs : ∀ y ∈ T.target, ∃ A, IsOpen A ∧ y ∈ A ∧
      ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (f n ∘ T.symm) A)
    (hv : TendstoLocallyUniformlyOn (fun n ↦ f n ∘ T.symm) id atTop T.target)
    (hd : ∀ C, IsCompact C → C ⊆ T.target → TendstoUniformlyOn
      (fun n ↦ fderiv ℝ (f n ∘ T.symm)) (fun _ ↦ ContinuousLinearMap.id ℝ E) atTop C)
    (hr : ∀ C, IsCompact C → C ⊆ T.target → ∀ᶠ n in atTop, ∀ y ∈ C,
      ∃ (u : U) (v : V), (u : E) = T.symm y ∧ e n u = e' n v ∧ (f n ∘ T.symm) y = (v : E))
    {K : Set E} (hK : IsCompact K)
    (hKO : K ⊆ (T.target ∩ T.symm ⁻¹' (Subtype.val '' B)) ∩ Subtype.val '' W) :
    ∃ O, IsOpen O ∧ K ⊆ O ∧
      O ⊆ (T.target ∩ T.symm ⁻¹' (Subtype.val '' B)) ∩ Subtype.val '' W ∧
      (∀ᶠ n in atTop,
        MapsTo (a n ∘ T.symm) O T.source ∧
        (∀ y : W, ((y : V) : E) ∈ O → F n (i y) ∈ range (e' n)) ∧
        EqOn (inverseChartReadout i (e' n) (F n)) (f n ∘ a n ∘ T.symm) O ∧
        ContDiffOn ℝ ∞ (inverseChartReadout i (e' n) (F n)) O) ∧
      TendstoUniformlyOn (fun n ↦ inverseChartReadout i (e' n) (F n)) id atTop K ∧
      TendstoUniformlyOn (fun n ↦ fderiv ℝ (inverseChartReadout i (e' n) (F n)))
        (fun _ ↦ ContinuousLinearMap.id ℝ E) atTop K := by
  have hO := (T.isOpen_inter_preimage_symm (U.isOpen.isOpenMap_subtypeVal _ hB)).inter
    (V.isOpen.isOpenMap_subtypeVal _ hW)
  obtain ⟨L, hL, hKL, hLO⟩ := exists_compact_between hK hO hKO
  have hLT : L ⊆ T.target := fun _ hx ↦ (hLO hx).1.1
  let p := fun n ↦ a n ∘ T.symm
  let d := fun n ↦ T ∘ p n
  let r := fun n ↦ f n ∘ T.symm
  let g := fun n ↦ r n ∘ d n
  obtain ⟨hdS, hdv', hgS, hgv, hgd⟩ := compact_corrected_transition T hT hI f a ha hav had
    hs hv hd hL hLT
  obtain ⟨M, hM, hLM, hMT⟩ := exists_compact_between hL T.open_target hLT
  have hdM := hdv'.eventually_mapsTo_of_isOpen hL continuousOn_id isOpen_interior hLM
  have heq : ∀ᶠ n in atTop,
      MapsTo (p n) L T.source ∧
      (∀ y : W, ((y : V) : E) ∈ L → F n (i y) ∈ range (e' n)) ∧
      EqOn (inverseChartReadout i (e' n) (F n)) (g n) L ∧
      EqOn (g n) (f n ∘ a n ∘ T.symm) L := by
    filter_upwards [hdS, hdM, hr M hM hMT, hinj, hF] with n hn hnM hnr hni hnF
    have hpoint (y : W) (hy : ((y : V) : E) ∈ L) : ∃ v : V,
        F n (i y) = e' n v ∧ g n y = (v : E) := by
      obtain ⟨u, hu, hue⟩ := (hLO hy).1.2
      obtain ⟨w, v, hw, hev, hrv⟩ := hnr _ (interior_subset (hnM hy))
      have hwp : (w : E) = p n y := hw.trans (T.left_inv (hn hy))
      exact ⟨v, (congrArg (F n) (hmatch y u hue hu)).trans
        ((hnF ⟨u, hu⟩ w (hwp.trans (congrArg (a n) hue.symm))).trans hev), hrv⟩
    refine ⟨hn, fun y hy ↦ ?_, ?_, fun y hy ↦ ?_⟩
    · obtain ⟨v, hv, _⟩ := hpoint y hy
      exact ⟨v, hv.symm⟩
    · intro y hy
      obtain ⟨v, hWv, rfl⟩ := (hLO hy).2
      obtain ⟨w, hew, hgw⟩ := hpoint ⟨v, hWv⟩ hy
      exact (inverseChartReadout_apply i hni ⟨v, hWv⟩ w hew).trans hgw.symm
    · exact congrArg (f n) (T.left_inv (hn hy))
  refine ⟨interior L, isOpen_interior, hKL, interior_subset.trans hLO, ?_, ?_, ?_⟩
  · filter_upwards [heq, hgS] with n hn hns
    refine ⟨fun _ hx ↦ hn.1 (interior_subset hx), fun y hy ↦ hn.2.1 y (interior_subset hy),
      (hn.2.2.1.trans hn.2.2.2).mono interior_subset, ?_⟩
    have hdiff : ContDiffOn ℝ ∞ (g n) (interior L) :=
      fun x hx ↦ (hns x (interior_subset hx)).contDiffWithinAt
    exact hdiff.congr (hn.2.2.1.mono interior_subset)
  · exact (hgv.mono (hKL.trans interior_subset)).congr
      (heq.mono fun _ hn ↦ hn.2.2.1.symm.mono (hKL.trans interior_subset))
  · exact (hgd.mono (hKL.trans interior_subset)).congr (heq.mono fun _ hn _ hx ↦
      (eventuallyEq_of_mem (isOpen_interior.mem_nhds (hKL hx))
        (hn.2.2.1.symm.mono interior_subset)).fderiv_eq)

end TauCeti.SourceEmbedding
