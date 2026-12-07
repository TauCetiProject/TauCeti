/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.MFDeriv.Variation
import TauCeti.Analysis.Calculus.Jet.InwardFirstJet
import TauCeti.Geometry.Manifold.ContMDiff.Atlas
import TauCeti.Topology.Compactness.Compact
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Smooth fixed-endpoint variations from localized first jets

A first jet along the central curve can be realized by smooth nearby curves after
localizing in one chart. A quadratic inward correction keeps the coordinate points
in the model range and preserves the first variation, including at boundary points.
-/

public section

noncomputable section

open Set Filter Metric
open scoped Topology ContDiff Manifold

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]


variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {a b : ℝ} {F : ℝ → ℝ → M} {x : M} {φ : ℝ → ℝ}

omit [IsManifold I ∞ M] in
/-- The corrected family of a localized transverse jet stays in the full extended-chart
target uniformly on a compact set of chart times. -/
private theorem exists_inwardFirstJet_eventually_mem_target
    {f : ℝ × ℝ → E} {K : Set ℝ} (hK : IsCompact K)
    (hf : ∀ t ∈ K, ContDiffAt ℝ ∞ f (0, t))
    (hfS : ∀ u t, t ∈ K → f (u, t) ∈ range I)
    (hf₀ : ∀ t ∈ K, f (0, t) ∈ (extChartAt I x).target) (hφ : ContDiff ℝ ∞ φ) :
    ∃ C : ℝ, ∃ y : E,
      ∀ᶠ u in 𝓝 (0 : ℝ), ∀ t ∈ K, inwardFirstJet f C y φ u t ∈ (extChartAt I x).target := by
  obtain ⟨C, _, y, _, hP⟩ := exists_inwardFirstJet_eventually_mem I.convex_range
    I.nonempty_interior hK (fun t ht ↦ (hf t ht).of_le (by simp)) hfS
    hφ.continuous.continuousOn
  let O := I.symm ⁻¹' (chartAt H x).target
  have hO : IsOpen O := (chartAt H x).open_target.preimage I.continuous_symm
  have hPO : ∀ᶠ u in 𝓝 (0 : ℝ), ∀ t ∈ K, inwardFirstJet f C y φ u t ∈ O := by
    refine hK.eventually_forall_mem_of_tendsto_prod_nhds (g := fun t ↦ f (0, t)) hO ?_ ?_
    · intro t ht
      simpa only [← nhds_prod_eq, inwardFirstJet_zero] using
        (contDiffAt_inwardFirstJet (hf t ht) hφ C y 0).continuousAt.tendsto
    · intro t ht
      rw [extChartAt_target] at hf₀
      exact (hf₀ t ht).1
  refine ⟨C, y, (hPO.and hP).mono fun u hu t ht ↦ ?_⟩
  rw [extChartAt_target]
  exact ⟨hu.1 t ht, hu.2 t ht⟩

/-- In extended coordinates, the corrected jet and the localized original curve have the
same velocity at the central time. -/
private theorem curveVelocity_inwardFirstJet
    {t C : ℝ} {y : E} (hft : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞
      (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, t))
    (hchart : F 0 t ∈ (extChartAt I x).source)
    (hP : ∀ᶠ u in 𝓝 (0 : ℝ),
      inwardFirstJet (fun z : ℝ × ℝ ↦ extChartAt I x (F z.1 z.2)) C y φ u t ∈ range I) :
    curveVelocity I (fun u ↦ (extChartAt I x).symm
      (inwardFirstJet (fun z : ℝ × ℝ ↦ extChartAt I x (F z.1 z.2)) C y φ u t)) 0 =
      φ t • variationField I F t := by
  let f : ℝ × ℝ → E := fun z ↦ extChartAt I x (F z.1 z.2)
  let q : ℝ → ℝ := fun u ↦ u * φ t
  have hft' : ContDiffAt ℝ ∞ f (0, t) :=
    contMDiffAt_iff_contDiffAt.mp ((contMDiffAt_extChartAt'
      (by simpa only [← extChartAt_source I] using hchart)).comp _ hft)
  have hq : HasDerivAt q (φ t) 0 := by simpa [q] using (hasDerivAt_id (0 : ℝ)).mul_const (φ t)
  have hline : HasDerivAt (fun u ↦ (q u, t)) (φ t, 0) 0 :=
    hq.prodMk (hasDerivAt_const 0 t)
  have hQ : HasDerivAt (fun u ↦ f (q u, t)) (φ t • fderiv ℝ f (0, t) (1, 0)) 0 := by
    have hd := hft'.differentiableAt (by simp)
    have hsmul : (φ t, (0 : ℝ)) = φ t • ((1, 0) : ℝ × ℝ) := by simp [Prod.smul_mk]
    rw [hsmul] at hline
    simpa only [Function.comp_def, ContinuousLinearMap.map_smul] using
      (hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp [q]))
  have hR : ∀ᶠ u in 𝓝 (0 : ℝ), f (q u, t) ∈ range I :=
    .of_forall fun _ ↦ extChartAt_mem_range I x _
  have htarget : inwardFirstJet f C y φ 0 t ∈ (extChartAt I x).target := by
    simpa only [inwardFirstJet_zero] using (extChartAt I x).map_source hchart
  have hsame := (hasDerivAt_inwardFirstJet f C y φ t)
    |>.curveVelocity_extChartAt_symm_comp_eq_of_hasDerivAt (I := I) (a := x) hQ
      (by simp [q]) htarget hP hR
  have hgeo : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ (fun u ↦ F (q u) t) 0 := by
    have hq' : ContDiff ℝ ∞ q := contDiff_id.mul contDiff_const
    exact hft.comp_of_eq (hq'.prodMk contDiff_const).contMDiff.contMDiffAt (by simp [q])
  have heq : ((extChartAt I x).symm ∘ fun u ↦ f (q u, t))
      =ᶠ[𝓝 (0 : ℝ)] fun u ↦ F (q u) t := by
    have h₀ : F (q 0) t ∈ (extChartAt I x).source := by simpa [q] using hchart
    filter_upwards [hgeo.continuousAt.eventually_mem ((isOpen_extChartAt_source x).mem_nhds h₀)]
      with u hu
    exact (extChartAt I x).left_inv hu
  have hFline : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun u ↦ F u t) (q 0) := by
    simpa only [q, zero_mul, Function.comp_def] using
      (hft.comp 0 (contDiff_prodMk_left t).contMDiff.contMDiffAt).mdifferentiableAt (by simp)
  have hq₀ : q 0 = 0 := zero_mul _
  have hchain := curveVelocity_comp hq hFline
  rw [hq₀] at hchain
  simpa only [variationField_apply, Function.comp_def] using
    hsame.trans ((heq.curveVelocity_eq (I := I)).trans hchain)

/-- Joint smoothness on the rectangle where the localized coordinate family stays in its chart. -/
private theorem contMDiffAt_glued_localizedVariation {J U : Set ℝ} {P : ℝ → ℝ → E}
    [DecidablePred (· ∈ J)]
    {u t : ℝ} (hJo : IsOpen J) (hUo : IsOpen U) (hu : u ∈ U)
    (hP : ∀ v ∈ U, ∀ s ∈ J, P v s ∈ (extChartAt I x).target)
    (hPdiff : t ∈ J → ContDiffAt ℝ ∞ (fun z : ℝ × ℝ ↦ P z.1 z.2) (u, t))
    (hcentral : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ (F 0) t) (hφJ : tsupport φ ⊆ J)
    (hzero : ∀ v s, φ s = 0 →
      (if s ∈ J then (extChartAt I x).symm (P v s) else F 0 s) = F 0 s) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ (fun z : ℝ × ℝ ↦
      if z.2 ∈ J then (extChartAt I x).symm (P z.1 z.2) else F 0 z.2) (u, t) := by
  by_cases hj : t ∈ J
  · have hrange : ∀ᶠ z : ℝ × ℝ in 𝓝 (u, t), P z.1 z.2 ∈ range I := by
      filter_upwards [(hUo.prod hJo).mem_nhds ⟨hu, hj⟩] with z hz
      exact extChartAt_target_subset_range x (hP z.1 hz.1 z.2 hz.2)
    refine ((hPdiff hj).contMDiffAt.extChartAt_symm_comp_of_eventually_mem_range
      hrange (hP u hu t hj)).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_univ.prod hJo).mem_nhds ⟨mem_univ u, hj⟩] with z hz
    exact ite_eq_left hz.2
  · have hnot : t ∉ tsupport φ := fun h ↦ hj (hφJ h)
    refine (hcentral.comp (u, t) contDiff_snd.contMDiff.contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_univ.prod (isClosed_tsupport φ).isOpen_compl).mem_nhds
      ⟨mem_univ u, hnot⟩] with z hz
    exact hzero z.1 z.2 (notMem_tsupport_iff_eventuallyEq.mp hz.2 |>.eq_of_nhds)

/-- A smooth fixed-endpoint variation has a localized representative whose nearby curves
are all smooth along the parameter interval. Its variation field is the original field
multiplied by the smooth profile supported in one chart. The model may have boundary. -/
theorem IsFixedEndpointVariation.exists_localized_smooth_slices
    (hF : IsFixedEndpointVariation I ∞ F a b)
    {J K : Set ℝ} (hJo : IsOpen J) (hK : IsCompact K) (hJK : J ⊆ K)
    (hKab : K ⊆ uIoo a b) (hchart : ∀ t ∈ K, F 0 t ∈ (extChartAt I x).source)
    (hφ : ContDiff ℝ ∞ φ) (hφJ : tsupport φ ⊆ J) :
    ∃ G : ℝ → ℝ → M, G 0 = F 0 ∧ IsFixedEndpointVariation I ∞ G a b ∧
      (∀ᶠ u in 𝓝 (0 : ℝ), ∀ t ∈ uIcc a b, ContMDiffAt 𝓘(ℝ, ℝ) I ∞ (G u) t) ∧
      ∀ t ∈ uIcc a b, variationField I G t = φ t • variationField I F t := by
  classical
  let f : ℝ × ℝ → E := fun z ↦ extChartAt I x (F z.1 z.2)
  have hf (t : ℝ) (ht : t ∈ K) : ContDiffAt ℝ ∞ f (0, t) :=
    contMDiffAt_iff_contDiffAt.mp
      ((contMDiffAt_extChartAt' (by simpa only [← extChartAt_source I] using hchart t ht)).comp _
        (hF.contMDiffAt t (uIoo_subset_uIcc_self (hKab ht))))
  obtain ⟨C, y, hP⟩ := exists_inwardFirstJet_eventually_mem_target hK hf
    (fun _ _ _ ↦ extChartAt_mem_range I x _)
    (fun t ht ↦ (extChartAt I x).map_source (hchart t ht)) hφ
  let P := inwardFirstJet f C y φ
  obtain ⟨U, hU, hUo, h0⟩ := _root_.mem_nhds_iff.mp (Filter.eventually_mem_set.mpr hP)
  let G (u t : ℝ) := if t ∈ J then (extChartAt I x).symm (P u t) else F 0 t
  have hGcentral (u t : ℝ) (hdispl : u * φ t = 0) : G u t = F 0 t := by
    by_cases hj : t ∈ J
    · have hPt : P u t = f (0, t) := by
        rcases mul_eq_zero.mp hdispl with rfl | ht
        · exact inwardFirstJet_zero f C y φ t
        · exact inwardFirstJet_eq_of_profile_eq_zero ht
      rw [show G u t = (extChartAt I x).symm (P u t) from ite_eq_left hj, hPt]
      exact (extChartAt I x).left_inv (hchart t (hJK hj))
    · exact ite_eq_right hj
  have hG₀ : G 0 = F 0 := funext fun t ↦ hGcentral 0 t (zero_mul _)
  have hjoint (u t : ℝ) (hu : u ∈ U) (ht : t ∈ uIcc a b) :
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ (fun z : ℝ × ℝ ↦ G z.1 z.2) (u, t) :=
    contMDiffAt_glued_localizedVariation hJo hUo hu
      (fun v hv s hs ↦ hU hv s (hJK hs))
      (fun hj ↦ contDiffAt_inwardFirstJet (hf t (hJK hj)) hφ C y u)
      (hF.contMDiffAt_apply_zero ht) hφJ (fun v s hs ↦ hGcentral v s (by rw [hs, mul_zero]))
  have hend (u t : ℝ) (ht : t ∉ uIoo a b) : G u t = F 0 t :=
    ite_eq_right fun h ↦ ht (hKab (hJK h))
  refine ⟨G, hG₀, ⟨fun t ht ↦ hjoint _ t h0 ht, ?_, ?_⟩, ?_, ?_⟩
  · exact .of_forall fun u ↦ (hend u a left_notMem_uIoo).trans
      (congrFun hG₀ a).symm
  · exact .of_forall fun u ↦ (hend u b right_notMem_uIoo).trans
      (congrFun hG₀ b).symm
  · filter_upwards [hUo.mem_nhds h0] with u hu t ht
    exact (hjoint u t hu ht).comp t (contDiff_prodMk_right u).contMDiff.contMDiffAt
  · intro t ht
    by_cases hj : t ∈ J
    · have hl : (fun u ↦ G u t) = (fun u ↦ (extChartAt I x).symm (P u t)) :=
        funext fun _ ↦ ite_eq_left hj
      have hvel := curveVelocity_inwardFirstJet (hF.contMDiffAt t ht) (hchart t (hJK hj))
        (C := C) (y := y) (φ := φ)
        (hP.mono fun _ hu ↦ extChartAt_target_subset_range x (hu t (hJK hj)))
      exact (variationField_apply (I := I) G t).trans <|
        ((Filter.EventuallyEq.of_eq hl).curveVelocity_eq (I := I) (t := 0)).trans hvel
    · have hφt : φ t = 0 := Function.notMem_support.mp fun h ↦ hj (hφJ (subset_tsupport φ h))
      rw [hφt, zero_smul]
      exact variationField_eq_zero (.of_forall fun u ↦ (hGcentral u t (by rw [hφt, mul_zero])).trans
        (congrFun hG₀ t).symm)

end TauCeti.Manifold
