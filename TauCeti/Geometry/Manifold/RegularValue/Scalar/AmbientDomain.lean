/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import TauCeti.Geometry.Manifold.RegularValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.Morse.CriticalPoints
import TauCeti.Geometry.Manifold.PartitionOfUnity.MVFDeriv

/-!
# Global defining functions for smooth ambient domains

Locally signed defining functions for a closed subset have consistently oriented differentials
on the frontier. A smooth partition of unity then gives a global regular defining function.
-/

public noncomputable section

open Filter Function Manifold Set
open scoped ContDiff Manifold Topology

namespace TauCeti

private theorem eventually_pos_right_of_hasDerivAt_zero {F : ℝ → ℝ} {a : ℝ}
    (hF : HasDerivAt F a 0) (h0 : F 0 = 0) (ha : 0 < a) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < F t := by
  filter_upwards [hF.tendsto_slope_zero_right (Ioi_mem_nhds ha), self_mem_nhdsWithin] with t hd ht
  have hp : 0 < t⁻¹ := inv_pos.mpr (show 0 < t from ht)
  change 0 < t⁻¹ • (F (0 + t) - F 0) at hd
  exact (mul_pos_iff_of_pos_left hp).mp (by
    simpa only [zero_add, h0, sub_zero, smul_eq_mul] using hd)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

private theorem mvfderiv_nonneg_of_eventually_pos_iff [I.Boundaryless] [IsManifold I 1 M]
    {f g : M → ℝ} {x : M} (hfd : MDifferentiableAt I 𝓘(ℝ) f x)
    (hgd : MDifferentiableAt I 𝓘(ℝ) g x) (hf0 : f x = 0) (hg0 : g x = 0)
    (hs : ∀ᶠ y in 𝓝 x, 0 < f y ↔ 0 < g y) {v : TangentSpace I x}
    (hv : 0 < mvfderiv I f x v) : 0 ≤ mvfderiv I g x v := by
  by_contra! hneg
  let e := extChartAt I x
  let v₀ : E := v
  let l (t : ℝ) : E := e x + t • v₀
  have hl : l 0 = e x := by simp [l]
  have hline : HasDerivAt l v₀ 0 := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v₀).const_add (e x)
  let p : ℝ → M := e.symm ∘ l
  have hp : p 0 = x := by
    change e.symm (l 0) = x
    rw [hl, extChartAt_to_inv]
  have hν : Tendsto p (𝓝[>] (0 : ℝ)) (𝓝 x) := by
    have hν' := (continuousAt_extChartAt_symm (I := I) x).comp_of_eq hline.continuousAt hl
    rw [← hp]
    exact hν'.tendsto.mono_left nhdsWithin_le_nhds
  have hderiv (F : M → ℝ) (hd : MDifferentiableAt I 𝓘(ℝ) F x) :
      HasDerivAt (F ∘ p) (mvfderiv I F x v) 0 := by
    rw [mvfderiv_eq_fderiv_comp_extChartAt_symm]
    exact hd.differentiableAt_comp_extChartAt_symm.hasFDerivAt.comp_hasDerivAt_of_eq
      0 hline hl.symm
  have hf := eventually_pos_right_of_hasDerivAt_zero (hderiv f hfd) (by rwa [comp_apply, hp]) hv
  have hg := eventually_pos_right_of_hasDerivAt_zero (hderiv g hgd).neg
    (show -(g ∘ p) 0 = 0 by rw [comp_apply, hp, hg0, neg_zero]) (neg_pos.mpr hneg)
  have hfalse : ∀ᶠ _ in 𝓝[>] (0 : ℝ), False := by
    filter_upwards [hf, hg, hν.eventually hs] with _ hft hgt hst
    exact (not_lt_of_ge (neg_pos.mp hgt).le) (hst.mp hft)
  exact hfalse.exists.choose_spec

private theorem mvfderiv_pos_of_eventually_pos_iff [I.Boundaryless] [IsManifold I 1 M]
    {f g : M → ℝ} {x : M} (hfd : MDifferentiableAt I 𝓘(ℝ) f x)
    (hgd : MDifferentiableAt I 𝓘(ℝ) g x) (hf0 : f x = 0) (hg0 : g x = 0)
    (hg : IsRegularPoint I 𝓘(ℝ) g x) (hs : ∀ᶠ y in 𝓝 x, 0 < f y ↔ 0 < g y)
    {v : TangentSpace I x} (hv : 0 < mvfderiv I f x v) : 0 < mvfderiv I g x v := by
  by_contra! hnv
  have hz : mvfderiv I g x v = 0 :=
    le_antisymm hnv (mvfderiv_nonneg_of_eventually_pos_iff hfd hgd hf0 hg0 hs hv)
  obtain ⟨w, hw⟩ := (isRegularPoint_iff_surjective_mvfderiv.mp hg) (-1)
  let p (t : ℝ) := v + t • w
  have hp : 0 < mvfderiv I f x (p 0) := by simpa [p] using hv
  have hpc : Continuous fun t : ℝ ↦ mvfderiv I f x (p t) :=
    (mvfderiv I f x).continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
  have ha : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < mvfderiv I f x (p t) :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (hpc.continuousAt (isOpen_Ioi.mem_nhds hp))
  have ha' : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ 0 < mvfderiv I f x (p t) := by
    filter_upwards [self_mem_nhdsWithin, ha] with t ht ht'
    exact ⟨ht, ht'⟩
  obtain ⟨t, ht, ht'⟩ := ha'.exists
  have hnn := mvfderiv_nonneg_of_eventually_pos_iff hfd hgd hf0 hg0 hs ht'
  simp only [p, map_add, map_smul, hz, hw, zero_add, smul_eq_mul, mul_neg, mul_one] at hnn
  exact (not_le_of_gt ht) (neg_nonneg.mp hnn)

/-- A signed defining function for a closed ambient domain on an open neighbourhood. The
positive side is the complement of the domain. -/
structure IsSignedDefiningFunctionOn (I : ModelWithCorners ℝ E H) (K : Set M)
    (ρ : M → ℝ) (U : Set M) : Prop where
  isOpen : IsOpen U
  contMDiffOn : ContMDiffOn I 𝓘(ℝ) ∞ ρ U
  neg : ∀ y ∈ U, y ∈ interior K → ρ y < 0
  zero : ∀ y ∈ U, y ∈ frontier K → ρ y = 0
  pos : ∀ y ∈ U, y ∉ K → 0 < ρ y
  regular : ∀ y ∈ U, y ∈ frontier K → IsRegularPoint I 𝓘(ℝ) ρ y

private theorem IsSignedDefiningFunctionOn.pos_iff {K : Set M} (hK : IsClosed K)
    {ρ : M → ℝ} {U : Set M} (hρ : IsSignedDefiningFunctionOn I K ρ U) {y : M} (hy : y ∈ U) :
    0 < ρ y ↔ y ∉ K := by
  refine ⟨fun hp hyK ↦ ?_, hρ.pos y hy⟩
  by_cases hyi : y ∈ interior K
  · exact (hρ.neg y hy hyi).not_gt hp
  · exact hp.ne' (hρ.zero y hy (hK.frontier_eq.symm ▸ ⟨hyK, hyi⟩))

private theorem IsSignedDefiningFunctionOn.mdifferentiableAt {K U : Set M} {ρ : M → ℝ}
    (hρ : IsSignedDefiningFunctionOn I K ρ U) {x : M} (hx : x ∈ U) :
    MDifferentiableAt I 𝓘(ℝ) ρ x :=
  (hρ.contMDiffOn.contMDiffAt (hρ.isOpen.mem_nhds hx)).mdifferentiableAt (by simp)

private theorem IsSignedDefiningFunctionOn.mvfderiv_pos_of_mvfderiv_pos
    [I.Boundaryless] [IsManifold I 1 M] {K U V : Set M} {ρ σ : M → ℝ}
    (hρ : IsSignedDefiningFunctionOn I K ρ U) (hσ : IsSignedDefiningFunctionOn I K σ V)
    (hK : IsClosed K) {x : M} (hU : x ∈ U) (hV : x ∈ V) (hx : x ∈ frontier K)
    {v : TangentSpace I x} (hv : 0 < mvfderiv I ρ x v) : 0 < mvfderiv I σ x v := by
  refine mvfderiv_pos_of_eventually_pos_iff (hρ.mdifferentiableAt hU) (hσ.mdifferentiableAt hV)
    (hρ.zero x hU hx) (hσ.zero x hV hx) (hσ.regular x hV hx) ?_ hv
  filter_upwards [hρ.isOpen.mem_nhds hU, hσ.isOpen.mem_nhds hV] with y hyU hyV
  exact (hρ.pos_iff hK hyU).trans (hσ.pos_iff hK hyV).symm

private theorem exists_mem_signedDefiningFunctionOn {K : Set M} (hK : IsClosed K)
    (hloc : ∀ x ∈ frontier K, ∃ U : Set M, ∃ ρ : M → ℝ,
      x ∈ U ∧ IsSignedDefiningFunctionOn I K ρ U) (x : M) :
    ∃ U : Set M, ∃ ρ : M → ℝ, x ∈ U ∧ IsSignedDefiningFunctionOn I K ρ U := by
  by_cases hx : x ∈ K
  · by_cases hi : x ∈ interior K
    · refine ⟨interior K, fun _ ↦ -1, hi, isOpen_interior, contMDiffOn_const,
        fun _ _ _ ↦ neg_one_lt_zero, ?_, ?_, ?_⟩
      · intro y hy hb
        rw [hK.frontier_eq] at hb
        exact (hb.2 hy).elim
      · exact fun y hy h ↦ (h (interior_subset hy)).elim
      · intro y hy hb
        rw [hK.frontier_eq] at hb
        exact (hb.2 hy).elim
    · exact hloc x (hK.frontier_eq.symm ▸ ⟨hx, hi⟩)
  · refine ⟨Kᶜ, fun _ ↦ 1, hx, hK.isOpen_compl, contMDiffOn_const,
      fun _ hy hyi ↦ (hy (interior_subset hyi)).elim, ?_, fun _ _ _ ↦ zero_lt_one, ?_⟩
    · exact fun y hy hb ↦ (hy (hK.frontier_subset hb)).elim
    · exact fun y hy hb ↦ (hy (hK.frontier_subset hb)).elim

/-- A local smooth function defining a closed set by its nonpositive locus has the signed
frontier and interior descriptions if it is regular on its local zero locus. -/
theorem IsSignedDefiningFunctionOn.of_nonpos [I.Boundaryless] {K U : Set M} {ρ : M → ℝ}
    (hK : IsClosed K) (hU : IsOpen U) (hρ : ContMDiffOn I 𝓘(ℝ) ∞ ρ U)
    (hKρ : ∀ y ∈ U, y ∈ K ↔ ρ y ≤ 0)
    (hr : ∀ y ∈ U, ρ y = 0 → IsRegularPoint I 𝓘(ℝ) ρ y) :
    IsSignedDefiningFunctionOn I K ρ U := by
  have hz (y : M) (hy : y ∈ U) (hb : y ∈ frontier K) : ρ y = 0 := by
    have hl := (hKρ y hy).1 (hK.frontier_subset hb)
    refine hl.eq_of_not_lt fun hn ↦ ?_
    have he : IsOpen (U ∩ ρ ⁻¹' Iio 0) := hρ.continuousOn.isOpen_inter_preimage hU isOpen_Iio
    have hsub : U ∩ ρ ⁻¹' Iio 0 ⊆ K := fun z hz ↦ (hKρ z hz.1).2 (mem_Iio.mp hz.2).le
    exact (hK.frontier_eq ▸ hb).2 (interior_maximal hsub he ⟨hy, hn⟩)
  refine ⟨hU, hρ, ?_, hz, fun y hy h ↦ not_le.mp (mt (hKρ y hy).2 h), fun y hy hb ↦
    hr y hy (hz y hy hb)⟩
  intro y hy hi
  have hl := (hKρ y hy).1 (interior_subset hi)
  refine hl.lt_of_ne fun h0 ↦ ?_
  have he : IsLocalMax ρ y := by
    filter_upwards [hU.mem_nhds hy, isOpen_interior.mem_nhds hi] with z hz hzi
    exact ((hKρ z hz).1 (interior_subset hzi)).trans h0.ge
  exact isRegularPoint_iff_notMem_criticalPoints.mp (hr y hy h0)
    (he.mem_criticalPoints (BoundarylessManifold.isInteriorPoint (I := I)))

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem isRegularPoint_comp_halfSpaceChart
    (e : PartialDiffeomorph I 𝓘(ℝ, F) M F ∞) {L : F →L[ℝ] ℝ} (hL : L ≠ 0)
    {y : M} (hy : y ∈ e.source) : IsRegularPoint I 𝓘(ℝ) (L ∘ e) y := by
  have hLreg : IsRegularPoint 𝓘(ℝ, F) 𝓘(ℝ) L (e y) := by
    rw [isRegularPoint_iff_mvfderiv_ne_zero, mvfderiv_eq_fderiv, L.fderiv]
    exact hL
  exact hLreg.comp (isRegularPoint_iff.mpr
    ((PartialDiffeomorph.isLocalDiffeomorphAt I 𝓘(ℝ, F) ∞ e hy).isInvertible_mfderiv
      (by simp)).surjective)

/-- A smooth ambient partial diffeomorphism supplies a signed defining function for a domain
whose chart image is the nonpositive side of a nonzero continuous linear functional. -/
theorem IsSignedDefiningFunctionOn.of_halfSpaceChart [I.Boundaryless] {K : Set M}
    (hK : IsClosed K) (e : PartialDiffeomorph I 𝓘(ℝ, F) M F ∞) (L : F →L[ℝ] ℝ) (hL : L ≠ 0)
    (hside : ∀ y ∈ e.source, y ∈ K ↔ L (e y) ≤ 0) :
    IsSignedDefiningFunctionOn I K (L ∘ e) e.source :=
  of_nonpos hK e.open_source (L.contDiff.contMDiff.comp_contMDiffOn e.contMDiffOn_toFun)
    hside (fun _ hy _ ↦ isRegularPoint_comp_halfSpaceChart e hL hy)

private theorem closure_mem_iff_of_local_strictSublevel [I.Boundaryless] {D U : Set M}
    {ρ : M → ℝ} (hU : IsOpen U) (hρ : ContMDiffOn I 𝓘(ℝ) ∞ ρ U)
    (hside : ∀ y ∈ U, y ∈ D ↔ ρ y < 0)
    (hr : ∀ y ∈ U, ρ y = 0 → IsRegularPoint I 𝓘(ℝ) ρ y) {x : M} (hx : x ∈ U) :
    x ∈ closure D ↔ ρ x ≤ 0 := by
  constructor
  · intro hc
    by_contra! hpos
    have ho := hρ.continuousOn.isOpen_inter_preimage hU (isOpen_Ioi (a := (0 : ℝ)))
    obtain ⟨y, ⟨hyU, hyp⟩, hyD⟩ := mem_closure_iff.mp hc _ ho ⟨hx, hpos⟩
    exact (mem_Ioi.mp hyp).not_gt ((hside y hyU).1 hyD)
  · intro hle
    rcases hle.lt_or_eq with hlt | hzero
    · exact subset_closure ((hside x hx).2 hlt)
    · by_contra hc
      have hm : IsLocalMin ρ x := by
        filter_upwards [hU.mem_nhds hx, isClosed_closure.isOpen_compl.mem_nhds hc] with y hy hyc
        rw [hzero]
        exact le_of_not_gt fun h ↦ hyc (subset_closure ((hside y hy).2 h))
      exact isRegularPoint_iff_notMem_criticalPoints.mp (hr x hx hzero)
        (hm.mem_criticalPoints (BoundarylessManifold.isInteriorPoint (I := I)))

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- A closed domain with smooth regular signed defining functions near its frontier is a global
regular sublevel. Its interior and frontier are the strict sublevel and zero level. -/
theorem exists_contMDiffMap_regular_definingFunction_of_localSigned {K : Set M} (hK : IsClosed K)
    (hloc : ∀ x ∈ frontier K, ∃ U : Set M, ∃ ρ : M → ℝ,
      x ∈ U ∧ IsSignedDefiningFunctionOn I K ρ U) :
    ∃ f : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯, IsRegularValue I 𝓘(ℝ) f 0 ∧
      {x | f x ≤ 0} = K ∧ {x | f x < 0} = interior K ∧ {x | f x = 0} = frontier K := by
  classical
  choose U ρ hxU hρ using exists_mem_signedDefiningFunctionOn hK hloc
  obtain ⟨w, hw⟩ := SmoothPartitionOfUnity.exists_isSubordinate (I := I) isClosed_univ U
    (fun x ↦ (hρ x).isOpen) (fun x _ ↦ mem_iUnion.mpr ⟨x, hxU x⟩)
  let f : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯ :=
    ⟨fun x ↦ ∑ᶠ i, w i x • ρ i x, hw.contMDiff_finsum_smul (fun i ↦ (hρ i).isOpen)
      (fun i ↦ (hρ i).contMDiffOn)⟩
  have hU {i x : M} (hx : w i x ≠ 0) : x ∈ U i := hw i (subset_tsupport _ hx)
  have hfneg {x : M} (hx : x ∈ interior K) : f x < 0 :=
    w.finsum_smul_mem_convex (g := ρ) (mem_univ x)
      (fun i hi ↦ (hρ i).neg x (hU hi) hx) (convex_Iio 0)
  have hfzero {x : M} (hx : x ∈ frontier K) : f x = 0 :=
    w.finsum_smul_mem_convex (g := ρ) (t := {0}) (mem_univ x)
      (fun i hi ↦ (hρ i).zero x (hU hi) hx) (convex_singleton 0)
  have hfpos {x : M} (hx : x ∉ K) : 0 < f x :=
    w.finsum_smul_mem_convex (g := ρ) (mem_univ x)
      (fun i hi ↦ (hρ i).pos x (hU hi) hx) (convex_Ioi 0)
  have hfreg {x : M} (hx : x ∈ frontier K) : IsRegularPoint I 𝓘(ℝ) f x := by
    obtain ⟨v, hv⟩ := (isRegularPoint_iff_surjective_mvfderiv.mp ((hρ x).regular x (hxU x) hx)) 1
    have h := w.mvfderiv_finsum_smul_pos hw (mem_univ x)
      (fun i hi ↦ (hρ i).mdifferentiableAt hi) (fun i hi ↦ (hρ i).zero x hi hx)
      (fun i hi ↦ (hρ x).mvfderiv_pos_of_mvfderiv_pos (hρ i) hK (hxU x) hi hx
        (hv.symm ▸ zero_lt_one))
    refine isRegularPoint_iff_mvfderiv_ne_zero.mpr fun he ↦ h.ne' ?_
    exact DFunLike.congr_fun he v
  have hneg : {x | f x < 0} = interior K := by
    ext x
    refine ⟨fun hx ↦ ?_, fun hx ↦ hfneg hx⟩
    by_contra hi
    by_cases hk : x ∈ K
    · have hb : x ∈ frontier K := hK.frontier_eq.symm ▸ ⟨hk, hi⟩
      have h0 := hfzero hb
      exact (show f x < 0 from hx).ne h0
    · exact (hfpos hk).not_gt hx
  have hzero : {x | f x = 0} = frontier K := by
    ext x
    refine ⟨fun hx ↦ ?_, fun hx ↦ hfzero hx⟩
    have hk : x ∈ K := not_not.mp fun hk ↦ (hfpos hk).ne' hx
    exact hK.frontier_eq.symm ▸ ⟨hk, fun hi ↦ (hfneg hi).ne hx⟩
  refine ⟨f, isRegularValue_iff.mpr (fun x hx ↦ hfreg (hzero ▸ hx)), ?_, hneg, hzero⟩
  ext x
  change f x ≤ 0 ↔ x ∈ K
  refine ⟨fun hx ↦ not_not.mp (fun hk ↦ (hfpos hk).not_ge hx), fun hx ↦ ?_⟩
  by_cases hi : x ∈ interior K
  · exact (hfneg hi).le
  · exact (hfzero (hK.frontier_eq.symm ▸ ⟨hx, hi⟩)).le

/-- Ambient half-space charts around the frontier of a closed set yield a smooth global regular
function defining that set, its interior, and its frontier. -/
theorem exists_contMDiffMap_regular_definingFunction_of_halfSpaceCharts {K : Set M}
    (hK : IsClosed K)
    (hcharts : ∀ x ∈ frontier K,
      ∃ (e : PartialDiffeomorph I 𝓘(ℝ, F) M F ∞) (L : F →L[ℝ] ℝ),
        x ∈ e.source ∧ L ≠ 0 ∧ ∀ y ∈ e.source, y ∈ K ↔ L (e y) ≤ 0) :
    ∃ f : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯, IsRegularValue I 𝓘(ℝ) f 0 ∧
      {x | f x ≤ 0} = K ∧ {x | f x < 0} = interior K ∧ {x | f x = 0} = frontier K :=
  exists_contMDiffMap_regular_definingFunction_of_localSigned hK fun x hx ↦ by
    obtain ⟨e, L, hs, hL, hside⟩ := hcharts x hx
    exact ⟨e.source, L ∘ e, hs, IsSignedDefiningFunctionOn.of_halfSpaceChart hK e L hL hside⟩

/-- An open domain which is the strict side of a smooth half-space chart near each frontier
point has a global regular defining function. Its closed sublevel is exactly the closure of the
domain, so a relatively compact domain gives a compact sublevel. -/
theorem exists_contMDiffMap_regular_definingFunction_of_open_halfSpaceCharts {D : Set M}
    (hD : IsOpen D)
    (hcharts : ∀ x ∈ frontier D,
      ∃ (e : PartialDiffeomorph I 𝓘(ℝ, F) M F ∞) (L : F →L[ℝ] ℝ),
        x ∈ e.source ∧ L ≠ 0 ∧ ∀ y ∈ e.source, y ∈ D ↔ L (e y) < 0) :
    ∃ f : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯, IsRegularValue I 𝓘(ℝ) f 0 ∧
      {x | f x ≤ 0} = closure D ∧ {x | f x < 0} = D ∧ {x | f x = 0} = frontier D := by
  have hlocal (x : M) (hx : x ∈ frontier D) :
      ∃ (e : PartialDiffeomorph I 𝓘(ℝ, F) M F ∞) (L : F →L[ℝ] ℝ),
        x ∈ e.source ∧ L ≠ 0 ∧ (∀ y ∈ e.source, y ∈ D ↔ L (e y) < 0) ∧
          ∀ y ∈ e.source, y ∈ closure D ↔ L (e y) ≤ 0 := by
    obtain ⟨e, L, hs, hL, hside⟩ := hcharts x hx
    exact ⟨e, L, hs, hL, hside, fun _ hy ↦ closure_mem_iff_of_local_strictSublevel e.open_source
      (L.contDiff.contMDiff.comp_contMDiffOn e.contMDiffOn_toFun) hside
      (fun _ hz _ ↦ isRegularPoint_comp_halfSpaceChart e hL hz) hy⟩
  have hi : interior (closure D) = D := by
    refine Subset.antisymm (fun x hx ↦ ?_) hD.subset_interior_closure
    by_contra hxD
    have hxF : x ∈ frontier D := by
      rw [frontier, hD.interior_eq]
      exact ⟨interior_subset hx, hxD⟩
    obtain ⟨e, L, hs, hL, hside, hc⟩ := hlocal x hxF
    exact hxD ((hside x hs).2
      ((IsSignedDefiningFunctionOn.of_halfSpaceChart isClosed_closure e L hL hc).neg x hs hx))
  have hF : frontier (closure D) = frontier D := by
    rw [isClosed_closure.frontier_eq, hi, frontier, hD.interior_eq]
  obtain ⟨f, hf, hc, hlt, hz⟩ := exists_contMDiffMap_regular_definingFunction_of_halfSpaceCharts
    isClosed_closure (fun x hx ↦ by
      obtain ⟨e, L, hs, hL, -, hside⟩ := hlocal x (frontier_closure_subset hx)
      exact ⟨e, L, hs, hL, hside⟩)
  exact ⟨f, hf, hc, hlt.trans hi, hz.trans hF⟩

end TauCeti
