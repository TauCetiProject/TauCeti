/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.CurveQuotient.Product
public import TauCeti.Analysis.Complex.RiemannSurface.LocalMultiplicity
import TauCeti.Analysis.Complex.RiemannSurface.LocalNormalForm
import TauCeti.Analysis.Analytic.Order
import TauCeti.Geometry.Manifold.ChartedSpace

/-!
# Exact multiplicity and power coordinates for branch products

A branch product pulled back to the source curve vanishes to order exactly the local number
of coincident branches. Its holomorphic power normal form therefore has exponent
`TauCeti.coincidentBranchMultiplicity`. The proof compares the norms of two centered
holomorphic coordinates, controls every product factor using compactness, and applies the local
fibre count.

The existence theorem keeps the product support inside the given coordinate chart and any
prescribed neighbourhood. This is the local branch model used in McDuff–Salamon,
*J-holomorphic Curves and Symplectic Topology*, Proposition 2.5.1.
-/

public section

open Set Filter Topology IsManifold
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti.CoincidentBranchQuotient

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
  [IsManifold 𝓘(ℂ) ∞ S]
  {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace N] [ChartedSpace H N] {u : S → N}

omit [IsManifold 𝓘(ℂ) ∞ S] in
private theorem eventually_norm_chart_le {a b : OpenPartialHomeomorph S ℂ}
    (ha : a ∈ maximalAtlas 𝓘(ℂ) 1 S) (hb : b ∈ maximalAtlas 𝓘(ℂ) 1 S)
    {z : S} (hza : z ∈ a.source) (hzb : z ∈ b.source) (ha0 : a z = 0)
    (hb0 : b z = 0) :
    ∃ C > 0, ∀ᶠ y in 𝓝 z, ‖a y‖ ≤ C * ‖b y‖ := by
  have hd := (analyticAt_symm_trans hb ha hzb hza).differentiableAt.isBigO_sub
  obtain ⟨C, hC, he⟩ := Asymptotics.isBigO_iff'.1 hd
  have hbz : b.symm 0 = z := hb0 ▸ b.left_inv hzb
  refine ⟨C, hC, ?_⟩
  filter_upwards [(b.continuousAt hzb).tendsto.eventually he,
    b.open_source.mem_nhds hzb] with y hy hyb
  simpa only [Function.comp_apply, b.left_inv hyb, b.left_inv hzb, ha0, hb0, hbz,
    sub_zero] using hy

omit [IsManifold 𝓘(ℂ) ∞ S] in
private theorem norm_branchProduct_bounds {V : Set S} {φ : S → ℂ}
    {q : CoincidentBranchQuotient I u} (h : (V ∩ mk I u ⁻¹' {q}).Finite)
    {r C D : ℝ} (hr : 0 ≤ r)
    (hC : ∀ y ∈ h.toFinset, ‖φ y‖ ≤ C * r)
    (hD : ∀ y ∈ h.toFinset, r ≤ D * ‖φ y‖) :
    ‖branchProduct V φ q‖ ≤ C ^ (V ∩ mk I u ⁻¹' {q}).ncard *
      r ^ (V ∩ mk I u ⁻¹' {q}).ncard ∧
    r ^ (V ∩ mk I u ⁻¹' {q}).ncard ≤
      D ^ (V ∩ mk I u ⁻¹' {q}).ncard * ‖branchProduct V φ q‖ := by
  classical
  rw [branchProduct_eq_prod h, norm_prod, Set.ncard_eq_toFinset_card _ h]
  constructor
  · calc
      ∏ y ∈ h.toFinset, ‖φ y‖ ≤ ∏ _y ∈ h.toFinset, C * r :=
        Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) hC
      _ = C ^ h.toFinset.card * r ^ h.toFinset.card := by
        rw [Finset.prod_const, mul_pow]
  · calc
      r ^ h.toFinset.card = ∏ _y ∈ h.toFinset, r := by rw [Finset.prod_const]
      _ ≤ ∏ y ∈ h.toFinset, D * ‖φ y‖ := Finset.prod_le_prod₀ (fun _ _ ↦ hr) hD
      _ = D ^ h.toFinset.card * ∏ y ∈ h.toFinset, ‖φ y‖ := by
        rw [Finset.prod_mul_distrib, Finset.prod_const]

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ N]
  {J : SmoothAlmostComplexStructure I N}
  [CompactSpace S] [PreconnectedSpace S] [T2Space S] [T2Space N]
open SmoothAlmostComplexStructure RiemannSurface

private theorem eventually_forall_mem_of_mk_eq
    (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u)
    (hne : ∃ x₁ x₂, u x₁ ≠ u x₂) {V G : Set S} {z : S}
    (his : ∀ y ∈ closure V, mk I u y = mk I u z → y = z) (hG : IsOpen G) (hzG : z ∈ G) :
    ∀ᶠ w in 𝓝 z, ∀ y ∈ V, mk I u y = mk I u w → y ∈ G := by
  have hc : IsClosed (closure V \ G) := isClosed_closure.sdiff hG
  have hn : mk I u z ∉ mk I u '' (closure V \ G) := by
    rintro ⟨y, ⟨hyV, hyG⟩, hy⟩
    exact hyG (his y hyV hy ▸ hzG)
  filter_upwards [continuous_mk.continuousAt.preimage_mem_nhds
    ((isClosedMap_mk hu hJu hne _ hc).isOpen_compl.mem_nhds hn)] with w hw y hy hyw
  by_contra hyG
  exact hw ⟨y, ⟨subset_closure hy, hyG⟩, hyw⟩

private theorem not_eventuallyConst_branchProduct_comp_mk
    (hu : ContMDiff 𝓘(ℝ, ℂ) I 1 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u)
    (hne : ∃ x₁ x₂, u x₁ ≠ u x₂) {z : S} {V : Set S} {φ : S → ℂ}
    (hzero : ∀ᶠ w in 𝓝 z, branchProduct V φ (mk I u w) = 0 ↔
      mk I u w = mk I u z) :
    ¬ EventuallyConst (branchProduct V φ ∘ mk I u) (𝓝 z) := by
  let f := branchProduct V φ ∘ mk I u
  have hf0 : f z = 0 := hzero.self_of_nhds.2 rfl
  intro hc
  obtain ⟨c, hc⟩ := hc.eventuallyEq_const
  have hc0 : c = 0 := hc.self_of_nhds.symm.trans hf0
  have hmem : mk I u ⁻¹' {mk I u z} ∈ 𝓝 z := by
    filter_upwards [hc, hzero] with w hw hw0
    exact hw0.1 (hw.trans hc0)
  have : PerfectSpace S := ChartedSpace.perfectSpace (H := ℂ)
  exact (infinite_of_mem_nhds z hmem) (finite_preimage_mk hu hJu hne _)

private theorem eventually_norm_branchProduct_bounds
    (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u)
    (hne : ∃ x₁ x₂, u x₁ ≠ u x₂) {z : S} {V : Set S}
    (his : ∀ y ∈ closure V, mk I u y = mk I u z → y = z)
    {φ χ : OpenPartialHomeomorph S ℂ}
    (hφ : φ ∈ maximalAtlas 𝓘(ℂ) 1 S) (hχ : χ ∈ maximalAtlas 𝓘(ℂ) 1 S)
    (hzφ : z ∈ φ.source) (hzχ : z ∈ χ.source) (hφ0 : φ z = 0) (hχ0 : χ z = 0)
    {k : ℕ} (hk : 0 < k)
    (hpow : ∀ y ∈ χ.source, branchProduct V φ (mk I u y) = χ y ^ k)
    (hcount : ∀ᶠ w in 𝓝 z, w ∉ criticalValuePreimage I u →
      (V ∩ mk I u ⁻¹' {mk I u w}).ncard = coincidentBranchMultiplicity I u z) :
    ∃ C D : ℝ, ∀ᶠ w in 𝓝 z,
      ‖branchProduct V φ (mk I u w)‖ ≤ C ^ coincidentBranchMultiplicity I u z *
        ‖χ w‖ ^ coincidentBranchMultiplicity I u z ∧
      ‖χ w‖ ^ coincidentBranchMultiplicity I u z ≤
        D ^ coincidentBranchMultiplicity I u z * ‖branchProduct V φ (mk I u w)‖ := by
  obtain ⟨C, -, hnormC⟩ := eventually_norm_chart_le hφ hχ hzφ hzχ hφ0 hχ0
  obtain ⟨D, -, hnormD⟩ := eventually_norm_chart_le hχ hφ hzχ hzφ hχ0 hφ0
  obtain ⟨G, hGsub, hGo, hzG⟩ := mem_nhds_iff.1
    (inter_mem (χ.open_source.mem_nhds hzχ) (inter_mem hnormC hnormD))
  have hpartners := eventually_forall_mem_of_mk_eq hu hJu hne his hGo hzG
  have hepos := coincidentBranchMultiplicity_pos hu hJu hne z
  have hB : ((criticalValuePreimage I u) \ {z})ᶜ ∈ 𝓝 z :=
    ((finite_criticalValuePreimage (hu.of_le one_le_two) hJu hne).sdiff).isClosed.compl_mem_nhds
      fun h ↦ h.2 rfl
  refine ⟨C, D, ?_⟩
  filter_upwards [hpartners, hcount, χ.open_source.mem_nhds hzχ, hB]
    with w hw hc hwχ hwB
  by_cases hwz : w = z
  · simp [hwz, hpow z hzχ, hχ0, zero_pow hepos.ne', zero_pow hk.ne']
  have hwreg : w ∉ criticalValuePreimage I u := fun h ↦ hwB ⟨h, hwz⟩
  have hfin := (finite_preimage_mk (hu.of_le one_le_two) hJu hne (mk I u w)).inter_of_right V
  have hnorm (y) (hy : y ∈ hfin.toFinset) : ‖χ y‖ = ‖χ w‖ := by
    obtain ⟨hyV, hyq⟩ := hfin.mem_toFinset.1 hy
    have hyG := hGsub (hw y hyV hyq)
    apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) hk.ne').1
    rw [← norm_pow, ← norm_pow, ← hpow y hyG.1, ← hpow w hwχ]
    exact congrArg norm (congrArg (branchProduct V φ) hyq)
  have hC' (y) (hy : y ∈ hfin.toFinset) : ‖φ y‖ ≤ C * ‖χ w‖ := by
    obtain ⟨hyV, hyq⟩ := hfin.mem_toFinset.1 hy
    have hi : ‖φ y‖ ≤ C * ‖χ y‖ := (hGsub (hw y hyV hyq)).2.1
    simpa only [hnorm y hy] using hi
  have hD' (y) (hy : y ∈ hfin.toFinset) : ‖χ w‖ ≤ D * ‖φ y‖ := by
    obtain ⟨hyV, hyq⟩ := hfin.mem_toFinset.1 hy
    have hi : ‖χ y‖ ≤ D * ‖φ y‖ := (hGsub (hw y hyV hyq)).2.2
    simpa only [hnorm y hy] using hi
  simpa only [hc hwreg] using norm_branchProduct_bounds hfin (norm_nonneg (χ w)) hC' hD'

/-- An isolating local branch product has exactly the coincident-branch multiplicity as its
holomorphic vanishing order. The cardinality hypothesis is the local degree property of the
quotient, expressed on the chosen product support. -/
theorem localMultiplicity_branchProduct_comp_mk
    (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u)
    (hne : ∃ x₁ x₂, u x₁ ≠ u x₂) {z : S} {V : Set S}
    (his : ∀ y ∈ closure V, mk I u y = mk I u z → y = z)
    {φ : OpenPartialHomeomorph S ℂ} (hφ : φ ∈ maximalAtlas 𝓘(ℂ) 1 S)
    (hzφ : z ∈ φ.source) (hφ0 : φ z = 0)
    (hf : ∀ᶠ w in 𝓝 z, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
      (branchProduct V φ ∘ mk I u) w)
    (hzero : ∀ᶠ w in 𝓝 z, branchProduct V φ (mk I u w) = 0 ↔
      mk I u w = mk I u z)
    (hcount : ∀ᶠ w in 𝓝 z, w ∉ criticalValuePreimage I u →
      (V ∩ mk I u ⁻¹' {mk I u w}).ncard = coincidentBranchMultiplicity I u z) :
    localMultiplicity (branchProduct V φ ∘ mk I u) z =
      coincidentBranchMultiplicity I u z := by
  classical
  let f := branchProduct V φ ∘ mk I u
  have hf0 : f z = 0 := hzero.self_of_nhds.2 rfl
  have hnc := not_eventuallyConst_branchProduct_comp_mk
    (hu.of_le one_le_two) hJu hne hzero
  have hk : 0 < localMultiplicity f z := (localMultiplicity_pos_iff hf).2 hnc
  obtain ⟨χ, hχ, hzχ, hχ0, -, hp⟩ := exists_chart_eq_pow_localMultiplicity hf hnc
    (chart_mem_maximalAtlas (f z)) (mem_chart_source ℂ (f z)) univ_mem
  have hpow (y) (hy : y ∈ χ.source) : f y = χ y ^ localMultiplicity f z := by
    have h : f y - f z = χ y ^ localMultiplicity f z := (hp y hy).2
    simpa only [hf0, sub_zero] using h
  obtain ⟨C, D, hbound⟩ := eventually_norm_branchProduct_bounds hu hJu hne his
    hφ hχ hzφ hzχ hφ0 hχ0 hk hpow hcount
  have hzχ' : χ.symm 0 = z := hχ0 ▸ χ.left_inv hzχ
  have hrep : AnalyticAt ℂ (f ∘ χ.symm) 0 := by
    have ha := analyticAt_chart_comp_comp_symm hχ (chart_mem_maximalAtlas (f z)) hzχ
      (mem_chart_source ℂ (f z)) hf
    simpa only [chartAt_self_eq, OpenPartialHomeomorph.refl_apply, hχ0,
      Function.comp_def, id_eq] using ha
  have htheta : (f ∘ χ.symm) =Θ[𝓝 0] fun t : ℂ ↦ t ^ coincidentBranchMultiplicity I u z := by
    have ht : Tendsto χ.symm (𝓝 0) (𝓝 z) := by
      convert (χ.continuousAt_symm (hχ0 ▸ χ.map_source hzχ)).tendsto using 1
      rw [hzχ']
    have he := (ht.eventually hbound).and
      (χ.open_target.mem_nhds (hχ0 ▸ χ.map_source hzχ))
    constructor
    · refine Asymptotics.IsBigO.of_bound (C ^ coincidentBranchMultiplicity I u z) ?_
      filter_upwards [he] with t ht
      simpa only [f, Function.comp_apply, χ.right_inv ht.2, norm_pow] using ht.1.1
    · refine Asymptotics.IsBigO.of_bound (D ^ coincidentBranchMultiplicity I u z) ?_
      filter_upwards [he] with t ht
      simpa only [f, Function.comp_apply, χ.right_inv ht.2, norm_pow] using ht.1.2
  have horder := (hrep.analyticOrderAt_eq_natCast_iff_isTheta).2 (by simpa using htheta)
  have hnat : analyticOrderNatAt (f ∘ χ.symm) 0 = coincidentBranchMultiplicity I u z := by
    simp only [analyticOrderNatAt, horder, ENat.toNat_natCast]
  rw [localMultiplicity_eq_analyticOrderNatAt hχ (chart_mem_maximalAtlas (f z)) hzχ
    (mem_chart_source ℂ (f z)) hf]
  simpa only [chartAt_self_eq, OpenPartialHomeomorph.refl_apply, hf0, sub_zero,
    hχ0, Function.comp_def, id_eq] using hnat

/-- The branch product has a power coordinate of exponent `e_z` in an arbitrarily small
neighbourhood. This is the local branch model in McDuff–Salamon, Proposition 2.5.1. -/
theorem exists_isOpen_branchProduct_eq_pow
    (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u)
    (hne : ∃ x₁ x₂, u x₁ ≠ u x₂) {z : S}
    {φ : OpenPartialHomeomorph S ℂ} (hφ : φ ∈ maximalAtlas 𝓘(ℂ) 1 S)
    (hzφ : z ∈ φ.source) (hφ0 : φ z = 0) {W : Set S} (hW : W ∈ 𝓝 z) :
    ∃ V ⊆ W, V ⊆ φ.source ∧ IsOpen V ∧ z ∈ V ∧
      (∀ᶠ w in 𝓝 z, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
        (branchProduct V φ ∘ mk I u) w) ∧
      (∀ q, branchProduct V φ q = 0 ↔ q = mk I u z) ∧
      localMultiplicity (branchProduct V φ ∘ mk I u) z =
        coincidentBranchMultiplicity I u z ∧
      ∃ χ : OpenPartialHomeomorph S ℂ, χ ∈ maximalAtlas 𝓘(ℂ) 1 S ∧
        z ∈ χ.source ∧ χ z = 0 ∧ χ.source ⊆ V ∧
        ∀ w ∈ χ.source, branchProduct V φ (mk I u w) =
          χ w ^ coincidentBranchMultiplicity I u z := by
  obtain ⟨W₀, hW₀, hcount⟩ :=
    exists_mem_nhds_forall_eventually_ncard_inter_preimage_mk_eq hu hJu hne z
  obtain ⟨U, hUsub, hUo, hzU, his⟩ :=
    exists_isOpen_forall_mem_closure_apply_eq_imp_eq (hu.of_le one_le_two) hJu hne
      (inter_mem hW (inter_mem hW₀ (φ.open_source.mem_nhds hzφ)))
  have hφhol : ∀ᶠ y in 𝓝 z, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) φ y := by
    filter_upwards [φ.open_source.mem_nhds hzφ] with y hy
    exact mdifferentiableAt_of_mem_maximalAtlas hφ hy
  have hφzero : ∀ᶠ y in 𝓝 z, φ y = 0 → y = z := by
    filter_upwards [φ.open_source.mem_nhds hzφ] with y hy hy0
    exact φ.injOn hy hzφ (hy0.trans hφ0.symm)
  obtain ⟨V, hVU, hVo, hzV, hf, hzero⟩ :=
    exists_isOpen_branchProduct hu hJu hne hφhol hφ0 hφzero (hUo.mem_nhds hzU)
  have hcnt : ∀ᶠ w in 𝓝 z, w ∉ criticalValuePreimage I u →
      (V ∩ mk I u ⁻¹' {mk I u w}).ncard = coincidentBranchMultiplicity I u z := by
    filter_upwards [continuous_mk.continuousAt.tendsto.eventually
      (hcount V (hVo.mem_nhds hzV) (fun y hy ↦ (hUsub (hVU hy)).2.1))] with w hw hwB
    have hwB' : w ∉ mk I u ⁻¹' (mk I u '' criticalValuePreimage I u) := by
      rwa [preimage_image_mk_criticalValuePreimage hu.continuous]
    exact hw hwB'
  have hm := localMultiplicity_branchProduct_comp_mk hu hJu hne
    (fun y hy h ↦ his y (closure_mono hVU hy) (apply_eq_of_mk_eq hu.continuous h))
    hφ hzφ hφ0 hf (.of_forall fun w ↦ hzero (mk I u w)) hcnt
  have hnc : ¬ EventuallyConst (branchProduct V φ ∘ mk I u) (𝓝 z) := by
    apply (localMultiplicity_pos_iff hf).1
    rw [hm]
    exact coincidentBranchMultiplicity_pos hu hJu hne z
  obtain ⟨χ, hχ, hzχ, hχ0, hχV, hp⟩ := exists_chart_eq_pow_localMultiplicity hf hnc
    (chart_mem_maximalAtlas (branchProduct V φ (mk I u z)))
    (mem_chart_source ℂ _) (hVo.mem_nhds hzV)
  refine ⟨V, hVU.trans (hUsub.trans inter_subset_left),
    (fun y hy ↦ (hUsub (hVU hy)).2.2), hVo, hzV, hf, hzero, hm,
    χ, hχ, hzχ, hχ0, hχV, ?_⟩
  intro w hw
  have h : branchProduct V φ (mk I u w) - branchProduct V φ (mk I u z) =
    χ w ^ localMultiplicity (branchProduct V φ ∘ mk I u) z := (hp w hw).2
  simpa only [(hzero _).2 rfl, sub_zero, hm] using h

end TauCeti.CoincidentBranchQuotient
