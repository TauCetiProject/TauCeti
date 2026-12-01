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
import TauCeti.Geometry.Manifold.Complex.Chart

/-!
# Exact multiplicity and power coordinates for branch products

For a branch product taken in a centred holomorphic coordinate, the pullback has vanishing order
`TauCeti.coincidentBranchMultiplicity` if the support isolates the quotient fibre at the centre
and the pullback is holomorphic near the centre, vanishing there exactly on that fibre. The
nearby fibres outside the preimage of the critical values must meet the support in
`TauCeti.coincidentBranchMultiplicity` points.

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
  have h := eventually_forall_ne_mk_of_isClosed hu hJu hne (isClosed_closure.sdiff hG)
    fun y hy heq ↦ hy.2 (his y hy.1 heq ▸ hzG)
  filter_upwards [h] with w hw y hy hyw
  by_contra hyG
  exact hw y ⟨subset_closure hy, hyG⟩ hyw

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

private theorem exists_chart_branchProduct_eq_pow_localMultiplicity
    (hu : ContMDiff 𝓘(ℝ, ℂ) I 1 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u)
    (hne : ∃ x₁ x₂, u x₁ ≠ u x₂) {z : S} {V : Set S} {φ : S → ℂ}
    (hf : ∀ᶠ w in 𝓝 z, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
      (branchProduct V φ ∘ mk I u) w)
    (hzero : ∀ᶠ w in 𝓝 z, branchProduct V φ (mk I u w) = 0 ↔
      mk I u w = mk I u z) {W : Set S} (hW : W ∈ 𝓝 z) :
    0 < localMultiplicity (branchProduct V φ ∘ mk I u) z ∧
      ∃ χ : OpenPartialHomeomorph S ℂ, χ ∈ maximalAtlas 𝓘(ℂ) 1 S ∧
        z ∈ χ.source ∧ χ z = 0 ∧ χ.source ⊆ W ∧
        ∀ w ∈ χ.source, branchProduct V φ (mk I u w) =
          χ w ^ localMultiplicity (branchProduct V φ ∘ mk I u) z := by
  have hf0 : branchProduct V φ (mk I u z) = 0 := hzero.self_of_nhds.2 rfl
  have hnc := not_eventuallyConst_branchProduct_comp_mk hu hJu hne hzero
  obtain ⟨χ, hχ, hzχ, hχ0, hχW, hpow⟩ := exists_chart_eq_pow_localMultiplicity hf hnc
    (chart_mem_maximalAtlas (branchProduct V φ (mk I u z))) (mem_chart_source ℂ _) hW
  refine ⟨(localMultiplicity_pos_iff hf).2 hnc, χ, hχ, hzχ, hχ0, hχW, ?_⟩
  intro w hw
  simpa only [chartAt_self_eq, OpenPartialHomeomorph.refl_apply, id_eq, Function.comp_apply,
    hf0, sub_zero]
    using (hpow w hw).2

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
  obtain ⟨C, -, hnormC⟩ := exists_pos_eventually_norm_sub_le_of_mem_maximalAtlas hφ hχ hzφ hzχ
  obtain ⟨D, -, hnormD⟩ := exists_pos_eventually_norm_sub_le_of_mem_maximalAtlas hχ hφ hzχ hzφ
  simp only [hφ0, hχ0, sub_zero] at hnormC hnormD
  obtain ⟨G, hGsub, hGo, hzG⟩ := mem_nhds_iff.1
    (inter_mem (χ.open_source.mem_nhds hzχ) (inter_mem hnormC hnormD))
  have hpartners := eventually_forall_mem_of_mk_eq hu hJu hne his hGo hzG
  have hepos := coincidentBranchMultiplicity_pos hu hJu hne z
  have hB := eventually_ne_imp_notMem_criticalValuePreimage (hu.of_le one_le_two) hJu hne z
  refine ⟨C, D, ?_⟩
  filter_upwards [hpartners, hcount, χ.open_source.mem_nhds hzχ, hB]
    with w hw hc hwχ hwB
  by_cases hwz : w = z
  · simp [hwz, hpow z hzχ, hχ0, zero_pow hepos.ne', zero_pow hk.ne']
  have hwreg : w ∉ criticalValuePreimage I u := hwB hwz
  have hfin := (finite_preimage_mk (hu.of_le one_le_two) hJu hne (mk I u w)).inter_of_right V
  have hbounds (y) (hy : y ∈ hfin.toFinset) :
      ‖φ y‖ ≤ C * ‖χ w‖ ∧ ‖χ w‖ ≤ D * ‖φ y‖ := by
    obtain ⟨hyV, hyq⟩ := hfin.mem_toFinset.1 hy
    have hyG := hGsub (hw y hyV hyq)
    have hnorm : ‖χ y‖ = ‖χ w‖ := by
      apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) hk.ne').1
      rw [← norm_pow, ← norm_pow, ← hpow y hyG.1, ← hpow w hwχ]
      exact congrArg norm (congrArg (branchProduct V φ) hyq)
    have hybounds : ‖φ y‖ ≤ C * ‖χ y‖ ∧ ‖χ y‖ ≤ D * ‖φ y‖ := hyG.2
    simpa only [hnorm] using hybounds
  simpa only [hc hwreg] using norm_branchProduct_bounds hfin (norm_nonneg (χ w))
    (fun y hy ↦ (hbounds y hy).1) (fun y hy ↦ (hbounds y hy).2)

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
  obtain ⟨hk, χ, hχ, hzχ, hχ0, -, hpow⟩ :=
    exists_chart_branchProduct_eq_pow_localMultiplicity (hu.of_le one_le_two) hJu hne hf hzero
      univ_mem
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

/-- There is an open neighbourhood `V ⊆ W ∩ φ.source` of `z` on which to take the branch product.
Its pullback is holomorphic near `z` and has vanishing order `coincidentBranchMultiplicity I u z`,
and its only zero on the quotient is `mk I u z`. There is a centred chart `χ` with source in `V`
in which the pullback is `χ w ^ coincidentBranchMultiplicity I u z` for every `w ∈ χ.source`.
This is the local branch model in McDuff–Salamon, Proposition 2.5.1. -/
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
  have hzero' := Filter.Eventually.of_forall (f := 𝓝 z) fun w ↦ hzero (mk I u w)
  have hm := localMultiplicity_branchProduct_comp_mk hu hJu hne
    (fun y hy h ↦ his y (closure_mono hVU hy) (apply_eq_of_mk_eq hu.continuous h))
    hφ hzφ hφ0 hf hzero' hcnt
  obtain ⟨-, χ, hχ, hzχ, hχ0, hχV, hpow⟩ :=
    exists_chart_branchProduct_eq_pow_localMultiplicity (hu.of_le one_le_two) hJu hne hf hzero'
      (hVo.mem_nhds hzV)
  refine ⟨V, hVU.trans (hUsub.trans inter_subset_left),
    (fun y hy ↦ (hUsub (hVU hy)).2.2), hVo, hzV, hf, hzero, hm,
    χ, hχ, hzχ, hχ0, hχV, ?_⟩
  simpa only [hm] using hpow

end TauCeti.CoincidentBranchQuotient
