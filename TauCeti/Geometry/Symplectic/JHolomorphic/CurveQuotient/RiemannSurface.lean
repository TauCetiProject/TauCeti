/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.CurveQuotient.LocalPower
public import TauCeti.Geometry.Symplectic.JHolomorphic.CurveQuotient.Regular
public import TauCeti.Analysis.Complex.RiemannSurface.Branch.Values
public import TauCeti.Topology.Covering.LocalPower
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.RemovableSingularity
import TauCeti.Analysis.Complex.RiemannSurface.Descent
import TauCeti.Analysis.Complex.RiemannSurface.LocalNormalForm
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.ContMDiff.Atlas
import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic.Regularity
import TauCeti.Topology.OpenPartialHomeomorph.Continuity

/-!
# The Riemann surface structure of the quotient by coincident branches

Let `S` be a compact connected Hausdorff Riemann surface, `N` a Hausdorff manifold with a smooth
almost complex structure `J`, and `u : S → N` a nonconstant pseudoholomorphic map of class `C¹`
(hence smooth, `TauCeti.IsPseudoholomorphic.contMDiff`), with the finite preimage
`B = u⁻¹(u(Crit u))` of its critical values. In McDuff–Salamon's construction of the simple curve
underlying `u` (Proposition 2.5.1), `u` factors as `u = v ∘ π` through the quotient map
`π : S → S / Γ` by the closure `Γ` of the coincident-branch relation
(`TauCeti.CoincidentBranchQuotient`). This file makes the whole quotient `S / Γ`, including the
finitely many points of `π(B)`, a Riemann surface for which `π` is holomorphic with local degree
`e_z = TauCeti.coincidentBranchMultiplicity I u z` at `z`.

* **The charts.** A homeomorphism `e` from an open subset of `S / Γ` onto an open subset of `ℂ` is
  a holomorphic chart (`OpenPartialHomeomorph.IsHolomorphicChart`) when `e ∘ π` is
  holomorphic at every point of `π⁻¹(e.source)`. The atlas
  `TauCeti.CoincidentBranchQuotient.chartedSpace` consists of all of them, so it depends on no
  choice of coordinates or of branch products. Restricting a holomorphic chart to any set gives a
  holomorphic chart (`OpenPartialHomeomorph.IsHolomorphicChart.restr`).
* **Charts exist at every point.** At `π z`, take a chart of `S` centred at `z` and the local
  branch product over the quotient fibres built from it
  (`TauCeti.CoincidentBranchQuotient.exists_isOpen_branchProduct_eq_pow`); it reads as
  `w ↦ χ(w) ^ e_z` in a centred chart `χ` of `S`. Restricted to a small neighbourhood of `π z`, it
  is a holomorphic chart (`TauCeti.CoincidentBranchQuotient.exists_isHolomorphicChart_eq_pow`). It
  is injective there because, off `B`, the `e_z` points of a fibre near `z` exhaust the `e_z`
  solutions `w` of `χ(w) ^ e_z = c`.
* **Transition maps are holomorphic.** On the overlap of two holomorphic charts, the transition map
  is holomorphic over the points off `π(B)`, since `π` is injective near points off `B`. Each of
  the finitely many points of `π(B)` in the overlap has a punctured neighbourhood on which the
  transition map is holomorphic, and the transition map is continuous there, so it is holomorphic
  by Riemann's removable singularity theorem
  (`OpenPartialHomeomorph.IsHolomorphicChart.differentiableOn_symm_trans`,
  `TauCeti.CoincidentBranchQuotient.isManifold`).
* **The quotient map.** `π` is holomorphic (`TauCeti.CoincidentBranchQuotient.mdifferentiable_mk`),
  a finite holomorphic map (`TauCeti.CoincidentBranchQuotient.finiteHolomorphicMap`) with local
  multiplicity `e_z` at `z` (`TauCeti.CoincidentBranchQuotient.localMultiplicity_mk`), so locally
  the `e_z`-th power map (`TauCeti.CoincidentBranchQuotient.isLocalPowerAt_mk`). Its branch
  values lie in `π(B)`
  (`TauCeti.CoincidentBranchQuotient.branchValues_finiteHolomorphicMap_subset`), and its degree is
  the number of points of a fibre exactly off the branch values
  (`TauCeti.CoincidentBranchQuotient.degree_mk_eq_ncard_iff`), in particular off `π(B)`
  (`TauCeti.CoincidentBranchQuotient.degree_mk`), that is the number of coincident branches at a
  point off `B` (`TauCeti.CoincidentBranchQuotient.degree_mk_eq_ncard_setOf_germFactorsThrough`).
  The charts of the maximal atlas are exactly the
  holomorphic charts (`TauCeti.CoincidentBranchQuotient.mem_maximalAtlas_iff`), and a map on
  `S / Γ` is holomorphic exactly when its pullback along `π` is
  (`TauCeti.CoincidentBranchQuotient.mdifferentiable_comp_mk_iff`), by the descent criterion for
  finite holomorphic maps.
* **The curve.** The continuous map `v : S / Γ → N` with `u = v ∘ π` is pseudoholomorphic at the
  image of every point `z` with `e_z = 1`, in particular on the regular part `(S / Γ) \ π(B)`
  (`TauCeti.CoincidentBranchQuotient.isPseudoholomorphicAt_curve`,
  `TauCeti.CoincidentBranchQuotient.isPseudoholomorphicOn_curve`,
  `TauCeti.CoincidentBranchQuotient.isPseudoholomorphic_curve_comp_subtypeVal`). Its extension
  across the points of `π(B)`, where `v` is smooth and pseudoholomorphic as well, is in
  `TauCeti.Geometry.Symplectic.JHolomorphic.CurveQuotient.Pseudoholomorphic`.

The holomorphy of `e ∘ π` is needed at every point of `π⁻¹(e.source)`, not only near one point of
each fibre. Holomorphy of `e ∘ π` on an open set `D ⊆ S` extends to the saturation `π⁻¹(π(D))`
(`TauCeti.CoincidentBranchQuotient.mdifferentiableAt_comp_mk_of_image_mem_nhds`).

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Proposition 2.5.1 and its proof.
* C. Wendl, *Lectures on holomorphic curves in symplectic and contact geometry*, arXiv:1011.1690,
  Proposition 4.3.
-/

public section

open Set Filter Topology IsManifold TopologicalSpace
open scoped Manifold ContDiff TauCeti.ComplexManifold

/-! ### Holomorphic charts of the quotient -/

namespace OpenPartialHomeomorph

open TauCeti (CoincidentBranchQuotient)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
  {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace N] [ChartedSpace H N] {u : S → N}

/-- A homeomorphism `e` from an open subset of `S / Γ` onto an open subset of `ℂ` is a
**holomorphic chart** of `S / Γ` when its pullback `e ∘ π` along the quotient map is holomorphic at
every point of `π⁻¹(e.source)`. These are the charts of the Riemann surface structure
`TauCeti.CoincidentBranchQuotient.chartedSpace`. -/
def IsHolomorphicChart (e : OpenPartialHomeomorph (CoincidentBranchQuotient I u) ℂ) : Prop :=
  ∀ z, CoincidentBranchQuotient.mk I u z ∈ e.source →
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (e ∘ CoincidentBranchQuotient.mk I u) z

variable {e : OpenPartialHomeomorph (CoincidentBranchQuotient I u) ℂ}

/-- Unfolding `OpenPartialHomeomorph.IsHolomorphicChart`. -/
theorem isHolomorphicChart_iff :
    e.IsHolomorphicChart ↔ ∀ z, CoincidentBranchQuotient.mk I u z ∈ e.source →
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (e ∘ CoincidentBranchQuotient.mk I u) z :=
  Iff.rfl

/-- The restriction of a holomorphic chart of `S / Γ` to any set is a holomorphic chart. -/
theorem IsHolomorphicChart.restr (he : e.IsHolomorphicChart)
    (s : Set (CoincidentBranchQuotient I u)) : (e.restr s).IsHolomorphicChart := fun z hz ↦ by
  rw [restr_source] at hz
  rw [restr_apply]
  exact he z hz.1

end OpenPartialHomeomorph

namespace TauCeti.CoincidentBranchQuotient

open SmoothAlmostComplexStructure RiemannSurface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
  {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace N] [ChartedSpace H N] {u : S → N}

/-- Let `χ` be a chart of `S` with `χ z = 0` in which a function `f` on `S / Γ` reads as
`f (π w) = χ(w) ^ k` for an exponent `k > 0`. Two points `w₁, w₂` of `χ.source` with
`χ(w₁) ^ k = χ(w₂) ^ k` lie in one fibre of `π`, provided `w₁` is either `z` or a point whose fibre
meets `χ.source` in exactly `k` points. -/
private theorem mk_eq_mk_of_pow_eq {k : ℕ} (hk : 0 < k) {z : S}
    {f : CoincidentBranchQuotient I u → ℂ}
    {χ : OpenPartialHomeomorph S ℂ} (hχ0 : χ z = 0)
    (hpow : ∀ w ∈ χ.source, f (mk I u w) = χ w ^ k) {w₁ w₂ : S} (hw₁ : w₁ ∈ χ.source)
    (hw₂ : w₂ ∈ χ.source) (hcount : w₁ ≠ z → (χ.source ∩ mk I u ⁻¹' {mk I u w₁}).ncard = k)
    (h : χ w₁ ^ k = χ w₂ ^ k) : mk I u w₁ = mk I u w₂ := by
  by_cases hz : w₁ = z
  · subst hz
    have h₂ : χ w₂ = 0 := by
      rwa [hχ0, zero_pow hk.ne', eq_comm, pow_eq_zero_iff hk.ne'] at h
    rw [χ.injOn hw₁ hw₂ (hχ0.trans h₂.symm)]
  -- The fibre of `π w₁` in `χ.source` has `k` points, all solving `χ(y) ^ k = χ(w₁) ^ k`. The chart
  -- `χ` maps these solutions injectively to roots of `X ^ k - χ(w₁) ^ k`, so there are at most `k`
  -- of them, and the fibre is the whole solution set.
  set F := χ.source ∩ mk I u ⁻¹' {mk I u w₁}
  set R := χ.source ∩ {y | χ y ^ k = χ w₁ ^ k}
  set P : Polynomial ℂ := Polynomial.X ^ k - Polynomial.C (χ w₁ ^ k)
  have hFR : F ⊆ R := fun y ⟨hy, hyq⟩ ↦ by
    have hyq' : mk I u y = mk I u w₁ := by simpa using hyq
    exact ⟨hy, by rw [mem_ofPred_eq, ← hpow y hy, ← hpow w₁ hw₁, hyq']⟩
  have hmaps : MapsTo χ R (P.rootSet ℂ) := fun y ⟨_, hy⟩ ↦ Polynomial.mem_rootSet.2
    ⟨Polynomial.X_pow_sub_C_ne_zero hk _, by simpa [P, sub_eq_zero] using hy⟩
  have hinj : InjOn χ R := χ.injOn.mono inter_subset_left
  have hRfin : R.Finite := .of_injOn hmaps hinj (Polynomial.rootSet_finite P ℂ)
  have hRcard : R.ncard ≤ F.ncard := by
    rw [hcount hz]
    calc R.ncard ≤ (P.rootSet ℂ).ncard :=
          ncard_le_ncard_of_injOn χ hmaps hinj (Polynomial.rootSet_finite P ℂ)
      _ ≤ P.natDegree := Polynomial.ncard_rootSet_le P ℂ
      _ = k := Polynomial.natDegree_X_pow_sub_C _
  have hw₂F : w₂ ∈ F := (eq_of_subset_of_ncard_le hFR hRcard hRfin).symm ▸ ⟨hw₂, h.symm⟩
  exact (mem_singleton_iff.1 hw₂F.2).symm

variable [IsManifold 𝓘(ℂ) ∞ S] [FiniteDimensional ℝ E] [I.Boundaryless]
  [IsManifold I ∞ N] {J : SmoothAlmostComplexStructure I N}
  [CompactSpace S] [PreconnectedSpace S] [T2Space S] [T2Space N]

omit [CompactSpace S] [PreconnectedSpace S] [T2Space S] [T2Space N] in
/-- A `C¹` pseudoholomorphic map is `C²`, by elliptic regularity. -/
private theorem contMDiff_two (hu : ContMDiff 𝓘(ℝ, ℂ) I 1 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) : ContMDiff 𝓘(ℝ, ℂ) I 2 u :=
  (hJu.contMDiff hu).of_le (WithTop.coe_le_coe.2 le_top)

/-! ### Existence of holomorphic charts -/

/-- A function `f` on `S / Γ` with `f (π w) = χ(w) ^ k`, for an exponent `k > 0`, on an open subset
`D` of the source of a holomorphic chart `χ`, and injective on `π(D)`, restricts to a holomorphic
chart with source `π(D)`. -/
private theorem exists_isHolomorphicChart_of_injOn (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂)
    {k : ℕ} (hk : k ≠ 0) {χ : OpenPartialHomeomorph S ℂ} (hχ : χ ∈ maximalAtlas 𝓘(ℂ) 1 S)
    {D : Set S} (hDo : IsOpen D) (hDχ : D ⊆ χ.source) {f : CoincidentBranchQuotient I u → ℂ}
    (hfD : ∀ w ∈ D, f (mk I u w) = χ w ^ k) (hinj : InjOn f (mk I u '' D)) :
    ∃ e : OpenPartialHomeomorph (CoincidentBranchQuotient I u) ℂ, e.IsHolomorphicChart ∧
      e.source = mk I u '' D ∧ ∀ q, e q = f q := by
  have hπ := isOpenQuotientMap_mk hu hJu hne
  have hfD' : EqOn (f ∘ mk I u) (fun w ↦ χ w ^ k) D := hfD
  -- `f` is continuous on `π(D)`, since `π` is an open quotient map and `f ∘ π = χ ^ k` on `D`.
  have hcont : ContinuousOn f (mk I u '' D) := by
    rintro _ ⟨w, hw, rfl⟩
    exact (hπ.continuousAt_comp_iff.1 (((χ.continuousAt (hDχ hw)).pow k).congr
      (hfD'.symm.eventuallyEq_of_mem (hDo.mem_nhds hw)))).continuousWithinAt
  -- `f` is open on `π(D)`: composed with the continuous surjection `D → π(D)` induced by `π`, it is
  -- the open map `w ↦ χ(w) ^ k` on `D`.
  have hopen : IsOpenMap ((mk I u '' D).domRestrict f) := by
    have hπD : Continuous (imageFactorization (mk I u) D) :=
      (continuous_mk.comp continuous_subtypeVal).subtype_mk _
    refine .of_comp hπD imageFactorization_surjective ?_
    have hcomp : (mk I u '' D).domRestrict f ∘ imageFactorization (mk I u) D =
        (· ^ k) ∘ χ ∘ Subtype.val := funext fun w ↦ hfD w w.property
    have : NeZero k := ⟨hk⟩
    rw [hcomp]
    refine (Complex.isOpenQuotientMap_pow k).isOpenMap.comp fun U hU ↦ ?_
    rw [image_comp]
    exact χ.isOpen_image_of_subset_source (hDo.isOpenMap_subtypeVal U hU)
      ((Subtype.coe_image_subset _ _).trans hDχ)
  have : Nonempty (CoincidentBranchQuotient I u) := ⟨mk I u hne.choose⟩
  let e := OpenPartialHomeomorph.ofContinuousOpenRestrict (hinj.toPartialEquiv f _) hcont hopen
    (isOpenMap_mk hu hJu hne D hDo)
  have he_source : e.source = mk I u '' D := by
    simp only [e, OpenPartialHomeomorph.ofContinuousOpenRestrict_toPartialHomeomorph,
      PartialHomeomorph.ofContinuousOpenRestrict_toPartialEquiv, InjOn.toPartialEquiv,
      BijOn.toPartialEquiv_source]
  have he_coe : ⇑e = f := by
    simp only [e, OpenPartialHomeomorph.coe_ofContinuousOpenRestrict, InjOn.toPartialEquiv,
      BijOn.toPartialEquiv_apply]
  refine ⟨e, fun w hw ↦ ?_, he_source, fun _ ↦ by rw [he_coe]⟩
  rw [he_source] at hw
  rw [he_coe]
  -- `f ∘ π = χ ^ k` on `D`, and holomorphy spreads over the fibres of `π`.
  refine mdifferentiableAt_comp_mk_of_image_mem_nhds hu hJu hne (fun y hy ↦ ?_)
    ((isOpenMap_mk hu hJu hne D hDo).mem_nhds hw)
  exact ((mdifferentiableAt_of_mem_maximalAtlas hχ (hDχ hy)).pow k).congr_of_eventuallyEq
    (hfD'.eventuallyEq_of_mem (hDo.mem_nhds hy))

/-- **The holomorphic charts at a point of `S / Γ`.** For every `z ∈ S` there are a holomorphic
chart `e` of `S / Γ` and a holomorphic chart `χ` of `S` centred at `z` such that `π` maps the source
of `χ` into the source of `e` and reads `e (π w) = χ(w) ^ e_z` there, where `e_z` is the local
multiplicity `TauCeti.coincidentBranchMultiplicity I u z` of the coincident-branch relation
(McDuff–Salamon, Proposition 2.5.1). -/
theorem exists_isHolomorphicChart_eq_pow (hu : ContMDiff 𝓘(ℝ, ℂ) I 1 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂)
    (z : S) :
    ∃ (e : OpenPartialHomeomorph (CoincidentBranchQuotient I u) ℂ)
      (χ : OpenPartialHomeomorph S ℂ), e.IsHolomorphicChart ∧ χ ∈ maximalAtlas 𝓘(ℂ) 1 S ∧
        z ∈ χ.source ∧ χ z = 0 ∧ MapsTo (mk I u) χ.source e.source ∧
        ∀ w ∈ χ.source, e (mk I u w) = χ w ^ coincidentBranchMultiplicity I u z := by
  have hu₂ := contMDiff_two hu hJu
  have hk := coincidentBranchMultiplicity_pos hu₂ hJu hne z
  obtain ⟨φ, hφ, hzφ, hφ0, -⟩ :=
    OpenPartialHomeomorph.exists_mem_maximalAtlas_apply_eq_zero (𝕜 := ℂ) (E := ℂ) (n := 1) z
      univ_mem
  obtain ⟨W₀, hW₀, hcount⟩ :=
    exists_mem_nhds_forall_eventually_ncard_inter_preimage_singleton_mk_eq hu₂ hJu hne z
  obtain ⟨V, hVW, -, -, -, -, -, -, χ, hχ, hzχ, hχ0, hχV, hpow⟩ :=
    exists_isOpen_branchProduct_eq_pow hu₂ hJu hne hφ hzφ hφ0 hW₀
  -- Near `z`, a point other than `z` lies off `B`, and its fibre meets `χ.source` in `e_z` points.
  have hN : ∀ᶠ w in 𝓝 z, w ≠ z →
      (χ.source ∩ mk I u ⁻¹' {mk I u w}).ncard = coincidentBranchMultiplicity I u z := by
    filter_upwards [hcount χ.source (χ.open_source.mem_nhds hzχ) (hχV.trans hVW),
      eventually_ne_imp_notMem_criticalValuePreimage hu hJu hne z] with w hw hwB hwz
    exact hw (hwB hwz)
  obtain ⟨D, hDsub, hDo, hzD⟩ := mem_nhds_iff.1 (inter_mem (χ.open_source.mem_nhds hzχ) hN)
  have hDχ : D ⊆ χ.source := fun w hw ↦ (hDsub hw).1
  have hinj : InjOn (branchProduct V φ) (mk I u '' D) := by
    rintro _ ⟨w₁, hw₁, rfl⟩ _ ⟨w₂, hw₂, rfl⟩ h
    rw [hpow w₁ (hDχ hw₁), hpow w₂ (hDχ hw₂)] at h
    exact mk_eq_mk_of_pow_eq hk hχ0 hpow (hDχ hw₁) (hDχ hw₂) (hDsub hw₁).2 h
  obtain ⟨e, he, hesource, hef⟩ := exists_isHolomorphicChart_of_injOn hu₂ hJu hne hk.ne' hχ hDo
    hDχ (fun w hw ↦ hpow w (hDχ hw)) hinj
  have hχD : (χ.restr D).source = χ.source ∩ D := χ.restr_source' D hDo
  refine ⟨e, χ.restr D, he, restr_mem_maximalAtlas (contDiffGroupoid 1 𝓘(ℂ)) hχ hDo,
    hχD ▸ ⟨hDχ hzD, hzD⟩, by rw [OpenPartialHomeomorph.restr_apply, hχ0], fun w hw ↦ ?_,
    fun w hw ↦ ?_⟩
  · rw [hχD] at hw
    rw [hesource]
    exact mem_image_of_mem _ hw.2
  · rw [hχD] at hw
    rw [hef, hpow w hw.1, OpenPartialHomeomorph.restr_apply]

/-- Every point of `S / Γ` lies in the source of a holomorphic chart. -/
theorem exists_isHolomorphicChart_mem_source (hu : ContMDiff 𝓘(ℝ, ℂ) I 1 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂)
    (q : CoincidentBranchQuotient I u) :
    ∃ e : OpenPartialHomeomorph (CoincidentBranchQuotient I u) ℂ,
      e.IsHolomorphicChart ∧ q ∈ e.source := by
  obtain ⟨z, rfl⟩ := mk_surjective q
  obtain ⟨e, χ, he, -, hzχ, -, hmaps, -⟩ := exists_isHolomorphicChart_eq_pow hu hJu hne z
  exact ⟨e, he, hmaps hzχ⟩

/-! ### The transition maps -/

/-- Over a point `e⁻¹(t)` off `π(B)`, the transition map `e' ∘ e⁻¹` between two holomorphic charts
is holomorphic at `t`. Near `t`, the map `σ = Φ⁻¹ ∘ e⁻¹`, for a local inverse `Φ⁻¹` of `π`, is a
local lift of `e⁻¹` through `π` (`π ∘ σ = e⁻¹`) and a local right inverse of the injective
holomorphic map `e ∘ π`, hence holomorphic; and `e' ∘ e⁻¹ = (e' ∘ π) ∘ σ` near `t`. -/
private theorem differentiableAt_symm_trans_of_notMem (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂)
    {e e' : OpenPartialHomeomorph (CoincidentBranchQuotient I u) ℂ} (he : e.IsHolomorphicChart)
    (he' : e'.IsHolomorphicChart) {t : ℂ} (ht : t ∈ e.target) (ht' : e.symm t ∈ e'.source)
    (hB : e.symm t ∉ mk I u '' criticalValuePreimage I u) :
    DifferentiableAt ℂ (e' ∘ e.symm) t := by
  obtain ⟨w, hw⟩ := mk_surjective (e.symm t)
  have hwB : w ∉ criticalValuePreimage I u := fun h ↦ hB ⟨w, h, hw⟩
  obtain ⟨Φ, hwΦ, hΦ⟩ := isLocalHomeomorphOn_mk hu hJu hne w hwB
  have hqΦ : e.symm t ∈ Φ.target := by
    rw [← hw, hΦ]
    exact Φ.map_source hwΦ
  -- The local lift `σ = Φ⁻¹ ∘ e⁻¹` of `e⁻¹` through `π`.
  set σ : ℂ → S := Φ.symm ∘ e.symm
  have hσt : σ t = w := by
    simp only [σ, Function.comp_apply, ← hw, hΦ, Φ.left_inv hwΦ]
  have hσc : ContinuousAt σ t := (Φ.continuousAt_symm hqΦ).comp (e.continuousAt_symm ht)
  have hmkσ : ∀ᶠ t' in 𝓝 t, t' ∈ e.target ∧ mk I u (σ t') = e.symm t' := by
    filter_upwards [e.open_target.mem_nhds ht,
      (e.continuousAt_symm ht).preimage_mem_nhds (Φ.open_target.mem_nhds hqΦ)] with t' ht'e ht'Φ
    refine ⟨ht'e, ?_⟩
    rw [hΦ]
    exact Φ.right_inv ht'Φ
  have hwe : w ∈ mk I u ⁻¹' e.source := by
    rw [mem_preimage, hw]
    exact e.map_target ht
  have hσ : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) σ t := by
    refine mdifferentiableAt_of_comp_of_injOn (g := e ∘ mk I u) hσc ?_ ?_ ?_
    · rw [hσt]
      filter_upwards [(e.open_source.preimage continuous_mk).mem_nhds hwe] with y hy
      exact he y hy
    · -- `e ∘ π` is injective on `Φ.source ∩ π⁻¹(e.source)`, where `π = Φ`.
      refine ⟨Φ.source ∩ mk I u ⁻¹' e.source, hσt ▸ inter_mem (Φ.open_source.mem_nhds hwΦ)
        ((e.open_source.preimage continuous_mk).mem_nhds hwe), fun y₁ hy₁ y₂ hy₂ h ↦ ?_⟩
      refine Φ.injOn hy₁.1 hy₂.1 ?_
      rw [← hΦ]
      exact e.injOn hy₁.2 hy₂.2 h
    · -- `(e ∘ π) ∘ σ` is the identity near `t`.
      filter_upwards [eventually_eventually_nhds.2 hmkσ] with t' ht'
      refine mdifferentiableAt_id.congr_of_eventuallyEq ?_
      filter_upwards [ht'] with t'' ht''
      simp only [Function.comp_apply, ht''.2, e.right_inv ht''.1, id_eq]
  have he'w : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (e' ∘ mk I u) (σ t) := hσt ▸ he' w (by rwa [hw])
  have hcomp : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) ((e' ∘ mk I u) ∘ σ) t := he'w.comp t hσ
  refine mdifferentiableAt_iff_differentiableAt.1 (hcomp.congr_of_eventuallyEq ?_)
  filter_upwards [hmkσ] with t' ht'
  simp only [Function.comp_apply, ht'.2]

/-- **The transition maps between holomorphic charts of `S / Γ` are holomorphic** on the overlap
`e(e.source ∩ e'.source)`. At a point `t` of the overlap with `e⁻¹(t)` off the finite set `π(B)`
this follows from the holomorphy of the local sections of `π`. If `e⁻¹(t) ∈ π(B)`, the transition
map is holomorphic on a punctured neighbourhood of `t`, whose image under `e⁻¹` avoids `π(B)`, and
it is continuous at `t`, so it is holomorphic at `t` by the removable singularity theorem. -/
theorem _root_.OpenPartialHomeomorph.IsHolomorphicChart.differentiableOn_symm_trans
    (hu : ContMDiff 𝓘(ℝ, ℂ) I 1 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂)
    {e e' : OpenPartialHomeomorph (CoincidentBranchQuotient I u) ℂ} (he : e.IsHolomorphicChart)
    (he' : e'.IsHolomorphicChart) : DifferentiableOn ℂ (e' ∘ e.symm) (e.symm ≫ₕ e').source := by
  have hu₂ := contMDiff_two hu hJu
  have := t2Space hu₂ hJu hne
  have hfin : (mk I u '' criticalValuePreimage I u).Finite :=
    (finite_criticalValuePreimage hu hJu hne).image _
  have hopen := (e.symm ≫ₕ e').open_source
  rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at hopen
  intro t ht
  rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at ht
  refine DifferentiableAt.differentiableWithinAt ?_
  by_cases hB : e.symm t ∉ mk I u '' criticalValuePreimage I u
  · exact differentiableAt_symm_trans_of_notMem hu₂ hJu hne he he' ht.1 ht.2 hB
  -- Near `t` but off `t`, the points of the overlap are mapped by `e⁻¹` off the finite set `π(B)`.
  have hev : ∀ᶠ t' in 𝓝[≠] t, DifferentiableAt ℂ (e' ∘ e.symm) t' := by
    filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds ht),
      (e.symm.tendsto_nhdsNE ht.1).eventually (nhdsNE_le_cofinite _ hfin.compl_mem_cofinite)]
      with t' ht' hB'
    exact differentiableAt_symm_trans_of_notMem hu₂ hJu hne he he' ht'.1 ht'.2 hB'
  exact (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hev
    ((e'.continuousAt ht.2).comp (e.continuousAt_symm ht.1))).differentiableAt

/-! ### The Riemann surface `S / Γ` -/

/-- **The holomorphic atlas of `S / Γ`**, for a nonconstant `C¹` pseudoholomorphic map from a
compact connected Hausdorff Riemann surface into a Hausdorff almost complex manifold: its charts are
the holomorphic charts `OpenPartialHomeomorph.IsHolomorphicChart`, the homeomorphisms
`e` from open subsets of `S / Γ` onto open subsets of `ℂ` with `e ∘ π` holomorphic on
`π⁻¹(e.source)`. -/
@[instance_reducible]
noncomputable def chartedSpace (hu : ContMDiff 𝓘(ℝ, ℂ) I 1 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂) :
    ChartedSpace ℂ (CoincidentBranchQuotient I u) where
  atlas := {e | e.IsHolomorphicChart}
  chartAt q := (exists_isHolomorphicChart_mem_source hu hJu hne q).choose
  mem_chart_source q := (exists_isHolomorphicChart_mem_source hu hJu hne q).choose_spec.2
  chart_mem_atlas q := (exists_isHolomorphicChart_mem_source hu hJu hne q).choose_spec.1

/-- The charts of the atlas `TauCeti.CoincidentBranchQuotient.chartedSpace` are the holomorphic
charts. -/
@[simp]
theorem mem_atlas_iff (hu : ContMDiff 𝓘(ℝ, ℂ) I 1 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂)
    {e : OpenPartialHomeomorph (CoincidentBranchQuotient I u) ℂ} :
    letI := chartedSpace hu hJu hne
    e ∈ atlas ℂ (CoincidentBranchQuotient I u) ↔ e.IsHolomorphicChart :=
  Iff.rfl

/-- **The holomorphic atlas of `S / Γ` is a `C^n` atlas for every `n`**: the transition maps between
the charts of `TauCeti.CoincidentBranchQuotient.chartedSpace` are holomorphic. This is atlas
compatibility only; `S / Γ` is Hausdorff by `TauCeti.CoincidentBranchQuotient.t2Space`, whose `C²`
hypothesis follows from `hu` and `hJu` by elliptic regularity
(`TauCeti.IsPseudoholomorphic.contMDiff`). -/
theorem isManifold (hu : ContMDiff 𝓘(ℝ, ℂ) I 1 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂)
    (n : ℕ∞ω) :
    letI := chartedSpace hu hJu hne
    IsManifold 𝓘(ℂ) n (CoincidentBranchQuotient I u) := by
  let := chartedSpace hu hJu hne
  refine isManifold_of_contDiffOn 𝓘(ℂ) n _ fun e e' he he' ↦ ?_
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id, preimage_id,
    inter_univ, Function.id_comp, Function.comp_id]
  exact (((mem_atlas_iff hu hJu hne).1 he).differentiableOn_symm_trans hu hJu hne
    ((mem_atlas_iff hu hJu hne).1 he')).contDiffOn (e.symm ≫ₕ e').open_source

/-- **The quotient map `π : S → S / Γ` is holomorphic**: in the preferred chart `e` at `π z`, it
reads as the holomorphic map `e ∘ π`. -/
theorem mdifferentiable_mk (hu : ContMDiff 𝓘(ℝ, ℂ) I 1 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂) :
    letI := chartedSpace hu hJu hne
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (mk I u) := by
  let := chartedSpace hu hJu hne
  intro z
  rw [mdifferentiableAt_iff_target, extChartAt_coe, modelWithCornersSelf_coe, Function.id_comp]
  exact ⟨continuous_mk.continuousAt, (mem_atlas_iff hu hJu hne).1 (chart_mem_atlas ℂ (mk I u z)) z
    (mem_chart_source ℂ (mk I u z))⟩

/-- **The quotient map `π : S → S / Γ` is smooth**, as a holomorphic map of Riemann surfaces. -/
theorem contMDiff_mk (hu : ContMDiff 𝓘(ℝ, ℂ) I 1 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂)
    (n : ℕ∞ω) :
    letI := chartedSpace hu hJu hne
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) n (mk I u) := by
  let := chartedSpace hu hJu hne
  have := isManifold hu hJu hne 1
  exact (mdifferentiable_mk hu hJu hne).contMDiff

/-- **The charts of the maximal holomorphic atlas of `S / Γ` are exactly the holomorphic charts**
`OpenPartialHomeomorph.IsHolomorphicChart`, so the atlas
`TauCeti.CoincidentBranchQuotient.chartedSpace` is maximal. -/
@[simp]
theorem mem_maximalAtlas_iff (hu : ContMDiff 𝓘(ℝ, ℂ) I 1 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂)
    {n : ℕ∞ω} (hn : n ≠ 0) {e : OpenPartialHomeomorph (CoincidentBranchQuotient I u) ℂ} :
    letI := chartedSpace hu hJu hne
    e ∈ maximalAtlas 𝓘(ℂ) n (CoincidentBranchQuotient I u) ↔ e.IsHolomorphicChart := by
  let := chartedSpace hu hJu hne
  have := isManifold hu hJu hne n
  have := isManifold hu hJu hne 1
  refine ⟨fun he z hz ↦ ?_, fun he ↦ subset_maximalAtlas ((mem_atlas_iff hu hJu hne).2 he)⟩
  rw [IsManifold.maximalAtlas_eq_of_ne_zero hn one_ne_zero] at he
  exact (mdifferentiableAt_of_mem_maximalAtlas he hz).comp z (mdifferentiable_mk hu hJu hne z)

/-- **The quotient map `π : S → S / Γ` as a finite holomorphic map**: it is holomorphic, and it
takes two distinct values since `u` does. -/
noncomputable def finiteHolomorphicMap (hu : ContMDiff 𝓘(ℝ, ℂ) I 1 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂) :
    letI := chartedSpace hu hJu hne
    FiniteHolomorphicMap S (CoincidentBranchQuotient I u) :=
  letI := chartedSpace hu hJu hne
  haveI := isManifold hu hJu hne 1
  .ofMDifferentiable (mdifferentiable_mk hu hJu hne)
    (hne.imp fun _ ↦ Exists.imp fun _ h h' ↦ h (apply_eq_of_mk_eq hu.continuous h'))

/-- The finite holomorphic map `TauCeti.CoincidentBranchQuotient.finiteHolomorphicMap` is the
quotient map `π`. -/
@[simp]
theorem coe_finiteHolomorphicMap (hu : ContMDiff 𝓘(ℝ, ℂ) I 1 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂) :
    letI := chartedSpace hu hJu hne
    ⇑(finiteHolomorphicMap hu hJu hne) = mk I u :=
  letI := chartedSpace hu hJu hne
  haveI := isManifold hu hJu hne 1
  FiniteHolomorphicMap.coe_ofMDifferentiable _ _

/-- **The local multiplicity of `π` at `z` is `e_z`**, the local multiplicity
`TauCeti.coincidentBranchMultiplicity I u z` of the coincident-branch relation at `z`: in the
charts of `TauCeti.CoincidentBranchQuotient.exists_isHolomorphicChart_eq_pow`, `π` reads as
`w ↦ w ^ e_z`. -/
@[simp]
theorem localMultiplicity_mk (hu : ContMDiff 𝓘(ℝ, ℂ) I 1 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂)
    (z : S) :
    letI := chartedSpace hu hJu hne
    localMultiplicity (mk I u) z = coincidentBranchMultiplicity I u z := by
  let := chartedSpace hu hJu hne
  have := isManifold hu hJu hne 1
  obtain ⟨e, χ, he, hχ, hzχ, hχ0, hmaps, hpow⟩ := exists_isHolomorphicChart_eq_pow hu hJu hne z
  refine localMultiplicity_eq_of_coordinate_eventuallyEq_pow_zero hχ
    (subset_maximalAtlas ((mem_atlas_iff hu hJu hne).2 he)) hzχ (hmaps hzχ)
    (.of_forall (mdifferentiable_mk hu hJu hne)) hχ0 ?_ ?_
  · rw [hpow z hzχ, hχ0,
      zero_pow (coincidentBranchMultiplicity_pos (contMDiff_two hu hJu) hJu hne z).ne']
  · filter_upwards [χ.open_target.mem_nhds (hχ0 ▸ χ.map_source hzχ)] with t ht
    rw [hpow _ (χ.map_target ht), χ.right_inv ht]

/-- **The quotient map `π` is locally the power map `w ↦ w ^ e_z` at `z`**, in topological charts
centred at `z` and `π z`, where `e_z` is the local multiplicity
`TauCeti.coincidentBranchMultiplicity I u z` of the coincident-branch relation: this is the local
normal form of the holomorphic map `π`, whose local multiplicity at `z` is `e_z`. -/
theorem isLocalPowerAt_mk (hu : ContMDiff 𝓘(ℝ, ℂ) I 1 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂)
    (z : S) : IsLocalPowerAt (mk I u) z (coincidentBranchMultiplicity I u z) := by
  let := chartedSpace hu hJu hne
  have := isManifold hu hJu hne 1
  have hmd : ∀ᶠ y in 𝓝 z, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (mk I u) y :=
    .of_forall (mdifferentiable_mk hu hJu hne)
  have hpos : 0 < localMultiplicity (mk I u) z := by
    rw [localMultiplicity_mk hu hJu hne z]
    exact coincidentBranchMultiplicity_pos (contMDiff_two hu hJu) hJu hne z
  have h := isLocalPowerAt_localMultiplicity hmd ((localMultiplicity_pos_iff hmd).1 hpos)
  rwa [localMultiplicity_mk hu hJu hne z] at h

/-- **The branch values of `π` lie in `π(B)`**: off `B`, the local multiplicity
`TauCeti.coincidentBranchMultiplicity I u z` of `π` is one. -/
theorem branchValues_finiteHolomorphicMap_subset (hu : ContMDiff 𝓘(ℝ, ℂ) I 1 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂) :
    letI := chartedSpace hu hJu hne
    (finiteHolomorphicMap hu hJu hne).branchValues ⊆ mk I u '' criticalValuePreimage I u := by
  let := chartedSpace hu hJu hne
  intro q hq
  obtain ⟨z, hzq, hz⟩ := (FiniteHolomorphicMap.mem_branchValues_iff _ q).1 hq
  simp only [coe_finiteHolomorphicMap, localMultiplicity_mk] at hzq hz
  refine ⟨z, by_contra fun hzB ↦ ?_, hzq⟩
  rw [coincidentBranchMultiplicity_eq_one_of_notMem (contMDiff_two hu hJu) hJu hne hzB] at hz
  exact hz.false

/-- **The degree of `π` is the number of points of a fibre exactly off the branch values**
`TauCeti.RiemannSurface.FiniteHolomorphicMap.branchValues` of the finite holomorphic map
`TauCeti.CoincidentBranchQuotient.finiteHolomorphicMap`. -/
theorem degree_mk_eq_ncard_iff (hu : ContMDiff 𝓘(ℝ, ℂ) I 1 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂)
    (q : CoincidentBranchQuotient I u) :
    letI := chartedSpace hu hJu hne
    degree (mk I u) = (mk I u ⁻¹' {q}).ncard ↔
      q ∉ (finiteHolomorphicMap hu hJu hne).branchValues := by
  let := chartedSpace hu hJu hne
  have := isManifold hu hJu hne 1
  have := t2Space (contMDiff_two hu hJu) hJu hne
  have h := (finiteHolomorphicMap hu hJu hne).card_fiber_eq_degree_iff q
  rw [← ncard_eq_toFinset_card _ ((finiteHolomorphicMap hu hJu hne).finite_fiber q),
    coe_finiteHolomorphicMap] at h
  exact eq_comm.trans h

/-- **The degree of `π` is the number of points of a fibre off `π(B)`**: over a point `q ∉ π(B)`
every point of the fibre lies off `B`, where `π` has local multiplicity one. -/
theorem degree_mk (hu : ContMDiff 𝓘(ℝ, ℂ) I 1 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂)
    {q : CoincidentBranchQuotient I u} (hq : q ∉ mk I u '' criticalValuePreimage I u) :
    letI := chartedSpace hu hJu hne
    degree (mk I u) = (mk I u ⁻¹' {q}).ncard :=
  (degree_mk_eq_ncard_iff hu hJu hne q).2 fun h ↦
    hq (branchValues_finiteHolomorphicMap_subset hu hJu hne h)

/-- **The degree of `π` is the number of coincident branches at a point off `B`**, for a
nonconstant `C¹` pseudoholomorphic map `u` from a compact connected Hausdorff Riemann surface into a
Hausdorff almost complex manifold and a point `z ∉ B = u⁻¹(u(Crit u))`: it is the number of points
`ζ` such that the branch of `u` at `z` factors holomorphically through the branch of `u` at `ζ`. -/
theorem degree_mk_eq_ncard_setOf_germFactorsThrough (hu : ContMDiff 𝓘(ℝ, ℂ) I 1 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂) {z : S}
    (hz : z ∉ criticalValuePreimage I u) :
    letI := chartedSpace hu hJu hne
    degree (mk I u) = {ζ | GermFactorsThrough u z u ζ}.ncard := by
  rw [degree_mk hu hJu hne ((mk_mem_image_criticalValuePreimage_iff hu.continuous).not.2 hz),
    preimage_mk_singleton_mk_of_notMem (contMDiff_two hu hJu) hJu hne hz]

/-- **`π` is a local biholomorphism at every point `z` with `e_z = 1`**, in particular at every
point off `B` (`TauCeti.coincidentBranchMultiplicity_eq_one_of_notMem`). -/
theorem isLocalDiffeomorphAt_mk (hu : ContMDiff 𝓘(ℝ, ℂ) I 1 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂)
    {z : S} (hz : coincidentBranchMultiplicity I u z = 1) :
    letI := chartedSpace hu hJu hne
    IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) 1 (mk I u) z := by
  let := chartedSpace hu hJu hne
  have := isManifold hu hJu hne 1
  rw [← localMultiplicity_eq_one_iff_isLocalDiffeomorphAt
    (.of_forall (mdifferentiable_mk hu hJu hne)), localMultiplicity_mk hu hJu hne z, hz]

/-- **Holomorphic descent along `π`.** A map `f` from `S / Γ` into a Riemann surface is holomorphic
if and only if its pullback `f ∘ π` is: the criterion
`TauCeti.RiemannSurface.FiniteHolomorphicMap.mdifferentiable_comp_iff` for the finite holomorphic
map `TauCeti.CoincidentBranchQuotient.finiteHolomorphicMap`. -/
theorem mdifferentiable_comp_mk_iff {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    [IsManifold 𝓘(ℂ) 1 Y] (hu : ContMDiff 𝓘(ℝ, ℂ) I 1 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂)
    {f : CoincidentBranchQuotient I u → Y} :
    letI := chartedSpace hu hJu hne
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (f ∘ mk I u) ↔ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f := by
  let := chartedSpace hu hJu hne
  have := isManifold hu hJu hne 1
  have := t2Space (contMDiff_two hu hJu) hJu hne
  have h := (finiteHolomorphicMap hu hJu hne).mdifferentiable_comp_iff (g := f)
  rwa [coe_finiteHolomorphicMap] at h

/-- **The curve `v : S / Γ → N` with `u = v ∘ π` is pseudoholomorphic at `π z` when `e_z = 1`**,
for the Riemann surface structure `TauCeti.CoincidentBranchQuotient.chartedSpace`: `π` is then a
local biholomorphism at `z`, and near `π z` the curve `v` is `u` composed with its holomorphic
local inverse. -/
theorem isPseudoholomorphicAt_curve (hu : ContMDiff 𝓘(ℝ, ℂ) I 1 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂)
    {z : S} (hz : coincidentBranchMultiplicity I u z = 1) :
    letI := chartedSpace hu hJu hne
    haveI := isManifold hu hJu hne ∞
    IsPseudoholomorphicAt (ofComplexManifold ℂ (CoincidentBranchQuotient I u)) J
      (curve I hu.continuous) (mk I u z) := by
  let := chartedSpace hu hJu hne
  have := isManifold hu hJu hne ∞
  have := isManifold hu hJu hne 1
  have hπ := isLocalDiffeomorphAt_mk hu hJu hne hz
  -- Near `π z`, `v` is `u` composed with the holomorphic local inverse `L` of `π`.
  refine ((isPseudoholomorphic_iff.1 hJu _).comp (isPseudoholomorphicAt_ofComplexManifold_iff.2
    (hπ.mdifferentiableAt_localInverse one_ne_zero))).congr_of_eventuallyEq ?_
  filter_upwards [hπ.localInverse_eventuallyEq_right] with q hq
  simp only [Function.comp_apply, id_eq] at hq ⊢
  conv_lhs => rw [← hq]
  exact curve_mk hu.continuous _

/-- **The curve `v` is pseudoholomorphic on the regular part `(S / Γ) \ π(B)`**
(`TauCeti.CoincidentBranchQuotient.regularLocus`), for the Riemann surface structure
`TauCeti.CoincidentBranchQuotient.chartedSpace`. -/
theorem isPseudoholomorphicOn_curve (hu : ContMDiff 𝓘(ℝ, ℂ) I 1 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂) :
    letI := chartedSpace hu hJu hne
    haveI := isManifold hu hJu hne ∞
    IsPseudoholomorphicOn (ofComplexManifold ℂ (CoincidentBranchQuotient I u)) J
      (curve I hu.continuous) (regularLocus I u) := by
  let := chartedSpace hu hJu hne
  have := isManifold hu hJu hne ∞
  refine isPseudoholomorphicOn_iff.2 fun q hq ↦ ?_
  obtain ⟨z, hz, rfl⟩ := mem_regularLocus.1 hq
  exact (isPseudoholomorphicAt_curve hu hJu hne (coincidentBranchMultiplicity_eq_one_of_notMem
    (contMDiff_two hu hJu) hJu hne (notMem_criticalValuePreimage_of_mem_regularSource hz)))
    |>.isPseudoholomorphicWithinAt

/-- **The curve `v` is pseudoholomorphic on every open subset `U` of the regular part
`(S / Γ) \ π(B)`**, for the open-subset charts induced by the holomorphic atlas
`TauCeti.CoincidentBranchQuotient.chartedSpace`. -/
theorem isPseudoholomorphic_curve_comp_subtypeVal (hu : ContMDiff 𝓘(ℝ, ℂ) I 1 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂)
    (U : Opens (CoincidentBranchQuotient I u)) (hU : (U : Set _) ⊆ regularLocus I u) :
    letI := chartedSpace hu hJu hne
    haveI := isManifold hu hJu hne ∞
    IsPseudoholomorphic (ofComplexManifold ℂ U) J (curve I hu.continuous ∘ Subtype.val) := by
  let := chartedSpace hu hJu hne
  have := isManifold hu hJu hne ∞
  refine isPseudoholomorphic_iff.2 fun q ↦ IsPseudoholomorphicAt.comp ?_
    (isPseudoholomorphic_iff.1 (isPseudoholomorphic_ofComplexManifold_subtype_val U) q)
  exact ((isPseudoholomorphicOn_curve hu hJu hne).isPseudoholomorphicWithinAt (hU q.property))
    |>.isPseudoholomorphicAt_of_mem_nhds
      ((isOpen_regularLocus (contMDiff_two hu hJu) hJu hne).mem_nhds (hU q.property))

end TauCeti.CoincidentBranchQuotient
