/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Degree
public import TauCeti.Geometry.Symplectic.JHolomorphic.CurveQuotient.LocalPower
import TauCeti.Analysis.Complex.RiemannSurface.LocalNormalForm
import TauCeti.Geometry.Manifold.Complex.Chart
import TauCeti.Geometry.Symplectic.JHolomorphic.CurveQuotient.Regular
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Data.Set.Card.Arithmetic

/-!
# The Riemann surface structure of the quotient by coincident branches

Let `S` be a compact connected Hausdorff Riemann surface, `N` a Hausdorff manifold with a smooth
almost complex structure `J`, and `u : S → N` a nonconstant pseudoholomorphic map of class `C²`,
with the finite preimage `B = u⁻¹(u(Crit u))` of its critical values. In McDuff–Salamon's
construction of the simple curve underlying `u` (Proposition 2.5.1), `u` factors as `u = v ∘ π`
through the quotient map `π : S → S / Γ` by the closure `Γ` of the coincident-branch relation
(`TauCeti.CoincidentBranchQuotient`). This file makes the whole quotient `S / Γ` a Riemann surface,
for which `π` is a holomorphic branched cover with local degree `e_z` at `z`, the local
multiplicity `TauCeti.coincidentBranchMultiplicity`, and with degree `d`, the number of points of
a fibre off `π(B)`.

The charts are **branch charts**. Take a holomorphic coordinate `φ` of `S` centred at `z`, and the
product `g(q) = ∏ φ(y)` over the points `y` of the fibre `π⁻¹(q)` in a small neighbourhood `V` of
`z` (`TauCeti.CoincidentBranchQuotient.branchProduct`). In a suitable coordinate `χ` centred at `z`
the pullback is `g ∘ π = χ ^ e_z`
(`TauCeti.CoincidentBranchQuotient.exists_isOpen_branchProduct_eq_pow`). Near `z`, a point of
`S / Γ` off `π(B)` has exactly `e_z` preimages in the domain of `χ`, and their coordinates are
`e_z`-th roots of one number, so they are all of its `e_z`-th roots. Hence two points of the
domain of `χ` with the same `e_z`-th power of their coordinates have the same image under `π`, and
`g` is a homeomorphism from `π(dom χ)` onto an open subset of `ℂ`
(`TauCeti.CoincidentBranchQuotient.exists_openPartialHomeomorph_apply_mk_eq_pow`).

The atlas (`TauCeti.CoincidentBranchQuotient.chartedSpace`) consists of all charts `e` of `S / Γ`
with `e ∘ π = χ ^ m` on the domain of a holomorphic coordinate `χ` of `S`, for some `m ≥ 1`, whose
domain is `π(dom χ)`. Their transition maps are holomorphic
(`TauCeti.CoincidentBranchQuotient.isManifold`):

* `e ∘ π` is holomorphic wherever it is defined: near a point `w ∉ B` it is `χ ^ m` composed with a
  holomorphic deck transformation of `π` carrying `w` into the domain of `χ`, and the finitely many
  points of `B` are removable singularities;
* the transition `e' ∘ e⁻¹` is, near a coordinate `y = x ^ m ≠ 0`, the holomorphic map
  `e' ∘ π ∘ χ⁻¹` composed with a holomorphic local `m`-th root, and `0` is a removable
  singularity.

For this structure `π` is holomorphic (`TauCeti.CoincidentBranchQuotient.mdifferentiable_mk`) with
local multiplicity `e_z` at `z` (`TauCeti.CoincidentBranchQuotient.localMultiplicity_mk`), since in
the coordinates `χ` and `e` it is `x ↦ x ^ e_z`, and its degree is the number of points of any fibre
off `π(B)` (`TauCeti.CoincidentBranchQuotient.degree_mk`), where all local multiplicities are `1`.

The pseudoholomorphy of the descended curve `v : S / Γ → N` for this structure, which needs the
removal of its singularities at the finitely many points of `π(B)`, is not treated here.

## Main definitions

* `TauCeti.CoincidentBranchQuotient.chartedSpace`: the atlas of branch charts of `S / Γ`.
* `TauCeti.CoincidentBranchQuotient.finiteHolomorphicMap`: `π` as a finite holomorphic map.

## Main results

* `TauCeti.CoincidentBranchQuotient.exists_openPartialHomeomorph_apply_mk_eq_pow`: the branch
  chart at `π z`, in which `π` is `x ↦ x ^ e_z`.
* `TauCeti.CoincidentBranchQuotient.isManifold`: `S / Γ` is a Riemann surface.
* `TauCeti.CoincidentBranchQuotient.mdifferentiable_mk`: `π` is holomorphic.
* `TauCeti.CoincidentBranchQuotient.localMultiplicity_mk`: the local multiplicity of `π` at `z` is
  `e_z`.
* `TauCeti.CoincidentBranchQuotient.degree_mk`: the degree of `π` is the number of points of a
  fibre off `π(B)`.
* `TauCeti.CoincidentBranchQuotient.degree_mk_eq_ncard_setOf_germFactorsThrough`: the degree of
  `π` is the number of coincident branches at a point off `B`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Proposition 2.5.1 and its proof.
* C. Wendl, *Lectures on holomorphic curves in symplectic and contact geometry*, arXiv:1011.1690,
  Proposition 4.3.
-/

public section

open Set Filter Topology IsManifold Polynomial
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti.CoincidentBranchQuotient

open SmoothAlmostComplexStructure RiemannSurface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S]
  {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {J : SmoothAlmostComplexStructure I N} {u : S → N}

/-! ### Branch charts -/

omit [IsManifold 𝓘(ℂ) ∞ S] [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ N] in
/-- A function on `S / Γ` whose pullback is `χ ^ m` on the domain of a chart `χ` of `S` maps the
open subsets of `π(dom χ)` to open sets. -/
private theorem isOpen_image_of_apply_mk_eq_pow {g : CoincidentBranchQuotient I u → ℂ}
    {χ : OpenPartialHomeomorph S ℂ} {m : ℕ} (hm : 0 < m)
    (hg : ∀ w ∈ χ.source, g (mk I u w) = χ w ^ m) {U : Set (CoincidentBranchQuotient I u)}
    (hU : U ⊆ mk I u '' χ.source) (hUo : IsOpen U) : IsOpen (g '' U) := by
  have himage : g '' U = (fun x : ℂ ↦ x ^ m) '' (χ '' (χ.source ∩ mk I u ⁻¹' U)) := by
    ext x
    constructor
    · rintro ⟨_, hq, rfl⟩
      obtain ⟨w, hw, rfl⟩ := hU hq
      exact ⟨χ w, ⟨w, ⟨hw, hq⟩, rfl⟩, (hg w hw).symm⟩
    · rintro ⟨_, ⟨w, ⟨hw, hwU⟩, rfl⟩, rfl⟩
      exact ⟨mk I u w, hwU, hg w hw⟩
  -- The power map is a nonconstant entire function, hence open.
  have hpow : IsOpenMap fun x : ℂ ↦ x ^ m :=
    ((analyticOnNhd_id.pow m).is_constant_or_isOpenMap).resolve_left fun ⟨c, hc⟩ ↦
      zero_ne_one ((zero_pow hm.ne').symm.trans ((hc 0).trans (hc 1).symm) |>.trans (one_pow m))
  rw [himage]
  exact hpow _ (χ.isOpen_image_of_subset_source
    (χ.open_source.inter (hUo.preimage continuous_mk)) inter_subset_left)

variable [CompactSpace S] [PreconnectedSpace S] [T2Space S] [T2Space N]

/-- A function on `S / Γ` whose pullback is `χ ^ m` on the domain of a chart `χ` of `S` is
continuous on `π(dom χ)`. -/
private theorem continuousOn_image_of_apply_mk_eq_pow (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂)
    {g : CoincidentBranchQuotient I u → ℂ} {χ : OpenPartialHomeomorph S ℂ} {m : ℕ}
    (hg : ∀ w ∈ χ.source, g (mk I u w) = χ w ^ m) : ContinuousOn g (mk I u '' χ.source) := by
  rintro _ ⟨w, hw, rfl⟩
  have hgw : (g ∘ mk I u) =ᶠ[𝓝 w] fun y ↦ χ y ^ m := by
    filter_upwards [χ.open_source.mem_nhds hw] with y hy using hg y hy
  have hc : ContinuousAt (g ∘ mk I u) w :=
    ((continuous_pow m).continuousAt.comp (χ.continuousAt hw)).congr hgw.symm
  refine ContinuousAt.continuousWithinAt ?_
  rw [ContinuousAt, ← (isOpenMap_mk hu hJu hne).map_nhds_eq continuous_mk.continuousAt]
  exact tendsto_map'_iff.2 hc

omit [IsManifold 𝓘(ℂ) ∞ S] [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ N]
  [CompactSpace S] [PreconnectedSpace S] [T2Space S] [T2Space N] in
/-- A function on `S / Γ` whose pullback is `χ ^ m` on the domain of a chart `χ` of `S` centred at
`z` is injective on `π(dom χ)`, provided every point of `π(dom χ)` other than `π z` lies off `π(B)`
and has `m` preimages in the domain of `χ`: these preimages have as coordinates all the `m`-th
roots of one number. -/
private theorem injOn_image_of_apply_mk_eq_pow {g : CoincidentBranchQuotient I u → ℂ}
    {χ : OpenPartialHomeomorph S ℂ} {m : ℕ} (hm : 0 < m)
    (hg : ∀ w ∈ χ.source, g (mk I u w) = χ w ^ m) {z : S} (hzχ : z ∈ χ.source) (hχz : χ z = 0)
    (hB : ∀ w ∈ χ.source, mk I u w ∈ mk I u '' criticalValuePreimage I u → mk I u w = mk I u z)
    (hcount : ∀ w ∈ χ.source, mk I u w ∉ mk I u '' criticalValuePreimage I u →
      (χ.source ∩ mk I u ⁻¹' {mk I u w}).ncard = m) :
    InjOn g (mk I u '' χ.source) := by
  classical
  rintro _ ⟨w, hw, rfl⟩ _ ⟨w', hw', rfl⟩ h
  rw [hg w hw, hg w' hw'] at h
  -- A point with vanishing coordinate is `z`.
  have hzero : ∀ y ∈ χ.source, χ y ^ m = 0 → y = z := fun y hy hy0 ↦
    χ.injOn hy hzχ ((pow_eq_zero_iff hm.ne').1 hy0 |>.trans hχz.symm)
  by_cases hc : χ w ^ m = 0
  · rw [hzero w hw hc, hzero w' hw' (h ▸ hc)]
  have hwB : mk I u w ∉ mk I u '' criticalValuePreimage I u := fun hwB ↦
    hc (by rw [← hg w hw, hB w hw hwB, hg z hzχ, hχz, zero_pow hm.ne'])
  -- The `m` points of the fibre of `π w` in the domain of `χ` have as coordinates `m` of the at
  -- most `m` roots of `χ w ^ m`, hence all of them, among which `χ w'`.
  set F := χ.source ∩ mk I u ⁻¹' {mk I u w}
  have hsub : χ '' F ⊆ ((nthRoots m (χ w ^ m)).toFinset : Set ℂ) := by
    rintro _ ⟨y, ⟨hy, hyw⟩, rfl⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, mem_nthRoots hm, ← hg y hy, mem_preimage.1 hyw,
      hg w hw]
  have hcard : ((nthRoots m (χ w ^ m)).toFinset : Set ℂ).ncard ≤ (χ '' F).ncard := by
    rw [ncard_coe_finset, (χ.injOn.mono inter_subset_left).ncard_image, hcount w hw hwB]
    exact (Multiset.toFinset_card_le _).trans (card_nthRoots m _)
  have hw'F : χ w' ∈ χ '' F := by
    rw [eq_of_subset_of_ncard_le hsub hcard (Finset.finite_toSet _), Finset.mem_coe,
      Multiset.mem_toFinset, mem_nthRoots hm, h]
  obtain ⟨y, ⟨hy, hyw⟩, hyw'⟩ := hw'F
  rw [χ.injOn hy hw' hyw'] at hyw
  exact hyw.symm

/-- **The branch chart at `π z`.** For a nonconstant `C²` pseudoholomorphic map `u` from a compact
connected Hausdorff Riemann surface into a Hausdorff almost complex manifold and a point `z`, there
is a chart `e` of the quotient `S / Γ` by the coincident branches of `u`, and a chart `χ` of `S`
centred at `z`, such that the domain of `e` is the image under `π` of the domain of `χ` and
`e ∘ π = χ ^ e_z` there, where `e_z` is the local multiplicity
`TauCeti.coincidentBranchMultiplicity` of `u` at `z`. -/
theorem exists_openPartialHomeomorph_apply_mk_eq_pow (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂) (z : S) :
    ∃ (e : OpenPartialHomeomorph (CoincidentBranchQuotient I u) ℂ)
      (χ : OpenPartialHomeomorph S ℂ), χ ∈ maximalAtlas 𝓘(ℂ) 1 S ∧ z ∈ χ.source ∧ χ z = 0 ∧
        e.source = mk I u '' χ.source ∧
        ∀ w ∈ χ.source, e (mk I u w) = χ w ^ coincidentBranchMultiplicity I u z := by
  set m := coincidentBranchMultiplicity I u z
  have hm : 0 < m := coincidentBranchMultiplicity_pos hu hJu hne z
  -- A chart of `S` centred at `z`.
  have hd : ∀ᶠ y in 𝓝 z, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (id : S → S) y :=
    Eventually.of_forall fun _ ↦ mdifferentiableAt_id
  obtain ⟨φ, hφ, hzφ, hφ0, -⟩ := exists_chart_eq_pow_localMultiplicity hd
    ((localMultiplicity_pos_iff hd).1 (by rw [localMultiplicity_id]; exact one_pos))
    (chart_mem_maximalAtlas z) (mem_chart_source ℂ z) univ_mem
  -- The branch product in a coordinate `χ₀` centred at `z` in which it is `χ₀ ^ m`.
  obtain ⟨W₀, hW₀, hcount⟩ :=
    exists_mem_nhds_forall_eventually_ncard_inter_preimage_mk_eq hu hJu hne z
  obtain ⟨V, hVW, -, -, -, -, -, -, χ₀, hχ₀, hzχ₀, hχ₀0, hχ₀V, hpow⟩ :=
    exists_isOpen_branchProduct_eq_pow hu hJu hne hφ hzφ hφ0 hW₀
  -- Near `π z`, a point off `π(B)` has `m` preimages in the domain of `χ₀`, and the only point of
  -- `π(B)` is `π z`. Restrict `χ₀` to the preimage of such a neighbourhood `O`.
  have := t2Space hu hJu hne
  have hB : ∀ᶠ q in 𝓝 (mk I u z), q ∈ mk I u '' criticalValuePreimage I u → q = mk I u z := by
    have hfin := ((finite_criticalValuePreimage (hu.of_le one_le_two) hJu hne).image
      (mk I u)).sdiff (t := {mk I u z})
    filter_upwards [hfin.isClosed.compl_mem_nhds fun h ↦ h.2 rfl] with q hq hqB
    by_contra hqz
    exact hq ⟨hqB, hqz⟩
  obtain ⟨O, hOsub, hOo, hzO⟩ := mem_nhds_iff.1
    ((hcount χ₀.source (χ₀.open_source.mem_nhds hzχ₀) (hχ₀V.trans hVW)).and hB)
  have hOo' : IsOpen (mk I u ⁻¹' O) := hOo.preimage continuous_mk
  set χ := χ₀.restr (mk I u ⁻¹' O)
  have hχs : χ.source = χ₀.source ∩ mk I u ⁻¹' O := χ₀.restr_source' _ hOo'
  have hg : ∀ w ∈ χ.source, branchProduct V φ (mk I u w) = χ w ^ m := fun w hw ↦
    hpow w (hχs ▸ hw).1
  have hzχ : z ∈ χ.source := hχs ▸ ⟨hzχ₀, hzO⟩
  have hinj := injOn_image_of_apply_mk_eq_pow hm hg hzχ (by simpa [χ] using hχ₀0)
    (fun w hw ↦ (hOsub (hχs ▸ hw).2).2) fun w hw hwB ↦ by
      -- The fibre of `π w` lies in the preimage of `O`.
      have hwO : mk I u w ∈ O := (hχs ▸ hw).2
      have hfib : χ.source ∩ mk I u ⁻¹' {mk I u w} = χ₀.source ∩ mk I u ⁻¹' {mk I u w} := by
        rw [hχs, inter_assoc, inter_eq_right.2 fun y hy ↦ mem_preimage.2
          ((mem_preimage.1 hy : mk I u y = mk I u w) ▸ hwO)]
      rw [hfib]
      exact (hOsub hwO).1 hwB
  have hso : IsOpen (mk I u '' χ.source) := isOpenMap_mk hu hJu hne _ χ.open_source
  have : Nonempty (CoincidentBranchQuotient I u) := ⟨mk I u z⟩
  refine ⟨.ofContinuousOpenRestrict hinj.toPartialEquiv
    (continuousOn_image_of_apply_mk_eq_pow hu hJu hne hg) (fun U hU ↦ ?_) hso,
    χ, restr_mem_maximalAtlas _ hχ₀ hOo', hzχ, by simpa [χ] using hχ₀0, rfl, hg⟩
  rw [Set.domRestrict_eq, image_comp]
  exact isOpen_image_of_apply_mk_eq_pow hm hg (Subtype.coe_image_subset _ U)
    (hso.isOpenMap_subtypeVal U hU)

/-! ### Holomorphic transition maps -/

/-- For a chart `e` of `S / Γ` with `e ∘ π = χ ^ m` on the domain of a chart `χ` of `S`, and
domain `π(dom χ)`, the pullback `e ∘ π` is holomorphic wherever it is defined. Off `B` it is
`χ ^ m` composed with a holomorphic deck transformation of `π`; the points of `B` are removable
singularities. -/
private theorem mdifferentiableAt_comp_mk (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂)
    {e : OpenPartialHomeomorph (CoincidentBranchQuotient I u) ℂ} {χ : OpenPartialHomeomorph S ℂ}
    {m : ℕ} (hχ : χ ∈ maximalAtlas 𝓘(ℂ) 1 S) (hes : e.source = mk I u '' χ.source)
    (hep : ∀ w ∈ χ.source, e (mk I u w) = χ w ^ m) {w : S} (hw : mk I u w ∈ e.source) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (e ∘ mk I u) w := by
  have hreg : ∀ w', w' ∉ criticalValuePreimage I u → mk I u w' ∈ e.source →
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (e ∘ mk I u) w' := by
    intro w' hw'B hw'
    rw [hes] at hw'
    obtain ⟨w₂, hw₂, h⟩ := hw'
    obtain ⟨ψ, hψw, hψd, hψmk⟩ :=
      exists_mdifferentiableAt_mk_comp_eventuallyEq hu hJu hne hw'B h.symm
    have hψχ : ψ w' ∈ χ.source := hψw ▸ hw₂
    have hd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun y ↦ χ (ψ y) ^ m) w' :=
      (differentiableAt_pow m).mdifferentiableAt.comp w'
        ((mdifferentiableAt_of_mem_maximalAtlas hχ hψχ).comp w' hψd.self_of_nhds)
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [hψmk, hψd.self_of_nhds.continuousAt.preimage_mem_nhds
      (χ.open_source.mem_nhds hψχ)] with y hy hyχ
    rw [Function.comp_apply, ← hy, Function.comp_apply, hep _ hyχ]
  refine mdifferentiableAt_of_continuousAt_of_eventually_nhdsNE
    ((e.continuousAt hw).comp continuous_mk.continuousAt) ?_
  filter_upwards [eventually_nhdsNE_notMem_criticalValuePreimage (hu.of_le one_le_two) hJu hne w,
    nhdsWithin_le_nhds (continuous_mk.continuousAt.preimage_mem_nhds
      (e.open_source.mem_nhds hw))] with y hyB hy
  exact hreg y hyB hy

/-- **Holomorphy of the transitions between branch charts.** For charts `e₁`, `e₂` of `S / Γ` with
`eᵢ ∘ π = χᵢ ^ mᵢ` on the domains of charts `χᵢ` of `S` and domains `π(dom χᵢ)`, the transition
`e₂ ∘ e₁⁻¹` is holomorphic. Near a coordinate `x ^ m₁ ≠ 0` it is the holomorphic map
`e₂ ∘ π ∘ χ₁⁻¹` composed with a local `m₁`-th root; the coordinate `0` is a removable
singularity. -/
private theorem differentiableAt_symm_trans (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂)
    {e₁ e₂ : OpenPartialHomeomorph (CoincidentBranchQuotient I u) ℂ}
    {χ₁ χ₂ : OpenPartialHomeomorph S ℂ} {m₁ m₂ : ℕ} (hχ₁ : χ₁ ∈ maximalAtlas 𝓘(ℂ) 1 S)
    (hm₁ : 0 < m₁) (hes₁ : e₁.source = mk I u '' χ₁.source)
    (hep₁ : ∀ w ∈ χ₁.source, e₁ (mk I u w) = χ₁ w ^ m₁) (hχ₂ : χ₂ ∈ maximalAtlas 𝓘(ℂ) 1 S)
    (hes₂ : e₂.source = mk I u '' χ₂.source)
    (hep₂ : ∀ w ∈ χ₂.source, e₂ (mk I u w) = χ₂ w ^ m₂) {y : ℂ}
    (hy : y ∈ (e₁.symm ≫ₕ e₂).source) : DifferentiableAt ℂ (e₁.symm ≫ₕ e₂) y := by
  have hreg : ∀ y ∈ (e₁.symm ≫ₕ e₂).source, y ≠ 0 → DifferentiableAt ℂ (e₁.symm ≫ₕ e₂) y := by
    intro y hy hy0
    obtain ⟨hy₁, hy₂⟩ := hy
    obtain ⟨w, hw, hwy⟩ : e₁.symm y ∈ mk I u '' χ₁.source := hes₁ ▸ e₁.map_target hy₁
    have hxy : χ₁ w ^ m₁ = y := by rw [← hep₁ w hw, hwy, e₁.right_inv hy₁]
    have hx0 : χ₁ w ≠ 0 := fun h ↦ hy0 (by rw [← hxy, h, zero_pow hm₁.ne'])
    subst hxy
    -- A holomorphic local `m₁`-th root `R` near `χ₁ w ^ m₁`, with `R (χ₁ w ^ m₁) = χ₁ w`.
    have hP := hasStrictDerivAt_pow m₁ (χ₁ w)
    have hP' : (m₁ : ℂ) * χ₁ w ^ (m₁ - 1) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.2 hm₁.ne') (pow_ne_zero _ hx0)
    set R := hP.localInverse _ _ _ hP'
    have hRd : DifferentiableAt ℂ R (χ₁ w ^ m₁) :=
      (hP.to_localInverse hP').hasDerivAt.differentiableAt
    have hRx : R (χ₁ w ^ m₁) = χ₁ w := (hP.eventually_left_inverse hP').self_of_nhds
    -- The holomorphic map `e₂ ∘ π ∘ χ₁⁻¹` near `χ₁ w`.
    have hB : DifferentiableAt ℂ (fun x ↦ e₂ (mk I u (χ₁.symm x))) (R (χ₁ w ^ m₁)) := by
      rw [hRx, ← mdifferentiableAt_iff_differentiableAt]
      have h₁ := mdifferentiableAt_comp_mk hu hJu hne hχ₂ hes₂ hep₂ (by rw [hwy]; exact hy₂)
      rw [← χ₁.left_inv hw] at h₁
      exact h₁.comp _ (mdifferentiableAt_symm_of_mem_maximalAtlas hχ₁ (χ₁.map_source hw))
    refine (hB.comp _ hRd).congr_of_eventuallyEq ?_
    filter_upwards [hP.eventually_right_inverse hP', hRd.continuousAt.preimage_mem_nhds
      (χ₁.open_target.mem_nhds (by rw [hRx]; exact χ₁.map_source hw))] with y' hy' hy'χ
    have hmem : mk I u (χ₁.symm (R y')) ∈ e₁.source :=
      hes₁ ▸ mem_image_of_mem _ (χ₁.map_target hy'χ)
    have he₁ : e₁.symm y' = mk I u (χ₁.symm (R y')) := by
      rw [← e₁.left_inv hmem, hep₁ _ (χ₁.map_target hy'χ), χ₁.right_inv hy'χ]
      exact congrArg e₁.symm hy'.symm
    simp only [OpenPartialHomeomorph.coe_trans, Function.comp_apply, he₁]
  rcases eq_or_ne y 0 with rfl | hy0
  · have hs : (e₁.symm ≫ₕ e₂).source ∈ 𝓝 0 := (e₁.symm ≫ₕ e₂).open_source.mem_nhds hy
    exact ((Complex.differentiableOn_compl_singleton_and_continuousAt_iff hs).1
      ⟨fun y' hy' ↦ (hreg y' hy'.1 hy'.2).differentiableWithinAt,
        (e₁.symm ≫ₕ e₂).continuousAt hy⟩).differentiableAt hs
  · exact hreg y hy hy0

/-! ### The atlas of branch charts -/

/-- **The atlas of branch charts of `S / Γ`**, for a nonconstant `C²` pseudoholomorphic map `u`
from a compact connected Hausdorff Riemann surface into a Hausdorff almost complex manifold: the
charts `e` of `S / Γ` such that, for a chart `χ` of the maximal holomorphic atlas of `S` and some
`m ≥ 1`, the domain of `e` is `π(dom χ)` and `e ∘ π = χ ^ m` there. The preferred chart at `q` is
a branch chart centred at a chosen preimage `z` of `q`, with exponent the local multiplicity `e_z`
(`TauCeti.CoincidentBranchQuotient.exists_openPartialHomeomorph_apply_mk_eq_pow`). With these
charts `S / Γ` is a Riemann surface (`TauCeti.CoincidentBranchQuotient.isManifold`). -/
@[instance_reducible]
noncomputable def chartedSpace (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂) :
    ChartedSpace ℂ (CoincidentBranchQuotient I u) where
  atlas := {e | ∃ (χ : OpenPartialHomeomorph S ℂ) (m : ℕ), χ ∈ maximalAtlas 𝓘(ℂ) 1 S ∧ 0 < m ∧
    e.source = mk I u '' χ.source ∧ ∀ w ∈ χ.source, e (mk I u w) = χ w ^ m}
  chartAt q :=
    (exists_openPartialHomeomorph_apply_mk_eq_pow hu hJu hne (mk_surjective q).choose).choose
  mem_chart_source q := by
    obtain ⟨χ, -, hz, -, hs, -⟩ :=
      (exists_openPartialHomeomorph_apply_mk_eq_pow hu hJu hne (mk_surjective q).choose).choose_spec
    rw [hs]
    exact ⟨_, hz, (mk_surjective q).choose_spec⟩
  chart_mem_atlas q := by
    obtain ⟨χ, hχ, -, -, hs, hp⟩ :=
      (exists_openPartialHomeomorph_apply_mk_eq_pow hu hJu hne (mk_surjective q).choose).choose_spec
    exact ⟨χ, _, hχ, coincidentBranchMultiplicity_pos hu hJu hne _, hs, hp⟩

/-- The charts of the atlas `TauCeti.CoincidentBranchQuotient.chartedSpace` of `S / Γ` are the
charts `e` with domain `π(dom χ)` and `e ∘ π = χ ^ m` there, for a chart `χ` of the maximal
holomorphic atlas of `S` and some `m ≥ 1`. -/
theorem mem_atlas_iff (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂)
    {e : OpenPartialHomeomorph (CoincidentBranchQuotient I u) ℂ} :
    letI := chartedSpace hu hJu hne
    e ∈ atlas ℂ (CoincidentBranchQuotient I u) ↔
      ∃ (χ : OpenPartialHomeomorph S ℂ) (m : ℕ), χ ∈ maximalAtlas 𝓘(ℂ) 1 S ∧ 0 < m ∧
        e.source = mk I u '' χ.source ∧ ∀ w ∈ χ.source, e (mk I u w) = χ w ^ m :=
  Iff.rfl

/-- **The quotient `S / Γ` is a Riemann surface**, for a nonconstant `C²` pseudoholomorphic map
`u` from a compact connected Hausdorff Riemann surface into a Hausdorff almost complex manifold,
with the atlas of branch charts `TauCeti.CoincidentBranchQuotient.chartedSpace`. -/
theorem isManifold (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂) :
    letI := chartedSpace hu hJu hne
    IsManifold 𝓘(ℂ) ∞ (CoincidentBranchQuotient I u) := by
  let := chartedSpace hu hJu hne
  refine isManifold_of_contDiffOn _ _ _ fun e e' he he' ↦ ?_
  obtain ⟨χ, m, hχ, hm, hes, hep⟩ := (mem_atlas_iff hu hJu hne).1 he
  obtain ⟨χ', m', hχ', -, hes', hep'⟩ := (mem_atlas_iff hu hJu hne).1 he'
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp,
    Function.comp_id, preimage_id_eq, id_eq, range_id, inter_univ]
  exact DifferentiableOn.contDiffOn (fun y hy ↦ (differentiableAt_symm_trans hu hJu hne hχ hm hes
    hep hχ' hes' hep' hy).differentiableWithinAt) (e.symm ≫ₕ e').open_source

/-! ### The quotient map as a branched cover -/

/-- **The quotient map `π : S → S / Γ` is holomorphic**, for the atlas of branch charts
`TauCeti.CoincidentBranchQuotient.chartedSpace`. -/
theorem mdifferentiable_mk (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂) :
    letI := chartedSpace hu hJu hne
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (mk I u) := by
  let := chartedSpace hu hJu hne
  have := isManifold hu hJu hne
  intro w
  set c := chartAt ℂ (mk I u w)
  obtain ⟨χ, m, hχ, -, hes, hep⟩ := (mem_atlas_iff hu hJu hne).1 (chart_mem_atlas ℂ (mk I u w))
  have hw : mk I u w ∈ c.source := mem_chart_source ℂ _
  refine mdifferentiableAt_of_comp_of_injOn continuous_mk.continuousAt ?_
    ⟨_, c.open_source.mem_nhds hw, c.injOn⟩ ?_
  · filter_upwards [c.open_source.mem_nhds hw] with q hq
    exact mdifferentiableAt_of_mem_maximalAtlas (chart_mem_maximalAtlas _) hq
  · filter_upwards [continuous_mk.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hw)]
      with y hy
    exact mdifferentiableAt_comp_mk hu hJu hne hχ hes hep hy

/-- **The quotient map `π : S → S / Γ` as a finite holomorphic map**, for the atlas of branch charts
`TauCeti.CoincidentBranchQuotient.chartedSpace`: it is holomorphic
(`TauCeti.CoincidentBranchQuotient.mdifferentiable_mk`) and takes two distinct values
(`TauCeti.CoincidentBranchQuotient.exists_mk_ne_mk`). Its underlying map is `π`
(`TauCeti.CoincidentBranchQuotient.coe_finiteHolomorphicMap`), so its local multiplicities and
degree are given by `TauCeti.CoincidentBranchQuotient.localMultiplicity_mk` and
`TauCeti.CoincidentBranchQuotient.degree_mk`. -/
noncomputable def finiteHolomorphicMap (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂) :
    letI := chartedSpace hu hJu hne
    FiniteHolomorphicMap S (CoincidentBranchQuotient I u) :=
  letI := chartedSpace hu hJu hne
  haveI := isManifold hu hJu hne
  .ofMDifferentiable (mdifferentiable_mk hu hJu hne) (exists_mk_ne_mk hu.continuous hne)

/-- The underlying map of `TauCeti.CoincidentBranchQuotient.finiteHolomorphicMap` is `π`. -/
@[simp]
theorem coe_finiteHolomorphicMap (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂) :
    letI := chartedSpace hu hJu hne
    ⇑(finiteHolomorphicMap hu hJu hne) = mk I u :=
  letI := chartedSpace hu hJu hne
  haveI := isManifold hu hJu hne
  FiniteHolomorphicMap.coe_ofMDifferentiable _ _

/-- **The local multiplicity of `π` at `z` is `e_z`**, the local multiplicity
`TauCeti.coincidentBranchMultiplicity` of the coincident-branch relation of `u` at `z`: in a chart
of `S` centred at `z` and the branch chart at `π z`, the map `π` is `x ↦ x ^ e_z`. By
`TauCeti.CoincidentBranchQuotient.coe_finiteHolomorphicMap` this is also the local multiplicity of
`TauCeti.CoincidentBranchQuotient.finiteHolomorphicMap`. -/
theorem localMultiplicity_mk (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂) (z : S) :
    letI := chartedSpace hu hJu hne
    localMultiplicity (mk I u) z = coincidentBranchMultiplicity I u z := by
  let := chartedSpace hu hJu hne
  have := isManifold hu hJu hne
  have hm := coincidentBranchMultiplicity_pos hu hJu hne z
  obtain ⟨e, χ, hχ, hzχ, hχz, hes, hep⟩ := exists_openPartialHomeomorph_apply_mk_eq_pow hu hJu hne z
  have he : e ∈ maximalAtlas 𝓘(ℂ) 1 (CoincidentBranchQuotient I u) :=
    subset_maximalAtlas ((mem_atlas_iff hu hJu hne).2 ⟨χ, _, hχ, hm, hes, hep⟩)
  refine localMultiplicity_eq_of_coordinate_eventuallyEq_pow_zero hχ he hzχ
    (hes ▸ mem_image_of_mem _ hzχ) (Eventually.of_forall (mdifferentiable_mk hu hJu hne)) hχz
    (by rw [hep z hzχ, hχz, zero_pow hm.ne']) ?_
  filter_upwards [χ.open_target.mem_nhds (hχz ▸ χ.map_source hzχ)] with x hx
  rw [hep _ (χ.map_target hx), χ.right_inv hx]

/-- **The degree of `π` is the number of points of a fibre off `π(B)`**, for a nonconstant `C²`
pseudoholomorphic map `u` from a compact connected Hausdorff Riemann surface into a Hausdorff almost
complex manifold: the local multiplicities at the points off `B = u⁻¹(u(Crit u))` are `1`. By
`TauCeti.CoincidentBranchQuotient.exists_pos_forall_ncard_preimage_mk_eq` these numbers are all the
same `d ≥ 1`. By `TauCeti.CoincidentBranchQuotient.coe_finiteHolomorphicMap` this is also the degree
of `TauCeti.CoincidentBranchQuotient.finiteHolomorphicMap`. -/
theorem degree_mk (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂)
    {q : CoincidentBranchQuotient I u} (hq : q ∉ mk I u '' criticalValuePreimage I u) :
    letI := chartedSpace hu hJu hne
    degree (mk I u) = (mk I u ⁻¹' {q}).ncard := by
  let := chartedSpace hu hJu hne
  have := isManifold hu hJu hne
  have := t2Space hu hJu hne
  have : PreconnectedSpace (CoincidentBranchQuotient I u) :=
    mk_surjective.denseRange.preconnectedSpace continuous_mk
  have hnc (x : S) : ¬ EventuallyConst (mk I u) (𝓝 x) := by
    simpa using (finiteHolomorphicMap hu hJu hne).not_eventuallyConst x
  rw [← fiberMultiplicitySum_eq_degree (mdifferentiable_mk hu hJu hne) hnc q,
    fiberMultiplicitySum_def, ← finsum_one]
  refine finsum_mem_congr rfl fun x hx ↦ ?_
  have hxB : x ∉ criticalValuePreimage I u := fun hxB ↦
    hq (mem_preimage.1 hx ▸ mem_image_of_mem _ hxB)
  rw [localMultiplicity_mk hu hJu hne x,
    coincidentBranchMultiplicity_eq_one_of_notMem hu hJu hne hxB]

/-- **The degree of `π` is the number of coincident branches at a point off `B`**, for a
nonconstant `C²` pseudoholomorphic map `u` from a compact connected Hausdorff Riemann surface into a
Hausdorff almost complex manifold and a point `z ∉ B = u⁻¹(u(Crit u))`: it is the number of points
`ζ` such that the branch of `u` at `z` factors holomorphically through the branch of `u` at `ζ`. -/
theorem degree_mk_eq_ncard_setOf_germFactorsThrough (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂) {z : S}
    (hz : z ∉ criticalValuePreimage I u) :
    letI := chartedSpace hu hJu hne
    degree (mk I u) = {ζ | GermFactorsThrough u z u ζ}.ncard := by
  rw [degree_mk hu hJu hne ((mk_mem_image_criticalValuePreimage_iff hu.continuous).not.2 hz),
    preimage_mk_singleton_mk_of_notMem hu hJu hne hz]

end TauCeti.CoincidentBranchQuotient
