/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Sobolev.Pseudoholomorphic.Bordered
public import TauCeti.Geometry.Manifold.Complex.TotallyReal.Basic
import TauCeti.Analysis.Calculus.ContDiff.Slice
import TauCeti.Analysis.Complex.CauchyRiemann.Weak.Bootstrap
import TauCeti.Analysis.Complex.CauchyRiemann.Weak.Bootstrap.Boundary
import TauCeti.Geometry.Manifold.Complex.ClosedUpperHalfPlane.Boundary
import TauCeti.Geometry.Manifold.Complex.TotallyReal.AdaptedChart.Parametric
import TauCeti.Geometry.Manifold.Complex.TotallyReal.Examples
import TauCeti.Geometry.Manifold.Sobolev.LocalMap.Bordered.Atlas.Higher
import TauCeti.Geometry.Manifold.Sobolev.LocalMap.Bordered.Morrey
import TauCeti.Geometry.Manifold.Sobolev.LocalMap.Locality
import TauCeti.Geometry.Manifold.Sobolev.Pseudoholomorphic.Bordered.Comparison

/-!
# Regularity up to a totally real boundary of weak pseudoholomorphic maps

Let `X` be a Riemann surface with boundary, `M` a manifold modelled on a boundaryless model `I`
with finite-dimensional model vector space, `J` a domain-dependent almost complex structure on `M`
and `ν` an inhomogeneous term, both of class `C^ℓ`, and `ι : N → M` a `C^k` map with `ℓ + 1 ≤ k`
which is a totally real embedding for the structure `J(x, ·)` at every boundary point `x` of `X`
in an open set `s`. A weak pseudoholomorphic map `u : X → M` up to the boundary on `s`
(`TauCeti.IsWeakPseudoholomorphicOnBordered J ν p u s`), which maps the boundary points of `s`
into `ι (N)`, lies in `W^{m,p}_loc` up to the boundary for every `m ≤ ℓ` and finite `p > 2`. For
`ℓ ≥ 2` this is the conclusion `W^{ℓ,p}` of McDuff–Salamon, Theorem B.4.1, with the
domain-dependent and inhomogeneous data of their Remark B.4.3. By Morrey's embedding up to the
boundary (`TauCeti.MemWkpLocMapOnBordered.contMDiffOn`) such a map is of class `C^(ℓ-1)` up to the
boundary, and smooth up to the boundary when `J`, `ν` and `ι` are smooth; these conclusions hold
for `p = ∞` as well, since a weak solution for `p` is one for every finite exponent in `(2, p]`.

The proof is local. Near an interior point of `X` the coordinate expression of `u` solves the
planar equation for the structure and the term read in charts, which are `C^ℓ`, and the interior
bootstrap `TauCeti.memWkpLoc_of_isWeakCauchyRiemannOn` gives `W^{ℓ+1,p}`. Near a boundary point
`x₀`, write `u x₀ = ι y₀`, and let `φ` be a bordered chart at `x₀` and `χ` a chart of `M` at
`ι y₀`. For the real points `r` near `φ x₀`, the structures `J(φ⁻¹ r, ·)` have adapted charts
`ψ r` at `ι y₀` (`TauCeti.IsTotallyRealEmbedding.exists_parametricAdaptedChart`): `C^ℓ` charts
into `F × F` flattening `ι (N)` onto the zero section, in which `J(φ⁻¹ r, ·)` is the standard
structure `(v, w) ↦ (-w, v)` along the zero section. Read in `χ`, they are the inverses of the
slices `e_r` of one `C^ℓ` partial homeomorphism `e` of `ℝ × (F × F)` preserving the parameter. The
change of coordinates `v ↦ e_{re z}⁻¹ v` depends on the domain point only through `re z`; it moves
the coordinate expression of `u` onto the zero section along the real axis, where it makes the
structure standard, and the planar boundary bootstrap in these coordinates
(`TauCeti.memWkpLoc_of_isWeakCauchyRiemannOn_halfPlane_slice`) gives `W^{ℓ,p}` up to the axis. The
loss of one derivative compared with the interior is the chart: the transported structure and term
are only `C^(ℓ-1)`.

## Main results

* `TauCeti.IsWeakPseudoholomorphicOnBordered.memWkpLocMapOnBordered_of_mapsTo`,
  `TauCeti.IsWeakPseudoholomorphicBordered.memWkpLocMapBordered_of_mapsBoundaryInto`:
  **regularity up to a totally real boundary**, `W^{m,p}_loc` up to the boundary for `m ≤ ℓ`.
* `TauCeti.IsWeakPseudoholomorphicOnBordered.contMDiffOn_of_mapsTo`,
  `TauCeti.IsWeakPseudoholomorphicBordered.contMDiff_of_mapsBoundaryInto`: `C^(ℓ-1)` up to the
  boundary.
* `TauCeti.IsWeakPseudoholomorphicOnBordered.contMDiffOn_infty_of_mapsTo`,
  `TauCeti.IsWeakPseudoholomorphicBordered.contMDiff_infty_of_mapsBoundaryInto`: smoothness up to
  the boundary for smooth data and a smooth totally real embedding.
* `TauCeti.IsPseudoholomorphicOn.contMDiffOn_of_mapsTo`,
  `TauCeti.IsPseudoholomorphic.contMDiff_of_mapsBoundaryInto`: a pseudoholomorphic map of class
  `C¹` for a smooth structure, sending the boundary into the image of a `C^k` totally real
  embedding with `ℓ + 1 ≤ k`, is `C^(ℓ-1)` up to the boundary; the `_infty` versions give
  smoothness up to the boundary for a smooth embedding. These are the weak statements read
  through the comparison `TauCeti.isWeakPseudoholomorphicOnBordered_iff_isPseudoholomorphicOn`.
* Check: the inclusion of the closed upper half-plane into `ℂ`, with boundary in the totally real
  line `ℝ`, satisfies the hypotheses for every `ℓ`, and the smooth case and the `C¹` criterion
  apply to it.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Appendix B.4 (Theorem B.4.1, Remark B.4.3 and Exercise B.4.10).
-/

public section

open Set Filter TopologicalSpace MeasureTheory
open scoped Manifold ContDiff Topology NNReal

noncomputable section

namespace TauCeti

open ClosedUpperHalfPlane

/-! ### Regularity up to the boundary -/

section Regularity

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ClosedUpperHalfPlane X]
  [HasGroupoid X borderedHolomorphicGroupoid]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {ℓ : ℕ∞} {k : ℕ∞ω} {J : ContMDiffAlmostComplexStructureFamily I M closedUpperHalfPlaneModel X ℓ}
  {ν : InhomogeneousTerm ((SmoothAlmostComplexStructure.ofBorderedHolomorphic X).toContMDiff ℓ) J}
  {ι : N → M} {p : ENNReal} {u : X → M} {s : Set X}

/-- **Regularity near an interior point.** For `2 < p < ∞` and `m ≤ ℓ`, near a point of `s` that
is not a boundary point of `X`, a weak pseudoholomorphic map for `C^ℓ` data `J` and `ν` is in
`W^{m+1,p}_loc`. -/
private theorem IsWeakPseudoholomorphicOnBordered.exists_memWkpLocMapOnBordered_of_not_mem
    (h : IsWeakPseudoholomorphicOnBordered J ν p u s) (hs : IsOpen s) (hp : 2 < p) (hp' : p ≠ ⊤)
    {m : ℕ} (hm : (m : ℕ∞) ≤ ℓ) {x₀ : X} (hx₀ : x₀ ∈ s)
    (hb : x₀ ∉ closedUpperHalfPlaneModel.boundary X) :
    ∃ t ∈ 𝓝[s] x₀, MemWkpLocMapOnBordered I p (m + 1) u t := by
  set φ := chartAt ClosedUpperHalfPlane x₀
  set χ := chartAt H (u x₀)
  have hφ : φ ∈ borderedHolomorphicGroupoid.maximalAtlas X :=
    StructureGroupoid.chart_mem_maximalAtlas _ x₀
  have hχ : χ ∈ IsManifold.maximalAtlas I ∞ M := IsManifold.chart_mem_maximalAtlas _
  set t := (s ∩ φ.source ∩ (closedUpperHalfPlaneModel.boundary X)ᶜ) ∩ u ⁻¹' χ.source
  have hts : t ⊆ s := fun x hx ↦ hx.1.1.1
  have hs' : s ∩ φ.source ∩ (closedUpperHalfPlaneModel.boundary X)ᶜ ⊆ s := fun x hx ↦ hx.1.1
  have ht : IsOpen t := (h.continuousOn.mono hs').isOpen_inter_preimage
    ((hs.inter φ.open_source).inter
      (closedUpperHalfPlaneModel.isClosed_boundary_of_finiteDimensional X).isOpen_compl)
    χ.open_source
  have hx₀t : x₀ ∈ t :=
    ⟨⟨⟨hx₀, mem_chart_source _ x₀⟩, mem_compl hb⟩, mem_preimage.2 (mem_chart_source H (u x₀))⟩
  refine ⟨t, mem_nhdsWithin_of_mem_nhds (ht.mem_nhds hx₀t), ?_⟩
  have htχ : MapsTo u t χ.source := fun x hx ↦ mem_preimage.1 hx.2
  -- The coordinate domain avoids the real axis, so it is open.
  set D := (φ.extend closedUpperHalfPlaneModel).target ∩
    (φ.extend closedUpperHalfPlaneModel).symm ⁻¹' t
  have hDo : IsOpen D :=
    φ.isOpen_extend_target_inter_preimage_of_subset_compl ht fun x hx ↦ hx.1.2
  have hw := (h.isWeakCauchyRiemannOn_chart hφ hχ).mono
    (inter_subset_inter_right _ (preimage_mono fun x hx ↦ ⟨hts hx, htχ hx⟩))
  rw [OpenPartialHomeomorph.coe_extendTrans_refl] at hw
  have hwt : ∀ z ∈ D, (extChartAt I (u x₀) ∘ u ∘ (φ.extend closedUpperHalfPlaneModel).symm) z ∈
      (extChartAt I (u x₀)).target := fun z hz ↦
    (extChartAt I (u x₀)).map_source (by rw [extChartAt_source]; exact htχ hz.2)
  have hm' : ((m : ℕ∞) : WithTop ℕ∞) ≤ ℓ := by exact_mod_cast hm
  have hDt : D ×ˢ (extChartAt I (u x₀)).target ⊆
      (extChartAt closedUpperHalfPlaneModel x₀).target ×ˢ (extChartAt I (u x₀)).target :=
    prod_mono (fun z hz ↦ hz.1) subset_rfl
  have hreg := memWkpLoc_of_isWeakCauchyRiemannOn (Ω := ⟨D, hDo⟩)
    (W := D ×ˢ (extChartAt I (u x₀)).target) hp hp' (hDo.prod (isOpen_extChartAt_target _))
    (((J.contDiffOn_chartField_comp_symm_chartAt x₀ (u x₀)).of_le hm').mono hDt)
    (((ν.contDiffOn_chartTermExtend_chartAt x₀ (u x₀)).of_le hm').mono hDt)
    (fun z hz ↦ ⟨hz, hwt z hz⟩)
    (ae_restrict_of_forall_mem hDo.measurableSet fun z hz ↦ by
      ext v
      exact J.chartField_comp_symm_chartAt_apply_apply x₀ (u x₀) z (hwt z hz) v)
    hw
  exact memWkpLocMapOnBordered_of_memWkpLoc_chart hp hp' ht hφ (fun x hx ↦ hx.1.1.2) hχ htχ
    (h.continuousOn.mono hts) hreg

/-- **Adapted charts along the axis of a bordered chart.** Let `x₀` be a boundary point of `X`,
with extended chart `φ`, and let `ι` be a `C^k` totally real embedding for `J(x₀, ·)`, with
`1 ≤ ℓ` and `ℓ + 1 ≤ k`. For the real points `r` of an open set `S'` containing the real part of
`φ x₀`, the structures `J(φ⁻¹ r, ·)` have adapted charts `ψ r` for `ι (N)`, whose sources contain
one open neighbourhood `O` of `ι y₀`. Read in the extended chart `χ` at `ι y₀`, their inverses are
the slices `e_r` of one `C^ℓ` partial homeomorphism `e` of `ℝ × (F × F)` with `C^ℓ` inverse which
preserves the parameter: `ψ r x = e_r⁻¹ (χ x)`. -/
private theorem exists_parametricAdaptedChart_extChartAt [IsManifold I' k N] (hℓ : 1 ≤ ℓ)
    (hk : (ℓ : ℕ∞ω) + 1 ≤ k) {x₀ : X} (hx₀ : x₀ ∈ closedUpperHalfPlaneModel.boundary X) (y₀ : N)
    (hι : IsTotallyRealEmbedding I' I k (J.freeze x₀).almostComplexStructureAt ι) :
    ∃ (S' : Set ℝ) (O : Set M) (e : OpenPartialHomeomorph (ℝ × (F × F)) (ℝ × E))
      (ψ : ℝ → OpenPartialHomeomorph M (F × F)),
      IsOpen S' ∧ (extChartAt closedUpperHalfPlaneModel x₀ x₀).re ∈ S' ∧ IsOpen O ∧ ι y₀ ∈ O ∧
      (∀ q ∈ e.source, (e q).1 = q.1) ∧ ContDiffOn ℝ ℓ e e.source ∧
      ContDiffOn ℝ ℓ e.symm e.target ∧
      ∀ r ∈ S', IsAdaptedChart (J.freeze ((extChartAt closedUpperHalfPlaneModel x₀).symm r))
          (range ι) (ψ r) ∧ O ⊆ (ψ r).source ∧ (∀ x ∈ O, (r, extChartAt I (ι y₀) x) ∈ e.target) ∧
        ∀ x, ψ r x = (e.symm (r, extChartAt I (ι y₀) x)).2 := by
  set φ := chartAt ClosedUpperHalfPlane x₀
  set φe := extChartAt closedUpperHalfPlaneModel x₀
  -- The structures at the real points of the chart, as a family over `ℝ`.
  set Jr : ℝ → ContMDiffAlmostComplexStructure I ℓ M := fun r ↦ J.freeze (φe.symm r)
  obtain ⟨Ω₁, hΩ₁, hD₁⟩ := φ.exists_isOpen_extend_target_inter_preimage isOpen_univ
  set S := {r : ℝ | (r : ℂ) ∈ Ω₁}
  have hD₁' : φe.target ∩ φe.symm ⁻¹' univ = Ω₁ ∩ {z | 0 ≤ z.im} := hD₁
  have hSt : ∀ r ∈ S, (r : ℂ) ∈ φe.target := fun r hr ↦ by
    have h' : (r : ℂ) ∈ Ω₁ ∩ {z | 0 ≤ z.im} := ⟨hr, by simp⟩
    rw [← hD₁'] at h'
    exact h'.1
  have hJr : ContDiffOn ℝ ℓ (fun q : ℝ × E ↦ (Jr q.1).inChart (ι y₀) q.2)
      (S ×ˢ (extChartAt I (ι y₀)).target) := by
    refine ((J.contDiffOn_inChart (x₀, ι y₀)).comp
      ((Complex.ofRealCLM.contDiff.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
      fun q hq ↦ ?_).congr fun q _ ↦ ?_
    · rw [extChartAt_prod_target]
      exact ⟨hSt q.1 hq.1, hq.2⟩
    · exact (J.inChart_mk (x₀, ι y₀) (q.1 : ℂ) q.2).symm
  -- The chart coordinate of the boundary point `x₀` is real.
  have hx₀φ : x₀ ∈ φe.source := mem_extChartAt_source x₀
  have hr₀ : (((φe x₀).re : ℝ) : ℂ) = φe x₀ := by
    refine Complex.ext (by simp) ?_
    have h' := (φ.isBoundaryPoint_extend_symm_iff (φe.map_source hx₀φ)).1
      (by rwa [show (φ.extend closedUpperHalfPlaneModel).symm (φe x₀) = x₀ from φe.left_inv hx₀φ])
    simpa using h'.symm
  have hr₀S : (φe x₀).re ∈ S := by
    have h' : φe x₀ ∈ φe.target ∩ φe.symm ⁻¹' univ := ⟨φe.map_source hx₀φ, mem_univ _⟩
    rw [hD₁', ← hr₀] at h'
    exact h'.1
  have hι' : IsTotallyRealEmbedding I' I k (Jr (φe x₀).re).almostComplexStructureAt ι := by
    simpa only [Jr, hr₀, φe.left_inv hx₀φ] using hι
  obtain ⟨S', O, e, ψ, hS', hr₀S', -, hO, hy₀O, he, -, hec, hesc, hψ⟩ :=
    hι'.exists_parametricAdaptedChart hℓ hk (hΩ₁.preimage Complex.continuous_ofReal) hr₀S hJr
  -- Regroup the source of `e` as `ℝ × (F × F)`.
  set A := (Homeomorph.prodAssoc ℝ F F).symm
  refine ⟨S', O, A.transOpenPartialHomeomorph e, ψ, hS', hr₀S', hO, hy₀O, fun q _ ↦ ?_,
    (hec.comp ((contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).prodMk
      (contDiff_snd.comp contDiff_snd)).contDiffOn fun q hq ↦ hq).congr fun q _ ↦ ?_,
    (((contDiff_fst.comp contDiff_fst).prodMk ((contDiff_snd.comp contDiff_fst).prodMk
      contDiff_snd)).comp_contDiffOn hesc).congr fun q _ ↦ ?_, fun r hr ↦ ?_⟩
  · simp [A, Homeomorph.prodAssoc, he, parametricAdaptedNormalExtension_apply]
  · simp [A, Homeomorph.prodAssoc]
  · simp [A, Homeomorph.prodAssoc]
  · obtain ⟨hψa, hOψ, hOe, hψe, -⟩ := hψ r hr
    exact ⟨hψa, hOψ, hOe, fun x ↦ by simp [A, Homeomorph.prodAssoc, hψe]⟩

omit [HasGroupoid X borderedHolomorphicGroupoid] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [TopologicalSpace N] in
/-- **The adapted charts straighten the structure read in a bordered chart.** Let `r` be a real
point of a bordered chart `φ`, `χ` the extended chart at `y`, and `e` a `C¹` partial homeomorphism
of `ℝ × (F × F)` with `C¹` inverse which preserves the parameter, whose slice `e_r` gives an
adapted chart `ψ' = e_r⁻¹ ∘ χ` for `ι (N)` and the structure `J(φ⁻¹ r, ·)`. At a point `x` of
`ι (N)` in the sources of `χ` and `ψ'`, the point `e_r⁻¹ (χ x)` lies on the zero section, and the
structure read in `φ` and `χ`, pulled back by `e_r`, is the standard structure `(v, w) ↦ (-w, v)`
there. -/
private theorem snd_eq_zero_and_pullbackEnd_eq_std (hℓ : 1 ≤ ℓ)
    {φ : OpenPartialHomeomorph X ClosedUpperHalfPlane} {r : ℝ}
    {ψ' : OpenPartialHomeomorph M (F × F)}
    (hψ' : IsAdaptedChart (J.freeze ((φ.extend closedUpperHalfPlaneModel).symm r)) (range ι) ψ')
    {y : M} {e : OpenPartialHomeomorph (ℝ × (F × F)) (ℝ × E)}
    (hfst : ∀ q ∈ e.source, (e q).1 = q.1) (he : ContDiffOn ℝ ℓ e e.source)
    (hes : ContDiffOn ℝ ℓ e.symm e.target)
    (hψe : ∀ x, ψ' x = (e.symm (r, extChartAt I y x)).2) {x : M} (hx : x ∈ (chartAt H y).source)
    (hxψ : x ∈ ψ'.source) (hxe : (r, extChartAt I y x) ∈ e.target) (hxι : x ∈ range ι) :
    (e.symm (r, extChartAt I y x)).2.2 = 0 ∧
      (e.slice hfst r).pullbackEnd ((J.chartField φ ((chartAt H y).extendTrans I
          (Homeomorph.refl E)) ∘ closedUpperHalfPlaneModel.symm) r)
          (e.symm (r, extChartAt I y x)).2 =
        (-ContinuousLinearMap.snd ℝ F F).prod (ContinuousLinearMap.fst ℝ F F) := by
  have hψ0 : (ψ' x).2 = 0 := (hψ'.isImage hxψ).2 hxι
  refine ⟨by rwa [hψe] at hψ0, ?_⟩
  set σ := e.slice hfst r
  set χ' := (chartAt H y).extendTrans I (Homeomorph.refl E)
  have hχ'c : ⇑χ' = extChartAt I y := (chartAt H y).coe_extendTrans_refl I
  have hχ's : ⇑χ'.symm = (extChartAt I y).symm := (chartAt H y).coe_extendTrans_refl_symm I
  have hχ't : χ'.target = (extChartAt I y).target := by
    rw [OpenPartialHomeomorph.extendTrans_target']
    rfl
  have hx' : x ∈ χ'.source := by rwa [OpenPartialHomeomorph.extendTrans_source]
  have hvt : extChartAt I y x ∈ χ'.target := hχ'c ▸ χ'.map_source hx'
  have hχ'v : χ'.symm (extChartAt I y x) = x := hχ'c ▸ χ'.left_inv hx'
  -- The slice `e_r` is a diffeomorphism near `e_r⁻¹ (χ x)`.
  have hvσ : extChartAt I y x ∈ σ.target := (e.mem_slice_target hfst r).2 hxe
  obtain ⟨hd, hds⟩ := σ.differentiableAt_and_differentiableAt_symm_of_contDiffOn
    (e.contDiffOn_slice he hfst r) (e.contDiffOn_slice_symm hes hfst r)
    (by exact_mod_cast (zero_lt_one.trans_le hℓ).ne') (σ.map_target hvσ)
  rw [σ.right_inv hvσ] at hds
  -- Near `χ x`, the transition `Θ' = ψ' ∘ χ⁻¹` is `e_r⁻¹`.
  set Θ' := χ'.symm.trans ψ'
  have hvΘ : extChartAt I y x ∈ Θ'.source := by
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
    exact ⟨hvt, by rwa [mem_preimage, hχ'v]⟩
  have hΘ'v : Θ' (extChartAt I y x) = ψ' x := by
    rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, hχ'v]
  have hΘt : Θ' (extChartAt I y x) ∈ ψ'.target := (Θ'.map_source hvΘ).1
  have hΘeq : Θ' =ᶠ[𝓝 (extChartAt I y x)] σ.symm :=
    Filter.eventually_of_mem (χ'.open_target.mem_nhds hvt) fun v hv ↦ by
      rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, hψe, hχ's,
        (extChartAt I y).right_inv (hχ't ▸ hv), OpenPartialHomeomorph.slice_symm_apply]
  have hχ'sm : ContMDiffOn I 𝓘(ℝ, E) ∞ χ' χ'.source :=
    (chartAt H y).contMDiffOn_extendTrans (IsManifold.chart_mem_maximalAtlas y)
      contDiff_id.contDiffOn
  have hint := (J.freeze ((φ.extend closedUpperHalfPlaneModel).symm r)
    ).chartPushforward_symm_trans_comp_fderiv hvΘ
      ((hχ'sm.mdifferentiableOn (by simp)).mdifferentiableAt
        (χ'.open_source.mem_nhds (χ'.map_target hvt)))
      (((hψ'.mdifferentiable hℓ).2).mdifferentiableAt (ψ'.open_target.mem_nhds hΘt))
      (hds.congr_of_eventuallyEq hΘeq)
  rw [hΘ'v, hψ'.chartPushforward_of_snd_eq_zero _ (hΘ'v ▸ hΘt) hψ0, hΘeq.fderiv_eq,
    OpenPartialHomeomorph.extend_coe_symm, Function.comp_apply] at hint
  refine ContinuousLinearMap.ext fun w ↦ ?_
  have hw := DFunLike.congr_fun hint (fderiv ℝ σ (σ.symm (extChartAt I y x)) w)
  simp only [ContinuousLinearMap.comp_apply] at hw
  have hid := σ.fderiv_symm_apply_fderiv_apply_of_mem_source (σ.map_target hvσ) hd
    (by rwa [σ.right_inv hvσ]) w
  rw [σ.right_inv hvσ] at hid
  rw [← e.slice_symm_apply hfst r, OpenPartialHomeomorph.pullbackEnd_apply,
    σ.right_inv hvσ, Function.comp_apply, ContMDiffAlmostComplexStructureFamily.chartField_apply,
    ← hw, hid]

/-- **Regularity near a boundary point.** For `2 < p < ∞` and `m + 1 ≤ ℓ`, near a boundary point
`x₀ ∈ s` of `X` such that `ι` is a `C^k` totally real embedding for the structure `J(x₀, ·)`, a
weak pseudoholomorphic map for `C^ℓ` data `J` and `ν`, mapping the boundary points of `s` into
`ι (N)`, is in `W^{m+1,p}_loc` up to the boundary. In a bordered chart at `x₀`, the adapted
charts `ψ r` for the structures `J(φ⁻¹ r, ·)` at the real points `r` give the change of
coordinates `(z, v) ↦ ψ (re z) (χ⁻¹ v)` depending on the domain point. -/
private theorem IsWeakPseudoholomorphicOnBordered.exists_memWkpLocMapOnBordered_of_mem_boundary
    [IsManifold I' k N] (h : IsWeakPseudoholomorphicOnBordered J ν p u s) (hs : IsOpen s)
    (hp : 2 < p) (hp' : p ≠ ⊤) (hk : (ℓ : ℕ∞ω) + 1 ≤ k)
    (hb : MapsTo u (s ∩ closedUpperHalfPlaneModel.boundary X) (range ι)) {m : ℕ}
    (hm : ((m + 1 : ℕ) : ℕ∞) ≤ ℓ) {x₀ : X} (hx₀ : x₀ ∈ s)
    (hx₀b : x₀ ∈ closedUpperHalfPlaneModel.boundary X)
    (hι : IsTotallyRealEmbedding I' I k (J.freeze x₀).almostComplexStructureAt ι) :
    ∃ t ∈ 𝓝[s] x₀, MemWkpLocMapOnBordered I p (m + 1) u t := by
  have hℓ : 1 ≤ ℓ := le_trans (by exact_mod_cast Nat.le_add_left 1 m) hm
  obtain ⟨y₀, hy₀⟩ := hb ⟨hx₀, hx₀b⟩
  set φ := chartAt ClosedUpperHalfPlane x₀
  set φe := extChartAt closedUpperHalfPlaneModel x₀
  set χe := extChartAt I (ι y₀)
  obtain ⟨S', O, e, ψ, hS', hr₀S', hO, hy₀O, hfst, hec, hesc, hψ⟩ :=
    exists_parametricAdaptedChart_extChartAt (J := J) hℓ hk hx₀b y₀ hι
  set t := (s ∩ (φe.source ∩ φe ⁻¹' {z | z.re ∈ S'})) ∩ u ⁻¹' (O ∩ (chartAt H (ι y₀)).source)
  have ht : IsOpen t := (h.continuousOn.mono fun x (hx : x ∈ s ∩ _) ↦ hx.1).isOpen_inter_preimage
    (hs.inter (isOpen_extChartAt_preimage' x₀ (hS'.preimage Complex.continuous_re)))
    (hO.inter (chartAt H (ι y₀)).open_source)
  refine ⟨t, mem_nhdsWithin_of_mem_nhds (ht.mem_nhds ⟨⟨hx₀, mem_extChartAt_source x₀, hr₀S'⟩, by
    rw [mem_preimage, ← hy₀]; exact ⟨hy₀O, mem_chart_source _ _⟩⟩), ?_⟩
  obtain ⟨Ω, hΩ, hD⟩ := φ.exists_isOpen_extend_target_inter_preimage ht
  have hw := (h.isWeakCauchyRiemannOn_chart (StructureGroupoid.chart_mem_maximalAtlas _ x₀)
    (IsManifold.chart_mem_maximalAtlas (ι y₀))).mono
      (inter_subset_inter_right _ (preimage_mono fun x (hx : x ∈ t) ↦ ⟨hx.1.1, hx.2.2⟩))
  rw [OpenPartialHomeomorph.coe_extendTrans_refl, hD] at hw
  refine memWkpLocMapOnBordered_of_memWkpLoc_chart hp hp' ht
    (StructureGroupoid.chart_mem_maximalAtlas _ x₀)
    (fun x hx ↦ by rw [← extChartAt_source closedUpperHalfPlaneModel]; exact hx.1.2.1)
    (IsManifold.chart_mem_maximalAtlas (ι y₀)) (fun x hx ↦ hx.2.2)
    (h.continuousOn.mono fun x hx ↦ hx.1.1) ?_
  rw [hD]
  have hmem : ∀ z ∈ Ω ∩ {z | 0 ≤ z.im}, z ∈ φe.target ∧ φe.symm z ∈ t := fun z hz ↦
    (Set.ext_iff.1 hD z).2 hz
  have hwt : ∀ z ∈ Ω ∩ {z | 0 ≤ z.im}, (χe ∘ u ∘ φe.symm) z ∈ χe.target := fun z hz ↦
    χe.map_source (by rw [extChartAt_source]; exact (hmem z hz).2.2.2)
  have hre : ∀ z ∈ Ω ∩ {z | 0 ≤ z.im}, z.re ∈ S' := fun z hz ↦ by
    simpa [φe.right_inv (hmem z hz).1] using (hmem z hz).2.1.2.2
  have hm1 : ((m : WithTop ℕ∞) + 1) ≤ ℓ := by exact_mod_cast hm
  have hm' : (m : WithTop ℕ∞) ≤ ℓ := le_trans (by exact_mod_cast Nat.le_succ m) hm1
  have hsub : (Ω ×ˢ χe.target) ∩ {q : ℂ × E | 0 ≤ q.1.im} ⊆ φe.target ×ˢ χe.target :=
    fun q hq ↦ ⟨(hmem q.1 ⟨hq.1.1, hq.2⟩).1, hq.1.2⟩
  refine memWkpLoc_of_isWeakCauchyRiemannOn_halfPlane_slice (Ω := ⟨Ω, hΩ⟩) hp hp'
    (hΩ.prod (isOpen_extChartAt_target _))
    (((J.contDiffOn_chartField_comp_symm_chartAt x₀ (ι y₀)).of_le hm').mono hsub)
    (((ν.contDiffOn_chartTermExtend_chartAt x₀ (ι y₀)).of_le hm').mono hsub)
    (fun z hz ↦ ⟨hz.1, hwt z hz⟩) (ae_restrict_of_forall_mem (hΩ.measurableSet.inter
      (measurableSet_le measurable_const Complex.measurable_im)) fun z hz ↦ by
        ext v; exact J.chartField_comp_symm_chartAt_apply_apply x₀ _ z (hwt z hz) v)
    hfst (hec.of_le hm1) (hesc.of_le hm1)
    (fun z hz ↦ (hψ z.re (hre z hz)).2.2.1 _ (hmem z hz).2.2.1) (fun r hr ↦ ?_) (fun r hr ↦ ?_) hw
  all_goals
    have hz : (r : ℂ) ∈ Ω ∩ {z | 0 ≤ z.im} := ⟨hr, by simp⟩
    obtain ⟨hψa, hOψ, hOe, hψe⟩ := hψ r (by simpa using hre _ hz)
    have h' := snd_eq_zero_and_pullbackEnd_eq_std hℓ hψa hfst hec hesc hψe (hmem _ hz).2.2.2
      (hOψ (hmem _ hz).2.2.1) (hOe _ (hmem _ hz).2.2.1) (hb ⟨(hmem _ hz).2.1.1,
        (φ.isBoundaryPoint_extend_symm_iff (hmem _ hz).1).2 (Complex.ofReal_im r)⟩)
  exacts [h'.1, h'.2]

/-- **Regularity up to a totally real boundary** (McDuff–Salamon, Theorem B.4.1 and
Remark B.4.3). Let `2 < p < ∞`, let `J` be a domain-dependent almost complex structure on `M` and
`ν` an inhomogeneous term, both of class `C^ℓ`, and let `ι : N → M` be a `C^k` map with
`ℓ + 1 ≤ k` which is a totally real embedding for `J(x, ·)` at every boundary point `x` of `X` in
`s`. A weak pseudoholomorphic map up to the boundary on an open set `s`, for `J` and `ν`, which
maps the boundary points of `X` in `s` into `ι (N)`, lies in `W^{m,p}_loc` up to the boundary on
`s` for every `m ≤ ℓ`. -/
theorem IsWeakPseudoholomorphicOnBordered.memWkpLocMapOnBordered_of_mapsTo [IsManifold I' k N]
    (h : IsWeakPseudoholomorphicOnBordered J ν p u s) (hs : IsOpen s) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hι : ∀ x ∈ s ∩ closedUpperHalfPlaneModel.boundary X,
      IsTotallyRealEmbedding I' I k (J.freeze x).almostComplexStructureAt ι)
    (hk : (ℓ : ℕ∞ω) + 1 ≤ k) (hb : MapsTo u (s ∩ closedUpperHalfPlaneModel.boundary X) (range ι))
    {m : ℕ} (hm : (m : ℕ∞) ≤ ℓ) : MemWkpLocMapOnBordered I p m u s := by
  rcases Nat.lt_or_ge m 2 with hm2 | hm2
  · exact h.memWkpLocMapOnBordered.of_le (by omega)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ m by omega)
  refine memWkpLocMapOnGroupoid_iff_locally.2 fun x₀ hx₀ ↦ ?_
  by_cases hx₀b : x₀ ∈ closedUpperHalfPlaneModel.boundary X
  · exact h.exists_memWkpLocMapOnBordered_of_mem_boundary hs hp hp' hk hb hm hx₀ hx₀b
      (hι x₀ ⟨hx₀, hx₀b⟩)
  · exact h.exists_memWkpLocMapOnBordered_of_not_mem hs hp hp'
      (le_trans (by exact_mod_cast Nat.le_succ m) hm) hx₀ hx₀b

/-- **Regularity up to a totally real boundary on the whole surface** (McDuff–Salamon,
Theorem B.4.1 and Remark B.4.3). For `2 < p < ∞`, a weak pseudoholomorphic map up to the boundary
for a `C^ℓ` domain-dependent almost complex structure `J` and a `C^ℓ` inhomogeneous term,
mapping the boundary of `X` into the image of a `C^k` map `ι` with `ℓ + 1 ≤ k` which is a totally
real embedding for `J(x, ·)` at every boundary point `x`, lies in `W^{m,p}_loc` up to the
boundary for every `m ≤ ℓ`. -/
theorem IsWeakPseudoholomorphicBordered.memWkpLocMapBordered_of_mapsBoundaryInto
    [IsManifold I' k N] (h : IsWeakPseudoholomorphicBordered J ν p u) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hι : ∀ x ∈ closedUpperHalfPlaneModel.boundary X,
      IsTotallyRealEmbedding I' I k (J.freeze x).almostComplexStructureAt ι)
    (hk : (ℓ : ℕ∞ω) + 1 ≤ k) (hb : MapsBoundaryInto closedUpperHalfPlaneModel u ι) {m : ℕ}
    (hm : (m : ℕ∞) ≤ ℓ) : MemWkpLocMapBordered I p m u :=
  memWkpLocMapOnGroupoid_univ.1
    ((isWeakPseudoholomorphicOnBordered_univ.2 h).memWkpLocMapOnBordered_of_mapsTo isOpen_univ hp
      hp' (fun x hx ↦ hι x hx.2) hk (hb.mapsTo.mono_left inter_subset_right) hm)

/-- **`C^(ℓ-1)` up to a totally real boundary** (McDuff–Salamon, Theorem B.4.1 and
Remark B.4.3). Let `2 < p`, possibly `p = ∞`, let `J` be a domain-dependent almost complex
structure on `M` and `ν` an inhomogeneous term, both of class `C^ℓ`, and let `ι : N → M` be a
`C^k` map with `ℓ + 1 ≤ k` which is a totally real embedding for `J(x, ·)` at every boundary point
`x` of `X` in `s`. A weak pseudoholomorphic map up to the boundary on an open set `s`, for `J`
and `ν`, which maps the boundary points of `X` in `s` into `ι (N)`, is of class `C^(ℓ-1)` on `s`
up to the boundary; for `ℓ = ∞` it is smooth there. For a finite exponent `q ∈ (2, p]` it is
`W^{m+1,q}_loc` up to the boundary for `m + 1 ≤ ℓ`, hence `Cᵐ` by Morrey's embedding up to the
boundary (`TauCeti.MemWkpLocMapOnBordered.contMDiffOn`). -/
theorem IsWeakPseudoholomorphicOnBordered.contMDiffOn_of_mapsTo [IsManifold I' k N]
    (h : IsWeakPseudoholomorphicOnBordered J ν p u s) (hs : IsOpen s) (hp : 2 < p)
    (hι : ∀ x ∈ s ∩ closedUpperHalfPlaneModel.boundary X,
      IsTotallyRealEmbedding I' I k (J.freeze x).almostComplexStructureAt ι)
    (hk : (ℓ : ℕ∞ω) + 1 ≤ k)
    (hb : MapsTo u (s ∩ closedUpperHalfPlaneModel.boundary X) (range ι)) :
    ContMDiffOn closedUpperHalfPlaneModel I (ℓ - 1 : ℕ∞) u s := by
  -- A weak solution for `p` is one for the finite exponent `min p 3 > 2`.
  have hq : 2 < min p 3 := lt_min hp (by norm_num)
  have hq' : min p 3 ≠ ⊤ := ne_top_of_le_ne_top (by norm_num) (min_le_right p 3)
  replace h := h.mono_exponent (min_le_left p 3)
  have hm : ∀ m : ℕ, (m : ℕ∞) ≤ ℓ - 1 → ContMDiffOn closedUpperHalfPlaneModel I m u s := by
    rintro (_ | m) hm
    · exact contMDiffOn_zero_iff.2 h.continuousOn
    -- From `1 ≤ m + 1 ≤ ℓ - 1` we get `1 ≤ ℓ`, so `m + 2 ≤ ℓ`.
    have hℓ : (1 : ℕ∞) ≤ ℓ := le_trans (by exact_mod_cast Nat.le_add_left 1 m)
      (hm.trans tsub_le_self)
    refine (h.memWkpLocMapOnBordered_of_mapsTo hs hq hq' hι hk hb (m := m + 1 + 1) ?_).contMDiffOn
      hq hs
    exact_mod_cast add_le_of_le_tsub_right_of_le hℓ hm
  by_cases htop : ℓ - 1 = ⊤
  · rw [htop]
    exact contMDiffOn_infty.2 fun m ↦ hm m (htop ▸ le_top)
  · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 htop
    rw [← hn]
    exact hm n hn.le

/-- **`C^(ℓ-1)` up to a totally real boundary on the whole surface** (McDuff–Salamon,
Theorem B.4.1 and Remark B.4.3). For `2 < p`, possibly `p = ∞`, a weak pseudoholomorphic map up
to the boundary for a `C^ℓ` domain-dependent almost complex structure `J` and a `C^ℓ`
inhomogeneous term, mapping the boundary of `X` into the image of a `C^k` map `ι` with
`ℓ + 1 ≤ k` which is a totally real embedding for `J(x, ·)` at every boundary point `x`, is of
class `C^(ℓ-1)` up to the boundary; for `ℓ = ∞` it is smooth. -/
theorem IsWeakPseudoholomorphicBordered.contMDiff_of_mapsBoundaryInto [IsManifold I' k N]
    (h : IsWeakPseudoholomorphicBordered J ν p u) (hp : 2 < p)
    (hι : ∀ x ∈ closedUpperHalfPlaneModel.boundary X,
      IsTotallyRealEmbedding I' I k (J.freeze x).almostComplexStructureAt ι)
    (hk : (ℓ : ℕ∞ω) + 1 ≤ k) (hb : MapsBoundaryInto closedUpperHalfPlaneModel u ι) :
    ContMDiff closedUpperHalfPlaneModel I (ℓ - 1 : ℕ∞) u :=
  contMDiffOn_univ.1
    ((isWeakPseudoholomorphicOnBordered_univ.2 h).contMDiffOn_of_mapsTo isOpen_univ hp
      (fun x hx ↦ hι x hx.2) hk (hb.mapsTo.mono_left inter_subset_right))

/-- **Smoothness up to a totally real boundary** (McDuff–Salamon, Theorem B.4.1 and
Remark B.4.3, smooth case). For `2 < p`, possibly `p = ∞`, a weak pseudoholomorphic map up to the
boundary on an open set `s`, for a smooth domain-dependent almost complex structure `J` and a
smooth inhomogeneous term, mapping the boundary points of `X` in `s` into the image of a `C^k`
map `ι` with `k ≥ ∞` which is a totally real embedding for `J(x, ·)` at every boundary point `x`
of `X` in `s`, is smooth on `s` up to the boundary. -/
theorem IsWeakPseudoholomorphicOnBordered.contMDiffOn_infty_of_mapsTo [IsManifold I' k N]
    {J : ContMDiffAlmostComplexStructureFamily I M closedUpperHalfPlaneModel X ⊤}
    {ν : InhomogeneousTerm ((SmoothAlmostComplexStructure.ofBorderedHolomorphic X).toContMDiff ⊤)
      J}
    (h : IsWeakPseudoholomorphicOnBordered J ν p u s) (hs : IsOpen s) (hp : 2 < p)
    (hι : ∀ x ∈ s ∩ closedUpperHalfPlaneModel.boundary X,
      IsTotallyRealEmbedding I' I k (J.freeze x).almostComplexStructureAt ι) (hk : ∞ ≤ k)
    (hb : MapsTo u (s ∩ closedUpperHalfPlaneModel.boundary X) (range ι)) :
    ContMDiffOn closedUpperHalfPlaneModel I ∞ u s := by
  simpa using h.contMDiffOn_of_mapsTo hs hp hι (by simpa using hk) hb

/-- **Smoothness up to a totally real boundary on the whole surface** (McDuff–Salamon,
Theorem B.4.1 and Remark B.4.3, smooth case). For `2 < p`, possibly `p = ∞`, a weak
pseudoholomorphic map up to the boundary for a smooth domain-dependent almost complex structure
`J` and a smooth inhomogeneous term, mapping the boundary of `X` into the image of a `C^k` map `ι`
with `k ≥ ∞` which is a totally real embedding for `J(x, ·)` at every boundary point `x`, is
smooth up to the boundary. -/
theorem IsWeakPseudoholomorphicBordered.contMDiff_infty_of_mapsBoundaryInto [IsManifold I' k N]
    {J : ContMDiffAlmostComplexStructureFamily I M closedUpperHalfPlaneModel X ⊤}
    {ν : InhomogeneousTerm ((SmoothAlmostComplexStructure.ofBorderedHolomorphic X).toContMDiff ⊤)
      J}
    (h : IsWeakPseudoholomorphicBordered J ν p u) (hp : 2 < p)
    (hι : ∀ x ∈ closedUpperHalfPlaneModel.boundary X,
      IsTotallyRealEmbedding I' I k (J.freeze x).almostComplexStructureAt ι)
    (hk : ∞ ≤ k) (hb : MapsBoundaryInto closedUpperHalfPlaneModel u ι) :
    ContMDiff closedUpperHalfPlaneModel I ∞ u := by
  simpa using h.contMDiff_of_mapsBoundaryInto hp hι (by simpa using hk) hb

/-- **`C¹` pseudoholomorphic maps are `C^(ℓ-1)` up to a totally real boundary** (McDuff–Salamon,
Theorem B.4.1 and Remark B.4.3). Let `J` be a smooth almost complex structure on `M` and
`ι : N → M` a `C^k` totally real embedding for `J` with `ℓ + 1 ≤ k`. A map `u` of class `C¹` on an
open set `s` of a Riemann surface with boundary `X`, pseudoholomorphic on `s` for the structure of
`X` and `J`, which maps the boundary points of `X` in `s` into `ι (N)`, is of class `C^(ℓ-1)` on
`s` up to the boundary. -/
theorem IsPseudoholomorphicOn.contMDiffOn_of_mapsTo [IsManifold I' k N]
    {J : SmoothAlmostComplexStructure I M}
    (h : IsPseudoholomorphicOn (SmoothAlmostComplexStructure.ofBorderedHolomorphic X) J u s)
    (hs : IsOpen s) (hu : ContMDiffOn closedUpperHalfPlaneModel I 1 u s)
    (hι : IsTotallyRealEmbedding I' I k J.almostComplexStructureAt ι) (hk : (ℓ : ℕ∞ω) + 1 ≤ k)
    (hb : MapsTo u (s ∩ closedUpperHalfPlaneModel.boundary X) (range ι)) :
    ContMDiffOn closedUpperHalfPlaneModel I (ℓ - 1 : ℕ∞) u s :=
  ((isWeakPseudoholomorphicOnBordered_iff_isPseudoholomorphicOn (ℓ := ℓ) (p := 3) J hs hu).2
    h).contMDiffOn_of_mapsTo hs (by norm_num) (fun _ _ ↦ by
      rwa [ContMDiffAlmostComplexStructureFamily.freeze_const,
        SmoothAlmostComplexStructure.toContMDiff_almostComplexStructureAt]) hk hb

/-- **`C¹` pseudoholomorphic maps are `C^(ℓ-1)` up to a totally real boundary, on the whole
surface** (McDuff–Salamon, Theorem B.4.1 and Remark B.4.3). A map of class `C¹` from a Riemann
surface with boundary `X`, pseudoholomorphic for the structure of `X` and a smooth almost complex
structure `J` on `M`, which maps the boundary of `X` into the image of a `C^k` totally real
embedding for `J` with `ℓ + 1 ≤ k`, is of class `C^(ℓ-1)` up to the boundary. -/
theorem IsPseudoholomorphic.contMDiff_of_mapsBoundaryInto [IsManifold I' k N]
    {J : SmoothAlmostComplexStructure I M}
    (h : IsPseudoholomorphic (SmoothAlmostComplexStructure.ofBorderedHolomorphic X) J u)
    (hu : ContMDiff closedUpperHalfPlaneModel I 1 u)
    (hι : IsTotallyRealEmbedding I' I k J.almostComplexStructureAt ι) (hk : (ℓ : ℕ∞ω) + 1 ≤ k)
    (hb : MapsBoundaryInto closedUpperHalfPlaneModel u ι) :
    ContMDiff closedUpperHalfPlaneModel I (ℓ - 1 : ℕ∞) u :=
  contMDiffOn_univ.1 ((isPseudoholomorphicOn_univ.2 h).contMDiffOn_of_mapsTo isOpen_univ
    hu.contMDiffOn hι hk (hb.mapsTo.mono_left inter_subset_right))

/-- **`C¹` pseudoholomorphic maps are smooth up to a totally real boundary** (McDuff–Salamon,
Theorem B.4.1 and Remark B.4.3, smooth case). A map of class `C¹` on an open set `s` of a Riemann
surface with boundary `X`, pseudoholomorphic on `s` for the structure of `X` and a smooth almost
complex structure `J` on `M`, which maps the boundary points of `X` in `s` into the image of a
`C^k` totally real embedding for `J` with `k ≥ ∞`, is smooth on `s` up to the boundary. -/
theorem IsPseudoholomorphicOn.contMDiffOn_infty_of_mapsTo [IsManifold I' k N]
    {J : SmoothAlmostComplexStructure I M}
    (h : IsPseudoholomorphicOn (SmoothAlmostComplexStructure.ofBorderedHolomorphic X) J u s)
    (hs : IsOpen s) (hu : ContMDiffOn closedUpperHalfPlaneModel I 1 u s)
    (hι : IsTotallyRealEmbedding I' I k J.almostComplexStructureAt ι) (hk : ∞ ≤ k)
    (hb : MapsTo u (s ∩ closedUpperHalfPlaneModel.boundary X) (range ι)) :
    ContMDiffOn closedUpperHalfPlaneModel I ∞ u s := by
  simpa using h.contMDiffOn_of_mapsTo (ℓ := ⊤) hs hu hι (by simpa using hk) hb

/-- **`C¹` pseudoholomorphic maps are smooth up to a totally real boundary, on the whole
surface** (McDuff–Salamon, Theorem B.4.1 and Remark B.4.3, smooth case). A map of class `C¹` from
a Riemann surface with boundary `X`, pseudoholomorphic for the structure of `X` and a smooth
almost complex structure `J` on `M`, which maps the boundary of `X` into the image of a `C^k`
totally real embedding for `J` with `k ≥ ∞`, is smooth up to the boundary. -/
theorem IsPseudoholomorphic.contMDiff_infty_of_mapsBoundaryInto [IsManifold I' k N]
    {J : SmoothAlmostComplexStructure I M}
    (h : IsPseudoholomorphic (SmoothAlmostComplexStructure.ofBorderedHolomorphic X) J u)
    (hu : ContMDiff closedUpperHalfPlaneModel I 1 u)
    (hι : IsTotallyRealEmbedding I' I k J.almostComplexStructureAt ι) (hk : ∞ ≤ k)
    (hb : MapsBoundaryInto closedUpperHalfPlaneModel u ι) :
    ContMDiff closedUpperHalfPlaneModel I ∞ u := by
  simpa using h.contMDiff_of_mapsBoundaryInto (ℓ := ⊤) hu hι (by simpa using hk) hb

end Regularity

/-! ### Checks -/

/-- The inclusion of the closed upper half-plane into `ℂ` is weakly pseudoholomorphic up to the
boundary for the complex structure of `ℂ`, and maps the boundary into the real line, which is
totally real for it; so it lies in `W^{k,3}_loc` up to the boundary for every `k`, and is smooth
up to the boundary. Being `C¹` and pseudoholomorphic, it is also smooth by the `C¹` criterion. -/
example : (∀ k : ℕ, MemWkpLocMapBordered 𝓘(ℝ, ℂ) 3 k ((↑) : ClosedUpperHalfPlane → ℂ)) ∧
    ContMDiff closedUpperHalfPlaneModel 𝓘(ℝ, ℂ) ∞ ((↑) : ClosedUpperHalfPlane → ℂ) ∧
    ContMDiff closedUpperHalfPlaneModel 𝓘(ℝ, ℂ) ∞ ((↑) : ClosedUpperHalfPlane → ℂ) := by
  have hι : IsTotallyRealEmbedding 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ⊤
      ((SmoothAlmostComplexStructure.ofComplexManifold ℂ ℂ).toContMDiff ⊤).almostComplexStructureAt
      ((↑) : ℝ → ℂ) := by
    refine (isTotallyRealEmbedding_congr fun x ↦ ?_).1 (isTotallyRealEmbedding_ofRealCLM ⊤)
    ext (v : ℂ)
    simp only [ContMDiffAlmostComplexStructure.almostComplexStructureAt_toLinearMap,
      AlmostComplexStructure.constSmooth_almostComplexStructureAt,
      SmoothAlmostComplexStructure.toContMDiff_toEndomorphism_apply]
    exact (AlmostComplexStructure.ofComplexModule_apply v).trans
      (SmoothAlmostComplexStructure.ofComplexManifold_apply (M := ℂ) (x : ℂ) v).symm
  have h := isWeakPseudoholomorphicBordered_coe (ℓ := ⊤) (p := 3)
  have hι' : ∀ x ∈ closedUpperHalfPlaneModel.boundary ClosedUpperHalfPlane,
      IsTotallyRealEmbedding 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ⊤
        ((ContMDiffAlmostComplexStructureFamily.const (IP := closedUpperHalfPlaneModel)
          ((SmoothAlmostComplexStructure.ofComplexManifold ℂ ℂ).toContMDiff ⊤)).freeze
          x).almostComplexStructureAt ((↑) : ℝ → ℂ) := fun _ _ ↦ by
    rwa [ContMDiffAlmostComplexStructureFamily.freeze_const]
  exact ⟨fun k ↦ h.memWkpLocMapBordered_of_mapsBoundaryInto (by norm_num) (by norm_num) hι' le_top
    mapsBoundaryInto_coe_ofReal le_top, h.contMDiff_infty_of_mapsBoundaryInto (by norm_num) hι'
      le_top mapsBoundaryInto_coe_ofReal,
    IsPseudoholomorphic.contMDiff_infty_of_mapsBoundaryInto
      SmoothAlmostComplexStructure.isPseudoholomorphic_coe_ofBorderedHolomorphic
        ClosedUpperHalfPlane.contMDiff_coe
        (by rwa [SmoothAlmostComplexStructure.toContMDiff_almostComplexStructureAt] at hι) le_top
        mapsBoundaryInto_coe_ofReal⟩

end TauCeti
