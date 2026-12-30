/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Interior
public import TauCeti.Geometry.Manifold.Immersion.Differential
public import TauCeti.Geometry.Manifold.IsManifold.Interior.Chart
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import TauCeti.Geometry.Manifold.ContMDiff.Groupoid
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart

/-!
# Immersions at interior points of manifolds with boundary

`ContMDiffOn.isImmersionAt_of_hasLeftInverse_mfderiv` turns a split differential into the
immersion normal form for maps between *boundaryless* manifolds. This file proves the same
criterion for manifolds modelled on arbitrary models with corners, at a point `x` which is an
interior point of the source and whose image `f x` is an interior point of the target.

The immersion normal form of a map `f` asks for charts of the maximal atlases in which `f` reads
as `u ↦ L (u, 0)` for a continuous linear equivalence `L`. Read in the preferred extended charts,
`f` becomes a map `g` between open subsets of the model vector spaces, and the boundaryless
criterion gives `g` a normal form in charts of these vector spaces. Those charts need not take
values in the ranges of the models, so they cannot directly be pulled back to charts of the
manifolds. They are first recentred: an affine change of the source chart moves the point to a
prescribed nonzero point `a`, and an affine change of the target chart, whose linear part is a
continuous linear automorphism carrying `L (a, 0)` to a nonzero point `b` of a prescribed open set,
keeps the normal form linear. Choosing `a` and `b` in the interiors of the ranges of the models, and
shrinking the charts there, the charts become charts of the manifolds through the inverse of
`ModelWithCorners.interiorChart`
(`OpenPartialHomeomorph.trans_interiorChart_symm_mem_maximalAtlas`).

The hypothesis that the source model space is nontrivial cannot be dropped: a map from a point
to an interior point of a half-space has no normal form in this sense, since the normal form
sends the image point to `L (0, 0) = 0`, a boundary point of the half-space.

## Main results

* `Manifold.IsImmersionAtOfComplement.exists_codChart_of_translate_domChart`: for a map with a
  normal form into a manifold modelled on a vector space, and a translate of its source chart which
  does not send the point to `0`, some target chart of the maximal atlas gives a linear normal form
  with values in a given nonempty open set.
* `Manifold.IsImmersionAtOfComplement.of_writtenInExtChartAt_of_isInteriorPoint`: a normal form
  of `f` read in the preferred extended charts is a normal form of `f`, with the same complement,
  at an interior point mapped to an interior point.
* `ContMDiffOn.isImmersionAt_of_hasLeftInverse_mfderiv_of_isInteriorPoint`: a `C^n` map, `1 ≤ n`,
  whose manifold derivative at an interior point has a continuous linear left inverse is an
  immersion there, provided the image point is interior.
* `ContMDiffOn.isImmersionAt_of_injective_mfderiv_of_isInteriorPoint`: the same with an injective
  manifold derivative, for a finite-dimensional target model.
* `Manifold.IsImmersion.comp_subtypeVal_interior`: an immersion of a manifold with boundary or
  corners restricts to an immersion of its interior, with its charts in the model vector space.

## References

* M. Hirsch, *Differential Topology*, Springer GTM 33 (1976), Chapter 1, §3 (the local immersion
  theorem) and §4 (manifolds with boundary).
-/

public section

noncomputable section

open Set Function Topology Manifold
open scoped ContDiff Manifold

namespace Manifold.IsImmersionAtOfComplement

section Recentring

variable {𝕜 : Type*} [RCLike 𝕜]
  {E E' F : Type*}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {n : ℕ∞ω}

/-- **Recentring an immersion normal form.** Let `g : M → P` have an immersion normal form at `x`,
where `P` is modelled on a vector space, and let `σ` be a translate of its source chart which does
not send `x` to `0`. Then for every nonempty open set `V` of the model space of `P` there is a chart
`ρ` of the maximal atlas of `P` such that near `x`, in the charts `σ` and `ρ`, the map `g` reads as
`u ↦ L (u, 0)` for a continuous linear equivalence `L`, with values in `V`. -/
theorem exists_codChart_of_translate_domChart {H M P : Type*} [TopologicalSpace H]
    {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace P]
    [ChartedSpace E' P] {g : M → P} {x : M}
    (h : IsImmersionAtOfComplement F I 𝓘(𝕜, E') n g x) {σ : OpenPartialHomeomorph M H} {w : E}
    (hσs : σ.source = h.domChart.source) (hσ : ∀ y ∈ σ.source, I (σ y) = I (h.domChart y) + w)
    (hx : I (σ x) ≠ 0) {V : Set E'} (hV : IsOpen V) (hVne : V.Nonempty) :
    ∃ ρ ∈ IsManifold.maximalAtlas 𝓘(𝕜, E') n P, ∃ (L : (E × F) ≃L[𝕜] E') (O : Set M),
      IsOpen O ∧ x ∈ O ∧ O ⊆ σ.source ∧
      ∀ y ∈ O, g y ∈ ρ.source ∧ ρ (g y) = L (I (σ y), 0) ∧ L (I (σ y), 0) ∈ V := by
  have hLx : h.equiv (I (σ x), 0) ≠ 0 := by simpa using hx
  -- The linear part of the new target chart carries the value at `x` to a nonzero point of `V`.
  have : Nontrivial E' := ⟨_, _, hLx⟩
  obtain ⟨b₀, hb₀⟩ := hVne
  have := Module.punctured_nhds_neBot 𝕜 E' b₀
  obtain ⟨b, hb, hb0⟩ := (infinite_of_mem_nhds b₀ (hV.mem_nhds hb₀)).nontrivial.exists_ne 0
  obtain ⟨A, hA⟩ := SeparatingDual.exists_continuousLinearEquiv_apply_eq (R := 𝕜) hLx hb0
  -- By linearity, translating both charts preserves the normal form of `g`.
  have hW {y : M} (hy : y ∈ σ.source) :
      h.codChart (g y) + h.equiv (w, 0) = h.equiv (I (σ y), 0) := by
    have hy' : y ∈ (h.domChart.extend I).source := by
      rwa [OpenPartialHomeomorph.extend_source, ← hσs]
    have hW := h.writtenInCharts ((h.domChart.extend I).map_source hy')
    rw [comp_apply, comp_apply, (h.domChart.extend I).left_inv hy'] at hW
    rw [hσ y hy, ← add_zero (0 : F), ← Prod.mk_add_mk, map_add, add_zero]
    exact congrArg (· + h.equiv (w, 0)) hW
  let T : E' ≃ₜ E' := (Homeomorph.addRight (h.equiv (w, 0))).trans A.toHomeomorph
  have hT : T.toOpenPartialHomeomorph ∈ contDiffGroupoid n 𝓘(𝕜, E') :=
    TauCeti.mem_contDiffGroupoid_iff_contDiffOn.2
      ⟨(A.contDiff.comp (contDiff_id.add contDiff_const)).contDiffOn,
        (A.symm.contDiff.add contDiff_const).contDiffOn⟩
  refine ⟨h.codChart.trans T.toOpenPartialHomeomorph, mem_maximalAtlas_iff.2 fun c hc ↦ ?_,
    h.equiv.trans A, σ.source ∩ σ ⁻¹' ((fun z ↦ A (h.equiv (I z, 0))) ⁻¹' V),
    σ.isOpen_inter_preimage (hV.preimage (by fun_prop)),
    ⟨hσs ▸ h.mem_domChart_source, by rw [mem_preimage, mem_preimage, hA]; exact hb⟩,
    inter_subset_left, fun y hy ↦
    ⟨by simpa using h.source_subset_preimage_source (hσs ▸ hy.1), by simp [T, hW hy.1], hy.2⟩⟩
  -- Compatibility with the atlas is checked in the groupoid, so `P` need not be a `C^n` manifold.
  have hc' := mem_maximalAtlas_iff.1 h.codChart_mem_maximalAtlas c hc
  rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.trans_assoc,
    ← OpenPartialHomeomorph.trans_assoc c.symm]
  exact ⟨(contDiffGroupoid n 𝓘(𝕜, E')).trans ((contDiffGroupoid n 𝓘(𝕜, E')).symm hT) hc'.1,
    (contDiffGroupoid n 𝓘(𝕜, E')).trans hc'.2 hT⟩

/-- **Recentring and shrinking an immersion normal form between vector spaces.** If `g` has an
immersion normal form at `p`, then for all open sets `U` containing a nonzero point `a` and all
nonempty open sets `V` there are charts `σ` near `p` and `ρ` near `g p` of the maximal atlases in
which `g` reads as `u ↦ L (u, 0)` for a continuous linear equivalence `L`, and such that `σ` takes
values in `U` and `L (u, 0) ∈ V` for every `u` in the target of `σ`. -/
private theorem exists_recentred_charts {g : E → E'} {p : E}
    (h : IsImmersionAtOfComplement F 𝓘(𝕜, E) 𝓘(𝕜, E') n g p) {a : E} (ha : a ≠ 0)
    {U : Set E} {V : Set E'} (hU : IsOpen U) (haU : a ∈ U) (hV : IsOpen V) (hVne : V.Nonempty) :
    ∃ (σ : OpenPartialHomeomorph E E) (ρ : OpenPartialHomeomorph E' E') (L : (E × F) ≃L[𝕜] E'),
      σ ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) n E ∧ ρ ∈ IsManifold.maximalAtlas 𝓘(𝕜, E') n E' ∧
      p ∈ σ.source ∧ g p ∈ ρ.source ∧ σ.target ⊆ U ∧ (∀ u ∈ σ.target, L (u, 0) ∈ V) ∧
      ∀ u ∈ σ.target, ρ (g (σ.symm u)) = L (u, 0) := by
  -- Translate the source chart so that it sends `p` to `a`.
  let σ₁ := h.domChart.trans (Homeomorph.addRight (a - h.domChart p)).toOpenPartialHomeomorph
  have hσ₁ : σ₁ ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) n E :=
    TauCeti.trans_mem_maximalAtlas_of_contDiffAt h.domChart_mem_maximalAtlas
      (fun _ _ ↦ contDiffAt_id.add contDiffAt_const) fun _ _ ↦ contDiffAt_id.add contDiffAt_const
  have hσ₁p : σ₁ p = a := by simp [σ₁]
  obtain ⟨ρ, hρ, L, O, hO, hpO, hOσ, hOg⟩ := h.exists_codChart_of_translate_domChart (σ := σ₁)
    (w := a - h.domChart p) (by simp [σ₁]) (fun _ _ ↦ by simp [σ₁]) (by simpa [hσ₁p] using ha)
    hV hVne
  -- Shrink it to the points of `O` which it sends to `U`.
  have hS := (σ₁.isOpen_inter_preimage hU).inter hO
  have hσt {u : E} (hu : u ∈ (σ₁.restr (σ₁.source ∩ σ₁ ⁻¹' U ∩ O)).target) :
      σ₁ (σ₁.symm u) = u ∧ σ₁ (σ₁.symm u) ∈ U ∧ σ₁.symm u ∈ O := by
    rw [σ₁.restr_target, hS.interior_eq] at hu
    exact ⟨σ₁.right_inv hu.1, hu.2.1.2, hu.2.2⟩
  refine ⟨σ₁.restr (σ₁.source ∩ σ₁ ⁻¹' U ∩ O), ρ, L, restr_mem_maximalAtlas _ hσ₁ hS, hρ, ?_,
    (hOg p hpO).1, fun u hu ↦ (hσt hu).1 ▸ (hσt hu).2.1, fun u hu ↦ ?_, fun u hu ↦ ?_⟩
  · rw [σ₁.restr_source' _ hS]
    exact ⟨hOσ hpO, ⟨hOσ hpO, by rwa [mem_preimage, hσ₁p]⟩, hpO⟩
  · simpa [(hσt hu).1] using (hOg _ (hσt hu).2.2).2.2
  · simpa [(hσt hu).1] using (hOg _ (hσt hu).2.2).2.1

end Recentring

end Manifold.IsImmersionAtOfComplement

namespace Manifold.IsImmersionAtOfComplement

variable {𝕜 : Type*} [RCLike 𝕜]
  {E E' F H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 E' G}
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace G N]
  {n : ℕ∞ω} {f : M → N} {x : M}

/-- **Immersion normal forms at interior points.** Let `x` be an interior point of `M` which `f`
maps to an interior point of `N`, and let `f` be continuous at `x`. An immersion normal form of `f`
read in the preferred extended charts, a map between open subsets of the model vector spaces, is
an immersion normal form of `f` itself, with the same complement. The models may have boundary or
corners; the source model space must be nontrivial. -/
theorem of_writtenInExtChartAt_of_isInteriorPoint [Nontrivial E] [IsManifold I n M]
    [IsManifold J n N] (hf : ContinuousAt f x) (hx : I.IsInteriorPoint x)
    (hfx : J.IsInteriorPoint (f x))
    (h : IsImmersionAtOfComplement F 𝓘(𝕜, E) 𝓘(𝕜, E') n (writtenInExtChartAt I J x f)
      (extChartAt I x x)) :
    IsImmersionAtOfComplement F I J n f x := by
  set g := writtenInExtChartAt I J x f
  set p := extChartAt I x x
  have hgp : g p = extChartAt J (f x) (f x) := by simp [g, p, writtenInExtChartAt]
  -- Recentre the normal form of `g` in the interiors of the model ranges.
  have := Module.punctured_nhds_neBot 𝕜 E p
  obtain ⟨a, ha, ha0⟩ :=
    (infinite_of_mem_nhds p (isOpen_interior.mem_nhds hx)).nontrivial.exists_ne 0
  obtain ⟨σ, ρ, L, hσ, hρ, hpσ, hgρ, hσI, hLJ, hW⟩ :=
    h.exists_recentred_charts ha0 isOpen_interior ha isOpen_interior J.nonempty_interior
  -- The preferred extended charts on interior points, followed by the recentred charts, are
  -- charts of the maximal atlases once read back through the interior charts of the models.
  set Φ := TauCeti.extChartPartialDiffeomorph I n x
  set Ψ := TauCeti.extChartPartialDiffeomorph J n (f x)
  set e := Φ.toOpenPartialHomeomorph.trans σ
  set e' := Ψ.toOpenPartialHomeomorph.trans ρ
  have hΦx : x ∈ Φ.source := (TauCeti.mem_extChartPartialDiffeomorph_source I n x).2 hx
  have hΨx : f x ∈ Ψ.source := (TauCeti.mem_extChartPartialDiffeomorph_source J n (f x)).2 hfx
  have hΦ : ⇑Φ.toOpenPartialHomeomorph = extChartAt I x :=
    TauCeti.coe_extChartPartialDiffeomorph I n x
  have hΦsymm : ⇑Φ.toOpenPartialHomeomorph.symm = (extChartAt I x).symm :=
    funext (TauCeti.extChartPartialDiffeomorph_symm_apply I n x)
  have hΨ : ⇑Ψ.toOpenPartialHomeomorph = extChartAt J (f x) :=
    TauCeti.coe_extChartPartialDiffeomorph J n (f x)
  -- In the recentred charts, `f` reads as `g` read in `σ` and `ρ`.
  have he'f (u : E) : e' (f (e.symm u)) = ρ (g (σ.symm u)) := by
    simp only [e, e', OpenPartialHomeomorph.coe_trans, OpenPartialHomeomorph.coe_trans_symm,
      Function.comp_apply, hΦsymm, hΨ, g, writtenInExtChartAt]
  have hex : e x ∈ interior (range I) := by
    simpa only [e, OpenPartialHomeomorph.coe_trans, comp_apply, hΦ] using hσI (σ.map_source hpσ)
  have he'x : e' (f x) ∈ interior (range J) := by
    simp only [e', OpenPartialHomeomorph.coe_trans, Function.comp_apply, hΨ, ← hgp]
    rw [← σ.left_inv hpσ, hW _ (σ.map_source hpσ)]
    exact hLJ _ (σ.map_source hpσ)
  refine mk_of_continuousAt hf L (e.trans I.interiorChart.symm) (e'.trans J.interiorChart.symm)
    ⟨⟨hΦx, by rw [mem_preimage, OpenPartialHomeomorph.symm_symm, hΦ]; exact hpσ⟩,
      by simpa using hex⟩
    ⟨⟨hΨx, by rw [mem_preimage, OpenPartialHomeomorph.symm_symm, hΨ, ← hgp]; exact hgρ⟩,
      by simpa using he'x⟩
    (Φ.trans_trans_interiorChart_symm_mem_maximalAtlas hσ)
    (Ψ.trans_trans_interiorChart_symm_mem_maximalAtlas hρ) fun v hv ↦ ?_
  -- A point of the chart target is `I z` for a point `I z` of the target of `σ`, where `f` reads as
  -- the normal form of `g`.
  rw [OpenPartialHomeomorph.extend_target'] at hv
  obtain ⟨z, hz, rfl⟩ := hv
  have hzσ : I z ∈ σ.target := (show I z ∈ e.target by simpa using hz.2).1
  simp only [comp_apply, OpenPartialHomeomorph.extend_coe_symm, OpenPartialHomeomorph.extend_coe,
    I.left_inv, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
    OpenPartialHomeomorph.coe_trans, OpenPartialHomeomorph.symm_symm,
    I.interiorChart_coe, J.interiorChart_coe_symm]
  rw [he'f, hW _ hzσ, J.right_inv (interior_subset (hLJ _ hzσ))]

end Manifold.IsImmersionAtOfComplement

section Criterion

variable {𝕜 : Type*} [RCLike 𝕜]
  {E E' H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [CompleteSpace E']
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 E' G}
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace G N]
  {n : ℕ∞ω} [Nontrivial E] [IsManifold I n M] [IsManifold J n N]
  {f : M → N} {s : Set M} {x : M}

/-- A `C^n` map on an open set, `1 ≤ n`, is an immersion at an interior point `x` mapped to an
interior point, as soon as its manifold derivative at `x` admits a continuous linear left inverse.
The models may have boundary or corners; the source model space must be nontrivial. -/
theorem ContMDiffOn.isImmersionAt_of_hasLeftInverse_mfderiv_of_isInteriorPoint
    (hf : ContMDiffOn I J n f s) (hs : IsOpen s) (hx : x ∈ s) (hn : 1 ≤ n)
    (hxi : I.IsInteriorPoint x) (hfxi : J.IsInteriorPoint (f x))
    (hdf : (mfderiv I J f x).HasLeftInverse) :
    IsImmersionAt I J n f x := by
  -- Read `f` in the preferred extended charts, on an open set around the chart image of `x`, where
  -- its derivative is the manifold derivative.
  obtain ⟨t, ht, hpt, -, hft, hderiv⟩ :=
    hf.exists_contDiffOn_writtenInExtChartAt (hs.mem_nhds hx) hxi
  have h := hft.isImmersionAt_of_hasLeftInverse ht hpt hn (hderiv ▸ hdf)
  exact (IsImmersionAtOfComplement.of_writtenInExtChartAt_of_isInteriorPoint
    (hf.contMDiffAt (hs.mem_nhds hx)).continuousAt hxi hfxi
    h.isImmersionAtOfComplement_complement).isImmersionAt

omit [CompleteSpace E'] in
/-- For a finite-dimensional target model, a `C^n` map on an open set, `1 ≤ n`, is an immersion at
an interior point `x` mapped to an interior point, as soon as its manifold derivative at `x` is
injective. -/
theorem ContMDiffOn.isImmersionAt_of_injective_mfderiv_of_isInteriorPoint
    [FiniteDimensional 𝕜 E'] (hf : ContMDiffOn I J n f s) (hs : IsOpen s) (hx : x ∈ s)
    (hn : 1 ≤ n) (hxi : I.IsInteriorPoint x) (hfxi : J.IsInteriorPoint (f x))
    (hdf : Injective (mfderiv I J f x)) :
    IsImmersionAt I J n f x := by
  have : FiniteDimensional 𝕜 E :=
    FiniteDimensional.of_injective (mfderiv I J f x).toLinearMap hdf
  have : CompleteSpace E' := FiniteDimensional.completeSpace 𝕜 E'
  exact hf.isImmersionAt_of_hasLeftInverse_mfderiv_of_isInteriorPoint hs hx hn hxi hfxi
    (ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional hdf)

end Criterion

/-! ### Restriction to the interior -/

section Interior

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {n : ℕ∞ω} [IsManifold I n M] {f : M → N}

/-- An immersion normal form of `f` at an interior point restricts to one of the restriction of `f`
to the interior, with the same complement. -/
theorem Manifold.IsImmersionAtOfComplement.comp_subtypeVal_interior {x : I.interior M}
    (h : IsImmersionAtOfComplement F I J n f x) :
    IsImmersionAtOfComplement F 𝓘(𝕜, E) J n (f ∘ (Subtype.val : I.interior M → M)) x := by
  have : Nonempty (I.interior M) := ⟨x⟩
  have hc := h.domChart_mem_maximalAtlas
  have hsymm {v : E} (hv : v ∈ (h.domChart.interiorExtend I).target) :
      ((h.domChart.interiorExtend I).symm v : M) = h.domChart.symm (I.symm v) :=
    h.domChart.coe_interiorExtend_symm_apply I hv
  refine .mk_of_continuousAt (h.continuousAt.comp continuous_subtypeVal.continuousAt) h.equiv
    (h.domChart.interiorExtend I) h.codChart (by simpa using h.mem_domChart_source)
    h.mem_codChart_source (OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_)
    h.codChart_mem_maximalAtlas fun v hv ↦ ?_
  · refine ((I.contMDiff.comp_contMDiffOn (contMDiffOn_of_mem_maximalAtlas hc)).comp
      (I.contMDiff_subtypeVal_interior (M := M)).contMDiffOn fun y hy ↦ ?_).congr fun y _ ↦ ?_
    · simpa using hy
    · simp
  · -- A map into the interior is smooth as soon as it is smooth as a map into `M`.
    refine (I.isLocalDiffeomorph_subtypeVal_interior (M := M)).comp_contMDiffOn_iff
      (h.domChart.interiorExtend I).continuousOn_symm |>.1 ?_
    refine ((contMDiffOn_symm_of_mem_maximalAtlas hc).comp
      (I.contMDiffOn_symm.mono fun v hv ↦ ?_) fun v hv ↦ ?_).congr fun v hv ↦ hsymm hv
    · rw [OpenPartialHomeomorph.interiorExtend_target] at hv
      exact interior_subset hv.2
    · rw [OpenPartialHomeomorph.interiorExtend_target] at hv
      exact hv.1
  · have hv' : v ∈ (h.domChart.interiorExtend I).target := by simpa using hv
    have hvI : v ∈ (h.domChart.extend I).target := by
      rw [OpenPartialHomeomorph.interiorExtend_target] at hv'
      rw [OpenPartialHomeomorph.extend_target]
      exact ⟨hv'.1, interior_subset hv'.2⟩
    have := h.writtenInCharts hvI
    simpa [hsymm hv'] using this

/-- **Immersions restrict to the interior.** The restriction of an immersion of a manifold with
boundary or corners to its interior, with its charts in the model vector space, is an immersion. -/
theorem Manifold.IsImmersion.comp_subtypeVal_interior (h : IsImmersion I J n f) :
    IsImmersion 𝓘(𝕜, E) J n (f ∘ (Subtype.val : I.interior M → M)) :=
  IsImmersionOfComplement.isImmersion fun x ↦
    (h.isImmersionOfComplement_complement x).comp_subtypeVal_interior

end Interior
