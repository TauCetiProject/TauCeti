/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.RegularValue.Rank
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Analysis.Calculus.ConstantRank

/-!
# Constant rank coordinates on manifolds

A map of locally constant rank from a finite-dimensional boundaryless real or complex manifold
to a boundaryless Banach manifold is linear in suitable smooth local coordinates. The linear map
can be taken to be the manifold derivative at the centre. Choosing bases adapted to its kernel
and image gives the usual normal form `(u, v) ↦ (u, 0)`.

`ContMDiffOn.exists_openPartialHomeomorph_comp_eq_mfderiv_comp` supplies these coordinates,
including their smooth inverses, on an open neighbourhood where the rank does not exceed the
rank at the centre. `ContMDiffOn.exists_openPartialHomeomorph_apply_eq_iff_mem_ker` identifies
the level set through the centre with the kernel of the derivative in these coordinates.
These local descriptions are the input for constructing constant-rank level submanifolds.
Neither the source nor the target manifold needs to be Hausdorff or second-countable.
The normal-form equation uses `tangentSpaceCastModel` to identify the derivative's tangent fibres
with the coordinate model spaces; it does not rely on implicit type-synonym conversions.

The same holds for analytic maps between analytic manifolds over a complete nontrivially normed
field of characteristic zero, such as `ℚ_p`, from a manifold modelled on a Banach space to one
modelled on a finite-dimensional space:
`ContMDiffOn.exists_openPartialHomeomorph_comp_eq_mfderiv_comp_of_omega` gives analytic coordinates
with analytic inverses, and `ContMDiffOn.exists_openPartialHomeomorph_apply_eq_iff_mem_ker_of_omega`
the analytic level set coordinates. Characteristic zero is essential: over a field of
characteristic `p`, the map `z ↦ z ^ p` has derivative zero everywhere but is not locally
constant.

Both versions transport the constant rank theorem on model spaces through extended charts, using
`TauCeti.mfderivRank_eq_finrank_range_fderivWithin` to transfer the rank hypothesis: the smooth
one `ContDiffOn.exists_openPartialHomeomorph_comp_eq_fderiv_comp`, the analytic one
`AnalyticOnNhd.exists_openPartialHomeomorph_comp_eq_fderiv_comp`.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, second edition, Springer GTM 218 (2013),
  Theorem 4.12 (the rank theorem).
* P. Schneider, *p-Adic Lie Groups*, Grundlehren der mathematischen Wissenschaften 344, Springer,
  2011, §9, Proposition 9.3 (local invertibility of an analytic map whose tangent map is bijective).
-/

public section

open Set Filter Manifold Module
open scoped Topology ContDiff

section Transport

variable {𝕜 E F H G M N : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners 𝕜 E H} [I.Boundaryless]
  {J : ModelWithCorners 𝕜 F G} [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace G N]
  {n : ℕ∞ω} [IsManifold I n M] [IsManifold J n N]
  {f : M → N} {U : Set M} {x : M}

/-- Transport of a constant rank theorem from model spaces to manifolds. Suppose that, on open
subsets of the model space `E` containing the chart image of `x`, every `C^n` map to `F` whose
rank never exceeds its rank at that point is its derivative in `C^n` coordinates centred at zero.
Then the same holds for a `C^n` map `f : M → N` near `x`, with manifold coordinates obtained by
composing the extended charts at `x` and `f x` with the model coordinates. -/
private theorem exists_openPartialHomeomorph_comp_eq_mfderiv_comp_of_model
    (hf : ContMDiffOn I J n f U) (hU : IsOpen U) (hx : x ∈ U) (hn : 1 ≤ n)
    (hrank : ∀ y ∈ U, TauCeti.mfderivRank I J f y ≤ TauCeti.mfderivRank I J f x)
    (hmodel : ∀ (g : E → F) (s : Set E), ContDiffOn 𝕜 n g s → IsOpen s →
      extChartAt I x x ∈ s →
      (∀ z ∈ s, finrank 𝕜 (LinearMap.range (fderiv 𝕜 g z).toLinearMap) ≤
        finrank 𝕜 (LinearMap.range (fderiv 𝕜 g (extChartAt I x x)).toLinearMap)) →
      ∃ (Φ : OpenPartialHomeomorph E E) (Ψ : OpenPartialHomeomorph F F),
        extChartAt I x x ∈ Φ.source ∧ Φ.source ⊆ s ∧ Φ (extChartAt I x x) = 0 ∧
        ContDiffOn 𝕜 n Φ Φ.source ∧ ContDiffOn 𝕜 n Φ.symm Φ.target ∧
        Ψ (g (extChartAt I x x)) = 0 ∧ ContDiffOn 𝕜 n Ψ Ψ.source ∧
        ContDiffOn 𝕜 n Ψ.symm Ψ.target ∧ MapsTo g Φ.source Ψ.source ∧
        ∀ z ∈ Φ.source, Ψ (g z) = fderiv 𝕜 g (extChartAt I x x) (Φ z)) :
    ∃ (φ : OpenPartialHomeomorph M E) (ψ : OpenPartialHomeomorph N F),
      x ∈ φ.source ∧ φ.source ⊆ U ∧ φ x = 0 ∧
      ContMDiffOn I 𝓘(𝕜, E) n φ φ.source ∧
      ContMDiffOn 𝓘(𝕜, E) I n φ.symm φ.target ∧
      ψ (f x) = 0 ∧ ContMDiffOn J 𝓘(𝕜, F) n ψ ψ.source ∧
      ContMDiffOn 𝓘(𝕜, F) J n ψ.symm ψ.target ∧
      MapsTo f φ.source ψ.source ∧
      ∀ y ∈ φ.source, ψ (f y) = tangentSpaceCastModel J (f x)
        (mfderiv I J f x ((tangentSpaceCastModel I x).symm (φ y))) := by
  have hn0 : n ≠ 0 := ne_of_gt (zero_lt_one.trans_le hn)
  have : IsManifold I 1 M := .of_le hn
  have : IsManifold J 1 N := .of_le hn
  -- Work in the extended charts `e` at `x` and `c` at `f x`, restricted to open targets. The
  -- coordinate expression `g` of `f` is `C^n` on the open set `s` of points of `e.target`
  -- mapped into `U` and then into the source of `c`.
  let e₀ := TauCeti.extChartPartialDiffeomorph I n x
  let c₀ := TauCeti.extChartPartialDiffeomorph J n (f x)
  let e := e₀.toOpenPartialHomeomorph
  let c := c₀.toOpenPartialHomeomorph
  have he : (e : M → E) = extChartAt I x :=
    TauCeti.coe_extChartPartialDiffeomorph I n x
  have hc : (c : N → F) = extChartAt J (f x) :=
    TauCeti.coe_extChartPartialDiffeomorph J n (f x)
  have hei : (e.symm : E → M) = (extChartAt I x).symm := by
    funext z
    exact TauCeti.extChartPartialDiffeomorph_symm_apply I n x z
  have hxe : x ∈ e.source := (TauCeti.mem_extChartPartialDiffeomorph_source I n x).mpr
    BoundarylessManifold.isInteriorPoint
  have hfc : f x ∈ c.source := (TauCeti.mem_extChartPartialDiffeomorph_source J n (f x)).mpr
    BoundarylessManifold.isInteriorPoint
  let g := c ∘ f ∘ e.symm
  have hg : g = extChartAt J (f x) ∘ f ∘ (extChartAt I x).symm := by
    dsimp only [g]
    rw [hc, hei]
  let s := e.target ∩ e.symm ⁻¹' (U ∩ f ⁻¹' c.source)
  have hs : IsOpen s := e.continuousOn_symm.isOpen_inter_preimage e.open_target
    (hf.continuousOn.isOpen_inter_preimage hU c.open_source)
  have hxs : e x ∈ s := ⟨e.map_source hxe, by
    simpa only [mem_preimage, mem_inter_iff, e.left_inv hxe] using And.intro hx hfc⟩
  have hgs : ContDiffOn 𝕜 n g s := by
    exact contMDiffOn_iff_contDiffOn.mp (c₀.contMDiffOn.comp
      (hf.comp (e₀.symm.contMDiffOn.mono (inter_subset_left : s ⊆ e.target))
        (fun y (hy : y ∈ s) ↦ hy.2.1)) (fun y (hy : y ∈ s) ↦ hy.2.2))
  -- At every point of `s`, the preferred extended charts compute the same rank.
  have hrg (z : E) (hz : z ∈ s) :
      Module.finrank 𝕜 (LinearMap.range (fderiv 𝕜 g z).toLinearMap) =
        TauCeti.mfderivRank I J f (e.symm z) := by
    have hez : e.symm z ∈ (chartAt H x).source := by
      have h := e.map_target hz.1
      have h' := (TauCeti.extChartPartialDiffeomorph_source I n x ▸ h).1
      rw [extChartAt_source] at h'
      exact h'
    have hcz : f (e.symm z) ∈ (chartAt G (f x)).source := by
      have h' := (TauCeti.extChartPartialDiffeomorph_source J n (f x) ▸ hz.2.2).1
      rw [extChartAt_source] at h'
      exact h'
    have h := TauCeti.mfderivRank_eq_finrank_range_fderivWithin
      ((hf.contMDiffAt (hU.mem_nhds hz.2.1)).mdifferentiableAt hn0) hez hcz
    rw [I.range_eq_univ, fderivWithin_univ] at h
    have hz' : extChartAt I x (e.symm z) = z := by
      rw [← he]
      exact e.right_inv hz.1
    rw [hz'] at h
    rw [hg]
    exact h.symm
  have hD : fderiv 𝕜 g (e x) = (tangentSpaceCastModel J (f x)).toContinuousLinearMap ∘L
      mfderiv I J f x ∘L (tangentSpaceCastModel I x).symm.toContinuousLinearMap := by
    rw [((hf.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt hn0).mfderiv_abuse,
      I.range_eq_univ, fderivWithin_univ, hg, he]
    -- The canonical tangent/model identifications are the identity on underlying vectors.
    rfl
  -- Apply the model-space theorem to `g` on `s`; the rank hypothesis transfers through `hrg`.
  have hex : e x = extChartAt I x x := by rw [he]
  obtain ⟨Φ, Ψ, hxΦ, hΦs, hΦx, hΦ, hΦi, hΨx, hΨ, hΨi, hmap, hlin⟩ :=
    hmodel g s hgs hs (hex ▸ hxs) (fun z hz ↦ by
      rw [← hex, hrg z hz, hrg (e x) hxs, e.left_inv hxe]
      exact hrank _ hz.2.1)
  rw [← hex] at hxΦ hΦx hΨx hlin
  -- Restrict the target coordinates to the original chart. The source chart already lands
  -- in it because `s` was chosen to impose that condition.
  let φ := e.trans Φ
  let ψ := c.trans Ψ
  have hgx : g (e x) = c (f x) := by simp only [g, Function.comp_apply, e.left_inv hxe]
  have hsource (y : M) (hy : y ∈ φ.source) : e.symm (e y) = y := e.left_inv hy.1
  have hφU : φ.source ⊆ U := fun y hy ↦ by
    have h := (hΦs hy.2).2.1
    simpa only [OpenPartialHomeomorph.symm_symm, hsource y hy] using h
  have hmaps : MapsTo f φ.source ψ.source := by
    intro y hy
    have hc' := (hΦs hy.2).2.2
    simp only [OpenPartialHomeomorph.symm_symm, hsource y hy, mem_preimage] at hc'
    refine ⟨hc', ?_⟩
    have hg' : g (e y) = c (f y) := by
      simp only [g, Function.comp_apply, hsource y hy]
    simpa only [OpenPartialHomeomorph.symm_symm, mem_preimage, hg'] using hmap hy.2
  refine ⟨φ, ψ, ⟨hxe, hxΦ⟩, hφU, hΦx,
    hΦ.contMDiffOn.comp (e₀.contMDiffOn.mono inter_subset_left) inter_subset_right,
    (e₀.symm.contMDiffOn.comp (hΦi.contMDiffOn.mono inter_subset_left) inter_subset_right),
    by simpa only [ψ, OpenPartialHomeomorph.coe_trans, Function.comp_apply, hgx] using hΨx,
    hΨ.contMDiffOn.comp (c₀.contMDiffOn.mono inter_subset_left) inter_subset_right,
    (c₀.symm.contMDiffOn.comp (hΨi.contMDiffOn.mono inter_subset_left) inter_subset_right),
    hmaps, fun y hy ↦ ?_⟩
  have h := hlin (e y) hy.2
  rw [hD] at h
  simpa only [φ, ψ, OpenPartialHomeomorph.coe_trans, Function.comp_apply, g,
    hsource y hy, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] using h

omit [I.Boundaryless] [J.Boundaryless] in
/-- In manifold coordinates in which `f` is its derivative at `x`, the level set of `f` through
`x` is carried onto the kernel of that derivative. -/
private theorem apply_eq_iff_mem_ker_of_comp_eq_mfderiv_comp {φ : OpenPartialHomeomorph M E}
    {ψ : OpenPartialHomeomorph N F} (hxφ : x ∈ φ.source) (hψx : ψ (f x) = 0)
    (hmap : MapsTo f φ.source ψ.source)
    (hlin : ∀ y ∈ φ.source, ψ (f y) = tangentSpaceCastModel J (f x)
      (mfderiv I J f x ((tangentSpaceCastModel I x).symm (φ y))))
    {y : M} (hy : y ∈ φ.source) :
    f y = f x ↔ (tangentSpaceCastModel I x).symm (φ y) ∈ (mfderiv I J f x).ker := by
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  have hzero (v : TangentSpace J (f x)) :
      tangentSpaceCastModel J (f x) v = 0 ↔ v = 0 :=
    (tangentSpaceCastModel J (f x)).map_eq_zero_iff
  rw [← hzero, ← hlin y hy, ← hψx]
  exact (ψ.injOn.eq_iff (hmap hy) (hmap hxφ)).symm

end Transport

section RCLike

variable {𝕜 E F H G M N : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners 𝕜 E H} [I.Boundaryless]
  {J : ModelWithCorners 𝕜 F G} [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace G N]
  {n : ℕ∞ω} [IsManifold I n M] [IsManifold J n N]
  {f : M → N} {U : Set M} {x : M}

/-- **The manifold constant rank theorem.** A `C^n` map, `1 ≤ n`, whose rank on an open
neighbourhood does not exceed its rank at the centre is its derivative in suitable `C^n` local
coordinates centred at zero. The coordinate neighbourhood lies inside the prescribed open set.
No separation or countability hypotheses on the manifolds are required. -/
theorem ContMDiffOn.exists_openPartialHomeomorph_comp_eq_mfderiv_comp
    (hf : ContMDiffOn I J n f U) (hU : IsOpen U) (hx : x ∈ U) (hn : 1 ≤ n)
    (hrank : ∀ y ∈ U, TauCeti.mfderivRank I J f y ≤ TauCeti.mfderivRank I J f x) :
    ∃ (φ : OpenPartialHomeomorph M E) (ψ : OpenPartialHomeomorph N F),
      x ∈ φ.source ∧ φ.source ⊆ U ∧ φ x = 0 ∧
      ContMDiffOn I 𝓘(𝕜, E) n φ φ.source ∧
      ContMDiffOn 𝓘(𝕜, E) I n φ.symm φ.target ∧
      ψ (f x) = 0 ∧ ContMDiffOn J 𝓘(𝕜, F) n ψ ψ.source ∧
      ContMDiffOn 𝓘(𝕜, F) J n ψ.symm ψ.target ∧
      MapsTo f φ.source ψ.source ∧
      ∀ y ∈ φ.source, ψ (f y) = tangentSpaceCastModel J (f x)
        (mfderiv I J f x ((tangentSpaceCastModel I x).symm (φ y))) :=
  exists_openPartialHomeomorph_comp_eq_mfderiv_comp_of_model hf hU hx hn hrank
    fun _ _ hg hs hz hr ↦ by
      obtain ⟨Φ, Ψ, hzΦ, hΦs, hΦz, -, hΦ, hΦi, hΨz, -, hΨ, hΨi, hmap, hlin⟩ :=
        hg.exists_openPartialHomeomorph_comp_eq_fderiv_comp hs hz hn hr
      exact ⟨Φ, Ψ, hzΦ, hΦs, hΦz, hΦ, hΦi, hΨz, hΨ, hΨi, hmap, hlin⟩

/-- **Constant rank level coordinates.** Near the centre, the level set of a constant-rank map
is carried by a smooth coordinate chart onto the kernel of the derivative, intersected with the
chart target. The chart and its inverse have the same regularity as the map. -/
theorem ContMDiffOn.exists_openPartialHomeomorph_apply_eq_iff_mem_ker
    (hf : ContMDiffOn I J n f U) (hU : IsOpen U) (hx : x ∈ U) (hn : 1 ≤ n)
    (hrank : ∀ y ∈ U, TauCeti.mfderivRank I J f y ≤ TauCeti.mfderivRank I J f x) :
    ∃ φ : OpenPartialHomeomorph M E,
      x ∈ φ.source ∧ φ.source ⊆ U ∧ φ x = 0 ∧
      ContMDiffOn I 𝓘(𝕜, E) n φ φ.source ∧
      ContMDiffOn 𝓘(𝕜, E) I n φ.symm φ.target ∧
      ∀ y ∈ φ.source, f y = f x ↔
        (tangentSpaceCastModel I x).symm (φ y) ∈ (mfderiv I J f x).ker := by
  obtain ⟨φ, ψ, hxφ, hφU, hφx, hφ, hφi, hψx, -, -, hmap, hlin⟩ :=
    hf.exists_openPartialHomeomorph_comp_eq_mfderiv_comp hU hx hn hrank
  exact ⟨φ, hxφ, hφU, hφx, hφ, hφi,
    fun _ ↦ apply_eq_iff_mem_ker_of_comp_eq_mfderiv_comp hxφ hψx hmap hlin⟩

end RCLike

section Analytic

variable {𝕜 E F H G M N : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [CharZero 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners 𝕜 E H} [I.Boundaryless]
  {J : ModelWithCorners 𝕜 F G} [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace G N]
  [IsManifold I ω M] [IsManifold J ω N]
  {f : M → N} {U : Set M} {x : M}

/-- **The analytic manifold constant rank theorem.** Let `f : M → N` be an analytic map between
boundaryless analytic manifolds over a complete nontrivially normed field of characteristic
zero, such as `ℚ_p`, modelled on a Banach space and on a finite-dimensional space. If the rank of
`f` on an open neighbourhood does not exceed its rank at the centre `x` (for instance, if it is
constant there), then `f` is its derivative at `x` in suitable analytic local coordinates centred
at zero, with analytic inverses. The coordinate neighbourhood lies inside the prescribed open
set. No separation or countability hypotheses on the manifolds are required. -/
theorem ContMDiffOn.exists_openPartialHomeomorph_comp_eq_mfderiv_comp_of_omega
    (hf : ContMDiffOn I J ω f U) (hU : IsOpen U) (hx : x ∈ U)
    (hrank : ∀ y ∈ U, TauCeti.mfderivRank I J f y ≤ TauCeti.mfderivRank I J f x) :
    ∃ (φ : OpenPartialHomeomorph M E) (ψ : OpenPartialHomeomorph N F),
      x ∈ φ.source ∧ φ.source ⊆ U ∧ φ x = 0 ∧
      ContMDiffOn I 𝓘(𝕜, E) ω φ φ.source ∧
      ContMDiffOn 𝓘(𝕜, E) I ω φ.symm φ.target ∧
      ψ (f x) = 0 ∧ ContMDiffOn J 𝓘(𝕜, F) ω ψ ψ.source ∧
      ContMDiffOn 𝓘(𝕜, F) J ω ψ.symm ψ.target ∧
      MapsTo f φ.source ψ.source ∧
      ∀ y ∈ φ.source, ψ (f y) = tangentSpaceCastModel J (f x)
        (mfderiv I J f x ((tangentSpaceCastModel I x).symm (φ y))) :=
  have : CompleteSpace F := FiniteDimensional.completeSpace 𝕜 F
  exists_openPartialHomeomorph_comp_eq_mfderiv_comp_of_model hf hU hx le_top hrank
    fun _ _ hg hs hz hr ↦ by
      -- On open sets, `C^ω` maps of the model spaces are exactly the analytic ones.
      obtain ⟨Φ, Ψ, hzΦ, hΦs, hΦz, -, hΦ, hΦi, hΨz, -, hΨ, hΨi, hmap, hlin⟩ :=
        AnalyticOnNhd.exists_openPartialHomeomorph_comp_eq_fderiv_comp
          (hs.analyticOn_iff_analyticOnNhd.mp hg.analyticOn) hs hz hr
      exact ⟨Φ, Ψ, hzΦ, hΦs, hΦz, hΦ.contDiffOn_of_completeSpace,
        hΦi.contDiffOn_of_completeSpace, hΨz, hΨ.contDiffOn_of_completeSpace,
        hΨi.contDiffOn_of_completeSpace, hmap, hlin⟩

/-- **Analytic constant rank level coordinates.** Near the centre, the level set of an analytic
map of constant rank over a complete field of characteristic zero is carried by an analytic
coordinate chart, with analytic inverse, onto the kernel of the derivative, intersected with the
chart target. -/
theorem ContMDiffOn.exists_openPartialHomeomorph_apply_eq_iff_mem_ker_of_omega
    (hf : ContMDiffOn I J ω f U) (hU : IsOpen U) (hx : x ∈ U)
    (hrank : ∀ y ∈ U, TauCeti.mfderivRank I J f y ≤ TauCeti.mfderivRank I J f x) :
    ∃ φ : OpenPartialHomeomorph M E,
      x ∈ φ.source ∧ φ.source ⊆ U ∧ φ x = 0 ∧
      ContMDiffOn I 𝓘(𝕜, E) ω φ φ.source ∧
      ContMDiffOn 𝓘(𝕜, E) I ω φ.symm φ.target ∧
      ∀ y ∈ φ.source, f y = f x ↔
        (tangentSpaceCastModel I x).symm (φ y) ∈ (mfderiv I J f x).ker := by
  obtain ⟨φ, ψ, hxφ, hφU, hφx, hφ, hφi, hψx, -, -, hmap, hlin⟩ :=
    hf.exists_openPartialHomeomorph_comp_eq_mfderiv_comp_of_omega hU hx hrank
  exact ⟨φ, hxφ, hφU, hφx, hφ, hφi,
    fun _ ↦ apply_eq_iff_mem_ker_of_comp_eq_mfderiv_comp hxφ hψx hmap hlin⟩

end Analytic
