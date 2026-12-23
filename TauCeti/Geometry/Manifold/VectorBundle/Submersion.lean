/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Geometry.Manifold.VectorBundle.Basic
public import TauCeti.Geometry.Manifold.MFDeriv.Basic
public import TauCeti.Geometry.Manifold.Submersion.Basic
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable

/-!
# The projection of a fibre bundle is a submersion

For a fibre bundle `V` with model fibre `F` over a manifold `B` modelled on `IB`, the total space
carries the charts `(trivializationAt F V b) ≫ (chartAt HB b × id)`, modelled on
`IB.prod 𝓘(𝕜, F)`. In such a chart and the chart `chartAt HB b` of the base, the bundle
projection is the first projection `(u, v) ↦ u`. Hence the projection is a submersion in the
sense of `Manifold.IsSubmersion`, with the model fibre `F` as a complement. Smoothness of the
projection, Mathlib's `Bundle.contMDiff_proj`, is recovered from this by
`Manifold.IsSubmersion.contMDiff`.

The preferred charts are computed explicitly over the base set of the trivialization at their
base point (`Bundle.mem_extChartAt_source_iff`, `Bundle.extChartAt_apply_of_mem_baseSet`,
`Bundle.extChartAt_symm_apply_of_mem_baseSet` and
`Bundle.extChartAt_symm_apply_extChartAt_of_mem_baseSet`). For a vector bundle, the preferred
chart at a zero vector sends the zero vectors over that base set to the zero fibre coordinate
(`Bundle.extChartAt_zeroSection_of_mem_baseSet`, `Bundle.extChartAt_zeroSection_self`).

Differentiability descends through the projection even at boundary points:
a function on the base is differentiable at a point if and only if its pullback is
differentiable at any one point of that fibre (`Bundle.mdifferentiableAt_comp_proj_iff`).

The same chart computation identifies the derivative of the projection: composed with the
derivative of the inverse of a preferred chart of the total space, it is the derivative of the
inverse base chart applied to the first coordinate
(`Bundle.mfderiv_proj_comp_mfderivWithin_extChartAt_symm`). This is how forms built from the
derivative of the projection, such as the Liouville form of a cotangent bundle, are computed in
charts. In the preferred charts the derivative of the projection keeps the base coordinate
(`Bundle.mfderiv_proj`, `Bundle.mfderiv_proj_apply`), so it is surjective at every point
(`Bundle.mfderiv_proj_surjective`). A self-map of the total space covering the identity of the
base commutes with the derivative of the projection
(`Bundle.mfderiv_proj_comp_mfderiv_of_proj_eq`), and the derivative of a section is a right
inverse of the derivative of the projection, hence injective
(`Bundle.mfderiv_injective_of_proj_comp_eq_id`).

Apart from the zero-section computations, no linear structure on the fibres is used, and the
regularity order `n` is arbitrary.
-/

public section

open Bundle Filter Set
open scoped Manifold Topology

namespace Bundle

variable {𝕜 B F EB HB : Type*} [NontriviallyNormedField 𝕜] {n : WithTop ℕ∞}
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {V : B → Type*}
  [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
  [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB} [TopologicalSpace B] [ChartedSpace HB B] [FiberBundle F V]

/-- A point of the target of a preferred chart of the total space has its first coordinate in the
target of the corresponding chart of the base. -/
theorem fst_mem_extChartAt_target (p : TotalSpace F V) {y : EB × F}
    (hy : y ∈ (extChartAt (IB.prod 𝓘(𝕜, F)) p).target) : y.1 ∈ (extChartAt IB p.proj).target := by
  rw [FiberBundle.extChartAt_target] at hy
  exact hy.1.1

/-- The target of a preferred chart of the total space is stable under scaling the fibre
coordinate: the chart target is a product with the whole model fibre. -/
theorem smul_snd_mem_extChartAt_target (p : TotalSpace F V) {y : EB × F}
    (hy : y ∈ (extChartAt (IB.prod 𝓘(𝕜, F)) p).target) (t : 𝕜) :
    (y.1, t • y.2) ∈ (extChartAt (IB.prod 𝓘(𝕜, F)) p).target := by
  rw [FiberBundle.extChartAt_target] at hy ⊢
  exact ⟨hy.1, mem_univ _⟩

/-- Read through the inverse of a preferred chart of the total space, the bundle projection is the
inverse of the base chart applied to the first coordinate. -/
theorem proj_extChartAt_symm (p : TotalSpace F V) {y : EB × F}
    (hy : y ∈ (extChartAt (IB.prod 𝓘(𝕜, F)) p).target) :
    ((extChartAt (IB.prod 𝓘(𝕜, F)) p).symm y).proj = (extChartAt IB p.proj).symm y.1 := by
  rw [FiberBundle.extChartAt_target] at hy
  simp only [FiberBundle.extChartAt, PartialEquiv.trans_symm_eq_symm_trans_symm,
    PartialEquiv.coe_trans, PartialEquiv.prod_symm, PartialEquiv.refl_symm,
    PartialEquiv.prod_coe, PartialEquiv.refl_coe, Function.comp_apply, id]
  rw [OpenPartialHomeomorph.coe_toPartialEquiv_symm,
    (trivializationAt F V p.proj).proj_symm_apply' hy.1.2]

/-- A point of the total space lies in the source of the preferred chart at `p` exactly when its
base point lies in the base set of the trivialization at `p.proj` and in the source of the chart of
the base at `p.proj`. -/
theorem mem_extChartAt_source_iff (p x : TotalSpace F V) :
    x ∈ (extChartAt (IB.prod 𝓘(𝕜, F)) p).source ↔
      x.proj ∈ (trivializationAt F V p.proj).baseSet ∧ x.proj ∈ (extChartAt IB p.proj).source := by
  rw [FiberBundle.extChartAt]
  simp only [PartialEquiv.trans_source, mem_inter_iff, mem_preimage, PartialEquiv.prod_source,
    PartialEquiv.refl_source, mem_prod, mem_univ, and_true, Trivialization.mem_source]
  refine and_congr_right fun h ↦ ?_
  simp [Trivialization.coe_fst' _ h]

/-- In the preferred chart at `p`, a point over the base set of the trivialization at `p.proj` has
coordinates its base point in the chart of the base and its fibre coordinate in that
trivialization. -/
theorem extChartAt_apply_of_mem_baseSet (p : TotalSpace F V) {x : TotalSpace F V}
    (hx : x.proj ∈ (trivializationAt F V p.proj).baseSet) :
    extChartAt (IB.prod 𝓘(𝕜, F)) p x =
      (extChartAt IB p.proj x.proj, (trivializationAt F V p.proj x).2) := by
  rw [FiberBundle.extChartAt]
  simp [Trivialization.coe_fst' _ hx]

/-- The inverse of the preferred chart at `p` sends `(y, w)`, with `y` over the base set of the
trivialization at `p.proj`, to the vector over `(extChartAt IB p.proj).symm y` with fibre
coordinate `w` in that trivialization. -/
theorem extChartAt_symm_apply_of_mem_baseSet [∀ x, Zero (V x)] (p : TotalSpace F V) {y : EB}
    (hy : (extChartAt IB p.proj).symm y ∈ (trivializationAt F V p.proj).baseSet) (w : F) :
    (extChartAt (IB.prod 𝓘(𝕜, F)) p).symm (y, w) =
      ⟨(extChartAt IB p.proj).symm y,
        (trivializationAt F V p.proj).symm ((extChartAt IB p.proj).symm y) w⟩ := by
  rw [FiberBundle.extChartAt]
  simp only [PartialEquiv.trans_symm_eq_symm_trans_symm, PartialEquiv.coe_trans,
    PartialEquiv.prod_symm, PartialEquiv.refl_symm, Function.comp_apply, PartialEquiv.prod_coe,
    PartialEquiv.refl_coe, id_eq]
  rw [OpenPartialHomeomorph.coe_toPartialEquiv_symm, Trivialization.mk_symm _ hy w]

/-- The inverse of the preferred chart at `p` sends `(y, w)`, with `y` the coordinate of a base
point `b` in the base set of the trivialization at `p.proj` and in the source of the chart of the
base at `p.proj`, to the vector over `b` with fibre coordinate `w` in that trivialization. -/
theorem extChartAt_symm_apply_extChartAt_of_mem_baseSet [∀ x, Zero (V x)] (p : TotalSpace F V)
    {b : B} (hb : b ∈ (trivializationAt F V p.proj).baseSet)
    (hb' : b ∈ (extChartAt IB p.proj).source) (w : F) :
    (extChartAt (IB.prod 𝓘(𝕜, F)) p).symm (extChartAt IB p.proj b, w) =
      ⟨b, (trivializationAt F V p.proj).symm b w⟩ := by
  have h := (extChartAt IB p.proj).left_inv hb'
  rw [extChartAt_symm_apply_of_mem_baseSet p (h.symm ▸ hb), h]

section ZeroSection

variable [∀ x, AddCommMonoid (V x)] [∀ x, Module 𝕜 (V x)] [VectorBundle 𝕜 F V]

/-- In the preferred chart of a vector bundle at the zero vector `0_a`, a zero vector `0_b` over the
base set of the trivialization at `a` has coordinates `b` in the chart of the base and `0`. -/
theorem extChartAt_zeroSection_of_mem_baseSet (a : B) {b : B}
    (hb : b ∈ (trivializationAt F V a).baseSet) :
    extChartAt (IB.prod 𝓘(𝕜, F)) (zeroSection F V a) (zeroSection F V b) =
      (extChartAt IB a b, 0) := by
  rw [extChartAt_apply_of_mem_baseSet _ hb, zeroSection_proj, zeroSection_proj,
    (trivializationAt F V a).zeroSection 𝕜 hb]

/-- The preferred chart of a vector bundle at the zero vector `0_a` sends `0_a` to the coordinate
of `a` in the chart of the base and `0`. -/
theorem extChartAt_zeroSection_self (a : B) :
    extChartAt (IB.prod 𝓘(𝕜, F)) (zeroSection F V a) (zeroSection F V a) =
      (extChartAt IB a a, 0) :=
  extChartAt_zeroSection_of_mem_baseSet a (mem_baseSet_trivializationAt F V a)

end ZeroSection

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} [TopologicalSpace N] [ChartedSpace H N] in
/-- Pulling a map back by the bundle projection preserves and reflects differentiability at a
point. This holds even at the boundary, since fixing the fibre coordinate in the preferred
trivialization gives a differentiable local section through any point. -/
theorem mdifferentiableAt_comp_proj_iff {g : B → N} {z : TotalSpace F V} :
    MDifferentiableAt (IB.prod 𝓘(𝕜, F)) I (g ∘ TotalSpace.proj) z ↔
      MDifferentiableAt IB I g z.proj := by
  refine ⟨fun hg ↦ ?_, fun hg ↦ hg.comp _ (mdifferentiableAt_proj V)⟩
  let e := FiberBundle.trivializationAt F V z.proj
  have hz : z.proj ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  let s := fun x ↦ e.toOpenPartialHomeomorph.symm (x, (e z).2)
  have he : s z.proj = z := e.symm_apply_mk_proj (e.mem_source.mpr hz)
  have hπ : TotalSpace.proj ∘ s =ᶠ[𝓝 z.proj] id := by
    filter_upwards [e.open_baseSet.mem_nhds hz] with x hx using e.proj_symm_apply' hx
  have hs : MDifferentiableAt IB (IB.prod 𝓘(𝕜, F)) s z.proj := by
    rw [mdifferentiableAt_totalSpace_iff, he]
    refine ⟨mdifferentiableAt_id.congr_of_eventuallyEq hπ,
      (mdifferentiableAt_const (c := (e z).2)).congr_of_eventuallyEq ?_⟩
    filter_upwards [e.open_baseSet.mem_nhds hz] with x hx
    simpa only using congrArg Prod.snd (e.apply_symm_apply' (x := (e z).2) hx)
  exact (hg.comp_of_eq z.proj hs he).congr_of_eventuallyEq (hπ.symm.fun_comp g)

variable [IsManifold IB n B] [IsManifold (IB.prod 𝓘(𝕜, F)) n (TotalSpace F V)]

/-- The projection of a fibre bundle is a submersion, with the model fibre as complement: in the
preferred charts of the total space and of the base, it is the first projection. -/
theorem isSubmersionOfComplement_proj :
    Manifold.IsSubmersionOfComplement F (IB.prod 𝓘(𝕜, F)) IB n (π F V) := by
  refine Manifold.isSubmersionOfComplement_iff.mpr fun p ↦ ?_
  refine .mk_of_continuousAt (FiberBundle.continuous_proj F V).continuousAt
    (ContinuousLinearEquiv.refl 𝕜 (EB × F)) (chartAt _ p) (chartAt HB p.proj)
    (mem_chart_source _ p) (mem_chart_source HB p.proj) (IsManifold.chart_mem_maximalAtlas p)
    (IsManifold.chart_mem_maximalAtlas p.proj) ?_
  intro y hy
  rw [← extChartAt, ← extChartAt] at *
  simp only [Function.comp_apply, proj_extChartAt_symm p hy, ContinuousLinearEquiv.refl_apply,
    (extChartAt IB p.proj).right_inv (fst_mem_extChartAt_target p hy)]

/-- The projection of a fibre bundle is a submersion. -/
theorem isSubmersion_proj : Manifold.IsSubmersion (IB.prod 𝓘(𝕜, F)) IB n (π F V) :=
  isSubmersionOfComplement_proj.isSubmersion

/-- **The derivative of the bundle projection in a preferred chart.** Composed with the derivative
of the inverse of a preferred chart of the total space, the derivative of the projection is the
derivative of the inverse base chart applied to the first coordinate. -/
theorem mfderiv_proj_comp_mfderivWithin_extChartAt_symm [IsManifold IB 1 B]
    [IsManifold (IB.prod 𝓘(𝕜, F)) 1 (TotalSpace F V)] (p : TotalSpace F V) {y : EB × F}
    (hy : y ∈ (extChartAt (IB.prod 𝓘(𝕜, F)) p).target) :
    mfderiv (IB.prod 𝓘(𝕜, F)) IB (π F V) ((extChartAt (IB.prod 𝓘(𝕜, F)) p).symm y) ∘L
        mfderivWithin 𝓘(𝕜, EB × F) (IB.prod 𝓘(𝕜, F)) (extChartAt (IB.prod 𝓘(𝕜, F)) p).symm
          (range (IB.prod 𝓘(𝕜, F))) y =
      mfderivWithin 𝓘(𝕜, EB) IB (extChartAt IB p.proj).symm (range IB) y.1 ∘L
        ContinuousLinearMap.fst 𝕜 EB F := by
  have huniq : UniqueDiffWithinAt 𝕜 (range (IB.prod 𝓘(𝕜, F))) y :=
    (IB.prod 𝓘(𝕜, F)).uniqueDiffOn y (extChartAt_target_subset_range p hy)
  have hproj : π F V ∘ (extChartAt (IB.prod 𝓘(𝕜, F)) p).symm
      =ᶠ[𝓝[range (IB.prod 𝓘(𝕜, F))] y] (extChartAt IB p.proj).symm ∘ Prod.fst := by
    filter_upwards [extChartAt_target_mem_nhdsWithin_of_mem hy] with y' hy'
    exact proj_extChartAt_symm p hy'
  rw [← mfderiv_comp_mfderivWithin y
      ((contMDiff_proj V _).mdifferentiableAt one_ne_zero)
      (mdifferentiableWithinAt_extChartAt_symm hy) huniq.uniqueMDiffWithinAt,
    hproj.mfderivWithin_eq (proj_extChartAt_symm p hy),
    mfderivWithin_comp y (u := range IB)
      (mdifferentiableWithinAt_extChartAt_symm (fst_mem_extChartAt_target p hy))
      differentiableWithinAt_fst.mdifferentiableWithinAt ?_ huniq.uniqueMDiffWithinAt,
    mfderivWithin_eq_fderivWithin, fderivWithin_fst huniq]
  · -- The tangent spaces of the model spaces are the model spaces themselves.
    rfl
  · intro y' hy'
    rw [ModelWithCorners.range_prod] at hy'
    exact hy'.1

/-- **The derivative of the bundle projection is the first projection.** Tangent vectors at a
point `p` of the total space are read in the preferred chart at `p`, as pairs of a base and a fibre
coordinate, and tangent vectors of the base in the chart at `p.proj`; in these coordinates the
derivative of the projection keeps the base coordinate. -/
theorem mfderiv_proj (p : TotalSpace F V) :
    mfderiv (IB.prod 𝓘(𝕜, F)) IB (π F V) p = ContinuousLinearMap.fst 𝕜 EB F := by
  refine HasMFDerivAt.mfderiv ⟨(FiberBundle.continuous_proj F V).continuousAt, ?_⟩
  have hy := mem_extChartAt_target (I := IB.prod 𝓘(𝕜, F)) p
  -- In the preferred charts the projection is the first projection of the model.
  refine (hasFDerivAt_fst (𝕜 := 𝕜) (E := EB) (F := F)).hasFDerivWithinAt.congr_of_eventuallyEq
    ?_ ?_
  · filter_upwards [extChartAt_target_mem_nhdsWithin_of_mem hy] with y hy
    simp only [writtenInExtChartAt, Function.comp_apply, proj_extChartAt_symm p hy,
      (extChartAt IB p.proj).right_inv (fst_mem_extChartAt_target p hy)]
  · simp only [writtenInExtChartAt, Function.comp_apply, proj_extChartAt_symm p hy,
      (extChartAt IB p.proj).right_inv (fst_mem_extChartAt_target p hy)]

/-- The derivative of the bundle projection sends a tangent vector of the total space, read in the
preferred chart as a pair of a base and a fibre coordinate, to its base coordinate. -/
theorem mfderiv_proj_apply (p : TotalSpace F V) (v : TangentSpace (IB.prod 𝓘(𝕜, F)) p) :
    mfderiv (IB.prod 𝓘(𝕜, F)) IB (π F V) p v = v.1 := by
  rw [mfderiv_proj]
  -- The tangent spaces are the type synonyms `EB × F` and `EB` of the models.
  exact congrFun (ContinuousLinearMap.coe_fst' (R := 𝕜) (M₁ := EB) (M₂ := F)) v

/-- The derivative of the projection of a fibre bundle is surjective at every point of the total
space: every tangent vector of the base lifts to a tangent vector of the total space. -/
theorem mfderiv_proj_surjective (p : TotalSpace F V) :
    Function.Surjective (mfderiv (IB.prod 𝓘(𝕜, F)) IB (π F V) p) := by
  rw [mfderiv_proj]
  exact fun v ↦ ⟨(v, 0), rfl⟩

/-- A self-map `g` of the total space covering the identity of the base commutes with the
derivative of the projection: `dπ_{g z} ∘ dg_z = dπ_z`. -/
theorem mfderiv_proj_comp_mfderiv_of_proj_eq {g : TotalSpace F V → TotalSpace F V}
    {z : TotalSpace F V} (hg : MDifferentiableAt (IB.prod 𝓘(𝕜, F)) (IB.prod 𝓘(𝕜, F)) g z)
    (hproj : ∀ p, (g p).proj = p.proj) :
    mfderiv (IB.prod 𝓘(𝕜, F)) IB (π F V) (g z) ∘L mfderiv (IB.prod 𝓘(𝕜, F)) (IB.prod 𝓘(𝕜, F)) g z =
      mfderiv (IB.prod 𝓘(𝕜, F)) IB (π F V) z := by
  have hπg : π F V ∘ g = π F V := funext hproj
  rw [← mfderiv_comp z ((contMDiff_proj V (g z)).mdifferentiableAt one_ne_zero) hg, hπg]

/-- The derivative of a section `s` of the bundle (`π ∘ s = id`) is a right inverse of the
derivative of the projection: `dπ_{s b} ∘ ds_b = id`. -/
theorem mfderiv_proj_comp_mfderiv_of_proj_comp_eq_id {s : B → TotalSpace F V} {b : B}
    (hs : MDifferentiableAt IB (IB.prod 𝓘(𝕜, F)) s b) (hπs : π F V ∘ s = id) :
    mfderiv (IB.prod 𝓘(𝕜, F)) IB (π F V) (s b) ∘L mfderiv IB (IB.prod 𝓘(𝕜, F)) s b =
      ContinuousLinearMap.id 𝕜 (TangentSpace IB b) := by
  rw [← mfderiv_comp b ((contMDiff_proj V (s b)).mdifferentiableAt one_ne_zero) hs, hπs,
    mfderiv_id]

/-- A section `s` of the bundle (`π ∘ s = id`) has injective derivative at every point where it is
differentiable. -/
theorem mfderiv_injective_of_proj_comp_eq_id {s : B → TotalSpace F V} {b : B}
    (hs : MDifferentiableAt IB (IB.prod 𝓘(𝕜, F)) s b) (hπs : π F V ∘ s = id) :
    Function.Injective (mfderiv IB (IB.prod 𝓘(𝕜, F)) s b) :=
  TauCeti.mfderiv_injective_of_leftInverse
    ((contMDiff_proj V (s b)).mdifferentiableAt one_ne_zero) hs (congrFun hπs)

end Bundle
