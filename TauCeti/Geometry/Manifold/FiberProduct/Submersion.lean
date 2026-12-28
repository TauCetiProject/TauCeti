/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberProduct.Manifold
public import TauCeti.Geometry.Manifold.Submersion.Split

import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.IsManifold.Basic

/-!
# Submersions and immersions under transverse base change

Any `C^n` submersion (`1 ≤ n`) is transverse to every map in either factor
(`TauCeti.transverse_of_isSubmersion_right`, `TauCeti.transverse_of_isSubmersion_left`), and so is
any map whose differential is surjective at the relevant point
(`TauCeti.transverse_of_surjective_mfderiv_right`).

For transverse maps `f : X → N` and `g : Y → N`, the projections from the equal-value
subtype have tangent images `df⁻¹(range dg)` and `dg⁻¹(range df)`, respectively.
Consequently the projection to `X` is a submersion when `g` is a submersion, and the
projection to `Y` is a submersion when `f` is. Likewise the projection to `X` has injective
differential wherever `g` does, so it is an immersion when `g` is
(`TauCeti.isImmersion_fst_transverseFiberProduct`), and symmetrically for the projection to `Y`
(`TauCeti.isImmersion_snd_transverseFiberProduct`). These results use the previously constructed
transverse fibre-product atlas and its inherited topology, including for an empty fibre
product. No Hausdorff or countability assumptions are needed.

In particular a submersion `g : Y → N` has a pullback along every `C^n` map `f : X → N`, the
manifold `X ×_N Y` of dimension `dim X + dim Y - dim N`
(`Manifold.IsSubmersion.pullbackChartedSpace`), embedded in `X × Y`. Its projection to `X` is a
submersion (`Manifold.IsSubmersion.isSubmersion_fst_pullback`), and for `m ≤ n` a map into it is
`C^m` exactly when its two components are (`Manifold.IsSubmersion.contMDiff_pullback_iff`). As for
the transverse atlas, `X`, `Y` and `N` are finite-dimensional real `C^n` manifolds without boundary.

A submersion `f : X → N` is also transverse to itself, so the pairs of points of `X` with
the same image under `f` form a manifold `X ×_N X` of dimension `2 dim X - dim N`
(`Manifold.IsSubmersion.fiberPairsChartedSpace`), embedded in `X × X`
(`Manifold.IsSubmersion.isSmoothEmbedding_coe_fiberPairs`), and its second projection is a
submersion (`Manifold.IsSubmersion.isSubmersion_snd_fiberPairs`).

The tangent-image formulas also apply when neither map is a submersion. In them the
explicit `tangentSpaceCast` identifies the two target tangent spaces at a pair with
`f x = g y`. Transversality to `g` at a point depends only on the germ of the map there
(`Filter.EventuallyEq.sup_range_mfderiv_tangentSpaceCast_eq_top_iff`).

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer (2013),
  Theorem 6.30 (transverse preimages) and Theorem 4.12 (submersion normal form).
-/

public section

open Function Module Set
open scoped Manifold ContDiff

namespace TauCeti

section Transversality

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {EX HX X EY HY Y EN HN N : Type*}
  [NormedAddCommGroup EX] [NormedSpace 𝕜 EX] [TopologicalSpace HX]
  [NormedAddCommGroup EY] [NormedSpace 𝕜 EY] [TopologicalSpace HY]
  [NormedAddCommGroup EN] [NormedSpace 𝕜 EN] [TopologicalSpace HN]
  {IX : ModelWithCorners 𝕜 EX HX} {IY : ModelWithCorners 𝕜 EY HY}
  {IN : ModelWithCorners 𝕜 EN HN}
  [TopologicalSpace X] [ChartedSpace HX X]
  [TopologicalSpace Y] [ChartedSpace HY Y]
  [TopologicalSpace N] [ChartedSpace HN N]
  {n : ℕ∞ω}

/-- Every map `f : X → N` is transverse to a map `g : Y → N` in the second factor at a pair `p`
where the differential of `g` is surjective. -/
theorem transverse_of_surjective_mfderiv_right (f : X → N) {g : Y → N} (p : X × Y)
    (hg : Surjective (mfderiv IY IN g p.2)) :
    (mfderiv IX IN f p.1).range ⊔
      (((tangentSpaceCast IN (g p.2) (f p.1)).toContinuousLinearMap).comp
        (mfderiv IY IN g p.2)).range = ⊤ := by
  have hr : (((tangentSpaceCast IN (g p.2) (f p.1)).toContinuousLinearMap).comp
      (mfderiv IY IN g p.2)).range = ⊤ :=
    LinearMap.range_eq_top.2 ((tangentSpaceCast IN (g p.2) (f p.1)).surjective.comp hg)
  rw [hr, sup_top_eq]

/-- Every map `f : X → N` is transverse to a `C^n` submersion `g : Y → N` (`1 ≤ n`) in the
second factor. -/
theorem transverse_of_isSubmersion_right {f : X → N} {g : Y → N}
    (hn : 1 ≤ n) (hg : Manifold.IsSubmersion IY IN n g) (p : X × Y) :
    (mfderiv IX IN f p.1).range ⊔
      (((tangentSpaceCast IN (g p.2) (f p.1)).toContinuousLinearMap).comp
        (mfderiv IY IN g p.2)).range = ⊤ :=
  transverse_of_surjective_mfderiv_right f p
    (hg.surjective_mfderiv (ne_of_gt (zero_lt_one.trans_le hn)) p.2)

/-- Every `C^n` submersion `f : X → N` (`1 ≤ n`) is transverse to any map `g : Y → N` in the
first factor. -/
theorem transverse_of_isSubmersion_left {f : X → N} {g : Y → N}
    (hn : 1 ≤ n) (hf : Manifold.IsSubmersion IX IN n f) (p : X × Y) :
    (mfderiv IX IN f p.1).range ⊔
      (((tangentSpaceCast IN (g p.2) (f p.1)).toContinuousLinearMap).comp
        (mfderiv IY IN g p.2)).range = ⊤ := by
  rw [LinearMap.range_eq_top.2 (hf.surjective_mfderiv (ne_of_gt (zero_lt_one.trans_le hn)) p.1),
    top_sup_eq]

/-- Transversality of a map to `g` at a point depends only on the germ of the map there. -/
theorem _root_.Filter.EventuallyEq.sup_range_mfderiv_tangentSpaceCast_eq_top_iff {h f : X → N}
    {x : X} (hx : h =ᶠ[nhds x] f) {g : Y → N} {y : Y} :
    (mfderiv IX IN h x).range ⊔
        (((tangentSpaceCast IN (g y) (h x)).toContinuousLinearMap).comp
          (mfderiv IY IN g y)).range = ⊤ ↔
      (mfderiv IX IN f x).range ⊔
        (((tangentSpaceCast IN (g y) (f x)).toContinuousLinearMap).comp
          (mfderiv IY IN g y)).range = ⊤ := by
  rw [hx.mfderiv_eq, hx.eq_of_nhds,
    show (tangentSpaceCast IN (f x) (f x)).toContinuousLinearMap.comp (mfderiv IX IN f x) =
      mfderiv IX IN f x from ContinuousLinearMap.ext fun v ↦ TauCeti.tangentSpaceCast_self _]

end Transversality

section BaseChange

variable {EX HX X EY HY Y EN HN N : Type*}
  [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
  [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace HY]
  [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
  {IX : ModelWithCorners ℝ EX HX} {IY : ModelWithCorners ℝ EY HY}
  {IN : ModelWithCorners ℝ EN HN}
  [TopologicalSpace X] [ChartedSpace HX X]
  [TopologicalSpace Y] [ChartedSpace HY Y]
  [TopologicalSpace N] [ChartedSpace HN N]
  {n : ℕ∞ω} [IsManifold IX n X] [IsManifold IY n Y] [IsManifold IN n N]
  [IX.Boundaryless] [IY.Boundaryless] [IN.Boundaryless]
  [FiniteDimensional ℝ EX] [FiniteDimensional ℝ EY] [FiniteDimensional ℝ EN]
  {f : X → N} {g : Y → N}
  (hn : 1 ≤ n) (hf : ContMDiff IX IN n f) (hg : ContMDiff IY IN n g)
  (htrans : ∀ p : X × Y, f p.1 = g p.2 →
    (mfderiv IX IN f p.1).range ⊔
      (((tangentSpaceCast IN (g p.2) (f p.1)).toContinuousLinearMap).comp
        (mfderiv IY IN g p.2)).range = ⊤)

/-- The image of the first projection's differential consists exactly of vectors whose
image under `df` lies in the image of `dg`, after identifying the target tangent spaces. -/
theorem range_mfderiv_fst_transverseFiberProduct :
    letI := transverseFiberProductChartedSpace hn hf hg htrans
    ∀ p : {p : X × Y // f p.1 = g p.2},
      (mfderiv 𝓘(ℝ, Fin (finrank ℝ EX + finrank ℝ EY - finrank ℝ EN) → ℝ) IX
        (fun q : {p : X × Y // f p.1 = g p.2} ↦ q.val.1) p).range =
      ((((tangentSpaceCast IN (g p.val.2) (f p.val.1)).toContinuousLinearMap).comp
        (mfderiv IY IN g p.val.2)).range).comap (mfderiv IX IN f p.val.1).toLinearMap := by
  let := transverseFiberProductChartedSpace hn hf hg htrans
  have hn0 : n ≠ 0 := ne_of_gt (zero_lt_one.trans_le hn)
  have : IsManifold IX 1 X := .of_le hn
  have : IsManifold IY 1 Y := .of_le hn
  have hi := isSmoothEmbedding_coe_transverseFiberProduct hn hf hg htrans
  intro p
  have hd := mfderiv_comp p mdifferentiableAt_fst
    (hi.contMDiff p |>.mdifferentiableAt hn0)
  simp only [Function.comp_def, mfderiv_fst] at hd
  ext v
  constructor
  · rintro ⟨u, rfl⟩
    have hu := (mem_range_mfderiv_coe_transverseFiberProduct_iff hn hf hg htrans p
      (mfderiv _ _ Subtype.val p u)).1 ⟨u, rfl⟩
    rw [hd]
    exact ⟨(mfderiv _ (IX.prod IY) Subtype.val p u).2, hu.symm⟩
  · rintro ⟨w, hw⟩
    obtain ⟨u, hu⟩ := (mem_range_mfderiv_coe_transverseFiberProduct_iff
      hn hf hg htrans p (v, w)).2 hw.symm
    refine ⟨u, ?_⟩
    rw [hd]
    exact congrArg Prod.fst hu

/-- The image of the second projection's differential consists exactly of vectors whose
image under `dg` (transported to the other target tangent space) lies in the image of `df`. -/
theorem range_mfderiv_snd_transverseFiberProduct :
    letI := transverseFiberProductChartedSpace hn hf hg htrans
    ∀ p : {p : X × Y // f p.1 = g p.2},
      (mfderiv 𝓘(ℝ, Fin (finrank ℝ EX + finrank ℝ EY - finrank ℝ EN) → ℝ) IY
        (fun q : {p : X × Y // f p.1 = g p.2} ↦ q.val.2) p).range =
      (mfderiv IX IN f p.val.1).range.comap
        (((tangentSpaceCast IN (g p.val.2) (f p.val.1)).toContinuousLinearMap).comp
          (mfderiv IY IN g p.val.2)).toLinearMap := by
  let := transverseFiberProductChartedSpace hn hf hg htrans
  have hn0 : n ≠ 0 := ne_of_gt (zero_lt_one.trans_le hn)
  have : IsManifold IX 1 X := .of_le hn
  have : IsManifold IY 1 Y := .of_le hn
  have hi := isSmoothEmbedding_coe_transverseFiberProduct hn hf hg htrans
  intro p
  have hd := mfderiv_comp p mdifferentiableAt_snd
    (hi.contMDiff p |>.mdifferentiableAt hn0)
  simp only [Function.comp_def, mfderiv_snd] at hd
  ext w
  constructor
  · rintro ⟨u, rfl⟩
    have hu := (mem_range_mfderiv_coe_transverseFiberProduct_iff hn hf hg htrans p
      (mfderiv _ _ Subtype.val p u)).1 ⟨u, rfl⟩
    rw [hd]
    exact ⟨(mfderiv _ (IX.prod IY) Subtype.val p u).1, hu⟩
  · rintro ⟨v, hv⟩
    obtain ⟨u, hu⟩ := (mem_range_mfderiv_coe_transverseFiberProduct_iff
      hn hf hg htrans p (v, w)).2 hv
    refine ⟨u, ?_⟩
    rw [hd]
    exact congrArg Prod.snd hu

/-- Base change preserves submersions: the first projection of the transverse fibre product
is a submersion if the map from the second factor is a submersion. -/
theorem isSubmersion_fst_transverseFiberProduct (hgs : Manifold.IsSubmersion IY IN n g) :
    letI := transverseFiberProductChartedSpace hn hf hg htrans
    Manifold.IsSubmersion
      𝓘(ℝ, Fin (finrank ℝ EX + finrank ℝ EY - finrank ℝ EN) → ℝ) IX n
      (fun p : {p : X × Y // f p.1 = g p.2} ↦ p.val.1) := by
  let := transverseFiberProductChartedSpace hn hf hg htrans
  have := isManifold_transverseFiberProduct hn hf hg htrans
  have hp := (isSmoothEmbedding_coe_transverseFiberProduct hn hf hg htrans).contMDiff.fst
  apply (hp.isSubmersionOfComplement_of_surjective_mfderiv hn ?_).isSubmersion
  intro p
  apply LinearMap.range_eq_top.mp
  rw [range_mfderiv_fst_transverseFiberProduct hn hf hg htrans]
  have hs := (tangentSpaceCast IN (g p.val.2) (f p.val.1)).surjective.comp
    (hgs.surjective_mfderiv (ne_of_gt (zero_lt_one.trans_le hn)) p.val.2)
  have hr : (((tangentSpaceCast IN (g p.val.2) (f p.val.1)).toContinuousLinearMap).comp
      (mfderiv IY IN g p.val.2)).range = ⊤ := LinearMap.range_eq_top.2 hs
  rw [hr, Submodule.comap_top]

/-- Base change preserves submersions: the second projection of the transverse fibre product
is a submersion if the map from the first factor is a submersion. -/
theorem isSubmersion_snd_transverseFiberProduct (hfs : Manifold.IsSubmersion IX IN n f) :
    letI := transverseFiberProductChartedSpace hn hf hg htrans
    Manifold.IsSubmersion
      𝓘(ℝ, Fin (finrank ℝ EX + finrank ℝ EY - finrank ℝ EN) → ℝ) IY n
      (fun p : {p : X × Y // f p.1 = g p.2} ↦ p.val.2) := by
  let := transverseFiberProductChartedSpace hn hf hg htrans
  have := isManifold_transverseFiberProduct hn hf hg htrans
  have hp := (isSmoothEmbedding_coe_transverseFiberProduct hn hf hg htrans).contMDiff.snd
  apply (hp.isSubmersionOfComplement_of_surjective_mfderiv hn ?_).isSubmersion
  intro p
  apply LinearMap.range_eq_top.mp
  rw [range_mfderiv_snd_transverseFiberProduct hn hf hg htrans,
    LinearMap.range_eq_top.2
      (hfs.surjective_mfderiv (ne_of_gt (zero_lt_one.trans_le hn)) p.val.1), Submodule.comap_top]

/-- Base change preserves injectivity of differentials: the differential of the first projection
of the transverse fibre product at `p` is injective if the differential of `g` at `p.2` is. -/
theorem injective_mfderiv_fst_transverseFiberProduct :
    letI := transverseFiberProductChartedSpace hn hf hg htrans
    ∀ p : {p : X × Y // f p.1 = g p.2}, Injective (mfderiv IY IN g p.val.2) →
      Injective (mfderiv 𝓘(ℝ, Fin (finrank ℝ EX + finrank ℝ EY - finrank ℝ EN) → ℝ) IX
        (fun q : {p : X × Y // f p.1 = g p.2} ↦ q.val.1) p) := by
  let := transverseFiberProductChartedSpace hn hf hg htrans
  intro p hgi
  refine (injective_iff_map_eq_zero _).2 fun ξ hξ ↦
    eq_zero_of_mfderiv_transverseFiberProduct hn hf hg htrans p ξ hξ ?_
  have hfg :=
    mfderiv_comp_mfderiv_fst_eq_mfderiv_comp_mfderiv_snd_transverseFiberProduct hn hf hg htrans p ξ
  rw [hξ, map_zero, eq_comm, map_eq_zero_iff _ (tangentSpaceCast IN _ _).injective] at hfg
  exact (injective_iff_map_eq_zero _).1 hgi _ hfg

/-- Base change preserves immersions: the first projection of the transverse fibre product is an
immersion if `g` has injective differential at the second component of every point of the fibre
product, for instance if `g` is an immersion. -/
theorem isImmersion_fst_transverseFiberProduct
    (hgi : ∀ p : {p : X × Y // f p.1 = g p.2}, Injective (mfderiv IY IN g p.val.2)) :
    letI := transverseFiberProductChartedSpace hn hf hg htrans
    Manifold.IsImmersion
      𝓘(ℝ, Fin (finrank ℝ EX + finrank ℝ EY - finrank ℝ EN) → ℝ) IX n
      (fun p : {p : X × Y // f p.1 = g p.2} ↦ p.val.1) := by
  let := transverseFiberProductChartedSpace hn hf hg htrans
  have := isManifold_transverseFiberProduct hn hf hg htrans
  exact (isSmoothEmbedding_coe_transverseFiberProduct hn hf hg htrans).contMDiff.fst
    |>.isImmersion_of_injective_mfderiv hn
      fun p ↦ injective_mfderiv_fst_transverseFiberProduct hn hf hg htrans p (hgi p)

/-- Base change preserves injectivity of differentials: the differential of the second projection
of the transverse fibre product at `p` is injective if the differential of `f` at `p.1` is. -/
theorem injective_mfderiv_snd_transverseFiberProduct :
    letI := transverseFiberProductChartedSpace hn hf hg htrans
    ∀ p : {p : X × Y // f p.1 = g p.2}, Injective (mfderiv IX IN f p.val.1) →
      Injective (mfderiv 𝓘(ℝ, Fin (finrank ℝ EX + finrank ℝ EY - finrank ℝ EN) → ℝ) IY
        (fun q : {p : X × Y // f p.1 = g p.2} ↦ q.val.2) p) := by
  let := transverseFiberProductChartedSpace hn hf hg htrans
  intro p hfi
  refine (injective_iff_map_eq_zero _).2 fun ξ hξ ↦
    eq_zero_of_mfderiv_transverseFiberProduct hn hf hg htrans p ξ ?_ hξ
  have hfg :=
    mfderiv_comp_mfderiv_fst_eq_mfderiv_comp_mfderiv_snd_transverseFiberProduct hn hf hg htrans p ξ
  rw [hξ, map_zero, map_zero] at hfg
  exact (injective_iff_map_eq_zero _).1 hfi _ hfg

/-- Base change preserves immersions: the second projection of the transverse fibre product is an
immersion if `f` has injective differential at the first component of every point of the fibre
product, for instance if `f` is an immersion. -/
theorem isImmersion_snd_transverseFiberProduct
    (hfi : ∀ p : {p : X × Y // f p.1 = g p.2}, Injective (mfderiv IX IN f p.val.1)) :
    letI := transverseFiberProductChartedSpace hn hf hg htrans
    Manifold.IsImmersion
      𝓘(ℝ, Fin (finrank ℝ EX + finrank ℝ EY - finrank ℝ EN) → ℝ) IY n
      (fun p : {p : X × Y // f p.1 = g p.2} ↦ p.val.2) := by
  let := transverseFiberProductChartedSpace hn hf hg htrans
  have := isManifold_transverseFiberProduct hn hf hg htrans
  exact (isSmoothEmbedding_coe_transverseFiberProduct hn hf hg htrans).contMDiff.snd
    |>.isImmersion_of_injective_mfderiv hn
      fun p ↦ injective_mfderiv_snd_transverseFiberProduct hn hf hg htrans p (hfi p)

end BaseChange

end TauCeti

/-! ### The pullback of a submersion -/

namespace Manifold.IsSubmersion

variable {EX HX X EY HY Y EN HN N : Type*}
  [NormedAddCommGroup EX] [NormedSpace ℝ EX] [FiniteDimensional ℝ EX] [TopologicalSpace HX]
  {IX : ModelWithCorners ℝ EX HX} [IX.Boundaryless]
  [NormedAddCommGroup EY] [NormedSpace ℝ EY] [FiniteDimensional ℝ EY] [TopologicalSpace HY]
  {IY : ModelWithCorners ℝ EY HY} [IY.Boundaryless]
  [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN] [TopologicalSpace HN]
  {IN : ModelWithCorners ℝ EN HN} [IN.Boundaryless]
  [TopologicalSpace X] [ChartedSpace HX X] [TopologicalSpace Y] [ChartedSpace HY Y]
  [TopologicalSpace N] [ChartedSpace HN N]
  {n : ℕ∞ω} [IsManifold IX n X] [IsManifold IY n Y] [IsManifold IN n N] {f : X → N} {g : Y → N}
  (hn : 1 ≤ n) (hg : IsSubmersion IY IN n g) (hf : ContMDiff IX IN n f)

/-- The `C^n` manifold atlas on the fibre product `X ×_N Y` of a `C^n` map `f : X → N` and a
submersion `g : Y → N`. It is not a global instance. -/
@[instance_reducible]
noncomputable def pullbackChartedSpace :
    ChartedSpace (Fin (finrank ℝ EX + finrank ℝ EY - finrank ℝ EN) → ℝ)
      {z : X × Y // f z.1 = g z.2} :=
  TauCeti.transverseFiberProductChartedSpace hn hf hg.contMDiff
    (fun z _ ↦ TauCeti.transverse_of_isSubmersion_right hn hg z)

/-- The atlas on the pullback of a submersion is the transverse fibre-product atlas. -/
theorem pullbackChartedSpace_eq :
    hg.pullbackChartedSpace hn hf = TauCeti.transverseFiberProductChartedSpace hn hf hg.contMDiff
      (fun z _ ↦ TauCeti.transverse_of_isSubmersion_right hn hg z) :=
  (rfl)

/-- The pullback of a submersion is a `C^n` manifold of dimension `dim X + dim Y - dim N`. -/
theorem isManifold_pullback :
    letI := hg.pullbackChartedSpace hn hf
    IsManifold 𝓘(ℝ, Fin (finrank ℝ EX + finrank ℝ EY - finrank ℝ EN) → ℝ) n
      {z : X × Y // f z.1 = g z.2} :=
  TauCeti.isManifold_transverseFiberProduct hn hf hg.contMDiff
    (fun z _ ↦ TauCeti.transverse_of_isSubmersion_right hn hg z)

/-- The inclusion of the pullback of a submersion into `X × Y` is a `C^n` embedding. -/
theorem isSmoothEmbedding_coe_pullback :
    letI := hg.pullbackChartedSpace hn hf
    IsSmoothEmbedding 𝓘(ℝ, Fin (finrank ℝ EX + finrank ℝ EY - finrank ℝ EN) → ℝ) (IX.prod IY) n
      (Subtype.val : {z : X × Y // f z.1 = g z.2} → X × Y) :=
  TauCeti.isSmoothEmbedding_coe_transverseFiberProduct hn hf hg.contMDiff
    (fun z _ ↦ TauCeti.transverse_of_isSubmersion_right hn hg z)

/-- **The pullback of a submersion is a submersion**: the projection `X ×_N Y → X`. -/
theorem isSubmersion_fst_pullback :
    letI := hg.pullbackChartedSpace hn hf
    IsSubmersion 𝓘(ℝ, Fin (finrank ℝ EX + finrank ℝ EY - finrank ℝ EN) → ℝ) IX n
      (fun z : {z : X × Y // f z.1 = g z.2} ↦ z.val.1) :=
  TauCeti.isSubmersion_fst_transverseFiberProduct hn hf hg.contMDiff
    (fun z _ ↦ TauCeti.transverse_of_isSubmersion_right hn hg z) hg

/-- **The universal property of the pullback of a submersion.** A map into `X ×_N Y` is `C^m`, for
`m ≤ n`, exactly when its two components are. -/
theorem contMDiff_pullback_iff {EW HW W : Type*} [NormedAddCommGroup EW] [NormedSpace ℝ EW]
    [TopologicalSpace HW] {IW : ModelWithCorners ℝ EW HW} [TopologicalSpace W] [ChartedSpace HW W]
    {m : ℕ∞ω} (hm : m ≤ n) {h : W → {z : X × Y // f z.1 = g z.2}} :
    letI := hg.pullbackChartedSpace hn hf
    ContMDiff IW 𝓘(ℝ, Fin (finrank ℝ EX + finrank ℝ EY - finrank ℝ EN) → ℝ) m h ↔
      ContMDiff IW IX m (fun w ↦ (h w).val.1) ∧ ContMDiff IW IY m (fun w ↦ (h w).val.2) := by
  let := hg.pullbackChartedSpace hn hf
  have := hg.isManifold_pullback hn hf
  rw [((hg.isSmoothEmbedding_coe_pullback hn hf).of_le hm).contMDiff_iff_comp, contMDiff_prod_iff]
  rfl

end Manifold.IsSubmersion

/-! ### Pairs of points in the same fibre of a submersion -/

namespace Manifold.IsSubmersion

variable {EX HX X EN HN N : Type*}
  [NormedAddCommGroup EX] [NormedSpace ℝ EX] [FiniteDimensional ℝ EX] [TopologicalSpace HX]
  {IX : ModelWithCorners ℝ EX HX} [IX.Boundaryless]
  [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN] [TopologicalSpace HN]
  {IN : ModelWithCorners ℝ EN HN} [IN.Boundaryless]
  [TopologicalSpace X] [ChartedSpace HX X] [TopologicalSpace N] [ChartedSpace HN N]
  {n : ℕ∞ω} [IsManifold IX n X] [IsManifold IN n N] {f : X → N}
  (hn : 1 ≤ n) (hf : IsSubmersion IX IN n f)

/-- The `C^n` manifold atlas on the pairs of points with the same image under a submersion `f`,
the transverse fibre product `X ×_N X` of `f` with itself. It is not a global instance. -/
@[instance_reducible]
noncomputable def fiberPairsChartedSpace :
    ChartedSpace (Fin (finrank ℝ EX + finrank ℝ EX - finrank ℝ EN) → ℝ)
      {z : X × X // f z.1 = f z.2} :=
  TauCeti.transverseFiberProductChartedSpace hn hf.contMDiff hf.contMDiff
    (fun z _ ↦ TauCeti.transverse_of_isSubmersion_left hn hf z)

/-- The atlas on the pairs of points in the same fibre of a submersion is the transverse
fibre-product atlas of the submersion with itself. -/
theorem fiberPairsChartedSpace_eq :
    hf.fiberPairsChartedSpace hn = TauCeti.transverseFiberProductChartedSpace hn hf.contMDiff
      hf.contMDiff (fun z _ ↦ TauCeti.transverse_of_isSubmersion_left hn hf z) :=
  (rfl)

/-- The pairs of points in the same fibre of a submersion form a `C^n` manifold of dimension
`2 dim X - dim N`. -/
theorem isManifold_fiberPairs :
    letI := hf.fiberPairsChartedSpace hn
    IsManifold 𝓘(ℝ, Fin (finrank ℝ EX + finrank ℝ EX - finrank ℝ EN) → ℝ) n
      {z : X × X // f z.1 = f z.2} :=
  TauCeti.isManifold_transverseFiberProduct hn hf.contMDiff hf.contMDiff
    (fun z _ ↦ TauCeti.transverse_of_isSubmersion_left hn hf z)

/-- The inclusion of the pairs of points in the same fibre of a submersion into `X × X` is a
`C^n` embedding. A map into `X ×_N X` is therefore `C^n` exactly when its two components are
(`Manifold.IsSmoothEmbedding.contMDiff_iff_comp`). -/
theorem isSmoothEmbedding_coe_fiberPairs :
    letI := hf.fiberPairsChartedSpace hn
    IsSmoothEmbedding 𝓘(ℝ, Fin (finrank ℝ EX + finrank ℝ EX - finrank ℝ EN) → ℝ) (IX.prod IX) n
      (Subtype.val : {z : X × X // f z.1 = f z.2} → X × X) :=
  TauCeti.isSmoothEmbedding_coe_transverseFiberProduct hn hf.contMDiff hf.contMDiff
    (fun z _ ↦ TauCeti.transverse_of_isSubmersion_left hn hf z)

/-- The second projection from the pairs of points in the same fibre of a submersion is a `C^n`
submersion. -/
theorem isSubmersion_snd_fiberPairs :
    letI := hf.fiberPairsChartedSpace hn
    IsSubmersion 𝓘(ℝ, Fin (finrank ℝ EX + finrank ℝ EX - finrank ℝ EN) → ℝ) IX n
      (fun z : {z : X × X // f z.1 = f z.2} ↦ z.val.2) :=
  TauCeti.isSubmersion_snd_transverseFiberProduct hn hf.contMDiff hf.contMDiff
    (fun z _ ↦ TauCeti.transverse_of_isSubmersion_left hn hf z) hf

end Manifold.IsSubmersion
