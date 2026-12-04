/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import TauCeti.Geometry.Manifold.Foliation.Leaf
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.Distribution.FlatChart
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.LinearAlgebra.Projection.ProdEquiv

/-!
# Foliation charts and plaques

A foliation chart of a foliation `F` of rank `k` is a chart `φ : U → P × Q` onto a product
`A × B` of a convex set `A ⊆ P` with a set `B ⊆ Q`, whose differential carries the tangent space
of `F` at every point of `U` onto the horizontal subspace `P × {0}`. Here `P` has dimension `k`,
the leaf dimension, and `Q` the codimension of `F`. The plaques of the chart are the slices
`φ⁻¹(A × {v})`, and the second coordinate `y ↦ (φ y).2` is its transverse projection. Foliation
charts are the local building blocks of the holonomy of a foliation: leafwise paths are slid along
plaques from one chart to the next.

The usual definition asks for a product of open balls; a convex horizontal factor is what the
plaque argument uses, and it also admits global linear charts such as `(x, y) ↦ (x, y - θx)` for
the lines of slope `θ` in `ℝ²`, whose target is all of `ℝ × ℝ`. The charts constructed here
through every point do have a ball, centred at the image of the point, as target.

## Main definitions

* `TauCeti.Foliation.IsFoliationChart F φ`: the partial diffeomorphism `φ : M → P × Q` is a
  foliation chart of `F`.
* `PartialDiffeomorph.plaque φ v`: the plaque of `φ` at the transverse coordinate `v`, the points
  of the source of `φ` whose second coordinate is `v`.

## Main results

* `TauCeti.Foliation.IsFoliationChart.sameLeaf_of_snd_eq`: two points of the domain of a
  foliation chart with the same transverse coordinate lie on the same leaf, so that every plaque
  lies in one leaf (`TauCeti.Foliation.IsFoliationChart.sameLeaf_of_mem_plaque`).
* `TauCeti.Foliation.IsFoliationChart.snd_eq_of_mdifferentiableOn_of_tangent`: a curve tangent to
  `F` which stays in the domain of a foliation chart keeps a constant transverse coordinate, so it
  stays in one plaque (`TauCeti.Foliation.IsFoliationChart.mapsTo_plaque_of_tangent`).
* `TauCeti.Foliation.exists_isFoliationChart_of_map_mfderiv_eq_ker_snd`: a chart flattening `F`
  onto the horizontal subspace restricts to a foliation chart about any point of its domain.
* `TauCeti.Foliation.exists_isFoliationChart`: on a finite-dimensional manifold with
  boundaryless model, every point lies in the domain of a foliation chart whose target is a ball.
* `TauCeti.Foliation.isFoliationChart_ofSubmodule`: a linear equivalence carrying `S` onto the
  horizontal subspace is a global foliation chart of the foliation by the translates of `S`.

## References

* Yu. A. Kordyukov, *Noncommutative geometry of foliations*, J. K-Theory 2 (2008), 219–327,
  Section 2 (foliated charts and plaques).
* A. Candel, L. Conlon, *Foliations I*, AMS GSM 23 (2000), Chapter 1.
* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer GTM 218 (2013), Chapter 19.
-/

public section

noncomputable section

open Set Module
open TauCeti.Manifold
open scoped Manifold ContDiff

namespace PartialDiffeomorph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q]
  [NormedSpace ℝ Q] {m : ℕ∞ω}

/-- The plaque of `φ : M → P × Q` at the transverse coordinate `v`: the points of the source of
`φ` whose second coordinate is `v`. For a foliation chart these are the slices `φ⁻¹(A × {v})`, see
`plaque_eq_of_target_eq_prod`. -/
def plaque (φ : PartialDiffeomorph I 𝓘(ℝ, P × Q) M (P × Q) m) (v : Q) : Set M :=
  {y | y ∈ φ.source ∧ (φ y).2 = v}

/-- A point lies in the plaque of `φ` at `v` when it lies in the source of `φ` and its second
coordinate is `v`. -/
@[simp]
theorem mem_plaque {φ : PartialDiffeomorph I 𝓘(ℝ, P × Q) M (P × Q) m} {v : Q} {y : M} :
    y ∈ φ.plaque v ↔ y ∈ φ.source ∧ (φ y).2 = v :=
  Iff.rfl

variable {φ : PartialDiffeomorph I 𝓘(ℝ, P × Q) M (P × Q) m}

/-- Plaques lie in the source of the chart. -/
theorem plaque_subset_source (v : Q) : φ.plaque v ⊆ φ.source := fun _ hy ↦ hy.1

/-- A point of the source of `φ` lies in the plaque at its own second coordinate. -/
theorem mem_plaque_snd {y : M} (hy : y ∈ φ.source) : y ∈ φ.plaque (φ y).2 := ⟨hy, rfl⟩

open Function in
/-- Plaques at different transverse coordinates are disjoint. -/
theorem pairwise_disjoint_plaque : Pairwise (Disjoint on φ.plaque) := fun _ _ hvw ↦
  disjoint_left.2 fun _ hy hy' ↦ hvw (hy.2.symm.trans hy'.2)

/-- The plaques of `φ` cover its source. -/
theorem iUnion_plaque : ⋃ v, φ.plaque v = φ.source :=
  Subset.antisymm (iUnion_subset plaque_subset_source) fun _ hy ↦
    mem_iUnion.2 ⟨_, mem_plaque_snd hy⟩

/-- When the target of `φ` is a product `A ×ˢ B`, the plaque at `v` is the slice `φ⁻¹(A × {v})`. -/
theorem plaque_eq_of_target_eq_prod {A : Set P} {B : Set Q} (h : φ.target = A ×ˢ B) (v : Q) :
    φ.plaque v = φ.source ∩ φ ⁻¹' (A ×ˢ {v}) := by
  ext y
  refine ⟨fun hy ↦ ⟨hy.1, (h ▸ φ.map_source hy.1 : φ y ∈ A ×ˢ B).1, hy.2⟩, fun hy ↦ ⟨hy.1, hy.2.2⟩⟩

/-- The image of the plaque of `φ` at `v` is the part of the target with second coordinate `v`. -/
theorem image_plaque (v : Q) : φ '' φ.plaque v = φ.target ∩ Prod.snd ⁻¹' {v} := by
  ext w
  refine ⟨?_, fun ⟨hw, hv⟩ ↦ ⟨φ.symm w, ⟨φ.map_target hw, ?_⟩, φ.right_inv hw⟩⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨φ.map_source hy.1, hy.2⟩
  · -- `φ.right_inv` is stated for the coercion of `φ.toPartialEquiv`, which is that of `φ`.
    exact (congrArg Prod.snd (φ.right_inv hw)).trans hv

end PartialDiffeomorph

namespace TauCeti

namespace Foliation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {n : ℕ∞ω}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {k : ℕ} [IsManifold I (n + 1) M]
  {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q]
  [NormedSpace ℝ Q] {m : ℕ∞ω}

/-- The partial diffeomorphism `φ : M → P × Q` is a foliation chart of the foliation `F`: its target
is a product `A ×ˢ B` with `A` convex, and at every point of its source its differential carries
the tangent space of `F` onto the horizontal subspace `P × {0}`. The plaques of `φ` are the sets of
points of its source with a given second coordinate, see `PartialDiffeomorph.plaque`. -/
structure IsFoliationChart (F : Foliation I n M k)
    (φ : PartialDiffeomorph I 𝓘(ℝ, P × Q) M (P × Q) m) : Prop where
  /-- The target of the chart is a product of a convex horizontal factor with a transverse
  factor. -/
  exists_target_eq_prod : ∃ (A : Set P) (B : Set Q), Convex ℝ A ∧ φ.target = A ×ˢ B
  /-- The differential of the chart carries the tangent space of the foliation onto the
  horizontal subspace. -/
  map_mfderiv_distribution : ∀ y ∈ φ.source,
    (F.distribution y).map (mfderiv I 𝓘(ℝ, P × Q) φ y).toLinearMap =
      LinearMap.ker (LinearMap.snd ℝ P Q)

namespace IsFoliationChart

variable {F : Foliation I n M k} {φ : PartialDiffeomorph I 𝓘(ℝ, P × Q) M (P × Q) m}

/-- The differential of the inverse of a foliation chart carries horizontal vectors to tangent
vectors of the foliation. -/
theorem mfderiv_symm_apply_mem (hφ : F.IsFoliationChart φ) (hm : m ≠ 0) {w : P × Q}
    (hw : w ∈ φ.target) {v : P × Q} (hv : v.2 = 0) :
    mfderiv 𝓘(ℝ, P × Q) I φ.symm w v ∈ F.distribution (φ.symm w) := by
  obtain ⟨y, hy, rfl⟩ : ∃ y ∈ φ.source, φ y = w := ⟨φ.symm w, φ.map_target hw, φ.right_inv hw⟩
  have h := φ.map_mfderiv_eq_comap_mfderivWithin_symm hm F.distribution hy
  rw [hφ.map_mfderiv_distribution y hy, φ.symm.mfderivWithin_source (φ.map_source hy)] at h
  have hv' : v ∈ LinearMap.ker (LinearMap.snd ℝ P Q) := LinearMap.mem_ker.2 hv
  rw [h] at hv'
  exact Submodule.mem_comap.1 hv'

/-- **Plaques lie in leaves.** Two points of the domain of a foliation chart with the same
transverse coordinate lie on the same leaf. -/
theorem sameLeaf_of_snd_eq (hφ : F.IsFoliationChart φ) (hm : 1 ≤ m) {y z : M}
    (hy : y ∈ φ.source) (hz : z ∈ φ.source) (h : (φ y).2 = (φ z).2) : F.SameLeaf y z := by
  have hm0 : m ≠ 0 := (zero_lt_one.trans_le hm).ne'
  obtain ⟨A, B, hA, htarget⟩ := hφ.exists_target_eq_prod
  have hyt : φ y ∈ A ×ˢ B := htarget ▸ φ.map_source hy
  have hzt : φ z ∈ A ×ˢ B := htarget ▸ φ.map_source hz
  -- The points are joined by the preimage of a curve tangent to `F`: the horizontal segment from
  -- `φ y` to the point of the plaque of `φ y` above `(φ z).1`.
  set c : ℝ → P × Q := fun t ↦ ((φ y).1 + t • ((φ z).1 - (φ y).1), (φ y).2) with hc_def
  have hc : ContDiff ℝ 1 c :=
    (contDiff_const.add (contDiff_id.smul contDiff_const)).prodMk contDiff_const
  have hcmaps : MapsTo c (Icc 0 1) φ.target := fun t ht ↦
    htarget ▸ ⟨hA.add_smul_sub_mem hyt.1 hzt.1 ht, hyt.2⟩
  have hderiv (t : ℝ) : HasDerivAt c ((φ z).1 - (φ y).1, 0) t := by
    have h₁ := ((hasDerivAt_id t).smul_const ((φ z).1 - (φ y).1)).const_add (φ y).1
    rw [one_smul] at h₁
    exact h₁.prodMk (hasDerivAt_const t (φ y).2)
  refine JoinedByTangentCurve.sameLeaf <| joinedByTangentCurve_iff.mpr
    ⟨φ.symm ∘ c, ((φ.symm.contMDiffOn.of_le hm).comp hc.contMDiff.contMDiffOn hcmaps), ?_, ?_, ?_⟩
  · intro t ht
    rw [curveVelocityWithin_map (φ.symm.mdifferentiableAt hm0 (hcmaps ht))
      (uniqueDiffOn_Icc zero_lt_one t ht)
      (hc.contMDiff.mdifferentiable one_ne_zero t).mdifferentiableWithinAt,
      curveVelocityWithin_eq_derivWithin,
      (hderiv t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]
    exact hφ.mfderiv_symm_apply_mem hm0 (hcmaps ht) rfl
  · simp [hc_def, φ.left_inv hy]
  · simp [hc_def, h, φ.left_inv hz]

/-- **Plaques lie in leaves.** Two points of the same plaque of a foliation chart lie on the same
leaf. -/
theorem sameLeaf_of_mem_plaque (hφ : F.IsFoliationChart φ) (hm : 1 ≤ m) {v : Q} {y z : M}
    (hy : y ∈ φ.plaque v) (hz : z ∈ φ.plaque v) : F.SameLeaf y z :=
  hφ.sameLeaf_of_snd_eq hm hy.1 hz.1 (hy.2.trans hz.2.symm)

/-- **A leafwise path in a chart stays in one plaque.** A curve which is differentiable on a
compact interval, tangent to the foliation there, and stays in the domain of a foliation chart has
a constant transverse coordinate. -/
theorem snd_eq_of_mdifferentiableOn_of_tangent (hφ : F.IsFoliationChart φ) (hm : m ≠ 0)
    {γ : ℝ → M} {a b s t : ℝ} (hγ : MDifferentiableOn 𝓘(ℝ, ℝ) I γ (Icc a b))
    (htan : ∀ u ∈ Icc a b, curveVelocityWithin I γ (Icc a b) u ∈ F.distribution (γ u))
    (hsrc : MapsTo γ (Icc a b) φ.source) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    (φ (γ s)).2 = (φ (γ t)).2 := by
  obtain hab | hab := (hs.1.trans hs.2).lt_or_eq
  · -- The transverse coordinate `Prod.snd ∘ φ ∘ γ` has zero derivative on `[a, b]`.
    have hg : DifferentiableOn ℝ (φ ∘ γ) (Icc a b) :=
      mdifferentiableOn_iff_differentiableOn.1 ((φ.mdifferentiableOn hm).comp hγ hsrc)
    have hconst := constant_of_derivWithin_zero
      ((ContinuousLinearMap.snd ℝ P Q).differentiable.comp_differentiableOn hg) (fun u hu ↦ ?_)
    · exact (hconst s hs).trans (hconst t ht).symm
    have hu' : u ∈ Icc a b := Ico_subset_Icc_self hu
    have hud : UniqueDiffWithinAt ℝ (Icc a b) u := uniqueDiffOn_Icc hab u hu'
    rw [((ContinuousLinearMap.snd ℝ P Q).hasFDerivAt.comp_hasDerivWithinAt u
      (hg u hu').hasDerivWithinAt).derivWithin hud, ← curveVelocityWithin_eq_derivWithin,
      curveVelocityWithin_map (φ.mdifferentiableAt hm (hsrc hu')) hud (hγ u hu')]
    have hmem := Submodule.mem_map_of_mem (f := (mfderiv I 𝓘(ℝ, P × Q) φ (γ u)).toLinearMap)
      (htan u hu')
    rw [hφ.map_mfderiv_distribution _ (hsrc hu')] at hmem
    -- The tangent space of `P × Q` is `P × Q`, on which `ContinuousLinearMap.snd` and
    -- `LinearMap.snd` are both `Prod.snd`.
    exact LinearMap.mem_ker.1 hmem
  · have hs' : s = a := le_antisymm (hab ▸ hs.2) hs.1
    have ht' : t = a := le_antisymm (hab ▸ ht.2) ht.1
    rw [hs', ht']

/-- **A leafwise path in a chart stays in one plaque.** A curve which is differentiable on a
compact interval `[a, b]`, tangent to the foliation there, and stays in the domain of a foliation
chart maps `[a, b]` into the plaque of its starting point. -/
theorem mapsTo_plaque_of_tangent (hφ : F.IsFoliationChart φ) (hm : m ≠ 0)
    {γ : ℝ → M} {a b : ℝ} (hγ : MDifferentiableOn 𝓘(ℝ, ℝ) I γ (Icc a b))
    (htan : ∀ u ∈ Icc a b, curveVelocityWithin I γ (Icc a b) u ∈ F.distribution (γ u))
    (hsrc : MapsTo γ (Icc a b) φ.source) :
    MapsTo γ (Icc a b) (φ.plaque (φ (γ a)).2) := fun _ hs ↦
  ⟨hsrc hs, hφ.snd_eq_of_mdifferentiableOn_of_tangent hm hγ htan hsrc hs
    (left_mem_Icc.2 (hs.1.trans hs.2))⟩

end IsFoliationChart

/-- A partial diffeomorphism `Φ : M → P × Q` whose differential carries the tangent space of `F`
onto the horizontal subspace `P × {0}` throughout its source restricts, around any point `x` of its
source, to a foliation chart of `F` whose target is a ball centred at `Φ x`. -/
theorem exists_isFoliationChart_of_map_mfderiv_eq_ker_snd (F : Foliation I n M k)
    (Φ : PartialDiffeomorph I 𝓘(ℝ, P × Q) M (P × Q) m)
    (hΦ : ∀ y ∈ Φ.source, (F.distribution y).map (mfderiv I 𝓘(ℝ, P × Q) Φ y).toLinearMap =
      LinearMap.ker (LinearMap.snd ℝ P Q))
    {x : M} (hx : x ∈ Φ.source) :
    ∃ (φ : PartialDiffeomorph I 𝓘(ℝ, P × Q) M (P × Q) m) (r : ℝ), F.IsFoliationChart φ ∧
      x ∈ φ.source ∧ 0 < r ∧ φ.target = Metric.ball (φ x) r ∧ φ.source ⊆ Φ.source ∧
        (φ : M → P × Q) = Φ := by
  -- Restrict to the preimage of a ball about `Φ x` inside the target of `Φ`.
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 Φ.open_target (Φ x) (Φ.map_source hx)
  have hs : IsOpen (Φ.source ∩ Φ ⁻¹' Metric.ball (Φ x) r) :=
    Φ.contMDiffOn.continuousOn.isOpen_inter_preimage Φ.open_source Metric.isOpen_ball
  let φ := Φ.restrOpen _ hs
  have hφsrc : φ.source = Φ.source ∩ (Φ.source ∩ Φ ⁻¹' Metric.ball (Φ x) r) :=
    Φ.restrOpen_source hs
  have hφ : (φ : M → P × Q) = Φ := Φ.coe_restrOpen hs
  have htarget : φ.target = Metric.ball (φ x) r := by
    ext w
    simp only [φ, PartialDiffeomorph.restrOpen_target, PartialDiffeomorph.coe_restrOpen,
      mem_inter_iff, mem_preimage]
    refine ⟨fun ⟨hw, _, hw'⟩ ↦ ?_, fun hw ↦ ⟨hball hw, Φ.map_target (hball hw), ?_⟩⟩
    · rwa [Φ.right_inv hw] at hw'
    · rwa [Φ.right_inv (hball hw)]
  have hsub : φ.source ⊆ Φ.source := fun y hy ↦ (hφsrc ▸ hy).1
  refine ⟨φ, r, ⟨⟨Metric.ball (φ x).1 r, Metric.ball (φ x).2 r, convex_ball _ _, ?_⟩,
    fun y hy ↦ hφ ▸ hΦ y (hsub hy)⟩, hφsrc ▸ ⟨hx, hx, Metric.mem_ball_self hr⟩, hr, htarget,
    hsub, hφ⟩
  rw [htarget, ball_prod_same]

/-- **Foliation charts exist.** On a manifold modelled on a finite-dimensional real space without
boundary, every point `x` lies in the domain of a `C^m` foliation chart of a `C^n` foliation `F`
of rank `k`, for `1 ≤ m ≤ n`, with values in any product `P × Q` where `P` has the leaf dimension
`k` and `P × Q` has the dimension of the model (so `Q` has the codimension); its target is a ball
centred at the image of `x`. -/
theorem exists_isFoliationChart [FiniteDimensional ℝ E] [I.Boundaryless] [FiniteDimensional ℝ P]
    [FiniteDimensional ℝ Q] (F : Foliation I n M k) {m : ℕ∞} (hm : 1 ≤ m) (hmn : (m : ℕ∞ω) ≤ n)
    (hP : finrank ℝ P = k) (hPQ : finrank ℝ P + finrank ℝ Q = finrank ℝ E) (x : M) :
    ∃ (φ : PartialDiffeomorph I 𝓘(ℝ, P × Q) M (P × Q) m) (r : ℝ),
      F.IsFoliationChart φ ∧ x ∈ φ.source ∧ 0 < r ∧ φ.target = Metric.ball (φ x) r := by
  have : IsManifold I 1 M := .of_le (n := n + 1) le_add_self
  have : IsManifold I m M := .of_le (n := n + 1) (hmn.trans le_self_add)
  have : IsManifold I ((m : ℕ∞ω) + 1) M := .of_le (n := n + 1) (by gcongr)
  have hm0 : (m : ℕ∞ω) ≠ 0 := (zero_lt_one.trans_le (by exact_mod_cast hm : (1 : ℕ∞ω) ≤ m)).ne'
  -- A flat chart `e` at `x`, carrying the tangent spaces of `F` onto a fixed subspace `W`.
  obtain ⟨e, W, he, hxe, hW, hflat⟩ := F.isInvolutiveDistribution.exists_flatChart hm
    (by gcongr) (F.isContMDiffDistribution.of_le hmn)
    (BoundarylessManifold.isInteriorPoint (I := I) (x := x))
  -- A linear equivalence `L` carrying `W` onto the horizontal subspace of `P × Q`.
  obtain ⟨L₀, hL₀⟩ := W.exists_linearEquiv_map_eq_ker_snd (hW.trans hP.symm) hPQ
  let L : E ≃L[ℝ] P × Q := L₀.toContinuousLinearEquiv
  have hLW : W.map (L : E →L[ℝ] P × Q).toLinearMap = LinearMap.ker (LinearMap.snd ℝ P Q) := by
    rwa [← LinearEquiv.coe_toContinuousLinearEquiv L₀] at hL₀
  -- The flat chart followed by `L`, as a partial diffeomorphism to `P × Q`.
  let Φ₁ := e.toPartialDiffeomorphOfMemMaximalAtlas he
  have hΦ₁ : (Φ₁ : M → E) = I ∘ e :=
    funext (OpenPartialHomeomorph.toPartialDiffeomorphOfMemMaximalAtlas_apply (I := I) e he)
  let Φ := Φ₁.trans (L.toPartialDiffeomorph (n := m))
  have hΦsrc : Φ.source = e.source := by
    simp [Φ, Φ₁]
  have hL (w : E) : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, P × Q) (L.toPartialDiffeomorph (n := m)) w =
      (L : E →L[ℝ] P × Q) := by
    rw [ContinuousLinearEquiv.coe_toPartialDiffeomorph, mfderiv_eq_fderiv]
    exact L.fderiv
  -- The differential of `Φ` is `L` after that of the flat chart.
  have hΦ (y : M) (hy : y ∈ Φ.source) :
      (F.distribution y).map (mfderiv I 𝓘(ℝ, P × Q) Φ y).toLinearMap =
        LinearMap.ker (LinearMap.snd ℝ P Q) := by
    rw [PartialDiffeomorph.mfderiv_trans _ _ hm0 hy, hL, hΦ₁]
    -- The linear map underlying a composite of continuous linear maps is the composite.
    exact (Submodule.map_comp _ _ (F.distribution y)).trans
      ((congrArg _ (hflat y (hΦsrc ▸ hy))).trans hLW)
  obtain ⟨φ, r, hφ, hxφ, hr, htarget, -⟩ :=
    exists_isFoliationChart_of_map_mfderiv_eq_ker_snd F Φ hΦ (hΦsrc ▸ hxe)
  exact ⟨φ, r, hφ, hxφ, hr, htarget⟩

/-- **Linear foliation charts.** A linear equivalence `L : E ≃ P × Q` carrying the subspace `S`
onto the horizontal subspace `P × {0}` is a foliation chart, defined on all of `E`, of the
foliation of `E` by the translates of `S`. -/
theorem isFoliationChart_ofSubmodule (S : Submodule ℝ E) [FiniteDimensional ℝ S] (hn : 1 ≤ n)
    (L : E ≃L[ℝ] P × Q) (hL : S.map (L : E →L[ℝ] P × Q).toLinearMap =
      LinearMap.ker (LinearMap.snd ℝ P Q)) :
    (ofSubmodule S hn).IsFoliationChart (L.toPartialDiffeomorph (n := m)) where
  exists_target_eq_prod := ⟨univ, univ, convex_univ, by simp⟩
  map_mfderiv_distribution y _ := by
    rw [ofSubmodule_distribution, ContinuousLinearEquiv.coe_toPartialDiffeomorph,
      mfderiv_eq_fderiv, L.fderiv]
    -- The tangent spaces of `E` and `P × Q` are `E` and `P × Q`, so this is `hL`.
    exact hL

end Foliation

end TauCeti
