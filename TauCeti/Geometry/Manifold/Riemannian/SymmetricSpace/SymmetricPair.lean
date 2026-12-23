/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.SymmetricPair
public import TauCeti.Geometry.Manifold.Riemannian.LieGroup.ReductiveComplement
public import TauCeti.Geometry.Manifold.Riemannian.SymmetricSpace.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Action

/-!
# The Riemannian symmetric space of a symmetric pair

Let `(G, K, σ)` be a symmetric pair (`TauCeti.Lie.IsSymmetricPair`), with `𝔭 = ker (dσ + 1)` and
base point `o = [1]` of `G ⧸ K`.

For **every** `G`-invariant Riemannian metric on `G ⧸ K`, the symmetry `s : [g] ↦ [σ g]` is an
isometry: `s ∘ g = σ g ∘ s` reduces this to the point `o`, where `ds = -1`. So `s` is a symmetry at
`o`, its conjugates by elements of `G` are symmetries at the other points, and `G ⧸ K` is a
Riemannian symmetric space
(`TauCeti.Lie.IsSymmetricPair.isRiemannianSymmetricSpace_of_inner_mfderiv_smul`).

Through `dπ_1 : 𝔭 ≃ T_o(G ⧸ K)`, the `G`-invariant metrics on `G ⧸ K` are those of the
`Ad(K)`-invariant inner products on `𝔭` (`TauCeti.Lie.IsSymmetricPair.invariantMetric`). As in
`Subgroup.reductiveHomogeneousMetric`, an inner product on `𝔭` is given as a bilinear form on the
Lie algebra whose properties are only required on `𝔭`.

## Main definitions

* `TauCeti.Lie.IsSymmetricPair.symmetryIsometry`: the symmetry `[g] ↦ [σ g]` as an isometry.
* `TauCeti.Lie.IsSymmetricPair.invariantMetric`: the `G`-invariant metric on `G ⧸ K` of an
  `Ad(K)`-invariant inner product on `𝔭`.

## Main results

* `TauCeti.Lie.IsSymmetricPair.isSymmetryAt_symmetryIsometry` and
  `TauCeti.Lie.IsSymmetricPair.isRiemannianSymmetricSpace_of_inner_mfderiv_smul`: `G ⧸ K` is a
  Riemannian symmetric space for every `G`-invariant metric.
* `TauCeti.Lie.IsSymmetricPair.invariantMetric_inner_tangentEquiv` and
  `TauCeti.Lie.IsSymmetricPair.eq_invariantMetric`: the metric of an inner product on `𝔭` has that
  value at `o`, and is the only `G`-invariant metric which does.
* `TauCeti.Lie.IsSymmetricPair.isRiemannianSymmetricSpace_invariantMetric` and
  `TauCeti.Lie.IsSymmetricPair.completeSpace_invariantMetric`: with that metric, `G ⧸ K` is a
  Riemannian symmetric space and is complete.

## References

* S. Helgason, *Differential Geometry, Lie Groups, and Symmetric Spaces*, Academic Press (1978),
  Chapter IV.
* J.-H. Eschenburg, *Lecture Notes on Symmetric Spaces*, §3.
-/

public section

noncomputable section

open Bundle Function Manifold
open scoped ContDiff Manifold

namespace TauCeti.Lie.IsSymmetricPair

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
  ContMDiffMul.boundarylessManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  {σ : G ≃ₜ* G} {K : Subgroup G} (h : IsSymmetricPair I σ K)

/-! ### Invariant metrics are symmetric -/

/-- **The symmetry `[g] ↦ [σ g]` preserves every `G`-invariant metric on `G ⧸ K`.** -/
theorem inner_mfderiv_symmetry :
    letI := Subgroup.quotientChartedSpaceOfIsClosed I h.isClosed
    ∀ [RiemannianBundle
        (fun x : G ⧸ K ↦ TangentSpace 𝓘(ℝ, Subgroup.QuotientModelSpace I K) x)],
      (∀ (g : G) (x : G ⧸ K) (v w : TangentSpace 𝓘(ℝ, Subgroup.QuotientModelSpace I K) x),
        inner ℝ (mfderiv 𝓘(ℝ, Subgroup.QuotientModelSpace I K)
            𝓘(ℝ, Subgroup.QuotientModelSpace I K) (g • ·) x v)
          (mfderiv 𝓘(ℝ, Subgroup.QuotientModelSpace I K)
            𝓘(ℝ, Subgroup.QuotientModelSpace I K) (g • ·) x w) = inner ℝ v w) →
      ∀ (x : G ⧸ K) (v w : TangentSpace 𝓘(ℝ, Subgroup.QuotientModelSpace I K) x),
        inner ℝ (mfderiv 𝓘(ℝ, Subgroup.QuotientModelSpace I K)
            𝓘(ℝ, Subgroup.QuotientModelSpace I K) h.symmetry x v)
          (mfderiv 𝓘(ℝ, Subgroup.QuotientModelSpace I K)
            𝓘(ℝ, Subgroup.QuotientModelSpace I K) h.symmetry x w) = inner ℝ v w := by
  let _ := Subgroup.quotientChartedSpaceOfIsClosed I h.isClosed
  intro _ hm x v w
  have := Subgroup.contMDiffConstSMul_quotientOfIsClosed (I := I) h.isClosed
  obtain ⟨g, rfl⟩ : ∃ g : G, g • ((1 : G) : G ⧸ K) = x := MulAction.exists_smul_eq G _ x
  -- `v` and `w` are translates by `g` of tangent vectors at the base point.
  let Φ := RiemannianIsometry.constSMul g (hm g)
  have hsurj (v : TangentSpace 𝓘(ℝ, Subgroup.QuotientModelSpace I K) (g • ((1 : G) : G ⧸ K))) :
      ∃ u, mfderiv 𝓘(ℝ, Subgroup.QuotientModelSpace I K) 𝓘(ℝ, Subgroup.QuotientModelSpace I K)
        (g • ·) ((1 : G) : G ⧸ K) u = v := by
    obtain ⟨u, hu⟩ := Φ.isLocalRiemannianIsometry.mfderiv_surjective ((1 : G) : G ⧸ K) v
    -- The type of the differential mentions the map, so `coe_constSMul` is applied in the model.
    exact ⟨u, (congrArg (fun f : G ⧸ K → G ⧸ K ↦
      (mfderiv 𝓘(ℝ, Subgroup.QuotientModelSpace I K) 𝓘(ℝ, Subgroup.QuotientModelSpace I K) f
        ((1 : G) : G ⧸ K) u : Subgroup.QuotientModelSpace I K))
      RiemannianIsometry.coe_constSMul).symm.trans hu⟩
  obtain ⟨v, rfl⟩ := hsurj v
  obtain ⟨w, rfl⟩ := hsurj w
  have hs (y : G ⧸ K) := h.symmetry.contMDiff.mdifferentiableAt (x := y) (by simp)
  have ht (a : G) (y : G ⧸ K) : MDifferentiableAt 𝓘(ℝ, Subgroup.QuotientModelSpace I K)
      𝓘(ℝ, Subgroup.QuotientModelSpace I K) (a • ·) y :=
    (contMDiff_const_smul (n := ∞) a).mdifferentiableAt (by simp)
  -- The symmetry intertwines translation by `g` with translation by `σ g`.
  have hcomp : ⇑h.symmetry ∘ (g • ·) = (σ g • ·) ∘ ⇑h.symmetry :=
    funext fun y ↦ h.symmetry_smul g y
  have key (u : TangentSpace 𝓘(ℝ, Subgroup.QuotientModelSpace I K) ((1 : G) : G ⧸ K)) :=
    (mfderiv_comp_apply ((1 : G) : G ⧸ K) (hs _) (ht g _) u).symm.trans
      ((congrArg (fun f : G ⧸ K → G ⧸ K ↦ (mfderiv 𝓘(ℝ, Subgroup.QuotientModelSpace I K)
        𝓘(ℝ, Subgroup.QuotientModelSpace I K) f ((1 : G) : G ⧸ K) u :
          Subgroup.QuotientModelSpace I K)) hcomp).trans
        (mfderiv_comp_apply ((1 : G) : G ⧸ K) (ht (σ g) _) (hs _) u))
  rw [hm g, inner_tangentSpace_congr (I := 𝓘(ℝ, Subgroup.QuotientModelSpace I K))
    (h.symmetry_smul g _) (key v) (key w), hm (σ g),
    inner_tangentSpace_congr (I := 𝓘(ℝ, Subgroup.QuotientModelSpace I K)) h.symmetry_mk_one
      (h.mfderiv_symmetry_mk_one v) (h.mfderiv_symmetry_mk_one w), inner_neg_neg]

/-- **The symmetry `[g] ↦ [σ g]` as an isometry** of `G ⧸ K`, for a `G`-invariant metric. -/
def symmetryIsometry :
    letI := Subgroup.quotientChartedSpaceOfIsClosed I h.isClosed
    ∀ [RiemannianBundle
        (fun x : G ⧸ K ↦ TangentSpace 𝓘(ℝ, Subgroup.QuotientModelSpace I K) x)],
      (∀ (g : G) (x : G ⧸ K) (v w : TangentSpace 𝓘(ℝ, Subgroup.QuotientModelSpace I K) x),
        inner ℝ (mfderiv 𝓘(ℝ, Subgroup.QuotientModelSpace I K)
            𝓘(ℝ, Subgroup.QuotientModelSpace I K) (g • ·) x v)
          (mfderiv 𝓘(ℝ, Subgroup.QuotientModelSpace I K)
            𝓘(ℝ, Subgroup.QuotientModelSpace I K) (g • ·) x w) = inner ℝ v w) →
      Isom 𝓘(ℝ, Subgroup.QuotientModelSpace I K) (G ⧸ K) :=
  letI := Subgroup.quotientChartedSpaceOfIsClosed I h.isClosed
  fun hm ↦ ⟨h.symmetry, h.inner_mfderiv_symmetry hm⟩

/-- The isometry given by the symmetry `[g] ↦ [σ g]` is that map. -/
@[simp]
theorem coe_symmetryIsometry :
    letI := Subgroup.quotientChartedSpaceOfIsClosed I h.isClosed
    ∀ [RiemannianBundle
        (fun x : G ⧸ K ↦ TangentSpace 𝓘(ℝ, Subgroup.QuotientModelSpace I K) x)]
      (hm : ∀ (g : G) (x : G ⧸ K)
        (v w : TangentSpace 𝓘(ℝ, Subgroup.QuotientModelSpace I K) x),
        inner ℝ (mfderiv 𝓘(ℝ, Subgroup.QuotientModelSpace I K)
            𝓘(ℝ, Subgroup.QuotientModelSpace I K) (g • ·) x v)
          (mfderiv 𝓘(ℝ, Subgroup.QuotientModelSpace I K)
            𝓘(ℝ, Subgroup.QuotientModelSpace I K) (g • ·) x w) = inner ℝ v w),
      ⇑(h.symmetryIsometry hm) = h.symmetry :=
  fun _ ↦ (rfl)

/-- **The isometry `[g] ↦ [σ g]` is a symmetry at the base point** of `G ⧸ K`. -/
theorem isSymmetryAt_symmetryIsometry :
    letI := Subgroup.quotientChartedSpaceOfIsClosed I h.isClosed
    ∀ [RiemannianBundle
        (fun x : G ⧸ K ↦ TangentSpace 𝓘(ℝ, Subgroup.QuotientModelSpace I K) x)]
      (hm : ∀ (g : G) (x : G ⧸ K)
        (v w : TangentSpace 𝓘(ℝ, Subgroup.QuotientModelSpace I K) x),
        inner ℝ (mfderiv 𝓘(ℝ, Subgroup.QuotientModelSpace I K)
            𝓘(ℝ, Subgroup.QuotientModelSpace I K) (g • ·) x v)
          (mfderiv 𝓘(ℝ, Subgroup.QuotientModelSpace I K)
            𝓘(ℝ, Subgroup.QuotientModelSpace I K) (g • ·) x w) = inner ℝ v w),
      (h.symmetryIsometry hm).IsSymmetryAt ((1 : G) : G ⧸ K) := by
  let _ := Subgroup.quotientChartedSpaceOfIsClosed I h.isClosed
  intro _ hm
  refine ⟨?_, ?_, ?_⟩
  · rw [coe_symmetryIsometry]
    exact h.involutive_symmetry
  · rw [coe_symmetryIsometry]
    exact h.symmetry_mk_one
  · rw [coe_symmetryIsometry]
    exact h.mfderiv_symmetry_mk_one

/-- **The homogeneous space of a symmetric pair is a Riemannian symmetric space for every
`G`-invariant metric.** The symmetry at `g · o` is `[x] ↦ [g σ(g⁻¹ x)]`. -/
theorem isRiemannianSymmetricSpace_of_inner_mfderiv_smul :
    letI := Subgroup.quotientChartedSpaceOfIsClosed I h.isClosed
    ∀ [RiemannianBundle
        (fun x : G ⧸ K ↦ TangentSpace 𝓘(ℝ, Subgroup.QuotientModelSpace I K) x)],
      (∀ (g : G) (x : G ⧸ K) (v w : TangentSpace 𝓘(ℝ, Subgroup.QuotientModelSpace I K) x),
        inner ℝ (mfderiv 𝓘(ℝ, Subgroup.QuotientModelSpace I K)
            𝓘(ℝ, Subgroup.QuotientModelSpace I K) (g • ·) x v)
          (mfderiv 𝓘(ℝ, Subgroup.QuotientModelSpace I K)
            𝓘(ℝ, Subgroup.QuotientModelSpace I K) (g • ·) x w) = inner ℝ v w) →
      IsRiemannianSymmetricSpace 𝓘(ℝ, Subgroup.QuotientModelSpace I K) (G ⧸ K) := by
  let _ := Subgroup.quotientChartedSpaceOfIsClosed I h.isClosed
  intro _ hm
  have := Subgroup.contMDiffConstSMul_quotientOfIsClosed (I := I) h.isClosed
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨g, rfl⟩ : ∃ g : G, g • ((1 : G) : G ⧸ K) = x := MulAction.exists_smul_eq G _ x
  have hs := (h.isSymmetryAt_symmetryIsometry hm).mul_mul_inv
    (RiemannianIsometry.constSMul g (hm g))
  rw [RiemannianIsometry.constSMul_apply] at hs
  exact ⟨_, hs⟩

/-! ### The metric of an inner product on `𝔭` -/

section InvariantMetric

/-- A bilinear form on the Lie algebra of left-invariant derivations, read on `T_1 G`. -/
private def tangentForm (β : LinearMap.BilinForm ℝ (LeftInvariantDerivation I G)) :
    TangentSpace I (1 : G) →L[ℝ] TangentSpace I (1 : G) →L[ℝ] ℝ :=
  haveI : FiniteDimensional ℝ (TangentSpace I (1 : G)) := inferInstanceAs (FiniteDimensional ℝ E)
  LinearMap.toContinuousBilinearMap (β.compl₁₂
    (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
      BoundarylessManifold.isInteriorPoint).symm.toLinearEquiv.toLinearMap
    (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
      BoundarylessManifold.isInteriorPoint).symm.toLinearEquiv.toLinearMap)

omit [I.Boundaryless] [T2Space G] in
private theorem tangentForm_apply (β : LinearMap.BilinForm ℝ (LeftInvariantDerivation I G))
    (X Y : LeftInvariantDerivation I G) :
    tangentForm β
      (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
        BoundarylessManifold.isInteriorPoint X)
      (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
        BoundarylessManifold.isInteriorPoint Y) = β X Y := by
  refine (LinearMap.toContinuousBilinearMap_apply _ _ _).trans ?_
  simp only [LinearMap.compl₁₂_apply, LinearEquiv.coe_toLinearMap, LieEquiv.coe_toLinearEquiv,
    LieEquiv.symm_apply_apply]

variable {β : LinearMap.BilinForm ℝ (LeftInvariantDerivation I G)}

variable (β) in
/-- **The `G`-invariant metric on `G ⧸ K` of an `Ad(K)`-invariant inner product on `𝔭`**, for a
symmetric pair `(G, K, σ)` with `𝔭 = ker (dσ + 1)`. The inner product is a bilinear form `β` on the
Lie algebra that is symmetric, positive definite and `Ad(K)`-invariant on `𝔭`. This is
`Subgroup.reductiveHomogeneousMetric` for the reductive complement `𝔭`. -/
def invariantMetric
    (hsymm : ∀ X ∈ (σ.lieEquiv I I).cartanP, ∀ Y ∈ (σ.lieEquiv I I).cartanP, β X Y = β Y X)
    (hpos : ∀ X ∈ (σ.lieEquiv I I).cartanP, X ≠ 0 → 0 < β X X)
    (hAd : ∀ k ∈ K, ∀ X ∈ (σ.lieEquiv I I).cartanP, ∀ Y ∈ (σ.lieEquiv I I).cartanP,
      β (Ad (I := I) k X) (Ad (I := I) k Y) = β X Y) :
    letI := Subgroup.quotientChartedSpaceOfIsClosed I h.isClosed
    haveI := Subgroup.isManifold_quotientOfIsClosed (I := I) h.isClosed
    ContMDiffRiemannianMetric 𝓘(ℝ, Subgroup.QuotientModelSpace I K) ∞
      (Subgroup.QuotientModelSpace I K)
      (fun x : G ⧸ K ↦ TangentSpace 𝓘(ℝ, Subgroup.QuotientModelSpace I K) x) :=
  Subgroup.reductiveHomogeneousMetric h.isClosed h.isCompl_map_cartanP_ker_mfderiv_quotientMk
    (b := tangentForm β)
    (by
      rintro _ ⟨X, hX, rfl⟩ _ ⟨Y, hY, rfl⟩
      exact (tangentForm_apply β X Y).trans
        ((hsymm X hX Y hY).trans (tangentForm_apply β Y X).symm))
    (by
      rintro _ ⟨X, hX, rfl⟩ hX0
      refine (hpos X hX ?_).trans_eq (tangentForm_apply β X X).symm
      rintro rfl
      exact hX0 (map_zero _))
    (fun _ hk _ ha ↦ h.adjointContinuousLinearMap_mem_map_cartanP hk ha)
    (by
      rintro k hk _ ⟨X, hX, rfl⟩ _ ⟨Y, hY, rfl⟩
      have hAdk (Z : LeftInvariantDerivation I G) :=
        (leftInvariantDerivationLieEquivGroupLieAlgebra_Ad (I := I) k Z).trans (tangentAd_apply k _)
      refine (congrArg₂ (fun a c ↦ tangentForm β a c) (hAdk X).symm (hAdk Y).symm).trans ?_
      exact (tangentForm_apply β _ _).trans
        ((hAd k hk X hX Y hY).trans (tangentForm_apply β X Y).symm))

variable
  {hsymm : ∀ X ∈ (σ.lieEquiv I I).cartanP, ∀ Y ∈ (σ.lieEquiv I I).cartanP, β X Y = β Y X}
  {hpos : ∀ X ∈ (σ.lieEquiv I I).cartanP, X ≠ 0 → 0 < β X X}
  {hAd : ∀ k ∈ K, ∀ X ∈ (σ.lieEquiv I I).cartanP, ∀ Y ∈ (σ.lieEquiv I I).cartanP,
    β (Ad (I := I) k X) (Ad (I := I) k Y) = β X Y}

/-- **`dπ_1 : 𝔭 → T_o(G ⧸ K)` is an isometry**: at the base point the invariant metric of an inner
product on `𝔭` is that inner product. -/
@[simp]
theorem invariantMetric_inner_tangentEquiv (X Y : (σ.lieEquiv I I).cartanP) :
    letI := Subgroup.quotientChartedSpaceOfIsClosed I h.isClosed
    haveI := Subgroup.isManifold_quotientOfIsClosed (I := I) h.isClosed
    (h.invariantMetric β hsymm hpos hAd).inner ((1 : G) : G ⧸ K) (h.tangentEquiv X)
      (h.tangentEquiv Y) = β X Y := by
  let _ := Subgroup.quotientChartedSpaceOfIsClosed I h.isClosed
  have := Subgroup.isManifold_quotientOfIsClosed (I := I) h.isClosed
  rw [tangentEquiv_apply, tangentEquiv_apply, invariantMetric,
    Subgroup.reductiveHomogeneousMetric_inner_mfderiv_quotientMk,
    ← leftInvariantDerivationLieEquivGroupLieAlgebra_apply,
    ← leftInvariantDerivationLieEquivGroupLieAlgebra_apply, tangentForm_apply]
  · exact ⟨X, X.property, leftInvariantDerivationLieEquivGroupLieAlgebra_apply _ _⟩
  · exact ⟨Y, Y.property, leftInvariantDerivationLieEquivGroupLieAlgebra_apply _ _⟩

/-- **`G` acts by isometries** of the invariant metric of an inner product on `𝔭`. -/
theorem invariantMetric_inner_mfderiv_smul (g : G) (x : G ⧸ K) :
    letI := Subgroup.quotientChartedSpaceOfIsClosed I h.isClosed
    haveI := Subgroup.isManifold_quotientOfIsClosed (I := I) h.isClosed
    ∀ v w : TangentSpace 𝓘(ℝ, Subgroup.QuotientModelSpace I K) x,
    (h.invariantMetric β hsymm hpos hAd).inner (g • x)
        (mfderiv 𝓘(ℝ, Subgroup.QuotientModelSpace I K) 𝓘(ℝ, Subgroup.QuotientModelSpace I K)
          (fun y : G ⧸ K ↦ g • y) x v)
        (mfderiv 𝓘(ℝ, Subgroup.QuotientModelSpace I K) 𝓘(ℝ, Subgroup.QuotientModelSpace I K)
          (fun y : G ⧸ K ↦ g • y) x w) =
      (h.invariantMetric β hsymm hpos hAd).inner x v w :=
  Subgroup.reductiveHomogeneousMetric_inner_mfderiv_smul g x

/-- **Uniqueness of the invariant metric**: a Riemannian metric on `G ⧸ K` for which `G` acts by
isometries, and whose value at the base point is the inner product `β` on `𝔭`, is
`TauCeti.Lie.IsSymmetricPair.invariantMetric`. -/
theorem eq_invariantMetric
    (hsymm : ∀ X ∈ (σ.lieEquiv I I).cartanP, ∀ Y ∈ (σ.lieEquiv I I).cartanP, β X Y = β Y X)
    (hpos : ∀ X ∈ (σ.lieEquiv I I).cartanP, X ≠ 0 → 0 < β X X)
    (hAd : ∀ k ∈ K, ∀ X ∈ (σ.lieEquiv I I).cartanP, ∀ Y ∈ (σ.lieEquiv I I).cartanP,
      β (Ad (I := I) k X) (Ad (I := I) k Y) = β X Y)
    (m : letI := Subgroup.quotientChartedSpaceOfIsClosed I h.isClosed
      haveI := Subgroup.isManifold_quotientOfIsClosed (I := I) h.isClosed
      ContMDiffRiemannianMetric 𝓘(ℝ, Subgroup.QuotientModelSpace I K) ∞
        (Subgroup.QuotientModelSpace I K)
        (fun x : G ⧸ K ↦ TangentSpace 𝓘(ℝ, Subgroup.QuotientModelSpace I K) x))
    (hm : letI := Subgroup.quotientChartedSpaceOfIsClosed I h.isClosed
      haveI := Subgroup.isManifold_quotientOfIsClosed (I := I) h.isClosed
      ∀ (g : G) (x : G ⧸ K) (v w : TangentSpace 𝓘(ℝ, Subgroup.QuotientModelSpace I K) x),
        m.inner (g • x)
          (mfderiv 𝓘(ℝ, Subgroup.QuotientModelSpace I K) 𝓘(ℝ, Subgroup.QuotientModelSpace I K)
            (fun y : G ⧸ K ↦ g • y) x v)
          (mfderiv 𝓘(ℝ, Subgroup.QuotientModelSpace I K) 𝓘(ℝ, Subgroup.QuotientModelSpace I K)
            (fun y : G ⧸ K ↦ g • y) x w) = m.inner x v w)
    (hmβ : letI := Subgroup.quotientChartedSpaceOfIsClosed I h.isClosed
      haveI := Subgroup.isManifold_quotientOfIsClosed (I := I) h.isClosed
      ∀ X Y : (σ.lieEquiv I I).cartanP,
        m.inner ((1 : G) : G ⧸ K) (h.tangentEquiv X) (h.tangentEquiv Y) = β X Y) :
    letI := Subgroup.quotientChartedSpaceOfIsClosed I h.isClosed
    haveI := Subgroup.isManifold_quotientOfIsClosed (I := I) h.isClosed
    m = h.invariantMetric β hsymm hpos hAd := by
  let _ := Subgroup.quotientChartedSpaceOfIsClosed I h.isClosed
  have := Subgroup.isManifold_quotientOfIsClosed (I := I) h.isClosed
  refine Subgroup.eq_reductiveHomogeneousMetric h.isCompl_map_cartanP_ker_mfderiv_quotientMk
    _ _ _ _ m hm ?_
  rintro _ ⟨X, hX, rfl⟩ _ ⟨Y, hY, rfl⟩
  have hXY := hmβ ⟨X, hX⟩ ⟨Y, hY⟩
  rw [tangentEquiv_apply, tangentEquiv_apply,
    ← leftInvariantDerivationLieEquivGroupLieAlgebra_apply,
    ← leftInvariantDerivationLieEquivGroupLieAlgebra_apply] at hXY
  exact hXY.trans (tangentForm_apply β X Y).symm

/-- **`G ⧸ K` with the metric of an inner product on `𝔭` is a Riemannian symmetric space.** -/
theorem isRiemannianSymmetricSpace_invariantMetric :
    letI := Subgroup.quotientChartedSpaceOfIsClosed I h.isClosed
    haveI := Subgroup.isManifold_quotientOfIsClosed (I := I) h.isClosed
    letI : RiemannianBundle
        (fun x : G ⧸ K ↦ TangentSpace 𝓘(ℝ, Subgroup.QuotientModelSpace I K) x) :=
      ⟨(h.invariantMetric β hsymm hpos hAd).toRiemannianMetric⟩
    IsRiemannianSymmetricSpace 𝓘(ℝ, Subgroup.QuotientModelSpace I K) (G ⧸ K) := by
  let _ := Subgroup.quotientChartedSpaceOfIsClosed I h.isClosed
  have := Subgroup.isManifold_quotientOfIsClosed (I := I) h.isClosed
  let _ : RiemannianBundle
      (fun x : G ⧸ K ↦ TangentSpace 𝓘(ℝ, Subgroup.QuotientModelSpace I K) x) :=
    ⟨(h.invariantMetric β hsymm hpos hAd).toRiemannianMetric⟩
  exact h.isRiemannianSymmetricSpace_of_inner_mfderiv_smul h.invariantMetric_inner_mfderiv_smul

/-- **The metric on `G ⧸ K` of an inner product on `𝔭` is complete** for its Riemannian
distance. -/
theorem completeSpace_invariantMetric :
    letI := Subgroup.quotientChartedSpaceOfIsClosed I h.isClosed
    haveI := Subgroup.isManifold_quotientOfIsClosed (I := I) h.isClosed
    letI : RiemannianBundle
        (fun x : G ⧸ K ↦ TangentSpace 𝓘(ℝ, Subgroup.QuotientModelSpace I K) x) :=
      ⟨(h.invariantMetric β hsymm hpos hAd).toRiemannianMetric⟩
    haveI : IsContinuousRiemannianBundle (Subgroup.QuotientModelSpace I K)
        (fun x : G ⧸ K ↦ TangentSpace 𝓘(ℝ, Subgroup.QuotientModelSpace I K) x) :=
      Bundle.instIsContinuousRiemannianBundle
        (h.invariantMetric β hsymm hpos hAd).toContinuousRiemannianMetric
    letI : EMetricSpace (G ⧸ K) :=
      haveI := topologicalGroup_of_lieGroup I ∞ (G := G)
      haveI : IsClosed (K : Set G) := h.isClosed
      EMetricSpace.ofRiemannianMetric 𝓘(ℝ, Subgroup.QuotientModelSpace I K) (G ⧸ K)
    CompleteSpace (G ⧸ K) := by
  let _ := Subgroup.quotientChartedSpaceOfIsClosed I h.isClosed
  have := Subgroup.isManifold_quotientOfIsClosed (I := I) h.isClosed
  let _ : RiemannianBundle
      (fun x : G ⧸ K ↦ TangentSpace 𝓘(ℝ, Subgroup.QuotientModelSpace I K) x) :=
    ⟨(h.invariantMetric β hsymm hpos hAd).toRiemannianMetric⟩
  have : IsContinuousRiemannianBundle (Subgroup.QuotientModelSpace I K)
      (fun x : G ⧸ K ↦ TangentSpace 𝓘(ℝ, Subgroup.QuotientModelSpace I K) x) :=
    Bundle.instIsContinuousRiemannianBundle
      (h.invariantMetric β hsymm hpos hAd).toContinuousRiemannianMetric
  exact Subgroup.completeSpace_ofRiemannianMetric_of_inner_mfderiv_smul h.isClosed
    h.invariantMetric_inner_mfderiv_smul

end InvariantMetric

end TauCeti.Lie.IsSymmetricPair
