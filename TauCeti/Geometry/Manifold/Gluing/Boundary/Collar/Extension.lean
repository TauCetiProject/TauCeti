/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Collar.HalfOpenCylinder
public import TauCeti.Geometry.Manifold.Gluing.Boundary.DefiningFunction

/-!
# The collar extension of a manifold with boundary

Let `M` be a manifold with boundary, modelled on `𝓡∂ (n + 1)`, and `c` a smooth collar of `M`. The
**collar extension** `M⁺ = M ∪ (∂M × [0, 1))` (`TauCeti.CollarExtension`) is `M` with a half-open
cylinder glued to its boundary along `q ↦ (q, 0)`. With the atlas built from `c` and the product
collar of the cylinder (`TauCeti.SmoothCollar.extensionChartedSpace`) it is a manifold without
boundary, in which `M` is closed and smoothly embedded.

The two collars fit together to the **bicollar** `c⁺ : ∂M × (-1, 1) → M⁺`
(`TauCeti.SmoothCollar.bicollar`), an open embedding and a local diffeomorphism, equal to `c` at
the depths `t ≥ 0` and to `(q, t) ↦ (q, -t)` in the cylinder at the depths `t ≤ 0`. So
`c⁺ (q, t) ∈ M` exactly when `t ≥ 0`, and `M` and the image of `c⁺` cover `M⁺`.

If `M` is Hausdorff and second countable, then `M⁺` carries a seam defining function: a smooth
function with regular value `0`, positive on the interior of `M`, zero on `∂M`, negative off `M`,
and equal to `t` at `c⁺ (q, t)` near `∂M`, and on `∂M × [-r, r]` for a given `r < 1` if `∂M` is
compact. By `TauCeti.BoundaryPushout.IsSeamDefiningFunction.sublevelDiffeomorph`, `M` is then a
regular sublevel in a manifold without boundary, with its own smooth structure.

## Main definitions

* `TauCeti.CollarExtension`: the space `M⁺`.
* `TauCeti.SmoothCollar.extensionChartedSpace`: its atlas.
* `TauCeti.SmoothCollar.bicollar`: the bicollar of `∂M` in `M⁺`.

## Main results

* `TauCeti.CollarExtension.range_inl_union_range_inr`, `TauCeti.CollarExtension.inl_eq_inr_iff`:
  `M` and the cylinder cover `M⁺` and meet exactly along `∂M = ∂M × {0}`.
* `TauCeti.SmoothCollar.isManifold_extension`: `M⁺` is a manifold without boundary.
* `TauCeti.SmoothCollar.isSmoothEmbedding_extension_inl`: `M → M⁺` is a smooth embedding.
* `TauCeti.SmoothCollar.isLocalDiffeomorph_extension_inl_interior`: the interior of `M` is included
  in `M⁺` by a local diffeomorphism.
* `TauCeti.SmoothCollar.bicollar_mem_range_inl_iff`: `c⁺ (q, t) ∈ M` exactly when `t ≥ 0`.
* `TauCeti.SmoothCollar.exists_inl_interior_eq_or_bicollar_eq`: every point of `M⁺` lies in the
  interior of `M` or is `c⁺ (q, t)` for some `t ≤ 0`.
* `TauCeti.SmoothCollar.exists_isSeamDefiningFunction_extension`,
  `TauCeti.SmoothCollar.exists_isSeamDefiningFunction_extension_of_compactSpace`: the existence of
  seam defining functions.

## References

* G. P. Paternain, M. Salo, G. Uhlmann, *Geometric Inverse Problems, with Emphasis on Two
  Dimensions*, Cambridge University Press (2023), Lemma 3.1.8 and Exercise 3.1.9.
-/

public section

noncomputable section

open CategoryTheory Limits Set Topology
open scoped ContDiff Manifold

namespace TauCeti

open _root_.TauCeti.EuclideanHalfSpace

universe u

attribute [local instance] halfOpenCylinderChartedSpace isManifold_halfOpenCylinder
  isManifold_boundary

/-- **The collar extension** `M ∪ (∂M × [0, 1))` of a manifold with boundary `M`: the pushout of
`M` and the half-open cylinder over `∂M` along `q ↦ (q, 0)`. -/
abbrev CollarExtension (n : ℕ) (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M] : Type u :=
  ↥(BoundaryPushout (halfOpenCylinderBoundaryHomeomorph (n := n) (Y := (𝓡∂ (n + 1)).boundary M)))

namespace CollarExtension

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]

/-- The inclusion of `M` into its collar extension. -/
def inl : M → CollarExtension n M :=
  pushout.inl (BoundaryPushout.seamInl M)
    (BoundaryPushout.seamInr halfOpenCylinderBoundaryHomeomorph)

/-- The inclusion of the half-open cylinder `∂M × [0, 1)` into the collar extension of `M`. -/
def inr : (𝓡∂ (n + 1)).boundary M × normalIioOpens 1 → CollarExtension n M :=
  pushout.inr (BoundaryPushout.seamInl M)
    (BoundaryPushout.seamInr halfOpenCylinderBoundaryHomeomorph)

/-- The inclusion of `M` into its collar extension is the first inclusion of the boundary
pushout. -/
theorem inl_eq_pushout_inl :
    inl (n := n) (M := M) = pushout.inl (BoundaryPushout.seamInl M)
      (BoundaryPushout.seamInr halfOpenCylinderBoundaryHomeomorph) :=
  (rfl)

/-- The inclusion of the half-open cylinder into the collar extension is the second inclusion of the
boundary pushout. -/
theorem inr_eq_pushout_inr :
    inr (n := n) (M := M) = pushout.inr (BoundaryPushout.seamInl M)
      (BoundaryPushout.seamInr halfOpenCylinderBoundaryHomeomorph) :=
  (rfl)

/-- `M` is a closed subspace of its collar extension. -/
theorem isClosedEmbedding_inl : IsClosedEmbedding (inl (n := n) (M := M)) :=
  BoundaryPushout.isClosedEmbedding_inl _

/-- In the collar extension, a boundary point `q` of `M` is the point `(q, 0)` of the cylinder. -/
theorem inl_boundary_eq_inr (q : (𝓡∂ (n + 1)).boundary M) :
    inl (n := n) (q : M) = inr (q, normalIioOpensZero one_pos) := by
  rw [inl_eq_pushout_inl, inr_eq_pushout_inr, BoundaryPushout.inl_boundary_eq_inr,
    coe_halfOpenCylinderBoundaryHomeomorph_apply]

/-- `M` and the half-open cylinder cover the collar extension. -/
theorem range_inl_union_range_inr :
    range (inl (n := n) (M := M)) ∪ range (inr (n := n) (M := M)) = univ := by
  rw [inl_eq_pushout_inl, inr_eq_pushout_inr]
  exact BoundaryPushout.range_inl_union_range_inr _

/-- In the collar extension, a point `x` of `M` is the point `p` of the cylinder exactly when `x`
is a boundary point of `M` and `p = (x, 0)`. -/
theorem inl_eq_inr_iff {x : M} {p : (𝓡∂ (n + 1)).boundary M × normalIioOpens 1} :
    inl (n := n) x = inr p ↔
      ∃ h : x ∈ (𝓡∂ (n + 1)).boundary M, p = (⟨x, h⟩, normalIioOpensZero one_pos) := by
  rw [inl_eq_pushout_inl, inr_eq_pushout_inr, BoundaryPushout.inl_eq_inr_iff]
  exact exists_congr fun _ ↦ by rw [coe_halfOpenCylinderBoundaryHomeomorph_apply, eq_comm]

/-- The half-open cylinder `∂M × [0, 1)` is a closed subspace of the collar extension of `M`. -/
theorem isClosedEmbedding_inr : IsClosedEmbedding (inr (n := n) (M := M)) :=
  BoundaryPushout.isClosedEmbedding_inr _

/-- Every point of the collar extension of `M` is a point of `M` or a point of the cylinder off its
zero slice. -/
theorem exists_inl_eq_or_inr_eq (z : CollarExtension n M) :
    (∃ x, inl x = z) ∨ ∃ p : (𝓡∂ (n + 1)).boundary M × normalIioOpens 1,
      p.2 ≠ normalIioOpensZero one_pos ∧ inr p = z := by
  rcases range_inl_union_range_inr.ge (mem_univ z) with h | ⟨p, rfl⟩
  · exact .inl h
  · by_cases hp : p.2 = normalIioOpensZero one_pos
    · refine .inl ⟨p.1, ?_⟩
      rw [inl_boundary_eq_inr, ← hp]
    · exact .inr ⟨p, hp, rfl⟩

/-- The collar extension of a second-countable manifold with boundary is second countable. -/
instance instSecondCountableTopology [SecondCountableTopology M] :
    SecondCountableTopology (CollarExtension n M) := by
  have := (𝓡∂ 1).secondCountableTopology
  infer_instance

end CollarExtension

namespace SmoothCollar

variable {n : ℕ} {k : ℕ∞ω} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) k M]
  (c : SmoothCollar n k M)

/-- **The atlas of the collar extension** of `M` given by a collar `c` of `M`: the glued atlas of
`M` and the half-open cylinder over `∂M`, for `c` and the product collar of the cylinder. -/
@[expose, instance_reducible]
def extensionChartedSpace :
    ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) (CollarExtension n M) :=
  BoundaryPushout.chartedSpace c (halfOpenCylinder k) (halfOpenCylinderBoundaryDiffeomorph k)

/-- **The collar extension is a manifold without boundary**, modelled on `ℝⁿ⁺¹`. -/
theorem isManifold_extension :
    letI := c.extensionChartedSpace
    IsManifold (𝓡 (n + 1)) k (CollarExtension n M) :=
  BoundaryPushout.isManifold c (halfOpenCylinder k) (halfOpenCylinderBoundaryDiffeomorph k)

/-- **`M` is smoothly embedded in its collar extension**, for `1 ≤ k`. -/
theorem isSmoothEmbedding_extension_inl (hk : 1 ≤ k) :
    letI := c.extensionChartedSpace
    Manifold.IsSmoothEmbedding (𝓡∂ (n + 1)) (𝓡 (n + 1)) k (CollarExtension.inl (n := n) (M := M)) :=
  BoundaryPushout.isSmoothEmbedding_inl c (halfOpenCylinder k)
    (halfOpenCylinderBoundaryDiffeomorph k) hk

/-- The interior of `M` is included in the collar extension of `M` by a `C^k` local
diffeomorphism. -/
theorem isLocalDiffeomorph_extension_inl_interior :
    letI := c.extensionChartedSpace
    IsLocalDiffeomorph (𝓡 (n + 1)) (𝓡 (n + 1)) k
      (((𝓡∂ (n + 1)).interior M).domRestrict (CollarExtension.inl (n := n) (M := M))) :=
  BoundaryPushout.isLocalDiffeomorph_inl_interior c (halfOpenCylinder k)
    (halfOpenCylinderBoundaryDiffeomorph k)

/-- **The bicollar** `c⁺ : ∂M × (-1, 1) → M⁺` of the boundary of `M` in the collar extension: the
seam collar of the collar `c` of `M` and the product collar of the cylinder. -/
def bicollar : ↥((𝓡∂ (n + 1)).boundary M) × BoundaryPushout.signedDepth → CollarExtension n M :=
  BoundaryPushout.seamCollar c (halfOpenCylinder k) (halfOpenCylinderBoundaryDiffeomorph k)

/-- The bicollar is the seam collar of the boundary pushout. -/
theorem bicollar_eq_seamCollar :
    c.bicollar = BoundaryPushout.seamCollar c (halfOpenCylinder k)
      (halfOpenCylinderBoundaryDiffeomorph k) :=
  (rfl)

/-- The bicollar is an open embedding. -/
theorem isOpenEmbedding_bicollar : IsOpenEmbedding c.bicollar :=
  BoundaryPushout.isOpenEmbedding_seamCollar c _ _

/-- The bicollar is a local diffeomorphism from the product manifold `∂M × (-1, 1)`. -/
theorem isLocalDiffeomorph_bicollar :
    letI := c.extensionChartedSpace
    IsLocalDiffeomorph ((𝓡 n).prod 𝓘(ℝ)) (𝓡 (n + 1)) k c.bicollar :=
  BoundaryPushout.isLocalDiffeomorph_seamCollar c _ _

variable {p : ↥((𝓡∂ (n + 1)).boundary M) × BoundaryPushout.signedDepth}

/-- At the depths `t ≥ 0` the bicollar is the collar of `M`. -/
theorem bicollar_of_nonneg (hp : 0 ≤ (p.2 : ℝ)) :
    c.bicollar p = CollarExtension.inl (c (p.1, BoundaryPushout.depthPos p.2)) :=
  BoundaryPushout.seamCollar_eq_inl_depthPos c _ _ hp

/-- At the depths `t ≤ 0` the bicollar sends `(q, t)` to the point `(q, -t)` of the cylinder. -/
theorem bicollar_of_nonpos (hp : (p.2 : ℝ) ≤ 0) :
    c.bicollar p = CollarExtension.inr (p.1, BoundaryPushout.depthNeg p.2) := by
  rw [bicollar_eq_seamCollar, BoundaryPushout.seamCollar_eq_inr_depthNeg c _ _ hp,
    halfOpenCylinder_apply, coe_halfOpenCylinderBoundaryDiffeomorph_apply,
    CollarExtension.inr_eq_pushout_inr]
  -- The two pushouts agree, by `TauCeti.toHomeomorph_halfOpenCylinderBoundaryDiffeomorph`.
  rfl

/-- **The bicollar meets `M` at the nonnegative depths.** -/
theorem bicollar_mem_range_inl_iff :
    c.bicollar p ∈ range (CollarExtension.inl (n := n) (M := M)) ↔ 0 ≤ (p.2 : ℝ) := by
  refine ⟨?_, fun h ↦ ⟨_, (c.bicollar_of_nonneg h).symm⟩⟩
  rintro ⟨x, hx⟩
  by_contra! h
  have hi := BoundaryPushout.apply_depthNeg_mem_interior (halfOpenCylinder k)
    (halfOpenCylinderBoundaryDiffeomorph (n := n) (Y := (𝓡∂ (n + 1)).boundary M) k) h
  rw [halfOpenCylinder_apply, coe_halfOpenCylinderBoundaryDiffeomorph_apply] at hi
  have hz := mem_image_of_mem (pushout.inr (BoundaryPushout.seamInl M)
    (BoundaryPushout.seamInr halfOpenCylinderBoundaryHomeomorph)) hi
  rw [BoundaryPushout.image_inr_interior] at hz
  exact hz ⟨x, hx.trans (c.bicollar_of_nonpos h.le)⟩

/-- **`M` and the bicollar cover the collar extension.** -/
theorem range_inl_union_range_bicollar :
    range (CollarExtension.inl (n := n) (M := M)) ∪ range c.bicollar = univ := by
  refine eq_univ_of_forall fun z ↦ ?_
  rcases CollarExtension.range_inl_union_range_inr.ge (mem_univ z) with h | ⟨⟨q, t⟩, rfl⟩
  · exact .inl h
  · refine .inr ⟨(q, BoundaryPushout.negDepthOfNormal t), ?_⟩
    rw [c.bicollar_of_nonpos (by simpa using (t : EuclideanHalfSpace 1).property),
      BoundaryPushout.depthNeg_negDepthOfNormal]

/-- **Every point of the collar extension lies in the interior of `M` or on the bicollar at a
nonpositive depth.** -/
theorem exists_inl_interior_eq_or_bicollar_eq (z : CollarExtension n M) :
    (∃ x ∈ (𝓡∂ (n + 1)).interior M, CollarExtension.inl x = z) ∨
      ∃ p, (p.2 : ℝ) ≤ 0 ∧ c.bicollar p = z := by
  rcases c.range_inl_union_range_bicollar.ge (mem_univ z) with ⟨x, rfl⟩ | ⟨p, rfl⟩
  · by_cases hx : x ∈ (𝓡∂ (n + 1)).interior M
    · exact .inl ⟨x, hx, rfl⟩
    · have hx : x ∈ (𝓡∂ (n + 1)).boundary M := by
        rwa [← (𝓡∂ (n + 1)).compl_interior]
      refine .inr ⟨(⟨x, hx⟩, ⟨0, by norm_num⟩), le_rfl, ?_⟩
      rw [c.bicollar_of_nonneg le_rfl, BoundaryPushout.depthPos_of_nonpos le_rfl, c.apply_zero]
  · by_cases hp : (p.2 : ℝ) ≤ 0
    · exact .inr ⟨p, hp, rfl⟩
    · exact .inl ⟨_, BoundaryPushout.apply_depthPos_mem_interior c (not_le.1 hp),
        (c.bicollar_of_nonneg (not_le.1 hp).le).symm⟩

end SmoothCollar

/-! ### Defining functions -/

namespace SmoothCollar

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] (c : SmoothCollar n ∞ M)

/-- When `M` has no boundary, the constant `1` is a seam defining function on the collar
extension. -/
theorem isSeamDefiningFunction_extension_one [IsEmpty ((𝓡∂ (n + 1)).boundary M)] :
    BoundaryPushout.IsSeamDefiningFunction c (halfOpenCylinder ∞)
      (halfOpenCylinderBoundaryDiffeomorph ∞) fun _ ↦ 1 :=
  BoundaryPushout.isSeamDefiningFunction_one ..

variable [T2Space M] [SecondCountableTopology M]

/-- **The defining function on the collar extension.** Let `M` be a Hausdorff second-countable
smooth manifold with boundary and `c` a smooth collar of `M`. There is a seam defining function on
the collar extension: a smooth function with regular value `0`, positive on the interior of `M`,
zero on `∂M` and negative off `M`, and equal to the signed depth near `∂M`. -/
theorem exists_isSeamDefiningFunction_extension :
    ∃ ρ : CollarExtension n M → ℝ, BoundaryPushout.IsSeamDefiningFunction c (halfOpenCylinder ∞)
      (halfOpenCylinderBoundaryDiffeomorph ∞) ρ := by
  have := (𝓡∂ 1).secondCountableTopology
  obtain ⟨ρ, hρ, -⟩ := BoundaryPushout.exists_isSeamDefiningFunction c (halfOpenCylinder ∞)
    (halfOpenCylinderBoundaryDiffeomorph ∞) isClosed_empty (empty_subset _)
  exact ⟨ρ, hρ⟩

/-- **The defining function on the collar extension, for a compact boundary.** If `∂M` is compact
and `r < 1`, there is a seam defining function on the collar extension whose value at the point
`c⁺ (q, t)` of the bicollar is `t` whenever `|t| ≤ r`. -/
theorem exists_isSeamDefiningFunction_extension_of_compactSpace
    [CompactSpace ((𝓡∂ (n + 1)).boundary M)] {r : ℝ} (hr : r < 1) :
    ∃ ρ : CollarExtension n M → ℝ, BoundaryPushout.IsSeamDefiningFunction c (halfOpenCylinder ∞)
      (halfOpenCylinderBoundaryDiffeomorph ∞) ρ ∧
        ∀ p, |(p.2 : ℝ)| ≤ r → ρ (c.bicollar p) = p.2 := by
  have := (𝓡∂ 1).secondCountableTopology
  exact BoundaryPushout.exists_isSeamDefiningFunction_of_compactSpace c (halfOpenCylinder ∞)
    (halfOpenCylinderBoundaryDiffeomorph ∞) hr

end SmoothCollar

end TauCeti
