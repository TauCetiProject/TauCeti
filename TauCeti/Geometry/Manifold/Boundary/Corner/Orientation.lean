/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Corner.Atlas
public import TauCeti.Geometry.Manifold.Boundary.Collar.Orientation
public import TauCeti.Geometry.Manifold.Orientation.Glue
public import TauCeti.Geometry.Manifold.Orientation.Prod
public import TauCeti.Geometry.Manifold.Orientation.OpenSubset
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Orienting the rounded product

Let `M` and `N` be manifolds modelled on `H^(p+1)` and `H^(q+1)`, with smooth collars `c` and `d`
and orientations `o₁` and `o₂`. The rounded product `M × N` (`TauCeti.roundedChartedSpace c d`)
carries a unique orientation in which the identity of `M × N`, from the rounded atlas to the product
atlas, preserves orientations at the interior points from it to the product orientation
`o₁ × o₂` (`TauCeti.roundedOrientation`, `TauCeti.eq_roundedOrientation_iff`). The identity then
preserves orientations at every point off the corner `∂M × ∂N`
(`TauCeti.isOrientationPreservingAt_id_roundedOrientation`).

The orientation is glued (`TauCeti.Manifold.Orientation.glue`) from two pieces:
* the complement of the corner, with the orientation pulled back from `o₁ × o₂` along the identity;
* the corner chart `∂M × ∂N × R → M × N` (`TauCeti.roundedCorner`), with a product orientation.

## Main definitions

* `TauCeti.reindexedProdOrientation o₁ o₂`: the product orientation `o₁ × o₂` of `M × N`, indexed
  like the rounded product, by `Fin (p + q + 1 + 1)`.
* `TauCeti.roundedOrientation c d hk o₁ o₂`: the orientation of the rounded product.

## Main results

* `TauCeti.reindexedProdOrientation_def`, `TauCeti.orientationAt_reindexedProdOrientation`: the
  reindexed product orientation and its tangent orientations.
* `TauCeti.isOrientationPreservingAt_id_roundedOrientation`: off the corner, the identity
  preserves orientations from the rounded orientation to the product orientation.
* `TauCeti.eq_roundedOrientation_iff`: this property at the interior points characterizes the
  rounded orientation.
* `TauCeti.isOrientationPreservingAt_roundedOrientation_of_interior`: a diffeomorphism between
  rounded products preserves the rounded orientations if it preserves the product orientations at
  the interior points.
* `TauCeti.roundedOrientation_neg_left`, `TauCeti.roundedOrientation_neg_right`: reversing
  either factor reverses the rounded orientation.
-/

public noncomputable section

open Set Function Filter TopologicalSpace Topology
open scoped Manifold ContDiff

namespace TauCeti

open _root_.TauCeti.EuclideanHalfSpace Manifold.Orientation

attribute [local instance] isManifold_boundary

/-! ### The rounded square -/

/-- The collar depth `1 / 2`. -/
private def halfDepth : normalIioOpens 1 :=
  (homeomorphNormalIioOpens 1).symm ⟨1 / 2, by norm_num, by norm_num⟩

private theorem halfDepth_ne_zero : (halfDepth : EuclideanHalfSpace 1).val 0 ≠ 0 := by
  rw [← coe_homeomorphNormalIioOpens, halfDepth, Homeomorph.apply_symm_apply]
  norm_num

/-- The pairs of collar depths off the corner form a preconnected set: it contains the interior of
`[0, 1) × [0, 1)`, which is preconnected and dense. -/
private theorem isPreconnected_offCorner :
    IsPreconnected {z : normalIioOpens 1 × normalIioOpens 1 |
      (z.1 : EuclideanHalfSpace 1).val 0 ≠ 0 ∨ (z.2 : EuclideanHalfSpace 1).val 0 ≠ 0} := by
  have hint : ∀ s : normalIioOpens 1, s ∈ (𝓡∂ 1).interior (normalIioOpens 1) →
      (s : EuclideanHalfSpace 1).val 0 ≠ 0 := fun s hs h ↦ by
    rw [ModelWithCorners.interior_open, mem_preimage, ← ModelWithCorners.compl_boundary,
      mem_compl_iff, ModelWithCorners.mem_boundary_euclideanHalfSpace_iff
        (e := OpenPartialHomeomorph.refl _) (mem_univ _)] at hs
    exact hs h
  refine ((𝓡∂ 1).prod (𝓡∂ 1)).isPreconnected_interior_of_finiteDimensional.subset_closure
    (fun z hz ↦ ?_) ?_
  · rw [ModelWithCorners.interior_prod] at hz
    exact .inl (hint _ hz.1)
  · rw [ModelWithCorners.dense_interior_of_finiteDimensional.closure_eq]
    exact subset_univ _

/-- The standard orientation of the half-plane, restricted to the rounded square. -/
private def roundedSquareModelOrientation :
    Manifold.Orientation (𝓡∂ (1 + 1)) roundedSquare (Fin (1 + 1)) :=
  (Manifold.Orientation.model (I := 𝓡∂ (1 + 1))
    (EuclideanSpace.basisFun (Fin (1 + 1)) ℝ).toBasis.orientation (by simp)).restrict roundedSquare

open Classical in
/-- The orientation of the rounded square in which unrounding preserves orientations off the
corner, to the product of the standard orientations of the collar depths. -/
private def roundedSquareOrientation :
    Manifold.Orientation (𝓡∂ (1 + 1)) roundedSquare (Fin (1 + 1)) :=
  if IsOrientationPreservingAt roundedSquareModelOrientation
    (normalIioOrientation.prod normalIioOrientation) roundedSquareHomeomorph.symm
    (roundedSquareHomeomorph (halfDepth, halfDepth))
  then roundedSquareModelOrientation else -roundedSquareModelOrientation

/-- Off the corner, unrounding preserves orientations from the orientation of the rounded square to
the product of the standard orientations of the collar depths. -/
private theorem isOrientationPreservingAt_roundedSquareHomeomorph_symm {w : roundedSquare}
    (hw : ((roundedSquareHomeomorph.symm w).1 : EuclideanHalfSpace 1).val 0 ≠ 0 ∨
      ((roundedSquareHomeomorph.symm w).2 : EuclideanHalfSpace 1).val 0 ≠ 0) :
    IsOrientationPreservingAt roundedSquareOrientation
      (normalIioOrientation.prod normalIioOrientation) roundedSquareHomeomorph.symm w := by
  set S := roundedSquareHomeomorph.symm ⁻¹' {z : normalIioOpens 1 × normalIioOpens 1 |
    (z.1 : EuclideanHalfSpace 1).val 0 ≠ 0 ∨ (z.2 : EuclideanHalfSpace 1).val 0 ≠ 0}
  have hS : IsPreconnected S :=
    roundedSquareHomeomorph.symm.isPreconnected_preimage.2 isPreconnected_offCorner
  have hf : ∀ v ∈ S, ContMDiffAt (𝓡∂ (1 + 1)) ((𝓡∂ 1).prod (𝓡∂ 1)) 1
      roundedSquareHomeomorph.symm v := fun v hv ↦
    (isLocalDiffeomorphAt_roundedSquareHomeomorph_symm hv).contMDiffAt
  have hd : ∀ v ∈ S, (mfderiv (𝓡∂ (1 + 1)) ((𝓡∂ 1).prod (𝓡∂ 1))
      roundedSquareHomeomorph.symm v).IsInvertible := fun v hv ↦
    (isLocalDiffeomorphAt_roundedSquareHomeomorph_symm (n := 1) hv).isInvertible_mfderiv
      one_ne_zero
  have h₀ : roundedSquareHomeomorph (halfDepth, halfDepth) ∈ S := by
    simp only [S, mem_preimage, Homeomorph.symm_apply_apply]
    exact .inl halfDepth_ne_zero
  rw [roundedSquareOrientation]
  split_ifs with h
  · exact (hS.isOrientationPreservingAt_iff hf hd _ _ h₀ hw).1 h
  · refine (hS.isOrientationPreservingAt_iff hf hd _ _ h₀ hw).1 ?_
    rw [isOrientationPreservingAt_neg_left]
    obtain ⟨e, he⟩ := hd _ h₀
    exact (isOrientationPreservingAt_or_isOrientationReversingAt _ _ _ _ e he).resolve_left h

variable {p q : ℕ} {k : WithTop ℕ∞} {M N : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (p + 1)) M]
  [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace (q + 1)) N]

/-! ### The corner chart -/

section Corner

variable [IsManifold (𝓡∂ (p + 1)) 1 M] [IsManifold (𝓡∂ (q + 1)) 1 N]
  (c : SmoothCollar p k M) (d : SmoothCollar q k N) (hk : 1 ≤ k)
  (o₁ : Manifold.Orientation (𝓡∂ (p + 1)) M (Fin (p + 1)))
  (o₂ : Manifold.Orientation (𝓡∂ (q + 1)) N (Fin (q + 1)))

/-- The product orientation of `M × N`, indexed like the rounded product. -/
def reindexedProdOrientation :
    Manifold.Orientation ((𝓡∂ (p + 1)).prod (𝓡∂ (q + 1))) (M × N) (Fin (p + q + 1 + 1)) :=
  -- Two reindexings, through the index type `Fin (p + q + (1 + 1))` of the corner orientation, so
  -- that the corner-chart comparison `isOrientationPreservingAt_roundedCorner` ends with
  -- `h.reindex _`.
  ((o₁.prod o₂).reindex (finCongr (by omega : p + 1 + (q + 1) = p + q + (1 + 1)))).reindex
    (finCongr (by omega))

/-- The product orientation indexed like the rounded product is the product orientation `o₁ × o₂`
of `M × N`, reindexed. -/
theorem reindexedProdOrientation_def :
    reindexedProdOrientation o₁ o₂ =
      (o₁.prod o₂).reindex (finCongr (by omega : p + 1 + (q + 1) = p + q + 1 + 1)) := by
  rw [reindexedProdOrientation, reindex_reindex]
  -- `(finCongr _).trans (finCongr _)` and `finCongr _` agree definitionally.
  rfl

/-- The tangent orientation of the product orientation indexed like the rounded product. -/
@[simp]
theorem orientationAt_reindexedProdOrientation (x : M × N) :
    (reindexedProdOrientation o₁ o₂).orientationAt x =
      _root_.Orientation.reindex ℝ (TangentSpace ((𝓡∂ (p + 1)).prod (𝓡∂ (q + 1))) x)
        (finCongr (by omega : p + 1 + (q + 1) = p + q + 1 + 1))
        (_root_.Orientation.prod (o₁.orientationAt x.1) (o₂.orientationAt x.2)
          (by simp)
          (by simp)) := by
  rw [reindexedProdOrientation_def, orientationAt_reindex, orientationAt_prod]
  -- The tangent space of `M × N` is definitionally the product of the tangent spaces of `M` and
  -- `N`, with its module structures.
  rfl

/-- Reversing the first factor reverses the reindexed product orientation of `M × N` in the
product atlas. -/
@[simp]
theorem reindexedProdOrientation_neg_left :
    reindexedProdOrientation (-o₁) o₂ = -reindexedProdOrientation o₁ o₂ := by
  simp only [reindexedProdOrientation, Manifold.Orientation.prod_neg_left,
    Manifold.Orientation.reindex_neg]

/-- Reversing the second factor reverses the reindexed product orientation of `M × N` in the
product atlas. -/
@[simp]
theorem reindexedProdOrientation_neg_right :
    reindexedProdOrientation o₁ (-o₂) = -reindexedProdOrientation o₁ o₂ := by
  simp only [reindexedProdOrientation, Manifold.Orientation.prod_neg_right,
    Manifold.Orientation.reindex_neg]

/-- The orientation of the domain of the corner chart: the product of the boundary orientations
and of an orientation of the rounded square, with the signs that make the corner chart preserve
orientations off the corner, to the product orientation. -/
private def cornerOrientation :
    Manifold.Orientation (((𝓡 p).prod (𝓡 q)).prod (𝓡∂ (1 + 1)))
      ((↥((𝓡∂ (p + 1)).boundary M) × ↥((𝓡∂ (q + 1)).boundary N)) × roundedSquare)
      (Fin (p + q + 1 + 1)) :=
  let κ := ((boundaryOrientation (if Even p then -o₁ else o₁)).prod
    (boundaryOrientation (if Even q then -o₂ else o₂))).prod roundedSquareOrientation
  (if Even (q * 1) then κ else -κ).reindex (finCongr (by omega))

omit [IsManifold (𝓡∂ (p + 1)) 1 M] [IsManifold (𝓡∂ (q + 1)) 1 N] in
private theorem roundedCorner_eq_comp :
    roundedCorner c d = Prod.map c d ∘ Equiv.prodProdProdComm _ _ _ _ ∘
      Prod.map id roundedSquareHomeomorph.symm := by
  funext x
  simp only [roundedCorner_apply, comp_apply, Prod.map_apply, Prod.map_fst, Prod.map_snd, id_eq,
    Equiv.prodProdProdComm_apply]

include hk in
/-- **Off the corner, the corner chart preserves orientations** from the orientation of its domain
to the product orientation. -/
private theorem isOrientationPreservingAt_roundedCorner
    {y : (↥((𝓡∂ (p + 1)).boundary M) × ↥((𝓡∂ (q + 1)).boundary N)) × roundedSquare}
    (hy : ((roundedSquareHomeomorph.symm y.2).1 : EuclideanHalfSpace 1).val 0 ≠ 0 ∨
      ((roundedSquareHomeomorph.symm y.2).2 : EuclideanHalfSpace 1).val 0 ≠ 0) :
    IsOrientationPreservingAt (cornerOrientation o₁ o₂) (reindexedProdOrientation o₁ o₂)
      (roundedCorner c d) y := by
  set o₁' := if Even p then -o₁ else o₁
  set o₂' := if Even q then -o₂ else o₂
  have ho₁ : (if Even p then -o₁' else o₁') = o₁ := by
    by_cases h : Even p <;> simp [o₁', h]
  have ho₂ : (if Even q then -o₂' else o₂') = o₂ := by
    by_cases h : Even q <;> simp [o₂', h]
  -- Unrounding the depths.
  have h₁ : IsOrientationPreservingAt
      (((boundaryOrientation o₁').prod (boundaryOrientation o₂')).prod roundedSquareOrientation)
      (((boundaryOrientation o₁').prod (boundaryOrientation o₂')).prod
        (normalIioOrientation.prod normalIioOrientation))
      (Prod.map id roundedSquareHomeomorph.symm) y :=
    (isOrientationPreservingAt_id _ y.1).prodMap
      (isOrientationPreservingAt_roundedSquareHomeomorph_symm hy)
  -- The two collars.
  set y' := Equiv.prodProdProdComm _ _ _ _ (Prod.map id roundedSquareHomeomorph.symm y)
  have h₃ := ((c.isOrientationPreservingAt_boundaryOrientation_prod_ite hk o₁' y'.1).prodMap
    (d.isOrientationPreservingAt_boundaryOrientation_prod_ite hk o₂' y'.2)).reindex
      (finCongr (by omega : p + 1 + (q + 1) = p + q + (1 + 1)))
  rw [ho₁, ho₂] at h₃
  have h : IsOrientationPreservingAt
      (if Even (q * 1) then ((boundaryOrientation o₁').prod (boundaryOrientation o₂')).prod
          roundedSquareOrientation
        else -((boundaryOrientation o₁').prod (boundaryOrientation o₂')).prod
          roundedSquareOrientation)
      ((o₁.prod o₂).reindex (finCongr (by omega : p + 1 + (q + 1) = p + q + (1 + 1))))
      (roundedCorner c d) y := by
    rw [roundedCorner_eq_comp]
    -- Regrouping the factors preserves or reverses orientations according to the parity of `q`.
    split_ifs with hq
    · exact IsOrientationPreservingAt.comp
        (f := ⇑(Equiv.prodProdProdComm _ _ _ _) ∘ Prod.map id roundedSquareHomeomorph.symm)
        h₃ ((isOrientationPreservingAt_prodProdProdComm _ _ _ _ hq _).comp h₁)
    · have := (isOrientationReversingAt_prodProdProdComm _ _ _ _ (Nat.not_even_iff_odd.1 hq)
        _).comp_preserving h₁
      rw [← isOrientationPreservingAt_neg_left] at this
      exact IsOrientationPreservingAt.comp
        (f := ⇑(Equiv.prodProdProdComm _ _ _ _) ∘ Prod.map id roundedSquareHomeomorph.symm)
        h₃ this
  exact h.reindex _

end Corner

/-! ### Gluing the orientation -/

section Glue

variable [IsManifold (𝓡∂ (p + 1)) 1 M] [IsManifold (𝓡∂ (q + 1)) 1 N]

variable (p q M N) in
/-- The complement of the corner `∂M × ∂N`. -/
private def offCornerOpens : Opens (M × N) where
  carrier := (((𝓡∂ (p + 1)).boundary M) ×ˢ ((𝓡∂ (q + 1)).boundary N))ᶜ
  is_open' := ((ModelWithCorners.isClosed_boundary_of_finiteDimensional _ _).prod
    (ModelWithCorners.isClosed_boundary_of_finiteDimensional _ _)).isOpen_compl

variable [IsManifold (𝓡∂ (p + 1)) k M] [IsManifold (𝓡∂ (q + 1)) k N]
  (c : SmoothCollar p k M) (d : SmoothCollar q k N) (hk : 1 ≤ k)
  (o₁ : Manifold.Orientation (𝓡∂ (p + 1)) M (Fin (p + 1)))
  (o₂ : Manifold.Orientation (𝓡∂ (q + 1)) N (Fin (q + 1)))

omit [IsManifold (𝓡∂ (p + 1)) 1 M] [IsManifold (𝓡∂ (q + 1)) 1 N] in
include hk in
/-- Off the corner, the inclusion of the complement of the corner, from the rounded charts to the
product charts, is a local diffeomorphism. -/
private theorem isLocalDiffeomorphAt_val_offCornerOpens (z : offCornerOpens p q M N) :
    letI := roundedChartedSpace c d
    IsLocalDiffeomorphAt (𝓡∂ (p + q + 1 + 1)) ((𝓡∂ (p + 1)).prod (𝓡∂ (q + 1))) 1
      (Subtype.val : offCornerOpens p q M N → M × N) z := by
  let _ := roundedChartedSpace c d
  exact (isLocalDiffeomorph_subtype_val z).comp _ _
    ((isLocalDiffeomorphAt_id_roundedChartedSpace c d z.property).of_le hk)

/-- The orientation of the complement of the corner, pulled back from the product orientation. -/
private def offCornerOrientation :
    letI := roundedChartedSpace c d
    Manifold.Orientation (𝓡∂ (p + q + 1 + 1)) (offCornerOpens p q M N) (Fin (p + q + 1 + 1)) :=
  letI := roundedChartedSpace c d
  haveI := (isManifold_roundedChartedSpace c d).of_le hk
  (reindexedProdOrientation o₁ o₂).pullback (f := (Subtype.val : offCornerOpens p q M N → M × N))
    (fun z ↦ (isLocalDiffeomorphAt_val_offCornerOpens c d hk z).contMDiffAt)
    (fun z ↦ (isLocalDiffeomorphAt_val_offCornerOpens c d hk z).isInvertible_mfderiv one_ne_zero)
    (by simp)

include hk in
/-- On the overlap of the two pieces, their inclusions carry their orientations to the same
tangent orientation. -/
private theorem map_orientationAt_offCornerOpens_eq (x : offCornerOpens p q M N)
    (y : (↥((𝓡∂ (p + 1)).boundary M) × ↥((𝓡∂ (q + 1)).boundary N)) × roundedSquare)
    (hxy : (x : M × N) = roundedCorner c d y) :
    letI := roundedChartedSpace c d
    haveI := (isManifold_roundedChartedSpace c d).of_le hk
    _root_.Orientation.map (Fin (p + q + 1 + 1))
        ((isLocalDiffeomorph_subtype_val (I := 𝓡∂ (p + q + 1 + 1)) (n := 1) x
          ).mfderivToContinuousLinearEquiv one_ne_zero).toLinearEquiv
        ((offCornerOrientation c d hk o₁ o₂).orientationAt x) =
      _root_.Orientation.map (Fin (p + q + 1 + 1))
        ((IsLocalDiffeomorph.of_le (isLocalDiffeomorph_roundedCorner c d) hk y
          ).mfderivToContinuousLinearEquiv one_ne_zero).toLinearEquiv
        ((cornerOrientation o₁ o₂).orientationAt y) := by
  let _ := roundedChartedSpace c d
  have := (isManifold_roundedChartedSpace c d).of_le hk
  have hg := IsLocalDiffeomorph.of_le (isLocalDiffeomorph_roundedCorner c d) hk
  let P : Opens ((↥((𝓡∂ (p + 1)).boundary M) × ↥((𝓡∂ (q + 1)).boundary N)) × roundedSquare) :=
    ⟨roundedCorner c d ⁻¹' offCornerOpens p q M N,
      (offCornerOpens p q M N).isOpen.preimage (isOpenEmbedding_roundedCorner c d).continuous⟩
  have hyP : y ∈ P := by
    -- Membership in the `Opens` structure `P` is not an equation that `rw` can use; `change` reads
    -- it as membership in the preimage that defines `P`.
    change roundedCorner c d y ∈ offCornerOpens p q M N
    rw [← hxy]
    exact x.property
  obtain rfl : x = ⟨roundedCorner c d y, hyP⟩ := Subtype.ext hxy
  let ρ : P → offCornerOpens p q M N := fun w ↦ ⟨roundedCorner c d w, w.property⟩
  have hρ : Subtype.val ∘ ρ = roundedCorner c d ∘ Subtype.val := rfl
  have hρ' : MDifferentiableAt (((𝓡 p).prod (𝓡 q)).prod (𝓡∂ (1 + 1))) (𝓡∂ (p + q + 1 + 1)) ρ
      ⟨y, hyP⟩ := by
    refine Manifold.mdifferentiableAt_subtype_val_comp_iff.mp ?_
    rw [hρ]
    exact ((hg y).mdifferentiableAt one_ne_zero).comp _
      (contMDiff_subtypeVal.mdifferentiableAt one_ne_zero)
  refine map_orientationAt_eq_of_comp_eventuallyEq (hf := isLocalDiffeomorph_subtype_val)
    (hg := hg) (oP := (cornerOrientation o₁ o₂).restrict P)
    (ρ₁ := ρ) (ρ₂ := Subtype.val) (w := ⟨y, hyP⟩) (hρ₁ := ?_)
    (hρ₂ := isOrientationPreservingAt_restrict _ _ _) (hρ := Eventually.of_forall fun _ ↦ rfl)
  refine IsOrientationPreservingAt.of_comp (isOrientationPreservingAt_pullback _ _ _ _ _) ?_ hρ'
  -- The goal's map is `fun w ↦ (ρ w).val`, which is `Subtype.val ∘ ρ` only up to unfolding
  -- `Function.comp`, so it is not a rewrite target.
  change IsOrientationPreservingAt _ _ (Subtype.val ∘ ρ) _
  rw [hρ, isOrientationPreservingAt_restrict_comp_subtype_val_iff]
  have h : roundedCorner c d y ∉ ((𝓡∂ (p + 1)).boundary M) ×ˢ ((𝓡∂ (q + 1)).boundary N) := hyP
  rw [roundedCorner_apply] at h
  exact isOrientationPreservingAt_roundedCorner c d hk o₁ o₂
    ((c.prodMk_notMem_boundary_prod_iff d (y.1.1, _) (y.1.2, _)).1 h)

omit [IsManifold (𝓡∂ (p + 1)) 1 M] [IsManifold (𝓡∂ (q + 1)) 1 N]
  [IsManifold (𝓡∂ (p + 1)) k M] [IsManifold (𝓡∂ (q + 1)) k N] in
/-- The complement of the corner and the range of the corner chart cover `M × N`. -/
private theorem range_val_union_range_roundedCorner :
    range (Subtype.val : offCornerOpens p q M N → M × N) ∪ range (roundedCorner c d) = univ := by
  refine eq_univ_of_forall fun z ↦ ?_
  by_cases hz : z ∈ offCornerOpens p q M N
  · exact Or.inl ⟨⟨z, hz⟩, rfl⟩
  have hz' : z ∈ ((𝓡∂ (p + 1)).boundary M) ×ˢ ((𝓡∂ (q + 1)).boundary N) := not_not.1 hz
  exact Or.inr ⟨((⟨z.1, hz'.1⟩, ⟨z.2, hz'.2⟩),
    roundedSquareHomeomorph (normalIioOpensZero one_pos, normalIioOpensZero one_pos)),
    roundedCorner_zero c d (⟨z.1, hz'.1⟩, ⟨z.2, hz'.2⟩)⟩

/-- **The orientation of the rounded product** `M × N`: the orientation of the rounded charts that
agrees with the product orientation of `o₁` and `o₂` off the corner
(`TauCeti.isOrientationPreservingAt_id_roundedOrientation`). -/
def roundedOrientation :
    letI := roundedChartedSpace c d
    Manifold.Orientation (𝓡∂ (p + q + 1 + 1)) (M × N) (Fin (p + q + 1 + 1)) :=
  letI := roundedChartedSpace c d
  haveI := (isManifold_roundedChartedSpace c d).of_le hk
  Manifold.Orientation.glue (n := 1) isLocalDiffeomorph_subtype_val
    (IsLocalDiffeomorph.of_le (isLocalDiffeomorph_roundedCorner c d) hk) Subtype.val_injective
    (isOpenEmbedding_roundedCorner c d).injective (range_val_union_range_roundedCorner c d)
    (fun x y hxy ↦ map_orientationAt_offCornerOpens_eq c d hk o₁ o₂ x y hxy)

include hk in
/-- Off the corner `∂M × ∂N`, the identity of `M × N` preserves orientation from the rounded
orientation to the product orientation. -/
theorem isOrientationPreservingAt_id_roundedOrientation {z : M × N}
    (hz : z ∉ ((𝓡∂ (p + 1)).boundary M) ×ˢ ((𝓡∂ (q + 1)).boundary N)) :
    letI := roundedChartedSpace c d
    haveI := (isManifold_roundedChartedSpace c d).of_le hk
    IsOrientationPreservingAt (roundedOrientation c d hk o₁ o₂) (reindexedProdOrientation o₁ o₂)
      id z := by
  let _ := roundedChartedSpace c d
  have := (isManifold_roundedChartedSpace c d).of_le hk
  let x : offCornerOpens p q M N := ⟨z, hz⟩
  exact IsOrientationPreservingAt.of_comp_right (g := id) (f := Subtype.val) (x := x)
    (isOrientationPreservingAt_pullback _ _ _ _ x)
    (isOrientationPreservingAt_glue_left _ _ _ _ _ _ x)
    (((isLocalDiffeomorphAt_id_roundedChartedSpace c d hz).of_le hk).mdifferentiableAt
      one_ne_zero)

omit [IsManifold (𝓡∂ (p + 1)) 1 M] [IsManifold (𝓡∂ (q + 1)) 1 N]
  [IsManifold (𝓡∂ (p + 1)) k M] [IsManifold (𝓡∂ (q + 1)) k N] in
/-- The interior points `M° × N°` lie off the corner `∂M × ∂N`. -/
private theorem notMem_boundary_prod_of_mem_interior_prod {z : M × N}
    (hz : z ∈ (𝓡∂ (p + 1)).interior M ×ˢ (𝓡∂ (q + 1)).interior N) :
    z ∉ ((𝓡∂ (p + 1)).boundary M) ×ˢ ((𝓡∂ (q + 1)).boundary N) := fun h ↦ by
  have h₁ := hz.1
  rw [← ModelWithCorners.compl_boundary] at h₁
  exact h₁ h.1

include hk in
/-- **The rounded orientation is characterized by the interior**: an orientation of the rounded
product is the rounded orientation exactly when the identity preserves orientation from it to the
product orientation at the interior points `M° × N°`. -/
theorem eq_roundedOrientation_iff :
    letI := roundedChartedSpace c d
    haveI := (isManifold_roundedChartedSpace c d).of_le hk
    ∀ o : Manifold.Orientation (𝓡∂ (p + q + 1 + 1)) (M × N) (Fin (p + q + 1 + 1)),
      o = roundedOrientation c d hk o₁ o₂ ↔
        ∀ z ∈ (𝓡∂ (p + 1)).interior M ×ˢ (𝓡∂ (q + 1)).interior N,
          IsOrientationPreservingAt o (reindexedProdOrientation o₁ o₂) id z := by
  let _ := roundedChartedSpace c d
  have := (isManifold_roundedChartedSpace c d).of_le hk
  intro o
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro rfl z hz
    exact isOrientationPreservingAt_id_roundedOrientation c d hk o₁ o₂
      (notMem_boundary_prod_of_mem_interior_prod hz)
  ext z
  -- The interior points are dense, and there the identity preserves orientation from `o` to the
  -- rounded orientation, since both are carried to the product orientation.
  have hd : Dense ((𝓡∂ (p + 1)).interior M ×ˢ (𝓡∂ (q + 1)).interior N) := by
    rw [← interior_roundedChartedSpace c d]
    exact ModelWithCorners.dense_interior_of_finiteDimensional
  refine (isOrientationPreservingAt_id o z).orientationAt_eq
    (Manifold.Orientation.isOrientationPreservingAt_of_mem_closure (hd z) contMDiffAt_id
      ⟨ContinuousLinearEquiv.refl ℝ _, mfderiv_id.symm⟩ fun w hw ↦ ?_)
  exact (isOrientationPreservingAt_id_roundedOrientation c d hk o₁ o₂
    (notMem_boundary_prod_of_mem_interior_prod hw)).of_comp (h w hw) mdifferentiableAt_id

include hk in
/-- **Orientations between rounded products.** A positive-order diffeomorphism `F` between rounded
products preserves the rounded orientations everywhere if it preserves the product orientations at
the interior points. -/
theorem isOrientationPreservingAt_roundedOrientation_of_interior {M' N' : Type*}
    [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace (p + 1)) M']
    [TopologicalSpace N'] [ChartedSpace (EuclideanHalfSpace (q + 1)) N']
    [IsManifold (𝓡∂ (p + 1)) 1 M'] [IsManifold (𝓡∂ (q + 1)) 1 N']
    [IsManifold (𝓡∂ (p + 1)) k M'] [IsManifold (𝓡∂ (q + 1)) k N']
    (c' : SmoothCollar p k M') (d' : SmoothCollar q k N')
    (o₁' : Manifold.Orientation (𝓡∂ (p + 1)) M' (Fin (p + 1)))
    (o₂' : Manifold.Orientation (𝓡∂ (q + 1)) N' (Fin (q + 1))) {m : WithTop ℕ∞}
    (F : @Diffeomorph ℝ _ _ _ _ _ _ _ _ _ _ _ (𝓡∂ (p + q + 1 + 1)) (𝓡∂ (p + q + 1 + 1))
      (M × N) _ (roundedChartedSpace c d) (M' × N') _ (roundedChartedSpace c' d') m)
    (hm : 1 ≤ m)
    (hF : ∀ z ∈ (𝓡∂ (p + 1)).interior M ×ˢ (𝓡∂ (q + 1)).interior N,
      IsOrientationPreservingAt (reindexedProdOrientation o₁ o₂)
        (reindexedProdOrientation o₁' o₂') F z)
    (z : M × N) :
    letI := roundedChartedSpace c d
    letI := roundedChartedSpace c' d'
    haveI := (isManifold_roundedChartedSpace c d).of_le hk
    haveI := (isManifold_roundedChartedSpace c' d').of_le hk
    IsOrientationPreservingAt (roundedOrientation c d hk o₁ o₂)
      (roundedOrientation c' d' hk o₁' o₂') F z := by
  let _ := roundedChartedSpace c d
  let _ := roundedChartedSpace c' d'
  have := (isManifold_roundedChartedSpace c d).of_le hk
  have := (isManifold_roundedChartedSpace c' d').of_le hk
  have hm0 : m ≠ 0 := fun h ↦ by simp [h] at hm
  have hF₁ := F.contMDiff.of_le hm
  have hdF := fun w ↦ F.isInvertible_mfderiv hm0 (x := w)
  set o := (roundedOrientation c' d' hk o₁' o₂').pullback (f := F) hF₁ hdF (by simp) with ho
  -- The pullback along `F` of the target orientation is the source orientation.
  have h : o = roundedOrientation c d hk o₁ o₂ := by
    refine (eq_roundedOrientation_iff c d hk o₁ o₂ o).2 fun w hw ↦ ?_
    have hFw : F w ∈ (𝓡∂ (p + 1)).interior M' ×ˢ (𝓡∂ (q + 1)).interior N' := by
      rwa [← interior_roundedChartedSpace c' d', ← mem_preimage, F.preimage_interior hm0,
        interior_roundedChartedSpace c d]
    have h' := (isOrientationPreservingAt_id_roundedOrientation c' d' hk o₁' o₂'
      (notMem_boundary_prod_of_mem_interior_prod hFw)).comp
        (isOrientationPreservingAt_pullback _ hF₁ hdF (by simp) w)
    exact (hF w hw).of_comp h' (((isLocalDiffeomorphAt_id_roundedChartedSpace c d
      (notMem_boundary_prod_of_mem_interior_prod hw)).of_le hk).mdifferentiableAt one_ne_zero)
  rw [← h, ho]
  exact isOrientationPreservingAt_pullback _ _ _ _ z

/-- Reversing the first factor reverses the orientation of the rounded product. -/
@[simp]
theorem roundedOrientation_neg_left :
    letI := roundedChartedSpace c d
    haveI := (isManifold_roundedChartedSpace c d).of_le hk
    roundedOrientation c d hk (-o₁) o₂ = -roundedOrientation c d hk o₁ o₂ := by
  let _ := roundedChartedSpace c d
  have := (isManifold_roundedChartedSpace c d).of_le hk
  refine ((eq_roundedOrientation_iff c d hk (-o₁) o₂ _).2 fun z hz ↦ ?_).symm
  rw [reindexedProdOrientation_neg_left, isOrientationPreservingAt_neg_left,
    isOrientationReversingAt_neg_right]
  exact (eq_roundedOrientation_iff c d hk o₁ o₂ _).1 rfl z hz

/-- Reversing the second factor reverses the orientation of the rounded product. -/
@[simp]
theorem roundedOrientation_neg_right :
    letI := roundedChartedSpace c d
    haveI := (isManifold_roundedChartedSpace c d).of_le hk
    roundedOrientation c d hk o₁ (-o₂) = -roundedOrientation c d hk o₁ o₂ := by
  let _ := roundedChartedSpace c d
  have := (isManifold_roundedChartedSpace c d).of_le hk
  refine ((eq_roundedOrientation_iff c d hk o₁ (-o₂) _).2 fun z hz ↦ ?_).symm
  rw [reindexedProdOrientation_neg_right, isOrientationPreservingAt_neg_left,
    isOrientationReversingAt_neg_right]
  exact (eq_roundedOrientation_iff c d hk o₁ o₂ _).1 rfl z hz

end Glue

end TauCeti
