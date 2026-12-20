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

* `TauCeti.roundedOrientation c d hk o₁ o₂`: the orientation of the rounded product.

## Main results

* `TauCeti.isOrientationPreservingAt_id_roundedOrientation`: off the corner, the identity
  preserves orientations from the rounded orientation to the product orientation.
* `TauCeti.eq_roundedOrientation_iff`: this property at the interior points characterizes the
  rounded orientation.
-/

public noncomputable section

open Set Function Filter TopologicalSpace Topology
open scoped Manifold ContDiff

namespace TauCeti

open _root_.TauCeti.EuclideanHalfSpace Manifold.Orientation

attribute [local instance] isManifold_boundary

/-! ### The rounded square -/

/-- The nonzero collar depths form a preconnected set. -/
private theorem isPreconnected_setOf_ne_zero :
    IsPreconnected {s : normalIioOpens 1 | (s : EuclideanHalfSpace 1).val 0 ≠ 0} := by
  have hB : IsPreconnected {r : Ico (0 : ℝ) 1 | (r : ℝ) ≠ 0} := by
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
    convert isPreconnected_Ioo (a := (0 : ℝ)) (b := 1) using 1
    ext r
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact ⟨lt_of_le_of_ne r.property.1 (Ne.symm hr), r.property.2⟩
    · intro hr
      exact ⟨⟨r, hr.1.le, hr.2⟩, hr.1.ne', rfl⟩
  convert (homeomorphNormalIioOpens 1).isPreconnected_preimage.2 hB using 1
  ext s
  change _ ↔ ((homeomorphNormalIioOpens 1 s : ℝ) ≠ 0)
  rw [coe_homeomorphNormalIioOpens]
  exact Iff.rfl

/-- The collar depth `1 / 2`. -/
private def halfDepth : normalIioOpens 1 :=
  (homeomorphNormalIioOpens 1).symm ⟨1 / 2, by norm_num, by norm_num⟩

private theorem halfDepth_ne_zero : (halfDepth : EuclideanHalfSpace 1).val 0 ≠ 0 := by
  rw [← coe_homeomorphNormalIioOpens, halfDepth, Homeomorph.apply_symm_apply]
  norm_num

/-- The pairs of collar depths off the corner form a preconnected set. -/
private theorem isPreconnected_offCorner :
    IsPreconnected {z : normalIioOpens 1 × normalIioOpens 1 |
      (z.1 : EuclideanHalfSpace 1).val 0 ≠ 0 ∨ (z.2 : EuclideanHalfSpace 1).val 0 ≠ 0} := by
  have h₁ := isPreconnected_setOf_ne_zero.prod (isPreconnected_univ (X := normalIioOpens 1))
  have h₂ := (isPreconnected_univ (X := normalIioOpens 1)).prod isPreconnected_setOf_ne_zero
  convert IsPreconnected.union (halfDepth, halfDepth)
    (show (halfDepth, halfDepth) ∈
        {s : normalIioOpens 1 | (s : EuclideanHalfSpace 1).val 0 ≠ 0} ×ˢ univ from
      ⟨halfDepth_ne_zero, trivial⟩)
    (show (halfDepth, halfDepth) ∈
        univ ×ˢ {s : normalIioOpens 1 | (s : EuclideanHalfSpace 1).val 0 ≠ 0} from
      ⟨trivial, halfDepth_ne_zero⟩) h₁ h₂ using 1
  ext z
  simp [mem_prod]

/-- The standard orientation of the half-plane, restricted to the rounded square. -/
private def roundedSquareModelOrientation :
    Manifold.Orientation (𝓡∂ (1 + 1)) roundedSquare (Fin (1 + 1)) :=
  (Manifold.Orientation.model (I := 𝓡∂ (1 + 1))
    (EuclideanSpace.basisFun (Fin (1 + 1)) ℝ).toBasis.orientation (by simp)).restrict roundedSquare

open Classical in
/-- The orientation of the rounded square in which unrounding preserves orientations to the
product of the standard orientations of the collar depths. -/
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
  set S := roundedSquareHomeomorph '' {z : normalIioOpens 1 × normalIioOpens 1 |
    (z.1 : EuclideanHalfSpace 1).val 0 ≠ 0 ∨ (z.2 : EuclideanHalfSpace 1).val 0 ≠ 0}
  have hS : IsPreconnected S := isPreconnected_offCorner.image _
    roundedSquareHomeomorph.continuous.continuousOn
  have hmem : ∀ v ∈ S, ((roundedSquareHomeomorph.symm v).1 : EuclideanHalfSpace 1).val 0 ≠ 0 ∨
      ((roundedSquareHomeomorph.symm v).2 : EuclideanHalfSpace 1).val 0 ≠ 0 := by
    rintro _ ⟨z, hz, rfl⟩
    simpa using hz
  have hf : ∀ v ∈ S, ContMDiffAt (𝓡∂ (1 + 1)) ((𝓡∂ 1).prod (𝓡∂ 1)) 1
      roundedSquareHomeomorph.symm v := fun v hv ↦
    (isLocalDiffeomorphAt_roundedSquareHomeomorph_symm (hmem v hv)).contMDiffAt
  have hd : ∀ v ∈ S, (mfderiv (𝓡∂ (1 + 1)) ((𝓡∂ 1).prod (𝓡∂ 1))
      roundedSquareHomeomorph.symm v).IsInvertible := fun v hv ↦
    (isLocalDiffeomorphAt_roundedSquareHomeomorph_symm (n := 1) (hmem v hv)).isInvertible_mfderiv
      one_ne_zero
  have h₀ : roundedSquareHomeomorph (halfDepth, halfDepth) ∈ S := by
    exact ⟨(halfDepth, halfDepth), .inl halfDepth_ne_zero, rfl⟩
  have hw' : w ∈ S := ⟨_, hw, roundedSquareHomeomorph.apply_symm_apply w⟩
  rw [roundedSquareOrientation]
  split_ifs with h
  · exact (hS.isOrientationPreservingAt_iff hf hd _ _ h₀ hw').1 h
  · refine (hS.isOrientationPreservingAt_iff hf hd _ _ h₀ hw').1 ?_
    rw [isOrientationPreservingAt_neg_left]
    obtain ⟨e, he⟩ := hd _ h₀
    exact (isOrientationPreservingAt_or_isOrientationReversingAt _ _ _ _ e he).resolve_left h

/-! ### Exchanging the middle factors -/

section ProdProdProdComm

variable {A B S T : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace S]
  [TopologicalSpace T] {EA EB ES ET HA HB HS HT : Type*}
  [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA] [TopologicalSpace HA]
  [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB] [TopologicalSpace HB]
  [NormedAddCommGroup ES] [NormedSpace ℝ ES] [FiniteDimensional ℝ ES] [TopologicalSpace HS]
  [NormedAddCommGroup ET] [NormedSpace ℝ ET] [FiniteDimensional ℝ ET] [TopologicalSpace HT]
  {IA : ModelWithCorners ℝ EA HA} {IB : ModelWithCorners ℝ EB HB}
  {IS : ModelWithCorners ℝ ES HS} {IT : ModelWithCorners ℝ ET HT}
  [ChartedSpace HA A] [ChartedSpace HB B] [ChartedSpace HS S] [ChartedSpace HT T]
  [IsManifold IA 1 A] [IsManifold IB 1 B] [IsManifold IS 1 S] [IsManifold IT 1 T]
  {a b s t : ℕ}

/-- **Exchanging the middle factors** of `(A × B) × (S × T)` preserves the product orientations,
up to the sign `(-1) ^ (b * s)`. -/
private theorem isOrientationPreservingAt_prodProdProdComm
    (oA : Manifold.Orientation IA A (Fin a)) (oB : Manifold.Orientation IB B (Fin b))
    (oS : Manifold.Orientation IS S (Fin s)) (oT : Manifold.Orientation IT T (Fin t))
    (x : (A × B) × (S × T)) :
    IsOrientationPreservingAt ((oA.prod oB).prod (oS.prod oT))
      (if Even (b * s) then ((oA.prod oS).prod (oB.prod oT)).reindex (finCongr (by omega))
        else -((oA.prod oS).prod (oB.prod oT)).reindex (finCongr (by omega)))
      (Equiv.prodProdProdComm A B S T) x := by
  let D : TangentSpace ((IA.prod IB).prod (IS.prod IT)) x ≃L[ℝ]
      TangentSpace ((IA.prod IS).prod (IB.prod IT)) (Equiv.prodProdProdComm A B S T x) :=
    ContinuousLinearEquiv.prodProdProdComm ℝ EA EB ES ET
  have hD : (D : TangentSpace ((IA.prod IB).prod (IS.prod IT)) x →L[ℝ] _) =
      mfderiv ((IA.prod IB).prod (IS.prod IT)) ((IA.prod IS).prod (IB.prod IT))
        (Equiv.prodProdProdComm A B S T) x := by
    have h₁ := hasMFDerivAt_fst (I := IA.prod IB) (I' := IS.prod IT) x
    have h₂ := hasMFDerivAt_snd (I := IA.prod IB) (I' := IS.prod IT) x
    have h := (((hasMFDerivAt_fst (I := IA) (I' := IB) x.1).comp x h₁).prodMk
        ((hasMFDerivAt_fst (I := IS) (I' := IT) x.2).comp x h₂)).prodMk
      (((hasMFDerivAt_snd (I := IA) (I' := IB) x.1).comp x h₁).prodMk
        ((hasMFDerivAt_snd (I := IS) (I' := IT) x.2).comp x h₂))
    have e : ⇑(Equiv.prodProdProdComm A B S T) = fun y ↦ (((Prod.fst ∘ Prod.fst) y,
        (Prod.fst ∘ Prod.snd) y), (Prod.snd ∘ Prod.fst) y, (Prod.snd ∘ Prod.snd) y) := rfl
    rw [e, h.mfderiv]
    rfl
  refine (isOrientationPreservingAt_iff_of_coe_eq _ _ _ x D hD).2 ?_
  rw [orientationAt_prod, orientationAt_prod, orientationAt_prod]
  have := _root_.Orientation.map_prodProdProdComm_prod (oA.orientationAt x.1.1)
    (oB.orientationAt x.1.2) (oS.orientationAt x.2.1) (oT.orientationAt x.2.2)
    (by simpa using oA.finrank_tangentSpace_eq x.1.1)
    (by simpa using oB.finrank_tangentSpace_eq x.1.2)
    (by simpa using oS.finrank_tangentSpace_eq x.2.1)
    (by simpa using oT.finrank_tangentSpace_eq x.2.2)
  convert this using 1
  split_ifs with h
  · rw [h.neg_one_pow, one_smul, orientationAt_reindex, orientationAt_prod, orientationAt_prod,
      orientationAt_prod]
    rfl
  · rw [(Nat.not_even_iff_odd.1 h).neg_one_pow, orientationAt_neg, orientationAt_reindex,
      orientationAt_prod, orientationAt_prod, orientationAt_prod, Module.Ray.neg_units_smul,
      one_smul]
    rfl

end ProdProdProdComm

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
def roundedProdOrientation :
    Manifold.Orientation ((𝓡∂ (p + 1)).prod (𝓡∂ (q + 1))) (M × N) (Fin (p + q + 1 + 1)) :=
  ((o₁.prod o₂).reindex (finCongr (by omega : p + 1 + (q + 1) = p + q + (1 + 1)))).reindex
    (finCongr (by omega))

/-- The orientation of the domain of the corner chart: the product of the boundary orientations
and of an orientation of the rounded square, with the signs that make the corner chart preserve
orientations to the product orientation. -/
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
    IsOrientationPreservingAt (cornerOrientation o₁ o₂) (roundedProdOrientation o₁ o₂)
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
  -- Regrouping the factors.
  have h₂ := isOrientationPreservingAt_prodProdProdComm (boundaryOrientation o₁')
    (boundaryOrientation o₂') normalIioOrientation normalIioOrientation
    (Prod.map id roundedSquareHomeomorph.symm y)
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
    split_ifs at h₂ ⊢ with hq
    · exact IsOrientationPreservingAt.comp
        (f := ⇑(Equiv.prodProdProdComm _ _ _ _) ∘ Prod.map id roundedSquareHomeomorph.symm)
        h₃ (h₂.comp h₁)
    · rw [isOrientationPreservingAt_neg_right] at h₂
      have := h₂.comp_preserving h₁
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
  is_open' := by
    refine (IsClosed.prod ?_ ?_).isOpen_compl <;> rw [← ModelWithCorners.compl_interior] <;>
      exact (ModelWithCorners.isOpen_interior_of_finiteDimensional _ _).isClosed_compl

/-- The charts of the domain of the corner chart, with the factors grouped as `∂M × (∂N × R)`. -/
@[instance_reducible]
private def cornerChartedSpace :
    ChartedSpace (EuclideanHalfSpace (p + q + 1 + 1))
      (↥((𝓡∂ (p + 1)).boundary M) × (↥((𝓡∂ (q + 1)).boundary N) × roundedSquare)) :=
  letI := prodHalfSpaceChartedSpace (p := q) (q := 1) (M := ↥((𝓡∂ (q + 1)).boundary N))
    (N := roundedSquare)
  prodHalfSpaceChartedSpace (p := p) (q := q + 1)

attribute [local instance] cornerChartedSpace

private theorem isManifold_cornerChartedSpace :
    IsManifold (𝓡∂ (p + q + 1 + 1)) 1
      (↥((𝓡∂ (p + 1)).boundary M) × (↥((𝓡∂ (q + 1)).boundary N) × roundedSquare)) :=
  letI := prodHalfSpaceChartedSpace (p := q) (q := 1) (M := ↥((𝓡∂ (q + 1)).boundary N))
    (N := roundedSquare)
  haveI := isManifold_prodHalfSpaceChartedSpace (p := q) (q := 1) (M := ↥((𝓡∂ (q + 1)).boundary N))
    (N := roundedSquare) 1
  isManifold_prodHalfSpaceChartedSpace (p := p) (q := q + 1) 1

attribute [local instance] isManifold_cornerChartedSpace

variable (M N) in
/-- From the charts of the corner domain to the product charts of its three factors. -/
private def cornerDiffeo :
    (↥((𝓡∂ (p + 1)).boundary M) × (↥((𝓡∂ (q + 1)).boundary N) × roundedSquare))
      ≃ₘ^1⟮𝓡∂ (p + q + 1 + 1), ((𝓡 p).prod (𝓡 q)).prod (𝓡∂ (1 + 1))⟯
      ((↥((𝓡∂ (p + 1)).boundary M) × ↥((𝓡∂ (q + 1)).boundary N)) × roundedSquare) :=
  letI := prodHalfSpaceChartedSpace (p := q) (q := 1) (M := ↥((𝓡∂ (q + 1)).boundary N))
    (N := roundedSquare)
  (prodHalfSpaceDiffeomorph (p := p) (q := q + 1) (M := ↥((𝓡∂ (p + 1)).boundary M))
      (N := ↥((𝓡∂ (q + 1)).boundary N) × roundedSquare) 1).trans
    ((Diffeomorph.prodCongrOfModels (Diffeomorph.refl (𝓡 p) ↥((𝓡∂ (p + 1)).boundary M) 1)
      (prodHalfSpaceDiffeomorph (p := q) (q := 1) (M := ↥((𝓡∂ (q + 1)).boundary N))
        (N := roundedSquare) 1)).trans
      (Diffeomorph.prodAssocOfModels (𝓡 p) (𝓡 q) (𝓡∂ (1 + 1)) ↥((𝓡∂ (p + 1)).boundary M)
        ↥((𝓡∂ (q + 1)).boundary N) roundedSquare 1).symm)

omit [IsManifold (𝓡∂ (p + 1)) 1 M] [IsManifold (𝓡∂ (q + 1)) 1 N] in
private theorem cornerDiffeo_apply
    (x : ↥((𝓡∂ (p + 1)).boundary M) × (↥((𝓡∂ (q + 1)).boundary N) × roundedSquare)) :
    cornerDiffeo M N x = ((x.1, x.2.1), x.2.2) := by
  simp only [cornerDiffeo, Diffeomorph.coe_trans, comp_apply, coe_prodHalfSpaceDiffeomorph,
    Diffeomorph.coe_prodCongrOfModels, Diffeomorph.coe_refl,
    Diffeomorph.prodAssocOfModels_symm_apply, Prod.map_id, id_eq]

variable [IsManifold (𝓡∂ (p + 1)) k M] [IsManifold (𝓡∂ (q + 1)) k N]
  (c : SmoothCollar p k M) (d : SmoothCollar q k N) (hk : 1 ≤ k)
  (o₁ : Manifold.Orientation (𝓡∂ (p + 1)) M (Fin (p + 1)))
  (o₂ : Manifold.Orientation (𝓡∂ (q + 1)) N (Fin (q + 1)))

/-- The corner chart, read on the corner domain `∂M × (∂N × R)`. -/
private def cornerMap :
    ↥((𝓡∂ (p + 1)).boundary M) × (↥((𝓡∂ (q + 1)).boundary N) × roundedSquare) → M × N :=
  roundedCorner c d ∘ cornerDiffeo M N

omit [IsManifold (𝓡∂ (p + 1)) 1 M] [IsManifold (𝓡∂ (q + 1)) 1 N] in
include hk in
private theorem isLocalDiffeomorph_cornerMap :
    letI := roundedChartedSpace c d
    IsLocalDiffeomorph (𝓡∂ (p + q + 1 + 1)) (𝓡∂ (p + q + 1 + 1)) 1 (cornerMap c d) := by
  let _ := roundedChartedSpace c d
  intro y
  exact ((cornerDiffeo M N).isLocalDiffeomorph y).comp _ _
    (IsLocalDiffeomorph.of_le (isLocalDiffeomorph_roundedCorner c d) hk _)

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
  (roundedProdOrientation o₁ o₂).pullback (f := (Subtype.val : offCornerOpens p q M N → M × N))
    (fun z ↦ (isLocalDiffeomorphAt_val_offCornerOpens c d hk z).contMDiffAt)
    (fun z ↦ (isLocalDiffeomorphAt_val_offCornerOpens c d hk z).isInvertible_mfderiv one_ne_zero)
    (by simp)

/-- The orientation of the corner domain, pulled back from the orientation of the corner chart's
domain with product charts. -/
private def cornerDomainOrientation :
    Manifold.Orientation (𝓡∂ (p + q + 1 + 1))
      (↥((𝓡∂ (p + 1)).boundary M) × (↥((𝓡∂ (q + 1)).boundary N) × roundedSquare))
      (Fin (p + q + 1 + 1)) :=
  (cornerOrientation o₁ o₂).pullback (cornerDiffeo M N).contMDiff
    (fun y ↦ ((cornerDiffeo M N).isLocalDiffeomorph y).isInvertible_mfderiv one_ne_zero) (by simp)

omit [IsManifold (𝓡∂ (p + 1)) k M] [IsManifold (𝓡∂ (q + 1)) k N] in
include hk in
/-- Off the corner, the corner chart preserves orientations from the orientation of the corner
domain to the product orientation. -/
private theorem isOrientationPreservingAt_cornerMap
    {y : ↥((𝓡∂ (p + 1)).boundary M) × (↥((𝓡∂ (q + 1)).boundary N) × roundedSquare)}
    (hy : cornerMap c d y ∈ offCornerOpens p q M N) :
    IsOrientationPreservingAt (cornerDomainOrientation o₁ o₂) (roundedProdOrientation o₁ o₂)
      (cornerMap c d) y := by
  have hy' : ((roundedSquareHomeomorph.symm y.2.2).1 : EuclideanHalfSpace 1).val 0 ≠ 0 ∨
      ((roundedSquareHomeomorph.symm y.2.2).2 : EuclideanHalfSpace 1).val 0 ≠ 0 := by
    have h : cornerMap c d y ∉ ((𝓡∂ (p + 1)).boundary M) ×ˢ ((𝓡∂ (q + 1)).boundary N) := hy
    rw [cornerMap, comp_apply, cornerDiffeo_apply, roundedCorner_apply, mem_prod, not_and_or,
      ← mem_compl_iff, ← mem_compl_iff, ModelWithCorners.compl_boundary,
      ModelWithCorners.compl_boundary] at h
    exact h.imp (c.apply_mem_interior_iff _).1 (d.apply_mem_interior_iff _).1
  have h := isOrientationPreservingAt_roundedCorner c d hk o₁ o₂ (y := cornerDiffeo M N y)
    (by rwa [cornerDiffeo_apply])
  exact h.comp (isOrientationPreservingAt_pullback _ _ _ _ y)

include hk in
/-- On the overlap of the two pieces, their inclusions carry their orientations to the same
tangent orientation. -/
private theorem map_orientationAt_offCornerOpens_eq (x : offCornerOpens p q M N)
    (y : ↥((𝓡∂ (p + 1)).boundary M) × (↥((𝓡∂ (q + 1)).boundary N) × roundedSquare))
    (hxy : (x : M × N) = cornerMap c d y) :
    letI := roundedChartedSpace c d
    haveI := (isManifold_roundedChartedSpace c d).of_le hk
    _root_.Orientation.map (Fin (p + q + 1 + 1))
        ((isLocalDiffeomorph_subtype_val (I := 𝓡∂ (p + q + 1 + 1)) (n := 1) x
          ).mfderivToContinuousLinearEquiv one_ne_zero).toLinearEquiv
        ((offCornerOrientation c d hk o₁ o₂).orientationAt x) =
      _root_.Orientation.map (Fin (p + q + 1 + 1))
        ((isLocalDiffeomorph_cornerMap c d hk y).mfderivToContinuousLinearEquiv
          one_ne_zero).toLinearEquiv
        ((cornerDomainOrientation o₁ o₂).orientationAt y) := by
  let _ := roundedChartedSpace c d
  have := (isManifold_roundedChartedSpace c d).of_le hk
  let P : Opens (↥((𝓡∂ (p + 1)).boundary M) × (↥((𝓡∂ (q + 1)).boundary N) × roundedSquare)) :=
    ⟨cornerMap c d ⁻¹' offCornerOpens p q M N,
      (offCornerOpens p q M N).isOpen.preimage
        ((isOpenEmbedding_roundedCorner c d).continuous.comp (cornerDiffeo M N).continuous)⟩
  have hyP : y ∈ P := by
    change cornerMap c d y ∈ offCornerOpens p q M N
    rw [← hxy]
    exact x.property
  obtain rfl : x = ⟨cornerMap c d y, hyP⟩ := Subtype.ext hxy
  let ρ : P → offCornerOpens p q M N := fun w ↦ ⟨cornerMap c d w, w.property⟩
  have hρ : Subtype.val ∘ ρ = cornerMap c d ∘ Subtype.val := rfl
  have hρ' : MDifferentiableAt (𝓡∂ (p + q + 1 + 1)) (𝓡∂ (p + q + 1 + 1)) ρ ⟨y, hyP⟩ := by
    refine Manifold.mdifferentiableAt_subtype_val_comp_iff.mp ?_
    rw [hρ]
    exact ((isLocalDiffeomorph_cornerMap c d hk y).mdifferentiableAt one_ne_zero).comp _
      (contMDiff_subtypeVal.mdifferentiableAt one_ne_zero)
  refine map_orientationAt_eq_of_comp_eventuallyEq (hf := isLocalDiffeomorph_subtype_val)
    (hg := isLocalDiffeomorph_cornerMap c d hk) (oP := (cornerDomainOrientation o₁ o₂).restrict P)
    (ρ₁ := ρ) (ρ₂ := Subtype.val) (w := ⟨y, hyP⟩) (hρ₁ := ?_)
    (hρ₂ := isOrientationPreservingAt_restrict _ _ _) (hρ := Eventually.of_forall fun _ ↦ rfl)
  refine IsOrientationPreservingAt.of_comp (isOrientationPreservingAt_pullback _ _ _ _ _) ?_ hρ'
  change IsOrientationPreservingAt _ _ (Subtype.val ∘ ρ) _
  rw [hρ, isOrientationPreservingAt_restrict_comp_subtype_val_iff]
  exact isOrientationPreservingAt_cornerMap c d hk o₁ o₂ hyP

omit [IsManifold (𝓡∂ (p + 1)) 1 M] [IsManifold (𝓡∂ (q + 1)) 1 N]
  [IsManifold (𝓡∂ (p + 1)) k M] [IsManifold (𝓡∂ (q + 1)) k N] in
private theorem injective_cornerMap : Injective (cornerMap c d) :=
  (isOpenEmbedding_roundedCorner c d).injective.comp (cornerDiffeo M N).injective

omit [IsManifold (𝓡∂ (p + 1)) 1 M] [IsManifold (𝓡∂ (q + 1)) 1 N]
  [IsManifold (𝓡∂ (p + 1)) k M] [IsManifold (𝓡∂ (q + 1)) k N] in
/-- The complement of the corner and the range of the corner chart cover `M × N`. -/
private theorem range_val_union_range_cornerMap :
    range (Subtype.val : offCornerOpens p q M N → M × N) ∪ range (cornerMap c d) = univ := by
  refine eq_univ_of_forall fun z ↦ ?_
  by_cases hz : z ∈ offCornerOpens p q M N
  · exact Or.inl ⟨⟨z, hz⟩, rfl⟩
  have hz' : z ∈ ((𝓡∂ (p + 1)).boundary M) ×ˢ ((𝓡∂ (q + 1)).boundary N) := not_not.1 hz
  refine Or.inr ⟨(⟨z.1, hz'.1⟩, (⟨z.2, hz'.2⟩,
    roundedSquareHomeomorph (normalIioOpensZero one_pos, normalIioOpensZero one_pos))), ?_⟩
  rw [cornerMap, comp_apply, cornerDiffeo_apply]
  exact roundedCorner_zero c d (⟨z.1, hz'.1⟩, ⟨z.2, hz'.2⟩)

/-- **The orientation of the rounded product** `M × N`: the orientation of the rounded charts that
agrees with the product orientation of `o₁` and `o₂` off the corner
(`TauCeti.isOrientationPreservingAt_id_roundedOrientation`). It is glued from the product
orientation off the corner and an orientation of the corner chart's domain. -/
def roundedOrientation :
    letI := roundedChartedSpace c d
    Manifold.Orientation (𝓡∂ (p + q + 1 + 1)) (M × N) (Fin (p + q + 1 + 1)) :=
  letI := roundedChartedSpace c d
  haveI := (isManifold_roundedChartedSpace c d).of_le hk
  Manifold.Orientation.glue (n := 1) isLocalDiffeomorph_subtype_val
    (isLocalDiffeomorph_cornerMap c d hk) Subtype.val_injective (injective_cornerMap c d)
    (range_val_union_range_cornerMap c d)
    (fun x y hxy ↦ map_orientationAt_offCornerOpens_eq c d hk o₁ o₂ x y hxy)

include hk in
/-- Off the corner `∂M × ∂N`, the identity of `M × N` preserves orientation from the rounded
orientation to the product orientation. -/
theorem isOrientationPreservingAt_id_roundedOrientation {z : M × N}
    (hz : z ∉ ((𝓡∂ (p + 1)).boundary M) ×ˢ ((𝓡∂ (q + 1)).boundary N)) :
    letI := roundedChartedSpace c d
    haveI := (isManifold_roundedChartedSpace c d).of_le hk
    IsOrientationPreservingAt (roundedOrientation c d hk o₁ o₂) (roundedProdOrientation o₁ o₂)
      id z := by
  let _ := roundedChartedSpace c d
  have := (isManifold_roundedChartedSpace c d).of_le hk
  let x : offCornerOpens p q M N := ⟨z, hz⟩
  exact IsOrientationPreservingAt.of_comp_right (g := id) (f := Subtype.val) (x := x)
    (isOrientationPreservingAt_pullback _ _ _ _ x)
    (isOrientationPreservingAt_glue_left _ _ _ _ _ _ x)
    (((isLocalDiffeomorphAt_id_roundedChartedSpace c d hz).of_le hk).mdifferentiableAt
      one_ne_zero)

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
          IsOrientationPreservingAt o (roundedProdOrientation o₁ o₂) id z := by
  let _ := roundedChartedSpace c d
  have := (isManifold_roundedChartedSpace c d).of_le hk
  have hint : ∀ z ∈ (𝓡∂ (p + 1)).interior M ×ˢ (𝓡∂ (q + 1)).interior N,
      z ∉ ((𝓡∂ (p + 1)).boundary M) ×ˢ ((𝓡∂ (q + 1)).boundary N) := by
    rintro z ⟨hz, -⟩ ⟨hz', -⟩
    rw [← ModelWithCorners.compl_boundary] at hz
    exact hz hz'
  intro o
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro rfl z hz
    exact isOrientationPreservingAt_id_roundedOrientation c d hk o₁ o₂ (hint z hz)
  ext z
  -- The interior points are dense, and there the identity preserves orientation from `o` to the
  -- rounded orientation, since both are carried to the product orientation.
  have hd : Dense ((𝓡∂ (p + 1)).interior M ×ˢ (𝓡∂ (q + 1)).interior N) := by
    rw [← interior_roundedChartedSpace c d]
    exact ModelWithCorners.dense_interior_of_finiteDimensional
  refine (isOrientationPreservingAt_id o z).orientationAt_eq
    (Manifold.Orientation.isOrientationPreservingAt_of_mem_closure (hd z) contMDiffAt_id
      ⟨ContinuousLinearEquiv.refl ℝ _, mfderiv_id.symm⟩ fun w hw ↦ ?_)
  exact (isOrientationPreservingAt_id_roundedOrientation c d hk o₁ o₂ (hint w hw)).of_comp
    (h w hw) mdifferentiableAt_id

end Glue

end TauCeti
