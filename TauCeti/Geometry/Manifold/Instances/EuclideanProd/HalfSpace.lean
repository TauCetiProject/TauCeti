/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Collar.Basic
public import TauCeti.Geometry.Manifold.Diffeomorph.Prod
public import TauCeti.Geometry.Manifold.ModelTransport.Diffeomorph
import TauCeti.Geometry.Manifold.Boundary.Invariance
import TauCeti.Geometry.Manifold.Instances.EuclideanProd

/-!
# Products with a half-space factor, charted on a half-space

Let `M` be a manifold modelled on `ℝᵖ` and `N` a manifold with boundary modelled on the half-space
`H^(q+1)` (`𝓡∂ (q + 1)`). Mathlib charts `M × N` on the product model `ℝᵖ × H^(q+1)`. This file
charts it on the single half-space `H^(p+q+1)`, so that `M × N` is again a manifold with boundary
in the sense of `𝓡∂`. Its boundary is `M × ∂N`. For instance, the cylinder `M × [0, 1]` over a
boundaryless `M` is charted on `H^(p+1)` with boundary `M × {0, 1}`. The symmetric construction
charts `M × N` on `H^(p+q+1)` when `M` is modelled on `H^(p+1)` and `N` on `ℝ^q`, with boundary
`∂M × N`.

The change of model is a diffeomorphism of model spaces
`TauCeti.euclideanSpaceProdHalfSpaceModelDiffeomorph p q r : ℝᵖ × H^(q+1) ≃ H^(p+q+1)`, a linear
rearrangement of the coordinates which keeps the normal coordinate of the half-space factor in
coordinate zero (`TauCeti.euclideanSpaceProdHalfSpaceModelDiffeomorph_apply_zero`). The charts of
`M × N` on `H^(p+q+1)` are the product charts followed by this diffeomorphism, a change of model
in the sense of `Homeomorph.chartedSpaceComp`. Since the identity of `M × N` is a diffeomorphism
between the two atlases, both have the same interior points, so the boundary on `H^(p+q+1)` is
the boundary of the product, `M × ∂N` by `ModelWithCorners.boundary_of_boundaryless_left`.

## Main definitions

* `TauCeti.euclideanSpaceProdHalfSpaceModelDiffeomorph p q r`: the diffeomorphism of models
  `ℝᵖ × H^(q+1) ≃ H^(p+q+1)`.
* `TauCeti.prodHalfSpaceChartedSpace`: the charts of `M × N` on `H^(p+q+1)`.
* `TauCeti.prodHalfSpaceDiffeomorph r`: the identity of `M × N` as a `C^r` diffeomorphism from
  these charts to the product charts.
* `TauCeti.halfSpaceProdEuclideanSpaceModelDiffeomorph`, `TauCeti.halfSpaceProdChartedSpace` and
  `TauCeti.halfSpaceProdDiffeomorph`: the same for a half-space factor on the left.

## Main results

* `TauCeti.isManifold_prodHalfSpaceChartedSpace`: `M × N` is a `C^r` manifold modelled on
  `𝓡∂ (p + q + 1)` when `M` and `N` are `C^r` manifolds.
* `TauCeti.boundary_prodHalfSpaceChartedSpace`: its boundary is `M × ∂N`.
* `TauCeti.isManifold_halfSpaceProdChartedSpace` and `TauCeti.boundary_halfSpaceProdChartedSpace`:
  the same for a half-space factor on the left, with boundary `∂M × N`.
-/

public section

open Set
open scoped Manifold ContDiff

namespace TauCeti

/-- `TauCeti.finAddEquivProdSymmDiffeomorph`, read on the product manifold `ℝᵖ × ℝ^q` instead of
the model `ModelProd ℝᵖ ℝ^q` charted over itself. -/
private noncomputable def euclideanSpaceProdDiffeomorph (p q : ℕ) (r : ℕ∞ω) :
    (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) ≃ₘ^r⟮(𝓡 p).prod (𝓡 q), 𝓡 (p + q)⟯
      EuclideanSpace ℝ (Fin (p + q)) :=
  chartedSpaceSelf_prod (H := EuclideanSpace ℝ (Fin p)) (H' := EuclideanSpace ℝ (Fin q)) ▸
    finAddEquivProdSymmDiffeomorph (𝕜 := ℝ) r

/-- The rearrangement `ℝᵖ × H^(q+1) ≃ H^(p+q+1)` as an analytic diffeomorphism from the product
manifold: the inverse collar of `H^(q+1)`, reassociation, `EuclideanSpace.finAddEquivProd.symm`
and the collar of `H^(p+q+1)`. -/
private noncomputable def euclideanSpaceProdHalfSpaceDiffeomorph (p q : ℕ) :
    (EuclideanSpace ℝ (Fin p) × EuclideanHalfSpace (q + 1)) ≃ₘ^⊤⟮(𝓡 p).prod (𝓡∂ (q + 1)),
      𝓡∂ (p + q + 1)⟯ EuclideanHalfSpace (p + q + 1) :=
  ((((Diffeomorph.refl (𝓡 p) (EuclideanSpace ℝ (Fin p)) ⊤).prodCongrOfModels
      (EuclideanHalfSpace.collarDiffeomorph q).symm).trans
    (Diffeomorph.prodAssocOfModels (𝓡 p) (𝓡 q) (𝓡∂ 1) _ _ _ ⊤).symm).trans
      ((euclideanSpaceProdDiffeomorph p q ⊤).prodCongrOfModels
        (Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ⊤))).trans
    (EuclideanHalfSpace.collarDiffeomorph (p + q))

/-- **The product of a Euclidean space and a half-space is a half-space**, smoothly: the linear
rearrangement `ℝᵖ × H^(q+1) ≃ H^(p+q+1)` as a `C^r` diffeomorphism out of the product model
`ModelProd` charted over itself, the chart structure of charts of manifolds modelled on
`(𝓡 p).prod (𝓡∂ (q + 1))`. -/
noncomputable def euclideanSpaceProdHalfSpaceModelDiffeomorph (p q : ℕ) (r : ℕ∞ω) :
    ModelProd (EuclideanSpace ℝ (Fin p)) (EuclideanHalfSpace (q + 1))
      ≃ₘ^r⟮(𝓡 p).prod (𝓡∂ (q + 1)), 𝓡∂ (p + q + 1)⟯ EuclideanHalfSpace (p + q + 1) where
  toEquiv := (euclideanSpaceProdHalfSpaceDiffeomorph p q).toEquiv
  contMDiff_toFun := by
    -- Generalize the map, whose type then no longer mentions the product charted space, so
    -- that the charted space can be rewritten.
    obtain ⟨f, hf⟩ : ∃ f, f = ⇑(euclideanSpaceProdHalfSpaceDiffeomorph p q) := ⟨_, rfl⟩
    have h := (euclideanSpaceProdHalfSpaceDiffeomorph p q).contMDiff.of_le (le_top : r ≤ ⊤)
    rw [← hf, chartedSpaceSelf_prod] at h
    subst hf
    exact h
  contMDiff_invFun := by
    -- As for the forward map: generalize so that the charted space can be rewritten.
    obtain ⟨f, hf⟩ : ∃ f, f = ⇑(euclideanSpaceProdHalfSpaceDiffeomorph p q).symm := ⟨_, rfl⟩
    have h := (euclideanSpaceProdHalfSpaceDiffeomorph p q).symm.contMDiff.of_le (le_top : r ≤ ⊤)
    rw [← hf, chartedSpaceSelf_prod] at h
    subst hf
    exact h

/-- The normal coordinate of `TauCeti.euclideanSpaceProdHalfSpaceModelDiffeomorph` is that of the
half-space factor. -/
@[simp]
theorem euclideanSpaceProdHalfSpaceModelDiffeomorph_apply_zero {p q : ℕ} {r : ℕ∞ω}
    (z : ModelProd (EuclideanSpace ℝ (Fin p)) (EuclideanHalfSpace (q + 1))) :
    (euclideanSpaceProdHalfSpaceModelDiffeomorph p q r z).val 0 = z.2.val 0 := by
  -- The model diffeomorphism has the same underlying equivalence as its analytic version.
  change (euclideanSpaceProdHalfSpaceDiffeomorph p q z).val 0 = _
  simp [euclideanSpaceProdHalfSpaceDiffeomorph, Diffeomorph.coe_trans,
    EuclideanHalfSpace.collarDiffeomorph_symm_apply_snd_apply_zero]

/-- The rearrangement `H^(p+1) × ℝ^q ≃ H^(p+q+1)` as an analytic diffeomorphism from the
product manifold: the inverse collar of `H^(p+1)`, moving the normal factor `H¹` past `ℝ^q`,
`EuclideanSpace.finAddEquivProd.symm` and the collar of `H^(p+q+1)`. -/
private noncomputable def halfSpaceProdEuclideanSpaceDiffeomorph (p q : ℕ) :
    (EuclideanHalfSpace (p + 1) × EuclideanSpace ℝ (Fin q)) ≃ₘ^⊤⟮(𝓡∂ (p + 1)).prod (𝓡 q),
      𝓡∂ (p + q + 1)⟯ EuclideanHalfSpace (p + q + 1) :=
  (((((EuclideanHalfSpace.collarDiffeomorph p).symm.prodCongrOfModels
      (Diffeomorph.refl (𝓡 q) (EuclideanSpace ℝ (Fin q)) ⊤)).trans
    (Diffeomorph.prodAssocOfModels (𝓡 p) (𝓡∂ 1) (𝓡 q) _ _ _ ⊤)).trans
      ((Diffeomorph.refl (𝓡 p) (EuclideanSpace ℝ (Fin p)) ⊤).prodCongrOfModels
        (Diffeomorph.prodComm (𝓡∂ 1) (𝓡 q) _ _ ⊤))).trans
    (Diffeomorph.prodAssocOfModels (𝓡 p) (𝓡 q) (𝓡∂ 1) _ _ _ ⊤).symm).trans
    (((euclideanSpaceProdDiffeomorph p q ⊤).prodCongrOfModels
        (Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ⊤)).trans
      (EuclideanHalfSpace.collarDiffeomorph (p + q)))

/-- **The product of a half-space and a Euclidean space is a half-space**, smoothly: the linear
rearrangement `H^(p+1) × ℝ^q ≃ H^(p+q+1)` as a `C^r` diffeomorphism out of the product model
`ModelProd` charted over itself, the chart structure of charts of manifolds modelled on
`(𝓡∂ (p + 1)).prod (𝓡 q)`. -/
noncomputable def halfSpaceProdEuclideanSpaceModelDiffeomorph (p q : ℕ) (r : ℕ∞ω) :
    ModelProd (EuclideanHalfSpace (p + 1)) (EuclideanSpace ℝ (Fin q))
      ≃ₘ^r⟮(𝓡∂ (p + 1)).prod (𝓡 q), 𝓡∂ (p + q + 1)⟯ EuclideanHalfSpace (p + q + 1) where
  toEquiv := (halfSpaceProdEuclideanSpaceDiffeomorph p q).toEquiv
  contMDiff_toFun := by
    -- As in `TauCeti.euclideanSpaceProdHalfSpaceModelDiffeomorph`: generalize so that the
    -- charted space can be rewritten.
    obtain ⟨f, hf⟩ : ∃ f, f = ⇑(halfSpaceProdEuclideanSpaceDiffeomorph p q) := ⟨_, rfl⟩
    have h := (halfSpaceProdEuclideanSpaceDiffeomorph p q).contMDiff.of_le (le_top : r ≤ ⊤)
    rw [← hf, chartedSpaceSelf_prod] at h
    subst hf
    exact h
  contMDiff_invFun := by
    -- As for the forward map: generalize so that the charted space can be rewritten.
    obtain ⟨f, hf⟩ : ∃ f, f = ⇑(halfSpaceProdEuclideanSpaceDiffeomorph p q).symm := ⟨_, rfl⟩
    have h := (halfSpaceProdEuclideanSpaceDiffeomorph p q).symm.contMDiff.of_le (le_top : r ≤ ⊤)
    rw [← hf, chartedSpaceSelf_prod] at h
    subst hf
    exact h

/-- The normal coordinate of `TauCeti.halfSpaceProdEuclideanSpaceModelDiffeomorph` is that of the
half-space factor. -/
@[simp]
theorem halfSpaceProdEuclideanSpaceModelDiffeomorph_apply_zero {p q : ℕ} {r : ℕ∞ω}
    (z : ModelProd (EuclideanHalfSpace (p + 1)) (EuclideanSpace ℝ (Fin q))) :
    (halfSpaceProdEuclideanSpaceModelDiffeomorph p q r z).val 0 = z.1.val 0 := by
  -- The model diffeomorphism has the same underlying equivalence as its analytic version.
  change (halfSpaceProdEuclideanSpaceDiffeomorph p q z).val 0 = _
  simp [halfSpaceProdEuclideanSpaceDiffeomorph, Diffeomorph.coe_trans,
    EuclideanHalfSpace.collarDiffeomorph_symm_apply_snd_apply_zero]

section EuclideanSpaceProd

variable {p q : ℕ} {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin p)) M]
  [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace (q + 1)) N]

/-- The product `M × N` of a space charted on `ℝᵖ` and a space charted on `H^(q+1)`, charted on
`H^(p+q+1)`: the product of charts of `M` and `N`, followed by the rearrangement
`TauCeti.euclideanSpaceProdHalfSpaceModelDiffeomorph`. -/
@[instance_reducible]
noncomputable def prodHalfSpaceChartedSpace :
    ChartedSpace (EuclideanHalfSpace (p + q + 1)) (M × N) :=
  (euclideanSpaceProdHalfSpaceModelDiffeomorph p q ∞).toHomeomorph.chartedSpaceComp (M × N)

/-- The charts `TauCeti.prodHalfSpaceChartedSpace` are the product charts followed by the
diffeomorphism of models `TauCeti.euclideanSpaceProdHalfSpaceModelDiffeomorph p q r`, for every
`r`. -/
theorem prodHalfSpaceChartedSpace_eq_chartedSpaceComp (r : ℕ∞ω) :
    prodHalfSpaceChartedSpace (p := p) (q := q) (M := M) (N := N) =
      (euclideanSpaceProdHalfSpaceModelDiffeomorph p q r).toHomeomorph.chartedSpaceComp (M × N) :=
  (rfl)

/-- When `M` and `N` are `C^r` manifolds modelled on `ℝᵖ` and `H^(q+1)`,
`TauCeti.prodHalfSpaceChartedSpace` makes `M × N` a `C^r` manifold modelled on `H^(p+q+1)`. -/
theorem isManifold_prodHalfSpaceChartedSpace (r : ℕ∞ω) [IsManifold (𝓡 p) r M]
    [IsManifold (𝓡∂ (q + 1)) r N] :
    letI := prodHalfSpaceChartedSpace (p := p) (q := q) (M := M) (N := N)
    IsManifold (𝓡∂ (p + q + 1)) r (M × N) :=
  (euclideanSpaceProdHalfSpaceModelDiffeomorph p q r).isManifold_chartedSpaceComp (M × N)

/-- The identity map of `M × N` as a `C^r` diffeomorphism between
`TauCeti.prodHalfSpaceChartedSpace` (modelled on `H^(p+q+1)`) and the product charted space
(modelled on `ℝᵖ × H^(q+1)`). -/
noncomputable def prodHalfSpaceDiffeomorph (r : ℕ∞ω) :
    letI := prodHalfSpaceChartedSpace (p := p) (q := q) (M := M) (N := N)
    (M × N) ≃ₘ^r⟮𝓡∂ (p + q + 1), (𝓡 p).prod (𝓡∂ (q + 1))⟯ (M × N) :=
  (euclideanSpaceProdHalfSpaceModelDiffeomorph p q r).chartedSpaceCompDiffeomorph (M × N)

/-- The underlying map of `TauCeti.prodHalfSpaceDiffeomorph` is the identity. -/
@[simp]
theorem coe_prodHalfSpaceDiffeomorph (r : ℕ∞ω) :
    letI := prodHalfSpaceChartedSpace (p := p) (q := q) (M := M) (N := N)
    ⇑(prodHalfSpaceDiffeomorph (p := p) (q := q) (M := M) (N := N) r) = id :=
  (euclideanSpaceProdHalfSpaceModelDiffeomorph p q r).coe_chartedSpaceCompDiffeomorph (M × N)

/-- The inverse of `TauCeti.prodHalfSpaceDiffeomorph` is the identity. -/
@[simp]
theorem coe_prodHalfSpaceDiffeomorph_symm (r : ℕ∞ω) :
    letI := prodHalfSpaceChartedSpace (p := p) (q := q) (M := M) (N := N)
    ⇑(prodHalfSpaceDiffeomorph (p := p) (q := q) (M := M) (N := N) r).symm = id :=
  (euclideanSpaceProdHalfSpaceModelDiffeomorph p q r).coe_chartedSpaceCompDiffeomorph_symm (M × N)

/-- For `TauCeti.prodHalfSpaceChartedSpace`, the boundary of `M × N` is `M × ∂N`. -/
theorem boundary_prodHalfSpaceChartedSpace :
    letI := prodHalfSpaceChartedSpace (p := p) (q := q) (M := M) (N := N)
    (𝓡∂ (p + q + 1)).boundary (M × N) = univ ×ˢ (𝓡∂ (q + 1)).boundary N := by
  let := prodHalfSpaceChartedSpace (p := p) (q := q) (M := M) (N := N)
  refine Eq.trans ?_ (ModelWithCorners.boundary_of_boundaryless_left (I := 𝓡 p)
    (J := 𝓡∂ (q + 1)) (M := M) (N := N))
  rw [← ModelWithCorners.compl_interior, ← ModelWithCorners.compl_interior]
  congr 1
  ext x
  -- The identity of `M × N` compares the two charts; interior points are chart-independent.
  exact (Homeomorph.refl (M × N)).toOpenPartialHomeomorph.isInteriorPoint_iff (𝓡∂ (p + q + 1))
    ((𝓡 p).prod (𝓡∂ (q + 1))) (by simp; omega) (mem_univ x)

end EuclideanSpaceProd

section ProdEuclideanSpace

variable {p q : ℕ} {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (p + 1)) M]
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin q)) N]

/-- The product `M × N` of a space charted on `H^(p+1)` and a space charted on `ℝ^q`, charted on
`H^(p+q+1)`: the product of charts of `M` and `N`, followed by the rearrangement
`TauCeti.halfSpaceProdEuclideanSpaceModelDiffeomorph`. -/
@[instance_reducible]
noncomputable def halfSpaceProdChartedSpace :
    ChartedSpace (EuclideanHalfSpace (p + q + 1)) (M × N) :=
  (halfSpaceProdEuclideanSpaceModelDiffeomorph p q ∞).toHomeomorph.chartedSpaceComp (M × N)

/-- The charts `TauCeti.halfSpaceProdChartedSpace` are the product charts followed by the
diffeomorphism of models `TauCeti.halfSpaceProdEuclideanSpaceModelDiffeomorph p q r`, for every
`r`. -/
theorem halfSpaceProdChartedSpace_eq_chartedSpaceComp (r : ℕ∞ω) :
    halfSpaceProdChartedSpace (p := p) (q := q) (M := M) (N := N) =
      (halfSpaceProdEuclideanSpaceModelDiffeomorph p q r).toHomeomorph.chartedSpaceComp (M × N) :=
  (rfl)

/-- When `M` and `N` are `C^r` manifolds modelled on `H^(p+1)` and `ℝ^q`,
`TauCeti.halfSpaceProdChartedSpace` makes `M × N` a `C^r` manifold modelled on `H^(p+q+1)`. -/
theorem isManifold_halfSpaceProdChartedSpace (r : ℕ∞ω) [IsManifold (𝓡∂ (p + 1)) r M]
    [IsManifold (𝓡 q) r N] :
    letI := halfSpaceProdChartedSpace (p := p) (q := q) (M := M) (N := N)
    IsManifold (𝓡∂ (p + q + 1)) r (M × N) :=
  (halfSpaceProdEuclideanSpaceModelDiffeomorph p q r).isManifold_chartedSpaceComp (M × N)

/-- The identity map of `M × N` as a `C^r` diffeomorphism between
`TauCeti.halfSpaceProdChartedSpace` (modelled on `H^(p+q+1)`) and the product charted space
(modelled on `H^(p+1) × ℝ^q`). -/
noncomputable def halfSpaceProdDiffeomorph (r : ℕ∞ω) :
    letI := halfSpaceProdChartedSpace (p := p) (q := q) (M := M) (N := N)
    (M × N) ≃ₘ^r⟮𝓡∂ (p + q + 1), (𝓡∂ (p + 1)).prod (𝓡 q)⟯ (M × N) :=
  (halfSpaceProdEuclideanSpaceModelDiffeomorph p q r).chartedSpaceCompDiffeomorph (M × N)

/-- The underlying map of `TauCeti.halfSpaceProdDiffeomorph` is the identity. -/
@[simp]
theorem coe_halfSpaceProdDiffeomorph (r : ℕ∞ω) :
    letI := halfSpaceProdChartedSpace (p := p) (q := q) (M := M) (N := N)
    ⇑(halfSpaceProdDiffeomorph (p := p) (q := q) (M := M) (N := N) r) = id :=
  (halfSpaceProdEuclideanSpaceModelDiffeomorph p q r).coe_chartedSpaceCompDiffeomorph (M × N)

/-- The inverse of `TauCeti.halfSpaceProdDiffeomorph` is the identity. -/
@[simp]
theorem coe_halfSpaceProdDiffeomorph_symm (r : ℕ∞ω) :
    letI := halfSpaceProdChartedSpace (p := p) (q := q) (M := M) (N := N)
    ⇑(halfSpaceProdDiffeomorph (p := p) (q := q) (M := M) (N := N) r).symm = id :=
  (halfSpaceProdEuclideanSpaceModelDiffeomorph p q r).coe_chartedSpaceCompDiffeomorph_symm
    (M × N)

/-- For `TauCeti.halfSpaceProdChartedSpace`, the boundary of `M × N` is `∂M × N`. -/
theorem boundary_halfSpaceProdChartedSpace :
    letI := halfSpaceProdChartedSpace (p := p) (q := q) (M := M) (N := N)
    (𝓡∂ (p + q + 1)).boundary (M × N) = (𝓡∂ (p + 1)).boundary M ×ˢ univ := by
  let := halfSpaceProdChartedSpace (p := p) (q := q) (M := M) (N := N)
  refine Eq.trans ?_ (ModelWithCorners.boundary_of_boundaryless_right (I := 𝓡∂ (p + 1))
    (J := 𝓡 q) (M := M) (N := N))
  rw [← ModelWithCorners.compl_interior, ← ModelWithCorners.compl_interior]
  congr 1
  ext x
  -- The identity of `M × N` compares the two charts; interior points are chart-independent.
  exact (Homeomorph.refl (M × N)).toOpenPartialHomeomorph.isInteriorPoint_iff (𝓡∂ (p + q + 1))
    ((𝓡∂ (p + 1)).prod (𝓡 q)) (by simp; omega) (mem_univ x)

end ProdEuclideanSpace

end TauCeti
