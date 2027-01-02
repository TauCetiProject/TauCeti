/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import TauCeti.Geometry.Manifold.Boundary.Model
public import TauCeti.Geometry.Manifold.ModelTransport.Diffeomorph

/-!
# The product collar of a Euclidean half-space

This file identifies the standard `(n + 1)`-dimensional Euclidean half-space with the product of
its `n`-dimensional boundary model and the one-dimensional Euclidean half-space.  It is the model
calculation behind collar charts: the last factor is the inward normal coordinate, and its zero
slice is exactly the boundary parametrization from `Boundary.Model`.

The equivalence is constructed first in the ambient Euclidean spaces by splitting off the zeroth
coordinate.  Restricting it to the half-spaces gives, with Mathlib's product model-with-corners
structure, a diffeomorphism.  The characteristic lemmas record both coordinate projections and
identify the zero slice, so later collar constructions do not need to unfold the coordinate
implementation.

This is the standard-model step towards the collar-neighbourhood theorem.  The global collar
theorem requires patching these local product coordinates on an arbitrary manifold and is not
proved here.

## Main definitions

* `EuclideanHalfSpace.collarAmbientEquiv`: the ambient linear equivalence `ℝⁿ × ℝ¹ ≃ ℝⁿ⁺¹` putting
  the normal coordinate in coordinate zero.
* `EuclideanHalfSpace.collarDiffeomorph`: the same identification as a diffeomorphism of manifolds
  with corners.
* `EuclideanHalfSpace.collarModelDiffeomorph`: the collar diffeomorphism out of the product model
  charted over itself, at every regularity with the same underlying equivalence.
* `TauCeti.euclideanHalfSpaceOneHomeomorphNNReal`: the one-dimensional half-space as `ℝ≥0`.
* `TauCeti.euclideanHalfSpaceHomeomorphProd`: the inverse collar identification as a homeomorphism
  `EuclideanHalfSpace (n + 1) ≃ₜ ℝⁿ × ℝ≥0`, with the normal coordinate in `ℝ≥0`.

## Main results

* `EuclideanHalfSpace.collarDiffeomorph_apply_zero_eq_boundaryParam`: the zero-normal slice is the
  boundary parametrization.
* `EuclideanHalfSpace.collarDiffeomorph_symm_apply_fst`: the inverse recovers the boundary
  projection.
* `EuclideanHalfSpace.collarDiffeomorph_apply_zero`: the inward normal is coordinate zero.
* `EuclideanHalfSpace.model_collarDiffeomorph`: read in the models with corners, the collar
  diffeomorphism is `collarAmbientEquiv`.
* `EuclideanHalfSpace.exists_continuousLinearEquiv_image_range_prod`: the product model
  `ℝⁿ × [0, ∞)` and the half-space model are linearly equivalent, with matching ranges.
* `ModelWithCorners.exists_continuousLinearEquiv_image_range_prod`: the same for the product of any
  boundaryless model of dimension `n` with `[0, ∞)`.
* `TauCeti.EuclideanHalfSpace.ext_of_boundaryProj`: a point of `EuclideanHalfSpace (n + 1)` is
  determined by its boundary coordinates and its normal coordinate.

## Downstream target

The collar-neighbourhood theorem that these coordinates feed into is proved in M. Hirsch,
*Differential Topology*, Springer GTM 33 (1976), Theorem 6.1, and J. Lee, *Introduction to Smooth
Manifolds*, Springer GTM 218, 2nd ed. (2013), Theorem 9.25.  That theorem is not proved here.
-/

public section

noncomputable section

open Function Set Topology

open scoped Manifold ContDiff

namespace TauCeti.EuclideanHalfSpace

/-- The ambient linear equivalence `ℝⁿ × ℝ¹ ≃ ℝⁿ⁺¹` underlying the collar identification: the
boundary coordinates go to the positive-index coordinates and the normal coordinate to coordinate
zero. -/
def collarAmbientEquiv (n : ℕ) :
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1)) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (n + 1)) :=
  ((ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin n))).prodCongr
      ((EuclideanSpace.equiv (Fin 1) ℝ).trans
        (ContinuousLinearEquiv.piUnique ℝ (fun _ : Fin 1 ↦ ℝ)))).trans
    (euclideanHalfSpaceBoundaryNormalEquiv n)

/-- The ambient collar equivalence sends the normal coordinate to coordinate zero. -/
@[simp]
theorem collarAmbientEquiv_apply_zero (n : ℕ) (x : EuclideanSpace ℝ (Fin n))
    (t : EuclideanSpace ℝ (Fin 1)) : collarAmbientEquiv n (x, t) 0 = t 0 := by
  simp [collarAmbientEquiv]

/-- The ambient collar equivalence sends the boundary coordinates to the positive-index
coordinates. -/
@[simp]
theorem collarAmbientEquiv_apply_succ (n : ℕ) (x : EuclideanSpace ℝ (Fin n))
    (t : EuclideanSpace ℝ (Fin 1)) (i : Fin n) :
    collarAmbientEquiv n (x, t) i.succ = x i := by
  simp [collarAmbientEquiv]

/-- At normal coordinate zero, the ambient collar equivalence is the boundary parametrization. -/
theorem collarAmbientEquiv_apply_zero_eq_boundaryParam (n : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) :
    collarAmbientEquiv n (x, 0) = euclideanHalfSpaceBoundaryParam n x := by
  simp [collarAmbientEquiv]

/-- The boundary component of the inverse ambient collar equivalence is the boundary
projection. -/
@[simp]
theorem collarAmbientEquiv_symm_apply_fst (n : ℕ)
    (y : EuclideanSpace ℝ (Fin (n + 1))) :
    ((collarAmbientEquiv n).symm y).1 = euclideanHalfSpaceBoundaryProj n y := by
  simp [collarAmbientEquiv]

/-- The inverse ambient collar equivalence recovers coordinate zero as the normal coordinate. -/
@[simp]
theorem collarAmbientEquiv_symm_apply_snd_apply_zero (n : ℕ)
    (y : EuclideanSpace ℝ (Fin (n + 1))) :
    ((collarAmbientEquiv n).symm y).2 0 = y 0 := by
  simp [collarAmbientEquiv]

/-- On the half-space, the normal coordinate recovered by the inverse ambient collar equivalence
is nonnegative. -/
theorem collarAmbientEquiv_symm_apply_snd_apply_zero_nonneg (n : ℕ)
    (y : EuclideanHalfSpace (n + 1)) :
    0 ≤ ((collarAmbientEquiv n).symm y.val).2 0 := by
  rw [collarAmbientEquiv_symm_apply_snd_apply_zero]
  exact y.property

private def collarEquiv (n : ℕ) :
    (EuclideanSpace ℝ (Fin n) × EuclideanHalfSpace 1) ≃ EuclideanHalfSpace (n + 1) where
  toFun p := ⟨collarAmbientEquiv n (p.1, p.2.val), by simpa using p.2.property⟩
  invFun y :=
    ((collarAmbientEquiv n).symm y.val |>.1,
      ⟨(collarAmbientEquiv n).symm y.val |>.2,
        collarAmbientEquiv_symm_apply_snd_apply_zero_nonneg n y⟩)
  left_inv p := by
    -- The anonymous proof that the recovered normal coordinate is nonnegative prevents `Prod.ext`
    -- from reducing the inverse application until the two subtype-valued components are exposed.
    change
      (((collarAmbientEquiv n).symm (collarAmbientEquiv n (p.1, p.2.val))).1,
        ⟨((collarAmbientEquiv n).symm (collarAmbientEquiv n (p.1, p.2.val))).2, _⟩) = p
    have h := (collarAmbientEquiv n).symm_apply_apply (p.1, p.2.val)
    have hfst : ((collarAmbientEquiv n).symm
        (collarAmbientEquiv n (p.1, p.2.val))).1 = p.1 :=
      congrArg (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1) ↦ q.1) h
    have hsnd : ((collarAmbientEquiv n).symm
        (collarAmbientEquiv n (p.1, p.2.val))).2 = p.2.val :=
      congrArg (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1) ↦ q.2) h
    exact Prod.ext hfst (Subtype.ext hsnd)
  right_inv y := by
    apply Subtype.ext
    exact (collarAmbientEquiv n).apply_symm_apply y.val

/-- The product collar identification is smooth in both directions for Mathlib's standard models
with corners, at every finite or infinite regularity. -/
def collarDiffeomorph (n : ℕ) {k : WithTop ℕ∞} :
    Diffeomorph ((𝓡 n).prod (𝓡∂ 1)) (𝓡∂ (n + 1))
      (EuclideanSpace ℝ (Fin n) × EuclideanHalfSpace 1) (EuclideanHalfSpace (n + 1)) k where
  toEquiv := collarEquiv n
  contMDiff_toFun := by
    rw [chartedSpaceSelf_prod]
    let I := (𝓡 n).prod (𝓡∂ 1)
    let J := 𝓡∂ (n + 1)
    have hcoord : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) k
        (collarAmbientEquiv n ∘ I) :=
      (collarAmbientEquiv n).contDiff.contMDiff.comp I.contMDiff
    have hrange : ∀ p, collarAmbientEquiv n (I p) ∈ range J := by
      intro p
      rw [range_modelWithCornersEuclideanHalfSpace]
      dsimp [I]
      rw [collarAmbientEquiv_apply_zero]
      simpa using p.2.property
    refine (J.contMDiffOn_symm.comp_contMDiff hcoord hrange).congr ?_
    intro p
    apply Subtype.ext
    -- Expand the model inverse explicitly so its half-space coercion can be rewritten by its API.
    change collarAmbientEquiv n (p.1, p.2.val) =
      ((𝓡∂ (n + 1)).symm (collarAmbientEquiv n (p.1, p.2.val))).val
    rw [modelWithCornersEuclideanHalfSpace_symm_apply_of_le]
    simpa only [collarAmbientEquiv_apply_zero] using p.2.property
  contMDiff_invFun := by
    rw [chartedSpaceSelf_prod]
    let I := (𝓡 n).prod (𝓡∂ 1)
    let J := 𝓡∂ (n + 1)
    have hcoord : ContMDiff J 𝓘(ℝ,
        EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1)) k
        ((collarAmbientEquiv n).symm ∘ J) :=
      (collarAmbientEquiv n).symm.contDiff.contMDiff.comp J.contMDiff
    have hrange : ∀ y, (collarAmbientEquiv n).symm (J y) ∈ range I := by
      intro y
      rw [ModelWithCorners.range_prod, range_modelWithCornersEuclideanHalfSpace]
      refine ⟨mem_range_self _, ?_⟩
      dsimp [J]
      exact collarAmbientEquiv_symm_apply_snd_apply_zero_nonneg n y
    refine (I.contMDiffOn_symm.comp_contMDiff hcoord hrange).congr ?_
    intro y
    apply I.injective
    simp only [Function.comp_apply]
    rw [I.right_inv (hrange y)]
    rw [modelWithCorners_prod_coe]
    rw [modelWithCornersEuclideanHalfSpace_apply]
    rfl

/-- Read in the ambient Euclidean spaces, the collar diffeomorphism is the linear equivalence
`collarAmbientEquiv`. -/
theorem coe_collarDiffeomorph_apply (n : ℕ) {k : WithTop ℕ∞}
    (p : EuclideanSpace ℝ (Fin n) × EuclideanHalfSpace 1) :
    (collarDiffeomorph (k := k) n p).val = collarAmbientEquiv n (p.1, p.2.val) :=
  (rfl)

/-- Read in the ambient Euclidean spaces, the inverse collar diffeomorphism is the inverse of the
linear equivalence `collarAmbientEquiv`. -/
theorem collarDiffeomorph_symm_apply_coe (n : ℕ) {k : WithTop ℕ∞}
    (y : EuclideanHalfSpace (n + 1)) :
    (((collarDiffeomorph (k := k) n).symm y).1, ((collarDiffeomorph (k := k) n).symm y).2.val) =
      (collarAmbientEquiv n).symm y.val :=
  (rfl)

/-- The collar diffeomorphism out of the product model `ModelProd` charted over itself, the chart
structure of charts of manifolds modelled on `(𝓡 n).prod (𝓡∂ 1)`. Its underlying equivalence does
not depend on `k` (`toHomeomorph_collarModelDiffeomorph`), so charts transported along it serve
every regularity at once. -/
def collarModelDiffeomorph (n : ℕ) (k : WithTop ℕ∞) :
    ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1) ≃ₘ^k⟮(𝓡 n).prod (𝓡∂ 1),
      𝓡∂ (n + 1)⟯ EuclideanHalfSpace (n + 1) :=
  (collarDiffeomorph (k := ⊤) n).toModelProd le_top

/-- The collar diffeomorphism out of the product model acts as `collarDiffeomorph`. -/
@[simp]
theorem collarModelDiffeomorph_apply (n : ℕ) (k : WithTop ℕ∞)
    (z : ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) :
    collarModelDiffeomorph n k z = collarDiffeomorph (k := ⊤) n z :=
  (rfl)

/-- The inverse of the collar diffeomorphism out of the product model acts as the inverse of
`collarDiffeomorph`. -/
@[simp]
theorem collarModelDiffeomorph_symm_apply (n : ℕ) (k : WithTop ℕ∞)
    (y : EuclideanHalfSpace (n + 1)) :
    (collarModelDiffeomorph n k).symm y = (collarDiffeomorph (k := ⊤) n).symm y :=
  (rfl)

/-- The homeomorphism underlying the collar diffeomorphism out of the product model is that of
`collarDiffeomorph`, whatever the regularity `k`. -/
theorem toHomeomorph_collarModelDiffeomorph (n : ℕ) (k : WithTop ℕ∞) :
    (collarModelDiffeomorph n k).toHomeomorph = (collarDiffeomorph (k := ⊤) n).toHomeomorph :=
  (rfl)

/-- The collar diffeomorphism intertwines the models with corners: read through the model of the
half-space and the product model of `ℝⁿ × [0, ∞)`, it is the linear equivalence
`collarAmbientEquiv`. -/
theorem model_collarDiffeomorph (n : ℕ) {k : WithTop ℕ∞}
    (p : EuclideanSpace ℝ (Fin n) × EuclideanHalfSpace 1) :
    (𝓡∂ (n + 1)) (collarDiffeomorph (k := k) n p) =
      collarAmbientEquiv n (((𝓡 n).prod (𝓡∂ 1)) p) := by
  simp only [modelWithCornersEuclideanHalfSpace_apply, coe_collarDiffeomorph_apply,
    modelWithCorners_prod_coe, modelWithCornersSelf_coe, Prod.map_apply', id_eq]

/-- The collar diffeomorphism sends the inward normal coordinate to coordinate zero. -/
@[simp]
theorem collarDiffeomorph_apply_zero (n : ℕ) {k : WithTop ℕ∞}
    (p : EuclideanSpace ℝ (Fin n) × EuclideanHalfSpace 1) :
    (collarDiffeomorph (k := k) n p).val 0 = p.2.val 0 := by
  exact collarAmbientEquiv_apply_zero n p.1 p.2.val

/-- The collar diffeomorphism sends the boundary coordinates to the positive-index coordinates. -/
@[simp]
theorem collarDiffeomorph_apply_succ (n : ℕ) {k : WithTop ℕ∞}
    (p : EuclideanSpace ℝ (Fin n) × EuclideanHalfSpace 1) (i : Fin n) :
    (collarDiffeomorph (k := k) n p).val i.succ = p.1 i := by
  exact collarAmbientEquiv_apply_succ n p.1 p.2.val i

/-- The boundary projection of the collar diffeomorphism is the first product coordinate. -/
@[simp]
theorem euclideanHalfSpaceBoundaryProj_collarDiffeomorph (n : ℕ) {k : WithTop ℕ∞}
    (p : EuclideanSpace ℝ (Fin n) × EuclideanHalfSpace 1) :
    euclideanHalfSpaceBoundaryProj n (collarDiffeomorph (k := k) n p).val = p.1 := by
  ext i
  simp

/-- The boundary component of the inverse collar diffeomorphism is the boundary projection. -/
@[simp]
theorem collarDiffeomorph_symm_apply_fst (n : ℕ) {k : WithTop ℕ∞}
    (y : EuclideanHalfSpace (n + 1)) :
    ((collarDiffeomorph (k := k) n).symm y).1 = boundaryProj n y := by
  rw [boundaryProj_coe]
  exact collarAmbientEquiv_symm_apply_fst n y.val

/-- The inverse collar diffeomorphism recovers the inward normal coordinate at zero. -/
@[simp]
theorem collarDiffeomorph_symm_apply_snd_apply_zero (n : ℕ) {k : WithTop ℕ∞}
    (y : EuclideanHalfSpace (n + 1)) :
    ((collarDiffeomorph (k := k) n).symm y).2.val 0 = y.val 0 := by
  exact collarAmbientEquiv_symm_apply_snd_apply_zero n y.val

/-- At normal coordinate zero, the collar diffeomorphism is the boundary parametrization. -/
@[simp]
theorem collarDiffeomorph_apply_zero_eq_boundaryParam (n : ℕ) {k : WithTop ℕ∞}
    (x : EuclideanSpace ℝ (Fin n)) :
    collarDiffeomorph (k := k) n (x, (0 : EuclideanHalfSpace 1)) = boundaryParam n x := by
  apply Subtype.ext
  rw [boundaryParam_coe]
  exact collarAmbientEquiv_apply_zero_eq_boundaryParam n x

/-- The product model `ℝⁿ × [0, ∞)` is linearly the half-space model of dimension `n + 1`: a
continuous linear equivalence of the ambient spaces carries the range of `(𝓡 n).prod (𝓡∂ 1)` onto
the range `{y | 0 ≤ y 0}` of `𝓡∂ (n + 1)`. -/
theorem exists_continuousLinearEquiv_image_range_prod (n : ℕ) :
    ∃ A : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1)) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (n + 1)), A '' range ((𝓡 n).prod (𝓡∂ 1)) = range (𝓡∂ (n + 1)) := by
  refine ⟨collarAmbientEquiv n, ?_⟩
  ext y
  rw [ContinuousLinearEquiv.image_eq_preimage_symm, mem_preimage, ModelWithCorners.range_prod,
    range_modelWithCornersEuclideanHalfSpace, range_modelWithCornersEuclideanHalfSpace]
  simp [collarAmbientEquiv_symm_apply_snd_apply_zero]

/-- The product of a boundaryless model `J` of dimension `n` with the half-line `𝓡∂ 1` is linearly
the half-space model of dimension `n + 1`: a continuous linear equivalence of the ambient spaces
carries the range of `J.prod (𝓡∂ 1)` onto the range `{y | 0 ≤ y 0}` of `𝓡∂ (n + 1)`. -/
theorem _root_.ModelWithCorners.exists_continuousLinearEquiv_image_range_prod {E H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
    (J : ModelWithCorners ℝ E H) [J.Boundaryless] {n : ℕ} (hn : Module.finrank ℝ E = n) :
    ∃ A : (E × EuclideanSpace ℝ (Fin 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)),
      A '' range (J.prod (𝓡∂ 1)) = range (𝓡∂ (n + 1)) := by
  obtain ⟨A, hA⟩ := TauCeti.EuclideanHalfSpace.exists_continuousLinearEquiv_image_range_prod n
  let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [hn, finrank_euclideanSpace_fin])
  -- Since `J` is boundaryless, `e × id` carries the range of `J.prod (𝓡∂ 1)` onto that of
  -- `(𝓡 n).prod (𝓡∂ 1)`.
  have he : e.prodCongr (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 1))) ''
      range (J.prod (𝓡∂ 1)) = range ((𝓡 n).prod (𝓡∂ 1)) := by
    ext ⟨v, s⟩
    simp only [ModelWithCorners.range_prod, ModelWithCorners.Boundaryless.range_eq_univ,
      mem_image, mem_prod, mem_univ, true_and, Prod.exists,
      ContinuousLinearEquiv.prodCongr_apply, ContinuousLinearEquiv.coe_refl', id_eq,
      Prod.mk.injEq]
    exact ⟨fun ⟨_, _, hb, _, hs⟩ ↦ hs ▸ hb, fun hs ↦ ⟨e.symm v, s, hs, by simp, rfl⟩⟩
  refine ⟨(e.prodCongr (ContinuousLinearEquiv.refl ℝ _)).trans A, ?_⟩
  rw [← hA, ← he, image_image]
  exact image_congr fun x _ ↦ ContinuousLinearEquiv.trans_apply _ _ x

end TauCeti.EuclideanHalfSpace

/-! ### The normal coordinate in `ℝ≥0` -/

namespace TauCeti

open scoped NNReal

/-- The one-dimensional Euclidean half-space is the closed half-line `ℝ≥0`, through its only
coordinate. -/
def euclideanHalfSpaceOneHomeomorphNNReal : EuclideanHalfSpace 1 ≃ₜ ℝ≥0 where
  toFun x := ⟨x.val 0, x.property⟩
  invFun t := ⟨WithLp.toLp 2 fun _ ↦ (t : ℝ), t.val_nonneg⟩
  left_inv x := Subtype.ext (PiLp.ext fun i ↦ by rw [Fin.fin_one_eq_zero i]; rfl)
  right_inv _ := (rfl)
  continuous_toFun :=
    Continuous.nonnegMk ((PiLp.continuous_apply 2 _ 0).comp continuous_subtypeVal) _
  continuous_invFun := Continuous.subtype_mk
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ NNReal.continuous_coe)) _

/-- `TauCeti.euclideanHalfSpaceOneHomeomorphNNReal` reads off the only coordinate. -/
@[simp]
theorem coe_euclideanHalfSpaceOneHomeomorphNNReal_apply (x : EuclideanHalfSpace 1) :
    (euclideanHalfSpaceOneHomeomorphNNReal x : ℝ) = x.val 0 :=
  (rfl)

/-- The only coordinate of the inverse of `TauCeti.euclideanHalfSpaceOneHomeomorphNNReal` is the
given nonnegative real number. -/
@[simp]
theorem euclideanHalfSpaceOneHomeomorphNNReal_symm_apply_zero (t : ℝ≥0) :
    (euclideanHalfSpaceOneHomeomorphNNReal.symm t).val 0 = t :=
  (rfl)

/-- The Euclidean half-space `EuclideanHalfSpace (n + 1)` as the product of the boundary hyperplane
`ℝⁿ` and the nonnegative normal coordinate: the inverse of the collar identification
`TauCeti.EuclideanHalfSpace.collarDiffeomorph`, with its normal factor read in `ℝ≥0` through
`TauCeti.euclideanHalfSpaceOneHomeomorphNNReal`. -/
def euclideanHalfSpaceHomeomorphProd (n : ℕ) :
    EuclideanHalfSpace (n + 1) ≃ₜ EuclideanSpace ℝ (Fin n) × ℝ≥0 :=
  (EuclideanHalfSpace.collarDiffeomorph (k := 0) n).toHomeomorph.symm.trans
    ((Homeomorph.refl _).prodCongr euclideanHalfSpaceOneHomeomorphNNReal)

/-- The first factor of `TauCeti.euclideanHalfSpaceHomeomorphProd` deletes the normal
coordinate. -/
@[simp]
theorem euclideanHalfSpaceHomeomorphProd_fst {n : ℕ} (x : EuclideanHalfSpace (n + 1)) :
    (euclideanHalfSpaceHomeomorphProd n x).1 = euclideanHalfSpaceBoundaryProj n x.val := by
  simp [euclideanHalfSpaceHomeomorphProd, EuclideanHalfSpace.boundaryProj_coe]

/-- The `ℝ≥0` factor of `TauCeti.euclideanHalfSpaceHomeomorphProd` is the normal coordinate. -/
@[simp]
theorem coe_euclideanHalfSpaceHomeomorphProd_snd {n : ℕ} (x : EuclideanHalfSpace (n + 1)) :
    ((euclideanHalfSpaceHomeomorphProd n x).2 : ℝ) = x.val 0 := by
  simp [euclideanHalfSpaceHomeomorphProd]

/-- The normal coordinate of the inverse of `TauCeti.euclideanHalfSpaceHomeomorphProd` is the
`ℝ≥0` factor. -/
@[simp]
theorem euclideanHalfSpaceHomeomorphProd_symm_apply_zero {n : ℕ}
    (p : EuclideanSpace ℝ (Fin n) × ℝ≥0) :
    ((euclideanHalfSpaceHomeomorphProd n).symm p).val 0 = p.2 := by
  simp [euclideanHalfSpaceHomeomorphProd]

/-- The boundary coordinates of the inverse of `TauCeti.euclideanHalfSpaceHomeomorphProd` are the
first factor. -/
@[simp]
theorem euclideanHalfSpaceBoundaryProj_euclideanHalfSpaceHomeomorphProd_symm_apply {n : ℕ}
    (p : EuclideanSpace ℝ (Fin n) × ℝ≥0) :
    euclideanHalfSpaceBoundaryProj n ((euclideanHalfSpaceHomeomorphProd n).symm p).val = p.1 := by
  rw [← euclideanHalfSpaceHomeomorphProd_fst, Homeomorph.apply_symm_apply]

/-- Two points of `EuclideanHalfSpace (n + 1)` are equal when their boundary coordinates
(`TauCeti.euclideanHalfSpaceBoundaryProj`) and their normal coordinates agree. -/
theorem EuclideanHalfSpace.ext_of_boundaryProj {n : ℕ} {x y : EuclideanHalfSpace (n + 1)}
    (h : euclideanHalfSpaceBoundaryProj n x.val = euclideanHalfSpaceBoundaryProj n y.val)
    (h₀ : x.val 0 = y.val 0) : x = y :=
  (euclideanHalfSpaceHomeomorphProd n).injective <| Prod.ext (by simpa using h) <|
    NNReal.eq (by simpa using h₀)

end TauCeti
