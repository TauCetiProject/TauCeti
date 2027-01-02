/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Prod.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.WarpedProd
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Coordinate.Frame
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Basic
import TauCeti.Geometry.Manifold.VectorField.Prod

/-!
# The Levi-Civita connection of a product metric

Give `M × N` the product of Riemannian metrics on `M` and `N`. Its Levi-Civita connection
differentiates a product vector field `(Y₁, Y₂)` factor by factor:

`∇_(u, v) (Y₁, Y₂) = (∇_u Y₁, ∇_v Y₂)`.

This is the input for the curvature of a product, which is the product of the curvatures of the
factors (`TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Prod`).

On product fields the Koszul expression of the product metric splits as a sum over the factors,

`K((X₁, X₂), (Y₁, Y₂), (Z₁, Z₂))(x, y) = K(X₁, Y₁, Z₁)(x) + K(X₂, Y₂, Z₂)(y)`.

The product metric is the warped product with constant warping function `1`
(`TauCeti.Manifold.isWarpedProduct_one`), so these formulas are the case `f = 1` of the Koszul
expression and the Levi-Civita connection of a warped product, in which every term involving the
derivative of `f` vanishes.

## Main results

* `TauCeti.Manifold.koszul_prodVectorField`: the Koszul expression of the product metric on product
  fields.
* `TauCeti.Manifold.tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField`: the Levi-Civita
  connection of the product metric on product fields, in any direction.
* `TauCeti.Manifold.leviCivitaConnection_prodVectorField`: the same along a product field, as an
  identity of product fields.
* `TauCeti.Manifold.leviCivitaConnection_prodVectorField_mk_zero`,
  `TauCeti.Manifold.leviCivitaConnection_prodVectorField_zero_mk`: the same along a tangent vector
  of one factor.
* `TauCeti.Manifold.alongMap_leviCivitaConnection_prodMk_const`: a slice preserves the
  covariant derivative of fields on the first factor.
* `TauCeti.Manifold.christoffelMap_leviCivitaConnection_prod`: the componentwise Christoffel map
  in the canonical tangent trivialization.

## References

The slice pullback formula is adapted from Giada Franz's formalization in
ColdingMinicozziTheory at commit `06591152bd92`.
https://github.com/riccardobrasca/ColdingMinicozziTheory/commit/06591152bd92

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018), Chapter 5
  (the Koszul formula, Theorem 5.10).
* B. O'Neill, *Semi-Riemannian Geometry*, Academic Press (1983), Chapter 7 (the connection of a
  warped product, of which a product metric is the case of a constant warping function).
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Manifold Module Set VectorField
open scoped ContDiff Manifold TauCeti Topology

namespace TauCeti.Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 2 N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)]
  {X₁ Y₁ Z₁ : Π x : M, TangentSpace I x} {X₂ Y₂ Z₂ : Π y : N, TangentSpace J y} {p : M × N}

/-- On product fields, the Koszul expression of the product metric is the sum of the Koszul
expressions of the factors. -/
theorem koszul_prodVectorField (hX₁ : MDiffAt (T% X₁) p.1) (hY₁ : MDiffAt (T% Y₁) p.1)
    (hZ₁ : MDiffAt (T% Z₁) p.1) (hX₂ : MDiffAt (T% X₂) p.2) (hY₂ : MDiffAt (T% Y₂) p.2)
    (hZ₂ : MDiffAt (T% Z₂) p.2) :
    koszul (I.prod J) (prodVectorField X₁ X₂) (prodVectorField Y₁ Y₂) (prodVectorField Z₁ Z₂) p =
      koszul I X₁ Y₁ Z₁ p.1 + koszul J X₂ Y₂ Z₂ p.2 := by
  simpa [mvfderiv_const] using
    isWarpedProduct_one.koszul_prodVectorField mdifferentiableAt_const hX₁ hY₁ hZ₁ hX₂ hY₂ hZ₂

/-- **The Levi-Civita connection of a product metric** differentiates a product field factor by
factor: `∇_(u, v) (Y₁, Y₂) = (∇_u Y₁, ∇_v Y₂)`. -/
theorem tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField (hY₁ : MDiffAt (T% Y₁) p.1)
    (hY₂ : MDiffAt (T% Y₂) p.2) (v : TangentSpace (I.prod J) p) :
    tangentSpaceProdEquiv p (leviCivitaConnection (I.prod J) (M × N) (prodVectorField Y₁ Y₂) p v) =
      (leviCivitaConnection I M Y₁ p.1 (tangentSpaceProdEquiv p v).1,
        leviCivitaConnection J N Y₂ p.2 (tangentSpaceProdEquiv p v).2) := by
  simpa [mvfderiv_const] using
    isWarpedProduct_one.tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField
      mdifferentiableAt_const hY₁ hY₂ v

omit [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  [RiemannianBundle (TangentSpace J : N → Type _)]
  [IsContMDiffRiemannianBundle J 1 F (TangentSpace J : N → Type _)] in
/-- If both fields are parallel at their base points, their product is parallel at `p`. -/
theorem leviCivitaConnection_prodVectorField_eq_zero_of_parallel
    (g₁ : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (g₂ : ContMDiffRiemannianMetric J ∞ F (TangentSpace J : N → Type _))
    (hY₁ : MDiffAt (T% Y₁) p.1) (hY₂ : MDiffAt (T% Y₂) p.2)
    (hpar₁ : letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g₁.toRiemannianMetric⟩
      ∀ v, leviCivitaConnection I M Y₁ p.1 v = 0)
    (hpar₂ : letI : RiemannianBundle (TangentSpace J : N → Type _) := ⟨g₂.toRiemannianMetric⟩
      ∀ v, leviCivitaConnection J N Y₂ p.2 v = 0)
    (v : TangentSpace (I.prod J) p) :
    letI : RiemannianBundle (TangentSpace (I.prod J) : M × N → Type _) :=
      ⟨(g₁.prodTangentSpace g₂).toRiemannianMetric⟩
    leviCivitaConnection (I.prod J) (M × N) (prodVectorField Y₁ Y₂) p v = 0 := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g₁.toRiemannianMetric⟩
  let : RiemannianBundle (TangentSpace J : N → Type _) := ⟨g₂.toRiemannianMetric⟩
  -- Abstract the bundle instance so the equality of product bundles can transport the result.
  let P (b : RiemannianBundle (TangentSpace (I.prod J) : M × N → Type _)) : Prop :=
    letI := b
    ∀ [IsContMDiffRiemannianBundle (I.prod J) 1 (E × F)
        (TangentSpace (I.prod J) : M × N → Type _)],
      leviCivitaConnection (I.prod J) (M × N) (prodVectorField Y₁ Y₂) p v = 0
  have hP : P instRiemannianBundleProd := by
    intro _
    apply (tangentSpaceProdEquiv p).injective
    simp only [tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField hY₁ hY₂,
      hpar₁, hpar₂, map_zero, Prod.zero_eq_mk]
  have he := g₁.prodTangentSpace_riemannianBundle_eq_instRiemannianBundleProd g₂
  have hP' : P ⟨(g₁.prodTangentSpace g₂).toRiemannianMetric⟩ := by
    simpa only [he] using hP
  exact hP'

/-- The Levi-Civita connection of a product metric, differentiating a product field along another:
`∇_(X₁, X₂) (Y₁, Y₂) = (∇_X₁ Y₁, ∇_X₂ Y₂)`. -/
theorem leviCivitaConnection_prodVectorField (hY₁ : MDiffAt (T% Y₁) p.1)
    (hY₂ : MDiffAt (T% Y₂) p.2) :
    leviCivitaConnection (I.prod J) (M × N) (prodVectorField Y₁ Y₂) p (prodVectorField X₁ X₂ p) =
      prodVectorField (fun x ↦ leviCivitaConnection I M Y₁ x (X₁ x))
        (fun y ↦ leviCivitaConnection J N Y₂ y (X₂ y)) p := by
  apply (tangentSpaceProdEquiv p).injective
  rw [tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField hY₁ hY₂,
    tangentSpaceProdEquiv_prodVectorField, tangentSpaceProdEquiv_prodVectorField]

/-- The Levi-Civita connection of a product metric, differentiating a product field along a
tangent vector `(v, 0)` of the first factor: `∇_(v, 0) (Y₁, Y₂) = (∇_v Y₁, 0)`. -/
theorem leviCivitaConnection_prodVectorField_mk_zero (hY₁ : MDiffAt (T% Y₁) p.1)
    (hY₂ : MDiffAt (T% Y₂) p.2) (v : TangentSpace I p.1) :
    leviCivitaConnection (I.prod J) (M × N) (prodVectorField Y₁ Y₂) p
        ((v, 0) : TangentSpace I p.1 × TangentSpace J p.2) =
      ((leviCivitaConnection I M Y₁ p.1 v, 0) : TangentSpace I p.1 × TangentSpace J p.2) := by
  have h := tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField hY₁ hY₂
    ((v, 0) : TangentSpace I p.1 × TangentSpace J p.2)
  -- `tangentSpaceProdEquiv p` is the identity, but its body is not exposed.
  refine (tangentSpaceProdEquiv_apply p _).symm.trans (h.trans (Prod.ext ?_ ?_))
  · exact congrArg (leviCivitaConnection I M Y₁ p.1)
      (congrArg Prod.fst (tangentSpaceProdEquiv_apply p _))
  · exact (congrArg (leviCivitaConnection J N Y₂ p.2)
      (congrArg Prod.snd (tangentSpaceProdEquiv_apply p _))).trans
        (map_zero (leviCivitaConnection J N Y₂ p.2))

/-- The Levi-Civita connection of a product metric, differentiating a product field along a
tangent vector `(0, v)` of the second factor: `∇_(0, v) (Y₁, Y₂) = (0, ∇_v Y₂)`. -/
theorem leviCivitaConnection_prodVectorField_zero_mk (hY₁ : MDiffAt (T% Y₁) p.1)
    (hY₂ : MDiffAt (T% Y₂) p.2) (v : TangentSpace J p.2) :
    leviCivitaConnection (I.prod J) (M × N) (prodVectorField Y₁ Y₂) p
        ((0, v) : TangentSpace I p.1 × TangentSpace J p.2) =
      ((0, leviCivitaConnection J N Y₂ p.2 v) : TangentSpace I p.1 × TangentSpace J p.2) := by
  have h := tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField hY₁ hY₂
    ((0, v) : TangentSpace I p.1 × TangentSpace J p.2)
  refine (tangentSpaceProdEquiv_apply p _).symm.trans (h.trans (Prod.ext ?_ ?_))
  · exact (congrArg (leviCivitaConnection I M Y₁ p.1)
      (congrArg Prod.fst (tangentSpaceProdEquiv_apply p _))).trans
        (map_zero (leviCivitaConnection I M Y₁ p.1))
  · exact congrArg (leviCivitaConnection J N Y₂ p.2)
      (congrArg Prod.snd (tangentSpaceProdEquiv_apply p _))

/-- The pullback of the product Levi-Civita connection along a slice preserves the
covariant derivative of every differentiable vector field on the first factor. -/
theorem alongMap_leviCivitaConnection_prodMk_const (q : N) {x : M}
    {Y : Π y : M, TangentSpace I y} (hY : MDiffAt (T% Y) x) (v : TangentSpace I x) :
    (leviCivitaConnection (I.prod J) (M × N)).alongMap I (fun y : M ↦ (y, q))
        (fun y ↦ mfderiv I (I.prod J) (fun z : M ↦ (z, q)) y (Y y)) x v =
      mfderiv I (I.prod J) (fun y : M ↦ (y, q)) x (leviCivitaConnection I M Y x v) := by
  have h0 : MDiffAt (T% (0 : Π y : N, TangentSpace J y)) q := mdifferentiableAt_zeroSection ..
  have hfield : (fun y ↦ mfderiv I (I.prod J) (fun z : M ↦ (z, q)) y (Y y)) =
      fun y ↦ prodVectorField Y (0 : Π y : N, TangentSpace J y) (y, q) := by
    funext y
    apply (tangentSpaceProdEquiv (I := I) (J := J) (y, q)).injective
    rw [tangentSpaceProdEquiv_prodVectorField, tangentSpaceProdEquiv_apply, mfderiv_prod_left]
    -- `rw` cannot use `inl_apply`: the goal has type `TangentSpace (I.prod J) (y, q)`, which is the
    -- product of the tangent spaces only after unfolding `TangentSpace`.
    exact ContinuousLinearMap.inl_apply (R := ℝ) (Y y)
  have hι : MDifferentiableAt I (I.prod J) (fun y : M ↦ (y, q)) x :=
    mdifferentiableAt_id.prodMk mdifferentiableAt_const
  rw [hfield, alongMap_pullback (J := I) (leviCivitaConnection (I.prod J) (M × N))
    (fun y : M ↦ (y, q)) hι (mdifferentiableAt_prodVectorField hY h0),
    ContinuousLinearMap.comp_apply, mfderiv_prod_left]
  exact leviCivitaConnection_prodVectorField_mk_zero hY h0 v

/-- In the canonical tangent trivialization at `p`, the Christoffel map of the product
Levi-Civita connection acts componentwise. -/
theorem christoffelMap_leviCivitaConnection_prod (p : M × N) (v w : E × F) :
    christoffelMap (finBasis ℝ (E × F))
      ((leviCivitaConnection (I.prod J) (M × N)).isCovariantDerivativeOn
        (s := (trivializationAt (E × F) (TangentSpace (I.prod J)) p).baseSet)) p
      (v : TangentSpace (I.prod J) p) w =
      (christoffelMap (finBasis ℝ E) ((leviCivitaConnection I M).isCovariantDerivativeOn
          (s := (trivializationAt E (TangentSpace I) p.1).baseSet)) p.1 v.1 w.1,
        christoffelMap (finBasis ℝ F) ((leviCivitaConnection J N).isCovariantDerivativeOn
          (s := (trivializationAt F (TangentSpace J) p.2).baseSet)) p.2 v.2 w.2) := by
  let X := FiberBundle.extend E (E := TangentSpace I) (x := p.1) v.1
  let Y := FiberBundle.extend F (E := TangentSpace J) (x := p.2) v.2
  let V := FiberBundle.extend (E × F) (E := TangentSpace (I.prod J)) (x := p) v
  have hX := FiberBundle.mdifferentiableAt_extend (V := TangentSpace I) (x := p.1) I E v.1
  have hY := FiberBundle.mdifferentiableAt_extend (V := TangentSpace J) (x := p.2) J F v.2
  have hV := FiberBundle.mdifferentiableAt_extend (V := TangentSpace (I.prod J)) (x := p)
    (I.prod J) (E × F) v
  -- The connection only sees the germ of the extended field at `p`.
  have heq : V =ᶠ[𝓝 p] prodVectorField X Y :=
    extend_eventuallyEq_prodVectorField (I := I) (J := J) p v
  have hc := (leviCivitaConnection (I.prod J) (M × N)).isCovariantDerivativeOnUniv
    |>.congr_of_eventuallyEq hV (mdifferentiableAt_prodVectorField hX hY) univ_mem heq
  have : IsManifold I (minSmoothness ℝ 2) M := by
    rw [minSmoothness_of_isRCLikeNormedField]
    infer_instance
  have : IsManifold J (minSmoothness ℝ 2) N := by
    rw [minSmoothness_of_isRCLikeNormedField]
    infer_instance
  have : IsManifold (I.prod J) (minSmoothness ℝ 2) (M × N) := by
    rw [minSmoothness_of_isRCLikeNormedField]
    infer_instance
  -- Read the three covariant derivatives in their canonical trivializations.
  have hP := covariantDerivative_extend_eq_christoffelMap (I := I.prod J) (x := p)
    (cov := leviCivitaConnection (I.prod J) (M × N)) (finBasis ℝ (E × F)) w v
  have h₁ := covariantDerivative_extend_eq_christoffelMap (I := I) (x := p.1)
    (cov := leviCivitaConnection I M) (finBasis ℝ E) w.1 v.1
  have h₂ := covariantDerivative_extend_eq_christoffelMap (I := J) (x := p.2)
    (cov := leviCivitaConnection J N) (finBasis ℝ F) w.2 v.2
  -- Apply the product formula for the ambient connection on product fields.
  have hp := tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField hX hY w
  rw [tangentSpaceProdEquiv_apply (I := I) (J := J) p w,
    tangentSpaceProdEquiv_apply (I := I) (J := J)] at hp
  exact hP.symm.trans ((congrArg (fun L : TangentSpace (I.prod J) p →L[ℝ] _ ↦ L w) hc).trans
    (hp.trans (Prod.ext h₁ h₂)))

end TauCeti.Manifold
