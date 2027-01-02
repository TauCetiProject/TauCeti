/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.GaloisAction
public import TauCeti.AlgebraicGeometry.Curves.BaseChange
public import TauCeti.AlgebraicGeometry.Curves.Picard.JacobianMap.Basic
import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.BasepointChange

/-!
# Homomorphisms of Jacobians induced over an extension field

Let `f : X ⟶ Spec k` and `g : Y ⟶ Spec k` be smooth proper geometrically connected curves with
rational points, let `K / k` be a field extension, and let `X'` and `Y'` be the base changes of `X`
and `Y` to `K`, given by cartesian squares. A morphism `φ : X' ⟶ Y'` over `K`, which need not be
defined over `k`, induces a homomorphism `(Jac X)_K ⟶ (Jac Y)_K` of the base changes of the
Jacobians (`jacobianMapOfIsPullback`), because `(Jac X)_K` is the Jacobian of `X'`
(`jacobianIsoOfIsPullback`).

It does not depend on the rational points (`jacobianMapOfIsPullback_eq`), it is functorial in `φ`
(`jacobianMapOfIsPullback_id`, `jacobianMapOfIsPullback_comp`), and the base change of a morphism
over `k` induces the base change of the homomorphism of Jacobians
(`jacobianMapOfIsPullback_eq_baseChange`). The conjugate of `φ` by an automorphism of `K / k`
induces the conjugate homomorphism (`smul_jacobianMapOfIsPullback`).

For a regular proper curve `X` over `k`, smooth and geometrically integral, and its base change
`RegularProperCurveCat.baseChange`, this is `RegularProperCurveCat.jacobianMapOfBaseChange`.

## Main definitions

* `TauCeti.AlgebraicGeometry.abelJacobiOfIsPullback`: the base change `X' ⟶ (Jac X)_K` of the
  Abel–Jacobi morphism.
* `TauCeti.AlgebraicGeometry.jacobianIsoOfIsPullback`: the isomorphism `Jac X' ≅ (Jac X)_K`.
* `TauCeti.AlgebraicGeometry.jacobianMapOfIsPullback`: the homomorphism `(Jac X)_K ⟶ (Jac Y)_K`
  induced by `φ : X' ⟶ Y'`.
* `TauCeti.AlgebraicGeometry.RegularProperCurveCat.jacobianMapOfBaseChange`: the homomorphism
  `(Jac X)_K ⟶ (Jac Y)_K` induced by a morphism `X_K ⟶ Y_K` of regular proper curves.

## References

* J. S. Milne, *Jacobian varieties*, in *Arithmetic Geometry* (G. Cornell and J. H. Silverman,
  eds.), Springer, 1986, Sections 1 and 6.
-/

public section

open CategoryTheory Limits MonoidalCategory
open scoped CategoryTheory.MonObj TauCeti.AlgebraicGeometry.AbelianVariety.Hom

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry AbelianVariety AbelianVariety.Hom AffineInvariantQuotient

universe u

noncomputable section

variable {k : Type u} [Field k] {X Y Z : Scheme.{u}}
  {f : X ⟶ Spec (.of k)} [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]
  {g : Y ⟶ Spec (.of k)} [IsProper g] [SmoothOfRelativeDimension 1 g] [GeometricallyConnected g]
  {h : Z ⟶ Spec (.of k)} [IsProper h] [SmoothOfRelativeDimension 1 h] [GeometricallyConnected h]
  {K : Type u} [Field K] [Algebra k K]
  {X' Y' Z' : Scheme.{u}} {f' : X' ⟶ Spec (.of K)} {g' : Y' ⟶ Spec (.of K)}
  {h' : Z' ⟶ Spec (.of K)} {p : X' ⟶ X} {q : Y' ⟶ Y} {r : Z' ⟶ Z}
  (hX : IsPullback p f' f (Spec.map (CommRingCat.ofHom (algebraMap k K))))
  (hY : IsPullback q g' g (Spec.map (CommRingCat.ofHom (algebraMap k K))))
  (hZ : IsPullback r h' h (Spec.map (CommRingCat.ofHom (algebraMap k K))))
  {x₀ : Spec (.of k) ⟶ X} (hx₀ : x₀ ≫ f = 𝟙 _) {y₀ : Spec (.of k) ⟶ Y} (hy₀ : y₀ ≫ g = 𝟙 _)
  {z₀ : Spec (.of k) ⟶ Z} (hz₀ : z₀ ≫ h = 𝟙 _)

/-! ### The Abel–Jacobi morphism of a base change -/

/-- **The base change of the Abel–Jacobi morphism**, for a base change `X'` of the curve `X` to `K`
given by a cartesian square: the morphism `X' ⟶ (Jac X)_K` over `K` lying over the Abel–Jacobi
morphism `X ⟶ Jac X` normalized at `x₀`. -/
def abelJacobiOfIsPullback : Over.mk f' ⟶ ((jacobian f).baseChange K).toOver :=
  Over.homMk (V := Over.mk (pullback.fst _ f)) hX.flip.isoPullback.hom
      hX.flip.isoPullback_hom_fst ≫
    abelJacobiBaseChange f K hx₀

/-- The base change of the Abel–Jacobi morphism lies over the Abel–Jacobi morphism. -/
@[reassoc (attr := simp)]
theorem abelJacobiOfIsPullback_left_baseChangeπ :
    (abelJacobiOfIsPullback hX hx₀).left ≫ (jacobian f).baseChangeπ K =
      p ≫ (abelJacobi f hx₀ (jacobianRepresentableBy f)).left := by
  have h := congrArg Over.Hom.left (baseChangePointMulEquiv_comp_abelJacobiBaseChange f K hx₀
    (Over.homMk (U := Over.mk f') hX.flip.isoPullback.hom hX.flip.isoPullback_hom_fst))
  rw [Over.homMulEquivOfIsPullback_apply_left] at h
  refine h.trans ?_
  simp only [Over.comp_left, Over.homEquivOfIsPullback_apply_left, Over.homMk_left,
    hX.flip.isoPullback_hom_snd]

/-- The base change of the Abel–Jacobi morphism commutes with the conjugations by an automorphism of
`K / k`. -/
@[reassoc]
theorem baseChangeSpecComap_abelJacobiOfIsPullback_left (σ : Gal(K/k)) :
    hX.baseChangeSpecComap σ ≫ (abelJacobiOfIsPullback hX hx₀).left =
      (abelJacobiOfIsPullback hX hx₀).left ≫ (jacobian f).baseChangeGalois σ := by
  have hw : (abelJacobiOfIsPullback hX hx₀).left ≫ ((jacobian f).baseChange K).toOver.hom = f' :=
    Over.w _
  refine ((jacobian f).isPullback_baseChangeπ K).hom_ext ?_ ?_
  · simp
  · simp [hw, reassoc_of% hw]

/-- The `K`-point of `X'` over the rational point `x₀` of `X`. -/
private def pointOfIsPullback : Spec (.of K) ⟶ X' :=
  hX.lift (Spec.map (CommRingCat.ofHom (algebraMap k K)) ≫ x₀) (𝟙 _) (by simp [hx₀])

omit [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f] in
private theorem pointOfIsPullback_comp : pointOfIsPullback hX hx₀ ≫ f' = 𝟙 _ :=
  hX.lift_snd ..

omit [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f] in
private theorem pointOfIsPullback_comp_left : pointOfIsPullback hX hx₀ ≫ p =
    Spec.map (CommRingCat.ofHom (algebraMap k K)) ≫ x₀ :=
  hX.lift_fst ..

section Iso

variable [IsProper f'] [SmoothOfRelativeDimension 1 f'] [GeometricallyConnected f']

/-- **The Jacobian of a base change is the base change of the Jacobian**: for a base change `X'` of
the curve `X` to `K` given by a cartesian square, the isomorphism `Jac X' ≅ (Jac X)_K` deduced from
`jacobianBaseChangeIso`. It does not depend on the rational point `x₀`
(`jacobianIsoOfIsPullback_eq`). -/
def jacobianIsoOfIsPullback : jacobian f' ≅ (jacobian f).baseChange K :=
  jacobianMapIso (pointOfIsPullback_comp hX hx₀) hX.flip.isoPullback
    hX.flip.isoPullback_hom_fst ≪≫ jacobianBaseChangeIso f K

/-- The isomorphism `Jac X' ≅ (Jac X)_K` does not depend on the rational point. -/
theorem jacobianIsoOfIsPullback_eq {x₁ : Spec (.of k) ⟶ X} (hx₁ : x₁ ≫ f = 𝟙 _) :
    jacobianIsoOfIsPullback hX hx₀ = jacobianIsoOfIsPullback hX hx₁ := by
  ext1
  rw [jacobianIsoOfIsPullback, jacobianIsoOfIsPullback, Iso.trans_hom, Iso.trans_hom,
    jacobianMapIso_hom, jacobianMapIso_hom, jacobianMap_eq_jacobianMap]

/-- The isomorphism `Jac X' ≅ (Jac X)_K` carries the Abel–Jacobi morphism of `X'` to the base change
of the Abel–Jacobi morphism of `X`, if they are normalized at corresponding points. -/
@[reassoc]
theorem abelJacobi_comp_jacobianIsoOfIsPullback_hom {x₀' : Spec (.of K) ⟶ X'}
    (hx₀' : x₀' ≫ f' = 𝟙 _)
    (hx : x₀' ≫ p = Spec.map (CommRingCat.ofHom (algebraMap k K)) ≫ x₀) :
    abelJacobi f' hx₀' (jacobianRepresentableBy f') ≫
        toOverHom (jacobianIsoOfIsPullback hX hx₀).hom = abelJacobiOfIsPullback hX hx₀ := by
  let T : Over (Spec (.of k)) := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K)))
  have hxs : x₀' ≫ hX.flip.isoPullback.hom = baseChangeSection f x₀ hx₀ T := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, hX.flip.isoPullback_hom_fst, hx₀']
      exact (baseChangeSection_fst f x₀ hx₀ T).symm
    · rw [Category.assoc, hX.flip.isoPullback_hom_snd, hx]
      exact (baseChangeSection_snd f x₀ hx₀ T).symm
  rw [jacobianIsoOfIsPullback, Iso.trans_hom, toOverHom_comp, jacobianMapIso_hom,
    jacobianMap_eq_jacobianMap _ _ _ hx₀',
    abelJacobi_comp_jacobianMap_assoc _ _ _ (baseChangeSection_fst f x₀ hx₀ T) hxs,
    abelJacobiOfIsPullback]
  exact congrArg (_ ≫ ·) (abelJacobi_comp_jacobianBaseChangeIso_hom f K hx₀)

end Iso

include hX in
/-- The base change of a smooth proper geometrically connected curve is one as well. -/
private theorem curve_of_isPullback :
    IsProper f' ∧ SmoothOfRelativeDimension 1 f' ∧ GeometricallyConnected f' :=
  ⟨MorphismProperty.of_isPullback (P := @IsProper) hX inferInstance,
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension 1) hX inferInstance,
    MorphismProperty.of_isPullback (P := @GeometricallyConnected) hX inferInstance⟩

/-- **The base change of the Abel–Jacobi morphism determines the homomorphisms out of `(Jac X)_K`**:
two homomorphisms agree if their composites with `abelJacobiOfIsPullback` agree. -/
theorem abelJacobiOfIsPullback_hom_ext {A : AbelianVariety K}
    {φ ψ : (jacobian f).baseChange K ⟶ A}
    (e : abelJacobiOfIsPullback hX hx₀ ≫ toOverHom φ =
      abelJacobiOfIsPullback hX hx₀ ≫ toOverHom ψ) : φ = ψ := by
  obtain ⟨_, _, _⟩ := curve_of_isPullback hX
  rw [← cancel_epi (jacobianIsoOfIsPullback hX hx₀).hom]
  apply (isAlbanese_abelJacobi_jacobian f' (pointOfIsPullback_comp hX hx₀)).hom_ext
  simpa only [toOverHom_comp, abelJacobi_comp_jacobianIsoOfIsPullback_hom_assoc hX hx₀ _
    (pointOfIsPullback_comp_left hX hx₀)] using e

/-! ### The homomorphism induced by a morphism over `K` -/

/-- **The homomorphism `(Jac X)_K ⟶ (Jac Y)_K` induced by a morphism `φ : X' ⟶ Y'`** over `K`
between the base changes of the curves `X` and `Y`. The morphism `φ` need not be defined over `k`.
The homomorphism does not depend on the rational points `x₀` and `y₀`
(`jacobianMapOfIsPullback_eq`). -/
def jacobianMapOfIsPullback (φ : X' ⟶ Y') (hφ : φ ≫ g' = f') :
    (jacobian f).baseChange K ⟶ (jacobian g).baseChange K :=
  have := (curve_of_isPullback hX).1
  have := (curve_of_isPullback hX).2.1
  have := (curve_of_isPullback hX).2.2
  have := (curve_of_isPullback hY).1
  have := (curve_of_isPullback hY).2.1
  have := (curve_of_isPullback hY).2.2
  (jacobianIsoOfIsPullback hX hx₀).inv ≫ jacobianMap φ hφ (pointOfIsPullback_comp hX hx₀) ≫
    (jacobianIsoOfIsPullback hY hy₀).hom

/-- The homomorphism induced by `φ` corresponds to `jacobianMap φ` under the isomorphisms
`Jac X' ≅ (Jac X)_K` and `Jac Y' ≅ (Jac Y)_K`. -/
theorem jacobianIsoOfIsPullback_hom_comp_jacobianMapOfIsPullback
    [IsProper f'] [SmoothOfRelativeDimension 1 f'] [GeometricallyConnected f']
    [IsProper g'] [SmoothOfRelativeDimension 1 g'] [GeometricallyConnected g']
    (φ : X' ⟶ Y') (hφ : φ ≫ g' = f') {x₀' : Spec (.of K) ⟶ X'} (hx₀' : x₀' ≫ f' = 𝟙 _) :
    (jacobianIsoOfIsPullback hX hx₀).hom ≫ jacobianMapOfIsPullback hX hY hx₀ hy₀ φ hφ =
      jacobianMap φ hφ hx₀' ≫ (jacobianIsoOfIsPullback hY hy₀).hom := by
  rw [jacobianMapOfIsPullback, Iso.hom_inv_id_assoc, jacobianMap_eq_jacobianMap _ _ _ hx₀']

/-- The homomorphism induced by `φ` does not depend on the rational points. -/
theorem jacobianMapOfIsPullback_eq (φ : X' ⟶ Y') (hφ : φ ≫ g' = f')
    {x₁ : Spec (.of k) ⟶ X} (hx₁ : x₁ ≫ f = 𝟙 _) {y₁ : Spec (.of k) ⟶ Y} (hy₁ : y₁ ≫ g = 𝟙 _) :
    jacobianMapOfIsPullback hX hY hx₀ hy₀ φ hφ = jacobianMapOfIsPullback hX hY hx₁ hy₁ φ hφ := by
  obtain ⟨_, _, _⟩ := curve_of_isPullback hX
  obtain ⟨_, _, _⟩ := curve_of_isPullback hY
  rw [← cancel_epi (jacobianIsoOfIsPullback hX hx₀).hom,
    jacobianIsoOfIsPullback_hom_comp_jacobianMapOfIsPullback _ _ _ _ _ _
      (pointOfIsPullback_comp hX hx₀),
    jacobianIsoOfIsPullback_eq hX hx₀ hx₁, jacobianIsoOfIsPullback_eq hY hy₀ hy₁,
    jacobianIsoOfIsPullback_hom_comp_jacobianMapOfIsPullback]

/-- The identity induces the identity. -/
@[simp]
theorem jacobianMapOfIsPullback_id :
    jacobianMapOfIsPullback hX hX hx₀ hx₀ (𝟙 X') (Category.id_comp f') = 𝟙 _ := by
  simp only [jacobianMapOfIsPullback, jacobianMap_id, Category.id_comp, Iso.inv_hom_id]

/-- Composites of morphisms over `K` induce composites of homomorphisms. -/
@[reassoc]
theorem jacobianMapOfIsPullback_comp (φ : X' ⟶ Y') (hφ : φ ≫ g' = f') (ψ : Y' ⟶ Z')
    (hψ : ψ ≫ h' = g') :
    jacobianMapOfIsPullback hX hY hx₀ hy₀ φ hφ ≫ jacobianMapOfIsPullback hY hZ hy₀ hz₀ ψ hψ =
      jacobianMapOfIsPullback hX hZ hx₀ hz₀ (φ ≫ ψ) (by rw [Category.assoc, hψ, hφ]) := by
  simp only [jacobianMapOfIsPullback, Category.assoc, Iso.hom_inv_id_assoc,
    jacobianMap_comp_jacobianMap_assoc]

/-- The homomorphism induced by `φ`, composed with the base change of the Abel–Jacobi morphism of
`X`, through the Abel–Jacobi morphism of `Y'` normalized at the image under `φ` of the point `x₀'`
of `X'` over `x₀`. -/
private theorem abelJacobiOfIsPullback_comp_jacobianMapOfIsPullback_eq_comp_hom [IsProper g']
    [SmoothOfRelativeDimension 1 g'] [GeometricallyConnected g'] (φ : X' ⟶ Y') (hφ : φ ≫ g' = f')
    {x₀' : Spec (.of K) ⟶ X'} (hx₀' : x₀' ≫ f' = 𝟙 _)
    (hx : x₀' ≫ p = Spec.map (CommRingCat.ofHom (algebraMap k K)) ≫ x₀)
    (hy₀' : (x₀' ≫ φ) ≫ g' = 𝟙 _) :
    abelJacobiOfIsPullback hX hx₀ ≫ toOverHom (jacobianMapOfIsPullback hX hY hx₀ hy₀ φ hφ) =
      Over.homMk (V := Over.mk g') φ hφ ≫ abelJacobi g' hy₀' (jacobianRepresentableBy g') ≫
        toOverHom (jacobianIsoOfIsPullback hY hy₀).hom := by
  obtain ⟨_, _, _⟩ := curve_of_isPullback hX
  rw [← abelJacobi_comp_jacobianIsoOfIsPullback_hom hX hx₀ hx₀' hx, Category.assoc,
    ← toOverHom_comp, jacobianIsoOfIsPullback_hom_comp_jacobianMapOfIsPullback _ _ _ _ _ _ hx₀',
    toOverHom_comp, abelJacobi_comp_jacobianMap_assoc φ hφ hx₀' hy₀' rfl]

/-- **The homomorphism induced by `φ` and the Abel–Jacobi morphisms.** If `φ` carries the point of
`X'` over `x₀` to the point of `Y'` over `y₀`, then the induced homomorphism intertwines the base
changes of the Abel–Jacobi morphisms normalized at `x₀` and `y₀`. -/
@[reassoc]
theorem abelJacobiOfIsPullback_comp_jacobianMapOfIsPullback (φ : X' ⟶ Y') (hφ : φ ≫ g' = f')
    {x₀' : Spec (.of K) ⟶ X'} (hx₀' : x₀' ≫ f' = 𝟙 _)
    (hx : x₀' ≫ p = Spec.map (CommRingCat.ofHom (algebraMap k K)) ≫ x₀)
    (hxy : x₀' ≫ φ ≫ q = Spec.map (CommRingCat.ofHom (algebraMap k K)) ≫ y₀) :
    abelJacobiOfIsPullback hX hx₀ ≫ toOverHom (jacobianMapOfIsPullback hX hY hx₀ hy₀ φ hφ) =
      Over.homMk (V := Over.mk g') φ hφ ≫ abelJacobiOfIsPullback hY hy₀ := by
  obtain ⟨_, _, _⟩ := curve_of_isPullback hY
  have hy₀' : (x₀' ≫ φ) ≫ g' = 𝟙 _ := by rw [Category.assoc, hφ, hx₀']
  rw [abelJacobiOfIsPullback_comp_jacobianMapOfIsPullback_eq_comp_hom hX hY hx₀ hy₀ φ hφ hx₀' hx
      hy₀',
    abelJacobi_comp_jacobianIsoOfIsPullback_hom hY hy₀ hy₀' (by rwa [Category.assoc])]

/-- **Morphisms defined over `k`.** If `φ : X' ⟶ Y'` is the base change of a morphism
`φ₀ : X ⟶ Y` over `k`, then it induces the base change of the homomorphism induced by `φ₀`. -/
theorem jacobianMapOfIsPullback_eq_baseChange (φ : X' ⟶ Y') (hφ : φ ≫ g' = f') (φ₀ : X ⟶ Y)
    (hφ₀ : φ₀ ≫ g = f) (h : φ ≫ q = p ≫ φ₀) :
    jacobianMapOfIsPullback hX hY hx₀ hy₀ φ hφ = Hom.baseChange (jacobianMap φ₀ hφ₀ hx₀) K := by
  have hy₁ : (x₀ ≫ φ₀) ≫ g = 𝟙 _ := by rw [Category.assoc, hφ₀, hx₀]
  rw [jacobianMapOfIsPullback_eq hX hY hx₀ hy₀ φ hφ hx₀ hy₁]
  refine abelJacobiOfIsPullback_hom_ext hX hx₀
    (Over.hom_ext_of_isPullback ((jacobian g).isPullback_baseChangeπ K) ?_)
  have hJ := congrArg Over.Hom.left (abelJacobi_comp_jacobianMap φ₀ hφ₀ hx₀ hy₁ rfl)
  simp only [Over.comp_left, Over.homMk_left] at hJ
  rw [abelJacobiOfIsPullback_comp_jacobianMapOfIsPullback hX hY hx₀ hy₁ φ hφ
    (pointOfIsPullback_comp hX hx₀) (pointOfIsPullback_comp_left hX hx₀)
    (by rw [h, reassoc_of% pointOfIsPullback_comp_left hX hx₀])]
  simp only [Over.comp_left, Over.homMk_left, Category.assoc]
  rw [abelJacobiOfIsPullback_left_baseChangeπ, (isPullback_toSchemeHom_baseChange _ K).w,
    abelJacobiOfIsPullback_left_baseChangeπ_assoc, reassoc_of% h, hJ]

/-- **The homomorphism induced by `φ` and the Abel–Jacobi morphisms**, without a condition on the
rational points: if `x₀'` is the point of `X'` over `x₀`, then the induced homomorphism carries the
base change of the Abel–Jacobi morphism of `X` to `x ↦ a(φ(x)) - a(φ(x₀'))`, where `a` is the base
change of the Abel–Jacobi morphism of `Y`. -/
theorem abelJacobiOfIsPullback_comp_jacobianMapOfIsPullback_eq_pointedTranslate (φ : X' ⟶ Y')
    (hφ : φ ≫ g' = f') {x₀' : Spec (.of K) ⟶ X'} (hx₀' : x₀' ≫ f' = 𝟙 _)
    (hx : x₀' ≫ p = Spec.map (CommRingCat.ofHom (algebraMap k K)) ≫ x₀) :
    abelJacobiOfIsPullback hX hx₀ ≫ toOverHom (jacobianMapOfIsPullback hX hY hx₀ hy₀ φ hφ) =
      GrpObj.pointedTranslate (basePoint hx₀' (𝟙_ (Over (Spec (.of K)))))
        (Over.homMk (V := Over.mk g') φ hφ ≫ abelJacobiOfIsPullback hY hy₀) := by
  obtain ⟨_, _, _⟩ := curve_of_isPullback hY
  have hy₀' : (x₀' ≫ φ) ≫ g' = 𝟙 _ := by rw [Category.assoc, hφ, hx₀']
  rw [abelJacobiOfIsPullback_comp_jacobianMapOfIsPullback_eq_comp_hom hX hY hx₀ hy₀ φ hφ hx₀' hx
      hy₀',
    abelJacobi_eq_pointedTranslate g' (pointOfIsPullback_comp hY hy₀) hy₀' _
      (jacobianRepresentableBy_homEquiv_mul g'),
    ← basePoint_comp_homMk hx₀' φ hφ, GrpObj.comp_pointedTranslate_assoc,
    ← GrpObj.pointedTranslate_comp, Category.assoc,
    abelJacobi_comp_jacobianIsoOfIsPullback_hom hY hy₀ _ (pointOfIsPullback_comp_left hY hy₀)]

/-- **Conjugation of the induced homomorphism.** Let `φ, ψ : X' ⟶ Y'` be morphisms over `K` such
that `ψ` is the conjugate of `φ` by an automorphism `σ` of `K / k`. Then the homomorphism induced by
`ψ` is the conjugate by `σ` of the homomorphism induced by `φ`. -/
theorem smul_jacobianMapOfIsPullback (σ : Gal(K/k)) (φ ψ : X' ⟶ Y') (hφ : φ ≫ g' = f')
    (hψ : ψ ≫ g' = f')
    (hσ : hX.baseChangeSpecComap σ ≫ φ = ψ ≫ hY.baseChangeSpecComap σ) :
    σ • jacobianMapOfIsPullback hX hY hx₀ hy₀ φ hφ =
      jacobianMapOfIsPullback hX hY hx₀ hy₀ ψ hψ := by
  have hx₀' := pointOfIsPullback_comp hX hx₀
  have hx := pointOfIsPullback_comp_left hX hx₀
  have hσx : pointOfIsPullback hX hx₀ ≫ hX.baseChangeSpecComap σ =
      specComap K Gal(K/k) σ ≫ pointOfIsPullback hX hx₀ :=
    hX.hom_ext (by simp [hx]) (by simp [hx₀', reassoc_of% hx₀'])
  have hσφ : specComap K Gal(K/k) σ ≫ pointOfIsPullback hX hx₀ ≫ φ ≫ q =
      pointOfIsPullback hX hx₀ ≫ ψ ≫ q := by
    rw [← reassoc_of% hσx, reassoc_of% hσ, hY.baseChangeSpecComap_fst]
  refine abelJacobiOfIsPullback_hom_ext hX hx₀
    ((baseChangePointMulEquiv (jacobian g) K _).injective ?_)
  -- The morphism `X' ⟶ X'` given by `σ`, as a morphism over `k`.
  let s : (Over.map (Spec.algebraMap k K)).obj (Over.mk f') ⟶
      (Over.map (Spec.algebraMap k K)).obj (Over.mk f') :=
    Over.homMk (hX.baseChangeSpecComap σ) (by simp)
  -- Precomposition with `s` is a homomorphism, so it respects the translations.
  have h : baseChangePointMulEquiv (jacobian g) K _ (abelJacobiOfIsPullback hX hx₀ ≫
        toOverHom (σ • jacobianMapOfIsPullback hX hY hx₀ hy₀ φ hφ)) =
      s ≫ baseChangePointMulEquiv (jacobian g) K _ (abelJacobiOfIsPullback hX hx₀ ≫
        toOverHom (jacobianMapOfIsPullback hX hY hx₀ hy₀ φ hφ)) := by
    ext1
    simp [s, baseChangeSpecComap_abelJacobiOfIsPullback_left_assoc]
  rw [h, abelJacobiOfIsPullback_comp_jacobianMapOfIsPullback_eq_pointedTranslate hX hY hx₀ hy₀ φ hφ
    hx₀' hx, abelJacobiOfIsPullback_comp_jacobianMapOfIsPullback_eq_pointedTranslate hX hY hx₀ hy₀ ψ
    hψ hx₀' hx, GrpObj.pointedTranslate_eq_div, GrpObj.pointedTranslate_eq_div, map_div, map_div,
    GrpObj.comp_div]
  congr 1
  · ext1
    simp [s, reassoc_of% hσ]
  · ext1
    simp [s, reassoc_of% hσφ]

/-! ### Regular proper curves -/

namespace RegularProperCurveCat

variable {X Y Z : RegularProperCurveCat k}

/-- An involution of a curve induces an involution of its Jacobian. -/
theorem jacobianMap_hom_comp_self [SmoothOfRelativeDimension 1 (X.toScheme ↘ Spec (.of k))]
    [GeometricallyConnected (X.toScheme ↘ Spec (.of k))] {x₀ : Spec (.of k) ⟶ X.toScheme}
    (hx₀ : x₀ ≫ (X.toScheme ↘ Spec (.of k)) = 𝟙 _) {w : X ⟶ X} (hw : w ≫ w = 𝟙 X) :
    jacobianMap w.hom (comp_over _ _) hx₀ ≫ jacobianMap w.hom (comp_over _ _) hx₀ = 𝟙 _ :=
  jacobianMap_comp_self_of_comp_self _ _ _ (by rw [← comp_hom, hw, id_hom])

variable [SmoothOfRelativeDimension 1 (X.toScheme ↘ Spec (.of k))]
  [GeometricallyIntegral (X.toScheme ↘ Spec (.of k))]
  [SmoothOfRelativeDimension 1 (Y.toScheme ↘ Spec (.of k))]
  [GeometricallyIntegral (Y.toScheme ↘ Spec (.of k))]
  [SmoothOfRelativeDimension 1 (Z.toScheme ↘ Spec (.of k))]
  [GeometricallyIntegral (Z.toScheme ↘ Spec (.of k))]
  {x₀ : Spec (.of k) ⟶ X.toScheme} (hx₀ : x₀ ≫ (X.toScheme ↘ Spec (.of k)) = 𝟙 _)
  {y₀ : Spec (.of k) ⟶ Y.toScheme} (hy₀ : y₀ ≫ (Y.toScheme ↘ Spec (.of k)) = 𝟙 _)
  {z₀ : Spec (.of k) ⟶ Z.toScheme} (hz₀ : z₀ ≫ (Z.toScheme ↘ Spec (.of k)) = 𝟙 _)

/-- **The homomorphism `(Jac X)_K ⟶ (Jac Y)_K` induced by a morphism `f : X_K ⟶ Y_K`** over `K`,
which need not be defined over `k`. It does not depend on the rational points `x₀` and `y₀`
(`jacobianMapOfBaseChange_eq`). -/
def jacobianMapOfBaseChange (f : X.baseChange K ⟶ Y.baseChange K) :
    (jacobian (X.toScheme ↘ Spec (.of k))).baseChange K ⟶
      (jacobian (Y.toScheme ↘ Spec (.of k))).baseChange K :=
  jacobianMapOfIsPullback (X.isPullback_baseChange K) (Y.isPullback_baseChange K) hx₀ hy₀ f.hom
    (comp_over _ _)

/-- The homomorphism induced by `f` does not depend on the rational points. -/
theorem jacobianMapOfBaseChange_eq (f : X.baseChange K ⟶ Y.baseChange K)
    {x₁ : Spec (.of k) ⟶ X.toScheme} (hx₁ : x₁ ≫ (X.toScheme ↘ Spec (.of k)) = 𝟙 _)
    {y₁ : Spec (.of k) ⟶ Y.toScheme} (hy₁ : y₁ ≫ (Y.toScheme ↘ Spec (.of k)) = 𝟙 _) :
    jacobianMapOfBaseChange hx₀ hy₀ f = jacobianMapOfBaseChange hx₁ hy₁ f :=
  jacobianMapOfIsPullback_eq ..

/-- The identity induces the identity. -/
@[simp]
theorem jacobianMapOfBaseChange_id :
    jacobianMapOfBaseChange hx₀ hx₀ (𝟙 (X.baseChange K)) = 𝟙 _ :=
  jacobianMapOfIsPullback_id ..

/-- Composites of morphisms over `K` induce composites of homomorphisms. -/
@[reassoc]
theorem jacobianMapOfBaseChange_comp (f : X.baseChange K ⟶ Y.baseChange K)
    (f' : Y.baseChange K ⟶ Z.baseChange K) :
    jacobianMapOfBaseChange hx₀ hy₀ f ≫ jacobianMapOfBaseChange hy₀ hz₀ f' =
      jacobianMapOfBaseChange hx₀ hz₀ (f ≫ f') :=
  jacobianMapOfIsPullback_comp ..

/-- The base change of a morphism over `k` induces the base change of the homomorphism of
Jacobians. -/
@[simp]
theorem jacobianMapOfBaseChange_baseChangeMap (f : X ⟶ Y) :
    jacobianMapOfBaseChange hx₀ hy₀ (baseChangeMap K f) =
      Hom.baseChange (jacobianMap f.hom (comp_over _ _) hx₀) K :=
  jacobianMapOfIsPullback_eq_baseChange _ _ _ _ _ _ _ _ (baseChangeMap_hom_baseChangeFst K f)

/-- **Conjugation of the induced homomorphism.** If `f'` is the conjugate of `f : X_K ⟶ Y_K` by an
automorphism `g` of `K / k`, then the homomorphism induced by `f'` is the conjugate by `g` of the
homomorphism induced by `f`. -/
theorem smul_jacobianMapOfBaseChange (g : Gal(K/k)) {f f' : X.baseChange K ⟶ Y.baseChange K}
    (h : X.baseChangeConj g ≫ f.hom = f'.hom ≫ Y.baseChangeConj g) :
    g • jacobianMapOfBaseChange hx₀ hy₀ f = jacobianMapOfBaseChange hx₀ hy₀ f' :=
  smul_jacobianMapOfIsPullback _ _ _ _ g _ _ _ _ <| by
    simpa only [baseChangeConj_eq_baseChangeSpecComap] using h

end RegularProperCurveCat

end

end TauCeti.AlgebraicGeometry
