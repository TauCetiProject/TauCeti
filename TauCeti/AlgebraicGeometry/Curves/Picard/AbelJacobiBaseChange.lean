/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Picard.Albanese
public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.Jacobian
import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.BaseChange

/-!
# The Albanese property of the Jacobian and its base change

Let `f : X ⟶ Spec k` be a smooth proper geometrically connected curve over a field `k` with a
rational point `x₀`. The Abel–Jacobi morphism `a : X ⟶ Jac X`, `x ↦ 𝒪(x − x₀)`, into the
Jacobian `jacobian f` is `abelJacobi f hx₀ (jacobianRepresentableBy f)`. Since the group law of
the Jacobian is tensor product of line-bundle classes, it has the Albanese property
(`isAlbanese_abelJacobi_jacobian`): every morphism from `X` to an abelian variety sending `x₀` to
zero factors uniquely through a homomorphism `Jac X ⟶ A`.

For a field extension `K / k`, the base change `abelJacobiBaseChange f K hx₀` of `a` is a morphism
from the base-changed curve `X_K` to the base change `(Jac X)_K` of the Jacobian. On points it is
the Abel–Jacobi morphism of `X`: a `T`-point of `X_K`, for `T` over `K`, is sent to the point of
`(Jac X)_K` corresponding to the Abel–Jacobi image of the same point regarded over `k`
(`mapPullbackAdj_homEquiv_symm_comp_abelJacobiBaseChange`). Through the base-change isomorphism
`jacobianBaseChangeIso f K : Jac (X_K) ≅ (Jac X)_K` it is the Abel–Jacobi morphism of `X_K`
pointed at the base change of `x₀` (`abelJacobi_comp_jacobianBaseChangeIso_hom`). Hence

* `isAlbanese_abelJacobiBaseChange`: `(Jac X)_K`, with `abelJacobiBaseChange f K hx₀`, has the
  Albanese property for `X_K` pointed at the base change of `x₀`;
* `eq_jacobianBaseChangeIso_iff`: `jacobianBaseChangeIso f K` is the unique isomorphism of
  abelian varieties `Jac (X_K) ≅ (Jac X)_K` carrying the Abel–Jacobi morphism of `X_K` to the
  base change of the Abel–Jacobi morphism of `X`.

## References

* J. S. Milne, *Abelian varieties* (2008), Part III, *Jacobian varieties*, Proposition 6.1 for the
  Albanese property of the Abel–Jacobi morphism, and Section 1 for the compatibility of the
  Jacobian with extension of the base field.
-/

public section

open CategoryTheory Limits Opposite MonoidalCategory
open scoped CategoryTheory.MonObj

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]
  (K : Type u) [Field K] [Algebra k K]
  {x₀ : Spec (.of k) ⟶ X} (hx₀ : x₀ ≫ f = 𝟙 _)

/-- **The Albanese property of the Jacobian.** For a smooth proper geometrically connected curve
`f : X ⟶ Spec k` with a rational point `x₀`, the Abel–Jacobi morphism `X ⟶ Jac X`,
`x ↦ 𝒪(x − x₀)`, has the Albanese property: every morphism from `X` to an abelian variety `A`
sending `x₀` to zero is the composite of the Abel–Jacobi morphism with a unique homomorphism
`Jac X ⟶ A`. -/
theorem isAlbanese_abelJacobi_jacobian :
    AbelianVariety.IsAlbanese (basePoint hx₀ (𝟙_ (Over (Spec (.of k)))))
      (abelJacobi f hx₀ (jacobianRepresentableBy f)) := by
  -- `isAlbanese_abelJacobi` is stated for the structure morphism `X ↘ Spec k` of an
  -- `X.Over (Spec k)` instance; with the instance `⟨f⟩` this is `f`.
  let : X.Over (Spec (.of k)) := ⟨f⟩
  have : IsProper (X ↘ Spec (.of k)) := ‹IsProper f›
  have : SmoothOfRelativeDimension 1 (X ↘ Spec (.of k)) := ‹SmoothOfRelativeDimension 1 f›
  have : GeometricallyConnected (X ↘ Spec (.of k)) := ‹GeometricallyConnected f›
  exact isAlbanese_abelJacobi hx₀ (jacobianRepresentableBy f)
    (jacobianRepresentableBy_homEquiv_mul f)

section BaseChange

/-- **The base change of the Abel–Jacobi morphism.** For a field extension `K / k`, the morphism
from the base-changed curve `X_K` to the base change `(Jac X)_K` of the Jacobian obtained by
pulling back the Abel–Jacobi morphism `X ⟶ Jac X` of the curve pointed at `x₀` along
`Spec K ⟶ Spec k`. -/
def abelJacobiBaseChange :
    Over.mk (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k K))) f) ⟶
      ((jacobian f).baseChange K).toOver :=
  (Over.mapPullbackAdj _).homEquiv _ _
      (baseChangePointToBase f _ (𝟙 _) ≫ abelJacobi f hx₀ (jacobianRepresentableBy f)) ≫
    eqToHom ((jacobian f).baseChange_toOver K).symm

/-- **The base change of the Abel–Jacobi morphism on points.** A `T`-point of the base-changed
curve `X_K`, for `T` over `K`, is sent by `abelJacobiBaseChange f K hx₀` to the point of
`(Jac X)_K` corresponding, under the pullback adjunction, to the image under the Abel–Jacobi
morphism of `X` of the same point regarded over `k`. -/
theorem mapPullbackAdj_homEquiv_symm_comp_abelJacobiBaseChange {T : Over (Spec (.of K))}
    (x : T ⟶ Over.mk (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k K))) f)) :
    ((Over.mapPullbackAdj (Spec.map (CommRingCat.ofHom (algebraMap k K)))).homEquiv T
        (jacobian f).toOver).symm
        (x ≫ abelJacobiBaseChange f K hx₀ ≫ eqToHom ((jacobian f).baseChange_toOver K)) =
      baseChangePointToBase f _ x ≫ abelJacobi f hx₀ (jacobianRepresentableBy f) := by
  rw [abelJacobiBaseChange, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
    Adjunction.homEquiv_naturality_left_symm, Equiv.symm_apply_apply, ← Category.assoc,
    comp_baseChangePointToBase, Category.comp_id]

/-- **The base change of the Abel–Jacobi morphism is the Abel–Jacobi morphism of the base
change.** Under the base-change isomorphism `jacobianBaseChangeIso f K : Jac (X_K) ≅ (Jac X)_K`,
the Abel–Jacobi morphism of the curve `X_K` pointed at the base change of `x₀` is the base change
`abelJacobiBaseChange f K hx₀` of the Abel–Jacobi morphism of `X`. -/
theorem abelJacobi_comp_jacobianBaseChangeIso_hom :
    abelJacobi (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k K))) f)
        (baseChangeSection_fst f x₀ hx₀ (Over.mk _))
        (jacobianRepresentableBy (pullback.fst _ f)) ≫
      AbelianVariety.Hom.toOverHom (jacobianBaseChangeIso f K).hom =
    abelJacobiBaseChange f K hx₀ := by
  let φ := Spec.map (CommRingCat.ofHom (algebraMap k K))
  -- Compare the adjoint points over `k` through the representation of `Pic⁰_{X/k}`.
  rw [← cancel_mono (eqToHom ((jacobian f).baseChange_toOver K))]
  apply ((Over.mapPullbackAdj φ).homEquiv _ (jacobian f).toOver).symm.injective
  apply (jacobianRepresentableBy f).homEquiv.injective
  have h := mapPullbackAdj_homEquiv_symm_comp_abelJacobiBaseChange f K hx₀ (𝟙 _)
  rw [Category.id_comp] at h
  rw [Category.assoc, jacobianRepresentableBy_homEquiv_baseChange, h]
  -- Both sides are Abel–Jacobi classes, related by the base change of `Pic⁰`.
  exact (congrArg _ (homEquiv_abelJacobi _ _ _)).trans
    ((relativePicardDegreeZeroFppfSheafBaseChangeIso_hom_app_abelJacobiMapToPicZeroFppf f φ hx₀
      (𝟙 _)).trans (homEquiv_comp_abelJacobi f hx₀ _ _).symm)

/-- **The Albanese property after base change.** For a field extension `K / k`, the base change
`(Jac X)_K` of the Jacobian, with the base change `abelJacobiBaseChange f K hx₀` of the
Abel–Jacobi morphism, has the Albanese property for the base-changed curve `X_K` pointed at the
base change of `x₀`. -/
theorem isAlbanese_abelJacobiBaseChange :
    AbelianVariety.IsAlbanese
      (basePoint (baseChangeSection_fst f x₀ hx₀
        (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K))))) (𝟙_ (Over (Spec (.of K)))))
      (abelJacobiBaseChange f K hx₀) := by
  rw [← abelJacobi_comp_jacobianBaseChangeIso_hom]
  exact (isAlbanese_abelJacobi_jacobian _ _).of_iso _

/-- The base change of the Abel–Jacobi morphism sends the base change of `x₀` to the unit of
`(Jac X)_K`. -/
@[simp]
theorem basePoint_comp_abelJacobiBaseChange :
    basePoint (baseChangeSection_fst f x₀ hx₀
        (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K))))) (𝟙_ (Over (Spec (.of K)))) ≫
      abelJacobiBaseChange f K hx₀ = η[((jacobian f).baseChange K).toOver] :=
  (isAlbanese_abelJacobiBaseChange f K hx₀).comp_eq_one

/-- **The base-change isomorphism of the Jacobian is characterized by the Abel–Jacobi morphism.**
An isomorphism of abelian varieties `Jac (X_K) ≅ (Jac X)_K` is `jacobianBaseChangeIso f K` exactly
when it carries the Abel–Jacobi morphism of `X_K`, pointed at the base change of `x₀`, to the base
change of the Abel–Jacobi morphism of `X`. -/
theorem eq_jacobianBaseChangeIso_iff
    (e : jacobian (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k K))) f) ≅
      (jacobian f).baseChange K) :
    e = jacobianBaseChangeIso f K ↔
      abelJacobi (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k K))) f)
          (baseChangeSection_fst f x₀ hx₀ (Over.mk _))
          (jacobianRepresentableBy (pullback.fst _ f)) ≫ AbelianVariety.Hom.toOverHom e.hom =
        abelJacobiBaseChange f K hx₀ := by
  refine ⟨fun he ↦ he ▸ abelJacobi_comp_jacobianBaseChangeIso_hom f K hx₀, fun he ↦ ?_⟩
  ext1
  exact (isAlbanese_abelJacobi_jacobian _ _).hom_ext
    (he.trans (abelJacobi_comp_jacobianBaseChangeIso_hom f K hx₀).symm)

end BaseChange

end

end TauCeti.AlgebraicGeometry
