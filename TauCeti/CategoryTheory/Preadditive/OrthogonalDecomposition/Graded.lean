/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.GradedObject.FiniteSupport.Sigma
public import TauCeti.CategoryTheory.Preadditive.OrthogonalDecomposition.Basic
import TauCeti.CategoryTheory.Limits.Shapes.ZeroMorphisms

/-!
# Orthogonal decompositions by copies of one category

Let `J : A × Discrete T ⥤ E` be a functor to a preadditive category with finite biproducts, and
suppose that the functors `M ↦ J (M, t)`, for `t` in `T`, are an orthogonal decomposition of `E`.
Then the functor `X ↦ ∐ₜ J (X t, t)` is an equivalence from the finitely supported `T`-graded
objects of `A` to `E`. If `J` is monoidal and the tensor products of `A` and `E` preserve finite
coproducts, then this functor is monoidal, by
`CategoryTheory.GradedObject.FinitelySupported.sigmaMonoidal`.

The comparison of `X ↦ ∐ₜ J (X t, t)` with `TauCeti.finiteSupportSum` only needs the functors
`M ↦ J (M, t)` to be fully faithful.

## Main definitions

* `TauCeti.finiteSupportSumIsoSigma`: the functor `X ↦ ∐ₜ J (X t, t)` is the functor
  `TauCeti.finiteSupportSum` of the family `M ↦ J (M, t)`.

## Main results

* `TauCeti.finiteSupport_eq`: for fully faithful functors on one category, the two notions of finite
  support agree.
* `TauCeti.IsOrthogonalDecomposition.isEquivalence_sigma`: for an orthogonal decomposition,
  `X ↦ ∐ₜ J (X t, t)` is an equivalence.
-/

public section

open CategoryTheory Limits GradedObject

namespace TauCeti

universe w v₁ v₂ u₁ u₂

variable {T : Type w} {A : Type u₂} {E : Type u₁} [Category.{v₂} A] [Category.{v₁} E]
  {J : A × Discrete T ⥤ E}

/-- For fully faithful functors `F t : A ⥤ E` on one category `A`, the families with only finitely
many nonzero `F t (X t)` are the finitely supported graded objects. -/
theorem finiteSupport_eq [HasZeroMorphisms E] (F : T → A ⥤ E) [∀ t, (F t).Full]
    [∀ t, (F t).Faithful] :
    finiteSupport F = (HasFiniteSupport : ObjectProperty (GradedObject T A)) := by
  ext X
  have hX (t : T) : IsZero ((F t).obj (X t)) ↔ IsZero (X t) :=
    letI := (Functor.FullyFaithful.ofFullyFaithful (F t)).hasZeroMorphisms
    (F t).isZero_obj_iff (X t)
  rw [finiteSupport_iff, hasFiniteSupport_iff_finite]
  simp only [hX]
  exact iff_of_eq (congrArg Set.Finite (Set.ext fun t ↦ (mem_support X t).symm))

section Sum

variable {F : T → A ⥤ E} [HasZeroMorphisms A] [HasZeroMorphisms E] [HasFiniteBiproducts E]
  [∀ t, (F t).Full] [∀ t, (F t).Faithful]
  [∀ t : T, (Prod.sectL A (Discrete.mk t) ⋙ J).PreservesZeroMorphisms]

/-- The isomorphism `⨁ F t (X t) ≅ ∐ₜ J (X t, t)`. -/
private noncomputable def sumIso (e : ∀ t, F t ≅ Prod.sectL A (Discrete.mk t) ⋙ J)
    (X : (finiteSupport F).FullSubcategory) :
    (⨁ fun t ↦ (F t).obj (X.obj t)) ≅ (FinitelySupported.sigma J).obj
      ((ObjectProperty.fullSubcategoryCongr (finiteSupport_eq F)).functor.obj X) :=
  (biproduct.isColimit fun t ↦ (F t).obj (X.obj t)).coconePointsIsoOfNatIso
    (FinitelySupported.isColimitSigma J
      ((ObjectProperty.fullSubcategoryCongr (finiteSupport_eq F)).functor.obj X))
    (Discrete.natIso fun t ↦ (e t.as).app (X.obj t.as))

@[reassoc]
private theorem ι_sumIso_hom (e : ∀ t, F t ≅ Prod.sectL A (Discrete.mk t) ⋙ J)
    (X : (finiteSupport F).FullSubcategory) (t : T) :
    biproduct.ι (fun t ↦ (F t).obj (X.obj t)) t ≫ (sumIso e X).hom =
      (e t).hom.app (X.obj t) ≫ FinitelySupported.sigmaι J
        ((ObjectProperty.fullSubcategoryCongr (finiteSupport_eq F)).functor.obj X) t :=
  -- The inclusions of the summands are the components of the two cocones that define `sumIso`.
  (biproduct.isColimit fun t ↦ (F t).obj (X.obj t)).comp_coconePointsIsoOfNatIso_hom
    (FinitelySupported.isColimitSigma J
      ((ObjectProperty.fullSubcategoryCongr (finiteSupport_eq F)).functor.obj X))
    (Discrete.natIso fun t ↦ (e t.as).app (X.obj t.as)) (Discrete.mk t)

/-- For fully faithful functors `F t`, the functor `X ↦ ⨁ F t (X t)` is `X ↦ ∐ₜ J (X t, t)`, if
`F t` is `M ↦ J (M, t)`. -/
noncomputable def finiteSupportSumIsoSigma (e : ∀ t, F t ≅ Prod.sectL A (Discrete.mk t) ⋙ J) :
    finiteSupportSum F ≅
      (ObjectProperty.fullSubcategoryCongr (finiteSupport_eq F)).functor ⋙
        FinitelySupported.sigma J :=
  NatIso.ofComponents (sumIso e) fun {X Y} f ↦ biproduct.hom_ext' _ _ fun t ↦ by
    -- Unfold the values of `finiteSupportSum F` and of the composite functor on `f`.
    change biproduct.ι (fun t ↦ (F t).obj (X.obj t)) t ≫
        biproduct.map (fun t ↦ (F t).map (f.hom t)) ≫ (sumIso e Y).hom =
      biproduct.ι (fun t ↦ (F t).obj (X.obj t)) t ≫ (sumIso e X).hom ≫
        (FinitelySupported.sigma J).map
          ((ObjectProperty.fullSubcategoryCongr (finiteSupport_eq F)).functor.map f)
    rw [biproduct.ι_map_assoc, ι_sumIso_hom, ι_sumIso_hom_assoc, FinitelySupported.sigmaι_map]
    exact (e t).hom.naturality_assoc (f.hom t) _

/-- On the summand `F t (X t)`, the isomorphism `finiteSupportSumIsoSigma` is the given isomorphism
`F t (X t) ≅ J (X t, t)`. -/
@[reassoc, simp]
theorem ι_finiteSupportSumIsoSigma_hom_app (e : ∀ t, F t ≅ Prod.sectL A (Discrete.mk t) ⋙ J)
    (X : (finiteSupport F).FullSubcategory) (t : T) :
    biproduct.ι (fun t ↦ (F t).obj (X.obj t)) t ≫ (finiteSupportSumIsoSigma e).hom.app X =
      (e t).hom.app (X.obj t) ≫ FinitelySupported.sigmaι J
        ((ObjectProperty.fullSubcategoryCongr (finiteSupport_eq F)).functor.obj X) t :=
  ι_sumIso_hom e X t

end Sum

/-- **If the functors `M ↦ J (M, t)` are an orthogonal decomposition of `E`, then
`X ↦ ∐ₜ J (X t, t)` is an equivalence** from the finitely supported graded objects of `A` to `E`. -/
theorem IsOrthogonalDecomposition.isEquivalence_sigma [Preadditive E] [HasZeroMorphisms A]
    [HasFiniteBiproducts E] [∀ t : T, (Prod.sectL A (Discrete.mk t) ⋙ J).PreservesZeroMorphisms]
    {F : T → A ⥤ E} (h : IsOrthogonalDecomposition F)
    (e : ∀ t, F t ≅ Prod.sectL A (Discrete.mk t) ⋙ J) :
    (FinitelySupported.sigma J).IsEquivalence := by
  have := h.full
  have := h.faithful
  have : (finiteSupportSum F).IsEquivalence := by
    rw [← h.equivalence_functor]
    infer_instance
  have := Functor.isEquivalence_of_iso (finiteSupportSumIsoSigma e)
  exact Functor.isEquivalence_of_comp_left
    (ObjectProperty.fullSubcategoryCongr (finiteSupport_eq F)).functor _

end TauCeti
