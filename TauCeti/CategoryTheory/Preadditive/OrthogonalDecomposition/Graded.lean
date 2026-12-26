/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.GradedObject.FiniteSupport.Sigma
public import TauCeti.CategoryTheory.Preadditive.OrthogonalDecomposition.Basic

/-!
# Orthogonal decompositions by copies of one category

Let `J : A × Discrete T ⥤ E` be a functor to a preadditive category with finite biproducts, and
suppose that the functors `M ↦ J (M, t)`, for `t` in `T`, are an orthogonal decomposition of `E`.
Then the functor `X ↦ ∐ₜ J (X t, t)` is an equivalence from the finitely supported `T`-graded
objects of `A` to `E`. If `J` is monoidal, then so is this functor, by
`CategoryTheory.GradedObject.FinitelySupported.sigmaMonoidal`.

## Main definitions

* `TauCeti.IsOrthogonalDecomposition.finiteSupportSumIsoSigma`: the functor `X ↦ ∐ₜ J (X t, t)` is
  the functor `TauCeti.finiteSupportSum` of the decomposition.

## Main results

* `TauCeti.IsOrthogonalDecomposition.isEquivalence_sigma`: it is an equivalence.
-/

public section

open CategoryTheory Limits GradedObject

namespace TauCeti.IsOrthogonalDecomposition

universe w v₁ v₂ u₁ u₂

variable {T : Type w} {A : Type u₂} {E : Type u₁} [Category.{v₂} A] [Category.{v₁} E]
  [Preadditive E] {J : A × Discrete T ⥤ E} {F : T → A ⥤ E}

/-- For fully faithful functors `F t : A ⥤ E` on one category `A`, the families with only finitely
many nonzero `F t (X t)` are the finitely supported graded objects. -/
theorem finiteSupport_eq (h : IsOrthogonalDecomposition F) :
    finiteSupport F = (HasFiniteSupport : ObjectProperty (GradedObject T A)) := by
  have := h.full
  have := h.faithful
  ext X
  have hX (t : T) : IsZero ((F t).obj (X t)) ↔ IsZero (X t) :=
    ⟨IsZero.of_full_of_faithful_of_isZero (F t) _, fun hXt ↦ (IsZero.iff_id_eq_zero _).2 (by
      rw [← (F t).map_id, hXt.eq_of_src (𝟙 _) ((F t).preimage 0), Functor.map_preimage])⟩
  rw [finiteSupport_iff, hasFiniteSupport_iff_finite]
  simp only [hX]
  exact iff_of_eq (congrArg Set.Finite (Set.ext fun t ↦ (mem_support X t).symm))

variable [HasZeroMorphisms A] [HasFiniteBiproducts E]
  [∀ t : T, (Prod.sectL A (Discrete.mk t) ⋙ J).PreservesZeroMorphisms]

/-- The isomorphism `⨁ F t (X t) ≅ ∐ₜ J (X t, t)`. -/
private noncomputable def sumIso (h : IsOrthogonalDecomposition F)
    (e : ∀ t, F t ≅ Prod.sectL A (Discrete.mk t) ⋙ J) (X : (finiteSupport F).FullSubcategory) :
    (⨁ fun t ↦ (F t).obj (X.obj t)) ≅ (FinitelySupported.sigma J).obj
      ((ObjectProperty.fullSubcategoryCongr h.finiteSupport_eq).functor.obj X) :=
  (biproduct.isColimit fun t ↦ (F t).obj (X.obj t)).coconePointsIsoOfNatIso
    (coproductIsCoproduct _) (Discrete.natIso fun t ↦ (e t.as).app (X.obj t.as))

@[reassoc]
private theorem ι_sumIso_hom (h : IsOrthogonalDecomposition F)
    (e : ∀ t, F t ≅ Prod.sectL A (Discrete.mk t) ⋙ J) (X : (finiteSupport F).FullSubcategory)
    (t : T) : biproduct.ι (fun t ↦ (F t).obj (X.obj t)) t ≫ (h.sumIso e X).hom =
      (e t).hom.app (X.obj t) ≫ FinitelySupported.sigmaι J
        ((ObjectProperty.fullSubcategoryCongr h.finiteSupport_eq).functor.obj X) t :=
  -- The inclusions of the summands are the components of the two cocones that define `sumIso`.
  (biproduct.isColimit fun t ↦ (F t).obj (X.obj t)).comp_coconePointsIsoOfNatIso_hom
    (coproductIsCoproduct fun t ↦ J.obj
      (((ObjectProperty.fullSubcategoryCongr h.finiteSupport_eq).functor.obj X).obj t,
        Discrete.mk t))
    (Discrete.natIso fun t ↦ (e t.as).app (X.obj t.as)) (Discrete.mk t)

/-- The functor `X ↦ ⨁ F t (X t)` of an orthogonal decomposition is `X ↦ ∐ₜ J (X t, t)`, if `F t`
is `M ↦ J (M, t)`. -/
noncomputable def finiteSupportSumIsoSigma (h : IsOrthogonalDecomposition F)
    (e : ∀ t, F t ≅ Prod.sectL A (Discrete.mk t) ⋙ J) :
    finiteSupportSum F ≅
      (ObjectProperty.fullSubcategoryCongr h.finiteSupport_eq).functor ⋙
        FinitelySupported.sigma J :=
  NatIso.ofComponents (h.sumIso e) fun {X Y} f ↦ biproduct.hom_ext' _ _ fun t ↦ by
    -- Unfold the values of `finiteSupportSum F` and of the composite functor on `f`.
    change biproduct.ι (fun t ↦ (F t).obj (X.obj t)) t ≫
        biproduct.map (fun t ↦ (F t).map (f.hom t)) ≫ (h.sumIso e Y).hom =
      biproduct.ι (fun t ↦ (F t).obj (X.obj t)) t ≫ (h.sumIso e X).hom ≫
        (FinitelySupported.sigma J).map
          ((ObjectProperty.fullSubcategoryCongr h.finiteSupport_eq).functor.map f)
    rw [biproduct.ι_map_assoc, ι_sumIso_hom, ι_sumIso_hom_assoc, FinitelySupported.sigmaι_map]
    exact (e t).hom.naturality_assoc (f.hom t) _

/-- On the summand `F t (X t)`, the isomorphism `finiteSupportSumIsoSigma` is the given isomorphism
`F t (X t) ≅ J (X t, t)`. -/
@[reassoc, simp]
theorem ι_finiteSupportSumIsoSigma_hom_app (h : IsOrthogonalDecomposition F)
    (e : ∀ t, F t ≅ Prod.sectL A (Discrete.mk t) ⋙ J) (X : (finiteSupport F).FullSubcategory)
    (t : T) :
    biproduct.ι (fun t ↦ (F t).obj (X.obj t)) t ≫ (h.finiteSupportSumIsoSigma e).hom.app X =
      (e t).hom.app (X.obj t) ≫ FinitelySupported.sigmaι J
        ((ObjectProperty.fullSubcategoryCongr h.finiteSupport_eq).functor.obj X) t :=
  h.ι_sumIso_hom e X t

/-- **If the functors `M ↦ J (M, t)` are an orthogonal decomposition of `E`, then
`X ↦ ∐ₜ J (X t, t)` is an equivalence** from the finitely supported graded objects of `A` to `E`. -/
theorem isEquivalence_sigma (h : IsOrthogonalDecomposition F)
    (e : ∀ t, F t ≅ Prod.sectL A (Discrete.mk t) ⋙ J) :
    (FinitelySupported.sigma J).IsEquivalence := by
  have : (finiteSupportSum F).IsEquivalence := by
    rw [← h.equivalence_functor]
    infer_instance
  have := Functor.isEquivalence_of_iso (h.finiteSupportSumIsoSigma e)
  exact Functor.isEquivalence_of_comp_left
    (ObjectProperty.fullSubcategoryCongr h.finiteSupport_eq).functor _

end TauCeti.IsOrthogonalDecomposition
