/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
public import Mathlib.Algebra.Module.End
public import TauCeti.CategoryTheory.Preadditive.RingAction

/-!
# `Ext` groups as a shifted coyoneda functor

For an object `Z` of an abelian category `C`, the functor `Extⁿ(Z, -)` is the composite of
placing an object in degree zero, shifting by `n` in the derived category, and applying the
additive coyoneda functor of `Z` placed in degree zero.
-/

public section

open CategoryTheory Functor DerivedCategory

universe w v u

namespace CategoryTheory.Abelian

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C] [HasExt.{w} C]

/-- The functor `Extⁿ(Z, -)` is the coyoneda functor of `Z[0]` applied to `-[0]` shifted
by `n` in the derived category. -/
noncomputable def extFunctorObjIsoPreadditiveCoyoneda (Z : C) (n : ℕ) :
    extFunctorObj Z n ≅ singleFunctor C 0 ⋙ shiftFunctor _ (n : ℤ) ⋙
      preadditiveCoyoneda.obj (Opposite.op ((singleFunctor C 0).obj Z)) := by
  refine NatIso.ofComponents (fun _ ↦ Ext.homAddEquiv.toAddCommGrpIso) ?_
  intro S T f
  ext x
  exact (Ext.hom_comp_singleFunctor_map_shift x f).symm

/-- The comparison sends an `Ext` class to its underlying shifted morphism. This is not a
`simp` lemma: `simp` rewrites the types in its left-hand side. -/
lemma extFunctorObjIsoPreadditiveCoyoneda_hom_app_apply (Z : C) (n : ℕ) {X : C}
    (x : Ext Z X n) :
    (extFunctorObjIsoPreadditiveCoyoneda Z n).hom.app X x = x.hom := by
  rfl

/-- The inverse comparison sends a shifted morphism to its `Ext` class. This is not a `simp`
lemma: `simp` rewrites the types in its left-hand side. -/
lemma extFunctorObjIsoPreadditiveCoyoneda_inv_app_apply (Z : C) (n : ℕ) {X : C}
    (x : (singleFunctor C 0).obj Z ⟶ ((singleFunctor C 0).obj X)⟦(n : ℤ)⟧) :
    (extFunctorObjIsoPreadditiveCoyoneda Z n).inv.app X x = Ext.homAddEquiv.symm x := by
  rfl

end CategoryTheory.Abelian

namespace RingHom

open CategoryTheory Functor DerivedCategory

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory.{w} C]
  {R : Type*} [Semiring R] {K L : CochainComplex C ℤ}
  (ρ : R →+* End K) (Z : DerivedCategory C) (n : ℤ)

/-- An action on a complex acts on shifted derived morphisms by postcomposition. -/
noncomputable def derivedHomAction : R →+* AddMonoid.End (Z ⟶ (Q.obj K)⟦n⟧) :=
  let S := (Q (C := C)) ⋙ shiftFunctor _ n
  (Module.toAddMonoidEnd (End (S.obj K)) (Z ⟶ S.obj K)).comp ((S.mapEndRingHom K).comp ρ)

/-- The induced action is postcomposition by the shifted derived endomorphism. -/
@[simp]
theorem derivedHomAction_apply (r : R) (x : Z ⟶ (Q.obj K)⟦n⟧) :
    ρ.derivedHomAction Z n r x = x ≫ (Q.map (ρ r).asHom)⟦n⟧' := by
  let S := (Q (C := C)) ⋙ shiftFunctor _ n
  -- The additive endomorphism attached to an endomorphism acts by the canonical
  -- postcomposition module structure on the morphism group.
  change x ≫ (S.mapEndRingHom K (ρ r)).asHom = _
  rw [Functor.mapEndRingHom_apply_asHom]
  rfl

/-- The module structure on shifted derived morphisms induced by an action on the complex. -/
noncomputable abbrev derivedHomModule : Module R (Z ⟶ (Q.obj K)⟦n⟧) :=
  Module.compHom _ (ρ.derivedHomAction Z n)

/-- Scalar multiplication on shifted derived morphisms is postcomposition. -/
@[simp]
theorem derivedHom_smul (r : R) (x : Z ⟶ (Q.obj K)⟦n⟧) :
    letI := ρ.derivedHomModule Z n
    r • x = x ≫ (Q.map (ρ r).asHom)⟦n⟧' := ρ.derivedHomAction_apply Z n r x

/-- An equivariant map of complexes gives a linear map of shifted derived morphism groups. -/
noncomputable def derivedHomLinearMap (σ : R →+* End L) (f : K ⟶ L)
    (hf : f ∈ ρ.equivariantHom σ) :
    letI := ρ.derivedHomModule Z n
    letI := σ.derivedHomModule Z n
    (Z ⟶ (Q.obj K)⟦n⟧) →ₗ[R] (Z ⟶ (Q.obj L)⟦n⟧) :=
  letI := ρ.derivedHomModule Z n
  letI := σ.derivedHomModule Z n
  { toFun := fun x ↦ x ≫ (Q.map f)⟦n⟧'
    map_add' := fun x y ↦ Preadditive.add_comp _ _ _ x y _
    map_smul' := fun r x ↦ by
      simp only [RingHom.id_apply, derivedHom_smul]
      let S := (Q (C := C)) ⋙ shiftFunctor _ n
      have h := S.map_mem_equivariantHom hf
      have hr := (RingHom.mem_equivariantHom_iff.mp h) r
      simp only [RingHom.comp_apply, Functor.mapEndRingHom_apply_asHom] at hr
      exact (Category.assoc _ _ _).trans ((congrArg (fun t ↦ x ≫ t) hr).trans
        (Category.assoc _ _ _).symm) }

@[simp]
theorem derivedHomLinearMap_apply (σ : R →+* End L) (f : K ⟶ L)
    (hf : f ∈ ρ.equivariantHom σ) (x : Z ⟶ (Q.obj K)⟦n⟧) :
    ρ.derivedHomLinearMap Z n σ f hf x = x ≫ (Q.map f)⟦n⟧' := by
  unfold derivedHomLinearMap
  rfl

/-- An equivariant quasi-isomorphism induces a linear equivalence on shifted derived morphisms. -/
noncomputable def derivedHomLinearEquiv (σ : R →+* End L) (f : K ⟶ L)
    (hf : f ∈ ρ.equivariantHom σ) [QuasiIso f] :
    letI := ρ.derivedHomModule Z n
    letI := σ.derivedHomModule Z n
    (Z ⟶ (Q.obj K)⟦n⟧) ≃ₗ[R] (Z ⟶ (Q.obj L)⟦n⟧) := by
  letI := ρ.derivedHomModule Z n
  letI := σ.derivedHomModule Z n
  refine LinearEquiv.ofBijective (ρ.derivedHomLinearMap Z n σ f hf) ?_
  have : IsIso (Q.map f) := (isIso_Q_map_iff_quasiIso C f).2 inferInstance
  constructor
  · intro x y h
    exact (cancel_mono ((Q.map f)⟦n⟧')).1 h
  · intro y
    exact ⟨y ≫ inv ((Q.map f)⟦n⟧'), by simp⟩

/-- The forward map of the derived equivalence is the induced linear map. -/
@[simp]
theorem derivedHomLinearEquiv_apply (σ : R →+* End L) (f : K ⟶ L)
    (hf : f ∈ ρ.equivariantHom σ) [QuasiIso f] (x : Z ⟶ (Q.obj K)⟦n⟧) :
    ρ.derivedHomLinearEquiv Z n σ f hf x = ρ.derivedHomLinearMap Z n σ f hf x := by
  unfold derivedHomLinearEquiv
  rfl

end RingHom
