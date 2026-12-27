/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.Patching
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.Preadditive
public import TauCeti.RingTheory.Pullback

/-!
# Milnor patching and maps of squares

Let `π₁ : A₁ →+* Q`, `π₂ : A₂ →+* Q` and `π₁' : A₁' →+* Q'`, `π₂' : A₂' →+* Q'` be two cospans of
possibly noncommutative rings, with fibre products `D` and `D'`. A map of cospans, that is ring
homomorphisms `φ₁ : A₁ →+* A₁'`, `φ₂ : A₂ →+* A₂'` and `ψ : Q →+* Q'` with `π₁' ∘ φ₁ = ψ ∘ π₁` and
`π₂' ∘ φ₂ = ψ ∘ π₂`, induces `Φ : D →+* D'` (`RingHom.pullbackMap`). It also extends the scalars of
patching triples: `(P₁, P₂, α)` is sent to `(P₁ ⊗ A₁', P₂ ⊗ A₂', α ⊗ Q')`, where `α ⊗ Q'` is read
through the canonical isomorphisms `(Pⱼ ⊗ Aⱼ') ⊗ Q' ≅ (Pⱼ ⊗ Q) ⊗ Q'`.

This file shows that Milnor's patching theorem is natural in maps of cospans. The patching functor
commutes with extension of scalars: the triple of `P ⊗_D D'` is the extension of the triple of `P`.
When each cospan has a surjective leg, the patched modules `M(T)` therefore do too:
`M(T) ⊗_D D' ≅ M(T')` for the extension `T'` of `T`, through `(x, y) ⊗ 1 ↦ (x ⊗ 1, y ⊗ 1)`.

## Main definitions

* `RingHom.extendScalarsCospanTransform h₁ h₂`: extension of scalars along a map of cospans of
  rings, as a transformation of cospans of categories.
* `RingHom.patchingTriplesExtendScalars h₁ h₂`: extension of scalars of patching triples along a
  map of cospans.
* `RingHom.patchingTriplesExtendScalarsIdIso π₁ π₂`,
  `RingHom.patchingTriplesExtendScalarsOfCompIso h₁ h₂ h₁' h₂'`: extension of scalars of patching
  triples along the identity and along a composite of maps of cospans.
* `RingHom.patchingFunctorCompExtendScalarsIso h₁ h₂`: the patching functors commute with
  extension of scalars.
* `RingHom.patchedModuleFunctorCompExtendScalarsIso h₁ h₂ hπ hπ'`: the patched module functors
  commute with extension of scalars.

## Main results

* `RingHom.gluing_patchingTriplesExtendScalars_commSqEquiv`: the gluing isomorphism of an extended
  patching triple.
* `RingHom.fst_patchedModuleFunctorCompExtendScalarsIso_hom_app_one_tmul` and
  `RingHom.snd_patchedModuleFunctorCompExtendScalarsIso_hom_app_one_tmul`: the isomorphism
  `M(T) ⊗_D D' ≅ M(T')` sends `(x, y) ⊗ 1` to `(x ⊗ 1, y ⊗ 1)`.

## References

* J. Milnor, *Introduction to Algebraic K-Theory*, Annals of Mathematics Studies 72 (1971), §2.
* C. A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Chapter I, §2.
-/

public section

noncomputable section

open CategoryTheory Limits TauCeti BalancedExtension

namespace RingHom

universe u

variable {A₁ A₂ Q A₁' A₂' Q' : Type u} [Ring A₁] [Ring A₂] [Ring Q] [Ring A₁'] [Ring A₂'] [Ring Q']
  {π₁ : A₁ →+* Q} {π₂ : A₂ →+* Q} {π₁' : A₁' →+* Q'} {π₂' : A₂' →+* Q'}
  {φ₁ : A₁ →+* A₁'} {φ₂ : A₂ →+* A₂'} {ψ : Q →+* Q'}
  (h₁ : π₁'.comp φ₁ = ψ.comp π₁) (h₂ : π₂'.comp φ₂ = ψ.comp π₂)

/-- The transformation of cospans of categories given by extension of scalars along a map
`(φ₁, φ₂, ψ)` of cospans of rings: its functors are the extensions of scalars along `φ₁`, `ψ` and
`φ₂`, and its squares are the canonical isomorphisms `(Pⱼ ⊗ Q) ⊗ Q' ≅ (Pⱼ ⊗ Aⱼ') ⊗ Q'`. -/
-- Exposed so that the functors of the transformation are definitionally extensions of scalars.
@[expose, simps left base right squareLeft_iso squareRight_iso]
def extendScalarsCospanTransform : CatCospanTransform
    (RingHom.op π₁).finiteProjectiveModulesExtendScalars
    (RingHom.op π₂).finiteProjectiveModulesExtendScalars
    (RingHom.op π₁').finiteProjectiveModulesExtendScalars
    (RingHom.op π₂').finiteProjectiveModulesExtendScalars where
  left := (RingHom.op φ₁).finiteProjectiveModulesExtendScalars
  base := (RingHom.op ψ).finiteProjectiveModulesExtendScalars
  right := (RingHom.op φ₂).finiteProjectiveModulesExtendScalars
  squareLeft := ⟨finiteProjectiveModulesExtendScalarsCompIso _ _ _ _
    (op_comp_op_eq_op_comp_op h₁.symm)⟩
  squareRight := ⟨finiteProjectiveModulesExtendScalarsCompIso _ _ _ _
    (op_comp_op_eq_op_comp_op h₂.symm)⟩

/-- **Extension of scalars of patching triples** along a map `(φ₁, φ₂, ψ)` of cospans of rings. It
sends `(P₁, P₂, α)` to `(P₁ ⊗ A₁', P₂ ⊗ A₂', α')`, where `α'` is `α ⊗ Q'` read through the canonical
isomorphisms `(Pⱼ ⊗ Aⱼ') ⊗ Q' ≅ (Pⱼ ⊗ Q) ⊗ Q'`, and a morphism to the pair of its extensions. -/
-- Exposed so that the components of the image of a triple are definitionally its extensions.
@[expose]
def patchingTriplesExtendScalars : π₁.PatchingTriples π₂ ⥤ π₁'.PatchingTriples π₂' :=
  CategoricalPullback.map (extendScalarsCospanTransform h₁ h₂)

@[simp]
theorem patchingTriplesExtendScalars_obj_fst (T : π₁.PatchingTriples π₂) :
    ((patchingTriplesExtendScalars h₁ h₂).obj T).fst =
      (RingHom.op φ₁).finiteProjectiveModulesExtendScalars.obj T.fst :=
  (rfl)

@[simp]
theorem patchingTriplesExtendScalars_obj_snd (T : π₁.PatchingTriples π₂) :
    ((patchingTriplesExtendScalars h₁ h₂).obj T).snd =
      (RingHom.op φ₂).finiteProjectiveModulesExtendScalars.obj T.snd :=
  (rfl)

@[simp]
theorem patchingTriplesExtendScalars_map_fst {T T' : π₁.PatchingTriples π₂} (g : T ⟶ T') :
    ((patchingTriplesExtendScalars h₁ h₂).map g).fst =
      (RingHom.op φ₁).finiteProjectiveModulesExtendScalars.map g.fst :=
  (rfl)

@[simp]
theorem patchingTriplesExtendScalars_map_snd {T T' : π₁.PatchingTriples π₂} (g : T ⟶ T') :
    ((patchingTriplesExtendScalars h₁ h₂).map g).snd =
      (RingHom.op φ₂).finiteProjectiveModulesExtendScalars.map g.snd :=
  (rfl)

/-- The comparison of an extended patching triple, as a composite of natural isomorphisms. -/
@[simp]
theorem patchingTriplesExtendScalars_obj_iso (T : π₁.PatchingTriples π₂) :
    ((patchingTriplesExtendScalars h₁ h₂).obj T).iso =
      ((finiteProjectiveModulesExtendScalarsCompIso _ _ _ _
          (op_comp_op_eq_op_comp_op h₁.symm)).app T.fst).symm ≪≫
        (RingHom.op ψ).finiteProjectiveModulesExtendScalars.mapIso T.iso ≪≫
        (finiteProjectiveModulesExtendScalarsCompIso _ _ _ _
          (op_comp_op_eq_op_comp_op h₂.symm)).app T.snd :=
  CategoricalPullback.map_obj_iso _ T

/-- Extension of scalars of patching triples along a map of cospans is additive. -/
instance additive_patchingTriplesExtendScalars :
    (patchingTriplesExtendScalars h₁ h₂).Additive :=
  have : (extendScalarsCospanTransform h₁ h₂).left.Additive :=
    inferInstanceAs (RingHom.op φ₁).finiteProjectiveModulesExtendScalars.Additive
  have : (extendScalarsCospanTransform h₁ h₂).right.Additive :=
    inferInstanceAs (RingHom.op φ₂).finiteProjectiveModulesExtendScalars.Additive
  CategoricalPullback.additive_map _

/-- The square of `RingHom.extendScalarsCospanTransform` over a leg `π`, for the identity map of
cospans, corresponds to the identity square under the identification of extension of scalars along
the identities with the identity functors. -/
private theorem compIso_comp_whiskerRight_idIso {A Q : Type u} [Ring A] [Ring Q] (π : A →+* Q) :
    (finiteProjectiveModulesExtendScalarsCompIso _ _ _ _ (op_comp_op_eq_op_comp_op
          ((RingHom.id_comp π).trans (RingHom.comp_id π).symm))).hom ≫
        Functor.whiskerRight (finiteProjectiveModulesExtendScalarsIdIso (RingHom.op (RingHom.id A))
          (RingHom.ext fun _ ↦ rfl)).hom (RingHom.op π).finiteProjectiveModulesExtendScalars =
      Functor.whiskerLeft (RingHom.op π).finiteProjectiveModulesExtendScalars
          (finiteProjectiveModulesExtendScalarsIdIso (RingHom.op (RingHom.id Q))
            (RingHom.ext fun _ ↦ rfl)).hom ≫
        (CatCommSq.vId (RingHom.op π).finiteProjectiveModulesExtendScalars).iso.hom := by
  refine NatTrans.ext (funext fun P ↦ ?_)
  rw [NatTrans.comp_app, NatTrans.comp_app, CatCommSq.vId_iso_hom_app, Functor.whiskerRight_app,
    Functor.whiskerLeft_app]
  exact (finiteProjectiveModulesExtendScalarsCompIso_hom_app_comp_map_idIso _ _ _ P).trans
    (Category.comp_id _).symm

/-- The square of `RingHom.extendScalarsCospanTransform` over a leg `π`, for a composite of maps of
cospans, corresponds to the pasted square under the identification of extension of scalars along
the composites with repeated extension. -/
private theorem compIso_comp_whiskerRight_ofCompIso {A Q A' Q' A'' Q'' : Type u} [Ring A] [Ring Q]
    [Ring A'] [Ring Q'] [Ring A''] [Ring Q''] {π : A →+* Q} {π' : A' →+* Q'} {π'' : A'' →+* Q''}
    {φ : A →+* A'} {φ' : A' →+* A''} {ψ : Q →+* Q'} {ψ' : Q' →+* Q''}
    (h : π'.comp φ = ψ.comp π) (h' : π''.comp φ' = ψ'.comp π') :
    (finiteProjectiveModulesExtendScalarsCompIso _ _ _ _ (op_comp_op_eq_op_comp_op
          (f := π) (g := φ'.comp φ) (h := ψ'.comp ψ) (f' := π'')
          (by rw [RingHom.comp_assoc, ← h, ← RingHom.comp_assoc, ← h', RingHom.comp_assoc]))).hom ≫
        Functor.whiskerRight (finiteProjectiveModulesExtendScalarsOfCompIso (RingHom.op φ)
          (RingHom.op φ') (RingHom.op (φ'.comp φ)) (RingHom.ext fun _ ↦ rfl)).hom
            (RingHom.op π'').finiteProjectiveModulesExtendScalars =
      Functor.whiskerLeft (RingHom.op π).finiteProjectiveModulesExtendScalars
          (finiteProjectiveModulesExtendScalarsOfCompIso (RingHom.op ψ) (RingHom.op ψ')
            (RingHom.op (ψ'.comp ψ)) (RingHom.ext fun _ ↦ rfl)).hom ≫
        (CatCommSq.vComp'
          ⟨finiteProjectiveModulesExtendScalarsCompIso _ _ _ _ (op_comp_op_eq_op_comp_op h.symm)⟩
          ⟨finiteProjectiveModulesExtendScalarsCompIso _ _ _ _
            (op_comp_op_eq_op_comp_op h'.symm)⟩).iso.hom := by
  refine NatTrans.ext (funext fun P ↦ ?_)
  rw [NatTrans.comp_app, NatTrans.comp_app, CatCommSq.vComp_iso_hom_app, Functor.whiskerRight_app,
    Functor.whiskerLeft_app]
  exact finiteProjectiveModulesExtendScalarsCompIso_paste _ _ _ _ P

variable (π₁ π₂) in
/-- **Extension of scalars of patching triples along the identity map of cospans** is naturally
isomorphic to the identity functor. The components are the canonical isomorphisms
`Pⱼ ⊗_{Aⱼ} Aⱼ ≅ Pⱼ`. -/
def patchingTriplesExtendScalarsIdIso :
    patchingTriplesExtendScalars ((RingHom.comp_id π₁).trans (RingHom.id_comp π₁).symm)
        ((RingHom.comp_id π₂).trans (RingHom.id_comp π₂).symm) ≅ 𝟭 (π₁.PatchingTriples π₂) :=
  CategoricalPullback.mapIsoOfIso (ψ := extendScalarsCospanTransform _ _) (ψ' := .id _ _)
    (CatCospanTransform.mkIso
      (finiteProjectiveModulesExtendScalarsIdIso _ (RingHom.ext fun _ ↦ rfl))
      (finiteProjectiveModulesExtendScalarsIdIso _ (RingHom.ext fun _ ↦ rfl))
      (finiteProjectiveModulesExtendScalarsIdIso _ (RingHom.ext fun _ ↦ rfl))
      (compIso_comp_whiskerRight_idIso π₁) (compIso_comp_whiskerRight_idIso π₂)) ≪≫
  CategoricalPullback.mapIdIso _ _

@[simp]
theorem patchingTriplesExtendScalarsIdIso_hom_app_fst (T : π₁.PatchingTriples π₂) :
    ((patchingTriplesExtendScalarsIdIso π₁ π₂).hom.app T).fst =
      (finiteProjectiveModulesExtendScalarsIdIso (RingHom.op (RingHom.id A₁))
        (RingHom.ext fun _ ↦ rfl)).hom.app T.fst :=
  -- By definition the component of the composite isomorphism is the composite of the components of
  -- `mapIsoOfIso` and `mapIdIso`, the latter an identity. The next three proofs are the same.
  (congr(_ ≫ $(CategoricalPullback.mapIdIso_hom_app_fst T)).trans (Category.comp_id _)).trans
    (CategoricalPullback.mapIsoOfIso_hom_app_fst _ T)

@[simp]
theorem patchingTriplesExtendScalarsIdIso_hom_app_snd (T : π₁.PatchingTriples π₂) :
    ((patchingTriplesExtendScalarsIdIso π₁ π₂).hom.app T).snd =
      (finiteProjectiveModulesExtendScalarsIdIso (RingHom.op (RingHom.id A₂))
        (RingHom.ext fun _ ↦ rfl)).hom.app T.snd :=
  (congr(_ ≫ $(CategoricalPullback.mapIdIso_hom_app_snd T)).trans (Category.comp_id _)).trans
    (CategoricalPullback.mapIsoOfIso_hom_app_snd _ T)

@[simp]
theorem patchingTriplesExtendScalarsIdIso_inv_app_fst (T : π₁.PatchingTriples π₂) :
    ((patchingTriplesExtendScalarsIdIso π₁ π₂).inv.app T).fst =
      (finiteProjectiveModulesExtendScalarsIdIso (RingHom.op (RingHom.id A₁))
        (RingHom.ext fun _ ↦ rfl)).inv.app T.fst :=
  (congr($(CategoricalPullback.mapIdIso_inv_app_fst T) ≫ _).trans (Category.id_comp _)).trans
    (CategoricalPullback.mapIsoOfIso_inv_app_fst _ T)

@[simp]
theorem patchingTriplesExtendScalarsIdIso_inv_app_snd (T : π₁.PatchingTriples π₂) :
    ((patchingTriplesExtendScalarsIdIso π₁ π₂).inv.app T).snd =
      (finiteProjectiveModulesExtendScalarsIdIso (RingHom.op (RingHom.id A₂))
        (RingHom.ext fun _ ↦ rfl)).inv.app T.snd :=
  (congr($(CategoricalPullback.mapIdIso_inv_app_snd T) ≫ _).trans (Category.id_comp _)).trans
    (CategoricalPullback.mapIsoOfIso_inv_app_snd _ T)

section Composite

variable {A₁'' A₂'' Q'' : Type u} [Ring A₁''] [Ring A₂''] [Ring Q''] {π₁'' : A₁'' →+* Q''}
  {π₂'' : A₂'' →+* Q''} {φ₁' : A₁' →+* A₁''} {φ₂' : A₂' →+* A₂''} {ψ' : Q' →+* Q''}
  (h₁' : π₁''.comp φ₁' = ψ'.comp π₁') (h₂' : π₂''.comp φ₂' = ψ'.comp π₂')

/-- **Extension of scalars of patching triples along a composite of maps of cospans** is naturally
isomorphic to extension along the first map and then along the second. The components are the
canonical isomorphisms `Pⱼ ⊗_{Aⱼ} Aⱼ'' ≅ (Pⱼ ⊗_{Aⱼ} Aⱼ') ⊗_{Aⱼ'} Aⱼ''`. -/
def patchingTriplesExtendScalarsOfCompIso :
    patchingTriplesExtendScalars (φ₁ := φ₁'.comp φ₁) (φ₂ := φ₂'.comp φ₂) (ψ := ψ'.comp ψ)
        (by rw [← RingHom.comp_assoc, h₁', RingHom.comp_assoc, h₁, RingHom.comp_assoc])
        (by rw [← RingHom.comp_assoc, h₂', RingHom.comp_assoc, h₂, RingHom.comp_assoc]) ≅
      patchingTriplesExtendScalars h₁ h₂ ⋙ patchingTriplesExtendScalars h₁' h₂' :=
  CategoricalPullback.mapIsoOfIso (ψ := extendScalarsCospanTransform _ _)
    (ψ' := (extendScalarsCospanTransform h₁ h₂).comp (extendScalarsCospanTransform h₁' h₂'))
    (CatCospanTransform.mkIso
      (finiteProjectiveModulesExtendScalarsOfCompIso _ _ _ (RingHom.ext fun _ ↦ rfl))
      (finiteProjectiveModulesExtendScalarsOfCompIso _ _ _ (RingHom.ext fun _ ↦ rfl))
      (finiteProjectiveModulesExtendScalarsOfCompIso _ _ _ (RingHom.ext fun _ ↦ rfl))
      (compIso_comp_whiskerRight_ofCompIso h₁ h₁')
      (compIso_comp_whiskerRight_ofCompIso h₂ h₂')) ≪≫
  CategoricalPullback.mapCompIso _ _

@[simp]
theorem patchingTriplesExtendScalarsOfCompIso_hom_app_fst (T : π₁.PatchingTriples π₂) :
    ((patchingTriplesExtendScalarsOfCompIso h₁ h₂ h₁' h₂').hom.app T).fst =
      (finiteProjectiveModulesExtendScalarsOfCompIso (RingHom.op φ₁) (RingHom.op φ₁')
        (RingHom.op (φ₁'.comp φ₁)) (RingHom.ext fun _ ↦ rfl)).hom.app T.fst :=
  -- By definition the component of the composite isomorphism is the composite of the components of
  -- `mapIsoOfIso` and `mapCompIso`, the latter an identity. The next three proofs are the same.
  (congr(_ ≫ $(CategoricalPullback.mapCompIso_hom_app_fst (extendScalarsCospanTransform h₁ h₂)
    (extendScalarsCospanTransform h₁' h₂') T)).trans (Category.comp_id _)).trans
    (CategoricalPullback.mapIsoOfIso_hom_app_fst _ T)

@[simp]
theorem patchingTriplesExtendScalarsOfCompIso_hom_app_snd (T : π₁.PatchingTriples π₂) :
    ((patchingTriplesExtendScalarsOfCompIso h₁ h₂ h₁' h₂').hom.app T).snd =
      (finiteProjectiveModulesExtendScalarsOfCompIso (RingHom.op φ₂) (RingHom.op φ₂')
        (RingHom.op (φ₂'.comp φ₂)) (RingHom.ext fun _ ↦ rfl)).hom.app T.snd :=
  (congr(_ ≫ $(CategoricalPullback.mapCompIso_hom_app_snd (extendScalarsCospanTransform h₁ h₂)
    (extendScalarsCospanTransform h₁' h₂') T)).trans (Category.comp_id _)).trans
    (CategoricalPullback.mapIsoOfIso_hom_app_snd _ T)

@[simp]
theorem patchingTriplesExtendScalarsOfCompIso_inv_app_fst (T : π₁.PatchingTriples π₂) :
    ((patchingTriplesExtendScalarsOfCompIso h₁ h₂ h₁' h₂').inv.app T).fst =
      (finiteProjectiveModulesExtendScalarsOfCompIso (RingHom.op φ₁) (RingHom.op φ₁')
        (RingHom.op (φ₁'.comp φ₁)) (RingHom.ext fun _ ↦ rfl)).inv.app T.fst :=
  (congr($(CategoricalPullback.mapCompIso_inv_app_fst _ _ T) ≫ _).trans (Category.id_comp _)).trans
    (CategoricalPullback.mapIsoOfIso_inv_app_fst _ T)

@[simp]
theorem patchingTriplesExtendScalarsOfCompIso_inv_app_snd (T : π₁.PatchingTriples π₂) :
    ((patchingTriplesExtendScalarsOfCompIso h₁ h₂ h₁' h₂').inv.app T).snd =
      (finiteProjectiveModulesExtendScalarsOfCompIso (RingHom.op φ₂) (RingHom.op φ₂')
        (RingHom.op (φ₂'.comp φ₂)) (RingHom.ext fun _ ↦ rfl)).inv.app T.snd :=
  (congr($(CategoricalPullback.mapCompIso_inv_app_snd _ _ T) ≫ _).trans (Category.id_comp _)).trans
    (CategoricalPullback.mapIsoOfIso_inv_app_snd _ T)

end Composite

/-- **The gluing isomorphism of an extended patching triple** is the extension of the gluing
isomorphism, read through `(P₁ ⊗ Q) ⊗ Q' ≅ (P₁ ⊗ A₁') ⊗ Q'` and
`(P₂ ⊗ Q) ⊗ Q' ≅ (P₂ ⊗ A₂') ⊗ Q'`. -/
theorem gluing_patchingTriplesExtendScalars_commSqEquiv (T : π₁.PatchingTriples π₂)
    (x : BalancedExtension (RingHom.op ψ) (BalancedExtension (RingHom.op π₁) T.fst.obj)) :
    ((patchingTriplesExtendScalars h₁ h₂).obj T).gluing
        (commSqEquiv (op_comp_op_eq_op_comp_op h₁.symm) T.fst.obj x) =
      commSqEquiv (op_comp_op_eq_op_comp_op h₂.symm) T.snd.obj
        (map (RingHom.op ψ) T.gluing.toLinearMap x) := by
  have key : (finiteProjectiveModulesExtendScalarsCompIso _ _ _ _
        (op_comp_op_eq_op_comp_op h₁.symm)).hom.app T.fst ≫
      ((patchingTriplesExtendScalars h₁ h₂).obj T).iso.hom =
        (RingHom.op ψ).finiteProjectiveModulesExtendScalars.map T.iso.hom ≫
          (finiteProjectiveModulesExtendScalarsCompIso _ _ _ _
            (op_comp_op_eq_op_comp_op h₂.symm)).hom.app T.snd :=
    (congrArg (_ ≫ Iso.hom ·) (patchingTriplesExtendScalars_obj_iso h₁ h₂ T)).trans
      (Iso.hom_inv_id_assoc ((finiteProjectiveModulesExtendScalarsCompIso _ _ _ _
        (op_comp_op_eq_op_comp_op h₁.symm)).app T.fst) _)
  -- On underlying modules the canonical isomorphisms are `commSqEquiv`.
  have e₁ := LinearMap.congr_fun
    (finiteProjectiveModulesExtendScalarsCompIso_hom_app_hom_eq_commSqEquiv _ _ _ _
      (op_comp_op_eq_op_comp_op h₁.symm) T.fst) x
  have e₂ := LinearMap.congr_fun
    (finiteProjectiveModulesExtendScalarsCompIso_hom_app_hom_eq_commSqEquiv _ _ _ _
      (op_comp_op_eq_op_comp_op h₂.symm) T.snd) (map (RingHom.op ψ) T.iso.hom.hom.hom x)
  -- Evaluate `key` at `x`. By definition a composite of morphisms applies them in turn, and
  -- `finiteProjectiveModulesExtendScalars` acts on them by `BalancedExtension.map`. The lemmas that
  -- say so do not rewrite the left-hand side of `key`, because the first component of the extended
  -- triple occurs there both as `((patchingTriplesExtendScalars h₁ h₂).obj T).fst` and as the
  -- extension of scalars of `T.fst`.
  exact (PatchingTriples.gluing_apply _ _).trans <|
    (congrArg ((patchingTriplesExtendScalars h₁ h₂).obj T).iso.hom.hom.hom e₁.symm).trans <|
      congr($(key).hom.hom x).trans <| e₂.trans
        congr(commSqEquiv _ _ (map _ $(LinearMap.ext T.gluing_apply) x)).symm

/-- **The patching functor commutes with extension of scalars.** For a map of cospans with induced
map `Φ : D →+* D'` of fibre products, the extension of the patching triple of a finitely generated
projective right `D`-module `P` is the patching triple of `P ⊗_D D'`. The components are the
canonical isomorphisms `(P ⊗_D Aⱼ) ⊗ Aⱼ' ≅ (P ⊗_D D') ⊗ Aⱼ'`. -/
def patchingFunctorCompExtendScalarsIso :
    patchingFunctor π₁ π₂ ⋙ patchingTriplesExtendScalars h₁ h₂ ≅
      (RingHom.op (π₁.pullbackMap π₂ π₁' π₂' φ₁ φ₂ ψ h₁ h₂)).finiteProjectiveModulesExtendScalars ⋙
        patchingFunctor π₁' π₂' :=
  CategoricalPullback.patchingFunctorCompMapIso _ _ _ _
    (finiteProjectiveModulesExtendScalarsCompIso _ _ _ _
      (op_comp_op_eq_op_comp_op (pullbackFst_comp_pullbackMap φ₁ φ₂ ψ h₁ h₂).symm))
    (finiteProjectiveModulesExtendScalarsCompIso _ _ _ _
      (op_comp_op_eq_op_comp_op (pullbackSnd_comp_pullbackMap φ₁ φ₂ ψ h₁ h₂).symm))
    -- By definition the squares of `extendScalarsCospanTransform h₁ h₂` are the isomorphisms
    -- `finiteProjectiveModulesExtendScalarsCompIso` of the squares `h₁` and `h₂`, and its base is
    -- extension of scalars along `ψ`. The `simps` lemmas that say so do not rewrite here, because
    -- the types of the squares contain the functors of the transformation.
    fun P ↦ (Iso.eq_inv_comp ((finiteProjectiveModulesExtendScalarsCompIso _ _ _ _
      (op_comp_op_eq_op_comp_op h₁.symm)).app _)).2
        (finiteProjectiveModulesExtendScalarsCompIso_cube _ _ _ _ _ _ P).symm

@[simp]
theorem patchingFunctorCompExtendScalarsIso_hom_app_fst
    (P : FiniteProjectiveRight (π₁.pullback π₂)) :
    ((patchingFunctorCompExtendScalarsIso h₁ h₂).hom.app P).fst =
      (finiteProjectiveModulesExtendScalarsCompIso _ _ _ _
        (op_comp_op_eq_op_comp_op (pullbackFst_comp_pullbackMap φ₁ φ₂ ψ h₁ h₂).symm)).hom.app P :=
  CategoricalPullback.patchingFunctorCompMapIso_hom_app_fst _ P

@[simp]
theorem patchingFunctorCompExtendScalarsIso_hom_app_snd
    (P : FiniteProjectiveRight (π₁.pullback π₂)) :
    ((patchingFunctorCompExtendScalarsIso h₁ h₂).hom.app P).snd =
      (finiteProjectiveModulesExtendScalarsCompIso _ _ _ _
        (op_comp_op_eq_op_comp_op (pullbackSnd_comp_pullbackMap φ₁ φ₂ ψ h₁ h₂).symm)).hom.app P :=
  CategoricalPullback.patchingFunctorCompMapIso_hom_app_snd _ P

@[simp]
theorem patchingFunctorCompExtendScalarsIso_inv_app_fst
    (P : FiniteProjectiveRight (π₁.pullback π₂)) :
    ((patchingFunctorCompExtendScalarsIso h₁ h₂).inv.app P).fst =
      (finiteProjectiveModulesExtendScalarsCompIso _ _ _ _
        (op_comp_op_eq_op_comp_op (pullbackFst_comp_pullbackMap φ₁ φ₂ ψ h₁ h₂).symm)).inv.app P :=
  CategoricalPullback.patchingFunctorCompMapIso_inv_app_fst _ P

@[simp]
theorem patchingFunctorCompExtendScalarsIso_inv_app_snd
    (P : FiniteProjectiveRight (π₁.pullback π₂)) :
    ((patchingFunctorCompExtendScalarsIso h₁ h₂).inv.app P).snd =
      (finiteProjectiveModulesExtendScalarsCompIso _ _ _ _
        (op_comp_op_eq_op_comp_op (pullbackSnd_comp_pullbackMap φ₁ φ₂ ψ h₁ h₂).symm)).inv.app P :=
  CategoricalPullback.patchingFunctorCompMapIso_inv_app_snd _ P

variable (hπ : Function.Surjective π₁ ∨ Function.Surjective π₂)
  (hπ' : Function.Surjective π₁' ∨ Function.Surjective π₂')

/-- **The patched module functor commutes with extension of scalars.** For a map of cospans, each
with a surjective leg, and the induced map `D →+* D'` of fibre products, the extension
`M(T) ⊗_D D'` of the patched module of a patching triple `T` is the patched module of the extended
triple. The isomorphism sends `(x, y) ⊗ 1` to `(x ⊗ 1, y ⊗ 1)`; it is the mate of
`RingHom.patchingFunctorCompExtendScalarsIso` under the two patching equivalences. -/
def patchedModuleFunctorCompExtendScalarsIso :
    patchedModuleFunctor π₁ π₂ hπ ⋙
        (RingHom.op
          (π₁.pullbackMap π₂ π₁' π₂' φ₁ φ₂ ψ h₁ h₂)).finiteProjectiveModulesExtendScalars ≅
      patchingTriplesExtendScalars h₁ h₂ ⋙ patchedModuleFunctor π₁' π₂' hπ' :=
  (CatCommSq.hInv (patchingEquivalence π₁ π₂ hπ) _ _ (patchingEquivalence π₁' π₂' hπ')
    ⟨patchingFunctorCompExtendScalarsIso h₁ h₂⟩).iso

/-- The components of `RingHom.patchedModuleFunctorCompExtendScalarsIso`, in terms of the unit and
the counit of the patching equivalences. -/
theorem patchedModuleFunctorCompExtendScalarsIso_hom_app (T : π₁.PatchingTriples π₂) :
    (patchedModuleFunctorCompExtendScalarsIso h₁ h₂ hπ hπ').hom.app T =
      (patchingUnitIso hπ' _).hom ≫ (patchedModuleFunctor π₁' π₂' hπ').map
        ((patchingFunctorCompExtendScalarsIso h₁ h₂).inv.app _ ≫
          (patchingTriplesExtendScalars h₁ h₂).map (patchingCounitIso hπ T).hom) :=
  -- By definition the isomorphism is that of `CatCommSq.hInv`, and the unit and counit of
  -- `patchingEquivalence` have the components `patchingUnitIso` and `patchingCounitIso`; see
  -- `patchingEquivalence_unitIso_hom_app` and `patchingEquivalence_counitIso_hom_app`.
  (CatCommSq.hInv_iso_hom_app (patchingEquivalence π₁ π₂ hπ) _ _ (patchingEquivalence π₁' π₂' hπ')
    ⟨patchingFunctorCompExtendScalarsIso h₁ h₂⟩ T).trans
      (congrArg (_ ≫ ·) ((patchedModuleFunctor π₁' π₂' hπ').map_comp _ _).symm)

/-- For a commuting square of rings, an element `p` of `P` and a linear map `c` out of the extension
of `P` along `f₁`, the inverse of `RingHom.finiteProjectiveModulesExtendScalarsCompIso` followed by
the extension of `c` sends `1 ⊗ (1 ⊗ p)` to `1 ⊗ c (1 ⊗ p)`. -/
private theorem map_compIso_inv_app_one_tmul_one_tmul {A B C D : Type u} [Ring A] [Ring B] [Ring C]
    [Ring D] {f₁ : A →+* B} {g₁ : B →+* D} {f₂ : A →+* C} {g₂ : C →+* D}
    (h : g₁.comp f₁ = g₂.comp f₂) (P : (finiteProjectiveModules A).FullSubcategory) {N : Type*}
    [AddCommGroup N] [Module B N] (c : BalancedExtension f₁ P.obj →ₗ[B] N) (p : P.obj) :
    map g₁ c (((finiteProjectiveModulesExtendScalarsCompIso f₁ g₁ f₂ g₂ h).inv.app P).hom.hom
        (tmul g₂ 1 (tmul f₂ 1 p))) = tmul g₁ 1 (c (tmul f₁ 1 p)) := by
  -- The `eqToHom`s of `finiteProjectiveModulesExtendScalarsCompIso_inv_app_hom_tmul` are identities
  -- by definition.
  have key : ((finiteProjectiveModulesExtendScalarsCompIso f₁ g₁ f₂ g₂ h).inv.app P).hom.hom
      (tmul g₂ 1 (tmul f₂ 1 p)) = tmul g₁ 1 (tmul f₁ 1 p) :=
    (finiteProjectiveModulesExtendScalarsCompIso_inv_app_hom_tmul f₁ g₁ f₂ g₂ h P 1 1 p).trans
      (by rw [map_one, mul_one])
  rw [key, map_tmul]

/-- The isomorphism `M(T) ⊗_D D' ≅ M(T')` sends `(x, y) ⊗ 1` to `(x ⊗ 1, y ⊗ 1)`: its first
component. Not `@[simp]`: `simp` first rewrites the types of the objects in the left-hand side. -/
theorem fst_patchedModuleFunctorCompExtendScalarsIso_hom_app_one_tmul (T : π₁.PatchingTriples π₂)
    (x : PatchedModule (op_pullback_comm_sq π₁ π₂) T.gluing.toLinearMap) :
    (((patchedModuleFunctorCompExtendScalarsIso h₁ h₂ hπ hπ').hom.app T).hom.hom
      (tmul (RingHom.op (π₁.pullbackMap π₂ π₁' π₂' φ₁ φ₂ ψ h₁ h₂)) 1 x)).fst =
        tmul (RingHom.op φ₁) 1 x.fst := by
  rw [patchedModuleFunctorCompExtendScalarsIso_hom_app]
  -- The unit sends `(x, y) ⊗ 1` to the pair with first component `((x, y) ⊗ 1) ⊗ 1`, which the
  -- canonical isomorphism sends to `((x, y) ⊗ 1) ⊗ 1` and the comparison map to `x ⊗ 1`.
  -- By definition the composite applies the unit and then a map `M(g)`, which acts by components.
  calc _ = _ := PatchedModule.fst_map _ _ _ _
    _ = _ := congrArg _ (fst_patchingUnitIso_hom hπ' _ _)
    _ = map (RingHom.op φ₁) (patchingCounitIso hπ T).hom.fst.hom.hom
          (((patchingFunctorCompExtendScalarsIso h₁ h₂).inv.app _).fst.hom.hom
            (tmul (RingHom.op (π₁'.pullbackFst π₂')) 1
              (tmul (RingHom.op (π₁.pullbackMap π₂ π₁' π₂' φ₁ φ₂ ψ h₁ h₂)) 1 x))) :=
      -- Extension of scalars of a composite applies the extended maps one after the other.
      (rfl)
    _ = tmul (RingHom.op φ₁) 1 (PatchedModule.compareFst _ T.gluing.toLinearMap
          (tmul (RingHom.op (π₁.pullbackFst π₂)) 1 x)) := by
      rw [patchingFunctorCompExtendScalarsIso_inv_app_fst, patchingCounitIso_hom_fst_hom_hom]
      exact map_compIso_inv_app_one_tmul_one_tmul _ ((patchedModuleFunctor π₁ π₂ hπ).obj T) _ x
    _ = _ := by simp

/-- The isomorphism `M(T) ⊗_D D' ≅ M(T')` sends `(x, y) ⊗ 1` to `(x ⊗ 1, y ⊗ 1)`: its second
component. Not `@[simp]`: `simp` first rewrites the types of the objects in the left-hand side. -/
theorem snd_patchedModuleFunctorCompExtendScalarsIso_hom_app_one_tmul (T : π₁.PatchingTriples π₂)
    (x : PatchedModule (op_pullback_comm_sq π₁ π₂) T.gluing.toLinearMap) :
    (((patchedModuleFunctorCompExtendScalarsIso h₁ h₂ hπ hπ').hom.app T).hom.hom
      (tmul (RingHom.op (π₁.pullbackMap π₂ π₁' π₂' φ₁ φ₂ ψ h₁ h₂)) 1 x)).snd =
        tmul (RingHom.op φ₂) 1 x.snd := by
  rw [patchedModuleFunctorCompExtendScalarsIso_hom_app]
  -- The unit sends `(x, y) ⊗ 1` to the pair with second component `((x, y) ⊗ 1) ⊗ 1`, which the
  -- canonical isomorphism sends to `((x, y) ⊗ 1) ⊗ 1` and the comparison map to `y ⊗ 1`.
  -- By definition the composite applies the unit and then a map `M(g)`, which acts by components.
  calc _ = _ := PatchedModule.snd_map _ _ _ _
    _ = _ := congrArg _ (snd_patchingUnitIso_hom hπ' _ _)
    _ = map (RingHom.op φ₂) (patchingCounitIso hπ T).hom.snd.hom.hom
          (((patchingFunctorCompExtendScalarsIso h₁ h₂).inv.app _).snd.hom.hom
            (tmul (RingHom.op (π₁'.pullbackSnd π₂')) 1
              (tmul (RingHom.op (π₁.pullbackMap π₂ π₁' π₂' φ₁ φ₂ ψ h₁ h₂)) 1 x))) :=
      -- Extension of scalars of a composite applies the extended maps one after the other.
      (rfl)
    _ = tmul (RingHom.op φ₂) 1 (PatchedModule.compareSnd _ T.gluing.toLinearMap
          (tmul (RingHom.op (π₁.pullbackSnd π₂)) 1 x)) := by
      rw [patchingFunctorCompExtendScalarsIso_inv_app_snd, patchingCounitIso_hom_snd_hom_hom]
      exact map_compIso_inv_app_one_tmul_one_tmul _ ((patchedModuleFunctor π₁ π₂ hπ).obj T) _ x
    _ = _ := by simp

end RingHom
