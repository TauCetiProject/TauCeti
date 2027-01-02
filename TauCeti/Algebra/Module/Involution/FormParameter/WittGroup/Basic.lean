/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Involution.FormParameter.HermitianForm.Lagrangian
public import TauCeti.Algebra.Module.Involution.WittGroup.Basic
import TauCeti.GroupTheory.Congruence.Quotient
import TauCeti.GroupTheory.Congruence.Submonoid

/-!
# The Witt group of a form parameter

Let `Λ` be a form parameter for a module with involution `J` on `M` over a ring `R`. A
**nonsingular `Λ`-hermitian form** is a `Λ`-hermitian form on a finitely generated projective module
`P` whose underlying pairing `P → Hom_R(P, M)` is bijective. Isometry classes of such forms are a
commutative monoid under orthogonal sum. A form is **metabolic** if it has a Lagrangian: a direct
summand which is its own orthogonal and on which the refinement vanishes. The **Witt group**
`TauCeti.ModuleWithInvolution.FormParameter.WittGroup` of `Λ` is the quotient of the monoid of
isometry classes by the submonoid of metabolic ones.

For the quadratic form parameter of a module over a commutative ring, with the identity involution,
this is the Witt group of quadratic maps with values in the module. For the symmetric form parameter
it is the symmetric Witt group
(`TauCeti.ModuleWithInvolution.FormParameter.WittGroup.symmetricEquiv`). Morphisms of form
parameters induce homomorphisms of Witt groups, so the quadratic Witt group maps to that of every
form parameter, and each of these maps to the symmetric Witt group.

## Main definitions

In the namespace `TauCeti.ModuleWithInvolution.FormParameter`:

* `NonsingularHermitianForm Λ`: nonsingular `Λ`-hermitian forms, with their orthogonal sums
  `NonsingularHermitianForm.orthogonalSum`, negatives, and the change of form parameter
  `NonsingularHermitianForm.map`.
* `NonsingularHermitianForm.IsIsometric`, `NonsingularHermitianForm.IsMetabolic`.
* `WittGroup Λ`: the Witt group, with the class `WittGroup.mk` of a form.
* `WittGroup.lift`: the homomorphism induced by an additive invariant which vanishes on metabolic
  forms.
* `WittGroup.map`: functoriality in the form parameter.
* `WittGroup.toSymmetricWittGroup`: the homomorphism which forgets the refinement.
* `WittGroup.symmetricEquiv`: for the symmetric form parameter it is an isomorphism.

## Main results

* `NonsingularHermitianForm.isMetabolic_orthogonalSum_neg_self`: the form `h ⊕ (-h)` is metabolic.
* `WittGroup.mk_eq_mk_iff`, `WittGroup.mk_eq_zero_iff`: criteria for equality and vanishing of
  classes.

## References

* B. Calmès, E. Dotto, Y. Harpaz, F. Hebestreit, M. Land, K. Moi, D. Nardin, T. Nikolaus and
  W. Steimle, *Hermitian K-theory for stable ∞-categories III: Grothendieck–Witt groups of
  rings*, arXiv:2009.07225v4, Remarks 1.2.4 and 1.3.17.
-/

public section

noncomputable section

universe u v

namespace TauCeti.ModuleWithInvolution.FormParameter

variable {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]
  {J : ModuleWithInvolution R M} {Q Q' Q'' : Type*} [AddCommGroup Q] [AddCommGroup Q']
  [AddCommGroup Q''] {Λ : J.FormParameter Q} {Λ' : J.FormParameter Q'} {Λ'' : J.FormParameter Q''}

variable (Λ) in
/-- A **nonsingular hermitian form** with values in a form parameter `Λ`: a hermitian form on a
finitely generated projective module whose underlying pairing is bijective. -/
@[ext]
structure NonsingularHermitianForm where
  /-- The underlying module. -/
  carrier : ModuleCat.{v} R
  /-- The underlying module is finitely generated. -/
  finite : Module.Finite R carrier
  /-- The underlying module is projective. -/
  projective : Module.Projective R carrier
  /-- The hermitian form. -/
  form : Λ.HermitianForm carrier
  /-- The form is nonsingular. -/
  bijective_pairing : Function.Bijective form.pairing

namespace NonsingularHermitianForm

attribute [instance] finite projective

variable (X X' Y Y' Z : Λ.NonsingularHermitianForm)

/-- The **zero** form, on the zero module. -/
instance : Zero Λ.NonsingularHermitianForm where
  zero :=
    { carrier := .of R PUnit
      finite := inferInstanceAs (Module.Finite R PUnit)
      projective := inferInstanceAs (Module.Projective R PUnit)
      form := 0
      bijective_pairing :=
        have : Subsingleton (J.FormDual PUnit) := .of_zeroHomClass
        ⟨Function.injective_of_subsingleton _, Function.surjective_to_subsingleton _⟩ }

/-- The underlying module of the zero form is the zero module. -/
@[simp]
theorem zero_carrier : (0 : Λ.NonsingularHermitianForm).carrier = .of R PUnit :=
  rfl

/-- The hermitian form of the zero form is zero. -/
@[simp]
theorem zero_form : (0 : Λ.NonsingularHermitianForm).form = 0 :=
  rfl

instance : Subsingleton (0 : Λ.NonsingularHermitianForm).carrier :=
  inferInstanceAs (Subsingleton PUnit)

/-- The **negative** `(P, -h)` of a form `(P, h)`. -/
instance : Neg Λ.NonsingularHermitianForm where
  neg X :=
    { X with
      form := -X.form
      bijective_pairing := by
        simpa [Function.comp_def, Pi.neg_def] using
          (LinearEquiv.neg R).bijective.comp X.bijective_pairing }

/-- Negation does not change the underlying module. -/
@[simp]
theorem neg_carrier : (-X).carrier = X.carrier :=
  rfl

/-- Negation negates the form. -/
@[simp]
theorem neg_form : (-X).form = -X.form :=
  rfl

instance : InvolutiveNeg Λ.NonsingularHermitianForm where
  neg_neg X := NonsingularHermitianForm.ext rfl <| heq_of_eq <| neg_neg X.form

/-- The **orthogonal sum** of two forms. -/
-- The body is exposed because the type of `form` depends on `carrier`. It is implicitly reducible
-- so that linear maps between products are recognised as maps between the underlying modules.
@[expose, implicit_reducible] def orthogonalSum : Λ.NonsingularHermitianForm where
  carrier := .of R (X.carrier × Y.carrier)
  finite := inferInstanceAs (Module.Finite R (X.carrier × Y.carrier))
  projective := inferInstanceAs (Module.Projective R (X.carrier × Y.carrier))
  form := X.form.prod Y.form
  bijective_pairing := HermitianForm.bijective_pairing_prod X.bijective_pairing Y.bijective_pairing

/-- The underlying module of an orthogonal sum is the product. -/
@[simp]
theorem orthogonalSum_carrier :
    (X.orthogonalSum Y).carrier = .of R (X.carrier × Y.carrier) :=
  rfl

/-- The form of an orthogonal sum is the orthogonal sum of the forms. -/
@[simp]
theorem orthogonalSum_form : (X.orthogonalSum Y).form = X.form.prod Y.form :=
  rfl

/-- The change of form parameter of a nonsingular form along a morphism. -/
-- The body is exposed because the type of `form` depends on `carrier`.
@[expose, implicit_reducible] def map (f : Λ.Hom Λ') : Λ'.NonsingularHermitianForm where
  carrier := X.carrier
  finite := X.finite
  projective := X.projective
  form := HermitianForm.map f X.form
  bijective_pairing := by simpa using X.bijective_pairing

/-- A change of form parameter does not change the underlying module. -/
@[simp]
theorem map_carrier (f : Λ.Hom Λ') : (X.map f).carrier = X.carrier :=
  rfl

/-- The form of a change of form parameter. -/
@[simp]
theorem map_form (f : Λ.Hom Λ') : (X.map f).form = HermitianForm.map f X.form :=
  rfl

/-- The change of form parameter of an orthogonal sum. -/
@[simp]
theorem map_orthogonalSum (f : Λ.Hom Λ') :
    (X.orthogonalSum Y).map f = (X.map f).orthogonalSum (Y.map f) :=
  NonsingularHermitianForm.ext rfl <| heq_of_eq <| HermitianForm.map_prod f X.form Y.form

/-- The change of form parameter of the zero form. -/
@[simp]
protected theorem map_zero (f : Λ.Hom Λ') : (0 : Λ.NonsingularHermitianForm).map f = 0 :=
  NonsingularHermitianForm.ext rfl <| heq_of_eq <| by
    rw [map_form, zero_form, map_zero (HermitianForm.map f), zero_form]

/-- The change of form parameter of the negative of a form. -/
@[simp]
protected theorem map_neg (f : Λ.Hom Λ') : (-X).map f = -X.map f :=
  NonsingularHermitianForm.ext rfl <| heq_of_eq <| map_neg (HermitianForm.map f) X.form

/-- The change of form parameter along the identity. -/
@[simp]
theorem map_id : X.map (Hom.id Λ) = X :=
  NonsingularHermitianForm.ext rfl <| heq_of_eq <| by simp

/-- The change of form parameter along a composite. -/
@[simp]
theorem map_map (g : Λ'.Hom Λ'') (f : Λ.Hom Λ') : (X.map f).map g = X.map (g.comp f) :=
  NonsingularHermitianForm.ext rfl <| heq_of_eq <| by simp

/-- The nonsingular symmetric form underlying a nonsingular hermitian form. -/
-- The body is exposed because the type of `form` depends on `carrier`.
@[expose, implicit_reducible] def toNonsingularSymmetricForm : J.NonsingularSymmetricForm where
  carrier := X.carrier
  finite := X.finite
  projective := X.projective
  form := LinearEquiv.ofBijective X.form.pairing X.bijective_pairing
  formTranspose_form := X.form.formTranspose_pairing

/-- Forgetting the refinement does not change the underlying module. -/
@[simp]
theorem toNonsingularSymmetricForm_carrier :
    X.toNonsingularSymmetricForm.carrier = X.carrier :=
  rfl

/-- The form of the underlying symmetric form is the pairing. -/
@[simp]
theorem toNonsingularSymmetricForm_form :
    X.toNonsingularSymmetricForm.form =
      LinearEquiv.ofBijective X.form.pairing X.bijective_pairing :=
  rfl

/-- The symmetric form underlying an orthogonal sum is the orthogonal sum of the underlying
symmetric forms. -/
@[simp]
theorem toNonsingularSymmetricForm_orthogonalSum :
    (X.orthogonalSum Y).toNonsingularSymmetricForm =
      X.toNonsingularSymmetricForm.orthogonalSum Y.toNonsingularSymmetricForm :=
  NonsingularSymmetricForm.ext rfl <| heq_of_eq <| by ext; simp

/-- The symmetric form underlying the zero form is the zero form. -/
@[simp]
theorem toNonsingularSymmetricForm_zero :
    (0 : Λ.NonsingularHermitianForm).toNonsingularSymmetricForm = 0 :=
  -- By definition, both zero forms have the underlying module `PUnit`.
  NonsingularSymmetricForm.ext rfl <| heq_of_eq <| LinearEquiv.ext fun _ ↦
    (0 : J.NonsingularSymmetricForm).form.symm.injective <| Subsingleton.elim _ _

/-- The symmetric form underlying the negative of a form is the negative of the underlying symmetric
form. -/
@[simp]
theorem toNonsingularSymmetricForm_neg :
    (-X).toNonsingularSymmetricForm = -X.toNonsingularSymmetricForm :=
  NonsingularSymmetricForm.ext rfl <| heq_of_eq <| by ext; simp

/-- A change of form parameter does not change the underlying symmetric form. -/
@[simp]
theorem toNonsingularSymmetricForm_map (f : Λ.Hom Λ') :
    (X.map f).toNonsingularSymmetricForm = X.toNonsingularSymmetricForm :=
  NonsingularSymmetricForm.ext rfl <| heq_of_eq <| by ext; simp

/-! ### Isometries -/

/-- Two forms are **isometric** if a linear isomorphism pulls one back to the other. -/
def IsIsometric : Prop :=
  ∃ g : X.carrier ≃ₗ[R] Y.carrier, HermitianForm.comap g.toLinearMap Y.form = X.form

variable {X X' Y Y' Z}

/-- The definition of isometric forms. -/
theorem isIsometric_iff : IsIsometric X Y ↔
    ∃ g : X.carrier ≃ₗ[R] Y.carrier, HermitianForm.comap g.toLinearMap Y.form = X.form :=
  Iff.rfl

/-- Isometry is reflexive. -/
@[refl]
theorem IsIsometric.refl (X : Λ.NonsingularHermitianForm) : IsIsometric X X :=
  ⟨.refl R _, by simp⟩

/-- Isometry is symmetric. -/
@[symm]
theorem IsIsometric.symm (h : IsIsometric X Y) : IsIsometric Y X := by
  obtain ⟨g, hg⟩ := h
  exact ⟨g.symm, by simp [← hg]⟩

/-- Isometry is transitive. -/
@[trans]
theorem IsIsometric.trans (h : IsIsometric X Y) (h' : IsIsometric Y Z) : IsIsometric X Z := by
  obtain ⟨g, hg⟩ := h
  obtain ⟨g', hg'⟩ := h'
  exact ⟨g.trans g', by rw [LinearEquiv.coe_trans, ← HermitianForm.comap_comap, hg', hg]⟩

/-- Two forms are isometric if and only if their negatives are. -/
@[simp]
theorem isIsometric_neg_iff : IsIsometric (-X) (-Y) ↔ IsIsometric X Y :=
  exists_congr fun g ↦ by
    rw [neg_form, neg_form, map_neg (HermitianForm.comap g.toLinearMap) Y.form, neg_inj]

/-- Orthogonal sums preserve isometry. -/
theorem IsIsometric.orthogonalSum (h : IsIsometric X X') (h' : IsIsometric Y Y') :
    IsIsometric (X.orthogonalSum Y) (X'.orthogonalSum Y') := by
  obtain ⟨g, hg⟩ := h
  obtain ⟨g', hg'⟩ := h'
  exact ⟨g.prodCongr g', by rw [orthogonalSum_form, orthogonalSum_form, ← hg, ← hg']; ext <;> simp⟩

/-- Orthogonal sums are commutative up to isometry. -/
theorem isIsometric_orthogonalSum_comm (X Y : Λ.NonsingularHermitianForm) :
    IsIsometric (X.orthogonalSum Y) (Y.orthogonalSum X) :=
  ⟨LinearEquiv.prodComm R _ _, by
    rw [orthogonalSum_form, orthogonalSum_form]; ext <;> simp [add_comm]⟩

/-- Orthogonal sums are associative up to isometry. -/
theorem isIsometric_orthogonalSum_assoc (X Y Z : Λ.NonsingularHermitianForm) :
    IsIsometric ((X.orthogonalSum Y).orthogonalSum Z) (X.orthogonalSum (Y.orthogonalSum Z)) :=
  ⟨LinearEquiv.prodAssoc R _ _ _, by
    simp only [orthogonalSum_form]; ext <;> simp [add_assoc]⟩

/-- The zero form is a left unit for orthogonal sums up to isometry. -/
theorem isIsometric_zero_orthogonalSum (X : Λ.NonsingularHermitianForm) :
    IsIsometric (orthogonalSum 0 X) X := by
  let := uniqueOfSubsingleton (0 : (0 : Λ.NonsingularHermitianForm).carrier)
  refine ⟨LinearEquiv.uniqueProd, HermitianForm.ext ?_ fun x ↦ ?_⟩
  · refine LinearMap.ext fun x ↦ FormDual.ext fun y ↦ ?_
    simp [Subsingleton.elim x.1 0]
  · simp [Subsingleton.elim x.1 0]

/-- A change of form parameter preserves isometry. -/
theorem IsIsometric.map (h : IsIsometric X Y) (f : Λ.Hom Λ') : IsIsometric (X.map f) (Y.map f) := by
  obtain ⟨g, hg⟩ := h
  exact ⟨g, by rw [map_form, map_form, HermitianForm.comap_map_comm, hg]⟩

/-! ### Metabolic forms -/

variable (X) in
/-- A form is **metabolic** if it has a Lagrangian. -/
def IsMetabolic : Prop :=
  ∃ N : Submodule R X.carrier, X.form.IsLagrangian N

/-- The definition of metabolic forms. -/
theorem isMetabolic_iff :
    IsMetabolic X ↔ ∃ N : Submodule R X.carrier, X.form.IsLagrangian N :=
  Iff.rfl

/-- Forms isometric to a metabolic form are metabolic. -/
theorem IsMetabolic.of_isIsometric (h : IsMetabolic X) (e : IsIsometric X Y) : IsMetabolic Y := by
  obtain ⟨N, hN⟩ := h
  obtain ⟨g, hg⟩ := e
  exact ⟨_, .map_linearEquiv (hg ▸ hN)⟩

/-- The zero form is metabolic. -/
@[simp]
theorem isMetabolic_zero : IsMetabolic (0 : Λ.NonsingularHermitianForm) :=
  ⟨⊥, HermitianForm.isLagrangian_of_subsingleton _ _⟩

/-- An orthogonal sum of metabolic forms is metabolic. -/
theorem IsMetabolic.orthogonalSum (h : IsMetabolic X) (h' : IsMetabolic Y) :
    IsMetabolic (X.orthogonalSum Y) := by
  obtain ⟨N, hN⟩ := h
  obtain ⟨N', hN'⟩ := h'
  exact ⟨N.prod N', hN.prod hN'⟩

/-- A form is metabolic if and only if its negative is. -/
@[simp]
theorem isMetabolic_neg_iff : IsMetabolic (-X) ↔ IsMetabolic X :=
  exists_congr fun _ ↦ HermitianForm.isLagrangian_neg_iff

/-- The form `h ⊕ (-h)` is metabolic. -/
@[simp]
theorem isMetabolic_orthogonalSum_neg_self (X : Λ.NonsingularHermitianForm) :
    IsMetabolic (X.orthogonalSum (-X)) :=
  ⟨_, HermitianForm.isLagrangian_range_prod_id_id X.bijective_pairing.injective⟩

/-- A change of form parameter preserves metabolic forms. -/
theorem IsMetabolic.map (h : IsMetabolic X) (f : Λ.Hom Λ') : IsMetabolic (X.map f) := by
  obtain ⟨N, hN⟩ := h
  exact ⟨N, hN.map f⟩

/-- The symmetric form underlying a metabolic form is metabolic. -/
theorem IsMetabolic.toNonsingularSymmetricForm (h : IsMetabolic X) :
    X.toNonsingularSymmetricForm.IsMetabolic := by
  obtain ⟨N, hN⟩ := h
  exact NonsingularSymmetricForm.isMetabolic_iff.2 ⟨N, hN.pairing⟩

/-! ### Forms determined by their pairing -/

/-- If the restriction of the form parameter is injective, as for symmetric and even forms, then
hermitian forms are isometric if and only if the underlying symmetric forms are. -/
theorem isIsometric_toNonsingularSymmetricForm_iff (hΛ : Function.Injective Λ.restriction) :
    X.toNonsingularSymmetricForm.IsIsometric Y.toNonsingularSymmetricForm ↔ X.IsIsometric Y := by
  rw [NonsingularSymmetricForm.isIsometric_iff, isIsometric_iff]
  refine exists_congr fun g ↦ ?_
  rw [← (HermitianForm.pairing_injective hΛ).eq_iff]
  simp [DFunLike.ext_iff]

/-- If the restriction of the form parameter is injective, as for symmetric and even forms, then a
hermitian form is metabolic if and only if the underlying symmetric form is. -/
theorem isMetabolic_toNonsingularSymmetricForm_iff (hΛ : Function.Injective Λ.restriction) :
    X.toNonsingularSymmetricForm.IsMetabolic ↔ X.IsMetabolic :=
  NonsingularSymmetricForm.isMetabolic_iff.trans <|
    exists_congr fun _ ↦ (HermitianForm.isLagrangian_iff_of_injective hΛ).symm

/-- The hermitian form of a symmetric form, for the symmetric form parameter. -/
-- The body is exposed because the type of `form` depends on `carrier`.
@[expose, implicit_reducible] def ofNonsingularSymmetricForm (X : J.NonsingularSymmetricForm) :
    (symmetric J).NonsingularHermitianForm where
  carrier := X.carrier
  finite := X.finite
  projective := X.projective
  form := HermitianForm.symmetricEquiv.symm
    ⟨X.form.toLinearMap, J.mem_symmetricPairings.2 X.formTranspose_form⟩
  bijective_pairing := by simpa using X.form.bijective

/-- The underlying module of the hermitian form of a symmetric form. -/
@[simp]
theorem ofNonsingularSymmetricForm_carrier (X : J.NonsingularSymmetricForm) :
    (ofNonsingularSymmetricForm X).carrier = X.carrier :=
  rfl

/-- The pairing of the hermitian form of a symmetric form is the symmetric form. -/
@[simp]
theorem pairing_ofNonsingularSymmetricForm (X : J.NonsingularSymmetricForm) :
    (ofNonsingularSymmetricForm X).form.pairing = X.form.toLinearMap :=
  HermitianForm.pairing_symmetricEquiv_symm _

/-- The symmetric form underlying the hermitian form of `X` is `X`. -/
@[simp]
theorem toNonsingularSymmetricForm_ofNonsingularSymmetricForm (X : J.NonsingularSymmetricForm) :
    (ofNonsingularSymmetricForm X).toNonsingularSymmetricForm = X :=
  NonsingularSymmetricForm.ext rfl <| heq_of_eq <| LinearEquiv.toLinearMap_injective <|
    pairing_ofNonsingularSymmetricForm X

/-- Every form for the symmetric form parameter is the hermitian form of its underlying symmetric
form. -/
@[simp]
theorem ofNonsingularSymmetricForm_toNonsingularSymmetricForm
    (X : (symmetric J).NonsingularHermitianForm) :
    ofNonsingularSymmetricForm X.toNonsingularSymmetricForm = X :=
  NonsingularHermitianForm.ext rfl <| heq_of_eq <| HermitianForm.pairing_injective (by simp) <|
    pairing_ofNonsingularSymmetricForm _

/-- The hermitian form of an orthogonal sum of symmetric forms is the orthogonal sum of their
hermitian forms. -/
@[simp]
theorem ofNonsingularSymmetricForm_orthogonalSum (X Y : J.NonsingularSymmetricForm) :
    ofNonsingularSymmetricForm (X.orthogonalSum Y) =
      (ofNonsingularSymmetricForm X).orthogonalSum (ofNonsingularSymmetricForm Y) := by
  rw [← ofNonsingularSymmetricForm_toNonsingularSymmetricForm (orthogonalSum _ _)]
  simp only [toNonsingularSymmetricForm_orthogonalSum,
    toNonsingularSymmetricForm_ofNonsingularSymmetricForm]

/-- The hermitian form of the zero symmetric form is the zero form. -/
@[simp]
theorem ofNonsingularSymmetricForm_zero :
    ofNonsingularSymmetricForm (0 : J.NonsingularSymmetricForm) = 0 := by
  rw [← toNonsingularSymmetricForm_zero (Λ := symmetric J),
    ofNonsingularSymmetricForm_toNonsingularSymmetricForm]

/-- The hermitian form of the negative of a symmetric form is the negative of its hermitian form. -/
@[simp]
theorem ofNonsingularSymmetricForm_neg (X : J.NonsingularSymmetricForm) :
    ofNonsingularSymmetricForm (-X) = -ofNonsingularSymmetricForm X := by
  rw [← ofNonsingularSymmetricForm_toNonsingularSymmetricForm (-ofNonsingularSymmetricForm X),
    toNonsingularSymmetricForm_neg, toNonsingularSymmetricForm_ofNonsingularSymmetricForm]

/-- The hermitian forms of two symmetric forms are isometric if and only if the symmetric forms
are. -/
@[simp]
theorem isIsometric_ofNonsingularSymmetricForm_iff {X Y : J.NonsingularSymmetricForm} :
    (ofNonsingularSymmetricForm X).IsIsometric (ofNonsingularSymmetricForm Y) ↔
      X.IsIsometric Y := by
  simp [← isIsometric_toNonsingularSymmetricForm_iff]

/-- The hermitian form of a symmetric form is metabolic if and only if the symmetric form is. -/
@[simp]
theorem isMetabolic_ofNonsingularSymmetricForm_iff {X : J.NonsingularSymmetricForm} :
    (ofNonsingularSymmetricForm X).IsMetabolic ↔ X.IsMetabolic := by
  simp [← isMetabolic_toNonsingularSymmetricForm_iff]

/-! ### Isometry classes -/

/-- The setoid of forms up to isometry. -/
instance isometrySetoid : Setoid Λ.NonsingularHermitianForm where
  r := IsIsometric
  iseqv := ⟨.refl, .symm, .trans⟩

variable (Λ) in
/-- The commutative monoid of **isometry classes** of nonsingular hermitian forms with values in
`Λ`, under orthogonal sum. -/
abbrev IsometryClass : Type _ :=
  Quotient (isometrySetoid (Λ := Λ))

namespace IsometryClass

/-- Two forms have the same isometry class if and only if they are isometric. -/
theorem mk_eq_mk_iff : (⟦X⟧ : IsometryClass Λ) = ⟦Y⟧ ↔ IsIsometric X Y :=
  Quotient.eq

/-- Isometry classes form a commutative monoid under orthogonal sum. -/
@[no_expose] instance : AddCommMonoid (IsometryClass Λ) :=
  Quotient.addCommMonoidOfRel 0 orthogonalSum IsIsometric.orthogonalSum
    isIsometric_orthogonalSum_comm isIsometric_orthogonalSum_assoc isIsometric_zero_orthogonalSum

/-- The isometry class of the zero form is zero. -/
@[simp]
theorem mk_zero : (⟦0⟧ : IsometryClass Λ) = 0 :=
  (rfl)

/-- The isometry class of an orthogonal sum is the sum of the isometry classes. -/
@[simp]
theorem mk_orthogonalSum (X Y : Λ.NonsingularHermitianForm) :
    (⟦X.orthogonalSum Y⟧ : IsometryClass Λ) = ⟦X⟧ + ⟦Y⟧ :=
  (rfl)

variable (Λ) in
/-- The submonoid of isometry classes of **metabolic** forms. -/
def metabolic : AddSubmonoid (IsometryClass Λ) where
  carrier := {x | ∃ X : Λ.NonsingularHermitianForm, IsMetabolic X ∧ ⟦X⟧ = x}
  zero_mem' := ⟨0, isMetabolic_zero, mk_zero⟩
  add_mem' := by
    rintro _ _ ⟨X, hX, rfl⟩ ⟨Y, hY, rfl⟩
    exact ⟨X.orthogonalSum Y, hX.orthogonalSum hY, mk_orthogonalSum X Y⟩

/-- An isometry class lies in `metabolic` if and only if it is the class of a metabolic form. -/
theorem mem_metabolic_iff {x : IsometryClass Λ} :
    x ∈ metabolic Λ ↔ ∃ X : Λ.NonsingularHermitianForm, IsMetabolic X ∧ ⟦X⟧ = x :=
  Iff.rfl

/-- The class of a form lies in `metabolic` if and only if the form is metabolic. -/
@[simp]
theorem mk_mem_metabolic_iff : (⟦X⟧ : IsometryClass Λ) ∈ metabolic Λ ↔ IsMetabolic X :=
  ⟨fun ⟨_, hY, h⟩ ↦ hY.of_isIsometric (mk_eq_mk_iff.1 h), fun h ↦ ⟨X, h, rfl⟩⟩

end IsometryClass

end NonsingularHermitianForm

open NonsingularHermitianForm

/-! ### The Witt group -/

variable (Λ) in
/-- The **Witt group** of a form parameter `Λ`: the quotient of the commutative monoid of isometry
classes of nonsingular `Λ`-hermitian forms on finitely generated projective modules by the submonoid
of metabolic forms. -/
def WittGroup : Type _ :=
  (IsometryClass.metabolic Λ).quotientAddCon.Quotient

namespace WittGroup

variable {X Y : Λ.NonsingularHermitianForm}

/-- The group structure is induced by the orthogonal sum of forms. Negatives exist because
`h ⊕ (-h)` is metabolic. They are computed by
`TauCeti.ModuleWithInvolution.FormParameter.WittGroup.mk_neg`. -/
@[no_expose] instance : AddCommGroup Λ.WittGroup :=
  AddSubmonoid.quotientAddConAddCommGroup <| Quotient.ind fun X ↦
    ⟨⟦-X⟧, by simp [← IsometryClass.mk_orthogonalSum]⟩

/-- The quotient map from isometry classes to the Witt group. By definition, the group and its
addition are those of the quotient by the congruence defined by `metabolic`. -/
private def ofIsometryClass : IsometryClass Λ →+ Λ.WittGroup :=
  (IsometryClass.metabolic Λ).quotientAddCon.mk'

/-- The class of a form in the Witt group. -/
def mk (X : Λ.NonsingularHermitianForm) : Λ.WittGroup :=
  ofIsometryClass ⟦X⟧

/-- The quotient map takes the isometry class of `X` to the class of `X`, by definition. -/
private lemma ofIsometryClass_mk (X : Λ.NonsingularHermitianForm) : ofIsometryClass ⟦X⟧ = mk X :=
  rfl

/-- Every element of the Witt group is the class of a form. -/
theorem mk_surjective : Function.Surjective (mk : Λ.NonsingularHermitianForm → _) :=
  -- By definition, `mk` is the composite of the two quotient maps.
  AddCon.mk'_surjective.comp Quotient.mk_surjective

/-- Two forms have the same class in the Witt group if and only if they become isometric after
adding metabolic forms. -/
theorem mk_eq_mk_iff : mk X = mk Y ↔ ∃ A B : Λ.NonsingularHermitianForm,
    IsMetabolic A ∧ IsMetabolic B ∧ IsIsometric (X.orthogonalSum A) (Y.orthogonalSum B) := by
  -- By definition, `mk X` is the class of `⟦X⟧` in the quotient by `quotientAddCon`.
  refine (AddCon.eq _).trans (AddSubmonoid.quotientAddCon_rel_iff.trans ?_)
  simp only [IsometryClass.mem_metabolic_iff, ← IsometryClass.mk_eq_mk_iff,
    IsometryClass.mk_orthogonalSum]
  constructor
  · rintro ⟨_, ⟨A, hA, rfl⟩, _, ⟨B, hB, rfl⟩, h⟩
    exact ⟨A, B, hA, hB, h⟩
  · rintro ⟨A, B, hA, hB, h⟩
    exact ⟨_, ⟨A, hA, rfl⟩, _, ⟨B, hB, rfl⟩, h⟩

/-- Isometric forms have the same class in the Witt group. -/
theorem mk_eq_mk_of_isIsometric (h : IsIsometric X Y) : mk X = mk Y := by
  rw [← ofIsometryClass_mk, ← ofIsometryClass_mk, IsometryClass.mk_eq_mk_iff.2 h]

/-- The class of an orthogonal sum is the sum of the classes. -/
@[simp]
theorem mk_orthogonalSum (X Y : Λ.NonsingularHermitianForm) :
    mk (X.orthogonalSum Y) = mk X + mk Y := by
  simp only [← ofIsometryClass_mk, IsometryClass.mk_orthogonalSum, map_add]

/-- The class of the zero form is zero. -/
@[simp]
theorem mk_zero : mk (0 : Λ.NonsingularHermitianForm) = 0 := by
  rw [← ofIsometryClass_mk, IsometryClass.mk_zero, map_zero]

/-- The class of a form in the Witt group vanishes if and only if the form becomes metabolic after
adding a metabolic form. -/
theorem mk_eq_zero_iff : mk X = 0 ↔
    ∃ A : Λ.NonsingularHermitianForm, IsMetabolic A ∧ IsMetabolic (X.orthogonalSum A) := by
  rw [← mk_zero, mk_eq_mk_iff]
  constructor
  · rintro ⟨A, B, hA, hB, h⟩
    exact ⟨A, hA, hB.of_isIsometric ((isIsometric_zero_orthogonalSum B).symm.trans h.symm)⟩
  · rintro ⟨A, hA, h⟩
    exact ⟨A, _, hA, h, (isIsometric_zero_orthogonalSum _).symm⟩

/-- The class of a metabolic form is zero. -/
theorem mk_eq_zero_of_isMetabolic (h : IsMetabolic X) : mk X = 0 :=
  mk_eq_zero_iff.2 ⟨0, isMetabolic_zero, h.orthogonalSum isMetabolic_zero⟩

/-- The class of the negative of a form is the negative of its class. -/
@[simp]
theorem mk_neg (X : Λ.NonsingularHermitianForm) : mk (-X) = -mk X :=
  eq_neg_of_add_eq_zero_right <| by
    rw [← mk_orthogonalSum, mk_eq_zero_of_isMetabolic (isMetabolic_orthogonalSum_neg_self X)]

section Lift

variable {A : Type*} [AddCommMonoid A]

private lemma eq_of_isIsometric (f : Λ.NonsingularHermitianForm → A)
    (hf : ∀ X Y, f (X.orthogonalSum Y) = f X + f Y) (hf₀ : ∀ X, IsMetabolic X → f X = 0)
    (h : IsIsometric X Y) : f X = f Y := by
  have hX : f X + f (-Y) = 0 := by
    rw [← hf]
    exact hf₀ _ <|
      (isMetabolic_orthogonalSum_neg_self Y).of_isIsometric (h.symm.orthogonalSum (.refl _))
  have hY : f (-Y) + f Y = 0 := by
    rw [add_comm, ← hf, hf₀ _ (isMetabolic_orthogonalSum_neg_self Y)]
  exact left_neg_eq_right_neg hX hY

/-- **The universal property of the Witt group.** An invariant of nonsingular hermitian forms with
values in a commutative monoid that is additive under orthogonal sums and vanishes on metabolic
forms factors through the Witt group. Its invariance under isometry need not be assumed. -/
def lift (f : Λ.NonsingularHermitianForm → A) (hf : ∀ X Y, f (X.orthogonalSum Y) = f X + f Y)
    (hf₀ : ∀ X, IsMetabolic X → f X = 0) : Λ.WittGroup →+ A :=
  (IsometryClass.metabolic Λ).quotientAddCon.lift
    (Quotient.liftAddMonoidHom IsometryClass.mk_zero IsometryClass.mk_orthogonalSum f
      (fun _ _ ↦ eq_of_isIsometric f hf hf₀) (hf₀ 0 isMetabolic_zero) hf) <|
    AddSubmonoid.quotientAddCon_le_ker_iff.2 fun x hx ↦ by
      obtain ⟨X, hX, rfl⟩ := IsometryClass.mem_metabolic_iff.1 hx
      rw [AddMonoidHom.mem_mker, Quotient.liftAddMonoidHom_mk, hf₀ X hX]

/-- The homomorphism induced by an additive invariant `f` takes the class of `X` to `f X`. -/
@[simp]
theorem lift_mk (f : Λ.NonsingularHermitianForm → A)
    (hf : ∀ X Y, f (X.orthogonalSum Y) = f X + f Y) (hf₀ : ∀ X, IsMetabolic X → f X = 0)
    (X : Λ.NonsingularHermitianForm) : lift f hf hf₀ (mk X) = f X :=
  -- By definition, `mk X` is the class of `⟦X⟧` in the quotient by `quotientAddCon`.
  (AddCon.lift_mk' _ _).trans (Quotient.liftAddMonoidHom_mk _ _ f _ _ hf X)

/-- Homomorphisms out of the Witt group agree if they agree on classes of forms. -/
@[ext]
theorem hom_ext {f g : Λ.WittGroup →+ A} (h : ∀ X, f (mk X) = g (mk X)) : f = g :=
  AddMonoidHom.ext (mk_surjective.forall.2 h)

end Lift

/-! ### Functoriality in the form parameter -/

/-- The homomorphism of Witt groups induced by a morphism of form parameters. -/
def map (f : Λ.Hom Λ') : Λ.WittGroup →+ Λ'.WittGroup :=
  lift (fun X ↦ mk (X.map f))
    (fun X Y ↦ by rw [map_orthogonalSum, mk_orthogonalSum])
    fun _ h ↦ mk_eq_zero_of_isMetabolic (h.map f)

/-- The homomorphism induced by a morphism of form parameters, on classes of forms. -/
@[simp]
theorem map_mk (f : Λ.Hom Λ') (X : Λ.NonsingularHermitianForm) : map f (mk X) = mk (X.map f) :=
  lift_mk ..

/-- The identity induces the identity. -/
@[simp]
theorem map_id : map (Hom.id Λ) = AddMonoidHom.id _ := by
  ext X
  simp

/-- The homomorphism induced by a composite is the composite. -/
theorem map_comp (g : Λ'.Hom Λ'') (f : Λ.Hom Λ') : map (g.comp f) = (map g).comp (map f) := by
  ext X
  simp

/-- The homomorphism induced by a composite, on elements. -/
@[simp]
theorem map_map (g : Λ'.Hom Λ'') (f : Λ.Hom Λ') (x : Λ.WittGroup) :
    map g (map f x) = map (g.comp f) x := by
  rw [map_comp, AddMonoidHom.comp_apply]

/-! ### Comparison with the symmetric Witt group -/

variable (Λ) in
/-- The homomorphism to the symmetric Witt group which forgets the refinement of a form. -/
def toSymmetricWittGroup : Λ.WittGroup →+ J.SymmetricWittGroup :=
  lift (fun X ↦ .mk X.toNonsingularSymmetricForm)
    (fun X Y ↦ by
      rw [toNonsingularSymmetricForm_orthogonalSum, SymmetricWittGroup.mk_orthogonalSum])
    fun _ h ↦ SymmetricWittGroup.mk_eq_zero_of_isMetabolic h.toNonsingularSymmetricForm

/-- The homomorphism to the symmetric Witt group, on classes of forms. -/
@[simp]
theorem toSymmetricWittGroup_mk (X : Λ.NonsingularHermitianForm) :
    toSymmetricWittGroup Λ (mk X) = .mk X.toNonsingularSymmetricForm :=
  lift_mk ..

/-- Forgetting the refinement is compatible with changes of form parameter. -/
@[simp]
theorem toSymmetricWittGroup_comp_map (f : Λ.Hom Λ') :
    (toSymmetricWittGroup Λ').comp (map f) = toSymmetricWittGroup Λ := by
  ext X
  simp

/-- Forgetting the refinement is compatible with changes of form parameter, on elements. -/
@[simp]
theorem toSymmetricWittGroup_map (f : Λ.Hom Λ') (x : Λ.WittGroup) :
    toSymmetricWittGroup Λ' (map f x) = toSymmetricWittGroup Λ x :=
  DFunLike.congr_fun (toSymmetricWittGroup_comp_map f) x

variable (J) in
/-- The **Witt group of the symmetric form parameter** is the symmetric Witt group. -/
def symmetricEquiv : (symmetric J).WittGroup ≃+ J.SymmetricWittGroup :=
  (toSymmetricWittGroup (symmetric J)).toAddEquiv
    (SymmetricWittGroup.lift (fun X ↦ mk (ofNonsingularSymmetricForm X))
      (fun X Y ↦ by rw [ofNonsingularSymmetricForm_orthogonalSum, mk_orthogonalSum])
      fun _ h ↦ mk_eq_zero_of_isMetabolic <| isMetabolic_ofNonsingularSymmetricForm_iff.2 h)
    (by ext; simp)
    (by ext; simp)

/-- The homomorphism underlying the comparison is the one which forgets the refinement. -/
@[simp]
theorem coe_symmetricEquiv :
    (symmetricEquiv J : (symmetric J).WittGroup →+ J.SymmetricWittGroup) =
      toSymmetricWittGroup (symmetric J) :=
  (rfl)

/-- The comparison with the symmetric Witt group forgets the refinement. -/
@[simp]
theorem symmetricEquiv_mk (X : (symmetric J).NonsingularHermitianForm) :
    symmetricEquiv J (mk X) = .mk X.toNonsingularSymmetricForm :=
  toSymmetricWittGroup_mk X

/-- The inverse of the comparison, on classes of symmetric forms. -/
@[simp]
theorem symmetricEquiv_symm_mk (X : J.NonsingularSymmetricForm) :
    (symmetricEquiv J).symm (.mk X) = mk (ofNonsingularSymmetricForm X) := by
  simp [AddEquiv.symm_apply_eq]

end WittGroup

end TauCeti.ModuleWithInvolution.FormParameter
