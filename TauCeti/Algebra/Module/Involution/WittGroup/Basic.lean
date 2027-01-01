/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.RingTheory.Finiteness.Prod
public import TauCeti.Algebra.Module.Involution.Lagrangian
import TauCeti.GroupTheory.Congruence.Quotient
import TauCeti.GroupTheory.Congruence.Submonoid

/-!
# The symmetric Witt group of a module with involution

Let `J` be a module with involution on `M` over a ring `R`, and write `D P = Hom_R(P, M)` for the
coefficient dual of a left module. A **nonsingular symmetric form** with coefficients in `J` is a
finitely generated projective module `P` with an isomorphism `b : P ≃ DP` equal to its transpose.
Isometry classes of such forms are a commutative monoid under orthogonal sum. A form is
**metabolic** if it has a Lagrangian, and the **symmetric Witt group**
`TauCeti.ModuleWithInvolution.SymmetricWittGroup` is the quotient of the monoid of isometry classes
by the submonoid of metabolic ones. Two forms have the same class in it if and only if they become
isometric after adding metabolic forms to each.

The quotient is a group, because the diagonal is a Lagrangian of `b ⊕ (-b)`: the class of `-b` is
the negative of that of `b`. It is universal among additive invariants of forms which vanish on
metabolic forms (`TauCeti.ModuleWithInvolution.SymmetricWittGroup.lift`). Invariance under isometry
need not be assumed: if `b` and `b'` are isometric, then `b ⊕ (-b')` and `b' ⊕ (-b')` are both
metabolic.

For the identity involution on a field `k` of characteristic different from two, this is the Witt
group of quadratic forms over `k`. In characteristic two metabolic forms need not be hyperbolic, and
the quotient is by the metabolic ones.

The definitions make sense for every `J`. In general `DP` is not finitely generated or projective,
so finitely generated projective modules are not a category with duality `D`, and the forms here are
not the symmetric spaces `TauCeti.SymmetricSpace` of such a category.

## Main definitions

* `TauCeti.ModuleWithInvolution.NonsingularSymmetricForm`: nonsingular symmetric forms on finitely
  generated projective modules, with their zero object, negatives and orthogonal sums.
* `TauCeti.ModuleWithInvolution.NonsingularSymmetricForm.IsMetabolic`: forms with a Lagrangian.
* `TauCeti.ModuleWithInvolution.NonsingularSymmetricForm.IsometryClass`: the commutative monoid of
  isometry classes of forms.
* `TauCeti.ModuleWithInvolution.SymmetricWittGroup`: the symmetric Witt group.
* `TauCeti.ModuleWithInvolution.SymmetricWittGroup.lift`: its universal property.

## Main results

* `TauCeti.ModuleWithInvolution.SymmetricWittGroup.mk_eq_mk_iff`: when two forms have the same
  class.
* `TauCeti.ModuleWithInvolution.SymmetricWittGroup.mk_eq_zero_iff`: when the class of a form
  vanishes.

## References

* B. Calmès, E. Dotto, Y. Harpaz, F. Hebestreit, M. Land, K. Moi, D. Nardin, T. Nikolaus and
  W. Steimle, *Hermitian K-theory for stable ∞-categories III: Grothendieck–Witt groups of
  rings*, arXiv:2009.07225v4, Remark 1.2.4.
-/

public section

noncomputable section

universe u v

namespace TauCeti.ModuleWithInvolution

variable {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]
  {J : ModuleWithInvolution R M}

variable (J) in
/-- A **nonsingular symmetric form** with coefficients in `J`: a finitely generated projective
module `P` with an isomorphism `b : P ≃ DP` equal to its transpose. -/
@[ext]
structure NonsingularSymmetricForm where
  /-- The underlying module `P`. -/
  carrier : ModuleCat.{v} R
  /-- `P` is finitely generated. -/
  finite : Module.Finite R carrier
  /-- `P` is projective. -/
  projective : Module.Projective R carrier
  /-- The form `b : P ≃ DP`. -/
  form : carrier ≃ₗ[R] J.FormDual carrier
  /-- The form is symmetric. -/
  formTranspose_form : J.formTranspose form.toLinearMap = form.toLinearMap

namespace NonsingularSymmetricForm

attribute [instance] finite projective

variable (X X' Y Y' Z : J.NonsingularSymmetricForm)

/-- The **zero** form, on the zero module. -/
instance : Zero J.NonsingularSymmetricForm where
  zero :=
    { carrier := .of R PUnit
      finite := inferInstanceAs (Module.Finite R PUnit)
      projective := inferInstanceAs (Module.Projective R PUnit)
      form :=
        { toFun _ := 0
          map_add' _ _ := (add_zero 0).symm
          map_smul' r _ := (smul_zero r).symm
          invFun _ := PUnit.unit
          left_inv _ := rfl
          right_inv f := FormDual.ext fun _ ↦ (map_zero f).symm }
      formTranspose_form := by ext; simp }

instance : Subsingleton (0 : J.NonsingularSymmetricForm).carrier :=
  inferInstanceAs (Subsingleton PUnit)

/-- The **negative** `(P, -b)` of a form `(P, b)`. -/
instance : Neg J.NonsingularSymmetricForm where
  neg X :=
    { X with
      form := X.form.trans (LinearEquiv.neg R)
      formTranspose_form := by
        ext x y
        simpa using apply_eq_apply_swap_of_formTranspose_eq X.formTranspose_form y x }

/-- Negation does not change the underlying module. -/
@[simp]
theorem neg_carrier : (-X).carrier = X.carrier :=
  rfl

/-- Negation negates the form. -/
@[simp]
theorem neg_form : (-X).form = X.form.trans (LinearEquiv.neg R) :=
  rfl

/-- The linear map underlying the negative of a form is the negative of that of the form. -/
theorem toLinearMap_neg_form : (-X).form.toLinearMap = -X.form.toLinearMap :=
  LinearMap.ext fun x ↦ by simp

/-- The values of the negative of a form. -/
theorem neg_form_apply (x y : X.carrier) : (-X).form x y = -X.form x y := by
  simp

/-- Negation does not change the rank. -/
@[simp]
theorem finrank_neg : Module.finrank R (-X).carrier = Module.finrank R X.carrier := by
  rw [neg_carrier]

instance : InvolutiveNeg J.NonsingularSymmetricForm where
  neg_neg X := NonsingularSymmetricForm.ext rfl (heq_of_eq (by ext; simp))

/-- The **orthogonal sum** `(P × P', b ⊕ b')` of two forms. -/
-- The body is exposed because the type of `form` depends on `carrier`. It is implicitly reducible
-- so that linear maps between products are recognised as maps between the underlying modules.
@[expose, implicit_reducible] def orthogonalSum : J.NonsingularSymmetricForm where
  carrier := .of R (X.carrier × Y.carrier)
  finite := inferInstanceAs (Module.Finite R (X.carrier × Y.carrier))
  projective := inferInstanceAs (Module.Projective R (X.carrier × Y.carrier))
  form := J.prodForm X.form Y.form
  formTranspose_form := formTranspose_prodForm X.formTranspose_form Y.formTranspose_form

/-- The underlying module of an orthogonal sum is the product. -/
-- Not a `simp` lemma: rewriting the module inside `Module.finrank R (X.orthogonalSum Y).carrier`
-- or `(X.orthogonalSum Y).form x y` would prevent `finrank_orthogonalSum` or
-- `orthogonalSum_form_apply` from applying.
theorem orthogonalSum_carrier :
    (X.orthogonalSum Y).carrier = .of R (X.carrier × Y.carrier) :=
  rfl

/-- The form of an orthogonal sum is the orthogonal sum of the forms. -/
theorem orthogonalSum_form : (X.orthogonalSum Y).form = J.prodForm X.form Y.form :=
  rfl

/-- The values of an orthogonal sum of forms. -/
@[simp]
theorem orthogonalSum_form_apply (x y : X.carrier × Y.carrier) :
    (X.orthogonalSum Y).form x y = X.form x.1 y.1 + Y.form x.2 y.2 :=
  prodForm_apply X.form Y.form x y

/-- Over a ring with the strong rank condition, the rank of an orthogonal sum of forms on free
modules is the sum of the ranks. -/
@[simp]
theorem finrank_orthogonalSum [StrongRankCondition R] [Module.Free R X.carrier]
    [Module.Free R Y.carrier] : Module.finrank R (X.orthogonalSum Y).carrier =
      Module.finrank R X.carrier + Module.finrank R Y.carrier := by
  rw [orthogonalSum_carrier]
  exact Module.finrank_prod

/-! ### Isometries -/

/-- Two forms are **isometric** if a linear isomorphism carries one to the other. -/
def IsIsometric : Prop :=
  ∃ g : X.carrier ≃ₗ[R] Y.carrier, ∀ x y, Y.form (g x) (g y) = X.form x y

variable {X X' Y Y' Z}

/-- The definition of isometric forms. -/
theorem isIsometric_iff : IsIsometric X Y ↔
    ∃ g : X.carrier ≃ₗ[R] Y.carrier, ∀ x y, Y.form (g x) (g y) = X.form x y :=
  Iff.rfl

/-- Isometry is reflexive. -/
@[refl]
theorem IsIsometric.refl (X : J.NonsingularSymmetricForm) : IsIsometric X X :=
  ⟨.refl R _, fun _ _ ↦ rfl⟩

/-- Isometry is symmetric. -/
@[symm]
theorem IsIsometric.symm (h : IsIsometric X Y) : IsIsometric Y X := by
  obtain ⟨g, hg⟩ := h
  exact ⟨g.symm, fun x y ↦ by simp [← hg]⟩

/-- Isometry is transitive. -/
@[trans]
theorem IsIsometric.trans (h : IsIsometric X Y) (h' : IsIsometric Y Z) : IsIsometric X Z := by
  obtain ⟨g, hg⟩ := h
  obtain ⟨g', hg'⟩ := h'
  exact ⟨g.trans g', fun x y ↦ by simp [hg, hg']⟩

/-- Isometric forms have the same rank. -/
theorem IsIsometric.finrank_eq (h : IsIsometric X Y) :
    Module.finrank R X.carrier = Module.finrank R Y.carrier := by
  obtain ⟨g, -⟩ := h
  exact g.finrank_eq

/-- Two forms are isometric if and only if their negatives are. -/
@[simp]
theorem isIsometric_neg_iff : IsIsometric (-X) (-Y) ↔ IsIsometric X Y :=
  exists_congr fun g ↦ forall₂_congr fun x y ↦ by
    rw [neg_form_apply, neg_form_apply, neg_inj]

/-- Orthogonal sums preserve isometry. -/
theorem IsIsometric.orthogonalSum (h : IsIsometric X X') (h' : IsIsometric Y Y') :
    IsIsometric (X.orthogonalSum Y) (X'.orthogonalSum Y') := by
  obtain ⟨g, hg⟩ := h
  obtain ⟨g', hg'⟩ := h'
  refine ⟨g.prodCongr g', fun x y ↦ ?_⟩
  rw [orthogonalSum_form_apply, orthogonalSum_form_apply, LinearEquiv.prodCongr_apply,
    LinearEquiv.prodCongr_apply, hg, hg']

/-- Orthogonal sums are commutative up to isometry. -/
theorem isIsometric_orthogonalSum_comm (X Y : J.NonsingularSymmetricForm) :
    IsIsometric (X.orthogonalSum Y) (Y.orthogonalSum X) := by
  refine ⟨LinearEquiv.prodComm R _ _, fun x y ↦ ?_⟩
  rw [orthogonalSum_form_apply, orthogonalSum_form_apply, LinearEquiv.prodComm_apply,
    LinearEquiv.prodComm_apply, Prod.fst_swap, Prod.fst_swap, Prod.snd_swap, Prod.snd_swap,
    add_comm]

/-- Orthogonal sums are associative up to isometry. -/
theorem isIsometric_orthogonalSum_assoc (X Y Z : J.NonsingularSymmetricForm) :
    IsIsometric ((X.orthogonalSum Y).orthogonalSum Z) (X.orthogonalSum (Y.orthogonalSum Z)) := by
  refine ⟨LinearEquiv.prodAssoc R _ _ _, fun x y ↦ ?_⟩
  -- `LinearEquiv.prodAssoc_apply` leaves `AddEquiv.prodAssoc`, which computes on pairs.
  have hg (z : (X.carrier × Y.carrier) × Z.carrier) :
      LinearEquiv.prodAssoc R _ _ _ z = (z.1.1, z.1.2, z.2) := rfl
  simp only [orthogonalSum_form_apply, hg, add_assoc]

/-- The zero form is a left unit for orthogonal sums up to isometry. -/
theorem isIsometric_zero_orthogonalSum (X : J.NonsingularSymmetricForm) :
    IsIsometric (orthogonalSum 0 X) X := by
  let := uniqueOfSubsingleton (0 : (0 : J.NonsingularSymmetricForm).carrier)
  refine ⟨LinearEquiv.uniqueProd, fun x y ↦ ?_⟩
  rw [orthogonalSum_form_apply, Subsingleton.elim x.1 0, map_zero, zero_apply, zero_add,
    LinearEquiv.uniqueProd_apply, LinearEquiv.uniqueProd_apply]

/-! ### Metabolic forms -/

variable (X) in
/-- A form is **metabolic** if it has a Lagrangian. -/
def IsMetabolic : Prop :=
  ∃ N : Submodule R X.carrier, IsLagrangian X.form.toLinearMap N

/-- The definition of metabolic forms. -/
theorem isMetabolic_iff :
    IsMetabolic X ↔ ∃ N : Submodule R X.carrier, IsLagrangian X.form.toLinearMap N :=
  Iff.rfl

/-- Forms isometric to a metabolic form are metabolic. -/
theorem IsMetabolic.of_isIsometric (h : IsMetabolic X) (e : IsIsometric X Y) : IsMetabolic Y := by
  obtain ⟨N, hN⟩ := h
  obtain ⟨g, hg⟩ := e
  exact ⟨_, hN.map g hg⟩

/-- The zero form is metabolic. -/
@[simp]
theorem isMetabolic_zero : IsMetabolic (0 : J.NonsingularSymmetricForm) :=
  ⟨⊥, isLagrangian_of_subsingleton _ _⟩

/-- An orthogonal sum of metabolic forms is metabolic. -/
theorem IsMetabolic.orthogonalSum (h : IsMetabolic X) (h' : IsMetabolic Y) :
    IsMetabolic (X.orthogonalSum Y) := by
  obtain ⟨N, hN⟩ := h
  obtain ⟨N', hN'⟩ := h'
  exact ⟨N.prod N', by rw [orthogonalSum_form]; exact hN.prod hN'⟩

/-- A form is metabolic if and only if its negative is. -/
@[simp]
theorem isMetabolic_neg_iff : IsMetabolic (-X) ↔ IsMetabolic X :=
  exists_congr fun _ ↦ by rw [toLinearMap_neg_form, isLagrangian_neg_iff]

/-- The form `b ⊕ (-b)` is metabolic. -/
@[simp]
theorem isMetabolic_orthogonalSum_neg_self (X : J.NonsingularSymmetricForm) :
    IsMetabolic (X.orthogonalSum (-X)) :=
  ⟨_, by rw [orthogonalSum_form, neg_form]; exact isLagrangian_range_prod_id_id X.form⟩

/-! ### Isometry classes -/

/-- The setoid of forms up to isometry. -/
instance isometrySetoid : Setoid J.NonsingularSymmetricForm where
  r := IsIsometric
  iseqv := ⟨.refl, .symm, .trans⟩

variable (J) in
/-- The commutative monoid of **isometry classes** of nonsingular symmetric forms with coefficients
in `J`, under orthogonal sum. -/
abbrev IsometryClass : Type (max u (v + 1)) :=
  Quotient (isometrySetoid (J := J))

namespace IsometryClass

/-- Two forms have the same isometry class if and only if they are isometric. -/
theorem mk_eq_mk_iff : (⟦X⟧ : IsometryClass J) = ⟦Y⟧ ↔ IsIsometric X Y :=
  Quotient.eq

/-- Isometry classes form a commutative monoid under orthogonal sum. -/
@[no_expose] instance : AddCommMonoid (IsometryClass J) :=
  Quotient.addCommMonoidOfRel 0 orthogonalSum IsIsometric.orthogonalSum
    isIsometric_orthogonalSum_comm isIsometric_orthogonalSum_assoc isIsometric_zero_orthogonalSum

/-- The isometry class of the zero form is zero. -/
@[simp]
theorem mk_zero : (⟦0⟧ : IsometryClass J) = 0 :=
  (rfl)

/-- The isometry class of an orthogonal sum is the sum of the isometry classes. -/
@[simp]
theorem mk_orthogonalSum (X Y : J.NonsingularSymmetricForm) :
    (⟦X.orthogonalSum Y⟧ : IsometryClass J) = ⟦X⟧ + ⟦Y⟧ :=
  (rfl)

variable (J) in
/-- The submonoid of isometry classes of **metabolic** forms. -/
def metabolic : AddSubmonoid (IsometryClass J) where
  carrier := {x | ∃ X : J.NonsingularSymmetricForm, IsMetabolic X ∧ ⟦X⟧ = x}
  zero_mem' := ⟨0, isMetabolic_zero, mk_zero⟩
  add_mem' := by
    rintro _ _ ⟨X, hX, rfl⟩ ⟨Y, hY, rfl⟩
    exact ⟨X.orthogonalSum Y, hX.orthogonalSum hY, mk_orthogonalSum X Y⟩

/-- An isometry class lies in `metabolic` if and only if it is the class of a metabolic form. -/
theorem mem_metabolic_iff {x : IsometryClass J} :
    x ∈ metabolic J ↔ ∃ X : J.NonsingularSymmetricForm, IsMetabolic X ∧ ⟦X⟧ = x :=
  Iff.rfl

/-- The class of a form lies in `metabolic` if and only if the form is metabolic. -/
@[simp]
theorem mk_mem_metabolic_iff : (⟦X⟧ : IsometryClass J) ∈ metabolic J ↔ IsMetabolic X :=
  ⟨fun ⟨_, hY, h⟩ ↦ hY.of_isIsometric (mk_eq_mk_iff.1 h), fun h ↦ ⟨X, h, rfl⟩⟩

end IsometryClass

end NonsingularSymmetricForm

open NonsingularSymmetricForm

/-! ### The symmetric Witt group -/

variable (J) in
/-- The **symmetric Witt group** `W(R; M)`: the quotient of the commutative monoid of isometry
classes of nonsingular symmetric `M`-valued forms on finitely generated projective modules by the
submonoid of metabolic forms. -/
def SymmetricWittGroup : Type (max u (v + 1)) :=
  (IsometryClass.metabolic J).quotientAddCon.Quotient

namespace SymmetricWittGroup

variable {X Y : J.NonsingularSymmetricForm}

/-- The group structure is induced by the orthogonal sum of forms. Negatives exist because
`b ⊕ (-b)` is metabolic. They are computed by
`TauCeti.ModuleWithInvolution.SymmetricWittGroup.mk_neg`. -/
@[no_expose] instance : AddCommGroup J.SymmetricWittGroup :=
  AddSubmonoid.quotientAddConAddCommGroup <| Quotient.ind fun X ↦
    ⟨⟦-X⟧, by simp [← IsometryClass.mk_orthogonalSum]⟩

/-- The quotient map from isometry classes to the symmetric Witt group. By definition, the group and
its addition are those of the quotient by the congruence defined by `metabolic`. -/
private def ofIsometryClass : IsometryClass J →+ J.SymmetricWittGroup :=
  (IsometryClass.metabolic J).quotientAddCon.mk'

/-- The class of a form in the symmetric Witt group. -/
def mk (X : J.NonsingularSymmetricForm) : J.SymmetricWittGroup :=
  ofIsometryClass ⟦X⟧

/-- The quotient map takes the isometry class of `X` to the class of `X`, by definition. -/
private lemma ofIsometryClass_mk (X : J.NonsingularSymmetricForm) : ofIsometryClass ⟦X⟧ = mk X :=
  rfl

/-- Every element of the symmetric Witt group is the class of a form. -/
theorem mk_surjective : Function.Surjective (mk : J.NonsingularSymmetricForm → _) :=
  -- By definition, `mk` is the composite of the two quotient maps.
  AddCon.mk'_surjective.comp Quotient.mk_surjective

/-- Two forms have the same class in the symmetric Witt group if and only if they become isometric
after adding metabolic forms. -/
theorem mk_eq_mk_iff : mk X = mk Y ↔ ∃ A B : J.NonsingularSymmetricForm,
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

/-- Isometric forms have the same class in the symmetric Witt group. -/
theorem mk_eq_mk_of_isIsometric (h : IsIsometric X Y) : mk X = mk Y := by
  rw [← ofIsometryClass_mk, ← ofIsometryClass_mk, IsometryClass.mk_eq_mk_iff.2 h]

/-- The class of an orthogonal sum is the sum of the classes. -/
@[simp]
theorem mk_orthogonalSum (X Y : J.NonsingularSymmetricForm) :
    mk (X.orthogonalSum Y) = mk X + mk Y := by
  simp only [← ofIsometryClass_mk, IsometryClass.mk_orthogonalSum, map_add]

/-- The class of the zero form is zero. -/
@[simp]
theorem mk_zero : mk (0 : J.NonsingularSymmetricForm) = 0 := by
  rw [← ofIsometryClass_mk, IsometryClass.mk_zero, map_zero]

/-- The class of a form in the symmetric Witt group vanishes if and only if the form becomes
metabolic after adding a metabolic form. -/
theorem mk_eq_zero_iff : mk X = 0 ↔
    ∃ A : J.NonsingularSymmetricForm, IsMetabolic A ∧ IsMetabolic (X.orthogonalSum A) := by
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
theorem mk_neg (X : J.NonsingularSymmetricForm) : mk (-X) = -mk X :=
  eq_neg_of_add_eq_zero_right <| by
    rw [← mk_orthogonalSum, mk_eq_zero_of_isMetabolic (isMetabolic_orthogonalSum_neg_self X)]

section Lift

variable {A : Type*} [AddCommMonoid A]

private lemma eq_of_isIsometric (f : J.NonsingularSymmetricForm → A)
    (hf : ∀ X Y, f (X.orthogonalSum Y) = f X + f Y) (hf₀ : ∀ X, IsMetabolic X → f X = 0)
    (h : IsIsometric X Y) : f X = f Y := by
  have hX : f X + f (-Y) = 0 := by
    rw [← hf]
    exact hf₀ _ <|
      (isMetabolic_orthogonalSum_neg_self Y).of_isIsometric (h.symm.orthogonalSum (.refl _))
  have hY : f (-Y) + f Y = 0 := by
    rw [add_comm, ← hf, hf₀ _ (isMetabolic_orthogonalSum_neg_self Y)]
  exact left_neg_eq_right_neg hX hY

/-- **The universal property of the symmetric Witt group.** An invariant of nonsingular symmetric
forms with values in a commutative monoid that is additive under orthogonal sums and vanishes on
metabolic forms factors through the symmetric Witt group. -/
def lift (f : J.NonsingularSymmetricForm → A) (hf : ∀ X Y, f (X.orthogonalSum Y) = f X + f Y)
    (hf₀ : ∀ X, IsMetabolic X → f X = 0) : J.SymmetricWittGroup →+ A :=
  (IsometryClass.metabolic J).quotientAddCon.lift
    (Quotient.liftAddMonoidHom IsometryClass.mk_zero IsometryClass.mk_orthogonalSum f
      (fun _ _ ↦ eq_of_isIsometric f hf hf₀) (hf₀ 0 isMetabolic_zero) hf) <|
    AddSubmonoid.quotientAddCon_le_ker_iff.2 fun x hx ↦ by
      obtain ⟨X, hX, rfl⟩ := IsometryClass.mem_metabolic_iff.1 hx
      rw [AddMonoidHom.mem_mker, Quotient.liftAddMonoidHom_mk, hf₀ X hX]

/-- The homomorphism induced by an additive invariant `f` takes the class of `X` to `f X`. -/
@[simp]
theorem lift_mk (f : J.NonsingularSymmetricForm → A)
    (hf : ∀ X Y, f (X.orthogonalSum Y) = f X + f Y) (hf₀ : ∀ X, IsMetabolic X → f X = 0)
    (X : J.NonsingularSymmetricForm) : lift f hf hf₀ (mk X) = f X :=
  -- By definition, `mk X` is the class of `⟦X⟧` in the quotient by `quotientAddCon`.
  (AddCon.lift_mk' _ _).trans (Quotient.liftAddMonoidHom_mk _ _ f _ _ hf X)

/-- Homomorphisms out of the symmetric Witt group agree if they agree on classes of forms. -/
@[ext]
theorem hom_ext {f g : J.SymmetricWittGroup →+ A} (h : ∀ X, f (mk X) = g (mk X)) : f = g :=
  AddMonoidHom.ext (mk_surjective.forall.2 h)

end Lift

end SymmetricWittGroup

end TauCeti.ModuleWithInvolution
