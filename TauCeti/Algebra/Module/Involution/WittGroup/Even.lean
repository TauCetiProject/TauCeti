/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Involution.Tate
public import TauCeti.Algebra.Module.Involution.WittGroup.Basic
public import TauCeti.RingTheory.PruferDomain.Basic
import TauCeti.Algebra.Module.Involution.FormParameter.HermitianForm.Decomposition
import TauCeti.GroupTheory.Congruence.Quotient
import TauCeti.GroupTheory.Congruence.Submonoid
import TauCeti.LinearAlgebra.BilinearForm.Lagrangian.PruferDomain

/-!
# The Witt group of even forms

Let `J` be a module with involution on `M` over a ring `R`, and write `D P = Hom_R(P, M)` for the
coefficient dual of a left module. A nonsingular symmetric form `b : P ≃ DP` on a finitely generated
projective module is **even** if all its diagonal values `b(x, x)` are norms `a + J a`. Because `P`
is projective, this holds if and only if `b = ψ + ψᵗ` for a pairing `ψ : P → DP`. The pairing `ψ` is
not part of the structure: evenness is a property of `b`.

The **Witt group of even forms** `TauCeti.ModuleWithInvolution.EvenSymmetricWittGroup` is the
quotient of the monoid of isometry classes of even forms by the submonoid of metabolic ones. Two
even forms have the same class if and only if they become isometric after adding *even* metabolic
forms to each. The metabolic form of a pairing `ω` on `Q` is even only if `ω` is, so injectivity of
the homomorphism to the symmetric Witt group does not follow from the definitions. This homomorphism
is an isomorphism if every symmetric element of `M` is a norm, for instance if `2` is a unit of `R`.

**Alternating forms.** Let `S` be a commutative ring and take for `J` the sign twist `-1` of the
identity involution of `S`. The norms `a - a` vanish, so the even forms are the alternating ones. If
`S` is a Prüfer domain, for instance a field or `ℤ`, then every such form has a Lagrangian, and the
Witt group vanishes. If moreover `2 = 0` in `S`, the sign twist does nothing, and the Witt group of
even forms for the identity involution vanishes: over `𝔽₂` the form `⟨1⟩` is not even, and every
even form is metabolic.

## Main definitions

* `TauCeti.ModuleWithInvolution.NonsingularSymmetricForm.IsEven`: even forms.
* `TauCeti.ModuleWithInvolution.EvenSymmetricWittGroup`: the Witt group of even forms.
* `TauCeti.ModuleWithInvolution.EvenSymmetricWittGroup.lift`: its universal property.
* `TauCeti.ModuleWithInvolution.EvenSymmetricWittGroup.toSymmetricWittGroup`: the homomorphism to
  the symmetric Witt group.

## Main results

* `TauCeti.ModuleWithInvolution.NonsingularSymmetricForm.isEven_iff_exists_add_formTranspose_eq`:
  even forms are the forms `ψ + ψᵗ`.
* `TauCeti.ModuleWithInvolution.EvenSymmetricWittGroup.mk_eq_mk_iff`: when two even forms have the
  same class.
* `TauCeti.ModuleWithInvolution.EvenSymmetricWittGroup.equivSymmetricWittGroup`: the comparison with
  the symmetric Witt group if `H_T⁰(C₂; M) = 0`.
* `TauCeti.ModuleWithInvolution.NonsingularSymmetricForm.IsEven.isMetabolic_neg_trivial`: over a
  Prüfer domain, alternating forms are metabolic.
* `TauCeti.ModuleWithInvolution.EvenSymmetricWittGroup.subsingleton_neg_trivial` and
  `TauCeti.ModuleWithInvolution.EvenSymmetricWittGroup.subsingleton_trivial_of_two_eq_zero`: the
  vanishing over Prüfer domains.

## References

* B. Calmès, E. Dotto, Y. Harpaz, F. Hebestreit, M. Land, K. Moi, D. Nardin, T. Nikolaus and
  W. Steimle, *Hermitian K-theory for stable ∞-categories III: Grothendieck–Witt groups of
  rings*, arXiv:2009.07225v4, Remark 1.2.4 and Corollary 1.2.16.
-/

public section

noncomputable section

universe u v

namespace TauCeti.ModuleWithInvolution

variable {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]
  {J : ModuleWithInvolution R M}

namespace NonsingularSymmetricForm

/-! ### Even forms -/

variable {X Y : J.NonsingularSymmetricForm}

/-- A nonsingular symmetric form `b` is **even** if all its diagonal values `b(x, x)` are norms
`a + J a`. -/
def IsEven (X : J.NonsingularSymmetricForm) : Prop :=
  ∀ x, ∃ a, a + J a = X.form x x

/-- The definition of even forms. -/
theorem isEven_iff : X.IsEven ↔ ∀ x, ∃ a, a + J a = X.form x x :=
  Iff.rfl

/-- A form is even if and only if it is the sum of a pairing and its transpose. -/
theorem isEven_iff_exists_add_formTranspose_eq :
    X.IsEven ↔ ∃ ψ, ψ + J.formTranspose ψ = X.form.toLinearMap := by
  have h : Function.Injective (FormParameter.even J).restriction := by
    rw [FormParameter.even_restriction]
    exact Subtype.val_injective
  rw [← FormParameter.HermitianForm.exists_pairing_even_eq_iff,
    FormParameter.HermitianForm.exists_pairing_eq_iff h, isEven_iff]
  simp [X.formTranspose_form, FormParameter.even_restriction, norm_apply]

/-- Isometric forms are either both even or both not even. -/
theorem IsIsometric.isEven_iff (h : IsIsometric X Y) : X.IsEven ↔ Y.IsEven := by
  obtain ⟨g, hg⟩ := isIsometric_iff.1 h
  simp only [NonsingularSymmetricForm.isEven_iff, g.surjective.forall, hg]

/-- The zero form is even. -/
@[simp]
theorem isEven_zero : (0 : J.NonsingularSymmetricForm).IsEven :=
  fun x ↦ ⟨0, by simp [Subsingleton.elim x 0]⟩

/-- A form is even if and only if its negative is. -/
@[simp]
theorem isEven_neg_iff : (-X).IsEven ↔ X.IsEven :=
  forall_congr' fun x ↦ (_root_.Equiv.neg M).exists_congr fun a ↦ by
    rw [neg_form_apply, eq_neg_iff_add_eq_zero, _root_.Equiv.neg_apply, map_neg, ← neg_add,
      neg_eq_iff_add_eq_zero]

/-- An orthogonal sum of forms is even if and only if both summands are. -/
@[simp]
theorem isEven_orthogonalSum_iff : (X.orthogonalSum Y).IsEven ↔ X.IsEven ∧ Y.IsEven := by
  refine ⟨fun h ↦ ⟨fun x ↦ ?_, fun y ↦ ?_⟩, fun ⟨hX, hY⟩ x ↦ ?_⟩
  · obtain ⟨a, ha⟩ := h (x, 0)
    exact ⟨a, by simpa using ha⟩
  · obtain ⟨a, ha⟩ := h (0, y)
    exact ⟨a, by simpa using ha⟩
  · obtain ⟨a, ha⟩ := hX x.1
    obtain ⟨b, hb⟩ := hY x.2
    exact ⟨a + b, by rw [orthogonalSum_form_apply, ← ha, ← hb, map_add, add_add_add_comm]⟩

/-- Every form is even if `H_T⁰(C₂; M) = 0`. -/
theorem isEven_of_subsingleton [Subsingleton J.TateZero] (X : J.NonsingularSymmetricForm) :
    X.IsEven := fun x ↦
  (TateZero.mk_eq_zero_iff (apply_eq_apply_swap_of_formTranspose_eq X.formTranspose_form x x)).1
    (Subsingleton.elim _ _)

/-! ### Isometry classes of even forms -/

variable (J) in
/-- Even forms. -/
private abbrev EvenForm : Type (max u (v + 1)) :=
  {X : J.NonsingularSymmetricForm // X.IsEven}

/-- The setoid of even forms up to isometry. -/
private instance evenIsometrySetoid : Setoid (EvenForm J) :=
  isometrySetoid.comap Subtype.val

/-- The orthogonal sum of even forms. -/
private abbrev evenSum (X Y : EvenForm J) : EvenForm J :=
  ⟨X.val.orthogonalSum Y.val, isEven_orthogonalSum_iff.2 ⟨X.property, Y.property⟩⟩

/-- Isometry classes of even forms are a commutative monoid under orthogonal sum. -/
private instance : AddCommMonoid (Quotient (evenIsometrySetoid (J := J))) :=
  Quotient.addCommMonoidOfRel ⟨0, isEven_zero⟩ evenSum (fun h h' ↦ IsIsometric.orthogonalSum h h')
    (fun X Y ↦ isIsometric_orthogonalSum_comm X.val Y.val)
    (fun X Y Z ↦ isIsometric_orthogonalSum_assoc X.val Y.val Z.val)
    fun X ↦ isIsometric_zero_orthogonalSum X.val

/-- The isometry class of the zero form is zero, by definition. -/
private lemma mk_evenZero :
    (⟦⟨0, isEven_zero⟩⟧ : Quotient (evenIsometrySetoid (J := J))) = 0 :=
  rfl

/-- The isometry class of an orthogonal sum is the sum of the isometry classes, by definition. -/
private lemma mk_evenSum (X Y : EvenForm J) :
    (⟦evenSum X Y⟧ : Quotient (evenIsometrySetoid (J := J))) = ⟦X⟧ + ⟦Y⟧ :=
  rfl

variable (J) in
/-- The submonoid of isometry classes of metabolic even forms. -/
private def evenMetabolic : AddSubmonoid (Quotient (evenIsometrySetoid (J := J))) where
  carrier := {x | ∃ X : EvenForm J, IsMetabolic X.val ∧ ⟦X⟧ = x}
  zero_mem' := ⟨⟨0, isEven_zero⟩, isMetabolic_zero, mk_evenZero⟩
  add_mem' := by
    rintro _ _ ⟨X, hX, rfl⟩ ⟨Y, hY, rfl⟩
    exact ⟨evenSum X Y, hX.orthogonalSum hY, mk_evenSum X Y⟩

end NonsingularSymmetricForm

open NonsingularSymmetricForm

/-! ### The Witt group of even forms -/

variable (J) in
/-- The **Witt group of even forms** `W^ev(R; M)`: the quotient of the commutative monoid of
isometry classes of even nonsingular symmetric `M`-valued forms on finitely generated projective
modules by the submonoid of metabolic even forms. -/
def EvenSymmetricWittGroup : Type (max u (v + 1)) :=
  (evenMetabolic J).quotientAddCon.Quotient

namespace EvenSymmetricWittGroup

/-- The group structure is induced by the orthogonal sum of forms. Negatives exist because
`b ⊕ (-b)` is metabolic, and even if `b` is. They are computed by
`TauCeti.ModuleWithInvolution.EvenSymmetricWittGroup.mk_neg`. -/
@[no_expose] instance : AddCommGroup J.EvenSymmetricWittGroup :=
  AddSubmonoid.quotientAddConAddCommGroup <| Quotient.ind fun X ↦
    ⟨⟦⟨-X.val, isEven_neg_iff.2 X.property⟩⟧, _, isMetabolic_orthogonalSum_neg_self X.val, rfl⟩

/-- The quotient map from isometry classes of even forms to the Witt group of even forms. -/
private def ofIsometryClass :
    Quotient (evenIsometrySetoid (J := J)) →+ J.EvenSymmetricWittGroup :=
  (evenMetabolic J).quotientAddCon.mk'

/-- The class of an even form in the Witt group of even forms. -/
def mk (X : J.NonsingularSymmetricForm) (hX : X.IsEven) : J.EvenSymmetricWittGroup :=
  ofIsometryClass ⟦⟨X, hX⟩⟧

/-- The quotient map takes the isometry class of `X` to the class of `X`, by definition. -/
private lemma ofIsometryClass_mk (X : EvenForm J) :
    ofIsometryClass ⟦X⟧ = mk X.val X.property :=
  rfl

/-- Every element of the Witt group of even forms is the class of an even form. -/
theorem exists_mk_eq (x : J.EvenSymmetricWittGroup) : ∃ X hX, mk X hX = x := by
  -- By definition, `mk` is the composite of the two quotient maps.
  obtain ⟨⟨X, hX⟩, rfl⟩ := (AddCon.mk'_surjective.comp Quotient.mk_surjective) x
  exact ⟨X, hX, rfl⟩

/-- A property of elements of the Witt group of even forms holds if it holds for the class of every
even form. -/
@[elab_as_elim, induction_eliminator]
theorem ind {p : J.EvenSymmetricWittGroup → Prop} (mk : ∀ X hX, p (mk X hX))
    (x : J.EvenSymmetricWittGroup) : p x := by
  obtain ⟨X, hX, rfl⟩ := exists_mk_eq x
  exact mk X hX

variable {X Y : J.NonsingularSymmetricForm}

/-- Two even forms have the same class in the Witt group of even forms if and only if they become
isometric after adding even metabolic forms. -/
theorem mk_eq_mk_iff (hX : X.IsEven) (hY : Y.IsEven) :
    mk X hX = mk Y hY ↔ ∃ A B : J.NonsingularSymmetricForm, A.IsEven ∧ B.IsEven ∧
      IsMetabolic A ∧ IsMetabolic B ∧ IsIsometric (X.orthogonalSum A) (Y.orthogonalSum B) := by
  -- By definition, `mk X hX` is the class of the isometry class of `X`.
  refine (AddCon.eq _).trans (AddSubmonoid.quotientAddCon_rel_iff.trans ⟨?_, ?_⟩)
  · rintro ⟨_, ⟨A, hA, rfl⟩, _, ⟨B, hB, rfl⟩, h⟩
    exact ⟨A.val, B.val, A.property, B.property, hA, hB, Quotient.exact h⟩
  · rintro ⟨A, B, hA, hB, hA', hB', h⟩
    exact ⟨_, ⟨⟨A, hA⟩, hA', rfl⟩, _, ⟨⟨B, hB⟩, hB', rfl⟩, Quotient.sound h⟩

/-- Isometric even forms have the same class in the Witt group of even forms. -/
theorem mk_eq_mk_of_isIsometric (hX : X.IsEven) (h : IsIsometric X Y) :
    mk X hX = mk Y (h.isEven_iff.1 hX) :=
  congrArg ofIsometryClass (Quotient.sound h)

/-- The class of an orthogonal sum is the sum of the classes. -/
@[simp]
theorem mk_orthogonalSum (h : (X.orthogonalSum Y).IsEven) :
    mk (X.orthogonalSum Y) h =
      mk X (isEven_orthogonalSum_iff.1 h).1 + mk Y (isEven_orthogonalSum_iff.1 h).2 := by
  obtain ⟨hX, hY⟩ := isEven_orthogonalSum_iff.1 h
  rw [← ofIsometryClass_mk ⟨X, hX⟩, ← ofIsometryClass_mk ⟨Y, hY⟩, ← map_add, ← mk_evenSum,
    ofIsometryClass_mk]

/-- The class of the zero form is zero. -/
@[simp]
theorem mk_zero (h : (0 : J.NonsingularSymmetricForm).IsEven) : mk 0 h = 0 := by
  rw [← ofIsometryClass_mk ⟨0, h⟩, mk_evenZero, map_zero]

/-- The class of an even form in the Witt group of even forms vanishes if and only if the form
becomes metabolic after adding an even metabolic form. -/
theorem mk_eq_zero_iff (hX : X.IsEven) : mk X hX = 0 ↔ ∃ A : J.NonsingularSymmetricForm,
    A.IsEven ∧ IsMetabolic A ∧ IsMetabolic (X.orthogonalSum A) := by
  rw [← mk_zero isEven_zero, mk_eq_mk_iff]
  constructor
  · rintro ⟨A, B, hA, -, hA', hB', h⟩
    exact ⟨A, hA, hA', hB'.of_isIsometric ((isIsometric_zero_orthogonalSum B).symm.trans h.symm)⟩
  · rintro ⟨A, hA, hA', h⟩
    exact ⟨A, _, hA, isEven_orthogonalSum_iff.2 ⟨hX, hA⟩, hA', h,
      (isIsometric_zero_orthogonalSum _).symm⟩

/-- The class of a metabolic even form is zero. -/
theorem mk_eq_zero_of_isMetabolic (hX : X.IsEven) (h : IsMetabolic X) : mk X hX = 0 :=
  (mk_eq_zero_iff hX).2 ⟨0, isEven_zero, isMetabolic_zero, h.orthogonalSum isMetabolic_zero⟩

/-- The class of the negative of an even form is the negative of its class. -/
@[simp]
theorem mk_neg (h : (-X).IsEven) : mk (-X) h = -mk X (isEven_neg_iff.1 h) :=
  eq_neg_of_add_eq_zero_right <| by
    rw [← mk_orthogonalSum (isEven_orthogonalSum_iff.2 ⟨isEven_neg_iff.1 h, h⟩),
      mk_eq_zero_of_isMetabolic _ (isMetabolic_orthogonalSum_neg_self X)]

/-! ### The universal property -/

section Lift

variable {A : Type*} [AddCommMonoid A]

/-- An additive invariant of even forms which vanishes on metabolic forms is an isometry
invariant. -/
private lemma eq_of_isIsometric (f : ∀ X : J.NonsingularSymmetricForm, X.IsEven → A)
    (hf : ∀ X Y hX hY, f (X.orthogonalSum Y) (isEven_orthogonalSum_iff.2 ⟨hX, hY⟩) =
      f X hX + f Y hY)
    (hf₀ : ∀ X hX, IsMetabolic X → f X hX = 0) (h : IsIsometric X Y) (hX : X.IsEven)
    (hY : Y.IsEven) : f X hX = f Y hY := by
  have hY' := isEven_neg_iff.2 hY
  have key {Z : J.NonsingularSymmetricForm} (hZ : Z.IsEven) (h : IsIsometric Z Y) :
      f Z hZ + f (-Y) hY' = 0 := by
    rw [← hf]
    exact hf₀ _ _ <|
      (isMetabolic_orthogonalSum_neg_self Y).of_isIsometric (h.symm.orthogonalSum (.refl _))
  exact left_neg_eq_right_neg (key hX h) (by rw [add_comm, key hY (.refl Y)])

/-- **The universal property of the Witt group of even forms.** An invariant of even nonsingular
symmetric forms with values in a commutative monoid that is additive under orthogonal sums and
vanishes on metabolic forms factors through the Witt group of even forms. -/
def lift (f : ∀ X : J.NonsingularSymmetricForm, X.IsEven → A)
    (hf : ∀ X Y hX hY, f (X.orthogonalSum Y) (isEven_orthogonalSum_iff.2 ⟨hX, hY⟩) =
      f X hX + f Y hY)
    (hf₀ : ∀ X hX, IsMetabolic X → f X hX = 0) : J.EvenSymmetricWittGroup →+ A :=
  (evenMetabolic J).quotientAddCon.lift
    (Quotient.liftAddMonoidHom mk_evenZero mk_evenSum (fun X ↦ f X.val X.property)
      (fun X Y h ↦ eq_of_isIsometric f hf hf₀ h X.property Y.property)
      (hf₀ 0 isEven_zero isMetabolic_zero) fun X Y ↦ hf _ _ X.property Y.property) <|
    AddSubmonoid.quotientAddCon_le_ker_iff.2 fun _ ⟨X, hX, h⟩ ↦ by
      rw [← h, AddMonoidHom.mem_mker]
      exact (Quotient.liftAddMonoidHom_mk ..).trans (hf₀ _ _ hX)

/-- The homomorphism induced by an additive invariant `f` takes the class of `X` to `f X`. -/
@[simp]
theorem lift_mk (f : ∀ X : J.NonsingularSymmetricForm, X.IsEven → A)
    (hf : ∀ X Y hX hY, f (X.orthogonalSum Y) (isEven_orthogonalSum_iff.2 ⟨hX, hY⟩) =
      f X hX + f Y hY)
    (hf₀ : ∀ X hX, IsMetabolic X → f X hX = 0) (X : J.NonsingularSymmetricForm) (hX : X.IsEven) :
    lift f hf hf₀ (mk X hX) = f X hX :=
  -- By definition, `mk X hX` is the class of the isometry class of `X`.
  (AddCon.lift_mk' _ _).trans (Quotient.liftAddMonoidHom_mk ..)

/-- Homomorphisms out of the Witt group of even forms agree if they agree on classes of even
forms. -/
@[ext]
theorem hom_ext {f g : J.EvenSymmetricWittGroup →+ A}
    (h : ∀ X hX, f (mk X hX) = g (mk X hX)) : f = g :=
  AddMonoidHom.ext fun x ↦ by induction x with | mk X hX => exact h X hX

end Lift

/-! ### Comparison with the symmetric Witt group -/

variable (J) in
/-- The homomorphism from the Witt group of even forms to the symmetric Witt group that sends the
class of an even form to its class. -/
def toSymmetricWittGroup : J.EvenSymmetricWittGroup →+ J.SymmetricWittGroup :=
  lift (fun X _ ↦ .mk X) (fun X Y _ _ ↦ SymmetricWittGroup.mk_orthogonalSum X Y)
    fun _ _ h ↦ SymmetricWittGroup.mk_eq_zero_of_isMetabolic h

/-- The comparison homomorphism sends the class of an even form to its class. -/
@[simp]
theorem toSymmetricWittGroup_mk (hX : X.IsEven) : toSymmetricWittGroup J (mk X hX) = .mk X :=
  lift_mk ..

variable (J) in
/-- If `H_T⁰(C₂; M) = 0`, for instance if `2` is a unit of `R`
(`TauCeti.ModuleWithInvolution.TateZero.subsingleton_of_isUnit_two`), then all forms are even, and
the Witt group of even forms is the symmetric Witt group. -/
def equivSymmetricWittGroup [Subsingleton J.TateZero] :
    J.EvenSymmetricWittGroup ≃+ J.SymmetricWittGroup :=
  (toSymmetricWittGroup J).toAddEquiv
    (SymmetricWittGroup.lift (fun X ↦ mk X X.isEven_of_subsingleton)
      (fun _ _ ↦ mk_orthogonalSum _) fun _ h ↦ mk_eq_zero_of_isMetabolic _ h)
    (by ext; simp) (by ext; simp)

/-- The equivalence `equivSymmetricWittGroup` is the comparison homomorphism. -/
@[simp]
theorem coe_equivSymmetricWittGroup [Subsingleton J.TateZero] :
    (equivSymmetricWittGroup J : J.EvenSymmetricWittGroup →+ _) = toSymmetricWittGroup J :=
  (rfl)

/-- The equivalence `equivSymmetricWittGroup` sends the class of an even form to its class in the
symmetric Witt group. -/
@[simp]
theorem equivSymmetricWittGroup_mk [Subsingleton J.TateZero] (hX : X.IsEven) :
    equivSymmetricWittGroup J (mk X hX) = .mk X :=
  toSymmetricWittGroup_mk hX

/-- The inverse of `equivSymmetricWittGroup` sends the class of a form to its class in the Witt
group of even forms. -/
@[simp]
theorem equivSymmetricWittGroup_symm_mk [Subsingleton J.TateZero]
    (X : J.NonsingularSymmetricForm) :
    (equivSymmetricWittGroup J).symm (.mk X) = mk X X.isEven_of_subsingleton :=
  (equivSymmetricWittGroup J).symm_apply_eq.2 (equivSymmetricWittGroup_mk _).symm

end EvenSymmetricWittGroup

/-! ### Alternating forms -/

section Alternating

variable {S : Type u} [CommRing S]

/-- For the sign twist of the identity involution on a module over a commutative ring, the even
forms are the alternating ones. -/
theorem NonsingularSymmetricForm.isEven_neg_trivial_iff {N : Type v} [AddCommGroup N] [Module S N]
    {X : (-(trivial S N)).NonsingularSymmetricForm} : X.IsEven ↔ ∀ x, X.form x x = 0 := by
  simp [isEven_iff, eq_comm]

variable [IsDomain S] [IsPruferDomain S]

/-- **Alternating forms are metabolic.** Over a Prüfer domain, for instance a field or `ℤ`, every
nonsingular alternating form on a finitely generated projective module has a Lagrangian. -/
theorem NonsingularSymmetricForm.IsEven.isMetabolic_neg_trivial
    {X : (-(trivial S S)).NonsingularSymmetricForm} (hX : X.IsEven) : IsMetabolic X := by
  let B : LinearMap.BilinForm S X.carrier :=
    LinearMap.mk₂ S (fun x y ↦ X.form x y) (by simp) (by simp) (by simp) (by simp)
  have hBX (x y : X.carrier) : B x y = X.form x y := LinearMap.mk₂_apply ..
  have hB : B.IsAlt := fun x ↦ (hBX x x).trans (isEven_neg_trivial_iff.1 hX x)
  obtain ⟨L, -, hL⟩ := hB.exists_le_isLagrangian (U := ⊥) bot_le
  refine isMetabolic_iff.2 ⟨L, hL.isComplemented, fun x ↦ hL.mem_iff.trans ?_⟩
  refine forall₂_congr fun y _ ↦ ?_
  rw [hB.isRefl.eq_iff, hBX, LinearEquiv.coe_toLinearMap]

namespace EvenSymmetricWittGroup

variable (S)

/-- **The Witt group of alternating forms vanishes** over a Prüfer domain, for instance over a field
or over `ℤ`. -/
theorem subsingleton_neg_trivial : Subsingleton (-(trivial S S)).EvenSymmetricWittGroup :=
  subsingleton_of_forall_eq 0 fun x ↦ by
    induction x with | mk X hX => exact mk_eq_zero_of_isMetabolic hX hX.isMetabolic_neg_trivial

variable {S} in
/-- Over a Prüfer domain in which `2 = 0`, for instance over `𝔽₂`, the Witt group of even forms for
the identity involution vanishes. -/
theorem subsingleton_trivial_of_two_eq_zero (h : (2 : S) = 0) :
    Subsingleton (trivial S S).EvenSymmetricWittGroup :=
  neg_eq_self_of_two_eq_zero (J := trivial S S) h ▸ subsingleton_neg_trivial S

end EvenSymmetricWittGroup

end Alternating

end TauCeti.ModuleWithInvolution
