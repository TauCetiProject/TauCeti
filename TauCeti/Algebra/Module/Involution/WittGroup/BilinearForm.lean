/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.IsometryEquiv
public import TauCeti.Algebra.Module.Involution.WittGroup.Even
public import TauCeti.LinearAlgebra.BilinearForm.Prod
import TauCeti.LinearAlgebra.BilinearForm.Lagrangian.Localization

/-!
# Nonsingular symmetric forms over commutative rings as bilinear forms

Let `N` be a module over a commutative ring `S`, with the identity involution. A nonsingular
symmetric form `b` with values in `N` and a linear map `i : N → S` give the symmetric bilinear form
`(x, y) ↦ i (b(x, y))`. If `i` is injective, then it has the same Lagrangians as `b`. For `N = S`
and the identity map, nonsingular symmetric forms are the same as perfect symmetric bilinear forms
on finitely generated projective modules.

If `S` is a domain and `N` is invertible, then `N` is isomorphic to an ideal, so there is an
injective `i`. Cancellation of Lagrangians for bilinear forms over Prüfer domains then shows that a
form with values in an invertible module over a Prüfer domain, for instance over a field, over `ℤ`
or over a ring of integers, has class zero in the symmetric Witt group if and only if it is
metabolic. Therefore the Witt group of even forms embeds into the symmetric Witt group.

## Main definitions

* `TauCeti.ModuleWithInvolution.NonsingularSymmetricForm.toBilin`: the bilinear form given by a
  nonsingular symmetric form and a linear map from the coefficients to the base ring.
* `TauCeti.ModuleWithInvolution.NonsingularSymmetricForm.ofBilin`: the nonsingular symmetric form
  given by a perfect symmetric bilinear form.
* `TauCeti.ModuleWithInvolution.NonsingularSymmetricForm.unit`: the form `⟨1⟩`.

## Main results

* `TauCeti.ModuleWithInvolution.NonsingularSymmetricForm.isMetabolic_orthogonalSum_iff_left`:
  cancellation of metabolic forms with values in an invertible module over a Prüfer domain.
* `TauCeti.ModuleWithInvolution.SymmetricWittGroup.mk_eq_zero_iff_isMetabolic` and
  `TauCeti.ModuleWithInvolution.EvenSymmetricWittGroup.mk_eq_zero_iff_isMetabolic`: for values in
  an invertible module over a Prüfer domain, the forms of class zero are the metabolic ones.
* `TauCeti.ModuleWithInvolution.EvenSymmetricWittGroup.toSymmetricWittGroup_injective`: for values
  in an invertible module over a Prüfer domain, the Witt group of even forms embeds into the
  symmetric Witt group.

## References

* J. Milnor and D. Husemoller, *Symmetric Bilinear Forms*, Chapter I.
-/

public section

noncomputable section

universe u v

namespace TauCeti.ModuleWithInvolution

variable {S : Type u} [CommRing S] {N : Type v} [AddCommGroup N] [Module S N]

namespace NonsingularSymmetricForm

/-! ### The bilinear form of a nonsingular symmetric form -/

section ToBilin

variable (X Y : (trivial S N).NonsingularSymmetricForm) (i : N →ₗ[S] S)

/-- The bilinear form `(x, y) ↦ i (b(x, y))` given by a nonsingular symmetric form `b` with values
in `N` and a linear map `i : N → S`. -/
def toBilin : LinearMap.BilinForm S X.carrier :=
  LinearMap.mk₂ S (fun x y ↦ i (X.form x y)) (by simp) (by simp) (by simp) (by simp)

/-- The values of the bilinear form of a nonsingular symmetric form. -/
@[simp]
theorem toBilin_apply (x y : X.carrier) : X.toBilin i x y = i (X.form x y) :=
  LinearMap.mk₂_apply ..

/-- The bilinear form of a nonsingular symmetric form is symmetric. -/
theorem isSymm_toBilin : (X.toBilin i).IsSymm where
  eq x y := by
    simpa using congrArg i (apply_eq_apply_swap_of_formTranspose_eq X.formTranspose_form x y)

/-- The bilinear form of the negative of a form is the negative. -/
@[simp]
theorem toBilin_neg : (-X).toBilin i = -X.toBilin i :=
  LinearMap.ext₂ fun x y ↦ by
    rw [toBilin_apply, neg_form_apply, map_neg, LinearMap.neg_apply, LinearMap.neg_apply,
      toBilin_apply]

/-- The bilinear form of an orthogonal sum is the orthogonal sum of the bilinear forms. -/
@[simp]
theorem toBilin_orthogonalSum :
    (X.orthogonalSum Y).toBilin i = (X.toBilin i).prod (Y.toBilin i) :=
  LinearMap.ext₂ fun x y ↦ by
    rw [toBilin_apply, orthogonalSum_form_apply, map_add, LinearMap.BilinForm.prod_apply,
      toBilin_apply, toBilin_apply]

variable {X Y i}

/-- If the coefficients embed into the base ring, then a nonsingular symmetric form is metabolic if
and only if its bilinear form has a Lagrangian. -/
theorem isMetabolic_iff_exists_isLagrangian_toBilin (hi : Function.Injective i) :
    IsMetabolic X ↔ ∃ L, (X.toBilin i).IsLagrangian L :=
  isMetabolic_iff.trans <| exists_congr fun _ ↦
    (isLagrangian_iff_of_apply_eq (X.isSymm_toBilin i).isRefl i hi (X.toBilin_apply i)).symm

/-- If the coefficients embed into the base ring, then two nonsingular symmetric forms are isometric
if and only if their bilinear forms are equivalent. -/
theorem isIsometric_iff_equivalent_toBilin (hi : Function.Injective i) :
    IsIsometric X Y ↔ LinearMap.BilinForm.Equivalent (X.toBilin i) (Y.toBilin i) := by
  rw [isIsometric_iff]
  refine ⟨fun ⟨g, hg⟩ ↦ ⟨⟨g, fun x y ↦ ?_⟩⟩, fun ⟨g⟩ ↦ ⟨g.toLinearEquiv, fun x y ↦ hi ?_⟩⟩
  · simp [hg]
  · simpa only [toBilin_apply, LinearMap.BilinForm.IsometryEquiv.coe_toLinearEquiv] using
      g.map_app y x

end ToBilin

/-! ### Perfect symmetric bilinear forms -/

section OfBilin

/-- For a nonsingular symmetric form with values in the base ring, the bilinear form is a perfect
pairing. -/
instance isPerfPair_toBilin_id (X : (trivial S S).NonsingularSymmetricForm) :
    (X.toBilin LinearMap.id).IsPerfPair := by
  have h : X.toBilin LinearMap.id =
      (X.form.trans (formDualEquivDual X.carrier (secondAction_trivial S S))).toLinearMap :=
    LinearMap.ext₂ fun x y ↦ by simp
  refine .of_bijective _ ?_
  rw [h]
  exact LinearEquiv.bijective _

variable {P : Type u} [AddCommGroup P] [Module S P] [Module.Finite S P] [Module.Projective S P]

/-- The nonsingular symmetric form given by a perfect symmetric bilinear form on a finitely
generated projective module. -/
-- The body is exposed because the type of `form` depends on `carrier`, and implicitly reducible as
-- for `orthogonalSum`.
@[expose, implicit_reducible] def ofBilin (B : LinearMap.BilinForm S P) [B.IsPerfPair]
    (hB : B.IsSymm) : (trivial S S).NonsingularSymmetricForm where
  carrier := .of S P
  finite := inferInstanceAs (Module.Finite S P)
  projective := inferInstanceAs (Module.Projective S P)
  form := B.toPerfPair.trans (formDualEquivDual P (secondAction_trivial S S)).symm
  formTranspose_form := LinearMap.ext fun x ↦ FormDual.ext fun y ↦ by simp [hB.eq y x]

variable (B : LinearMap.BilinForm S P) [B.IsPerfPair] (hB : B.IsSymm)

/-- The underlying module of the form given by a bilinear form on `P` is `P`. -/
-- Not a `simp` lemma: rewriting the module inside `(ofBilin B hB).form x y` would prevent
-- `ofBilin_form_apply` from applying. The same holds for `unit_carrier`.
theorem ofBilin_carrier : (ofBilin B hB).carrier = .of S P :=
  rfl

/-- The form given by a bilinear form `B` is `x ↦ B x`. -/
theorem ofBilin_form :
    (ofBilin B hB).form =
      B.toPerfPair.trans (formDualEquivDual P (secondAction_trivial S S)).symm :=
  rfl

/-- The values of the form given by a bilinear form. -/
@[simp]
theorem ofBilin_form_apply (x y : P) : (ofBilin B hB).form x y = B x y := by
  rw [ofBilin_form, LinearEquiv.trans_apply]
  exact (formDualEquivDual_symm_apply ..).trans (B.toPerfPair_apply x y)

/-- A perfect symmetric bilinear form is recovered from its nonsingular symmetric form. -/
@[simp]
theorem toBilin_ofBilin : (ofBilin B hB).toBilin LinearMap.id = B :=
  LinearMap.ext₂ fun x y ↦ by
    rw [toBilin_apply, LinearMap.id_apply, ofBilin_form_apply]

variable (S) in
/-- The form `⟨1⟩` on the base ring: the multiplication `(x, y) ↦ x * y`. -/
-- The body is exposed for the same reason as that of `ofBilin`.
@[expose, implicit_reducible] def unit : (trivial S S).NonsingularSymmetricForm :=
  ofBilin (LinearMap.mul S S) ⟨mul_comm⟩

variable (S) in
/-- The underlying module of `⟨1⟩` is the base ring. -/
theorem unit_carrier : (unit S).carrier = .of S S :=
  rfl

variable (S) in
/-- The form `⟨1⟩` has rank one. -/
@[simp]
theorem finrank_unit : Module.finrank S (unit S).carrier = 1 := by
  rw [unit_carrier]
  rcases subsingleton_or_nontrivial S with _ | _
  · exact Module.finrank_subsingleton
  · exact Module.finrank_self S

/-- The values of the form `⟨1⟩`. -/
@[simp]
theorem unit_form_apply (x y : S) : (unit S).form x y = x * y :=
  ofBilin_form_apply _ ⟨mul_comm⟩ x y

variable (S) in
/-- The form `⟨1⟩` is even if and only if `1` is divisible by two. -/
@[simp]
theorem isEven_unit_iff : (unit S).IsEven ↔ Even (1 : S) := by
  refine isEven_trivial_iff.trans ⟨fun h ↦ ?_, fun h (x : S) ↦ ?_⟩
  · simpa using h (1 : S)
  · simpa using h.mul_right (x * x)

variable (S) in
/-- The bilinear form of `⟨1⟩` is the multiplication of the base ring. -/
@[simp]
theorem toBilin_unit : (unit S).toBilin LinearMap.id = LinearMap.mul S S :=
  toBilin_ofBilin _ ⟨mul_comm⟩

end OfBilin

/-! ### Cancellation of metabolic forms -/

section Cancellation

variable [IsDomain S] [IsPruferDomain S] [Module.Invertible S N]
  {X Y : (trivial S N).NonsingularSymmetricForm}

/-- **Cancellation of metabolic forms** with values in an invertible module over a Prüfer domain: an
orthogonal sum with a metabolic form is metabolic if and only if the other summand is. -/
theorem isMetabolic_orthogonalSum_iff_left (hY : IsMetabolic Y) :
    IsMetabolic (X.orthogonalSum Y) ↔ IsMetabolic X := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.orthogonalSum hY⟩
  obtain ⟨I, ⟨e⟩⟩ := Module.Invertible.exists_linearEquiv_ideal S N
  have hi : Function.Injective (I.subtype ∘ₗ e.toLinearMap) := I.subtype_injective.comp e.injective
  rw [isMetabolic_iff_exists_isLagrangian_toBilin hi] at h hY ⊢
  rw [toBilin_orthogonalSum] at h
  exact LinearMap.BilinForm.exists_isLagrangian_of_exists_isLagrangian_prod
    (Y.isSymm_toBilin _) h hY

end Cancellation

end NonsingularSymmetricForm

open NonsingularSymmetricForm

variable [IsDomain S] [IsPruferDomain S] [Module.Invertible S N]
  {X : (trivial S N).NonsingularSymmetricForm}

/-- Over a Prüfer domain, a symmetric form with values in an invertible module has class zero in the
symmetric Witt group if and only if it is metabolic. -/
theorem SymmetricWittGroup.mk_eq_zero_iff_isMetabolic :
    SymmetricWittGroup.mk X = 0 ↔ IsMetabolic X := by
  refine ⟨fun h ↦ ?_, mk_eq_zero_of_isMetabolic⟩
  obtain ⟨A, hA, hXA⟩ := mk_eq_zero_iff.1 h
  exact (isMetabolic_orthogonalSum_iff_left hA).1 hXA

namespace EvenSymmetricWittGroup

/-- Over a Prüfer domain, an even form with values in an invertible module has class zero in the
Witt group of even forms if and only if it is metabolic. -/
theorem mk_eq_zero_iff_isMetabolic (hX : X.IsEven) : mk X hX = 0 ↔ IsMetabolic X := by
  refine ⟨fun h ↦ SymmetricWittGroup.mk_eq_zero_iff_isMetabolic.1 ?_, mk_eq_zero_of_isMetabolic hX⟩
  rw [← toSymmetricWittGroup_mk hX, h, map_zero]

variable (S N) in
/-- Over a Prüfer domain, **the Witt group of even forms embeds into the symmetric Witt group**, for
the identity involution of an invertible module. -/
theorem toSymmetricWittGroup_injective :
    Function.Injective (toSymmetricWittGroup (trivial S N)) :=
  (injective_iff_map_eq_zero _).2 fun x hx ↦ by
    induction x with | mk X hX =>
    rw [toSymmetricWittGroup_mk, SymmetricWittGroup.mk_eq_zero_iff_isMetabolic] at hx
    exact mk_eq_zero_of_isMetabolic hX hx

end EvenSymmetricWittGroup

end TauCeti.ModuleWithInvolution
