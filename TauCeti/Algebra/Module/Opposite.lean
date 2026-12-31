/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Opposite
public import Mathlib.Algebra.Algebra.Tower
-- `Module.Projective` and `Module.Finite` occur in the statements of
-- `TauCeti.projective_op_algebraMap_iff` and `TauCeti.finite_op_algebraMap_iff`.
public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.Finiteness.Defs
-- `Module.Finite.of_surjective` for semilinear maps is used in a proof below.
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Modules over opposite algebras

For an `R`-algebra `A`, a module over `Aᵐᵒᵖ` is a right `A`-module. Inverse right
multiplication gives a homomorphism from `Aˣ` to its `R`-linear endomorphisms. This turns
the right action into a left action of units, as used in balanced tensor constructions.

A left `A`-module is also a module over the double opposite `Aᵐᵒᵖᵐᵒᵖ`, by `TauCeti.opOpModule`. This
is the form in which results about right modules, applied with `Aᵐᵒᵖ` in place of `A`, reach left
`A`-modules. It is not a global instance, and `TauCeti.opOpSemilinearEquiv` transports module
properties along the identity map.

A ring isomorphism `e : A ≃+* B` is a semilinear equivalence of the right regular modules over the
isomorphism `Aᵐᵒᵖ ≃+* Bᵐᵒᵖ` it induces (`RingEquiv.toOpSemilinearEquiv`), so right ideals and
their quotients can be transported along it with Mathlib's `Submodule.map` and
`Submodule.Quotient.equiv`.

An algebra `S` over a commutative semiring `R` is semilinearly equivalent to `Sᵐᵒᵖ`, as a module
over `Rᵐᵒᵖ` through `algebraMap R S`, along `R ≃+* Rᵐᵒᵖ` (`TauCeti.Algebra.opSemilinearEquiv`),
because `algebraMap R S` is central. So `S` is finite, respectively projective, as a right
`R`-module exactly when it is as a left `R`-module (`TauCeti.finite_op_algebraMap_iff`,
`TauCeti.projective_op_algebraMap_iff`); restriction of scalars along `algebraMap` then applies to
right modules whenever it applies to left modules.

`TauCeti.OppositeBimodule` interchanges the left and right actions over the opposite base.
Its left action is the original right action, and its right action is the original left
action transported through the double-opposite equivalence.

## Source

The opposite bimodule construction is adapted from the unpublished
`DGAInfinity-11.1-remaining-milestones` formalisation by The Tau Ceti contributors,
stage 07 (`07-opposite-and-handedness.patch`, Git tree
`ad7fc35852ca0d6fa68f4434d8340adbded12535`).
-/

public section

namespace TauCeti

open MulOpposite

variable (R A M : Type*) [CommSemiring R] [Semiring A] [Algebra R A]
  [AddCommMonoid M] [Module R M] [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M]

/-- Units of an algebra act on a right module by inverse right multiplication. -/
def inverseRightAction : Aˣ →* Module.End R M where
  toFun d := Algebra.lsmul R R M (op (↑d⁻¹ : A))
  map_one' := by ext m; simp
  map_mul' d e := by
    ext m
    simp only [mul_inv_rev, Units.val_mul, Algebra.lsmul_apply,
      mul_apply_eq_comp, op_mul, mul_smul]

/-- The left action of a unit is right multiplication by its inverse. -/
@[simp]
theorem inverseRightAction_apply (d : Aˣ) (m : M) :
    inverseRightAction R A M d m = op (↑d⁻¹ : A) • m := (rfl)

section OpOp

/-- A left `A`-module, seen as a module over the double opposite `Aᵐᵒᵖᵐᵒᵖ`. -/
abbrev opOpModule (A N : Type*) [Semiring A] [AddCommMonoid N] [Module A N] : Module Aᵐᵒᵖᵐᵒᵖ N :=
  Module.compHom N (RingEquiv.opOp A).symm.toRingHom

attribute [local instance] opOpModule RingHomInvPair.of_ringEquiv

/-- An element of the double opposite `Aᵐᵒᵖᵐᵒᵖ` acts on a left `A`-module as the underlying element
of `A`. -/
@[simp]
theorem _root_.MulOpposite.opOpModule_smul {A N : Type*} [Semiring A] [AddCommMonoid N]
    [Module A N] (a : Aᵐᵒᵖᵐᵒᵖ) (n : N) : a • n = a.unop.unop • n :=
  rfl

/-- The action of `Aᵐᵒᵖᵐᵒᵖ` on a left `A`-module is compatible with the action of the base. -/
theorem isScalarTower_opOpModule {R A N : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    [AddCommMonoid N] [Module R N] [Module A N] [IsScalarTower R A N] :
    IsScalarTower R Aᵐᵒᵖᵐᵒᵖ N :=
  IsScalarTower.of_algebraMap_smul fun r x => algebraMap_smul A r x

/-- An action commuting with the `A`-action also commutes with the double-opposite action
given by `opOpModule`. -/
theorem smulCommClass_opOpModule {A T N : Type*} [Semiring A] [AddCommMonoid N]
    [Module A N] [SMul T N] [SMulCommClass A T N] : SMulCommClass T Aᵐᵒᵖᵐᵒᵖ N :=
  ⟨fun t a n ↦ (smul_comm a.unop.unop t n).symm⟩

/-- A left `A`-module is semilinearly identified with itself over the double opposite `Aᵐᵒᵖᵐᵒᵖ`. -/
def opOpSemilinearEquiv {A N : Type*} [Semiring A] [AddCommMonoid N] [Module A N] :
    N ≃ₛₗ[RingHomClass.toRingHom (RingEquiv.opOp A)] N :=
  { Equiv.refl N with
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

@[simp]
theorem opOpSemilinearEquiv_apply {A N : Type*} [Semiring A] [AddCommMonoid N] [Module A N]
    (x : N) : opOpSemilinearEquiv (A := A) x = x :=
  (rfl)

@[simp]
theorem opOpSemilinearEquiv_symm_apply {A N : Type*} [Semiring A] [AddCommMonoid N] [Module A N]
    (x : N) : (opOpSemilinearEquiv (A := A)).symm x = x :=
  (rfl)

end OpOp

universe u v w

/-- The bimodule over the opposite base obtained by interchanging the two actions. -/
@[expose] def OppositeBimodule (_k : Type u) (_S : Type v) (V : Type w) := V

namespace OppositeBimodule

variable (k : Type u) (S : Type v) (V : Type w)

local notation "O" => OppositeBimodule k S

instance [AddCommMonoid V] : AddCommMonoid (O V) := inferInstanceAs (AddCommMonoid V)
instance [AddCommGroup V] : AddCommGroup (O V) := inferInstanceAs (AddCommGroup V)

/-- The additive equivalence from an opposite bimodule to its original carrier. -/
def carrierAddEquiv [AddCommMonoid V] : O V ≃+ V := AddEquiv.refl V

instance [Semiring k] [AddCommMonoid V] [Module k V] : Module k (O V) :=
  inferInstanceAs (Module k V)

section Ground

variable [AddCommMonoid V] [Semiring k] [Module k V]

/-- Identifying the additive carriers preserves the ground action. -/
@[simp]
theorem carrierAddEquiv_smul (r : k) (v : O V) :
    carrierAddEquiv k S V (r • v) = r • carrierAddEquiv k S V v := (rfl)

/-- The identity on underlying vectors, bundled over the ground semiring. -/
def of : V ≃ₗ[k] O V := LinearEquiv.refl k V

/-- Applying the additive carrier equivalence after `of` recovers the original vector. -/
@[simp]
theorem carrierAddEquiv_of (v : V) : carrierAddEquiv k S V (of k S V v) = v := (rfl)

/-- The inverse additive carrier equivalence agrees with the ground-linear identification. -/
theorem carrierAddEquiv_symm_apply (v : V) :
    (carrierAddEquiv k S V).symm v = of k S V v := (rfl)

/-- Applying the ground-linear identification after the carrier equivalence recovers the opposite
vector. -/
@[simp]
theorem of_carrierAddEquiv (v : O V) : of k S V (carrierAddEquiv k S V v) = v := by
  rw [← carrierAddEquiv_symm_apply, AddEquiv.symm_apply_apply]

/-- The inverse ground-linear identification agrees with the additive carrier equivalence. -/
@[simp]
theorem of_symm_apply (v : O V) : (of k S V).symm v = carrierAddEquiv k S V v := (rfl)

end Ground

section Actions

variable [Semiring S] [AddCommMonoid V]

instance [Module Sᵐᵒᵖ V] : Module Sᵐᵒᵖ (O V) := inferInstanceAs (Module Sᵐᵒᵖ V)
instance [Module S V] : Module Sᵐᵒᵖᵐᵒᵖ (O V) := opOpModule S V

/-- The opposite bimodule's left action becomes the original right action on its carrier. -/
@[simp]
theorem carrierAddEquiv_op_smul [Module Sᵐᵒᵖ V] (s : Sᵐᵒᵖ) (v : O V) :
    carrierAddEquiv k S V (s • v) = s • carrierAddEquiv k S V v := (rfl)

/-- The opposite bimodule's right action becomes the original left action on its carrier. -/
@[simp]
theorem carrierAddEquiv_opOp_smul [Module S V] (s : Sᵐᵒᵖᵐᵒᵖ) (v : O V) :
    carrierAddEquiv k S V (s • v) = s.unop.unop • carrierAddEquiv k S V v := (rfl)

section Tower

variable [CommSemiring k] [Algebra k S] [Module k V]

instance [Module Sᵐᵒᵖ V] [IsScalarTower k Sᵐᵒᵖ V] : IsScalarTower k Sᵐᵒᵖ (O V) :=
  inferInstanceAs (IsScalarTower k Sᵐᵒᵖ V)

instance [Module S V] [IsScalarTower k S V] : IsScalarTower k Sᵐᵒᵖᵐᵒᵖ (O V) :=
  isScalarTower_opOpModule (N := V)

end Tower

instance [Module S V] [Module Sᵐᵒᵖ V] [SMulCommClass S Sᵐᵒᵖ V] :
    SMulCommClass Sᵐᵒᵖ Sᵐᵒᵖᵐᵒᵖ (O V) :=
  @smulCommClass_opOpModule S Sᵐᵒᵖ V _ _ _ inferInstance inferInstance

section GroundAction

variable [Semiring k] [Module k V]

instance [Module Sᵐᵒᵖ V] [SMulCommClass Sᵐᵒᵖ k V] : SMulCommClass Sᵐᵒᵖ k (O V) :=
  inferInstanceAs (SMulCommClass Sᵐᵒᵖ k V)

instance [Module S V] [SMulCommClass S k V] : SMulCommClass Sᵐᵒᵖᵐᵒᵖ k (O V) :=
  ⟨fun a r v ↦ smul_comm (α := V) a.unop.unop r v⟩

@[simp]
theorem of_smul [Module S V] (s : S) (v : V) :
    of k S V (s • v) = op (op s) • of k S V v := (rfl)

@[simp]
theorem of_op_smul [Module Sᵐᵒᵖ V] (s : S) (v : V) :
    of k S V (op s • v) = op s • of k S V v := (rfl)

end GroundAction
end Actions

end OppositeBimodule

end TauCeti

namespace RingEquiv

variable {A B : Type*} [Semiring A] [Semiring B]

/-- A ring isomorphism `e : A ≃+* B` as a semilinear equivalence of right regular modules: it is
semilinear over the induced isomorphism `Aᵐᵒᵖ ≃+* Bᵐᵒᵖ` of opposite rings, since
`e (x * a) = e x * e a`. This is the right-handed counterpart of Mathlib's
`RingEquiv.toSemilinearEquiv`. -/
def toOpSemilinearEquiv (e : A ≃+* B) :
    haveI := RingHomInvPair.of_ringEquiv (RingEquiv.op e)
    haveI := RingHomInvPair.of_ringEquiv_symm (RingEquiv.op e)
    A ≃ₛₗ[(RingEquiv.op e : Aᵐᵒᵖ →+* Bᵐᵒᵖ)] B :=
  haveI := RingHomInvPair.of_ringEquiv (RingEquiv.op e)
  haveI := RingHomInvPair.of_ringEquiv_symm (RingEquiv.op e)
  { e with map_smul' := fun a x ↦ e.map_mul x a.unop }

@[simp]
theorem toOpSemilinearEquiv_apply (e : A ≃+* B) (x : A) : e.toOpSemilinearEquiv x = e x :=
  (rfl)

@[simp]
theorem toOpSemilinearEquiv_symm_apply (e : A ≃+* B) (y : B) :
    e.toOpSemilinearEquiv.symm y = e.symm y :=
  (rfl)

end RingEquiv

namespace TauCeti

section Algebra

variable (R S : Type*) [CommSemiring R] [Semiring S] [Algebra R S]

/-- An algebra `S` over a commutative semiring `R`, as an `R`-module, is `Sᵐᵒᵖ` as an
`Rᵐᵒᵖ`-module through `algebraMap R S`, along the identification `R ≃+* Rᵐᵒᵖ`: `algebraMap R S`
is central. -/
def Algebra.opSemilinearEquiv :
    letI := (RingHom.op (algebraMap R S)).toModule
    haveI := RingHomInvPair.of_ringEquiv (RingEquiv.toOpposite R)
    haveI := RingHomInvPair.of_ringEquiv_symm (RingEquiv.toOpposite R)
    S ≃ₛₗ[(RingEquiv.toOpposite R : R →+* Rᵐᵒᵖ)] Sᵐᵒᵖ :=
  letI := (RingHom.op (algebraMap R S)).toModule
  haveI := RingHomInvPair.of_ringEquiv (RingEquiv.toOpposite R)
  haveI := RingHomInvPair.of_ringEquiv_symm (RingEquiv.toOpposite R)
  { MulOpposite.opAddEquiv with
    map_smul' := fun r s ↦ by
      simp [RingHom.toModule_smul, Algebra.smul_def, Algebra.commutes] }

/-- `TauCeti.Algebra.opSemilinearEquiv` sends `s` to `MulOpposite.op s`. -/
@[simp]
theorem Algebra.opSemilinearEquiv_apply (s : S) :
    letI := (RingHom.op (algebraMap R S)).toModule
    haveI := RingHomInvPair.of_ringEquiv (RingEquiv.toOpposite R)
    haveI := RingHomInvPair.of_ringEquiv_symm (RingEquiv.toOpposite R)
    Algebra.opSemilinearEquiv R S s = MulOpposite.op s :=
  (rfl)

/-- The inverse of `TauCeti.Algebra.opSemilinearEquiv` sends `s` to `MulOpposite.unop s`. -/
@[simp]
theorem Algebra.opSemilinearEquiv_symm_apply (s : Sᵐᵒᵖ) :
    letI := (RingHom.op (algebraMap R S)).toModule
    haveI := RingHomInvPair.of_ringEquiv (RingEquiv.toOpposite R)
    haveI := RingHomInvPair.of_ringEquiv_symm (RingEquiv.toOpposite R)
    (Algebra.opSemilinearEquiv R S).symm s = MulOpposite.unop s :=
  (rfl)

variable {R S}

/-- An `R`-algebra `S` over a commutative semiring `R` is finite as a right `R`-module exactly when
it is finite as an `R`-module. -/
theorem finite_op_algebraMap_iff :
    (letI := (RingHom.op (algebraMap R S)).toModule; Module.Finite Rᵐᵒᵖ Sᵐᵒᵖ) ↔
      Module.Finite R S := by
  let := (RingHom.op (algebraMap R S)).toModule
  have := RingHomInvPair.of_ringEquiv (RingEquiv.toOpposite R)
  have := RingHomInvPair.of_ringEquiv_symm (RingEquiv.toOpposite R)
  exact ⟨fun _ ↦ .of_surjective (Algebra.opSemilinearEquiv R S).symm.toLinearMap
      (Algebra.opSemilinearEquiv R S).symm.surjective,
    fun _ ↦ .of_surjective (Algebra.opSemilinearEquiv R S).toLinearMap
      (Algebra.opSemilinearEquiv R S).surjective⟩

/-- An `R`-algebra `S` over a commutative semiring `R` is projective as a right `R`-module exactly
when it is projective as an `R`-module. -/
theorem projective_op_algebraMap_iff :
    (letI := (RingHom.op (algebraMap R S)).toModule; Module.Projective Rᵐᵒᵖ Sᵐᵒᵖ) ↔
      Module.Projective R S := by
  let := (RingHom.op (algebraMap R S)).toModule
  have := RingHomInvPair.of_ringEquiv (RingEquiv.toOpposite R)
  have := RingHomInvPair.of_ringEquiv_symm (RingEquiv.toOpposite R)
  exact ⟨fun _ ↦ .of_equiv (Algebra.opSemilinearEquiv R S).symm,
    fun _ ↦ .of_equiv (Algebra.opSemilinearEquiv R S)⟩

end Algebra

end TauCeti
