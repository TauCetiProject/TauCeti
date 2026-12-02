/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.RingInvo

/-!
# Modules with involution and their invertibility

Hermitian K-theory of a ring `R` takes its coefficients in a *module with involution*: an
abelian group `M` with two commuting left `R`-actions, that is an `R ⊗ R`-module, together with an
additive involution `J` exchanging them, `J ((r ⊗ s) • m) = (s ⊗ r) • J m`. It is *invertible*
when it is finitely generated projective and the map `R → Hom_R(M₁, M₂)` sending `1` to `J` is
bijective, where `M₁` and `M₂` are `M` with the first and the second action.

Since `J` is an involution exchanging the actions, the second action is determined by the first:
`(1 ⊗ s) • m = J ((s ⊗ 1) • J m)`. We therefore record a module with involution as an `R`-module
`M` (the first action) with an additive involution `J` such that `s ⋆ m := J (s • J m)` commutes
with the given action (`TauCeti.ModuleWithInvolution`). This is equivalent to the `R ⊗ R`-module
description: the second action is `TauCeti.ModuleWithInvolution.secondAction`, and `J` exchanges
the two actions (`TauCeti.ModuleWithInvolution.apply_smul_secondAction`). Because `J` is an
isomorphism `M₁ ≅ M₂`, finite generation and projectivity for one action are equivalent to those
for the other, and composing with `J` identifies `Hom_R(M₁, M₂)` with `End_R(M₁)`, carrying
`r ↦ r • J` to the second action. So invertibility says that `M` is finitely generated projective
and that the second action is a bijection `R → End_R(M)`
(`TauCeti.ModuleWithInvolution.IsInvertible`).

## Main definitions

* `TauCeti.ModuleWithInvolution R M`: a module with involution over `R` on the `R`-module `M`.
* `TauCeti.ModuleWithInvolution.secondAction`: the second action, as a ring homomorphism
  `R →+* Module.End R M`.
* `TauCeti.ModuleWithInvolution.IsInvertible`: invertibility.
* The sign twist `-J`, with the same actions and the negated involution; `-(-J) = J`.
* `TauCeti.ModuleWithInvolution.Equiv`: `R`-linear equivalences commuting with the involutions.
* `TauCeti.Antistructure R`: an antistructure on `R` in the sense of Wall, also called an
  `ε`-involution: a ring isomorphism `σ` from `R` to `Rᵐᵒᵖ` and a unit `ε` with
  `σ (σ r) = ε r ε⁻¹` and `σ ε = ε⁻¹`.
* `TauCeti.Antistructure.toModuleWithInvolution`: the module with involution `R(ε)` of an
  antistructure, with `(r ⊗ s) • x = r x (σ s)` and `J x = ε⁻¹ (σ x)`.
* `TauCeti.ModuleWithInvolution.trivial`: a module over a commutative ring with the identity
  involution.

## Main results

* `TauCeti.Antistructure.isInvertible_toModuleWithInvolution`: `R(ε)` is invertible.
* `TauCeti.Antistructure.toModuleWithInvolution_neg`: `R(-ε)` is the sign twist of `R(ε)`. With
  `TauCeti.Antistructure.toModuleWithInvolution_ofRingInvo_id`, over a commutative ring with the
  identity involution `R(1)` is `R` with the identity involution and `R(-1)` is its sign twist.
* `TauCeti.ModuleWithInvolution.isInvertible_trivial`: an invertible module (a line) over a
  commutative ring is invertible with the identity involution.
* `TauCeti.ModuleWithInvolution.not_isInvertible_of_subsingleton`: over a nontrivial ring the zero
  module is never invertible.
* `TauCeti.ModuleWithInvolution.neg_eq_self_of_two_eq_zero`: over a ring in which `2 = 0` the sign
  twist does nothing.

## Implementation notes

The convention `J x = ε⁻¹ (σ x)` for `R(ε)` matters when `ε` is not central: the variant
`x ↦ ε (σ x)` squares to `x ↦ ε² x ε⁻²`, which is not the identity unless `ε²` is central.

## References

* B. Calmès, E. Dotto, Y. Harpaz, F. Hebestreit, M. Land, K. Moi, D. Nardin, T. Nikolaus,
  W. Steimle, *Hermitian K-theory for stable ∞-categories I: Foundations*, Definitions 4.2.2 and
  4.2.4.
* B. Calmès, E. Dotto, Y. Harpaz, F. Hebestreit, M. Land, K. Moi, D. Nardin, T. Nikolaus,
  W. Steimle, *Hermitian K-theory for stable ∞-categories III: Grothendieck–Witt groups of
  rings*, Definition R.1 and Example R.2.
* C. T. C. Wall, *On the axiomatic foundations of the theory of Hermitian forms*, Proc. Cambridge
  Philos. Soc. 67 (1970), 243–250.
-/

public section

open MulOpposite

namespace TauCeti

/-! ### Modules with involution -/

/-- A module with involution over a ring `R` on the `R`-module `M`: an additive involution `J` of
`M` such that the second action `s ⋆ m := J (s • J m)` commutes with the given action of `R`.
Equivalently, `M` is an `R ⊗ R`-module, whose first factor acts through the given action and whose
second factor acts through `⋆`, and `J` exchanges the two factors. -/
structure ModuleWithInvolution (R : Type*) (M : Type*) [Semiring R] [AddCommMonoid M]
    [Module R M] where
  /-- The involution, as an additive map. -/
  toAddMonoidHom : M →+ M
  involutive' : Function.Involutive toAddMonoidHom
  smul_comm' (r s : R) (m : M) :
    toAddMonoidHom (s • toAddMonoidHom (r • m)) = r • toAddMonoidHom (s • toAddMonoidHom m)

namespace ModuleWithInvolution

section Semiring

variable {R M N P : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N] [AddCommMonoid P] [Module R P]

instance : FunLike (ModuleWithInvolution R M) M M where
  coe J := J.toAddMonoidHom
  coe_injective := by
    rintro ⟨J, _, _⟩ ⟨K, _, _⟩ h
    congr
    exact DFunLike.coe_injective h

instance : AddMonoidHomClass (ModuleWithInvolution R M) M M where
  map_add J := J.toAddMonoidHom.map_add
  map_zero J := J.toAddMonoidHom.map_zero

variable (J : ModuleWithInvolution R M) (K : ModuleWithInvolution R N)
  (L : ModuleWithInvolution R P)

@[ext]
theorem ext {J K : ModuleWithInvolution R M} (h : ∀ m, J m = K m) : J = K :=
  DFunLike.ext _ _ h

@[simp]
theorem coe_toAddMonoidHom : ⇑J.toAddMonoidHom = J :=
  (rfl)

@[simp]
theorem coe_mk (f : M →+ M) (h₁ h₂) : ⇑(⟨f, h₁, h₂⟩ : ModuleWithInvolution R M) = f :=
  (rfl)

theorem involutive : Function.Involutive J :=
  J.involutive'

@[simp]
theorem apply_apply (m : M) : J (J m) = m :=
  J.involutive m

theorem bijective : Function.Bijective J :=
  J.involutive.bijective

theorem apply_injective : Function.Injective J :=
  J.involutive.injective

@[simp]
theorem apply_inj {m m' : M} : J m = J m' ↔ m = m' :=
  J.apply_injective.eq_iff

/-- The second action of `R` on a module with involution, `s ⋆ m = J (s • J m)`, as a ring
homomorphism into the `R`-linear endomorphisms for the first action. -/
def secondAction : R →+* Module.End R M where
  toFun s :=
    { toFun m := J (s • J m)
      map_add' m m' := by simp
      map_smul' r m := J.smul_comm' r s m }
  map_one' := by ext; simp
  map_mul' s s' := by ext; simp [mul_smul]
  map_zero' := by ext; simp
  map_add' s s' := by ext; simp [add_smul]

theorem secondAction_apply (s : R) (m : M) : J.secondAction s m = J (s • J m) :=
  (rfl)

/-- The involution carries the first action to the second. -/
@[simp]
theorem apply_smul (r : R) (m : M) : J (r • m) = J.secondAction r (J m) := by
  rw [secondAction_apply, apply_apply]

/-- The involution carries the second action to the first. -/
@[simp]
theorem apply_secondAction (r : R) (m : M) : J (J.secondAction r m) = r • J m := by
  rw [secondAction_apply, apply_apply]

/-- The involution exchanges the two factors of the `R ⊗ R`-action:
`J ((r ⊗ s) • m) = (s ⊗ r) • J m`. -/
theorem apply_smul_secondAction (r s : R) (m : M) :
    J (r • J.secondAction s m) = s • J.secondAction r (J m) := by
  rw [apply_smul, apply_secondAction, map_smul]

/-- A module with involution over `R` is *invertible* if it is finitely generated projective and
the second action is a bijection from `R` onto the `R`-linear endomorphisms of `M`. Composing
with the involution, the second condition says that the map `R → Hom_R(M₁, M₂)` sending `1`
to `J`, from `M` with the first action to `M` with the second, is bijective. -/
structure IsInvertible : Prop where
  finite : Module.Finite R M
  projective : Module.Projective R M
  bijective_secondAction : Function.Bijective J.secondAction

theorem isInvertible_iff : J.IsInvertible ↔
    Module.Finite R M ∧ Module.Projective R M ∧ Function.Bijective J.secondAction :=
  ⟨fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

/-- Over a nontrivial ring, a module with involution on the zero module is not invertible: `R`
does not embed in `End_R(0) = 0`. -/
theorem not_isInvertible_of_subsingleton [Nontrivial R] [Subsingleton M] : ¬J.IsInvertible :=
  fun h ↦ zero_ne_one <| h.bijective_secondAction.injective <| Subsingleton.elim _ _

/-! ### Equivalences -/

/-- An equivalence of modules with involution: an `R`-linear equivalence commuting with the
involutions. It is then also linear for the second actions
(`TauCeti.ModuleWithInvolution.Equiv.map_secondAction`). -/
structure Equiv where
  /-- The underlying `R`-linear equivalence. -/
  toLinearEquiv : M ≃ₗ[R] N
  map_involution' (m : M) : toLinearEquiv (J m) = K (toLinearEquiv m)

namespace Equiv

variable {J K L}

instance : EquivLike (J.Equiv K) M N where
  coe e := e.toLinearEquiv
  inv e := e.toLinearEquiv.symm
  left_inv e := e.toLinearEquiv.left_inv
  right_inv e := e.toLinearEquiv.right_inv
  coe_injective' := by
    rintro ⟨e, _⟩ ⟨e', _⟩ h _
    congr
    exact DFunLike.coe_injective h

instance : SemilinearEquivClass (J.Equiv K) (RingHom.id R) M N where
  map_add e := e.toLinearEquiv.map_add
  map_smulₛₗ e := e.toLinearEquiv.map_smul

@[ext]
theorem ext {e e' : J.Equiv K} (h : ∀ m, e m = e' m) : e = e' :=
  DFunLike.ext _ _ h

@[simp]
theorem coe_toLinearEquiv (e : J.Equiv K) : ⇑e.toLinearEquiv = e :=
  (rfl)

@[simp]
theorem map_involution (e : J.Equiv K) (m : M) : e (J m) = K (e m) :=
  e.map_involution' m

@[simp]
theorem map_secondAction (e : J.Equiv K) (r : R) (m : M) :
    e (J.secondAction r m) = K.secondAction r (e m) := by
  rw [secondAction_apply, secondAction_apply, map_involution, map_smul, map_involution]

variable (J) in
/-- The identity equivalence of a module with involution. -/
@[refl]
def refl : J.Equiv J where
  toLinearEquiv := LinearEquiv.refl R M
  map_involution' _ := rfl

@[simp]
theorem refl_apply (m : M) : refl J m = m :=
  (rfl)

/-- The inverse of an equivalence of modules with involution. -/
@[symm]
def symm (e : J.Equiv K) : K.Equiv J where
  toLinearEquiv := e.toLinearEquiv.symm
  map_involution' n := e.toLinearEquiv.symm_apply_eq.mpr <| by
    rw [e.map_involution', LinearEquiv.apply_symm_apply]

@[simp]
theorem toLinearEquiv_symm_apply (e : J.Equiv K) (n : N) : e.toLinearEquiv.symm n = e.symm n :=
  (rfl)

@[simp]
theorem apply_symm_apply (e : J.Equiv K) (n : N) : e (e.symm n) = n :=
  e.toLinearEquiv.apply_symm_apply n

@[simp]
theorem symm_apply_apply (e : J.Equiv K) (m : M) : e.symm (e m) = m :=
  e.toLinearEquiv.symm_apply_apply m

/-- The composite of two equivalences of modules with involution. -/
@[trans]
def trans (e : J.Equiv K) (e' : K.Equiv L) : J.Equiv L where
  toLinearEquiv := e.toLinearEquiv.trans e'.toLinearEquiv
  map_involution' m := by simp [e.map_involution', e'.map_involution']

@[simp]
theorem trans_apply (e : J.Equiv K) (e' : K.Equiv L) (m : M) : e.trans e' m = e' (e m) :=
  (rfl)

/-- Conjugation by an equivalence carries the second action of the source to that of the
target. -/
theorem secondAction_eq_comp (e : J.Equiv K) :
    K.secondAction = (e.toLinearEquiv.conjRingEquiv : Module.End R M →+* Module.End R N).comp
      J.secondAction := by
  ext r n
  obtain ⟨m, rfl⟩ := EquivLike.surjective e n
  simp

end Equiv

variable {J K} in
/-- Invertibility is transported along equivalences. -/
theorem IsInvertible.of_equiv (e : J.Equiv K) (hJ : J.IsInvertible) : K.IsInvertible :=
  have := hJ.finite
  have := hJ.projective
  { finite := Module.Finite.equiv e.toLinearEquiv
    projective := Module.Projective.of_equiv e.toLinearEquiv
    bijective_secondAction := by
      rw [e.secondAction_eq_comp]
      exact e.toLinearEquiv.conjRingEquiv.bijective.comp hJ.bijective_secondAction }

variable {J K} in
/-- Invertibility is invariant under equivalence. -/
theorem Equiv.isInvertible_iff (e : J.Equiv K) : J.IsInvertible ↔ K.IsInvertible :=
  ⟨.of_equiv e, .of_equiv e.symm⟩

end Semiring

/-! ### The sign twist -/

section Ring

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (J : ModuleWithInvolution R M)

/-- The sign twist `-J` of a module with involution: the same module, with the involution
`m ↦ -J m`. -/
instance : Neg (ModuleWithInvolution R M) where
  neg J :=
    { toAddMonoidHom := -J.toAddMonoidHom
      involutive' m := by simp
      smul_comm' r s m := by simp }

@[simp]
theorem neg_apply (m : M) : (-J) m = -J m :=
  (rfl)

instance : InvolutiveNeg (ModuleWithInvolution R M) where
  neg_neg J := by ext; simp

/-- The sign twist does not change the second action. -/
@[simp]
theorem secondAction_neg : (-J).secondAction = J.secondAction := by
  ext r m
  rw [secondAction_apply, secondAction_apply]
  simp

@[simp]
theorem isInvertible_neg : (-J).IsInvertible ↔ J.IsInvertible := by
  rw [isInvertible_iff, isInvertible_iff, secondAction_neg]

variable {J} in
/-- An equivalence of modules with involution is also an equivalence of their sign twists. -/
def Equiv.neg {K : ModuleWithInvolution R N} (e : J.Equiv K) : (-J).Equiv (-K) where
  toLinearEquiv := e.toLinearEquiv
  map_involution' m := by simp

@[simp]
theorem Equiv.neg_apply {J : ModuleWithInvolution R M} {K : ModuleWithInvolution R N}
    (e : J.Equiv K) (m : M) : e.neg m = e m :=
  (rfl)

/-- Over a ring in which `2 = 0`, such as an `𝔽₂`-algebra, the sign twist of a module with
involution is itself. -/
theorem neg_eq_self_of_two_eq_zero (h : (2 : R) = 0) : -J = J := by
  ext m
  rw [neg_apply, neg_eq_iff_add_eq_zero, ← two_smul R, h, zero_smul]

end Ring

/-! ### Lines over a commutative ring -/

section CommSemiring

variable (R M : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- A module over a commutative ring, with the identity involution; both factors of `R ⊗ R`
act through the given action. -/
def trivial : ModuleWithInvolution R M where
  toAddMonoidHom := AddMonoidHom.id M
  involutive' _ := rfl
  smul_comm' r s m := smul_comm s r m

@[simp]
theorem trivial_apply (m : M) : trivial R M m = m :=
  (rfl)

/-- For the identity involution, the second action is the given action. -/
@[simp]
theorem secondAction_trivial : (trivial R M).secondAction = Module.toModuleEnd R M := by
  ext r m
  simp [secondAction_apply, -apply_smul]

/-- An invertible module (a line) over a commutative ring, with the identity involution, is an
invertible module with involution. -/
theorem isInvertible_trivial [Module.Invertible R M] : (trivial R M).IsInvertible where
  finite := inferInstance
  projective := inferInstance
  bijective_secondAction := by
    rw [secondAction_trivial]
    exact Module.Invertible.toModuleEnd_bijective R M

end CommSemiring

end ModuleWithInvolution

/-! ### Antistructures and the modules with involution `R(ε)` -/

/-- An antistructure on a ring `R` (Wall), also called an `ε`-involution: a ring isomorphism
`σ` from `R` to `Rᵐᵒᵖ` together with a unit `ε` such that `σ (σ r) = ε r ε⁻¹` and `σ ε = ε⁻¹`.
The isomorphism need not square to the identity. -/
structure Antistructure (R : Type*) [Semiring R] where
  /-- The conjugation, as a ring isomorphism from `R` to `Rᵐᵒᵖ`. -/
  toRingEquiv : R ≃+* Rᵐᵒᵖ
  /-- The unit `ε` of the antistructure. -/
  unit : Rˣ
  conj_conj' (r : R) : (toRingEquiv (toRingEquiv r).unop).unop = unit * r * ↑unit⁻¹
  conj_unit' : (toRingEquiv unit).unop = ↑unit⁻¹

namespace Antistructure

section Semiring

variable {R : Type*} [Semiring R] (A : Antistructure R)

/-- The conjugation `σ` of an antistructure, as a function `R → R`. -/
def conj (r : R) : R :=
  (A.toRingEquiv r).unop

@[ext]
theorem ext {A B : Antistructure R} (h : ∀ r, A.conj r = B.conj r) (hu : A.unit = B.unit) :
    A = B := by
  obtain ⟨σ, u, _, _⟩ := A
  obtain ⟨τ, v, _, _⟩ := B
  obtain rfl : σ = τ := RingEquiv.ext fun r ↦ unop_injective (h r)
  obtain rfl : u = v := hu
  rfl

@[simp]
theorem unop_toRingEquiv (r : R) : (A.toRingEquiv r).unop = A.conj r :=
  (rfl)

@[simp]
theorem conj_conj (r : R) : A.conj (A.conj r) = A.unit * r * ↑A.unit⁻¹ :=
  A.conj_conj' r

@[simp]
theorem conj_unit : A.conj A.unit = ↑A.unit⁻¹ :=
  A.conj_unit'

@[simp]
theorem conj_mul (r s : R) : A.conj (r * s) = A.conj s * A.conj r := by
  simp only [conj, map_mul, unop_mul]

@[simp]
theorem conj_add (r s : R) : A.conj (r + s) = A.conj r + A.conj s := by
  simp only [conj, map_add, unop_add]

@[simp]
theorem conj_one : A.conj 1 = 1 := by
  simp only [conj, map_one, unop_one]

@[simp]
theorem conj_zero : A.conj 0 = 0 := by
  simp only [conj, map_zero, unop_zero]

@[simp]
theorem conj_unit_inv : A.conj ↑A.unit⁻¹ = A.unit := by
  have h : A.conj ↑A.unit⁻¹ * A.conj A.unit = 1 := by
    rw [← conj_mul, Units.mul_inv, conj_one]
  rwa [conj_unit, Units.mul_inv_eq_one] at h

/-- A ring involution is an antistructure with unit `1`. -/
def ofRingInvo (σ : RingInvo R) : Antistructure R where
  toRingEquiv := σ
  unit := 1
  conj_conj' r := by
    rw [Units.val_one, inv_one, Units.val_one, one_mul, mul_one]
    exact σ.involution r
  conj_unit' := by simp

@[simp]
theorem ofRingInvo_conj (σ : RingInvo R) (r : R) : (ofRingInvo σ).conj r = (σ r).unop :=
  (rfl)

@[simp]
theorem ofRingInvo_unit (σ : RingInvo R) : (ofRingInvo σ).unit = 1 :=
  (rfl)

/-- The module with involution `R(ε)` of an antistructure: `R` with `(r ⊗ s) • x = r x (σ s)` and
the involution `J x = ε⁻¹ (σ x)`. -/
def toModuleWithInvolution : ModuleWithInvolution R R where
  toAddMonoidHom :=
    { toFun x := ↑A.unit⁻¹ * A.conj x
      map_zero' := by simp
      map_add' x y := by simp [mul_add] }
  involutive' x := by
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, conj_mul, conj_conj, conj_unit_inv]
    simp [← mul_assoc]
  smul_comm' r s x := by
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, smul_eq_mul, conj_mul, conj_conj,
      conj_unit_inv]
    simp [mul_assoc]

@[simp]
theorem toModuleWithInvolution_apply (x : R) :
    A.toModuleWithInvolution x = ↑A.unit⁻¹ * A.conj x :=
  (rfl)

/-- The second action of `R(ε)` is right multiplication by the conjugate: `s ⋆ x = x (σ s)`. -/
@[simp]
theorem secondAction_toModuleWithInvolution_apply (s x : R) :
    A.toModuleWithInvolution.secondAction s x = x * A.conj s := by
  rw [ModuleWithInvolution.secondAction_apply, toModuleWithInvolution_apply,
    toModuleWithInvolution_apply, smul_eq_mul]
  simp [← mul_assoc]

/-- The module with involution `R(ε)` of an antistructure is invertible. -/
theorem isInvertible_toModuleWithInvolution : A.toModuleWithInvolution.IsInvertible where
  finite := inferInstance
  projective := inferInstance
  bijective_secondAction := by
    have : ⇑A.toModuleWithInvolution.secondAction =
        RingEquiv.moduleEndSelf R ∘ A.toRingEquiv := by
      ext s
      simp
    rw [this]
    exact (RingEquiv.moduleEndSelf R).bijective.comp A.toRingEquiv.bijective

end Semiring

section Ring

variable {R : Type*} [Ring R] (A : Antistructure R)

/-- The antistructure with the same conjugation and the unit `-ε`. -/
instance : Neg (Antistructure R) where
  neg A :=
    { toRingEquiv := A.toRingEquiv
      unit := -A.unit
      conj_conj' r := by simp
      conj_unit' := by simp }

@[simp]
theorem neg_conj (r : R) : (-A).conj r = A.conj r :=
  (rfl)

@[simp]
theorem neg_unit : (-A).unit = -A.unit :=
  (rfl)

instance : InvolutiveNeg (Antistructure R) where
  neg_neg A := by ext <;> simp

/-- `R(-ε)` is the sign twist of `R(ε)`. -/
@[simp]
theorem toModuleWithInvolution_neg :
    (-A).toModuleWithInvolution = -A.toModuleWithInvolution := by
  ext x
  simp

end Ring

section CommRing

variable (R : Type*) [CommRing R]

/-- Over a commutative ring, `R(1)` for the identity involution is `R` with the identity
involution. -/
@[simp]
theorem toModuleWithInvolution_ofRingInvo_id :
    (ofRingInvo (RingInvo.id R)).toModuleWithInvolution = ModuleWithInvolution.trivial R R := by
  ext x
  simp only [toModuleWithInvolution_apply, ofRingInvo_unit, inv_one, Units.val_one, one_mul,
    ofRingInvo_conj, ModuleWithInvolution.trivial_apply]
  -- `RingInvo.id` is `RingEquiv.toOpposite` and Mathlib states no evaluation lemma for it.
  rfl

end CommRing

end Antistructure

end TauCeti
