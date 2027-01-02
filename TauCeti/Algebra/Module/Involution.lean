/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.PicardGroup
public import TauCeti.Algebra.Module.Generator
public import TauCeti.RingTheory.Antistructure
public import TauCeti.RingTheory.RingInvo
import Mathlib.Tactic.LinearCombination
import TauCeti.RingTheory.Ideal.Quotient.Operations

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
* `TauCeti.ModuleWithInvolution.diagonalAction`: the action `r ↦ (r ⊗ r) • -` of the
  multiplicative monoid of `R`.
* `TauCeti.ModuleWithInvolution.norm`: the norm `m ↦ m + J m`.
* `TauCeti.ModuleWithInvolution.invariants`, `TauCeti.ModuleWithInvolution.Coinvariants`: the
  elements fixed by `J`, and the quotient of `M` by the elements `m - J m`.
* `TauCeti.ModuleWithInvolution.IsInvertible`: invertibility.
* The sign twist `-J`, with the same actions and the negated involution; `-(-J) = J`.
* `TauCeti.ModuleWithInvolution.Equiv`: `R`-linear equivalences commuting with the involutions.
  The sign twist `TauCeti.ModuleWithInvolution.Equiv.neg` preserves identities (`Equiv.neg_refl`),
  inverses (`Equiv.neg_symm`), and composition (`Equiv.neg_trans`).
* `TauCeti.Antistructure.toModuleWithInvolution`: the module with involution `R(ε)` of an
  antistructure `TauCeti.Antistructure R` in the sense of Wall, also called an `ε`-involution: a
  ring isomorphism `σ` from `R` to `Rᵐᵒᵖ` and a unit `ε` with `σ (σ r) = ε r ε⁻¹` and
  `σ ε = ε⁻¹`. It is `R` with `(r ⊗ s) • x = r x (σ s)` and `J x = ε⁻¹ (σ x)`.
* `TauCeti.Antistructure.ofStarRing`: the antistructure of a ring with involution and a sign `ε`,
  and `TauCeti.ModuleWithInvolution.signStar`, its module with involution: `R` with the involution
  `a ↦ ε a*`, whose second action is `s ⋆ a = a s*` and which is invertible
  (`TauCeti.ModuleWithInvolution.isInvertible_signStar`).
* `TauCeti.ModuleWithInvolution.trivial`: a module over a commutative ring with the identity
  involution.
* `TauCeti.ModuleWithInvolution.ofSqEqOne`: if `ε ^ 2 = 1` in a commutative ring `R`, the module
  with involution `x ↦ ε * x` on `R`, whose coinvariants are `R ⧸ (1 - ε)`
  (`TauCeti.ModuleWithInvolution.coinvariantsEquivOfSqEqOne`).

## Main results

* `TauCeti.Antistructure.isInvertible_toModuleWithInvolution`: `R(ε)` is invertible.
* `TauCeti.Antistructure.toModuleWithInvolution_neg`: `R(-ε)` is the sign twist of `R(ε)`. With
  `TauCeti.Antistructure.toModuleWithInvolution_ofRingInvo_id`, over a commutative ring with the
  identity involution `R(1)` is `R` with the identity involution and `R(-1)` is its sign twist.
* `TauCeti.ModuleWithInvolution.isInvertible_trivial`: an invertible module (a line) over a
  commutative ring is invertible with the identity involution.
* `TauCeti.ModuleWithInvolution.IsInvertible.isGenerator`: an invertible module with involution is
  a generator of the category of `R`-modules.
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

/-! ### The diagonal action and the norm -/

/-- The diagonal action of one scalar, as an endomorphism of the additive monoid `M`. -/
private def diagonalMap (r : R) : AddMonoid.End M :=
  (DistribSMul.toAddMonoidHom M r).comp (J.secondAction r).toAddMonoidHom

@[simp]
private theorem diagonalMap_apply (r : R) (m : M) :
    J.diagonalMap r m = r • J.secondAction r m :=
  rfl

/-- The diagonal action `r ↦ (r ⊗ r) • -` of the multiplicative monoid of `R` on a module with
involution. It is not additive in `r`: see
`TauCeti.ModuleWithInvolution.diagonalAction_add_apply`. -/
def diagonalAction : R →*₀ AddMonoid.End M where
  toFun := J.diagonalMap
  map_zero' := by ext; simp
  map_one' := by ext; simp
  map_mul' r s := by ext; simp [mul_smul]

theorem diagonalAction_apply (r : R) (m : M) :
    J.diagonalAction r m = r • J.secondAction r m :=
  J.diagonalMap_apply r m

/-- The involution commutes with the diagonal action. -/
@[simp]
theorem apply_diagonalAction (r : R) (m : M) :
    J (J.diagonalAction r m) = J.diagonalAction r (J m) := by
  rw [diagonalAction_apply, apply_smul_secondAction, diagonalAction_apply]

/-- The norm `m ↦ m + J m` of a module with involution. -/
def norm : M →+ M :=
  AddMonoidHom.id M + J.toAddMonoidHom

theorem norm_apply (m : M) : J.norm m = m + J m :=
  (rfl)

@[simp]
theorem norm_involution (m : M) : J.norm (J m) = J.norm m := by
  simp [norm_apply, add_comm]

@[simp]
theorem apply_norm (m : M) : J (J.norm m) = J.norm m := by
  simp [norm_apply, add_comm]

@[simp]
theorem norm_diagonalAction (r : R) (m : M) :
    J.norm (J.diagonalAction r m) = J.diagonalAction r (J.norm m) := by
  simp [norm_apply]

/-- The diagonal action is quadratic in the scalar, with cross-effect the sum of the actions of
`r ⊗ s` and `s ⊗ r`. -/
theorem diagonalAction_add_apply (r s : R) (m : M) :
    J.diagonalAction (r + s) m =
      J.diagonalAction r m + J.diagonalAction s m +
        (r • J.secondAction s m + s • J.secondAction r m) := by
  simp only [diagonalAction_apply, map_add, LinearMap.add_apply, smul_add, add_smul]
  abel

/-- The operation `r ⊗ r` preserves symmetric elements. -/
theorem apply_smul_secondAction_self {m : M} (hm : J m = m) (r : R) :
    J (r • J.secondAction r m) = r • J.secondAction r m := by
  rw [apply_smul_secondAction, hm]

/-- A norm `m + J m` is symmetric. -/
theorem apply_add_apply (m : M) : J (m + J m) = m + J m := by
  rw [map_add, apply_apply, add_comm]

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

variable {J} in
/-- **An invertible module with involution is a generator** of the category of `R`-modules: `M` is
a generator over `End_R(M)`, which the second action identifies with `R`, and `J` exchanges the two
actions. So `R` is a direct summand of a finite power of `M`. -/
theorem IsInvertible.isGenerator (hJ : J.IsInvertible) : Module.IsGenerator R M := by
  have := hJ.finite
  have := hJ.projective
  obtain ⟨n, φ, m, hφ⟩ := Module.IsGenerator.exists_sum_eq_one (R := Module.End R M) (M := M)
  let e : R ≃+* Module.End R M := .ofBijective J.secondAction hJ.bijective_secondAction
  have he (r : R) : e.symm (J.secondAction r) = r :=
    e.symm_apply_eq.2 (RingEquiv.ofBijective_apply _ _ r).symm
  let ψ (i : Fin n) : M →ₗ[R] R :=
    { toFun x := e.symm (φ i (J x))
      map_add' _ _ := by simp
      map_smul' r x := by
        rw [J.apply_smul, ← Module.End.smul_def, map_smul, smul_eq_mul, map_mul, he,
          RingHom.id_apply, smul_eq_mul] }
  exact ⟨n, ψ, fun i ↦ J (m i), by simp [ψ, ← map_sum, hφ]⟩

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

section AddCommGroup

variable {R M N : Type*} [Semiring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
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

/-- The sign twist sends the identity equivalence on `J` to the identity on `-J`. -/
@[simp]
theorem Equiv.neg_refl : (Equiv.refl J).neg = Equiv.refl (-J) := by
  ext m
  simp only [Equiv.neg_apply, Equiv.refl_apply]

/-- The sign twist of the inverse of `e` is the inverse of the sign twist of `e`. -/
@[simp]
theorem Equiv.neg_symm {J : ModuleWithInvolution R M} {K : ModuleWithInvolution R N}
    (e : J.Equiv K) : e.symm.neg = e.neg.symm := by
  ext m
  apply e.neg.toLinearEquiv.injective
  simp

/-- The sign twist of the composite of `e` and `e'` is the composite of their sign twists. -/
@[simp]
theorem Equiv.neg_trans {J : ModuleWithInvolution R M} {K : ModuleWithInvolution R N}
    {P : Type*} [AddCommGroup P] [Module R P] {L : ModuleWithInvolution R P}
    (e : J.Equiv K) (e' : K.Equiv L) : (e.trans e').neg = e.neg.trans e'.neg := by
  ext m
  simp only [Equiv.neg_apply, Equiv.trans_apply]

/-! ### Invariants and coinvariants -/

/-- The subgroup of elements fixed by the involution. -/
def invariants : AddSubgroup M :=
  J.toAddMonoidHom.eqLocus (AddMonoidHom.id M)

@[simp]
theorem mem_invariants {m : M} : m ∈ J.invariants ↔ J m = m :=
  Iff.rfl

@[simp]
theorem apply_coe_invariants (m : J.invariants) : J (m : M) = m :=
  J.mem_invariants.1 m.property

theorem range_norm_le_invariants : J.norm.range ≤ J.invariants := by
  rintro _ ⟨m, rfl⟩
  simp

@[simp]
theorem apply_coe_range_norm (m : J.norm.range) : J (m : M) = m :=
  J.mem_invariants.1 (J.range_norm_le_invariants m.property)

/-- The coinvariants of the involution: the quotient of `M` by the elements `m - J m`. -/
abbrev Coinvariants : Type _ :=
  M ⧸ (AddMonoidHom.id M - J.toAddMonoidHom).range

namespace Coinvariants

/-- The projection onto the coinvariants. -/
def mk : M →+ J.Coinvariants :=
  QuotientAddGroup.mk' _

/-- The projection onto the coinvariants is the quotient map. -/
theorem mk_apply (m : M) : mk J m = (m : J.Coinvariants) :=
  (rfl)

theorem mk_surjective : Function.Surjective (mk J) :=
  QuotientAddGroup.mk'_surjective _

theorem mk_eq_zero_iff {m : M} : mk J m = 0 ↔ ∃ n, n - J n = m :=
  QuotientAddGroup.eq_zero_iff m

@[simp]
theorem mk_involution (m : M) : mk J (J m) = mk J m := by
  rw [eq_comm, ← sub_eq_zero, ← map_sub, mk_eq_zero_iff]
  exact ⟨m, rfl⟩

variable {J} in
/-- Additive maps out of the coinvariants agree when they agree on classes of elements. The priority
is above that of `QuotientAddGroup.addMonoidHom_ext`, so that `ext` gives goals about `mk`. -/
@[ext 1200]
theorem hom_ext {A : Type*} [AddMonoid A] {f g : J.Coinvariants →+ A}
    (h : f.comp (mk J) = g.comp (mk J)) : f = g :=
  QuotientAddGroup.addMonoidHom_ext _ h

/-- The map out of the coinvariants induced by an additive map which is constant on orbits of the
involution. -/
def lift {A : Type*} [AddMonoid A] (f : M →+ A) (hf : ∀ m, f (J m) = f m) :
    J.Coinvariants →+ A :=
  QuotientAddGroup.lift _ f <| by
    rintro _ ⟨m, rfl⟩
    have h : f (m - J m) = f (J m - J m) := by
      rw [sub_eq_add_neg, map_add, ← hf m, ← map_add, ← sub_eq_add_neg]
    simpa using h

@[simp]
theorem lift_mk {A : Type*} [AddMonoid A] (f : M →+ A)
    (hf : ∀ m, f (J m) = f m) (m : M) : lift J f hf (mk J m) = f m :=
  (rfl)

end Coinvariants

/-- Over a ring in which `2 = 0`, such as an `𝔽₂`-algebra, the sign twist of a module with
involution is itself. -/
theorem neg_eq_self_of_two_eq_zero (h : (2 : R) = 0) : -J = J := by
  ext m
  rw [neg_apply, neg_eq_iff_add_eq_zero, ← two_smul R, h, zero_smul]

end AddCommGroup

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

namespace Antistructure

section Semiring

variable {R : Type*} [Semiring R] (A : Antistructure R)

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

/-- `R(-ε)` is the sign twist of `R(ε)`. -/
@[simp]
theorem toModuleWithInvolution_neg :
    (-A).toModuleWithInvolution = -A.toModuleWithInvolution := by
  ext x
  simp

end Ring

/-! ### Rings with involution and a sign -/

section StarRing

variable (R : Type*) [Ring R] [StarRing R] (ε : ℤˣ)

/-- The antistructure of a ring with involution `R` and a sign `ε`: the conjugation `star` and the
unit `ε`. -/
def ofStarRing : Antistructure R where
  toRingEquiv := starRingEquiv
  unit := Units.map (Int.castRingHom R : ℤ →* R) ε
  conj_conj' r := by
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
  conj_unit' := by
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simp

/-- The module with involution `R` with the involution `a ↦ ε a*`, for a ring with involution `R`
and a sign `ε`: the module `R(ε)` of the antistructure `ofStarRing R ε`. Its second action is
right multiplication by the conjugate, `s ⋆ a = a s*`. -/
def _root_.TauCeti.ModuleWithInvolution.signStar : ModuleWithInvolution R R :=
  (ofStarRing R ε).toModuleWithInvolution

variable {R ε}

@[simp]
theorem ofStarRing_conj (r : R) : (ofStarRing R ε).conj r = star r := by
  rw [← unop_toRingEquiv]
  simp only [ofStarRing, starRingEquiv_apply, MulOpposite.unop_op]

@[simp]
theorem ofStarRing_unit : (ofStarRing R ε).unit = Units.map (Int.castRingHom R : ℤ →* R) ε :=
  (rfl)

theorem toModuleWithInvolution_ofStarRing :
    (ofStarRing R ε).toModuleWithInvolution = ModuleWithInvolution.signStar R ε :=
  (rfl)

@[simp]
theorem _root_.TauCeti.ModuleWithInvolution.signStar_apply (a : R) :
    ModuleWithInvolution.signStar R ε a = (ε : ℤ) • star a := by
  rw [← toModuleWithInvolution_ofStarRing, toModuleWithInvolution_apply, ofStarRing_conj]
  simp [Int.units_inv_eq_self, zsmul_eq_mul]

@[simp]
theorem _root_.TauCeti.ModuleWithInvolution.secondAction_signStar_apply (s a : R) :
    (ModuleWithInvolution.signStar R ε).secondAction s a = a * star s := by
  rw [← toModuleWithInvolution_ofStarRing, secondAction_toModuleWithInvolution_apply,
    ofStarRing_conj]

/-- The module with involution `a ↦ ε a*` is invertible. -/
theorem _root_.TauCeti.ModuleWithInvolution.isInvertible_signStar :
    (ModuleWithInvolution.signStar R ε).IsInvertible :=
  (ofStarRing R ε).isInvertible_toModuleWithInvolution

end StarRing

section CommRing

variable (R : Type*) [CommRing R]

/-- Over a commutative ring, `R(1)` for the identity involution is `R` with the identity
involution. -/
@[simp]
theorem toModuleWithInvolution_ofRingInvo_id :
    (ofRingInvo (RingInvo.id R)).toModuleWithInvolution = ModuleWithInvolution.trivial R R := by
  ext x
  simp

end CommRing

end Antistructure

namespace ModuleWithInvolution

variable {R : Type*} [CommRing R] {ε : R} (hε : ε ^ 2 = 1)

/-- If `ε ^ 2 = 1`, multiplication by `ε` is an involution of `R`, as a module over itself: the
module with involution `R(ε)` of the antistructure on `R` with the identity conjugation and the
unit `ε`. -/
def ofSqEqOne : ModuleWithInvolution R R :=
  Antistructure.toModuleWithInvolution
    { toRingEquiv := RingEquiv.toOpposite R
      unit := ⟨ε, ε, by rw [← sq, hε], by rw [← sq, hε]⟩
      conj_conj' r := by
        simp only [RingEquiv.toOpposite_apply, MulOpposite.unop_op, Units.inv_mk]
        linear_combination (-r) * hε
      conj_unit' := rfl }

@[simp]
theorem ofSqEqOne_apply (x : R) : ofSqEqOne hε x = ε * x := by
  rw [ofSqEqOne, Antistructure.toModuleWithInvolution_apply, ← Antistructure.unop_toRingEquiv]
  simp

/-- The second action of `R` for the involution `x ↦ ε * x` is multiplication. -/
theorem secondAction_ofSqEqOne : (ofSqEqOne hε).secondAction = Module.toModuleEnd R R :=
  RingHom.ext fun s ↦ LinearMap.ext fun x ↦ by
    rw [ofSqEqOne, Antistructure.secondAction_toModuleWithInvolution_apply,
      ← Antistructure.unop_toRingEquiv]
    simp [mul_comm]

@[simp]
theorem secondAction_ofSqEqOne_apply (s x : R) : (ofSqEqOne hε).secondAction s x = s * x := by
  simp [secondAction_ofSqEqOne]

/-- The class in `R ⧸ (1 - ε)` of a coinvariant of `x ↦ ε * x`. -/
private def toQuotient : (ofSqEqOne hε).Coinvariants →+ R ⧸ Ideal.span {1 - ε} :=
  Coinvariants.lift _ (Ideal.Quotient.mk (Ideal.span {1 - ε})).toAddMonoidHom fun m ↦ by
    simp [TauCeti.Ideal.Quotient.mk_span_singleton_one_sub_self ε]

private theorem toQuotient_mk (a : R) :
    toQuotient hε (Coinvariants.mk _ a) = Ideal.Quotient.mk (Ideal.span {1 - ε}) a := by
  simp [toQuotient]

private theorem bijective_toQuotient : Function.Bijective (toQuotient hε) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ ?_, fun q ↦ ?_⟩
  · obtain ⟨a, rfl⟩ := Coinvariants.mk_surjective _ x
    rw [toQuotient_mk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton'] at hx
    obtain ⟨c, rfl⟩ := hx
    refine (Coinvariants.mk_eq_zero_iff _).2 ⟨c, ?_⟩
    rw [ofSqEqOne_apply]
    ring
  · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact ⟨Coinvariants.mk _ a, toQuotient_mk hε a⟩

/-- The coinvariants of the involution `x ↦ ε * x` of `R` are `R ⧸ (1 - ε)`. -/
noncomputable def coinvariantsEquivOfSqEqOne :
    R ⧸ Ideal.span {1 - ε} ≃+ (ofSqEqOne hε).Coinvariants :=
  (AddEquiv.ofBijective (toQuotient hε) (bijective_toQuotient hε)).symm

@[simp]
theorem coinvariantsEquivOfSqEqOne_mk (a : R) :
    coinvariantsEquivOfSqEqOne hε (Ideal.Quotient.mk (Ideal.span {1 - ε}) a) =
      Coinvariants.mk _ a :=
  (AddEquiv.symm_apply_eq _).2 (toQuotient_mk hε a).symm

@[simp]
theorem coinvariantsEquivOfSqEqOne_symm_mk (a : R) :
    (coinvariantsEquivOfSqEqOne hε).symm (Coinvariants.mk _ a) =
      Ideal.Quotient.mk (Ideal.span {1 - ε}) a :=
  (AddEquiv.symm_apply_eq _).2 (coinvariantsEquivOfSqEqOne_mk hε a).symm

end ModuleWithInvolution

end TauCeti
