/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.QuotientGroup.Defs
public import TauCeti.Algebra.Module.Involution

/-!
# The zeroth Tate cohomology of a module with involution

Let `J` be a module with involution on `M` over a ring `R`. The zeroth Tate cohomology of `C₂`
acting on `M` through `J` is the group

`H_T⁰(C₂; M) = {m | J m = m} / {n + J n}`

of symmetric elements modulo norms (`TauCeti.ModuleWithInvolution.TateZero`). It is a module over
`R` through the *Tate-diagonal* action `r • [m] = [(r ⊗ r) m]`, where `(r ⊗ s) m = r • (s ⋆ m)` for
the second action `⋆` of `J` (`TauCeti.ModuleWithInvolution.secondAction`). On `M` itself the
operations `r ⊗ r` are not additive in `r`, but on symmetric elements the cross terms
`(r ⊗ s + s ⊗ r) m` are norms. When `R` is commutative and `J` is the identity involution on `R`,
this is `R / 2R` with the action `r • [m] = [r² m]`, not the ordinary scalar multiplication.

This module is the target of the Wu class of a symmetric structure on a chain complex. The odd
group `{m | J m = -m} / {n - J n}` is the same construction for the sign twist `-J`.

## Main definitions

* `TauCeti.ModuleWithInvolution.TateZero`: the `R`-module `H_T⁰(C₂; M)`.
* `TauCeti.ModuleWithInvolution.TateZero.mk`: the class of a symmetric element.
* `TauCeti.ModuleWithInvolution.Equiv.tateZeroCongr`: the linear equivalence induced by an
  equivalence of modules with involution.

## Main results

* `TauCeti.ModuleWithInvolution.TateZero.mk_eq_zero_iff`: a class vanishes exactly when it is
  represented by a norm.
* `TauCeti.ModuleWithInvolution.TateZero.subsingleton_of_isUnit_two`: the group vanishes when `2`
  is a unit of `R`.

## Implementation notes

Mathlib's `tateCohomology` is defined for representations and carries an action of the ring of
coefficients of the representation, here `ℤ`. The action of `R` used here does not come from an
action on `M` commuting with `C₂`, so the group is constructed directly.

## References

* B. Calmès, E. Dotto, Y. Harpaz, F. Hebestreit, M. Land, K. Moi, D. Nardin, T. Nikolaus and
  W. Steimle, *Hermitian K-theory for stable ∞-categories III: Grothendieck–Witt groups of
  rings*, arXiv:2009.07225v4, Definition R.3 and Remarks R.4 and R.7.
-/

public section

namespace TauCeti.ModuleWithInvolution

variable {R M N : Type*} [Semiring R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N]

/-- The **zeroth Tate cohomology** `H_T⁰(C₂; M) = {m | J m = m} / {n + J n}` of a module with
involution: the symmetric elements modulo the norms. -/
def TateZero (J : ModuleWithInvolution R M) : Type _ :=
  J.toAddMonoidHom.eqLocus (AddMonoidHom.id M) ⧸
    ((AddMonoidHom.id M + J.toAddMonoidHom).range.addSubgroupOf
      (J.toAddMonoidHom.eqLocus (AddMonoidHom.id M)) : AddSubgroup _)

namespace TateZero

variable (J : ModuleWithInvolution R M)

instance : AddCommGroup J.TateZero :=
  inferInstanceAs <| AddCommGroup <| J.toAddMonoidHom.eqLocus (AddMonoidHom.id M) ⧸
    ((AddMonoidHom.id M + J.toAddMonoidHom).range.addSubgroupOf
      (J.toAddMonoidHom.eqLocus (AddMonoidHom.id M)) : AddSubgroup _)

/-- The class in `H_T⁰(C₂; M)` of a symmetric element `m`. -/
def mk (m : M) (hm : J m = m) : J.TateZero :=
  QuotientAddGroup.mk (⟨m, hm⟩ : J.toAddMonoidHom.eqLocus (AddMonoidHom.id M))

variable {J}

/-- Every class is represented by a symmetric element. -/
theorem exists_mk_eq (x : J.TateZero) : ∃ (m : M) (hm : J m = m), mk J m hm = x := by
  obtain ⟨⟨m, hm⟩, rfl⟩ := QuotientAddGroup.mk_surjective x
  exact ⟨m, hm, rfl⟩

/-- To prove a statement about all classes it suffices to prove it for those of symmetric
elements. -/
@[elab_as_elim, induction_eliminator]
theorem induction_on {motive : J.TateZero → Prop} (x : J.TateZero)
    (mk : ∀ (m : M) (hm : J m = m), motive (mk J m hm)) : motive x := by
  obtain ⟨m, hm, rfl⟩ := exists_mk_eq x
  exact mk m hm

@[simp]
theorem mk_zero : mk J 0 (map_zero J) = 0 :=
  (rfl)

theorem mk_add {m n : M} (hm : J m = m) (hn : J n = n) :
    mk J (m + n) (by rw [map_add, hm, hn]) = mk J m hm + mk J n hn :=
  (rfl)

theorem mk_neg {m : M} (hm : J m = m) : mk J (-m) (by rw [map_neg, hm]) = -mk J m hm :=
  (rfl)

theorem mk_sub {m n : M} (hm : J m = m) (hn : J n = n) :
    mk J (m - n) (by rw [map_sub, hm, hn]) = mk J m hm - mk J n hn :=
  (rfl)

/-- The class of a symmetric element vanishes exactly when the element is a norm `n + J n`. -/
theorem mk_eq_zero_iff {m : M} (hm : J m = m) : mk J m hm = 0 ↔ ∃ n, n + J n = m :=
  (QuotientAddGroup.eq_zero_iff _).trans AddSubgroup.mem_addSubgroupOf

/-- Two symmetric elements have the same class exactly when they differ by a norm `l + J l`. -/
theorem mk_eq_mk_iff {m n : M} (hm : J m = m) (hn : J n = n) :
    mk J m hm = mk J n hn ↔ ∃ l, l + J l = m - n := by
  rw [← sub_eq_zero, ← mk_sub, mk_eq_zero_iff]

/-- The class of a norm is zero. -/
@[simp]
theorem mk_add_apply (n : M) (h : J (n + J n) = n + J n) : mk J (n + J n) h = 0 :=
  (mk_eq_zero_iff h).2 ⟨n, rfl⟩

/-- A norm `n + J n` is symmetric. -/
theorem apply_add_apply (n : M) : J (n + J n) = n + J n := by
  rw [map_add, apply_apply, add_comm]

/-- **The universal property of `H_T⁰(C₂; M)`.** An additive map on the symmetric elements which
vanishes on norms descends to the Tate group. -/
def lift {A : Type*} [AddCommMonoid A] (f : J.toAddMonoidHom.eqLocus (AddMonoidHom.id M) →+ A)
    (hf : ∀ n, f ⟨n + J n, apply_add_apply n⟩ = 0) : J.TateZero →+ A :=
  QuotientAddGroup.lift _ f fun ⟨m, hm⟩ h ↦ by
    obtain ⟨n, rfl⟩ := AddSubgroup.mem_addSubgroupOf.1 h
    exact hf n

@[simp]
theorem lift_mk {A : Type*} [AddCommMonoid A]
    (f : J.toAddMonoidHom.eqLocus (AddMonoidHom.id M) →+ A)
    (hf : ∀ n, f ⟨n + J n, apply_add_apply n⟩ = 0) {m : M} (hm : J m = m) :
    lift f hf (mk J m hm) = f ⟨m, hm⟩ :=
  (rfl)

/-- Additive maps out of `H_T⁰(C₂; M)` agree when they agree on the classes of symmetric
elements. -/
@[ext]
theorem addMonoidHom_ext {A : Type*} [AddZeroClass A] {f g : J.TateZero →+ A}
    (h : ∀ (m : M) (hm : J m = m), f (mk J m hm) = g (mk J m hm)) : f = g :=
  AddMonoidHom.ext fun x ↦ by induction x with | mk m hm => exact h m hm

/-! ### The Tate-diagonal action -/

/-- The operation `r ⊗ r` preserves symmetric elements. -/
theorem apply_smul_secondAction_self {m : M} (hm : J m = m) (r : R) :
    J (r • J.secondAction r m) = r • J.secondAction r m := by
  rw [apply_smul_secondAction, hm]

variable (J) in
/-- The Tate-diagonal operation `[m] ↦ [(r ⊗ r) m]` on `H_T⁰(C₂; M)`. -/
private def diagonalSMul (r : R) : J.TateZero →+ J.TateZero :=
  lift
    { toFun m := mk J (r • J.secondAction r (m : M)) (apply_smul_secondAction_self m.property r)
      map_zero' := by simp
      map_add' m n := by simp [← mk_add] }
    fun n ↦ (mk_eq_zero_iff _).2 ⟨r • J.secondAction r n, by simp⟩

private theorem diagonalSMul_mk (r : R) (m : M) (hm : J m = m) :
    diagonalSMul J r (mk J m hm) =
      mk J (r • J.secondAction r m) (apply_smul_secondAction_self hm r) :=
  rfl

/-- `R` acts on `H_T⁰(C₂; M)` through the Tate-diagonal action `r • [m] = [(r ⊗ r) m]`. It is
additive in `r` because `(r ⊗ s + s ⊗ r) m` is a norm when `m` is symmetric. -/
@[no_expose] instance : Module R J.TateZero where
  smul r x := diagonalSMul J r x
  one_smul x := by
    induction x with | mk m hm => exact (diagonalSMul_mk ..).trans (by simp)
  mul_smul r s x := by
    induction x with | mk m hm =>
    refine (diagonalSMul_mk ..).trans <| .trans ?_
      (congrArg (diagonalSMul J r) (diagonalSMul_mk ..)).symm
    rw [diagonalSMul_mk]
    simp [mul_smul]
  smul_zero r := map_zero (diagonalSMul J r)
  smul_add r := map_add (diagonalSMul J r)
  add_smul r s x := by
    induction x with | mk m hm =>
    refine (diagonalSMul_mk ..).trans <| .trans ?_
      (congrArg₂ (· + ·) (diagonalSMul_mk ..) (diagonalSMul_mk ..)).symm
    rw [← mk_add, mk_eq_mk_iff]
    refine ⟨r • J.secondAction s m, ?_⟩
    rw [apply_smul_secondAction, hm]
    simp only [map_add, LinearMap.add_apply, add_smul, smul_add]
    abel
  zero_smul x := by
    induction x with | mk m hm => exact (diagonalSMul_mk ..).trans (by simp)

/-- **The Tate-diagonal action** on classes: `r • [m] = [(r ⊗ r) m]`. -/
theorem smul_mk (r : R) {m : M} (hm : J m = m) :
    r • mk J m hm = mk J (r • J.secondAction r m) (apply_smul_secondAction_self hm r) :=
  diagonalSMul_mk r m hm

/-- The group `H_T⁰(C₂; M)` is killed by `2`: twice a symmetric element is its norm. -/
@[simp]
theorem add_self_eq_zero (x : J.TateZero) : x + x = 0 := by
  induction x with | mk m hm =>
  rw [← mk_add, mk_eq_zero_iff]
  exact ⟨m, by rw [hm]⟩

variable (J) in
/-- The group `H_T⁰(C₂; M)` vanishes when `2` is a unit of `R`. -/
theorem subsingleton_of_isUnit_two (h : IsUnit (2 : R)) : Subsingleton J.TateZero :=
  subsingleton_of_forall_eq 0 fun x ↦ by
    rw [← h.smul_eq_zero, ← one_add_one_eq_two, add_smul, one_smul, add_self_eq_zero]

/-- For the identity involution on a module over a commutative semiring, a class of `H_T⁰(C₂; N)`
vanishes exactly when its representative is even: the group is `N / 2N`. -/
@[simp]
theorem mk_trivial_eq_zero_iff {S : Type*} [CommSemiring S] [Module S N] {x : N}
    (hx : trivial S N x = x) : mk (trivial S N) x hx = 0 ↔ Even x := by
  rw [mk_eq_zero_iff, even_iff_exists_add_self]
  simp [eq_comm]

end TateZero

/-! ### Functoriality in the coefficient -/

namespace Equiv

variable {J : ModuleWithInvolution R M} {K : ModuleWithInvolution R N}

/-- The map of Tate cohomology groups induced by an equivalence of modules with involution. -/
private def tateZeroMap (e : J.Equiv K) : J.TateZero →+ K.TateZero :=
  TateZero.lift
    { toFun m := TateZero.mk K (e (m : M)) (by rw [← map_involution]; exact congrArg e m.property)
      map_zero' := by simp
      map_add' m n := by simp [← TateZero.mk_add] }
    fun n ↦ (TateZero.mk_eq_zero_iff _).2 ⟨e n, by simp⟩

private theorem tateZeroMap_mk (e : J.Equiv K) {m : M} (hm : J m = m) :
    e.tateZeroMap (TateZero.mk J m hm) =
      TateZero.mk K (e m) (by rw [← map_involution, hm]) :=
  rfl

/-- **Invariance of `H_T⁰(C₂; M)`.** An equivalence of modules with involution induces a linear
equivalence of Tate cohomology groups, `[m] ↦ [e m]`. -/
def tateZeroCongr (e : J.Equiv K) : J.TateZero ≃ₗ[R] K.TateZero where
  __ := e.tateZeroMap
  invFun := e.symm.tateZeroMap
  left_inv x := by
    induction x with | mk m hm => exact (tateZeroMap_mk e.symm _).trans (by simp)
  right_inv x := by
    induction x with | mk m hm => exact (tateZeroMap_mk e _).trans (by simp)
  map_smul' r x := by
    induction x with | mk m hm =>
    rw [TateZero.smul_mk]
    exact (tateZeroMap_mk e _).trans (by simp [tateZeroMap_mk, TateZero.smul_mk])

@[simp]
theorem tateZeroCongr_mk (e : J.Equiv K) {m : M} (hm : J m = m) :
    e.tateZeroCongr (TateZero.mk J m hm) =
      TateZero.mk K (e m) (by rw [← map_involution, hm]) :=
  tateZeroMap_mk e hm

@[simp]
theorem tateZeroCongr_symm (e : J.Equiv K) : e.symm.tateZeroCongr = e.tateZeroCongr.symm := by
  ext x
  rw [LinearEquiv.eq_symm_apply]
  induction x with | mk m hm => simp

end Equiv

end TauCeti.ModuleWithInvolution
