/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Subring.Basic
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Basic

/-!
# Balanced biadditive maps

Let `N` be a right module and `M` a left module over a ring `R`. A biadditive map `φ` on `N × M` is
balanced along a ring homomorphism `i : A →+* R` if `φ (n · i a) m = φ n (i a • m)`
(`AddMonoidHom.IsBalancedAlong`). Balancedness over `R` itself is the case `i = RingHom.id R`, and
it can be checked along two homomorphisms whose images generate `R`
(`AddMonoidHom.IsBalancedAlong.id_of_closure`).

Balanced maps are closed under sums and differences, under composition with additive maps out of
their target and with `R`-linear maps into `M`, and under restriction of the ring along which they
are balanced.

* `AddMonoidHom.piCompPairing`: the biadditive map `(n, m) ↦ χ (k ↦ t (n k) m)` on `N^I × M` induced
  by a biadditive map `t : N × M → T` and an additive map `χ` out of `T^I`.
* `TauCeti.BalancedTensorProduct.isBalancedAlong_curryAddHom`: the biadditive map given by an
  additive map out of `N ⊗_A M` is balanced.
-/

public section

namespace AddMonoidHom

section PiCompPairing

variable {N M P T I : Type*} [AddZeroClass N] [AddZeroClass M] [AddCommMonoid P] [AddCommMonoid T]

/-- The biadditive map `(n, m) ↦ χ (k ↦ t (n k) m)` on `N^I × M` induced by an additive map `χ` out
of `T^I` and a biadditive map `t : N × M → T`. -/
def piCompPairing (χ : (I → T) →+ P) (t : N →+ M →+ T) : (I → N) →+ M →+ P :=
  AddMonoidHom.flip
    { toFun := fun m ↦ χ.comp ((t.flip m).compLeft I)
      map_zero' := AddMonoidHom.ext fun n ↦ (congrArg χ (funext fun k ↦ (t (n k)).map_zero)).trans
        χ.map_zero
      map_add' := fun m m' ↦ AddMonoidHom.ext fun n ↦
        (congrArg χ (funext fun k ↦ (t (n k)).map_add m m')).trans (χ.map_add _ _) }

@[simp]
theorem piCompPairing_apply (χ : (I → T) →+ P) (t : N →+ M →+ T) (n : I → N) (m : M) :
    χ.piCompPairing t n m = χ fun k ↦ t (n k) m := (rfl)

end PiCompPairing

section IsBalancedAlong

variable {A R N M P : Type*} [Semiring A] [Semiring R] [AddCommMonoid N] [Module Rᵐᵒᵖ N]
  [AddCommMonoid M] [Module R M] [AddCommMonoid P]

/-- A biadditive map `φ` on `N × M`, for a right `R`-module `N` and a left `R`-module `M`, is
balanced along a ring homomorphism `i : A →+* R` if `φ (n · i a) m = φ n (i a • m)`. -/
def IsBalancedAlong (φ : N →+ M →+ P) (i : A →+* R) : Prop :=
  ∀ (a : A) (n : N) (m : M), φ (MulOpposite.op (i a) • n) m = φ n (i a • m)

theorem isBalancedAlong_iff {φ : N →+ M →+ P} {i : A →+* R} :
    φ.IsBalancedAlong i ↔
      ∀ (a : A) (n : N) (m : M), φ (MulOpposite.op (i a) • n) m = φ n (i a • m) :=
  .rfl

/-- A biadditive map balanced along `i` moves the scalar `i a` from one argument to the other. -/
theorem IsBalancedAlong.map_op_smul {φ : N →+ M →+ P} {i : A →+* R} (hφ : φ.IsBalancedAlong i)
    (a : A) (n : N) (m : M) : φ (MulOpposite.op (i a) • n) m = φ n (i a • m) :=
  hφ a n m

/-- Balancedness over `R` itself is the condition in the universal property
`TauCeti.BalancedTensorProduct.liftAddHom`. -/
theorem isBalancedAlong_id_iff {φ : N →+ M →+ P} :
    φ.IsBalancedAlong (RingHom.id R) ↔
      ∀ (r : R) (n : N) (m : M), φ (MulOpposite.op r • n) m = φ n (r • m) :=
  .rfl

/-- A biadditive map balanced along `i : A →+* R` is balanced along `i.comp f` for every ring
homomorphism `f : B →+* A`. -/
theorem IsBalancedAlong.comp {B : Type*} [Semiring B] {φ : N →+ M →+ P} {i : A →+* R}
    (hφ : φ.IsBalancedAlong i) (f : B →+* A) : φ.IsBalancedAlong (i.comp f) :=
  fun b ↦ hφ (f b)

/-- A biadditive map balanced over `R` is balanced along every ring homomorphism to `R`. -/
theorem IsBalancedAlong.of_id {φ : N →+ M →+ P} (hφ : φ.IsBalancedAlong (RingHom.id R))
    (i : A →+* R) : φ.IsBalancedAlong i :=
  hφ.comp i

@[simp]
theorem IsBalancedAlong.zero (i : A →+* R) : (0 : N →+ M →+ P).IsBalancedAlong i :=
  fun _ _ _ ↦ by simp

theorem IsBalancedAlong.add {φ ψ : N →+ M →+ P} {i : A →+* R} (hφ : φ.IsBalancedAlong i)
    (hψ : ψ.IsBalancedAlong i) : (φ + ψ).IsBalancedAlong i :=
  fun a n m ↦ by simp [hφ a n m, hψ a n m]

/-- Composing a balanced biadditive map with an additive map out of its target gives a balanced
map. -/
theorem IsBalancedAlong.compr₂ {Q : Type*} [AddCommMonoid Q] {φ : N →+ M →+ P} {i : A →+* R}
    (hφ : φ.IsBalancedAlong i) (g : P →+ Q) : (φ.compr₂ g).IsBalancedAlong i :=
  fun a n m ↦ by simp [hφ a n m]

/-- Composing a balanced biadditive map with an `R`-linear map into its second argument gives a
balanced map. -/
theorem IsBalancedAlong.compl₂ {M' : Type*} [AddCommMonoid M'] [Module R M'] {φ : N →+ M →+ P}
    {i : A →+* R} (hφ : φ.IsBalancedAlong i) (g : M' →ₗ[R] M) :
    (φ.compl₂ g.toAddMonoidHom).IsBalancedAlong i :=
  fun a n m ↦ by simp [hφ a n (g m)]

section AddCommGroup

variable {P : Type*} [AddCommGroup P] {φ ψ : N →+ M →+ P} {i : A →+* R}

theorem IsBalancedAlong.neg (hφ : φ.IsBalancedAlong i) : (-φ).IsBalancedAlong i :=
  fun a n m ↦ by simp [hφ a n m]

theorem IsBalancedAlong.sub (hφ : φ.IsBalancedAlong i) (hψ : ψ.IsBalancedAlong i) :
    (φ - ψ).IsBalancedAlong i :=
  fun a n m ↦ by simp [hφ a n m, hψ a n m]

end AddCommGroup

/-- `χ.piCompPairing t` is balanced along `i` if `t` is. -/
theorem IsBalancedAlong.piCompPairing {T I : Type*} [AddCommMonoid T] {i : A →+* R}
    {t : N →+ M →+ T} (ht : t.IsBalancedAlong i) (χ : (I → T) →+ P) :
    (χ.piCompPairing t).IsBalancedAlong i := fun a n m ↦ by
  simp only [piCompPairing_apply, Pi.smul_apply, ht a]

end IsBalancedAlong

/-- A biadditive map balanced along two ring homomorphisms is balanced over the ring generated by
their images. -/
theorem IsBalancedAlong.id_of_closure {A B R N M P : Type*} [Semiring A] [Semiring B] [Ring R]
    [AddCommMonoid N] [Module Rᵐᵒᵖ N] [AddCommMonoid M] [Module R M] [AddCommMonoid P]
    {i : A →+* R} {j : B →+* R} (hij : Subring.closure (Set.range i ∪ Set.range j) = ⊤)
    {φ : N →+ M →+ P} (hi : φ.IsBalancedAlong i) (hj : φ.IsBalancedAlong j) :
    φ.IsBalancedAlong (RingHom.id R) := fun r n m ↦ by
  have hr : r ∈ Subring.closure (Set.range i ∪ Set.range j) := hij ▸ Subring.mem_top r
  rw [RingHom.id_apply]
  induction hr using Subring.closure_induction generalizing n m with
  | mem r hr =>
    obtain ⟨a, rfl⟩ | ⟨b, rfl⟩ := hr
    · exact hi a n m
    · exact hj b n m
  | zero => simp
  | one => simp
  | add r s _ _ hr hs => simp [add_smul, hr, hs]
  | neg r _ hr =>
    -- Both sides are additive inverses of the common value for `r`.
    refine left_neg_eq_right_neg (a := φ n (r • m)) ?_ ?_
    · rw [← hr, ← add_apply, ← map_add, ← add_smul, ← MulOpposite.op_add, neg_add_cancel,
        MulOpposite.op_zero, zero_smul, map_zero, zero_apply]
    · rw [← map_add, ← add_smul, add_neg_cancel, zero_smul, map_zero]
  | mul r s _ _ hr hs => rw [MulOpposite.op_mul, mul_smul, hs, hr, mul_smul]

end AddMonoidHom

namespace TauCeti.BalancedTensorProduct

open MulOpposite

variable {k A N M P : Type*} [CommRing k] [Semiring A] [AddCommGroup N] [Module k N]
  [Module Aᵐᵒᵖ N] [AddCommGroup M] [Module k M] [Module A M] [AddCommMonoid P]

/-- The biadditive map of an additive map out of `N ⊗_A M` is balanced along `i : A →+* R`, if the
actions of `A` on `N` and `M` are restricted along `i` from actions of `R`. -/
theorem isBalancedAlong_curryAddHom {R : Type*} [Semiring R] [Module Rᵐᵒᵖ N] [Module R M]
    {i : A →+* R} (hN : ∀ (a : A) (n : N), op a • n = op (i a) • n)
    (hM : ∀ (a : A) (m : M), a • m = i a • m) (χ : BalancedTensorProduct k A N M →+ P) :
    (curryAddHom χ).IsBalancedAlong i := fun a n m ↦ by
  rw [curryAddHom_apply, curryAddHom_apply, ← hN, balance, hM]

end TauCeti.BalancedTensorProduct
