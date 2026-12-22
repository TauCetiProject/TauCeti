/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.End.Exp

/-!
# Exponentials of locally nilpotent derivations of a bilinear pairing

Let `f : M × N → P` be a bilinear pairing and let `D₁`, `D₂`, `D₃` be locally nilpotent
endomorphisms of `M`, `N` and `P` with `D₃ (f x y) = f x (D₂ y) + f (D₁ x) y`. Then the
exponentials satisfy `exp D₃ (f x y) = f (exp D₁ x) (exp D₂ y)`. For the multiplication of an
algebra, commutative or not, this says that the exponential of a locally nilpotent derivation is
multiplicative.

`LinearMap.exp_bilinear_of_leibniz` is the same statement for nilpotent endomorphisms.

## Main results

* `LinearMap.locallyNilpotentExp_bilinear_of_leibniz`: the statement for a bilinear pairing.
* `Module.End.locallyNilpotentExp_mul_of_leibniz`: the statement for the product of an algebra.
-/

public section

open TensorProduct Module.End

namespace LinearMap

variable {R M N P : Type*} [CommSemiring R]
  [AddCommGroup M] [Module R M] [Module ℚ M]
  [AddCommGroup N] [Module R N] [Module ℚ N]
  [AddCommGroup P] [Module R P] [Module ℚ P]

omit [Module ℚ M] [Module ℚ N] in
/-- An endomorphism of a tensor product is locally nilpotent as soon as it is so at the pure
tensors. -/
private theorem exists_pow_apply_eq_zero_of_tmul {D : Module.End R (M ⊗[R] N)}
    (h : ∀ x y, ∃ n, (D ^ n) (x ⊗ₜ[R] y) = 0) (z : M ⊗[R] N) : ∃ n, (D ^ n) z = 0 := by
  induction z with
  | tmul x y => exact h x y
  | add z w hz hw =>
    obtain ⟨n, hn⟩ := hz
    obtain ⟨m, hm⟩ := hw
    exact ⟨max n m, by rw [map_add, pow_map_zero_of_le (le_max_left n m) hn,
      pow_map_zero_of_le (le_max_right n m) hm, add_zero]⟩

/-- **A bilinear pairing intertwines the exponentials of locally nilpotent endomorphisms** that
satisfy the Leibniz rule for it. -/
theorem locallyNilpotentExp_bilinear_of_leibniz (f : M →ₗ[R] N →ₗ[R] P)
    {D₁ : Module.End R M} {D₂ : Module.End R N} {D₃ : Module.End R P}
    (h : ∀ x y, D₃ (f x y) = f x (D₂ y) + f (D₁ x) y)
    (h₁ : ∀ x, ∃ n, (D₁ ^ n) x = 0) (h₂ : ∀ y, ∃ n, (D₂ ^ n) y = 0)
    (h₃ : ∀ z, ∃ n, (D₃ ^ n) z = 0) (x : M) (y : N) :
    locallyNilpotentExp D₃ h₃ (f x y) =
      f (locallyNilpotentExp D₁ h₁ x) (locallyNilpotentExp D₂ h₂ y) := by
  have hL : ∀ z, ∃ n, ((D₂.lTensor M) ^ n) z = 0 :=
    exists_pow_apply_eq_zero_of_tmul fun x y ↦ (h₂ y).imp fun n hn ↦ by
      rw [LinearMap.lTensor_pow, lTensor_tmul, hn, tmul_zero]
  have hR : ∀ z, ∃ n, ((D₁.rTensor N) ^ n) z = 0 :=
    exists_pow_apply_eq_zero_of_tmul fun x y ↦ (h₁ x).imp fun n hn ↦ by
      rw [LinearMap.rTensor_pow, rTensor_tmul, hn, zero_tmul]
  have hc : Commute (D₂.lTensor M) (D₁.rTensor N) := by ext; simp
  have hf := map_locallyNilpotentExp (D₂.lTensor M + D₁.rTensor N)
    (exists_pow_add_apply_eq_zero_of_commute hc hL hR) h₃ (TensorProduct.lift f)
    (fun z ↦ by induction z with
      | tmul x y => simp [h]
      | add z w hz hw => rw [map_add, map_add, hz, hw, map_add, map_add]) (x ⊗ₜ y)
  have hx : locallyNilpotentExp (D₁.rTensor N) hR (x ⊗ₜ y) = locallyNilpotentExp D₁ h₁ x ⊗ₜ y :=
    (map_locallyNilpotentExp D₁ h₁ hR ((TensorProduct.mk R M N).flip y) (fun _ ↦ by simp) x).symm
  have hy (x' : M) :
      locallyNilpotentExp (D₂.lTensor M) hL (x' ⊗ₜ y) = x' ⊗ₜ locallyNilpotentExp D₂ h₂ y :=
    (map_locallyNilpotentExp D₂ h₂ hL (TensorProduct.mk R M N x') (fun _ ↦ by simp) y).symm
  rw [locallyNilpotentExp_add_of_commute _ hL hc hR, hx, hy] at hf
  simpa using hf.symm

end LinearMap

/-- **The exponential of a locally nilpotent derivation is multiplicative.** The algebra need not
be commutative or associative. -/
theorem Module.End.locallyNilpotentExp_mul_of_leibniz {R A : Type*} [CommSemiring R]
    [NonUnitalNonAssocRing A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A]
    [Module ℚ A] {D : Module.End R A} (h : ∀ x y, D (x * y) = x * D y + D x * y)
    (hD : ∀ x, ∃ n, (D ^ n) x = 0) (x y : A) :
    locallyNilpotentExp D hD (x * y) =
      locallyNilpotentExp D hD x * locallyNilpotentExp D hD y :=
  LinearMap.locallyNilpotentExp_bilinear_of_leibniz (LinearMap.mul R A) h hD hD hD x y
