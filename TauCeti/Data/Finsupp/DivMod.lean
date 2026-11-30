/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Finsupp
public import Mathlib.Algebra.Order.Group.Nat
public import Mathlib.Data.Fin.Basic
public import Mathlib.Order.Preorder.Finsupp
import Mathlib.Data.Finsupp.SMulWithZero

/-!
# Entrywise division with remainder of exponents

Dividing every entry of an exponent `α : σ →₀ ℕ` by `p` with remainder writes `α` as
`p • μ + ν` with `ν i < p` for all `i`, where `μ` and `ν` are the entrywise quotients and
remainders. For `0 < p` the pair of remainders, valued in `Fin p`, and quotients determines `α`.

## Main definitions

* `Finsupp.modDivEquiv`: for `0 < p`, the equivalence `α ↦ (α % p, α / p)` between `σ →₀ ℕ` and
  `(σ →₀ Fin p) × (σ →₀ ℕ)`.

## Main results

* `Finsupp.equivFunOnFinite_symm_sub_one_lt`, `Finsupp.mapRange_finVal_le_sub_one`: the constant
  exponent vector at `p - 1` is below `p` and bounds all residue exponent vectors.
* `Finsupp.nsmul_mapRange_div_add_mapRange_mod`: `p • (α / p) + α % p = α` entrywise.
* `Finsupp.modDivEquiv_nsmul_add`: adding `p • γ` keeps the remainders and adds `γ` to the
  quotients.
* `Finsupp.nsmul_add_eq_nsmul_add_iff`: `p • μ + ν` determines `μ` and `ν` when the entries of `ν`
  are below `p`.
* `Finsupp.nsmul_add_injective`: for `p ≠ 0`, `μ ↦ p • μ + ν` is injective.
-/

public section

namespace Finsupp

variable {σ : Type*} (p : ℕ)

/-- Each coordinate of the constant exponent vector at `n - 1` is below the positive modulus. -/
theorem equivFunOnFinite_symm_sub_one_lt {n : ℕ} [Finite σ] (hn : n ≠ 0) (i : σ) :
    (equivFunOnFinite.symm fun _ : σ ↦ n - 1) i < n := by
  simpa using Nat.sub_one_lt hn

/-- A residue exponent vector is coordinatewise at most the constant vector at `n - 1`. -/
theorem mapRange_finVal_le_sub_one {n : ℕ} [NeZero n] [Finite σ] (β : σ →₀ Fin n) :
    β.mapRange Fin.val (Fin.val_zero n) ≤ (equivFunOnFinite.symm fun _ : σ ↦ n - 1) :=
  fun i ↦ by simpa using Nat.le_sub_one_of_lt (β i).isLt

/-- Every exponent is `p • μ + ν` for its entrywise quotients `μ` and remainders `ν` by `p`. -/
theorem nsmul_mapRange_div_add_mapRange_mod (α : σ →₀ ℕ) :
    p • α.mapRange (· / p) (Nat.zero_div p) + α.mapRange (· % p) (Nat.zero_mod p) = α := by
  ext i
  simp [Nat.div_add_mod]

/-- An exponent `p • μ + ν` whose entries of `ν` are all below `p` determines its entrywise
quotient `μ` and remainder `ν` by `p`. -/
theorem nsmul_add_eq_nsmul_add_iff {μ μ' ν ν' : σ →₀ ℕ} (hν : ∀ i, ν i < p) (hν' : ∀ i, ν' i < p) :
    p • μ + ν = p • μ' + ν' ↔ μ = μ' ∧ ν = ν' := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h.1, h.2]⟩
  have hi (i : σ) : p * μ i + ν i = p * μ' i + ν' i := by simpa using DFunLike.congr_fun h i
  have hνν' : ν = ν' := by
    ext i
    simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt (hν i), Nat.mod_eq_of_lt (hν' i)] using
      congrArg (· % p) (hi i)
  subst hνν'
  refine ⟨Finsupp.ext fun i ↦ ?_, rfl⟩
  have hp : 0 < p := Nat.zero_lt_of_lt (hν i)
  exact Nat.eq_of_mul_eq_mul_left hp (by simpa using hi i)

section ModDivEquiv

variable [NeZero p]

/-- Adding a fixed exponent after scaling by `p ≠ 0` is injective on exponents. -/
theorem nsmul_add_injective (ν : σ →₀ ℕ) : Function.Injective fun μ : σ →₀ ℕ ↦ p • μ + ν :=
  (add_left_injective ν).comp (nsmul_right_injective (NeZero.ne p))

/-- For `0 < p`, an exponent `α` is determined by its entrywise remainders by `p`, valued in
`Fin p`, and its entrywise quotients by `p`: `α = p • (α / p) + α % p`. -/
noncomputable def modDivEquiv : (σ →₀ ℕ) ≃ (σ →₀ Fin p) × (σ →₀ ℕ) where
  toFun α := (α.mapRange (Fin.ofNat p) (Fin.ofNat_zero p), α.mapRange (· / p) (Nat.zero_div p))
  invFun βγ := βγ.1.mapRange Fin.val (Fin.val_zero p) + p • βγ.2
  left_inv α := by
    ext i
    simp [Nat.mod_add_div]
  right_inv βγ := by
    have hp : 0 < p := Nat.pos_of_neZero p
    ext i
    · simp [Nat.mod_eq_of_lt (βγ.1 i).isLt]
    · simp [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt (βγ.1 i).isLt]

/-- The first component of `modDivEquiv p α` is the vector of remainders of `α` by `p`. -/
@[simp]
theorem modDivEquiv_apply_fst (α : σ →₀ ℕ) :
    (modDivEquiv p α).1 = α.mapRange (Fin.ofNat p) (Fin.ofNat_zero p) :=
  (rfl)

/-- The second component of `modDivEquiv p α` is the vector of quotients of `α` by `p`. -/
@[simp]
theorem modDivEquiv_apply_snd (α : σ →₀ ℕ) :
    (modDivEquiv p α).2 = α.mapRange (· / p) (Nat.zero_div p) :=
  (rfl)

/-- The inverse of `modDivEquiv p` sends remainders `β` and quotients `γ` to `β + p • γ`. -/
@[simp]
theorem modDivEquiv_symm_apply (βγ : (σ →₀ Fin p) × (σ →₀ ℕ)) :
    (modDivEquiv p).symm βγ = βγ.1.mapRange Fin.val (Fin.val_zero p) + p • βγ.2 :=
  (rfl)

/-- Adding `p • γ` to an exponent keeps its remainders by `p` and adds `γ` to its quotients. -/
theorem modDivEquiv_nsmul_add (γ α : σ →₀ ℕ) :
    modDivEquiv p (p • γ + α) = ((modDivEquiv p α).1, γ + (modDivEquiv p α).2) := by
  have hp : 0 < p := Nat.pos_of_neZero p
  ext i
  · simp
  · simp [Nat.mul_add_div hp]

end ModDivEquiv

end Finsupp
