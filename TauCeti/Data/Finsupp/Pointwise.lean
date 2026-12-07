/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.NonUnitalHom
public import Mathlib.Data.Finsupp.Pointwise
public import Mathlib.Data.Finsupp.SMul
public import Mathlib.Data.Finsupp.SMulWithZero

/-!
# Scalars and the pointwise product of finitely supported functions

If scalars from `R` associate, respectively commute, with the multiplication of `M`, then they
associate, respectively commute, with the pointwise product on `ι →₀ M`. With `M = R` a
commutative semiring, this makes `ι →₀ R` a nonunital `R`-algebra in the sense of
`IsScalarTower R (ι →₀ R) (ι →₀ R)` and `SMulCommClass R (ι →₀ R) (ι →₀ R)`.

The coercion `ι →₀ M → ι → M` is a homomorphism of nonunital `R`-algebras for the pointwise
products, `Finsupp.coeFnNonUnitalAlgHom`.

Functions `s : ι → ℕ` act on exponents `μ : ι →₀ ℕ` by the pointwise product
`(s • μ) i = s i * μ i` (`Finsupp.pointwiseScalarSemiring`). For nonzero entries `s i` this
action is injective, and dividing each entry `α i` by `s i` with remainder writes every exponent
`α` as `s • μ + ν` with `ν i < s i`. This is the exponent arithmetic of the substitution
`X i ↦ X i ^ s i` in power series.

## Main results

* `Finsupp.const_pointwise_smul`: the pointwise action of a constant function `fun _ ↦ b` is the
  scalar action of `b`.
* `Finsupp.support_pointwise_smul_subset`: the support of `s • μ` lies in that of `μ`.
* `Finsupp.pointwise_smul_right_injective`: for nonzero `s i`, `μ ↦ s • μ` is injective.
* `Finsupp.exists_pointwise_smul_add_eq`: every exponent is `s • μ + ν` with `ν i < s i`.
* `Finsupp.exists_pointwise_smul_eq_of_forall_dvd`: an exponent whose entries are divisible by
  the entries of `s` is `s • μ`.
-/

public section

namespace Finsupp

variable (ι R M : Type*)

section ScalarTower

variable [MulZeroClass M] [SMulZeroClass R M]

/-- Scalars associate with the pointwise product of finitely supported functions on the left. -/
instance instIsScalarTowerPointwise [IsScalarTower R M M] : IsScalarTower R (ι →₀ M) (ι →₀ M) :=
  ⟨fun a f g ↦ Finsupp.ext fun i ↦ by simp [smul_mul_assoc]⟩

/-- Scalars commute past the pointwise product of finitely supported functions on the right. -/
instance instSMulCommClassPointwise [SMulCommClass R M M] : SMulCommClass R (ι →₀ M) (ι →₀ M) :=
  ⟨fun a f g ↦ Finsupp.ext fun i ↦ by simp [mul_smul_comm]⟩

end ScalarTower

section NonUnitalAlgHom

variable {ι M} [Monoid R] [NonUnitalNonAssocSemiring M] [DistribMulAction R M]

/-- The coercion of finitely supported functions to functions, as a homomorphism of nonunital
`R`-algebras for the pointwise products. -/
def coeFnNonUnitalAlgHom : (ι →₀ M) →ₙₐ[R] (ι → M) where
  toFun f := f
  map_smul' := coe_smul
  map_zero' := coe_zero
  map_add' := coe_add
  map_mul' := coe_mul

/-- `Finsupp.coeFnNonUnitalAlgHom` is the coercion to functions. -/
@[simp]
theorem coeFnNonUnitalAlgHom_apply (f : ι →₀ M) :
    coeFnNonUnitalAlgHom (ι := ι) (M := M) R f = f :=
  (rfl)

end NonUnitalAlgHom

section PointwiseSMulExponent

variable {ι}

/-- The pointwise action of a constant function is the scalar action. -/
@[simp]
theorem const_pointwise_smul {β : Type*} [Semiring β] (b : β) (g : ι →₀ β) :
    (fun _ ↦ b : ι → β) • g = b • g :=
  Finsupp.ext fun _ ↦ by simp [coe_pointwise_smul]

variable {s : ι → ℕ}

/-- The support of a pointwise multiple `s • μ` lies in the support of `μ`. -/
theorem support_pointwise_smul_subset (μ : ι →₀ ℕ) : (s • μ).support ⊆ μ.support := fun i hi ↦ by
  simp only [mem_support_iff, coe_pointwise_smul, smul_eq_mul] at hi ⊢
  exact right_ne_zero_of_mul hi

/-- Multiplying every entry of an exponent by a nonzero factor `s i` is injective. -/
theorem pointwise_smul_right_injective (hs : ∀ i, s i ≠ 0) :
    Function.Injective fun μ : ι →₀ ℕ ↦ s • μ := fun μ μ' h ↦
  Finsupp.ext fun i ↦ Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (hs i))
    (by simpa using DFunLike.congr_fun h i)

/-- The exponent `i ↦ f (α i) (s i)` for an operation `f` with `f 0 n = 0`, such as the entrywise
quotient or remainder of `α` by `s`; it is supported in the support of `α`. -/
private noncomputable def entrywise (f : ℕ → ℕ → ℕ) (hf : ∀ n, f 0 n = 0) (s : ι → ℕ) (α : ι →₀ ℕ) :
    ι →₀ ℕ :=
  onFinset α.support (fun i ↦ f (α i) (s i)) fun i h ↦
    mem_support_iff.mpr fun h0 ↦ h (by simp [h0, hf])

/-- Every exponent `α` is `s • μ + ν` with `ν i < s i` for all `i`, for the entrywise quotients
`μ i = α i / s i` and remainders `ν i = α i % s i`. -/
theorem exists_pointwise_smul_add_eq (hs : ∀ i, s i ≠ 0) (α : ι →₀ ℕ) :
    ∃ μ ν : ι →₀ ℕ, (∀ i, ν i < s i) ∧ s • μ + ν = α :=
  ⟨entrywise (· / ·) Nat.zero_div s α, entrywise (· % ·) Nat.zero_mod s α,
    fun i ↦ by simpa [entrywise] using Nat.mod_lt _ (Nat.pos_of_ne_zero (hs i)),
    Finsupp.ext fun i ↦ by simp [entrywise, Nat.div_add_mod]⟩

/-- An exponent `α` with `s i ∣ α i` for all `i` is `s • μ` for its entrywise quotients `μ`. -/
theorem exists_pointwise_smul_eq_of_forall_dvd {α : ι →₀ ℕ} (h : ∀ i, s i ∣ α i) :
    ∃ μ : ι →₀ ℕ, s • μ = α :=
  ⟨entrywise (· / ·) Nat.zero_div s α,
    Finsupp.ext fun i ↦ by simp [entrywise, Nat.mul_div_cancel' (h i)]⟩

end PointwiseSMulExponent

end Finsupp
