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
action is injective; this is the exponent arithmetic of the substitution `X i ↦ X i ^ s i` in
power series. Entrywise division by `s` with remainder is in `TauCeti.Data.Finsupp.DivMod`.

## Main results

* `Finsupp.const_pointwise_smul`: the pointwise action of a constant function `fun _ ↦ b` is the
  scalar action of `b`.
* `Finsupp.support_pointwise_smul_subset`: the support of `s • μ` lies in that of `μ`.
* `Finsupp.pointwise_smul_right_injective`: for nonzero `s i`, `μ ↦ s • μ` is injective.
* `Finsupp.pointwiseScalar_smul_apply`: `(f • g) a = f a • g a` for Mathlib's pointwise action
  `Finsupp.pointwiseScalar` of functions `α → β` on `α →₀ γ`, which is a definition, not an
  instance.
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
  map_smul' := FunLike.coe_smul
  map_zero' := FunLike.coe_zero
  map_add' := FunLike.coe_add
  map_mul' := FunLike.coe_mul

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

end PointwiseSMulExponent

section PointwiseScalar

variable {α β γ : Type*} [Zero γ] [SMulZeroClass β γ]

/-- Evaluation of the pointwise action `Finsupp.pointwiseScalar` of functions `α → β` on
`α →₀ γ`: `(f • g) a = f a • g a`. Mathlib makes `pointwiseScalar` a definition rather than an
instance, so proofs install it locally; this lemma spares them from unfolding it. -/
@[simp]
theorem pointwiseScalar_smul_apply (f : α → β) (g : α →₀ γ) (a : α) :
    (letI : SMul (α → β) (α →₀ γ) := pointwiseScalar; f • g) a = f a • g a :=
  (rfl)

end PointwiseScalar

end Finsupp
