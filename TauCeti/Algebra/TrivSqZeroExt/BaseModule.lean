/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Opposite
public import Mathlib.Algebra.TrivSqZeroExt.Basic

/-!
# The base ring as a module over a trivial square-zero extension

Mathlib's `TrivSqZeroExt.algebraBase` makes a commutative ring `R` a left module over
`TrivSqZeroExt R M` through the projection `fst`; `TrivSqZeroExt.algebraBase_smul` records that
`b • r = fst b * r`. Its right-hand counterpart is `TrivSqZeroExt.moduleMulOppositeBase`: any
semiring `R` is a right `TrivSqZeroExt R M`-module, that is, a `(TrivSqZeroExt R M)ᵐᵒᵖ`-module,
through `fst`, so that `M` acts by zero (`TrivSqZeroExt.moduleMulOppositeBase_smul`). For
commutative `R` the two actions agree (`TrivSqZeroExt.isCentralScalar_base`). Over the dual
numbers `k[ε]` these are the left and right modules `k[ε] ⧸ (ε)`.
-/

public section

open MulOpposite

namespace TrivSqZeroExt

section Left

variable {R : Type*} {M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [Module Rᵐᵒᵖ M]
  [IsCentralScalar R M]

attribute [local instance] algebraBase

/-- `b ∈ TrivSqZeroExt R M` acts on `R`, through `TrivSqZeroExt.algebraBase`, by multiplication by
`fst b`. -/
@[simp]
theorem algebraBase_smul (b : TrivSqZeroExt R M) (r : R) : b • r = fst b * r :=
  (rfl)

end Left

section Right

variable (R : Type*) (M : Type*) [Semiring R] [AddCommMonoid M] [Module R M] [Module Rᵐᵒᵖ M]
  [SMulCommClass R Rᵐᵒᵖ M]

/-- `R` as a right module over `TrivSqZeroExt R M` through `fst`: `r • b = r * fst b`. Not an
instance, like `TrivSqZeroExt.algebraBase`: it is a non-canonical choice of right action on `R`. -/
abbrev moduleMulOppositeBase : Module (TrivSqZeroExt R M)ᵐᵒᵖ R :=
  Module.compHom R (RingHom.op (fstHom ℕ R M).toRingHom)

attribute [local instance] moduleMulOppositeBase

variable {R M}

/-- `b ∈ (TrivSqZeroExt R M)ᵐᵒᵖ` acts on `R` by right multiplication by `fst (unop b)`. -/
@[simp]
theorem moduleMulOppositeBase_smul (b : (TrivSqZeroExt R M)ᵐᵒᵖ) (r : R) :
    b • r = r * fst (unop b) :=
  (rfl)

end Right

section Central

variable (R : Type*) (M : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M] [Module Rᵐᵒᵖ M]
  [IsCentralScalar R M]

attribute [local instance] algebraBase moduleMulOppositeBase

/-- Over a commutative semiring `R`, the left action `TrivSqZeroExt.algebraBase` and the right
action `TrivSqZeroExt.moduleMulOppositeBase` of `TrivSqZeroExt R M` on `R` agree, so `R` is a
`TrivSqZeroExt R M`-bimodule with central scalars. -/
theorem isCentralScalar_base : IsCentralScalar (TrivSqZeroExt R M) R :=
  ⟨fun b r ↦ by rw [moduleMulOppositeBase_smul, unop_op, algebraBase_smul, mul_comm]⟩

end Central

end TrivSqZeroExt
