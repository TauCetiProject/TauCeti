/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
import TauCeti.LinearAlgebra.SymmetricAlgebra.Derivation.Basic

/-!
# The gradient on a symmetric algebra: definition and calculation rules

Let `M` be a module over a commutative semiring `R`, and let `ξ : Module.Dual R M`. Pulling back the
`R`-module structure on `M` along `SymmetricAlgebra.lift ξ` equips `M` with a
`SymmetricAlgebra R M`-module structure. Extending `LinearMap.id : M →ₗ[R] M` via
`SymmetricAlgebra.mkDerivation` then produces a derivation `SymmetricAlgebra R M → M`, the
**gradient** at `ξ`, bundled as the linear map
`SymmetricAlgebra.gradient ξ : SymmetricAlgebra R M →ₗ[R] M`.

At `ξ = 0` it takes the degree-one part of an element, and is a linear left inverse of
`SymmetricAlgebra.ι`, the analogue for symmetric algebras of Mathlib's `ExteriorAlgebra.ιInv`.

This file has few imports, so that the basic theory of symmetric algebras can use the gradient. Its
relation to directional derivatives and coordinates is in
`TauCeti.LinearAlgebra.SymmetricAlgebra.Gradient`.

## Main definitions

* `SymmetricAlgebra.gradient`: the gradient at `ξ : Module.Dual R M`, bundled as an
  `R`-linear map `SymmetricAlgebra R M →ₗ[R] M`; `gradient ξ p` is the gradient vector in `M`
  of `p : SymmetricAlgebra R M` at `ξ`.

## Main results

* `SymmetricAlgebra.gradient_ι`, `SymmetricAlgebra.gradient_algebraMap`,
  `SymmetricAlgebra.gradient_mul`, `SymmetricAlgebra.gradient_pow`: generator, scalar, product,
  and power rules.
-/

public section

namespace SymmetricAlgebra

section CommSemiring

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

private noncomputable abbrev gradientModule (ξ : Module.Dual R M) :
    Module (SymmetricAlgebra R M) M :=
  Module.compHom M (lift ξ).toRingHom

private theorem gradientScalarTower (ξ : Module.Dual R M) :
    letI := gradientModule ξ
    IsScalarTower R (SymmetricAlgebra R M) M :=
  letI := gradientModule ξ
  IsScalarTower.of_algebraMap_smul fun r m ↦ by
    simp [MulAction.compHom_smul_def, (lift ξ).commutes]

private noncomputable def gradientDerivation (ξ : Module.Dual R M) :
    letI := gradientModule ξ
    Derivation R (SymmetricAlgebra R M) M :=
  letI := gradientModule ξ
  letI := gradientScalarTower ξ
  mkDerivation (LinearMap.id : M →ₗ[R] M)

/-- The gradient at `ξ ∈ M*` of symmetric tensors read as polynomial functions on `M*`, bundled
as an `R`-linear map `SymmetricAlgebra R M →ₗ[R] M`: the unique `R`-derivation
`SymmetricAlgebra R M → M` (with `SymmetricAlgebra R M` acting on `M` via
`SymmetricAlgebra.lift ξ`) sending each generator `ι R M x` to `x`. -/
noncomputable def gradient (ξ : Module.Dual R M) : SymmetricAlgebra R M →ₗ[R] M :=
  letI := gradientModule ξ
  (gradientDerivation ξ).toLinearMap

/-- Every scalar in `SymmetricAlgebra R M` has zero gradient. -/
@[simp]
theorem gradient_algebraMap (r : R) (ξ : Module.Dual R M) :
    gradient ξ (algebraMap R (SymmetricAlgebra R M) r) = 0 :=
  letI := gradientModule ξ
  Derivation.map_algebraMap (gradientDerivation ξ) r

@[simp]
theorem gradient_one (ξ : Module.Dual R M) :
    gradient ξ (1 : SymmetricAlgebra R M) = 0 :=
  letI := gradientModule ξ
  (gradientDerivation ξ).map_one_eq_zero

@[simp]
theorem gradient_natCast (n : ℕ) (ξ : Module.Dual R M) :
    gradient ξ (n : SymmetricAlgebra R M) = 0 := by
  simpa using gradient_algebraMap (R := R) (M := M) (n : R) ξ

@[simp]
theorem gradient_ofNat (n : ℕ) [n.AtLeastTwo] (ξ : Module.Dual R M) :
    gradient ξ (ofNat(n) : SymmetricAlgebra R M) = 0 :=
  gradient_natCast n ξ

/-- The gradient of a symmetric generator `ι x` is `x` at every `ξ`. -/
@[simp]
theorem gradient_ι (x : M) (ξ : Module.Dual R M) :
    gradient ξ (ι R M x) = x :=
  letI := gradientModule ξ
  letI := gradientScalarTower ξ
  mkDerivation_ι (LinearMap.id : M →ₗ[R] M) x

/-- **Product rule for `gradient`.** -/
@[simp]
theorem gradient_mul (p q : SymmetricAlgebra R M) (ξ : Module.Dual R M) :
    gradient ξ (p * q) = lift ξ p • gradient ξ q + lift ξ q • gradient ξ p :=
  letI := gradientModule ξ
  (gradientDerivation ξ).leibniz p q

/-- **Power rule for `gradient`.** -/
@[simp]
theorem gradient_pow (p : SymmetricAlgebra R M) (n : ℕ) (ξ : Module.Dual R M) :
    gradient ξ (p ^ n) = (n • lift ξ p ^ (n - 1)) • gradient ξ p := by
  let := gradientModule ξ
  have h : gradient ξ (p ^ n) = n • (lift ξ (p ^ (n - 1)) • gradient ξ p) :=
    (gradientDerivation ξ).leibniz_pow p n
  rw [h, map_pow, ← Nat.cast_smul_eq_nsmul R, ← Nat.cast_smul_eq_nsmul R, smul_smul, smul_eq_mul]

end CommSemiring

section CommRing

variable {R M : Type*} [CommRing R] [AddCommMonoid M] [Module R M]

@[simp]
theorem gradient_intCast (z : ℤ) (ξ : Module.Dual R M) :
    gradient ξ (z : SymmetricAlgebra R M) = 0 := by
  simpa using gradient_algebraMap (R := R) (M := M) (z : R) ξ

end CommRing

end SymmetricAlgebra
