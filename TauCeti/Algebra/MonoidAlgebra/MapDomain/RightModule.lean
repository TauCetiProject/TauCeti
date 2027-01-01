/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Opposite
public import Mathlib.Algebra.Module.RingHom
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Algebra.MonoidAlgebra.Module

/-!
# The right module structure on a monoid algebra along a homomorphism

A monoid homomorphism `φ : M →* N` makes `R[N]` a right module over `R[M]`, by right multiplication
through the induced map `R[M] → R[N]`. Right modules over a ring `S` are modules over `Sᵐᵒᵖ`.

## Main definitions

* `MonoidAlgebra.mapDomainRightModule R φ`: the right `R[M]`-module `R[N]`. It depends on `φ` and
  is not an instance.

## Main results

* `MonoidAlgebra.mapDomainRightModule_smul`: the action is `a • x = x * mapDomain φ a.unop`.
* `MonoidAlgebra.smulCommClass_mapDomainRightModule`,
  `MonoidAlgebra.isScalarTower_mapDomainRightModule`: the action commutes with left multiplication
  by `R[N]` and is compatible with scalars.
-/

public section

namespace MonoidAlgebra

variable {R M N : Type*} [Semiring R] [Monoid M] [Monoid N] (φ : M →* N)

variable (R) in
/-- The right `R[M]`-module structure on `R[N]` through `φ : M →* N`, as a module over `R[M]ᵐᵒᵖ`:
`op a` acts by right multiplication by the image of `a`. It depends on `φ` and is not an
instance. -/
@[instance_reducible]
noncomputable def mapDomainRightModule : Module (MonoidAlgebra R M)ᵐᵒᵖ (MonoidAlgebra R N) :=
  Module.compHom _ (mapDomainRingHom R φ).op

/-- The right action of `mapDomainRightModule` is right multiplication by the image in `R[N]`. -/
@[simp]
theorem mapDomainRightModule_smul (a : (MonoidAlgebra R M)ᵐᵒᵖ) (x : MonoidAlgebra R N) :
    letI := mapDomainRightModule R φ
    a • x = x * mapDomain φ a.unop :=
  (rfl)

/-- The right `R[M]`-action of `mapDomainRightModule` commutes with left multiplication by `R[N]`,
so `R[N]` is a bimodule. -/
theorem smulCommClass_mapDomainRightModule :
    letI := mapDomainRightModule R φ
    SMulCommClass (MonoidAlgebra R N) (MonoidAlgebra R M)ᵐᵒᵖ (MonoidAlgebra R N) :=
  SMul.comp.smulCommClass' (α := MonoidAlgebra R N) (β := MonoidAlgebra R N)
    (mapDomainRingHom R φ).op

/-- The right `R[M]`-action of `mapDomainRightModule` is compatible with scalars that commute with
multiplication in `R`, for instance those of `R` when `R` is commutative. -/
theorem isScalarTower_mapDomainRightModule {S : Type*} [DistribSMul S R] [SMulCommClass S R R] :
    letI := mapDomainRightModule R φ
    IsScalarTower S (MonoidAlgebra R M)ᵐᵒᵖ (MonoidAlgebra R N) :=
  letI := mapDomainRightModule R φ
  ⟨fun s a x ↦ by
    have h : mapDomain φ (s • a.unop) = s • mapDomain φ a.unop := by
      ext; simp [Finsupp.mapDomain_smul]
    simp only [mapDomainRightModule_smul, MulOpposite.unop_smul, h, mul_smul_comm]⟩

end MonoidAlgebra
