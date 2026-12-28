/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Opposite
public import Mathlib.Algebra.Module.RingHom
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.Algebra.Ring.Opposite

/-!
# The right module structure on a monoid algebra along a homomorphism

A monoid homomorphism `φ : M →* N` makes `R[N]` a right module over `R[M]`, by right multiplication
through the induced map `R[M] → R[N]`. Right modules over a ring `S` are modules over `Sᵐᵒᵖ`.

## Main definitions

* `MonoidAlgebra.mapDomainRightModule R φ`: the right `R[M]`-module `R[N]`. It depends on `φ` and
  is not an instance.

## Main results

* `MonoidAlgebra.mapDomainRightModule_smul`: the action is `a • x = x * mapDomain φ a.unop`.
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

end MonoidAlgebra
