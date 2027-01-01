/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.AsModule
public import TauCeti.RepresentationTheory.BaseChange
import TauCeti.RepresentationTheory.BaseChange.Free

/-!
# Extension of scalars preserves projective representations

Let `ρ` be a representation of a monoid `G` over a commutative semiring `A`, and let `L` be a
commutative `A`-algebra. If the `A[G]`-module of `ρ` is projective, then so is the `L[G]`-module of
`L ⊗[A] ρ`. Indeed `ρ` is a retract of a free representation `A[G]^(X)`, and the scalar extension of
that one is `L[G]^(X)` (`Representation.baseChangeFreeEquiv`).

## Main results

* `Representation.moduleProjective_asModule_baseChange`: the `L[G]`-module of `L ⊗[A] ρ` is
  projective if the `A[G]`-module of `ρ` is.
-/

public section

open scoped MonoidAlgebra TensorProduct

namespace Representation

variable {A G : Type*} [CommSemiring A] [Monoid G] (L : Type*) [CommSemiring L] [Algebra A L]

variable {V : Type*} [AddCommMonoid V] [Module A V] (ρ : Representation A G V)

/-- **Extension of scalars preserves projectivity.** If the `A[G]`-module of `ρ` is projective, then
so is the `L[G]`-module of `L ⊗[A] ρ`. -/
instance moduleProjective_asModule_baseChange [Module.Projective A[G] ρ.asModule] :
    Module.Projective L[G] (baseChange L ρ).asModule := by
  obtain ⟨F, S, hFS⟩ := ρ.exists_retract_free_of_projective
  have : Module.Free L[G] (free L G V).asModule := free_asModule_free L G V
  have : Module.Projective L[G] (baseChange L (free A G V)).asModule :=
    .of_equiv (TauCeti.Representation.asModuleLinearEquivOfEquiv (baseChangeFreeEquiv L V)).symm
  refine .of_split (IntertwiningMap.equivLinearMapAsModule _ _ (S.baseChange L))
    (IntertwiningMap.equivLinearMapAsModule _ _ (F.baseChange L)) ?_
  have h : (F.baseChange L).comp (S.baseChange L) = .id (baseChange L ρ) :=
    IntertwiningMap.ext (TensorProduct.AlgebraTensorModule.curry_injective (by ext v; simp [hFS]))
  rw [← IntertwiningMap.equivLinearMapAsModule_comp, h]
  ext v
  rw [IntertwiningMap.equivLinearMapAsModule_apply, LinearMap.id_apply]
  -- The vectors of `(baseChange L ρ).asModule` are those of `L ⊗[A] V`.
  exact IntertwiningMap.id_apply (ρ := baseChange L ρ) v

end Representation
