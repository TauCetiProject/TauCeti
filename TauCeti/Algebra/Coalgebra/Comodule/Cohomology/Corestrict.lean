/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Cohomology.Acyclic
public import TauCeti.Algebra.Coalgebra.Comodule.Corestrict.Injective

/-!
# Acyclicity of restricted injectives

When `(g ⊗ f) ∘ Δ` is bijective, restriction along `f` takes injectives to retracts of cofree
comodules. Their positive-degree Hochschild cohomology therefore vanishes.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., I.4.12 and I.5.13.
-/

public section

open CategoryTheory Limits
open scoped TensorProduct

namespace TauCeti.Comodule.Cohomology

universe u v w y z

/-- Let `(g ⊗ f) ∘ Δ : C → W ⊗ D` be bijective. An injective `C`-comodule has no Hochschild
cohomology over `D` in positive degree. -/
theorem isZero_cohomology_succ_corestrict_of_bijective {k : Type u} [CommRing k] {C : Type v}
    [AddCommMonoid C] [Module k C] [Coalgebra k C] {D : Type w} [Semiring D] [Bialgebra k D]
    {W : Type z} [AddCommMonoid W] [Module k W] {f : C →ₗc[k] D} {g : C →ₗ[k] W}
    (h : Function.Bijective (TensorProduct.map g (f : C →ₗ[k] D) ∘ₗ Coalgebra.comul))
    (V : ComoduleCat.{u, v, max v w y z} k C) [Injective V] (n : ℕ) :
    IsZero (cohomology.{u, w, max v w y z} k D ((ComoduleCat.corestrict f).obj V) (n + 1)) := by
  let : AddCommGroup W := Module.addCommMonoidToAddCommGroup k
  exact isZero_cohomology_succ_of_retract_cofree.{u, w, max v w y z} k D
    ((ComoduleCat.corestrict f).obj V) (V ⊗[k] W)
    (ComoduleCat.corestrictRetractCofree.{u, v, w, y, z} h V) n

end TauCeti.Comodule.Cohomology
