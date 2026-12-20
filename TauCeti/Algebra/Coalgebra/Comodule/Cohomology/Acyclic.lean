/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Cohomology.LongExactSequence
public import TauCeti.Algebra.Coalgebra.Comodule.Hochschild.Cofree
public import TauCeti.Algebra.Coalgebra.Comodule.EnoughInjectives
public import TauCeti.Algebra.Coalgebra.Comodule.Corestrict.Injective
import Mathlib.Algebra.Group.Ext

/-!
# Hochschild acyclicity of cofree and injective comodules

Cofree comodules have no positive-degree Hochschild cohomology, by the counit contracting
homotopy. An injective comodule is a retract of its cofree comodule, hence is acyclic too.
The theorem `isZero_cohomology_succ_corestrict_of_bijective` proves that restriction of
an injective along `f` is acyclic when `(g ⊗ f) ∘ Δ` is bijective.
No flatness is required for these vanishing results.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, Part I, §§4.7, 4.12, 4.14–4.16, 5.13.
-/

public section

open CategoryTheory Limits

namespace TauCeti.Comodule.Cohomology

universe u v w

variable (R : Type u) [CommRing R] (H : Type v) [Semiring H] [Bialgebra R H]

attribute [local instance] cofree

/-- The Hochschild cohomology of a cofree comodule vanishes in positive degrees. -/
theorem isZero_cohomology_succ_cofree (N : Type (max v w)) [AddCommGroup N] [Module R N] (n : ℕ) :
    IsZero ((cohomologyFunctor R H (n + 1)).obj (ComoduleCat.cofree R H N)) := by
  -- The bundled cofree comodule carries the additive group structure of a comodule over a ring,
  -- which agrees with that of the tensor product `N ⊗ H` as both have the same addition.
  rw [cohomologyFunctor_obj]
  convert isZero_homology_hochschildComplex_cofree R H N n using 3
  exact AddCommGroup.ext rfl

/-- A retract of a cofree comodule has no positive-degree Hochschild cohomology. -/
theorem isZero_cohomology_succ_retract_cofree
    (X : ComoduleCat.{u, v, max v w} R H) (N : Type (max v w)) [AddCommGroup N] [Module R N]
    (r : Retract X (ComoduleCat.cofree R H N)) (n : ℕ) :
    IsZero (cohomology R H X (n + 1)) := by
  let F := cohomologyFunctor.{u, v, w} R H (n + 1)
  have hz : IsZero (F.obj (ComoduleCat.cofree R H N)) := isZero_cohomology_succ_cofree R H N n
  rw [← cohomologyFunctor_obj]
  exact IsZero.of_epi (r.map F).r hz

/-- An injective comodule over a bialgebra has no positive-degree Hochschild cohomology:
its coaction embeds it as a direct summand of the cofree comodule on its underlying module. -/
theorem isZero_cohomology_succ_of_injective (X : ComoduleCat.{u, v, max v w} R H) [Injective X]
    (n : ℕ) : IsZero (cohomology R H X (n + 1)) := by
  exact isZero_cohomology_succ_retract_cofree R H X X (ComoduleCat.retractCofree.{u, v, w} X) n

universe y z
open scoped TensorProduct

/-- Let `(g ⊗ f) ∘ Δ : C → W ⊗ D` be bijective. An injective `C`-comodule has no Hochschild
cohomology over `D` in positive degree. -/
theorem isZero_cohomology_succ_corestrict_of_bijective {k : Type u} [CommRing k] {C : Type v}
    [AddCommMonoid C] [Module k C] [Coalgebra k C] {D : Type w} [Semiring D] [Bialgebra k D]
    {W : Type z} [AddCommMonoid W] [Module k W] {f : C →ₗc[k] D} {g : C →ₗ[k] W}
    (h : Function.Bijective (TensorProduct.map g (f : C →ₗ[k] D) ∘ₗ Coalgebra.comul))
    (V : ComoduleCat.{u, v, max v w y z} k C) [Injective V] (n : ℕ) :
    IsZero (cohomology.{u, w, max v w y z} k D ((ComoduleCat.corestrict f).obj V) (n + 1)) := by
  let : AddCommGroup W := Module.addCommMonoidToAddCommGroup k
  exact isZero_cohomology_succ_retract_cofree.{u, w, max v y z} k D
    ((ComoduleCat.corestrict f).obj V) (V ⊗[k] W)
    (ComoduleCat.corestrictRetractCofree.{u, v, w, y, z} h V) n

end TauCeti.Comodule.Cohomology
