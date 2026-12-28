/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Cohomology.Acyclic
public import TauCeti.Algebra.Coalgebra.Comodule.Induced.Injective
public import TauCeti.Algebra.Coalgebra.Comodule.Induced.Trivial
public import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive.Splitting
public import TauCeti.RingTheory.Flat.Semisimple

/-!
# Induction from a linearly reductive group is exact

Let `D` be a linearly reductive coalgebra over a field `k`, for example the coordinate algebra of a
torus, or of a reductive group in characteristic zero. Every `D`-comodule is completely reducible,
without a finiteness condition. Therefore every `D`-comodule is injective and every epimorphism of
`D`-comodules has a section.

For a morphism of coalgebras `f : C → D` this file deduces that the induction functor `Ind_f`
preserves epimorphisms. It also deduces that an induced comodule is injective. If `C` is a
bialgebra, then the induced comodule has no Hochschild cohomology in positive degree. For affine
groups `H → G` with `H` linearly reductive this says that `Ind_H^G` is exact and that
`Hⁿ(G, Ind_H^G V) = 0` for `n > 0`.

## Main results

* `TauCeti.ComoduleCat.isSplitMono_of_isCompletelyReducible`: a monomorphism into a completely
  reducible comodule has a retraction.
* `TauCeti.ComoduleCat.injective_of_isLinearlyReductive`: every comodule over a linearly reductive
  coalgebra is injective.
* `TauCeti.ComoduleCat.isSplitEpi_of_isLinearlyReductive`: every epimorphism has a section.
* `CoalgHom.preservesEpimorphisms_inducedFunctor_of_isLinearlyReductive`: induction
  preserves epimorphisms and is therefore exact by its adjunction.
* `CoalgHom.injective_inducedFunctor_obj_of_isLinearlyReductive`: induced comodules are
  injective.
* `BialgHom.injective_tensor_inducedTrivial`: tensoring with `inducedTrivial f` for a linearly
  reductive target gives an injective comodule.
* `CoalgHom.isZero_cohomology_succ_inducedFunctor_obj_of_isLinearlyReductive`:
  induced comodules are acyclic.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., I.3.9, I.3.10 and I.5.13.
-/

public section

open CategoryTheory Limits
open scoped TensorProduct

universe u v w y

open TauCeti TauCeti.ComoduleCat TauCeti.Comodule.Cohomology

namespace CoalgHom

attribute [local instance] Module.Flat.of_isSemisimpleRing

section Induced

variable {k : Type u} [Field k]
variable {C : Type v} [AddCommMonoid C] [Module k C] [Coalgebra k C]
variable {D : Type w} [AddCommMonoid D] [Module k D] [Coalgebra k D] (f : C →ₗc[k] D)

/-- Induction from a linearly reductive group preserves epimorphisms. -/
theorem preservesEpimorphisms_inducedFunctor_of_isLinearlyReductive
    (hD : Coalgebra.IsLinearlyReductive.{u, w, u} k D) :
    (ComoduleCat.inducedFunctor.{u, v, w, y} f).PreservesEpimorphisms where
  preserves g _ := by
    let : AddCommGroup D := Module.addCommMonoidToAddCommGroup k
    have := isSplitEpi_of_isLinearlyReductive hD g
    infer_instance

/-- A comodule induced from a linearly reductive group is injective. -/
theorem injective_inducedFunctor_obj_of_isLinearlyReductive
    (hD : Coalgebra.IsLinearlyReductive.{u, w, u} k D) (V : ComoduleCat.{u, w, max v y} k D) :
    Injective ((inducedFunctor f).obj V) := by
  let : AddCommGroup D := Module.addCommMonoidToAddCommGroup k
  have := injective_of_isLinearlyReductive hD V
  exact (inducedFunctor f).injective_obj V

end Induced

variable {k : Type u} [Field k] {C : Type v} [Semiring C] [Bialgebra k C]
variable {D : Type w} [AddCommMonoid D] [Module k D] [Coalgebra k D] (f : C →ₗc[k] D)

/-- **Modules induced from a linearly reductive group are acyclic.** -/
theorem isZero_cohomology_succ_inducedFunctor_obj_of_isLinearlyReductive
    (hD : Coalgebra.IsLinearlyReductive.{u, w, u} k D) (V : ComoduleCat.{u, w, max v y} k D)
    (n : ℕ) :
    IsZero (cohomology.{u, v, max v y} k C ((ComoduleCat.inducedFunctor f).obj V) (n + 1)) := by
  let : AddCommGroup C := Module.addCommMonoidToAddCommGroup k
  have := f.injective_inducedFunctor_obj_of_isLinearlyReductive hD V
  exact isZero_cohomology_succ_of_injective.{u, v, y} k C _ n

end CoalgHom

namespace BialgHom

open TauCeti.Comodule

attribute [local instance] Comodule.tensor Module.Flat.of_isSemisimpleRing

variable {k H : Type u} [Field k] [Semiring H] [HopfAlgebra k H]

/-- If the target bialgebra of `f` is linearly reductive as a coalgebra, then tensoring any
comodule with `inducedTrivial f` gives an injective comodule, by the tensor identity.
When `f` describes a subgroup inclusion, this is tensoring with functions on the quotient. -/
theorem injective_tensor_inducedTrivial {D : Type v} [Semiring D] [Bialgebra k D]
    (f : H →ₐc[k] D) (hD : Coalgebra.IsLinearlyReductive.{u, v, u} k D)
    (M : ComoduleCat.{u, u, max u w} k H) :
    Injective (ComoduleCat.of k H (M ⊗[k] inducedTrivial f)) := by
  let : Comodule k D k := trivial
  let : Comodule k D M := Corestrict f.toCoalgHom
  have := f.toCoalgHom.injective_inducedFunctor_obj_of_isLinearlyReductive.{u, u, v, w} hD
    (ComoduleCat.of k D (M ⊗[k] k))
  exact Injective.of_iso (tensorInducedIso f M k).symm this

end BialgHom
