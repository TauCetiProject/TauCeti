/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.CodRestrictOfInjective
public import TauCeti.Algebra.Coalgebra.Comodule.Cohomology.Acyclic
public import TauCeti.Algebra.Coalgebra.Comodule.Induced.Adjunction
public import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.RingTheory.Bialgebra.Hom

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
* `TauCeti.ComoduleCat.preservesEpimorphisms_inducedFunctor_of_isLinearlyReductive`: induction is
  exact.
* `TauCeti.ComoduleCat.injective_inducedFunctor_obj_of_isLinearlyReductive`: induced comodules are
  injective.
* `TauCeti.Comodule.Cohomology.isZero_cohomology_succ_inducedFunctor_obj_of_isLinearlyReductive`:
  induced comodules are acyclic.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., I.3.9, I.3.10 and I.5.13.
-/

public section

open CategoryTheory Limits
open scoped TensorProduct

universe u v w y

namespace TauCeti

namespace ComoduleCat

variable {k : Type u} [Field k]

section Split

variable {D : Type w} [AddCommGroup D] [Module k D] [Coalgebra k D]

/-- A monomorphism into a completely reducible comodule has a retraction. -/
theorem isSplitMono_of_isCompletelyReducible {M N : ComoduleCat.{u, w, y} k D}
    (hM : Comodule.IsCompletelyReducible k D M) (i : N ⟶ M) [Mono i] : IsSplitMono i := by
  have hi : Function.Injective i :=
    (ModuleCat.mono_iff_injective _).1 ((forget₂ _ (ModuleCat.{y} k)).map_mono i)
  obtain ⟨P, hP⟩ := Comodule.isCompletelyReducible_iff_forall_exists_hom.mp hM
    (Comodule.Hom.range i)
  let r : M ⟶ N := ofHom (R := k) (C := D) (Comodule.Hom.codRestrictOfInjective P i hi fun m ↦
    LinearMap.mem_range.mpr (Comodule.Hom.mem_range.mp (hP.map_mem m)))
  refine ⟨⟨⟨r, ?_⟩⟩⟩
  ext n
  apply hi
  exact (Comodule.Hom.codRestrictOfInjective_comp_apply P i hi _ (i n)).trans
    (hP.map_id (i n) (Comodule.Hom.mem_range_self i n))

/-- Every comodule over a linearly reductive coalgebra is injective. -/
theorem injective_of_isLinearlyReductive (hD : Coalgebra.IsLinearlyReductive.{u, w, u} k D)
    (V : ComoduleCat.{u, w, y} k D) : Injective V where
  factors {X Y} g i hi := by
    have := isSplitMono_of_isCompletelyReducible hD.isCompletelyReducible i
    exact ⟨retraction i ≫ g, by simp⟩

/-- Every epimorphism of comodules over a linearly reductive coalgebra has a section. -/
theorem isSplitEpi_of_isLinearlyReductive (hD : Coalgebra.IsLinearlyReductive.{u, w, u} k D)
    {V W : ComoduleCat.{u, w, y} k D} (g : V ⟶ W) [Epi g] : IsSplitEpi g := by
  let S := ShortComplex.kernelSequence g
  have : Epi S.g := inferInstanceAs (Epi g)
  have hS : S.ShortExact := { exact := ShortComplex.kernelSequence_exact g }
  have : Injective S.X₁ := injective_of_isLinearlyReductive hD _
  exact hS.splittingOfInjective.isSplitEpi_g

end Split

section Induced

variable {C : Type v} [AddCommMonoid C] [Module k C] [Coalgebra k C] [Module.Flat k C]
variable {D : Type w} [AddCommGroup D] [Module k D] [Coalgebra k D] (f : C →ₗc[k] D)

/-- **Induction from a linearly reductive group is exact.** -/
theorem preservesEpimorphisms_inducedFunctor_of_isLinearlyReductive
    (hD : Coalgebra.IsLinearlyReductive.{u, w, u} k D) :
    (inducedFunctor.{u, v, w, y} f).PreservesEpimorphisms where
  preserves g _ := by
    have := isSplitEpi_of_isLinearlyReductive hD g
    infer_instance

/-- A comodule induced from a linearly reductive group is injective. -/
theorem injective_inducedFunctor_obj_of_isLinearlyReductive
    (hD : Coalgebra.IsLinearlyReductive.{u, w, u} k D) (V : ComoduleCat.{u, w, max v y} k D) :
    Injective ((inducedFunctor f).obj V) := by
  have := injective_of_isLinearlyReductive hD V
  have : (corestrict.{u, v, w, max v y} f).PreservesMonomorphisms := ⟨fun {M N} g hg ↦ by
    have h := (ModuleCat.mono_iff_injective _).1 ((forget₂ _ (ModuleCat.{max v y} k)).map_mono g)
    exact (forget₂ _ (ModuleCat.{max v y} k)).mono_of_mono_map
      ((ModuleCat.mono_iff_injective _).2 h)⟩
  exact Injective.injective_of_adjoint (inducedAdjunction f) V

end Induced

end ComoduleCat

namespace Comodule.Cohomology

variable {k : Type u} [Field k] {C : Type v} [Semiring C] [Bialgebra k C] [Module.Flat k C]
variable {D : Type w} [AddCommGroup D] [Module k D] [Coalgebra k D] (f : C →ₗc[k] D)

/-- **Modules induced from a linearly reductive group are acyclic.** -/
theorem isZero_cohomology_succ_inducedFunctor_obj_of_isLinearlyReductive
    (hD : Coalgebra.IsLinearlyReductive.{u, w, u} k D) (V : ComoduleCat.{u, w, max v y} k D)
    (n : ℕ) :
    IsZero (cohomology.{u, v, max v y} k C ((ComoduleCat.inducedFunctor f).obj V) (n + 1)) := by
  let : AddCommGroup C := Module.addCommMonoidToAddCommGroup k
  have := ComoduleCat.injective_inducedFunctor_obj_of_isLinearlyReductive f hD V
  exact isZero_cohomology_succ_of_injective.{u, v, y} k C _ n

end Comodule.Cohomology

end TauCeti
