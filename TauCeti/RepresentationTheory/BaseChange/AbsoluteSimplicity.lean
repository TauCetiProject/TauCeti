/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.BaseChange
public import TauCeti.RepresentationTheory.Intertwining
public import TauCeti.RepresentationTheory.Intertwining.EndModule
public import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.BaseChange.AsModule
import TauCeti.RingTheory.SimpleModule.TensorMultiplicity

/-!
# Absolute simplicity of Schurian simple modules under scalar extension

A simple module whose endomorphisms are the scalars of the ground field is *absolutely simple*: it
stays simple after every extension of the ground field. This file proves that statement for
representations of a monoid `G` on a vector space of any dimension over any field `k`
(`Representation.IsIrreducible.isIrreducible_baseChange_of_algebraMap_intertwiningMap_surjective`),
and restates it for a simple module over the group algebra `k[G]` whose endomorphism ring has
dimension one (`Representation.isSimpleModule_asModule_baseChange_of_finrank_end_eq_one`).

The dimension is arbitrary because the infinite-dimensional case is the one needed for smooth
representations of `p`-adic groups. There the operators `ρ g` need not span the endomorphisms of
the space, as they do for a finite-dimensional absolutely irreducible representation, but by the
Jacobson density theorem they still span a dense subring, and this is enough. An `L[G]`-submodule of
`L ⊗[k] V` is stable under the action of `k[G]` on `V`, and by
`TauCeti.eq_bot_or_eq_top_of_forall_baseChange_lsmul_mem` the only such `L`-subspaces are `0` and
`L ⊗[k] V`. No perfectness hypothesis on `k` is needed.

In this file *absolutely irreducible* means irreducible after every field extension. This is not
the predicate `Representation.IsAbsolutelyIrreducible`, which requires the space to be
finite-dimensional.

## Main results

* `Representation.IsIrreducible.isIrreducible_baseChange_of_algebraMap_intertwiningMap_surjective`:
  an irreducible representation whose intertwining endomorphisms are scalars stays irreducible under
  every extension of the base field.
* `Representation.IsIrreducible.isIrreducible_baseChange_of_restrictScalars`:
  a representation over a field `E` that is irreducible over a subfield `k`, and whose endomorphisms
  over `k` are the scalars of `E`, stays irreducible under every extension of `E`.
* `Representation.IsIrreducible.isIrreducible_baseChange_overEnd`: an irreducible representation
  whose endomorphism ring is a field stays irreducible under every extension of that field, when
  regarded as a representation over it.
* `Representation.isSimpleModule_asModule_baseChange_of_finrank_end_eq_one`:
  a Schurian simple representation over any field stays simple under
  scalar extension to any field extension.

## References

* P. Webb, *A Course in Finite Group Representation Theory*, Cambridge
  University Press (2016), Chapter 9: splitting fields and scalar extension of
  simple modules.
* P. Colmez, G. Dospinescu and W. Nizioł, *Factorisation de la cohomologie étale p-adique de la
  tour de Drinfeld*, Forum of Mathematics, Pi 11 (2023), e16, Lemme 1.7, p. 12, for the case of
  smooth representations over their endomorphism field.
-/

public section

open scoped MonoidAlgebra TensorProduct

namespace Representation

variable {k G V : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V]

/-- **An irreducible representation with scalar endomorphisms is absolutely irreducible.** Let `ρ`
be an irreducible representation of a monoid over a field `k`, on a space of any dimension, whose
intertwining endomorphisms are the scalars of `k`. Then `L ⊗[k] ρ` is irreducible for every field
extension `L` of `k`. -/
theorem IsIrreducible.isIrreducible_baseChange_of_algebraMap_intertwiningMap_surjective
    {ρ : Representation k G V} (hρ : ρ.IsIrreducible)
    (hEnd : Function.Surjective (algebraMap k (IntertwiningMap ρ ρ)))
    (L : Type*) [Field L] [Algebra k L] : (baseChange L ρ).IsIrreducible := by
  have := hρ.nontrivial
  have : IsSimpleModule k[G] ρ.asModule := (irreducible_iff_isSimpleModule_asModule ρ).1 hρ
  have hEnd' : Function.Surjective (algebraMap k (Module.End k[G] ρ.asModule)) := fun f ↦
    (hEnd ((IntertwiningMap.equivAlgEnd (ρ := ρ)).symm f)).imp fun c hc ↦ by
      rw [← AlgEquiv.commutes (IntertwiningMap.equivAlgEnd (ρ := ρ)), hc, AlgEquiv.apply_symm_apply]
  let e := ρ.asModuleEquiv.baseChange k L _ _
  refine ⟨fun W ↦ ?_⟩
  -- An `L[G]`-submodule is stable under the action of `k[G]` on `V`.
  have hW := TauCeti.eq_bot_or_eq_top_of_forall_baseChange_lsmul_mem hEnd'
    (W.toSubmodule.comap e.toLinearMap) fun r x hx ↦ by
      rw [Submodule.mem_comap, LinearEquiv.coe_toLinearMap, baseChange_asModuleEquiv_lsmul,
        ← asAlgebraHom_baseChange_mapAlgHom]
      exact asAlgebraHom_mem_of_forall_mem _ W.toSubmodule W.apply_mem_toSubmodule _ hx _
  exact hW.imp
    (fun h ↦ Subrepresentation.toSubmodule_injective <|
      ((map_eq_bot_iff (Submodule.orderIsoMapComap e).symm).1 h).trans
        Subrepresentation.toSubmodule_bot.symm)
    fun h ↦ Subrepresentation.toSubmodule_injective <|
      ((map_eq_top_iff (Submodule.orderIsoMapComap e).symm).1 h).trans
        Subrepresentation.toSubmodule_top.symm

/-- **Absolute irreducibility over the field of endomorphisms.** Let `σ` be a representation over an
extension `E` of `k` that is irreducible over `k`, and suppose that every endomorphism of `σ` over
`k` is multiplication by an element of `E`. Then `L ⊗[E] σ` is irreducible for every field
extension `L` of `E`. -/
theorem IsIrreducible.isIrreducible_baseChange_of_restrictScalars {E : Type*} [Field E]
    [Algebra k E] [Module E V] [IsScalarTower k E V] {σ : Representation E G V}
    (hσ : (σ.restrictScalars k).IsIrreducible)
    (hEnd : ∀ f : IntertwiningMap (σ.restrictScalars k) (σ.restrictScalars k),
      ∃ e : E, ∀ v, f v = e • v)
    (L : Type*) [Field L] [Algebra E L] : (baseChange L σ).IsIrreducible := by
  refine hσ.of_restrictScalars.isIrreducible_baseChange_of_algebraMap_intertwiningMap_surjective
    (fun f ↦ ?_) L
  let f' : IntertwiningMap (σ.restrictScalars k) (σ.restrictScalars k) :=
    ⟨f.toLinearMap.restrictScalars k, fun g ↦ LinearMap.ext fun v ↦ by
      simpa only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, restrictScalars_apply,
        IntertwiningMap.toLinearMap_apply] using f.isIntertwining _ _ g v⟩
  have hf' (v : V) : f' v = f v := rfl
  obtain ⟨e, he⟩ := hEnd f'
  refine ⟨e, IntertwiningMap.ext (LinearMap.ext fun v ↦ ?_)⟩
  rw [IntertwiningMap.toLinearMap_apply, IntertwiningMap.toLinearMap_apply,
    IntertwiningMap.algebraMap_apply, IntertwiningMap.coe_smul, Pi.smul_apply,
    IntertwiningMap.coe_one, id_eq, ← he, hf']

/-- **Absolute irreducibility over the endomorphism field.** Let `ρ` be an irreducible
representation of a monoid over a field `k`, on a space of any dimension, whose ring of intertwining
endomorphisms is a field `E`. Regard `ρ` as a representation over `E`. Then `L ⊗[E] ρ` is
irreducible for every field extension `L` of `E`. -/
theorem IsIrreducible.isIrreducible_baseChange_overEnd {ρ : Representation k G V}
    (hρ : ρ.IsIrreducible) (hE : IsField (IntertwiningMap ρ ρ)) :
    letI : Field (IntertwiningMap ρ ρ) := hE.toField
    ∀ (L : Type*) [Field L] [Algebra (IntertwiningMap ρ ρ) L],
      (baseChange L ρ.overEnd).IsIrreducible := by
  let _ : Field (IntertwiningMap ρ ρ) := hE.toField
  intro L _ _
  refine IsIrreducible.isIrreducible_baseChange_of_restrictScalars (k := k) ?_ ?_ L
  · rwa [restrictScalars_overEnd]
  · rw [restrictScalars_overEnd]
    exact fun f ↦ ⟨f, fun v ↦ (IntertwiningMap.smul_def f v).symm⟩

/-- **Absolute simplicity of a Schurian simple representation.** Let `ρ` be a representation of a
monoid `G` over a field `k`, on a space of any dimension, simple as a module over the monoid algebra
`k[G]`, and suppose its endomorphism ring over `k[G]` has dimension one over `k`. Then for every
field extension `L` of `k`, the base-changed representation `L ⊗[k] ρ` is simple as a module over
`L[G]`. -/
theorem isSimpleModule_asModule_baseChange_of_finrank_end_eq_one {L : Type*} [Field L]
    [Algebra k L] (ρ : Representation k G V) [IsSimpleModule k[G] ρ.asModule]
    (h : Module.finrank k (Module.End k[G] ρ.asModule) = 1) :
    IsSimpleModule L[G] (baseChange L ρ).asModule := by
  rw [← irreducible_iff_isSimpleModule_asModule]
  refine ((irreducible_iff_isSimpleModule_asModule ρ).2
    inferInstance).isIrreducible_baseChange_of_algebraMap_intertwiningMap_surjective ?_ L
  exact (Algebra.finrank_eq_one_iff_bijective_algebraMap.1
    ((IntertwiningMap.equivAlgEnd (ρ := ρ)).toLinearEquiv.finrank_eq.trans h)).surjective

end Representation
