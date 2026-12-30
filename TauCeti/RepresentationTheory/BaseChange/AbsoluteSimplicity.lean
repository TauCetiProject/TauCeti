/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.BaseChange
public import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.BaseChange.AsModule
import TauCeti.RingTheory.SimpleModule.TensorMultiplicity

/-!
# Absolute simplicity of Schurian simple modules under scalar extension

A simple module whose endomorphism ring is reduced to the ground field is *absolutely simple*: it
stays simple after every scalar extension. This file proves that statement for representations of
a monoid over a field `k`, in any dimension. If `ρ` is an irreducible representation of a monoid
`G` over `k` whose equivariant endomorphisms are all scalars, then for every field extension `L`
of `k` the base change `L ⊗[k] ρ` is irreducible
(`Representation.IsIrreducible.isIrreducible_baseChange_of_algebraMap_intertwiningMap_surjective`).

The representation space may be infinite-dimensional, as for irreducible smooth representations of
`p`-adic groups, so `k[G]` need not map onto `End_k(V)`. By the Jacobson density theorem it still
maps onto a dense subring, and this is enough. An `L[G]`-submodule of `L ⊗[k] V` is stable under the
action of `k[G]` on `V`, and by `TauCeti.eq_bot_or_eq_top_of_forall_baseChange_lsmul_mem` the only
such `L`-subspaces are `0` and `L ⊗[k] V`. No perfectness hypothesis is needed: scalar extension is
never asked to preserve semisimplicity.

In the language of simple modules: if `ρ.asModule` is a simple `k[G]`-module whose endomorphism
ring has dimension one over `k`, then `(baseChange L ρ).asModule` is a simple `L[G]`-module
(`Representation.isSimpleModule_asModule_baseChange_of_finrank_end_eq_one`).

## Main results

* `Representation.IsIrreducible.isIrreducible_baseChange_of_algebraMap_intertwiningMap_surjective`:
  an irreducible representation with scalar endomorphisms stays irreducible under every
  extension of the base field.
* `Representation.IsIrreducible.isIrreducible_baseChange_of_restrictScalars`:
  a representation over a field `E` that is irreducible over a subfield `k`, and whose endomorphisms
  over `k` are the scalars of `E`, stays irreducible under every extension of `E`.
* `Representation.isSimpleModule_asModule_baseChange_of_finrank_end_eq_one`:
  a Schurian simple representation over any field stays simple under
  scalar extension to any field extension.

## References

* P. Webb, *A Course in Finite Group Representation Theory*, Cambridge
  University Press (2016), Chapter 9: splitting fields and scalar extension of
  simple modules.
* P. Colmez, G. Dospinescu and W. Nizioł, *Factorisation de la cohomologie étale p-adique de la
  tour de Drinfeld*, Forum of Mathematics, Pi 11 (2023), e16, Lemme 1.7 and its proof, p. 12.
-/

public section

open scoped MonoidAlgebra TensorProduct

namespace Representation

variable {k L G V : Type*} [Field k] [Field L] [Algebra k L] [Monoid G]
  [AddCommGroup V] [Module k V]

/-- **Absolute irreducibility of an irreducible representation with scalar endomorphisms.** Let
`ρ` be an irreducible representation of a monoid `G` over a field `k`, of any dimension, whose
intertwining endomorphisms are all scalars. Then for every field extension `L` of `k`, the
base-changed representation `L ⊗[k] ρ` is irreducible. -/
theorem IsIrreducible.isIrreducible_baseChange_of_algebraMap_intertwiningMap_surjective
    {ρ : Representation k G V} (hρ : ρ.IsIrreducible)
    (hEnd : Function.Surjective (algebraMap k (IntertwiningMap ρ ρ))) :
    (baseChange L ρ).IsIrreducible := by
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

/-- **Absolute irreducibility over a field of endomorphisms.** Let `σ` be a representation over an
extension `E` of `k` that is irreducible over `k`, and suppose that every endomorphism of `σ` over
`k` is multiplication by an element of `E`. Then `F ⊗[E] σ` is irreducible for every field
extension `F` of `E`. -/
theorem IsIrreducible.isIrreducible_baseChange_of_restrictScalars {E : Type*} [Field E]
    [Algebra k E] [Module E V] [IsScalarTower k E V] {σ : Representation E G V}
    (hσ : (σ.restrictScalars k).IsIrreducible)
    (hEnd : ∀ f : IntertwiningMap (σ.restrictScalars k) (σ.restrictScalars k),
      ∃ e : E, ∀ v, f v = e • v)
    (F : Type*) [Field F] [Algebra E F] : (baseChange F σ).IsIrreducible := by
  refine hσ.of_restrictScalars.isIrreducible_baseChange_of_algebraMap_intertwiningMap_surjective
    fun f ↦ ?_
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

/-- **Absolute simplicity of a Schurian simple representation.** Let `ρ` be a
representation of a monoid `G` over a field `k`, of any dimension,
simple as a module over the monoid algebra `k[G]`, and suppose its
endomorphism ring over `k[G]` has dimension one over `k`. Then for every field
extension `L` of `k`, the base-changed representation `L ⊗[k] ρ` is simple as
a module over `L[G]`. -/
theorem isSimpleModule_asModule_baseChange_of_finrank_end_eq_one
    (ρ : Representation k G V) [IsSimpleModule k[G] ρ.asModule]
    (h : Module.finrank k (Module.End k[G] ρ.asModule) = 1) :
    IsSimpleModule L[G] (baseChange L ρ).asModule := by
  have hρ : ρ.IsIrreducible := (irreducible_iff_isSimpleModule_asModule ρ).mpr inferInstance
  refine (irreducible_iff_isSimpleModule_asModule _).mp
    (hρ.isIrreducible_baseChange_of_algebraMap_intertwiningMap_surjective fun f ↦ ?_)
  obtain ⟨c, hc⟩ := (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp h).2
    (IntertwiningMap.equivAlgEnd ρ f)
  exact ⟨c, (IntertwiningMap.equivAlgEnd ρ).injective (by rw [AlgEquiv.commutes, hc])⟩

end Representation
