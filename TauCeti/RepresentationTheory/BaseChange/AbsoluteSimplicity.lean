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
import Mathlib.LinearAlgebra.Dual.BaseChange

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
* `Representation.algebraMap_intertwiningMap_surjective_of_range_eq_span_singleton`:
  the endomorphisms of a representation are scalars if, over some extension field, an element of the
  monoid algebra acts with image a line that generates the representation.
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
  let e := ρ.asModuleEquiv.baseChange k L _ _
  refine ⟨fun W ↦ ?_⟩
  -- An `L[G]`-submodule is stable under the action of `k[G]` on `V`.
  have hW := TauCeti.eq_bot_or_eq_top_of_forall_baseChange_lsmul_mem
    (IntertwiningMap.algebraMap_end_asModule_surjective_iff.2 hEnd)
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

/-- **A representation generated by the image of a rank-one operator has scalar endomorphisms.** Let
`ρ` be a representation over `k`, and let `L` be an extension field of `k`. Suppose that some
element of `L[G]` acts on `L ⊗[k] V` with image a line `L v`, and that `v` generates `L ⊗[k] V`.
Then every equivariant endomorphism of `ρ` is a scalar of `k`.

An endomorphism preserves the line `L v`, so it acts as one scalar of `L` on everything that `v`
generates. This scalar lies in `k`. -/
theorem algebraMap_intertwiningMap_surjective_of_range_eq_span_singleton {a : L[G]} {v : L ⊗[k] V}
    (hv : ((ρ.baseChange L).asAlgebraHom a).range = L ∙ v)
    (hgen : (ρ.baseChange L).cyclicSubrepresentation v = ⊤) :
    Function.Surjective (algebraMap k (IntertwiningMap ρ ρ)) := by
  intro f
  rcases subsingleton_or_nontrivial V with hV | hV
  · exact ⟨0, IntertwiningMap.toLinearMap_injective _ _ (Subsingleton.elim _ _)⟩
  let F := f.baseChange L
  -- `f` commutes with the operator `a`, so it preserves the line spanned by `v`
  obtain ⟨w, hw⟩ : v ∈ ((ρ.baseChange L).asAlgebraHom a).range :=
    hv ▸ Submodule.mem_span_singleton_self v
  obtain ⟨c, hc⟩ : ∃ c : L, c • v = F v :=
    Submodule.mem_span_singleton.mp (hv ▸ ⟨F w, by rw [← F.apply_asAlgebraHom, hw]⟩)
  have hF (x : L ⊗[k] V) : F x = c • x := by
    have hx : x ∈ (F - c • IntertwiningMap.id _).ker :=
      (cyclicSubrepresentation_le_iff.mpr (by rw [IntertwiningMap.mem_ker]; simp [hc]))
        (hgen ▸ Subrepresentation.mem_top)
    rw [IntertwiningMap.mem_ker] at hx
    simpa [sub_eq_zero] using hx
  obtain ⟨s, hs⟩ := exists_ne (0 : V)
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero k hs
  -- pairing `F (1 ⊗ s) = c • (1 ⊗ s)` with `φ` shows that `c` comes from `k`
  have hcφ : algebraMap k L (φ (f s)) = c * algebraMap k L (φ s) := by
    simpa [F, Algebra.algebraMap_eq_smul_one] using
      congrArg (Module.Dual.baseChange L φ) (hF (1 ⊗ₜ s))
  have hc' : c = algebraMap k L (φ (f s) / φ s) := by
    rw [map_div₀, eq_div_iff (by simpa using hφ), hcφ]
  have hinj := LinearMap.baseChangeHom_injective (R := k) (S := L) (M := V) (N := V)
  have hfL : f.toLinearMap.baseChange L =
      ((φ (f s) / φ s) • LinearMap.id : V →ₗ[k] V).baseChange L := LinearMap.ext fun x ↦ by
    rw [← IntertwiningMap.coe_baseChange, hF, hc', algebraMap_smul, LinearMap.baseChange_smul,
      LinearMap.baseChange_id, LinearMap.smul_apply, LinearMap.id_apply]
  exact ⟨φ (f s) / φ s, IntertwiningMap.toLinearMap_injective _ _
    (hinj hfL).symm⟩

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
  obtain ⟨e, he⟩ := hEnd (f.restrictScalars k)
  refine ⟨e, IntertwiningMap.ext (LinearMap.ext fun v ↦ ?_)⟩
  simpa [IntertwiningMap.toLinearMap_apply] using (he v).symm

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
    (hρ.isIrreducible_baseChange_of_algebraMap_intertwiningMap_surjective ?_)
  exact IntertwiningMap.algebraMap_end_asModule_surjective_iff.1
    (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp h).2

end Representation
