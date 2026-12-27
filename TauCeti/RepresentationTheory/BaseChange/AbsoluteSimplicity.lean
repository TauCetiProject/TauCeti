/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.BaseChange
public import TauCeti.RepresentationTheory.Irreducible
public import TauCeti.RepresentationTheory.RestrictScalars
import Mathlib.RepresentationTheory.Submodule
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import TauCeti.RepresentationTheory.Irreducible.Density

/-!
# Absolute simplicity of Schurian simple modules under scalar extension

A simple module whose endomorphisms are the scalars of the ground field is *absolutely simple*: it
stays simple after every scalar extension. This file proves that statement for representations of a
monoid `G` on a vector space of any dimension over any field `k`
(`Representation.IsIrreducible.isIrreducible_baseChange_of_algebraMap_intertwiningMap_surjective`),
and restates it for a simple module over the group algebra `k[G]` whose endomorphism ring has
dimension one (`Representation.isSimpleModule_asModule_baseChange_of_finrank_end_eq_one`).

The dimension is arbitrary because the infinite-dimensional case is the one needed for smooth
representations of `p`-adic groups. There the operators `ρ g` need not span the endomorphisms of
the space, as they do for a finite-dimensional absolutely irreducible representation, but by the
Jacobson density theorem they still span a dense subring, and this is enough: given a nonzero vector
`x` of an `L[G]`-submodule of `L ⊗[k] V`, some element of `k[G]` carries `x` to `a ⊗ v`, where `a`
is a nonzero coordinate of `x` and `v ∈ V` is arbitrary. No perfectness hypothesis on `k` is needed.

## Main results

* `Representation.IsIrreducible.isIrreducible_baseChange_of_algebraMap_intertwiningMap_surjective`:
  an irreducible representation whose intertwining endomorphisms are scalars stays irreducible under
  every extension of the base field.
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
  classical
  have := hρ.nontrivial
  let b := Module.Basis.ofVectorSpace k V
  refine ⟨fun W ↦ or_iff_not_imp_left.2 fun hW ↦ ?_⟩
  obtain ⟨x, hxW, hx⟩ := (Submodule.ne_bot_iff W.toSubmodule).1 fun h ↦
    hW (Subrepresentation.toSubmodule_injective h)
  -- `x` has a nonzero coordinate `a` in the basis `b`.
  obtain ⟨i, hi⟩ : ∃ i, TensorProduct.equivFinsuppOfBasisRight b x i ≠ 0 := by
    by_contra! h
    exact hx ((TensorProduct.equivFinsuppOfBasisRight b).map_eq_zero_iff.1 (Finsupp.ext h))
  set a := TensorProduct.equivFinsuppOfBasisRight b x i
  -- By density some element of `k[G]` carries `x` to `a ⊗ v`.
  have key (v : V) : (1 : L) ⊗ₜ[k] v ∈ W.toSubmodule := by
    let f : V →ₗ[k] V := (LinearMap.toSpanSingleton k V v).comp (b.coord i)
    have hf (y : L ⊗[k] V) :
        f.baseChange L y = TensorProduct.equivFinsuppOfBasisRight b y i ⊗ₜ v := by
      induction y with
      | add y z hy hz => simp [hy, hz, TensorProduct.add_tmul]
      | tmul c w => simp [f, TensorProduct.smul_tmul]
    obtain ⟨s, hs⟩ := TensorProduct.exists_finset x
    obtain ⟨r, hr⟩ := hρ.exists_forall_mem_asAlgebraHom_apply_eq hEnd f (s.image Prod.snd)
    have hrx : (ρ.asAlgebraHom r).baseChange L x = a ⊗ₜ v := by
      rw [← hf x, hs, map_sum, map_sum]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
        hr _ (Finset.mem_image_of_mem _ hp)]
    have hmem : a ⊗ₜ[k] v ∈ W.toSubmodule := by
      rw [← hrx, ← asAlgebraHom_baseChange_mapAlgHom]
      exact asAlgebraHom_mem_of_forall_mem _ W.toSubmodule W.apply_mem_toSubmodule _ hxW _
    simpa [TensorProduct.smul_tmul', hi] using W.toSubmodule.smul_mem a⁻¹ hmem
  refine Subrepresentation.toSubmodule_injective ((Submodule.eq_top_iff').2 fun y ↦ ?_)
  induction y with
  | add y z hy hz => exact add_mem hy hz
  | tmul c v => simpa [TensorProduct.smul_tmul'] using W.toSubmodule.smul_mem c (key v)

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
      simpa using f.isIntertwining _ _ g v⟩
  obtain ⟨e, he⟩ := hEnd f'
  exact ⟨e, IntertwiningMap.ext (LinearMap.ext fun v ↦ (he v).symm)⟩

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
  intro f
  obtain ⟨c, hc⟩ := (Algebra.finrank_eq_one_iff_bijective_algebraMap.1 h).surjective
    (IntertwiningMap.equivAlgEnd (ρ := ρ) f)
  exact ⟨c, (IntertwiningMap.equivAlgEnd (ρ := ρ)).injective (by rw [AlgEquiv.commutes, hc])⟩

end Representation
