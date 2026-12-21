/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.BaseChange
public import TauCeti.RepresentationTheory.Irreducible
import Mathlib.RepresentationTheory.Submodule
import Mathlib.RingTheory.TensorProduct.Free
import TauCeti.RepresentationTheory.Subrepresentation
import TauCeti.RingTheory.Semisimple.DoubleCentralizer

/-!
# Absolute simplicity of Schurian simple modules under scalar extension

An irreducible representation whose equivariant endomorphisms are all scalars stays irreducible
after every extension of scalars to a field. This file proves that statement for representations
of a monoid `G` over a field `k`, on vector spaces of any dimension
(`Representation.IsIrreducible.isIrreducible_baseChange_of_algebraMap_intertwiningMap_surjective`).
In finite dimension it is also a consequence of Burnside's span criterion
`Representation.IsAbsolutelyIrreducible`, which however excludes infinite-dimensional
representations, such as the irreducible smooth representations of `p`-adic groups.

The proof is Jacobson density. Since the endomorphisms of the simple `k[G]`-module `ρ.asModule`
are the scalars, density says that on any finite set every `k`-linear endomorphism `f` of `V` is
the action of an element of `k[G]` (`LinearMap.exists_forall_smul_eq_of_forall_end_eq_smul`). An
element of `L ⊗[k] V` involves only finitely many vectors of a basis of `V`, so every
subrepresentation of `L ⊗[k] V` is stable under `L ⊗ f`. Taking for `f` the projection onto one
basis coordinate shows that a nonzero subrepresentation contains every `1 ⊗ v`, hence is
everything.

## Main results

* `Representation.IsIrreducible.isIrreducible_baseChange_of_algebraMap_intertwiningMap_surjective`:
  an irreducible representation over a field with scalar endomorphisms stays irreducible after
  extension of scalars to any field.
* `Representation.isSimpleModule_asModule_baseChange_of_finrank_end_eq_one`: the same statement for
  a simple `k[G]`-module whose endomorphism algebra has dimension one over `k`.

## References

* N. Jacobson, *Basic Algebra II*, second edition, W. H. Freeman (1989), §4.3 (the density
  theorem) and §7.7 (absolutely irreducible modules).
* P. Webb, *A Course in Finite Group Representation Theory*, Cambridge University Press (2016),
  Chapter 9: splitting fields and scalar extension of simple modules.
-/

public section

open scoped MonoidAlgebra TensorProduct

namespace Representation

variable {k L G V : Type*} [Field k] [Field L] [Algebra k L] [Monoid G]
  [AddCommGroup V] [Module k V]

/-- **Absolute irreducibility of a Schurian irreducible representation.** Let `ρ` be an
irreducible representation of a monoid `G` over a field `k`, of any dimension, all of whose
equivariant endomorphisms are scalars. Then for every field extension `L` of `k`, the
base-changed representation `L ⊗[k] ρ` is irreducible. -/
theorem IsIrreducible.isIrreducible_baseChange_of_algebraMap_intertwiningMap_surjective
    {ρ : Representation k G V} (hρ : ρ.IsIrreducible)
    (h : Function.Surjective (algebraMap k (IntertwiningMap ρ ρ))) :
    (baseChange L ρ).IsIrreducible := by
  classical
  have := hρ
  have : Nontrivial V := hρ.nontrivial
  -- `L ⊗ V` has the `L`-basis `1 ⊗ b i` for a `k`-basis `b` of `V`.
  let b := Module.Basis.ofVectorSpace k V
  let B := Algebra.TensorProduct.basis L b
  have : Nontrivial (L ⊗[k] V) :=
    let ⟨i⟩ := b.index_nonempty
    nontrivial_of_ne _ _ (B.ne_zero i)
  -- Density: a subrepresentation is stable under `L ⊗ f` for every `f ∈ End_k V`, because on the
  -- finitely many basis vectors involved in `x`, `f` is the action of some `a ∈ k[G]`.
  have hstable (W : Subrepresentation (baseChange L ρ)) (f : V →ₗ[k] V) {x : L ⊗[k] V}
      (hx : x ∈ W.toSubmodule) : f.baseChange L x ∈ W.toSubmodule := by
    obtain ⟨a, ha⟩ := (ρ.asModuleEquiv.symm.conj f).exists_forall_smul_eq_of_forall_end_eq_smul
      ((B.repr x).support.image fun i ↦ ρ.asModuleEquiv.symm (b i))
      (exists_forall_apply_eq_smul_of_algebraMap_intertwiningMap_surjective h)
    have heq : Set.EqOn (f.baseChange L) ((ρ.asAlgebraHom a).baseChange L)
        (B '' (B.repr x).support) := by
      rintro _ ⟨i, hi, rfl⟩
      have := congrArg ρ.asModuleEquiv (ha _ (Finset.mem_image_of_mem _ hi))
      simp only [asModuleEquiv_map_smul, LinearEquiv.apply_symm_apply,
        LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at this
      simp [B, this]
    rw [LinearMap.eqOn_span' heq (B.mem_span_repr_support x), ← asAlgebraHom_baseChange_mapAlgHom]
    exact asAlgebraHom_mem_of_forall_mem _ _ (fun g _ hv ↦ W.apply_mem_toSubmodule g hv) x hx _
  refine ⟨fun W ↦ or_iff_not_imp_left.2 fun hW ↦ ?_⟩
  obtain ⟨x, hxW, hx0⟩ := W.toSubmodule.ne_bot_iff.1 fun h ↦
    hW (Subrepresentation.toSubmodule_injective h)
  obtain ⟨j, hj⟩ : ∃ j, B.repr x j ≠ 0 := by
    by_contra! H
    exact hx0 (B.repr.injective (by ext j; simp [H j]))
  -- Projecting `x` to its `j`-th coordinate and sending `b j` to `v` gives `1 ⊗ v ∈ W`.
  have hone (v : V) : (1 : L) ⊗ₜ[k] v ∈ W.toSubmodule := by
    have hf : ((b.coord j).smulRight v).baseChange L =
        (B.coord j).smulRight ((1 : L) ⊗ₜ[k] v) := by
      refine B.ext fun i ↦ ?_
      simp only [B, Algebra.TensorProduct.basis_apply, LinearMap.baseChange_tmul,
        LinearMap.smulRight_apply, Module.Basis.coord_apply, Module.Basis.repr_self,
        Algebra.TensorProduct.basis_repr_tmul, one_smul, Finsupp.mapRange_apply]
      rw [algebraMap_smul, TensorProduct.tmul_smul]
    have := W.toSubmodule.smul_mem (B.repr x j)⁻¹ (hstable W ((b.coord j).smulRight v) hxW)
    rwa [hf, LinearMap.smulRight_apply, Module.Basis.coord_apply, smul_smul, inv_mul_cancel₀ hj,
      one_smul] at this
  refine eq_top_iff.2 fun y _ ↦ (Submodule.span_le.2 ?_) (B.mem_span_repr_support y)
  rintro _ ⟨i, -, rfl⟩
  simpa [B] using hone (b i)

/-- **Absolute simplicity of a Schurian simple representation.** Let `ρ` be a representation of a
monoid `G` over a field `k`, of any dimension, simple as a module over the monoid algebra `k[G]`,
and suppose its endomorphism ring over `k[G]` has dimension one over `k`. Then for every field
extension `L` of `k`, the base-changed representation `L ⊗[k] ρ` is simple as a module over
`L[G]`. -/
theorem isSimpleModule_asModule_baseChange_of_finrank_end_eq_one
    (ρ : Representation k G V) [IsSimpleModule k[G] ρ.asModule]
    (h : Module.finrank k (Module.End k[G] ρ.asModule) = 1) :
    IsSimpleModule L[G] (baseChange L ρ).asModule := by
  have hirr : ρ.IsIrreducible :=
    (irreducible_iff_isSimpleModule_asModule ρ).mpr inferInstance
  have hbij : Function.Bijective (algebraMap k (Module.End k[G] ρ.asModule)) :=
    Algebra.finrank_eq_one_iff_bijective_algebraMap.mp h
  have hsurj : Function.Surjective (algebraMap k (IntertwiningMap ρ ρ)) :=
    fun f ↦ let ⟨c, hc⟩ := hbij.2 (IntertwiningMap.equivAlgEnd ρ f);
      ⟨c, (IntertwiningMap.equivAlgEnd ρ).injective (by rw [AlgEquiv.commutes, hc])⟩
  exact (irreducible_iff_isSimpleModule_asModule _).mp
    (hirr.isIrreducible_baseChange_of_algebraMap_intertwiningMap_surjective hsurj)

end Representation
