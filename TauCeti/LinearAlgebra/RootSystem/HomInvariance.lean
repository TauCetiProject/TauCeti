/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.CartanMatrix
public import Mathlib.LinearAlgebra.RootSystem.Chain
public import TauCeti.LinearAlgebra.RootSystem.Basic

import TauCeti.Data.Fin.VecNotation
import TauCeti.LinearAlgebra.RootSystem.Flip
import TauCeti.LinearAlgebra.RootSystem.PairingInvariance

/-!
# Invariance under homomorphisms of root pairings

A homomorphism `f : P.Hom P₂` of root pairings consists of a linear map of weight spaces,
its transpose on coweight spaces, and a bijection `f.indexEquiv` of the indexing sets, subject to
`f.weightMap (P.root i) = P₂.root (f.indexEquiv i)`. The index bijection preserves Cartan pairings,
commutes with root reflections, and (for finite crystallographic pairings in characteristic zero)
preserves the root-string coefficients `RootPairing.chainTopCoeff` and `RootPairing.chainBotCoeff`.
When the weight map is injective, it also preserves and reflects root membership, additive relations
between roots, and linear independence.

The weight map need not be surjective: these results also apply when the target has extra toral
directions outside the span of its roots. An equivalence of root pairings supplies the injectivity
hypothesis through `g.bijective_weightMap.injective`. Coefficient-valuedness is transported by
`RootPairing.Hom.isValuedIn`; the root-string results likewise derive target finiteness from the
index bijection. Only the source coefficient-valuedness and finiteness instances are required. For
the other direction there is `RootPairing.Hom.isValuedIn_source`.

Mathlib's `RootPairing.Hom.pairing` gives the pairing in the coefficient ring. The invariance
lemmas here also apply to combinatorial expressions in the index bijection, without introducing
weight-space vectors.

## Main results

* `RootPairing.Hom.weightMap_mem_range_root_iff`: the weight map carries roots to roots and
  nothing else to a root.
* `RootPairing.Hom.weightMap_mem_rootSpan` and `RootPairing.Hom.coweightMap_mem_corootSpan`:
  the weight map carries the `S`-span of roots into that of the target, and the coweight map
  carries the `S`-span of target coroots into that of the source.
* `RootPairing.Hom.weightMap_mem_corootKer_iff` and `RootPairing.Hom.comap_corootKer`: the central
  kernel is the preimage of the target central kernel under the weight map.
* `RootPairing.Equiv.map_corootKer`: an equivalence of root pairings maps the central kernel onto
  the target central kernel.
* `RootPairing.Equiv.coweightEquiv_symm_coroot`: the inverse of the coweight map of an equivalence
  carries coroots to the coroots matched by the index bijection.
* `RootPairing.Hom.bijective_weightMap_iff_coweightMap`: the weight map is bijective exactly when
  the coweight map is.
* `RootPairing.Hom.isValuedIn`: the target root pairing takes values in any coefficient ring in
  which the source root pairing takes values. `RootPairing.Hom.isValuedIn_source` is the converse.
* `RootPairing.Hom.pairingIn_indexEquiv`: the index bijection preserves pairings valued in a
  coefficient ring.
* `RootPairing.Base.map_equiv_cartanMatrixIn`: pushing a base forward along an equivalence of root
  pairings reindexes its `S`-valued Cartan matrix (defined via Mathlib's chosen `S`-valued lifts)
  without requiring `S → R` to be injective.
* `RootPairing.Hom.indexEquiv_reflectionPerm`: it commutes with `RootPairing.reflectionPerm`, and
  therefore with the negation of an index, which is `RootPairing.reflectionPerm i i` by definition
  and is rewritten to that form by the `simp` lemma `RootPairing.indexNeg_neg`.
* `RootPairing.Hom.root_indexEquiv_eq_add_iff` and
  `RootPairing.Hom.root_indexEquiv_eq_sub_iff`: it preserves and reflects the relations
  `α = β + γ` and `α = β - γ` between roots.
* `RootPairing.Hom.linearIndependent_root_indexEquiv_iff`: it preserves and reflects linear
  independence of a pair of roots; consequently `RootPairing.Hom.isReduced` and
  `RootPairing.Equiv.isReduced` transport reducedness to the target pairing.
* `RootPairing.Hom.isReduced_source`: if the target of a homomorphism is reduced, then so is the
  source. Here the weight map need not be injective.
* `RootPairing.Hom.chainTopCoeff_indexEquiv` and `RootPairing.Hom.chainBotCoeff_indexEquiv`: it
  preserves the two root-string coefficients.
* `RootPairing.Hom.coroot'_weightMap` and `RootPairing.Hom.weightMap_reflection`: the weight map
  preserves coroot values and intertwines the reflection at a root with the reflection at its
  image. These generalise Mathlib's `RootPairing.Equiv.coroot'_weightEquiv` and
  `RootPairing.Equiv.weightEquiv_reflection` from equivalences to morphisms.
* `RootPairing.Hom.eq_of_weightMap_eq_of_sub_mem_rootSpan`: for a finite anisotropic source over a
  domain the weight map is injective on every coset of the `S`-span of the roots, for instance of
  the root span `P.rootSpan R` or of the root lattice `P.rootSpan ℤ`.
* `RootPairing.Hom.coeff_mapDomain_weightMap`: under the same hypotheses, if an element `g` of the
  group algebra is supported in the coset of a weight `ν`, then the coefficient at `f ν` of the
  image of `g` under `e^x ↦ e^{f x}` is the coefficient of `g` at `ν`.
* `RootPairing.smul_eq_self_of_mem_ker_indexHom`: an automorphism fixing every root index fixes
  the root span pointwise.

These invariance facts show that an automorphism of a root system permutes the matrices of Geck's
construction, as developed in `TauCeti.LinearAlgebra.RootSystem.GeckConstruction.Symmetry`.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4--6*, Ch. VI, §1.
-/

public section

namespace RootPairing

open Function Set

variable {ι ι₂ R M N M₂ N₂ : Type*} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup M₂] [Module R M₂] [AddCommGroup N₂] [Module R N₂]
  {P : RootPairing ι R M N} {P₂ : RootPairing ι₂ R M₂ N₂}

namespace Hom

/-- A homomorphism of root pairings transports the property that all root-coroot pairings take
values in a given coefficient ring. -/
theorem isValuedIn (f : P.Hom P₂) (S : Type*) [CommRing S] [Algebra S R]
    [P.IsValuedIn S] : P₂.IsValuedIn S where
  exists_value i j := by
    obtain ⟨i, rfl⟩ := f.indexEquiv.surjective i
    obtain ⟨j, rfl⟩ := f.indexEquiv.surjective j
    rw [f.pairing]
    exact P.exists_value i j

/-- If the target of a homomorphism of root pairings takes values in a given coefficient ring, then
so does the source. For the other direction see `RootPairing.Hom.isValuedIn`. -/
theorem isValuedIn_source (f : P.Hom P₂) (S : Type*) [CommRing S] [Algebra S R]
    [P₂.IsValuedIn S] : P.IsValuedIn S := by
  let := f.flip.isValuedIn S
  exact inferInstanceAs (P.flip.flip.IsValuedIn S)

/-- The index bijection of a homomorphism of root pairings preserves the pairing valued in a
coefficient ring. The map `S → R` need not be injective: `RootPairing.pairingIn` is chosen from
the pairing in `R` alone, which `f` preserves. -/
@[simp]
theorem pairingIn_indexEquiv (f : P.Hom P₂) (S : Type*) [CommRing S] [Algebra S R]
    [P.IsValuedIn S] (i j : ι) :
    letI := f.isValuedIn S
    P₂.pairingIn S (f.indexEquiv i) (f.indexEquiv j) = P.pairingIn S i j := by
  simp only [pairingIn, f.pairing]

/-- The weight map of a root-pairing homomorphism carries the `S`-span of the roots into the
`S`-span of the target roots, for any scalar ring `S` compatible with `R`. -/
theorem weightMap_mem_rootSpan {S : Type*} [CommRing S] [Module S M] [Module S M₂]
    [LinearMap.CompatibleSMul M M₂ S R] (f : P.Hom P₂) {x : M} (hx : x ∈ P.rootSpan S) :
    f.weightMap x ∈ P₂.rootSpan S :=
  Submodule.mapsTo_span (f := f.weightMap.restrictScalars S) (by
    rintro _ ⟨i, rfl⟩
    exact ⟨f.indexEquiv i, (f.root_weightMap_apply P P₂ i).symm⟩) hx

/-- The contravariant coweight map of a root-pairing homomorphism carries the `S`-span of the
target coroots into the `S`-span of the source coroots, for any scalar ring `S` compatible with
`R`. -/
theorem coweightMap_mem_corootSpan {S : Type*} [CommRing S] [Module S N] [Module S N₂]
    [LinearMap.CompatibleSMul N₂ N S R] (f : P.Hom P₂) {y : N₂} (hy : y ∈ P₂.corootSpan S) :
    f.coweightMap y ∈ P.corootSpan S :=
  Submodule.mapsTo_span (f := f.coweightMap.restrictScalars S) (by
    rintro _ ⟨j, rfl⟩
    exact ⟨f.indexEquiv.symm j, (f.coroot_coweightMap_apply P P₂ j).symm⟩) hy

/-- The index bijection of a homomorphism of root pairings commutes with root reflections. -/
@[simp]
theorem indexEquiv_reflectionPerm (f : P.Hom P₂) (i j : ι) :
    f.indexEquiv (P.reflectionPerm i j) =
      P₂.reflectionPerm (f.indexEquiv i) (f.indexEquiv j) := by
  refine P₂.root.injective ?_
  rw [← Hom.root_weightMap_apply]
  simp [root_reflectionPerm, reflection_apply_root, Hom.root_weightMap_apply]

/-- The weight map of a homomorphism of root pairings preserves coroot values: pulling the coroot
functional at `f.indexEquiv i` back along `f.weightMap` gives the coroot functional at `i`. This
generalises Mathlib's `RootPairing.Equiv.coroot'_weightEquiv` from equivalences to morphisms. -/
@[grind =]
theorem coroot'_weightMap (f : P.Hom P₂) (i : ι) (x : M) :
    P₂.coroot' (f.indexEquiv i) (f.weightMap x) = P.coroot' i x := by
  simpa [coroot', Hom.coroot_coweightMap_apply] using
    congrArg (fun g : Module.Dual R M ↦ g x)
      (f.weight_coweight_transpose_apply P P₂ (P₂.coroot (f.indexEquiv i)))

/-- The weight map of a homomorphism of root pairings preserves and reflects membership in the
central kernel. -/
@[simp↓]
theorem weightMap_mem_corootKer_iff (f : P.Hom P₂) {x : M} :
    f.weightMap x ∈ P₂.corootKer ↔ x ∈ P.corootKer := by
  simp only [mem_corootKer, ← f.indexEquiv.forall_congr_right, coroot'_weightMap]

/-- The central kernel of the source of a homomorphism of root pairings is the preimage of the
central kernel of the target under the weight map. -/
@[simp]
theorem comap_corootKer (f : P.Hom P₂) : P₂.corootKer.comap f.weightMap = P.corootKer :=
  Submodule.ext fun _ ↦ f.weightMap_mem_corootKer_iff

/-- The weight map of a homomorphism of root pairings intertwines the reflection at a root with
the reflection at its image. This generalises Mathlib's `RootPairing.Equiv.weightEquiv_reflection`
from equivalences to morphisms, with the same proof. -/
theorem weightMap_reflection (f : P.Hom P₂) (i : ι) (x : M) :
    f.weightMap (P.reflection i x) = P₂.reflection (f.indexEquiv i) (f.weightMap x) := by
  rw [reflection_apply, reflection_apply, map_sub, map_smul, Hom.root_weightMap_apply,
    coroot'_weightMap]

/-- The weight map of a homomorphism of root pairings is the transpose of its coweight map. -/
theorem weightMap_eq_comp_dualMap (f : P.Hom P₂) :
    f.weightMap = P₂.toPerfPair.symm.toLinearMap ∘ₗ f.coweightMap.dualMap ∘ₗ
      P.toPerfPair.toLinearMap := by
  ext x
  refine P₂.toPerfPair.injective (LinearMap.ext fun y ↦ ?_)
  simpa using LinearMap.congr_fun (f.weight_coweight_transpose_apply P P₂ y) x

private theorem bijective_weightMap_of_coweightMap (f : P.Hom P₂)
    (h : Bijective f.coweightMap) : Bijective f.weightMap := by
  rw [f.weightMap_eq_comp_dualMap]
  exact (P.toPerfPair.trans
    ((LinearEquiv.ofBijective _ h).dualMap.trans P₂.toPerfPair.symm)).bijective

/-- The weight map of a homomorphism of root pairings is bijective exactly when its coweight map
is. In that case the homomorphism is an equivalence. -/
theorem bijective_weightMap_iff_coweightMap (f : P.Hom P₂) :
    Bijective f.weightMap ↔ Bijective f.coweightMap :=
  ⟨fun h ↦ by simpa using f.flip.bijective_weightMap_of_coweightMap (by simpa using h),
    f.bijective_weightMap_of_coweightMap⟩

/-- **The weight map of a homomorphism of root pairings is injective on every coset of the root
span**, for a finite anisotropic source over a domain: weights with the same image have the same
values on all coroots. The span may be taken over any scalar ring `S` compatible with `R`: `S = R`
gives the cosets of `P.rootSpan R`, and `S = ℤ` those of the root lattice. Finite crystallographic
pairings in characteristic zero are anisotropic. -/
theorem eq_of_weightMap_eq_of_sub_mem_rootSpan {S : Type*} [CommRing S] [Module S M] [SMul S R]
    [IsScalarTower S R M] [Fintype ι] [IsDomain R] [P.IsAnisotropic] (f : P.Hom P₂) {x y : M}
    (hxy : x - y ∈ P.rootSpan S) (h : f.weightMap x = f.weightMap y) : x = y := by
  have hcoroot (i : ι) : P.coroot' i (x - y) = 0 := by
    rw [← f.coroot'_weightMap, map_sub, h, sub_self, map_zero]
  have hker : x - y ∈ LinearMap.ker P.RootForm :=
    LinearMap.mem_ker.mpr <| LinearMap.ext fun z ↦ by
      simp only [rootForm_apply_apply, hcoroot, zero_mul, Finset.sum_const_zero,
        LinearMap.zero_apply]
  exact sub_eq_zero.mp <| Submodule.disjoint_def.mp P.disjoint_rootSpan_ker_rootForm _
    ((Submodule.restrictScalars_mem S _ _).mp (Submodule.span_le_restrictScalars S R _ hxy)) hker

/-- **Coefficients along the map `e^x ↦ e^{f x}` of group algebras induced by a homomorphism `f` of
root pairings**, for a finite anisotropic source over a domain: if `g` is supported in the coset
`ν + P.rootSpan S` of the root span, then the coefficient of its image at `f ν` is the coefficient
of `g` at `ν`. As in `RootPairing.Hom.eq_of_weightMap_eq_of_sub_mem_rootSpan`, the span may be taken
over any scalar ring `S` compatible with `R`. The weight `ν` must lie in the coset containing the
support: otherwise the coefficient of `g` at `ν` is zero, but `f` may identify `ν` with a weight in
the support. -/
theorem coeff_mapDomain_weightMap {S A : Type*} [CommRing S] [Module S M] [SMul S R]
    [IsScalarTower S R M] [Semiring A] [Fintype ι] [IsDomain R] [P.IsAnisotropic] (f : P.Hom P₂)
    {g : AddMonoidAlgebra A M} {ν : M} (hg : ∀ x ∈ g.coeff.support, x - ν ∈ P.rootSpan S) :
    (AddMonoidAlgebra.mapDomain f.weightMap g).coeff (f.weightMap ν) = g.coeff ν := by
  rw [AddMonoidAlgebra.coeff_mapDomain]
  refine Finsupp.mapDomain_apply' {x | x - ν ∈ P.rootSpan S} _ (fun x hx ↦ ?_)
    (fun x hx y hy hxy ↦ ?_) ?_
  · rw [Set.mem_ofPred_eq]
    exact hg x (Finset.mem_coe.mp hx)
  · rw [Set.mem_ofPred_eq] at hx hy
    refine f.eq_of_weightMap_eq_of_sub_mem_rootSpan (S := S) ?_ hxy
    rw [← sub_sub_sub_cancel_right x y ν]
    exact sub_mem hx hy
  · simp

/-- If the target of a homomorphism of root pairings is reduced, then so is the source. The weight
map need not be injective. For the other direction see `RootPairing.Hom.isReduced`. -/
theorem isReduced_source (f : P.Hom P₂) [P₂.IsReduced] : P.IsReduced where
  eq_or_eq_neg i j hij := by
    have hdep : ¬LinearIndependent R ![P₂.root (f.indexEquiv i), P₂.root (f.indexEquiv j)] :=
      fun hli ↦ hij <| .of_comp f.weightMap <| by
        simpa only [Matrix.comp_vec2, Hom.root_weightMap_apply] using hli
    simpa only [EmbeddingLike.apply_eq_iff_eq, root_eq_neg_iff, ← f.indexEquiv_reflectionPerm] using
      IsReduced.eq_or_eq_neg _ _ hdep

section Injective

variable (f : P.Hom P₂) (hf : Injective f.weightMap)
include hf

/-- A homomorphism of root pairings with injective weight map carries roots to roots, and carries
nothing else to a root. -/
theorem weightMap_mem_range_root_iff {m : M} :
    f.weightMap m ∈ range P₂.root ↔ m ∈ range P.root := by
  rw [← hf.mem_set_image, ← range_comp, f.root_weightMap, EquivLike.range_comp]

/-- The index bijection of a homomorphism with injective weight map preserves and reflects
the relation `α = β + γ` between roots. -/
@[simp]
theorem root_indexEquiv_eq_add_iff (k i j : ι) :
    P₂.root (f.indexEquiv k) = P₂.root (f.indexEquiv i) + P₂.root (f.indexEquiv j) ↔
      P.root k = P.root i + P.root j := by
  simp only [← Hom.root_weightMap_apply, ← map_add, hf.eq_iff]

/-- The index bijection of a homomorphism with injective weight map preserves and reflects
the relation `α = β - γ` between roots. -/
@[simp]
theorem root_indexEquiv_eq_sub_iff (k j i : ι) :
    P₂.root (f.indexEquiv k) = P₂.root (f.indexEquiv j) - P₂.root (f.indexEquiv i) ↔
      P.root k = P.root j - P.root i := by
  simp only [← Hom.root_weightMap_apply, ← map_sub, hf.eq_iff]

/-- The index bijection of a homomorphism with injective weight map preserves and reflects linear
independence of a pair of roots. -/
@[simp]
theorem linearIndependent_root_indexEquiv_iff (i j : ι) :
    LinearIndependent R ![P₂.root (f.indexEquiv i), P₂.root (f.indexEquiv j)] ↔
      LinearIndependent R ![P.root i, P.root j] := by
  rw [← f.weightMap.linearIndependent_iff_of_injOn hf.injOn]
  congr!
  ext k
  fin_cases k <;> simp [Hom.root_weightMap_apply]

/-- A homomorphism with injective weight map transports reducedness to the target. -/
theorem isReduced [P.IsReduced] : P₂.IsReduced := by
  rw [isReduced_iff']; intro i₂ j₂ hij hdep
  obtain ⟨i, rfl⟩ := f.indexEquiv.surjective i₂
  obtain ⟨j, rfl⟩ := f.indexEquiv.surjective j₂
  rcases IsReduced.eq_or_eq_neg i j (mt (f.linearIndependent_root_indexEquiv_iff hf i j).mpr hdep)
    with hroot | hroot
  · exact absurd (congrArg f.indexEquiv (P.root.injective hroot)) hij
  · rw [← Hom.root_weightMap_apply P P₂ i f, hroot, map_neg, Hom.root_weightMap_apply P P₂ j f]

end Injective

section Chain

variable (f : P.Hom P₂) [Finite ι] [CharZero R] [IsDomain R] [P.IsCrystallographic]

/-- The index bijection of a homomorphism of finite crystallographic root pairings preserves the
number of times one may add `P.root i` to `P.root j` and stay among the roots. -/
@[simp]
theorem chainTopCoeff_indexEquiv (i j : ι) :
    letI := Finite.of_equiv ι f.indexEquiv
    letI := f.isValuedIn ℤ
    P₂.chainTopCoeff (f.indexEquiv i) (f.indexEquiv j) = P.chainTopCoeff i j := by
  let := f.isValuedIn ℤ
  exact chainTopCoeff_eq_of_pairingIn f.indexEquiv (f.pairingIn_indexEquiv ℤ) i j

/-- The index bijection of a homomorphism of finite crystallographic root pairings preserves the
number of times one may subtract `P.root i` from `P.root j` and stay among the roots. -/
@[simp]
theorem chainBotCoeff_indexEquiv (i j : ι) :
    letI := Finite.of_equiv ι f.indexEquiv
    letI := f.isValuedIn ℤ
    P₂.chainBotCoeff (f.indexEquiv i) (f.indexEquiv j) = P.chainBotCoeff i j := by
  let := f.isValuedIn ℤ
  exact chainBotCoeff_eq_of_pairingIn f.indexEquiv (f.pairingIn_indexEquiv ℤ) i j

end Chain

end Hom

/-- An equivalence of root pairings transports reducedness from the source to the target. -/
theorem Equiv.isReduced (e : P.Equiv P₂) [P.IsReduced] : P₂.IsReduced :=
  e.toHom.isReduced e.bijective_weightMap.injective

section Equiv

/-- An equivalence of root pairings maps the source central kernel onto the target central
kernel. -/
theorem Equiv.map_corootKer (e : P.Equiv P₂) :
    P.corootKer.map e.weightMap = P₂.corootKer := by
  rw [← e.toHom.comap_corootKer,
    Submodule.map_comap_eq_of_surjective e.bijective_weightMap.surjective]

/-- The inverse of the coweight map of an equivalence `e` of root pairings carries the coroot
`αᵢ^∨` to the coroot with index `e.indexEquiv i`. -/
@[simp]
theorem Equiv.coweightEquiv_symm_coroot (e : P.Equiv P₂) (i : ι) :
    e.coweightEquiv.symm (P.coroot i) = P₂.coroot (e.indexEquiv i) := by
  rw [LinearEquiv.symm_apply_eq, coweightEquiv_apply, Hom.coroot_coweightMap_apply,
    _root_.Equiv.symm_apply_apply]

/-- Pushing a base forward along an equivalence of root pairings reindexes its `S`-valued Cartan
matrix, without requiring `S → R` to be injective: `RootPairing.pairingIn` is chosen solely from
the pairing in `R`, which `e` preserves (`RootPairing.Hom.pairingIn_indexEquiv`). When `S → R` is
not injective this transports Mathlib's chosen `S`-valued lifts rather than a uniquely determined
integral Cartan matrix. -/
theorem Base.map_equiv_cartanMatrixIn (S : Type*) [CommRing S] [Algebra S R]
    [P.IsValuedIn S] [P₂.IsValuedIn S] [DecidableEq ι₂] (b : P.Base) (e : P.Equiv P₂) :
    (b.map e).cartanMatrixIn S =
      (b.cartanMatrixIn S).reindex (b.supportMapEquiv e) (b.supportMapEquiv e) := by
  ext i j
  simp only [Base.cartanMatrixIn_def, Matrix.reindex_apply, Matrix.submatrix_apply,
    Base.supportMapEquiv_symm_apply_coe]
  simpa using e.toHom.pairingIn_indexEquiv S (e.indexEquiv.symm i) (e.indexEquiv.symm j)

end Equiv

/-- An automorphism in the kernel of `RootPairing.Equiv.indexHom` fixes every element of the root
span `P.rootSpan R`. -/
theorem smul_eq_self_of_mem_ker_indexHom (P : RootPairing ι R M N) {g : P.Aut}
    (hg : g ∈ (Equiv.indexHom P).ker) {x : M} (hx : x ∈ P.rootSpan R) :
    g • x = x :=
  LinearMap.eqOn_span (f := g.weightMap) (g := LinearMap.id)
    (by
      rintro _ ⟨i, rfl⟩
      rw [LinearMap.id_apply, Hom.root_weightMap_apply, ← Equiv.indexHom_apply,
        MonoidHom.mem_ker.mp hg, _root_.Equiv.Perm.one_apply])
    hx

end RootPairing
