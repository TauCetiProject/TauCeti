/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.Chain
public import TauCeti.LinearAlgebra.RootSystem.Basic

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
index bijection. Only the source coefficient-valuedness and finiteness instances are required.

Mathlib's `RootPairing.Hom.pairing` gives the pairing in the coefficient ring. The invariance
lemmas here also apply to combinatorial expressions in the index bijection, without introducing
weight-space vectors.

## Main results

* `RootPairing.Hom.weightMap_mem_range_root_iff`: the weight map carries roots to roots and
  nothing else to a root.
* `RootPairing.Hom.weightMap_mem_rootSpan`, `RootPairing.Hom.coweightMap_mem_corootSpan`,
  `RootPairing.Equiv.map_span_root`, `RootPairing.Equiv.map_span_coroot`,
  `RootPairing.Equiv.weightMap_mem_rootSpan_iff`, and
  `RootPairing.Equiv.coweightMap_mem_corootSpan_iff`: the weight map preserves (and for
  equivalences, maps onto and reflects) the `S`-span of roots, and the coweight map preserves (and
  for equivalences, maps onto and reflects) the `S`-span of coroots.
* `RootPairing.Equiv.weightMap_mem_corootKer_iff` and `RootPairing.Equiv.map_corootKer`:
  an equivalence of root pairings maps the central kernel onto the target central kernel.
* `RootPairing.Hom.isValuedIn`: the target root pairing takes values in any coefficient ring in
  which the source root pairing takes values.
* `RootPairing.Hom.pairingIn_indexEquiv`: the index bijection preserves pairings valued in a
  coefficient ring.
* `RootPairing.Hom.indexEquiv_reflectionPerm`: it commutes with `RootPairing.reflectionPerm`, and
  therefore with the negation of an index, which is `RootPairing.reflectionPerm i i` by definition
  and is rewritten to that form by the `simp` lemma `RootPairing.indexNeg_neg`.
* `RootPairing.Hom.root_indexEquiv_eq_add_iff` and
  `RootPairing.Hom.root_indexEquiv_eq_sub_iff`: it preserves and reflects the relations
  `α = β + γ` and `α = β - γ` between roots.
* `RootPairing.Hom.linearIndependent_root_indexEquiv_iff`: it preserves and reflects linear
  independence of a pair of roots; consequently `RootPairing.Hom.isReduced` and
  `RootPairing.Equiv.isReduced` transport reducedness to the target pairing.
* `RootPairing.Equiv.isRootSystem`: an equivalence of root pairings transports `IsRootSystem`.
* `RootPairing.Hom.chainTopCoeff_indexEquiv` and `RootPairing.Hom.chainBotCoeff_indexEquiv`: it
  preserves the two root-string coefficients.
* `RootPairing.Hom.coroot'_weightMap` and `RootPairing.Hom.weightMap_reflection`: the weight map
  preserves coroot values and intertwines the reflection at a root with the reflection at its
  image. These generalise Mathlib's `RootPairing.Equiv.coroot'_weightEquiv` and
  `RootPairing.Equiv.weightEquiv_reflection` from equivalences to morphisms.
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

/-- The weight map of a homomorphism of root pairings intertwines the reflection at a root with
the reflection at its image. This generalises Mathlib's `RootPairing.Equiv.weightEquiv_reflection`
from equivalences to morphisms, with the same proof. -/
theorem weightMap_reflection (f : P.Hom P₂) (i : ι) (x : M) :
    f.weightMap (P.reflection i x) = P₂.reflection (f.indexEquiv i) (f.weightMap x) := by
  rw [reflection_apply, reflection_apply, map_sub, map_smul, Hom.root_weightMap_apply,
    coroot'_weightMap]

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

section Equiv

/-- An equivalence of root pairings carries the `S`-span of the roots onto the `S`-span of the
target roots, for any scalar semiring `S` compatible with `R`. -/
theorem Equiv.map_span_root (S : Type*) [Semiring S] [Module S M] [Module S M₂]
    [LinearMap.CompatibleSMul M M₂ S R] (e : P.Equiv P₂) :
    (Submodule.span S (range P.root)).map (e.weightEquiv.restrictScalars S : M →ₗ[S] M₂) =
      Submodule.span S (range P₂.root) := by
  rw [Submodule.map_span, ← Set.range_comp]
  have h : (e.weightEquiv.restrictScalars S : M →ₗ[S] M₂) ∘ P.root = P₂.root ∘ e.indexEquiv :=
    funext fun i ↦ by simp [Hom.root_weightMap_apply]
  rw [h, EquivLike.range_comp]

/-- An equivalence of root pairings carries the `S`-span of the target coroots onto the `S`-span
of the source coroots, for any scalar semiring `S` compatible with `R`. -/
theorem Equiv.map_span_coroot (S : Type*) [Semiring S] [Module S N] [Module S N₂]
    [LinearMap.CompatibleSMul N₂ N S R] (e : P.Equiv P₂) :
    (Submodule.span S (range P₂.coroot)).map (e.coweightEquiv.restrictScalars S : N₂ →ₗ[S] N) =
      Submodule.span S (range P.coroot) := by
  rw [Submodule.map_span, ← Set.range_comp]
  have h : (e.coweightEquiv.restrictScalars S : N₂ →ₗ[S] N) ∘ P₂.coroot =
      P.coroot ∘ e.indexEquiv.symm :=
    funext fun i ↦ by simp [Hom.coroot_coweightMap_apply]
  rw [h, EquivLike.range_comp]

/-- An equivalence of root pairings transports `IsRootSystem` from the source to the target. -/
theorem Equiv.isRootSystem (e : P.Equiv P₂) [P.IsRootSystem] : P₂.IsRootSystem where
  span_root_eq_top := by
    rw [← e.map_span_root R, IsRootSystem.span_root_eq_top, Submodule.map_top,
      LinearMap.range_eq_top]
    exact e.bijective_weightMap.surjective
  span_coroot_eq_top := by
    rw [← e.symm.map_span_coroot R, IsRootSystem.span_coroot_eq_top, Submodule.map_top,
      LinearMap.range_eq_top]
    exact e.symm.bijective_coweightMap.surjective

/-- An equivalence of root pairings transports reducedness from the source to the target. -/
theorem Equiv.isReduced (e : P.Equiv P₂) [P.IsReduced] : P₂.IsReduced :=
  e.toHom.isReduced e.bijective_weightMap.injective

/-- An equivalence of root pairings preserves and reflects membership in the central kernel. -/
theorem Equiv.weightMap_mem_corootKer_iff (e : P.Equiv P₂) {x : M} :
    e.weightMap x ∈ P₂.corootKer ↔ x ∈ P.corootKer := by
  simp only [mem_corootKer, ← e.weightEquiv_apply]
  refine ⟨fun h i ↦ ?_, fun h j ↦ ?_⟩
  · rw [← e.coroot'_weightEquiv i x]
    exact h (e.indexEquiv i)
  · obtain ⟨i, rfl⟩ := e.indexEquiv.surjective j
    rw [e.coroot'_weightEquiv i x]
    exact h i

/-- An equivalence of root pairings maps the source central kernel onto the target central
kernel. -/
theorem Equiv.map_corootKer (e : P.Equiv P₂) :
    P.corootKer.map e.weightMap = P₂.corootKer := by
  ext y
  simp only [Submodule.mem_map]
  refine ⟨?_, fun hy ↦ ⟨e.weightEquiv.symm y, ?_, e.weightMap_weightEquiv_symm y⟩⟩
  · rintro ⟨x, hx, rfl⟩
    exact e.weightMap_mem_corootKer_iff.mpr hx
  · rw [← e.weightMap_mem_corootKer_iff, e.weightMap_weightEquiv_symm]
    exact hy

/-- An equivalence of root pairings preserves and reflects membership in the `S`-span of roots. -/
theorem Equiv.weightMap_mem_rootSpan_iff {S : Type*} [CommRing S] [Module S M] [Module S M₂]
    [LinearMap.CompatibleSMul M M₂ S R] (e : P.Equiv P₂) {x : M} :
    e.weightMap x ∈ P₂.rootSpan S ↔ x ∈ P.rootSpan S := by
  rw [RootPairing.rootSpan, ← e.map_span_root S]
  simpa [RootPairing.rootSpan] using
    Submodule.mem_map_equiv (Submodule.span S (range P.root))
      (e := e.weightEquiv.restrictScalars S) (x := e.weightMap x)

/-- An equivalence of root pairings preserves and reflects membership in the `S`-span of
coroots. -/
theorem Equiv.coweightMap_mem_corootSpan_iff {S : Type*} [CommRing S] [Module S N] [Module S N₂]
    [LinearMap.CompatibleSMul N₂ N S R] (e : P.Equiv P₂) {y : N₂} :
    e.coweightMap y ∈ P.corootSpan S ↔ y ∈ P₂.corootSpan S := by
  rw [RootPairing.corootSpan, ← e.map_span_coroot S]
  simpa [RootPairing.corootSpan] using
    Submodule.mem_map_equiv (Submodule.span S (range P₂.coroot))
      (e := e.coweightEquiv.restrictScalars S) (x := e.coweightMap y)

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
