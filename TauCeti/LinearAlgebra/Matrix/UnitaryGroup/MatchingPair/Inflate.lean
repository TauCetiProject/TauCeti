/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SemidirectProduct.InflateDescent
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.MatchingPair

/-!
# Matching pairs of inflated functions

Let `f₀ : A → M₀` and `φ₀` on the unitary group of `Matrix n n R` form a matching pair
(`Matrix.IsMatchingPair`). Matching pairs pass to functions with smaller supports which agree at
the pairs of elements whose values under `f₀` and `φ₀` agree and are nonzero
(`Matrix.IsMatchingPair.of_support_subset`): the norm roots of `f₀`, `φ₀` serve for them.

The main application is the matching of inflated functions
(`Matrix.IsMatchingPair.inflateSubgroup_of_descendsOnCoset`). Let the indicators of subgroups
`I ≤ A` and `I' ≤ U_n(R)` form a matching pair at level `K ≤ I'`, with reductions `red : I →* Q`
and `red' : I' →* N` intertwining `σ` with `φ τ` on `N`. If `S` on `N ⋊[φ] Γ` is
`N`-conjugation-invariant and descends over the coset of `τ` to `X` on `N^τ`
(`MonoidHom.DescendsOnCoset`), then the inflations of `X` and of `x ↦ S (inl x * inr τ)` form a
matching pair of length `orderOf τ`.

## Main results

* `Matrix.IsMatchingPair.of_support_subset`: matching pairs with smaller supports.
* `Matrix.IsMatchingPair.inflateSubgroup_of_descendsOnCoset`: matching of inflated functions.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
`src/Lib/GaloisRep/BaseChange/ShintaniLift.lean` (`New.isMatchingPairAbove_inflateConj`),
generalized from `GL_n` over local fields to subgroups of unitary groups with equivariant
reductions.
-/

public section

open SemidirectProduct

namespace Matrix.IsMatchingPair

variable {R n : Type*} [CommRing R] [StarRing R] [Fintype n] [DecidableEq n]
  {σ : R →+* R} {hσ : ∀ x, σ (star x) = star (σ x)} {q : ℕ} {u : R} {D : Subgroup Rˣ}
  {A M M₀ : Type*} [Zero M] [Zero M₀] {j : A → unitary (Matrix n n R)}
  {K : Subgroup (unitary (Matrix n n R))}

/-- **Matching pairs with smaller supports.** Let `f₀`, `φ₀` be a matching pair and let `f`, `φ`
be supported in the supports of `f₀` and `φ₀`, with `φ` invariant under twisted conjugation by
`K`. If `f g = φ a` whenever `j g` is the twisted norm of `a` and `f₀ g = φ₀ a ≠ 0`, then `f`, `φ`
form a matching pair: the norm roots of `f₀`, `φ₀` serve. -/
theorem of_support_subset {f₀ : A → M₀} {φ₀ : unitary (Matrix n n R) → M₀}
    (h : IsMatchingPair hσ q u D j K f₀ φ₀) {f : A → M} {φ : unitary (Matrix n n R) → M}
    (hf : Function.support f ⊆ Function.support f₀)
    (hφ : Function.support φ ⊆ Function.support φ₀)
    (hinv : ∀ k ∈ K, ∀ δ, φ (k⁻¹ * δ * unitaryMap σ hσ k) = φ δ)
    (hval : ∀ g a, j g = (unitaryMap σ hσ).twistedNorm q a → f₀ g = φ₀ a → f₀ g ≠ 0 →
      f g = φ a) :
    IsMatchingPair hσ q u D j K f φ := by
  refine isMatchingPair_iff.2 ⟨hinv, fun P hP hPσ ↦ ?_⟩
  obtain ⟨z, hz, hz'⟩ := (isMatchingPair_iff.1 h).2 P ((Set.image_mono (Set.union_subset_union
    (Set.image_mono hf) (Set.image_mono hφ))) hP) hPσ
  refine ⟨z, hz, fun γ a hγ ha ↦ ⟨fun g hg hga ↦ ?_, fun δ hδ hφδ ↦ (hz' γ a hγ ha).2 δ hδ
    (hφ hφδ)⟩⟩
  have h₀ := (hz' γ a hγ ha).1 g hg hga
  by_cases hf₀ : f₀ g = 0
  · rw [Function.notMem_support.1 fun h ↦ hf h hf₀,
      Function.notMem_support.1 fun h ↦ hφ h (h₀ ▸ hf₀)]
  · exact hval g a (hg.trans hga.symm) h₀ hf₀

variable [Group A] {Q N Γ α : Type*} [Group Q] [Group N] [Group Γ] [Zero α] [One M₀]
  [NeZero (1 : M₀)] {I : Subgroup A} {I' : Subgroup (unitary (Matrix n n R))} {red : I →* Q}
  {red' : I' →* N} {φ : Γ →* MulAut N} {τ : Γ}

/-- **Matching of inflated functions.** Let the indicators of `I ≤ A` and `I' ≤ U_n(R)` form a
matching pair of length `orderOf τ` at level `K ≤ I'`. Let `I'` be stable under `σ`, with
`red' : I' →* N` intertwining `σ` with `φ τ`, and let `red : I →* Q` be compatible with `red'`
along `j` and `emb : Q →* N^τ`. If `S` on `N ⋊[φ] Γ` is `N`-conjugation-invariant and descends
over the coset of `τ` to `X`, then the inflations of `X ∘ emb` along `red` and of
`x ↦ S (inl x * inr τ)` along `red'` form a matching pair. -/
theorem inflateSubgroup_of_descendsOnCoset
    (h₀ : IsMatchingPair hσ (orderOf τ) u D j K ((I : Set A).indicator (1 : A → M₀))
      ((I' : Set (unitary (Matrix n n R))).indicator (1 : unitary (Matrix n n R) → M₀)))
    (hKI : K ≤ I') (hI' : ∀ g ∈ I', unitaryMap σ hσ g ∈ I')
    (hred : ∀ k : I', red' ⟨unitaryMap σ hσ k, hI' k k.property⟩ = φ τ (red' k))
    {emb : Q →* TauCeti.fixedSubgroup (φ τ).toMonoidHom}
    (hj : ∀ g (hg : g ∈ I) (hjg : j g ∈ I'), red' ⟨j g, hjg⟩ = emb (red ⟨g, hg⟩))
    {S : N ⋊[φ] Γ → α} (hS : ∀ x y, S ((inl y)⁻¹ * x * inl y) = S x)
    {X : TauCeti.fixedSubgroup (φ τ).toMonoidHom → α} (hdesc : φ.DescendsOnCoset τ S X) :
    IsMatchingPair hσ (orderOf τ) u D j K (I.inflateSubgroup red (X ∘ emb))
      (I'.inflateSubgroup red' fun x ↦ S (inl x * inr τ)) := by
  refine h₀.of_support_subset ?_ ?_ (fun k hk δ ↦ TauCeti.inflateSubgroup_twistedConj hI' hred hS
    (hKI hk) δ) fun g a hga h₀ga hne ↦ ?_
  · exact Subgroup.support_inflateSubgroup_subset.trans fun x hx ↦ by simpa using hx
  · exact Subgroup.support_inflateSubgroup_subset.trans fun x hx ↦ by simpa using hx
  have hg : g ∈ I := by_contra fun h ↦ hne (Set.indicator_of_notMem h _)
  have ha : a ∈ I' := by_contra fun h ↦ hne (h₀ga.trans (Set.indicator_of_notMem h _))
  have hjg : j g ∈ I' := hga ▸ (unitaryMap σ hσ).twistedNorm_mem hI' ha (orderOf τ)
  rw [Subgroup.inflateSubgroup_of_mem hg, TauCeti.inflateSubgroup_eq_of_descendsOnCoset hI' hred
    hdesc ha hga.symm (by rw [hj g hg hjg]; exact (emb _).property)]
  exact congrArg X (Subtype.ext (hj g hg hjg)).symm

end Matrix.IsMatchingPair
