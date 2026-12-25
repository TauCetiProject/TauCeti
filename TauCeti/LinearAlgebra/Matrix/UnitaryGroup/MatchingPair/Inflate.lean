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

Let the indicators of subgroups `I ≤ A` and `I' ≤ U_n(R)` form a matching pair
(`Matrix.IsMatchingPair`) of length `orderOf τ` at a level `K ≤ I'`, where `I'` is stable under
`σ`. Let `red' : I' →* N` intertwine `σ` with `φ τ` on `N`, and let `red : I →* Q` agree with
`red'` along `j` and a homomorphism `emb : Q →* N^τ`. If `S` on `N ⋊[φ] Γ` is
`N`-conjugation-invariant and descends over the coset of `τ` to `X` on `N^τ`
(`MonoidHom.DescendsOnCoset`), then the inflations of `X ∘ emb` along `red` and of
`x ↦ S (inl x * inr τ)` along `red'` form a matching pair
(`Matrix.IsMatchingPair.inflateSubgroup_of_descendsOnCoset`). The pointwise statements are in
`TauCeti.GroupTheory.SemidirectProduct.InflateDescent`.

In base change along an unramified extension, `I` and `I'` are levels at a place `w` and at the
place `u` above it, `red` and `red'` are the reductions to `GL_n(k_w)` and `GL_n(k_u)`, and `S` is
a class function on `GL_n(k_u) ⋊ Gal(k_u/k_w)` whose Shintani descent `X` is a character of
`GL_n(k_w)`. The result then says that the inflated test functions at the two levels match.

## Main results

* `Matrix.IsMatchingPair.inflateSubgroup_of_descendsOnCoset`: matching of inflated functions.

## Provenance

Adapted from `New.isMatchingPairAbove_inflateConj` in
`src/Lib/GaloisRep/BaseChange/ShintaniLift.lean` of the Riemann Hypothesis repository
(<https://github.com/leanprover-community/riemann-hypothesis>, commit `bc0e48a9c6`, Apache 2.0,
descended from <https://github.com/lsernau/grh-lean>), generalized from `GL_n` over local fields
to subgroups of unitary groups with equivariant reductions.
-/

public section

open SemidirectProduct

namespace Matrix.IsMatchingPair

variable {R n : Type*} [CommRing R] [StarRing R] [Fintype n] [DecidableEq n]
  {σ : R →+* R} {hσ : ∀ x, σ (star x) = star (σ x)} {u : R} {D : Subgroup Rˣ}
  {A M₀ : Type*} [Group A] {j : A → unitary (Matrix n n R)}
  {K : Subgroup (unitary (Matrix n n R))} {Q N Γ α : Type*} [Group Q] [Group N] [Group Γ]
  [Zero α] [Zero M₀] [One M₀] [NeZero (1 : M₀)] {I : Subgroup A}
  {I' : Subgroup (unitary (Matrix n n R))} {red : I →* Q} {red' : I' →* N} {φ : Γ →* MulAut N}
  {τ : Γ}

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
