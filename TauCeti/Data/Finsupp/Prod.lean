/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Pushing forward along a projection of a product

For a finitely supported function `f` on `α × β`, the push-forward of `f` along the first
projection adds up each fibre: if `β` is finite, `f.mapDomain Prod.fst a = ∑ b, f (a, b)`.
Likewise, if `α` is finite, `f.mapDomain Prod.snd b = ∑ a, f (a, b)`. For exponents of monomials
in copies `(x, k)` of variables `x`, the push-forward along `Prod.fst` is the exponent that adds up
the copies of each variable.

A finitely supported function on `α × β` whose support has first coordinates in a finset `s` is
the image under `Finsupp.embDomain` of a function on `s × β`.

## Main results

* `Finsupp.mapDomain_fst_apply` (for finite `β`), `Finsupp.mapDomain_snd_apply` (for finite
  `α`): the values of the push-forwards along the two projections.
* `Finsupp.mapDomain_fst_uncurry_apply`, `Finsupp.mapDomain_snd_uncurry`: the push-forwards of an
  uncurried function `f : α →₀ β →₀ M`, with no finiteness condition on `α` or `β`.
* `Finsupp.mapDomain_fst_eq_mapDomain_snd_of_support_subset_diagonal`: a function on `α × α`
  supported on the diagonal has equal push-forwards along the two projections.
* `Finsupp.mem_range_embDomain_subtype_prodMap`: if every first coordinate in the support of `f`
  lies in `s`, then `f` is in the range of `embDomain` along `s × β ↪ α × β`.

## References

* `Finsupp.mapDomain_fst_apply` is adapted from `New.mapDomain_fst_apply` in
  `src/New/Derivatives/Sharpness/LeastValuation.lean` of
  <https://github.com/leanprover-community/riemann-hypothesis/tree/3ad0b4b58709>, where it is
  stated for exponents `X × K →₀ ℕ`; here the values lie in any additive commutative monoid.
  `Finsupp.mapDomain_snd_apply` is its mirror image.
-/

public section

namespace Finsupp

variable {α β M : Type*} [AddCommMonoid M]

/-- For finite `β`, pushing forward along the first projection adds up each fibre: the value of
`f.mapDomain Prod.fst` at `a` is `∑ b, f (a, b)`. -/
theorem mapDomain_fst_apply [Fintype β] (f : α × β →₀ M) (a : α) :
    f.mapDomain Prod.fst a = ∑ b : β, f (a, b) := by
  classical
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [mapDomain_add, hf, hg, Finset.sum_add_distrib]
  | single p m =>
    obtain ⟨a', b'⟩ := p
    simp [mapDomain_single, single_apply, Prod.ext_iff, ite_and]

/-- For finite `α`, pushing forward along the second projection adds up each fibre: the value of
`f.mapDomain Prod.snd` at `b` is `∑ a, f (a, b)`. -/
theorem mapDomain_snd_apply [Fintype α] (f : α × β →₀ M) (b : β) :
    f.mapDomain Prod.snd b = ∑ a : α, f (a, b) := by
  classical
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [mapDomain_add, hf, hg, Finset.sum_add_distrib]
  | single p m =>
    obtain ⟨a', b'⟩ := p
    simp [mapDomain_single, single_apply, Prod.ext_iff, ite_and]

/-- Pushing forward the uncurried function `f.uncurry` along the first projection adds up each of
the functions `f a`. -/
theorem mapDomain_fst_uncurry_apply (f : α →₀ β →₀ M) (a : α) :
    f.uncurry.mapDomain Prod.fst a = (f a).degree := by
  classical
  have h : f.uncurry.mapDomain Prod.fst = f.sum fun a' g ↦ single a' g.degree := by
    rw [mapDomain, sum_uncurry_index]
    exact sum_congr fun a' _ ↦ by rw [degree_apply, single_finsetSum, sum]
  simp only [h, sum, _root_.sum_apply, single_apply, Finset.sum_ite_eq]
  split_ifs with ha
  · rfl
  · rw [notMem_support_iff.1 ha, map_zero]

/-- Pushing forward the uncurried function `f.uncurry` along the second projection adds up the
functions `f a`. -/
theorem mapDomain_snd_uncurry (f : α →₀ β →₀ M) :
    f.uncurry.mapDomain Prod.snd = f.sum fun _ g ↦ g := by
  rw [mapDomain, sum_uncurry_index]
  exact sum_congr fun a _ ↦ sum_single _

/-- A finitely supported function on `α × α` whose support lies on the diagonal has the same
push-forward along both projections. -/
theorem mapDomain_fst_eq_mapDomain_snd_of_support_subset_diagonal {f : α × α →₀ M}
    (h : ↑f.support ⊆ Set.diagonal α) : f.mapDomain Prod.fst = f.mapDomain Prod.snd :=
  mapDomain_congr rfl fun _ hx ↦ h hx

/-- If the first coordinate of every point of the support of `f : α × β →₀ M` lies in the finset
`s`, then `f` is the image under `embDomain` of a function on `s × β`, along the embedding
`s × β ↪ α × β`. -/
theorem mem_range_embDomain_subtype_prodMap {s : Finset α} {f : α × β →₀ M}
    (h : ∀ y ∈ f.support, y.1 ∈ s) : f ∈ Set.range (embDomain
      ((Function.Embedding.subtype (· ∈ s)).prodMap (Function.Embedding.refl β))) := by
  rw [mem_range_embDomain_iff, Function.Embedding.coe_prodMap, Set.range_prodMap,
    Function.Embedding.coe_refl, Set.range_id]
  exact fun y hy ↦ ⟨⟨⟨y.1, h y hy⟩, by simp⟩, Set.mem_univ _⟩

end Finsupp
