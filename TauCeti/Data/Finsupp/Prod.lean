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
* `Finsupp.mapDomain_fst_embDomain_prodMap`, `Finsupp.mapDomain_snd_embDomain_prodMap`: the
  push-forwards of a function extended by zero from a product `ι × κ`.
* `Finsupp.support_subset_product_support_mapDomain`: a function with values in a monoid such as
  `ℕ` is supported on the product of the supports of its push-forwards.
* `Finsupp.mem_range_embDomain_prodMap_iff`: the functions extended by zero from a product `ι × κ`,
  in terms of the coordinates of the points of the support.
* `Finsupp.mem_range_embDomain_subtype_prodMap`: if every first coordinate in the support of `f`
  lies in `s`, then `f` is in the range of `embDomain` along `s × β ↪ α × β`.

## References

* `Finsupp.mapDomain_fst_apply` is adapted from `New.mapDomain_fst_apply` in
  `src/New/Derivatives/Sharpness/LeastValuation.lean` of
  <https://github.com/leanprover-community/riemann-hypothesis/tree/3ad0b4b58709>, where it is
  stated for exponents `X × K →₀ ℕ`; here the values lie in any additive commutative monoid.
  `Finsupp.mapDomain_snd_apply` is its mirror image.
* `Finsupp.support_subset_product_support_mapDomain` generalizes
  `support_subset_of_rowSums_colSums` in
  `EnumerativeCombinatorics/SymmetricFunction/Cauchy/KernelProduct.lean` of
  <https://github.com/AxiomMath/EnumerativeCombinatorics> (Colin Defant, Apache-2.0, commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`), stated there for functions on `ℕ × ℕ` with values
  in `ℕ`.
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
  have h : f.uncurry.mapDomain Prod.fst = f.sum fun a' g ↦ single a' g.degree := by
    rw [mapDomain, sum_uncurry_index]
    exact sum_congr fun a' _ ↦ by rw [degree_apply, single_finsetSum, sum]
  rw [h, ← sum_mapRange_index (hf := map_zero degree) fun _ ↦ single_zero _, sum_single,
    mapRange_apply]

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

/-- Extending a function on `ι × κ` by zero along a product `e × e'` of embeddings does not change
its values. -/
@[simp]
theorem embDomain_prodMap_apply_mk {ι κ N : Type*} [Zero N] (e : ι ↪ α) (e' : κ ↪ β)
    (f : ι × κ →₀ N) (i : ι) (k : κ) : f.embDomain (e.prodMap e') (e i, e' k) = f (i, k) :=
  embDomain_apply_self (e.prodMap e') f (i, k)

/-- Extending a function on `ι × κ` by zero along a product `e × e'` of embeddings and then pushing
it forward along the first projection is pushing it forward first and then extending along `e`. -/
@[simp]
theorem mapDomain_fst_embDomain_prodMap {ι κ : Type*} (e : ι ↪ α) (e' : κ ↪ β) (f : ι × κ →₀ M) :
    (f.embDomain (e.prodMap e')).mapDomain Prod.fst = (f.mapDomain Prod.fst).embDomain e := by
  simp only [embDomain_eq_mapDomain, ← mapDomain_comp, Function.Embedding.coe_prodMap,
    Prod.map_fst']

/-- Extending a function on `ι × κ` by zero along a product `e × e'` of embeddings and then pushing
it forward along the second projection is pushing it forward first and then extending along
`e'`. -/
@[simp]
theorem mapDomain_snd_embDomain_prodMap {ι κ : Type*} (e : ι ↪ α) (e' : κ ↪ β) (f : ι × κ →₀ M) :
    (f.embDomain (e.prodMap e')).mapDomain Prod.snd = (f.mapDomain Prod.snd).embDomain e' := by
  simp only [embDomain_eq_mapDomain, ← mapDomain_comp, Function.Embedding.coe_prodMap,
    Prod.map_snd']

/-- If no two nonzero elements of `M` add up to zero, as in `ℕ`, then a function on `α × β` is
supported on the product of the supports of its two push-forwards. -/
theorem support_subset_product_support_mapDomain [Subsingleton (AddUnits M)] (f : α × β →₀ M) :
    f.support ⊆ (f.mapDomain Prod.fst).support ×ˢ (f.mapDomain Prod.snd).support := by
  classical
  rw [mapDomain_support_of_subsingletonAddUnits, mapDomain_support_of_subsingletonAddUnits]
  exact Finset.subset_product

/-- A function on `α × β` is extended by zero from `ι × κ`, along a product `e × e'` of embeddings,
exactly when the coordinates of the points of its support lie in the ranges of `e` and `e'`. -/
theorem mem_range_embDomain_prodMap_iff {ι κ : Type*} {e : ι ↪ α} {e' : κ ↪ β} {f : α × β →₀ M} :
    f ∈ Set.range (embDomain (e.prodMap e')) ↔
      ∀ p ∈ f.support, p.1 ∈ Set.range e ∧ p.2 ∈ Set.range e' := by
  rw [mem_range_embDomain_iff, Function.Embedding.coe_prodMap, Set.range_prodMap]
  simp only [Set.subset_def, Finset.mem_coe, Set.mem_prod]

/-- If no two nonzero elements of `M` add up to zero, as in `ℕ`, then a function on `α × β` whose
push-forwards are supported in the ranges of `e` and `e'` is extended by zero from `ι × κ`. -/
theorem mem_range_embDomain_prodMap_of_support_mapDomain_subset [Subsingleton (AddUnits M)]
    {ι κ : Type*} {e : ι ↪ α} {e' : κ ↪ β} {f : α × β →₀ M}
    (h₁ : ↑(f.mapDomain Prod.fst).support ⊆ Set.range e)
    (h₂ : ↑(f.mapDomain Prod.snd).support ⊆ Set.range e') :
    f ∈ Set.range (embDomain (e.prodMap e')) :=
  mem_range_embDomain_prodMap_iff.2 fun _ hp ↦
    (Finset.mem_product.1 (support_subset_product_support_mapDomain f hp)).imp (h₁ ·) (h₂ ·)

/-- If the first coordinate of every point of the support of `f : α × β →₀ M` lies in the finset
`s`, then `f` is the image under `embDomain` of a function on `s × β`, along the embedding
`s × β ↪ α × β`. -/
theorem mem_range_embDomain_subtype_prodMap {s : Finset α} {f : α × β →₀ M}
    (h : ∀ y ∈ f.support, y.1 ∈ s) : f ∈ Set.range (embDomain
      ((Function.Embedding.subtype (· ∈ s)).prodMap (Function.Embedding.refl β))) :=
  mem_range_embDomain_prodMap_iff.2 fun y hy ↦ ⟨⟨⟨y.1, h y hy⟩, rfl⟩, y.2, rfl⟩

end Finsupp
