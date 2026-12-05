/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Decomposition
public import Mathlib.RingTheory.Finiteness.Basic
import TauCeti.Algebra.DirectSum.Internal

/-!
# Homogeneous generators of decomposed modules

Let `M` be a module over a semiring `B` with a decomposition `ℳ` of `M` into additive subobjects,
for instance submodules over some other semiring, or plain additive submonoids. No base semiring
is involved, and the first two results need no compatibility between the action of `B` and `ℳ`:

* the homogeneous elements span `M` over `B`
  (`TauCeti.GradedModule.span_setOf_exists_mem_piece_eq_top`);
* if `M` is finitely generated over `B`, it is spanned over `B` by finitely many homogeneous
  elements, recorded together with their degrees
  (`TauCeti.GradedModule.exists_finset_homogeneous_span`).

The last two results take a `ℤ`-indexed decomposition `ℳ` and a decomposition `ℬ` of `B` into
additive subobjects, compatible with the action in the sense that a scalar of degree `i` sends
`ℳ j` into `ℳ (j + i)` (for a degree map `e` on the index type of `ℬ`, into `ℳ (j + e i)`):

* for an `ℕ`-indexed `ℬ`, any `m ∈ ℳ d` in the `B`-span of homogeneous elements `G` is a sum over
  the elements of `G` of degree `≤ d` with coefficients of degree `(d - p.1).toNat`
  (`TauCeti.GradedModule.exists_eq_sum_filter_decompose_smul`);
* if `M` is finitely generated over `B` and every scalar of negative degree vanishes, then the
  pieces `ℳ d` vanish for all `d` below some integer `d₀`
  (`TauCeti.GradedModule.exists_forall_lt_forall_mem_piece_eq_zero`). This covers both an
  `ℕ`-indexed `ℬ`, with `e` the cast to `ℤ`, and a `ℤ`-indexed `ℬ` concentrated in nonnegative
  degrees, with `e` the identity.
-/

public section

open DirectSum

namespace TauCeti.GradedModule

/-- The homogeneous elements of a decomposition `ℳ` of `M` into additive subobjects span `M` over
any semiring acting on `M`. No compatibility between that action and the decomposition is
needed. -/
theorem span_setOf_exists_mem_piece_eq_top {M ι σ : Type*} (S : Type*) [Semiring S]
    [AddCommMonoid M] [Module S M] [DecidableEq ι] [SetLike σ M] [AddSubmonoidClass σ M]
    (ℳ : ι → σ) [Decomposition ℳ] : Submodule.span S {x : M | ∃ i, x ∈ ℳ i} = ⊤ := by
  classical
  refine top_unique fun x _ ↦ ?_
  rw [← sum_support_decompose ℳ x]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.subset_span ⟨i, (decompose ℳ x i).property⟩

/-- A module that is finitely generated over a semiring `B` and decomposed into additive
subobjects `ℳ` is spanned over `B` by finitely many homogeneous elements, recorded together with
their degrees. No compatibility between the action of `B` and the decomposition is needed. This is
the module analogue of Mathlib's `GradedAlgebra.exists_finset_adjoin_eq_top_and_homogeneous` and of
its semiring variant `TauCeti.GradedAlgebra.exists_finset_adjoin_eq_top_and_mem_grade_ne_zero`. -/
theorem exists_finset_homogeneous_span {B M ι σM : Type*} [DecidableEq ι] [Semiring B]
    [AddCommMonoid M] [Module B M] [Module.Finite B M] [SetLike σM M] [AddSubmonoidClass σM M]
    (ℳ : ι → σM) [Decomposition ℳ] :
    ∃ G : Finset (ι × M), (∀ p ∈ G, p.2 ∈ ℳ p.1) ∧
      Submodule.span B (Set.range fun p : G ↦ p.val.2) = ⊤ := by
  classical
  have hspan := span_setOf_exists_mem_piece_eq_top B ℳ
  obtain ⟨s, hs, hs_span⟩ :=
    (Submodule.fg_span_iff_fg_span_finset_subset _).mp (hspan ▸ Module.Finite.fg_top)
  choose deg hdeg using fun x : s ↦ hs x.property
  refine ⟨s.attach.image fun x ↦ (deg x, x.val), ?_, ?_⟩
  · simp only [Finset.mem_image, Finset.mem_attach, true_and]
    rintro _ ⟨x, rfl⟩
    exact hdeg x
  rw [← hspan, hs_span]
  congr 1
  ext
  simp

/-- Let `ℬ` be an `ℕ`-indexed decomposition of `B` and `ℳ` a `ℤ`-indexed decomposition of the
`B`-module `M`, both into additive subobjects, such that a scalar of degree `i` sends `ℳ j` into
`ℳ (j + i)`. Then any `m ∈ ℳ d` in the `B`-span of homogeneous elements `G` decomposes as a sum
over those elements of degree `≤ d` with coefficients of degree `(d - p.1).toNat`. -/
theorem exists_eq_sum_filter_decompose_smul {B M σB σM : Type*} [Semiring B] [SetLike σB B]
    [AddSubmonoidClass σB B] (ℬ : ℕ → σB) [Decomposition ℬ]
    [AddCommMonoid M] [Module B M] [SetLike σM M] [AddSubmonoidClass σM M] (ℳ : ℤ → σM)
    [Decomposition ℳ]
    (hgraded : ∀ (i : ℕ) (j : ℤ) (b : B), b ∈ ℬ i → ∀ m ∈ ℳ j, b • m ∈ ℳ (j + i))
    {G : Finset (ℤ × M)} (hGmem : ∀ p ∈ G, p.2 ∈ ℳ p.1)
    {d : ℤ} {m : M} (hm : m ∈ ℳ d)
    (hm_span : m ∈ Submodule.span B (Set.range fun p : G ↦ p.val.2)) :
    ∃ c : G → B, m = ∑ p ∈ Finset.univ.filter (fun p : G ↦ p.val.1 ≤ d),
      (decompose ℬ (c p) (d - p.val.1).toNat : B) • p.val.2 := by
  classical
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun B).mp hm_span
  refine ⟨c, ?_⟩
  conv_lhs => rw [← decompose_of_mem_same ℳ hm, coe_decompose_sum]
  -- Terms of degree above `d` contribute nothing to the degree-`d` component.
  refine (Finset.sum_subset (Finset.filter_subset _ _) fun p _ hp ↦ ?_).symm.trans
    (Finset.sum_congr rfl fun p hp ↦ ?_)
  · exact decompose_map_eq_zero_of_lt ℬ ℳ ((smulAddHom B M).flip p.val.2)
      (fun i b hb ↦ hgraded i _ b hb _ (hGmem p.val p.property)) (by simpa using hp) (c p)
  · exact decompose_map_of_le ℬ ℳ ((smulAddHom B M).flip p.val.2)
      (fun i b hb ↦ hgraded i _ b hb _ (hGmem p.val p.property)) (Finset.mem_filter.mp hp).2
      (c p)

/-- **Vanishing in sufficiently negative degrees.** Let `ℬ` be a decomposition of `B` into additive
subobjects, with a degree map `e` to `ℤ` under which every scalar of negative degree vanishes, and
let `ℳ` be a `ℤ`-indexed decomposition of the finitely generated `B`-module `M` into additive
subobjects such that a scalar in `ℬ i` sends `ℳ j` into `ℳ (j + e i)`. Then `ℳ d` vanishes for
all `d` below some integer `d₀`. -/
theorem exists_forall_lt_forall_mem_piece_eq_zero {ιB B M σB σM : Type*} [DecidableEq ιB]
    [Semiring B] [SetLike σB B] [AddSubmonoidClass σB B] (ℬ : ιB → σB) [Decomposition ℬ]
    [AddCommMonoid M] [Module B M] [Module.Finite B M] [SetLike σM M] [AddSubmonoidClass σM M]
    (ℳ : ℤ → σM) [Decomposition ℳ] (e : ιB → ℤ) (he : ∀ i, e i < 0 → ∀ b ∈ ℬ i, b = 0)
    (hgraded : ∀ (i : ιB) (j : ℤ) (b : B), b ∈ ℬ i → ∀ m ∈ ℳ j, b • m ∈ ℳ (j + e i)) :
    ∃ d₀ : ℤ, ∀ d < d₀, ∀ m ∈ ℳ d, m = 0 := by
  classical
  obtain ⟨G, hGmem, hGspan⟩ := exists_finset_homogeneous_span (B := B) ℳ
  obtain ⟨d₀, hd₀⟩ := (G.image Prod.fst).exists_ge
  refine ⟨d₀, fun d hd m hm ↦ ?_⟩
  have hm_span : m ∈ Submodule.span B (Set.range fun p : G ↦ p.val.2) :=
    hGspan ▸ Submodule.mem_top
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun B).mp hm_span
  rw [← decompose_of_mem_same ℳ hm, coe_decompose_sum]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  -- The degree-`d` component of `c p • p.2` only sees the components of `c p` of degree
  -- `d - p.1 < 0`, which vanish.
  refine (decompose_map_eq_sum ℬ ℳ ((smulAddHom B M).flip p.val.2) (fun i ↦ p.val.1 + e i)
    (fun i b hb ↦ hgraded i _ b hb _ (hGmem p.val p.property)) (c p) d).trans
    (Finset.sum_eq_zero fun i hi ↦ ?_)
  have hp := hd₀ _ (Finset.mem_image_of_mem Prod.fst p.property)
  have hi := (Finset.mem_filter.mp hi).2
  rw [he i (by omega) _ (decompose ℬ (c p) i).property, map_zero]

end TauCeti.GradedModule
