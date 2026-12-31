/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Basis.BarInvariant
public import TauCeti.LinearAlgebra.BilinearForm.AlmostOrthonormal
import TauCeti.LinearAlgebra.Finsupp.LinearCombination
import TauCeti.LinearAlgebra.LinearMap.FixedPoints

/-!
# Almost orthonormal bases fixed by a semilinear map

Let `A` be a commutative ring with a map to a ring `K` with a valuation `v`, and let `j : E → V` be
an `A`-linear map from an `A`-module to a `K`-module with a bilinear form `B`. Let `β` be a
`σ`-semilinear endomorphism of `E`, for an endomorphism `σ` of `A`. We consider bases `b` of `E`
over `A` whose images in `V` are almost orthonormal: `B (j (b i)) (j (b k))` is congruent to `1` for
`i = k` and to `0` for `i ≠ k`, modulo elements of value less than `1`.

**Invariant bases.** Let `b` be such a basis, and assume the hypotheses of
`Module.Basis.barInvariant`: the indices are ranked by a well-founded preorder, `β (b i) - b i` is
a combination of the `b k` of smaller rank, `β (β (b i)) = b i`, and `N` is a non-unital subring of
`A` such that every `s` with `σ s = -s` is `p - σ p` for some `p` in `N`. If moreover the elements
of `N` have value less than `1` in `K`, then the basis `b.barInvariant` of vectors fixed by `β` is
almost orthonormal too.

**Uniqueness up to signs.** Let `K` be a field, let the residue field of `v` be formally real, let
`j` be injective, and suppose that every `a` in `A` with `σ a = a` and `v a ≤ 1` has an integer as
image in `K`. If `b` is an almost orthonormal basis fixed by `β`, then every `x` in `E` with
`β x = x` and `B (j x) (j x)` congruent to `1` is `b i` or `-b i` for some `i`. So the span of a
family of such vectors is spanned by a part of `b`.

For Lusztig's canonical bases of quantum groups, `A = ℤ[q, q⁻¹]`, `σ` is `q ↦ q⁻¹`, `K = ℚ(q)`, and
`v` is the valuation at `q = ∞`.

## Main results

* `Module.Basis.valuation_apply_barInvariant_sub_lt_one`: the basis `b.barInvariant` is almost
  orthonormal, under the hypotheses above.
* `LinearIndependent.exists_map_eq_self_and_valuation_apply_sub_lt_one`: the same for a linearly
  independent family, in place of a basis.
* `Module.Basis.exists_eq_or_eq_neg_of_map_eq_self`: uniqueness up to signs.
* `Module.Basis.span_image_eq_span_range_of_map_eq_self`: the span of a family of vectors `x` as
  above is spanned by the vectors of `b` that it contains.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  Sections 14.2 and 24.2.
-/

public section

open Submodule

namespace Module.Basis

variable {ι A E Γ₀ : Type*} [CommRing A] [AddCommGroup E] [Module A E]
  (b : Basis ι A E) {σ : A →+* A} {β : E →ₛₗ[σ] E}

/-- **The basis fixed by `β` is almost orthonormal.** Let `b` be a basis of `E` over `A` whose image
under `j : E → V` is almost orthonormal for the bilinear form `B` on the `K`-module `V`. If the
coefficients in `N`, which are allowed in the construction of `b.barInvariant`, have value less than
`1` in `K`, then the image of `b.barInvariant` is almost orthonormal. -/
theorem valuation_apply_barInvariant_sub_lt_one {K V : Type*} [CommRing K] [Algebra A K]
    [LinearOrderedCommMonoidWithZero Γ₀] {v : Valuation K Γ₀} [AddCommMonoid V] [Module A V]
    [Module K V] [IsScalarTower A K V] {B : LinearMap.BilinForm K V} (j : E →ₗ[A] V)
    [DecidableEq ι] {α : Type*} [Preorder α] [WellFoundedLT α] (f : ι → α) {N : NonUnitalSubring A}
    (hb : ∀ i, β (b i) - b i ∈ span A (b '' {k | f k < f i})) (hβ : ∀ i, β (β (b i)) = b i)
    (hN : ∀ s, σ s = -s → ∃ p ∈ N, p - σ p = s) (hNv : ∀ p ∈ N, v (algebraMap A K p) < 1)
    (hB : ∀ i k, v (B (j (b i)) (j (b k)) - if i = k then 1 else 0) < 1) (i k : ι) :
    v (B (j (b.barInvariant f hb hβ hN i)) (j (b.barInvariant f hb hβ hN k)) -
      if i = k then 1 else 0) < 1 := by
  refine LinearMap.BilinForm.valuation_apply_sub_lt_one_of_eq_add_linearCombination
    (b := j ∘ b) (c := fun i ↦ j (b.barInvariant f hb hβ hN i)) hB Function.injective_id
    (l := fun i ↦ (b.repr (b.barInvariant f hb hβ hN i - b i)).mapRange (algebraMap A K)
      (map_zero _)) (fun i k ↦ ?_) (fun i ↦ ?_) i k
  · rw [Finsupp.mapRange_apply]
    exact hNv _ (b.repr_barInvariant_sub_mem f hb hβ hN i k)
  · rw [Finsupp.linearCombination_mapRange_algebraMap, ← Finsupp.apply_linearCombination,
      b.linearCombination_repr, id, Function.comp_apply, ← map_add, add_sub_cancel]

/-- Let `b` be a linearly independent family whose image under `j : E → V` is almost orthonormal,
and suppose that `β` is unitriangular in `b`. Under the hypotheses on `N` of
`Module.Basis.valuation_apply_barInvariant_sub_lt_one`, the span of `b` is also the span of a family
of vectors fixed by `β` whose image is almost orthonormal. -/
theorem _root_.LinearIndependent.exists_map_eq_self_and_valuation_apply_sub_lt_one {b : ι → E}
    (hli : LinearIndependent A b) {K V : Type*} [CommRing K] [Algebra A K]
    [LinearOrderedCommMonoidWithZero Γ₀] {v : Valuation K Γ₀} [AddCommMonoid V] [Module A V]
    [Module K V] [IsScalarTower A K V] {B : LinearMap.BilinForm K V} (j : E →ₗ[A] V)
    [DecidableEq ι] {α : Type*} [Preorder α] [WellFoundedLT α] (f : ι → α) {N : NonUnitalSubring A}
    (hb : ∀ i, β (b i) - b i ∈ span A (b '' {k | f k < f i})) (hβ : ∀ i, β (β (b i)) = b i)
    (hN : ∀ s, σ s = -s → ∃ p ∈ N, p - σ p = s) (hNv : ∀ p ∈ N, v (algebraMap A K p) < 1)
    (hB : ∀ i k, v (B (j (b i)) (j (b k)) - if i = k then 1 else 0) < 1) :
    ∃ c : ι → E, span A (Set.range c) = span A (Set.range b) ∧ (∀ i, β (c i) = c i) ∧
      ∀ i k, v (B (j (c i)) (j (c k)) - if i = k then 1 else 0) < 1 := by
  -- Apply the construction to the restriction of `β` to the span of `b`.
  let F := span A (Set.range b)
  let b' : Basis ι A F := .span hli
  have hb' (i : ι) : (b' i : E) = b i := congrArg Subtype.val (Basis.span_apply hli i)
  have hF : F ≤ F.comap β := span_le.2 <| by
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, mem_comap, ← sub_add_cancel (β (b i)) (b i)]
    exact add_mem (span_mono (Set.image_subset_range _ _) (hb i)) (subset_span ⟨i, rfl⟩)
  let β' : F →ₛₗ[σ] F := β.restrict hF
  have hβ' (x : F) : (β' x : E) = β x := LinearMap.coe_restrict_apply ..
  have hsub (i : ι) : β' (b' i) - b' i ∈ span A (b' '' {k | f k < f i}) := by
    rw [← apply_mem_span_image_iff_mem_span (f := F.subtype) Subtype.val_injective,
      ← Set.image_comp]
    simpa only [Function.comp_def, subtype_apply, AddSubgroupClass.coe_sub, hβ', hb'] using hb i
  have hinv (i : ι) : β' (β' (b' i)) = b' i := Subtype.ext <| by rw [hβ', hβ', hb', hβ]
  let c := b'.barInvariant f hsub hinv hN
  refine ⟨fun i ↦ c i, ?_, fun i ↦ ?_, b'.valuation_apply_barInvariant_sub_lt_one
    (j ∘ₗ F.subtype) f hsub hinv hN hNv fun i k ↦ ?_⟩
  · have h := congrArg (Submodule.map F.subtype) c.span_eq
    rwa [map_span, ← Set.range_comp, Submodule.map_subtype_top] at h
  · rw [← hβ', b'.map_barInvariant f hsub hinv hN i]
  · simpa only [LinearMap.comp_apply, subtype_apply, hb'] using hB i k

variable {K V : Type*} [Field K] [Algebra A K] [LinearOrderedCommGroupWithZero Γ₀]
  {v : Valuation K Γ₀} [IsFormallyReal (IsLocalRing.ResidueField v.valuationSubring)]
  [AddCommGroup V] [Module A V] [Module K V] [IsScalarTower A K V] {B : LinearMap.BilinForm K V}
  {j : E →ₗ[A] V} [DecidableEq ι]

/-- **Uniqueness up to signs.** Let the residue field of `v` be formally real, let `j` be injective,
and suppose that every `a` in `A` with `σ a = a` and `v a ≤ 1` has an integer as image in `K`. Let
`b` be a basis of vectors fixed by `β`, with almost orthonormal image under `j`. If `x` is fixed by
`β` and `B (j x) (j x)` is congruent to `1`, then `x` is `b i` or `-b i` for some `i`. -/
theorem exists_eq_or_eq_neg_of_map_eq_self (hj : Function.Injective j)
    (hσ : ∀ a, σ a = a → v (algebraMap A K a) ≤ 1 → ∃ n : ℤ, algebraMap A K a = n)
    (hb : ∀ i, β (b i) = b i)
    (hB : ∀ i k, v (B (j (b i)) (j (b k)) - if i = k then 1 else 0) < 1) {x : E} (hx : β x = x)
    (hxx : v (B (j x) (j x) - 1) < 1) : ∃ i, x = b i ∨ x = -b i := by
  -- The coordinates of `x` are fixed by `σ`.
  have hrepr := (b.isFixedPt_iff_forall_repr (F := β) hb).mp hx
  -- They are the coefficients of `j x` in the almost orthonormal family.
  have hjx : Finsupp.linearCombination K (j ∘ b)
      ((b.repr x).mapRange (algebraMap A K) (map_zero _)) = j x := by
    rw [Finsupp.linearCombination_mapRange_algebraMap, ← Finsupp.apply_linearCombination,
      b.linearCombination_repr]
  rw [← hjx] at hxx
  obtain ⟨i, hi⟩ :=
    LinearMap.BilinForm.exists_eq_or_eq_neg_of_valuation_apply_self_sub_one_lt_one (b := j ∘ b) hB
      (fun i hi ↦ by
        rw [Finsupp.mapRange_apply] at hi ⊢
        exact hσ _ (hrepr i) hi) hxx
  rw [hjx, Function.comp_apply, ← map_neg] at hi
  exact ⟨i, hi.imp (hj ·) (hj ·)⟩

/-- Let the residue field of `v` be formally real, let `j` be injective, and suppose that every `a`
in `A` with `σ a = a` and `v a ≤ 1` has an integer as image in `K`. Let `b` be a basis of vectors
fixed by `β`, with almost orthonormal image under `j`. If the vectors `c k` are fixed by `β` and the
`B (j (c k)) (j (c k))` are congruent to `1`, then the span of the `c k` is spanned by the vectors
of `b` that it contains. -/
theorem span_image_eq_span_range_of_map_eq_self (hj : Function.Injective j)
    (hσ : ∀ a, σ a = a → v (algebraMap A K a) ≤ 1 → ∃ n : ℤ, algebraMap A K a = n)
    (hb : ∀ i, β (b i) = b i)
    (hB : ∀ i k, v (B (j (b i)) (j (b k)) - if i = k then 1 else 0) < 1) {κ : Type*} {c : κ → E}
    (hc : ∀ k, β (c k) = c k) (hcc : ∀ k, v (B (j (c k)) (j (c k)) - 1) < 1) :
    span A (b '' {i | b i ∈ span A (Set.range c)}) = span A (Set.range c) := by
  refine le_antisymm (span_le.2 (Set.image_subset_iff.2 fun i hi ↦ hi)) (span_le.2 ?_)
  rintro _ ⟨k, rfl⟩
  have hk : c k ∈ span A (Set.range c) := subset_span ⟨k, rfl⟩
  obtain ⟨i, hi | hi⟩ := b.exists_eq_or_eq_neg_of_map_eq_self hj hσ hb hB (hc k) (hcc k)
  · rw [hi] at hk ⊢
    exact subset_span ⟨i, hk, rfl⟩
  · rw [hi, neg_mem_iff] at hk
    rw [hi]
    exact neg_mem (subset_span ⟨i, hk, rfl⟩)

end Module.Basis
