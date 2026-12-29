/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.NonUnitalSubring.Defs
public import TauCeti.LinearAlgebra.Basis.OfTriangular
import TauCeti.LinearAlgebra.Basis.CoordinateSubring
import TauCeti.LinearAlgebra.Basis.RangeSpan
import TauCeti.LinearAlgebra.Finsupp.LinearCombination
import TauCeti.LinearAlgebra.Span.Unitriangular

/-!
# Bases fixed by a unitriangular semilinear map

Let `σ` be an endomorphism of a ring `A`, let `β` be a `σ`-semilinear endomorphism of an `A`-module
`E`, and let `b` be a basis of `E` whose indices are ranked by a well-founded preorder. Suppose that
`β (β (b i)) = b i`, and that `β (b i) - b i` is a combination of the `b j` of smaller rank. Let `N`
be a non-unital subring of `A` such that every `s` with `σ s = -s` is `p - σ p` for some `p ∈ N`.

**Theorem.** For each `i` there is a vector `c i` fixed by `β` such that `c i - b i` is a
combination of the `b j` of smaller rank with coefficients in `N`. So the `c i` form a basis of `E`
(`Module.Basis.barInvariant`), and for every set `s` of indices that is closed under passing to
smaller rank, the `c i` and the `b i` with `i ∈ s` span the same submodule. If `σ` fixes no nonzero
element of `N`, then `c i` is the only vector fixed by `β` such that the coordinates of `c i - b i`
lie in `N`.

This is the lemma behind the Kazhdan–Lusztig basis of a Hecke algebra and the canonical bases of
quantum groups. There `A = ℤ[v, v⁻¹]`, `σ` is `v ↦ v⁻¹`, and `N` is `v⁻¹ ℤ[v⁻¹]`; the hypotheses on
`N` are `TauCeti.existsUnique_mem_negativePart_sub_invert_eq` and
`TauCeti.eq_zero_of_mem_negativePart_of_invert_eq` of
`TauCeti.Algebra.Polynomial.Laurent.NegativePart`.

The proof of existence is by induction on the rank of `i`. The vectors `c j` of smaller rank and the
other `b j` form a basis, and in it `β (b i) - b i` has coordinates `s j` with `σ (s j) = -s j`,
supported at smaller rank. If `s j = p j - σ (p j)` with `p j ∈ N`, then
`c i = b i + ∑ j, p j • c j`.

## Main definitions

* `Module.Basis.barInvariant`: the basis of the `c i`.

## Main results

* `Module.Basis.eq_zero_of_map_eq_self_of_forall_repr_mem`: uniqueness.
* `Module.Basis.eq_of_map_eq_self_of_sub_mem_smul`: uniqueness over two rings of coefficients, for a
  map that fixes the basis.
* `Module.Basis.exists_map_eq_self_of_sub_mem_span_image_apply_lt`: existence.
* `Module.Basis.map_barInvariant`, `Module.Basis.barInvariant_sub_mem_span`,
  `Module.Basis.repr_barInvariant_sub_mem`: the properties of the `c i`, and
  `Module.Basis.eq_barInvariant`: they characterize `c i` if `σ` fixes no nonzero element of `N`.
* `Module.Basis.span_barInvariant_image`: the spans of subfamilies.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  Lemma 24.2.1.
* D. Kazhdan and G. Lusztig, *Representations of Coxeter groups and Hecke algebras*,
  Invent. Math. 53 (1979), 165–184.
-/

public section

open Submodule

namespace Module.Basis

variable {ι A E α : Type*} [Ring A] [AddCommGroup E] [Module A E] [Preorder α]
  (b : Basis ι A E) (f : ι → α) {σ : A →+* A} {β : E →ₛₗ[σ] E} {N : NonUnitalSubring A}

/-- If `β` fixes the vectors of an independent family and negates a combination `d` of them, then
`d = x - β x` for a combination `x` of the same vectors with coefficients in `N`. -/
private theorem exists_linearCombination_sub_map_eq {c : ι → E} (hc : LinearIndependent A c)
    {l : ι →₀ A} (hl : ∀ j ∈ l.support, β (c j) = c j)
    (hd : β (Finsupp.linearCombination A c l) = -Finsupp.linearCombination A c l)
    (hN : ∀ s, σ s = -s → ∃ p ∈ N, p - σ p = s) :
    ∃ p : ι →₀ A, p.support ⊆ l.support ∧ (∀ j, p j ∈ N) ∧
      Finsupp.linearCombination A c p - β (Finsupp.linearCombination A c p) =
        Finsupp.linearCombination A c l := by
  classical
  -- `β` applies `σ` to the coefficients of a combination of the vectors that it fixes.
  have hβ {l' : ι →₀ A} (hl' : l'.support ⊆ l.support) : β (Finsupp.linearCombination A c l') =
      Finsupp.linearCombination A c (l'.mapRange σ (map_zero σ)) := by
    rw [Finsupp.apply_linearCombinationₛₗ]
    exact Finsupp.linearCombination_congr fun j hj ↦ hl j (hl' (Finsupp.support_mapRange hj))
  have hσl (j : ι) : σ (l j) = -l j := by
    have h : Finsupp.linearCombination A c (l.mapRange σ (map_zero σ)) =
        Finsupp.linearCombination A c (-l) := by
      rw [← hβ subset_rfl, hd, map_neg]
    simpa using DFunLike.congr_fun (hc h) j
  obtain ⟨g, hg0, hg⟩ : ∃ g : A → A, g 0 = 0 ∧ ∀ s, σ s = -s → g s ∈ N ∧ g s - σ (g s) = s := by
    choose! g hgN hg using hN
    refine ⟨fun s ↦ if s = 0 then 0 else g s, by simp, fun s hs ↦ ?_⟩
    by_cases h : s = 0
    · simp [h]
    · simpa [h] using ⟨hgN s hs, hg s hs⟩
  refine ⟨l.mapRange g hg0, Finsupp.support_mapRange, fun j ↦ by simpa using (hg _ (hσl j)).1, ?_⟩
  rw [hβ Finsupp.support_mapRange, ← map_sub]
  congr 1
  ext j
  simpa using (hg _ (hσl j)).2

/-- **Uniqueness.** Let `β` be unitriangular in the basis `b`. If `σ` fixes no nonzero element of
`N`, then a vector fixed by `β` whose coordinates lie in `N` is zero. -/
theorem eq_zero_of_map_eq_self_of_forall_repr_mem
    (hb : ∀ i, β (b i) - b i ∈ span A (b '' {j | f j < f i})) {N : Set A}
    (hN : ∀ p ∈ N, σ p = p → p = 0) {x : E} (hx : β x = x) (hxN : ∀ i, b.repr x i ∈ N) :
    x = 0 := by
  classical
  by_contra hne
  have hsupp : (b.repr x).support.Nonempty := by
    rwa [Finsupp.support_nonempty_iff, ne_eq, LinearEquiv.map_eq_zero_iff]
  -- A nonzero coordinate of maximal rank is fixed by `σ`.
  obtain ⟨m, hm, hmax⟩ := (b.repr x).support.exists_maximalFor f hsupp
  refine Finsupp.mem_support_iff.1 hm (hN _ (hxN m) ?_)
  have hrepr (j : ι) (hj : ¬ f m < f j) : b.repr (β (b j)) m = Finsupp.single j 1 m := by
    simpa using b.repr_apply_of_sub_smul_mem_span_image_apply_lt f (c := 1) hj (by simpa using hb j)
  have h : b.repr (β x) m = σ (b.repr x m) := by
    conv_lhs => rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum,
      map_sum, map_sum, sum_apply]
    rw [Finset.sum_eq_single_of_mem m hm]
    · simp [map_smulₛₗ, hrepr m (lt_irrefl _)]
    · intro j hj hjm
      simp [map_smulₛₗ, hrepr j fun hlt ↦ hlt.not_ge (hmax hj hlt.le),
        Finsupp.single_eq_of_ne hjm.symm]
  rw [← h, hx]

/-- **Uniqueness over two rings of coefficients.** Let `K` be an algebra over the rings `R` and `O`,
and let `N` be an ideal of `O` such that `0` is the only element of `K` that is fixed by `σ` and
lies both in the image of `R` and in the image of `N`. Let the `σ`-semilinear map `β` fix the
vectors of the `K`-basis `b`. If a vector `x` of the `R`-span of `b` is fixed by `β` and congruent
to `b i` modulo `N` times the `O`-span of `b`, then `x = b i`. -/
theorem eq_of_map_eq_self_of_sub_mem_smul {ι K E R O : Type*} [Ring K] [AddCommGroup E] [Module K E]
    [CommRing R] [Algebra R K] [Module R E] [IsScalarTower R K E] [CommSemiring O] [Algebra O K]
    [Module O E] [IsScalarTower O K E] {σ : K →+* K} {β : E →ₛₗ[σ] E} (b : Basis ι K E)
    (hb : ∀ i, β (b i) = b i) {N : Ideal O}
    (hN : ∀ r : R, ∀ p ∈ N, algebraMap R K r = algebraMap O K p →
      σ (algebraMap R K r) = algebraMap R K r → algebraMap R K r = 0)
    {x : E} {i : ι} (hx : x ∈ span R (Set.range b)) (hβ : β x = x)
    (hxi : x - b i ∈ N • span O (Set.range b)) : x = b i := by
  -- All indices get the same rank: `β` is unitriangular since it fixes the basis.
  refine sub_eq_zero.mp <| b.eq_zero_of_map_eq_self_of_forall_repr_mem (fun _ ↦ 0) (β := β)
    (N := {c | (∃ r : R, algebraMap R K r = c) ∧ ∃ p ∈ N, algebraMap O K p = c})
    (fun j ↦ by simp [hb]) ?_ (by rw [map_sub, hβ, hb]) fun l ↦
      ⟨(b.mem_span_range_iff_forall_repr_mem _).mp (sub_mem hx (subset_span ⟨i, rfl⟩)) l, ?_⟩
  · rintro _ ⟨⟨r, rfl⟩, p, hp, hpr⟩
    exact hN r p hp hpr.symm
  · obtain ⟨a, ha, hax⟩ := (mem_ideal_smul_span_iff_exists_sum N b _).mp hxi
    have h := b.repr_linearCombination (a.mapRange (algebraMap O K) (map_zero _))
    rw [Finsupp.linearCombination_mapRange_algebraMap, Finsupp.linearCombination_apply, hax] at h
    exact ⟨a l, ha l, by rw [h, Finsupp.mapRange_apply]⟩

/-- **Existence.** Let `β` be unitriangular in the basis `b`, with `β (β (b i)) = b i`, and suppose
that every `s` with `σ s = -s` is `p - σ p` for some `p ∈ N`. Then for each `i` there is a vector
fixed by `β` that differs from `b i` by a combination of the `b j` of smaller rank, with
coefficients in `N`. -/
theorem exists_map_eq_self_of_sub_mem_span_image_apply_lt [WellFoundedLT α]
    (hb : ∀ i, β (b i) - b i ∈ span A (b '' {j | f j < f i})) (hβ : ∀ i, β (β (b i)) = b i)
    (hN : ∀ s, σ s = -s → ∃ p ∈ N, p - σ p = s) (i : ι) :
    ∃ c, β c = c ∧ c - b i ∈ span A (b '' {j | f j < f i}) ∧ ∀ j, b.repr (c - b i) j ∈ N := by
  classical
  induction i using (InvImage.wf f (wellFounded_lt (α := α))).induction with
  | _ i ih =>
  replace ih : ∀ j, f j < f i → _ := ih
  choose! c₀ hc₀β hc₀b hc₀N using ih
  -- The vectors already constructed, completed by the `b j`, form a basis `B`.
  let c (j : ι) : E := if f j < f i then c₀ j else b j
  have hc (j : ι) : c j - b j ∈ span A (b '' {k | f k < f j}) := by
    by_cases hj : f j < f i
    · simpa [c, hj] using hc₀b j hj
    · simp [c, hj]
  have hcN (j k : ι) : b.repr (c j - b j) k ∈ N := by
    by_cases hj : f j < f i
    · simpa [c, hj] using hc₀N j hj k
    · simp [c, hj]
  have hcβ (j : ι) (hj : f j < f i) : β (c j) = c j := by simpa [c, hj] using hc₀β j hj
  let B : Basis ι A E := b.ofTriangular f (v := c) (u := 1) (fun _ ↦ isUnit_one)
    (by simpa using hc)
  have hB : ⇑B = c := b.coe_ofTriangular f _ _
  have hspan : span A (c '' {j | f j < f i}) = span A (b '' {j | f j < f i}) :=
    TauCeti.Submodule.span_image_eq_span_image_of_sub_mem_span_image_apply_lt f (fun j _ ↦ hc j)
      fun j hj k hk ↦ lt_trans hk hj
  -- The defect `β (b i) - b i` has coordinates `l` in `B`, supported below `i`, with `σ l = -l`.
  have hdl : Finsupp.linearCombination A c (B.repr (β (b i) - b i)) = β (b i) - b i := by
    rw [← hB]
    exact B.linearCombination_repr _
  have hlS (j : ι) (hj : j ∈ (B.repr (β (b i) - b i)).support) : f j < f i :=
    B.mem_span_image.1 (by rw [hB, hspan]; exact hb i) hj
  -- Split the coordinates as `p - σ p` with `p ∈ N`.
  obtain ⟨p, hpl, hpN, hxβ⟩ := exists_linearCombination_sub_map_eq (hB ▸ B.linearIndependent)
    (fun j hj ↦ hcβ j (hlS j hj)) (by rw [hdl, map_sub, hβ, neg_sub]) hN
  set x := Finsupp.linearCombination A c p
  rw [hdl] at hxβ
  refine ⟨b i + x, ?_, ?_, fun k ↦ ?_⟩
  · rw [map_add, ← sub_eq_zero]
    calc β (b i) + β x - (b i + x) = β (b i) - b i - (x - β x) := by abel
      _ = 0 := by rw [hxβ, sub_self]
  · rw [add_sub_cancel_left, ← hspan, Finsupp.mem_span_image_iff_linearCombination]
    exact ⟨p, fun j hj ↦ hlS j (hpl hj), rfl⟩
  · rw [add_sub_cancel_left]
    exact b.repr_linearCombination_mem hcN hpN k

section BarInvariant

variable [WellFoundedLT α] (hb : ∀ i, β (b i) - b i ∈ span A (b '' {j | f j < f i}))
  (hβ : ∀ i, β (β (b i)) = b i) (hN : ∀ s, σ s = -s → ∃ p ∈ N, p - σ p = s)

/-- The basis of vectors `c i` fixed by `β`, such that the coordinates of `c i - b i` lie in `N`,
for a unitriangular semilinear map `β` whose square fixes each `b i`. It is assumed that every `s`
with `σ s = -s` is `p - σ p` for some `p ∈ N`; the basis depends on choices of `p`, unless `σ` fixes
no nonzero element of `N` (`Module.Basis.eq_barInvariant`). -/
noncomputable def barInvariant : Basis ι A E :=
  b.ofTriangular f (u := 1)
    (v := fun i ↦ (b.exists_map_eq_self_of_sub_mem_span_image_apply_lt f hb hβ hN i).choose)
    (fun _ ↦ isUnit_one) fun i ↦ by
    simpa using (b.exists_map_eq_self_of_sub_mem_span_image_apply_lt f hb hβ hN i).choose_spec.2.1

private theorem barInvariant_spec (i : ι) :
    β (b.barInvariant f hb hβ hN i) = b.barInvariant f hb hβ hN i ∧
      b.barInvariant f hb hβ hN i - b i ∈ span A (b '' {j | f j < f i}) ∧
      ∀ j, b.repr (b.barInvariant f hb hβ hN i - b i) j ∈ N := by
  rw [barInvariant, ofTriangular_apply]
  exact (b.exists_map_eq_self_of_sub_mem_span_image_apply_lt f hb hβ hN i).choose_spec

/-- The vectors of `b.barInvariant` are fixed by `β`. -/
@[simp]
theorem map_barInvariant (i : ι) :
    β (b.barInvariant f hb hβ hN i) = b.barInvariant f hb hβ hN i :=
  (b.barInvariant_spec f hb hβ hN i).1

/-- `b.barInvariant` is unitriangular in `b`. -/
theorem barInvariant_sub_mem_span (i : ι) :
    b.barInvariant f hb hβ hN i - b i ∈ span A (b '' {j | f j < f i}) :=
  (b.barInvariant_spec f hb hβ hN i).2.1

/-- The coordinates of `b.barInvariant i - b i` in the basis `b` lie in `N`. -/
theorem repr_barInvariant_sub_mem (i j : ι) :
    b.repr (b.barInvariant f hb hβ hN i - b i) j ∈ N :=
  (b.barInvariant_spec f hb hβ hN i).2.2 j

/-- If `σ` fixes no nonzero element of `N`, then a vector `x` fixed by `β` such that the coordinates
of `x - b i` lie in `N` is `b.barInvariant i`. -/
theorem eq_barInvariant (hN₀ : ∀ p ∈ N, σ p = p → p = 0) {x : E} {i : ι} (hx : β x = x)
    (hxN : ∀ j, b.repr (x - b i) j ∈ N) :
    x = b.barInvariant f hb hβ hN i := by
  refine sub_eq_zero.1 (b.eq_zero_of_map_eq_self_of_forall_repr_mem f hb (N := (N : Set A)) hN₀
    (by rw [map_sub, hx, map_barInvariant]) fun j ↦ ?_)
  rw [← sub_sub_sub_cancel_right x _ (b i), map_sub, sub_apply]
  exact sub_mem (hxN j) (b.repr_barInvariant_sub_mem f hb hβ hN i j)

/-- If a set of indices is closed under passing to smaller rank, then the corresponding
vectors of `b.barInvariant` and of `b` span the same submodule. -/
theorem span_barInvariant_image {s : Set ι} (hs : ∀ i ∈ s, ∀ j, f j < f i → j ∈ s) :
    span A (b.barInvariant f hb hβ hN '' s) = span A (b '' s) :=
  TauCeti.Submodule.span_image_eq_span_image_of_sub_mem_span_image_apply_lt f
    (fun i _ ↦ b.barInvariant_sub_mem_span f hb hβ hN i) hs

end BarInvariant

end Module.Basis
