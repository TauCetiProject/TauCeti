/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Triangular families span

Let `R` be an algebra over a field `K`, let `M` be an `R`-module, and let `e` be a finite family
spanning `M` over `R`, each index `i` placed at a level `f i` of a preorder. A family `v` with the
same indices is *triangular* with respect to `e` when each `v i` is a `K`-linear combination of the
`e j` at the level of `i`, up to an `R`-linear combination of the `e j` at strictly higher levels.
This file shows that a triangular family spans `M` over `R` as soon as no `v i` lies in the
`R`-span of the other `v j` at the level of `i` or above.

The proof descends level by level. At a given level, the `K`-parts of the `v i` are linearly
independent over `K`, since a relation among them would put one `v i` in the span of the others.
There are as many of them as there are `e j` at that level, so they span the same `K`-subspace, and
the `e j` at that level lie in the span of the `v k` at that level or above.

## Main results

* `Submodule.span_range_eq_top_of_triangular`: a triangular family spans.
* `Submodule.mem_span_image_of_triangular`: its level-by-level form, which needs no spanning
  hypothesis on `e`.
* `Submodule.mem_of_smul_eq_sum_smul`: the solutions of a triangular linear system whose diagonal
  gaps are units lie in a given submodule, by induction along the triangularity order. Here the
  scalars form any ring, and the order is any strict order on the indices.
-/

public section

namespace Submodule

variable {ι α K R M : Type*} [Finite ι] [Preorder α] [Field K] [Semiring R] [Algebra K R]
  [AddCommGroup M] [Module R M] [Module K M] [IsScalarTower K R M] {e v : ι → M} {f : ι → α}

/-- At a single level `a`, the `K`-parts `x i` of the `v i` are linearly independent over `K`, as
soon as the remainders `v i - x i` lie in the `R`-span of the `v k` strictly above `a` and no `v i`
lies in the `R`-span of the other `v j` at its level or above. -/
private theorem linearIndependent_of_sub_mem_span {a : α} {x : ι → M}
    (hx : ∀ i, f i = a → v i - x i ∈ span R (v '' {k | a < f k}))
    (hv' : ∀ i, v i ∉ span R (v '' {j | j ≠ i ∧ f i ≤ f j})) :
    LinearIndependent K fun i : {i // f i = a} ↦ x i := by
  classical
  have := Fintype.ofFinite {i // f i = a}
  refine Fintype.linearIndependent_iff.mpr fun d hd ↦ ?_
  by_contra! h
  obtain ⟨i₀, hi₀⟩ := h
  refine hv' i₀ ?_
  set S := span R (v '' {k | k ≠ (i₀ : ι) ∧ f i₀ ≤ f k})
  -- A relation among the `x i` puts `∑ i, d i • v i` in the span of the `v k` above `a`.
  have hsum : ∑ i, d i • v i ∈ S := by
    have : ∑ i, d i • v i = ∑ i : {i // f i = a}, d i • (v i - x i) := by
      simp only [smul_sub, Finset.sum_sub_distrib, hd, sub_zero]
    rw [this]
    refine sum_mem fun i _ ↦ smul_of_tower_mem _ _ <|
      span_mono (Set.image_mono fun k hk ↦ ?_) (hx i i.property)
    exact ⟨fun h ↦ hk.ne' (by rw [h]; exact i₀.property), by rw [i₀.property]; exact hk.le⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at hsum
  have hrest : ∑ i ∈ Finset.univ.erase i₀, d i • v i ∈ S :=
    sum_mem fun i hi ↦ smul_of_tower_mem _ _ <| subset_span
      ⟨i, ⟨fun h ↦ Finset.ne_of_mem_erase hi (Subtype.ext h),
        (i₀.property.trans i.property.symm).le⟩, rfl⟩
  have h1 : d i₀ • v i₀ ∈ S := by simpa using (S.restrictScalars K).sub_mem hsum hrest
  simpa [smul_smul, inv_mul_cancel₀ hi₀] using smul_of_tower_mem S (d i₀)⁻¹ h1

/-- **A triangular family spans level by level.** Let the indices of the families `e` and `v` be
placed at levels `f i` of a preorder. Let each `v i` be a `K`-linear combination of the `e j` with
`f j = f i`, up to an `R`-linear combination of the `e j` with `f i < f j`, and let no `v i` lie in
the `R`-span of the `v j` with `j ≠ i` and `f i ≤ f j`. Then each `e j` lies in the `R`-span of the
`v k` with `f j ≤ f k`. -/
theorem mem_span_image_of_triangular
    (hv : ∀ i, ∃ x ∈ span K (e '' {j | f j = f i}), v i - x ∈ span R (e '' {j | f i < f j}))
    (hv' : ∀ i, v i ∉ span R (v '' {j | j ≠ i ∧ f i ≤ f j})) (j : ι) :
    e j ∈ span R (v '' {k | f j ≤ f k}) := by
  have : IsTrans ι fun a b ↦ f b < f a := ⟨fun _ _ _ hab hbc ↦ hbc.trans hab⟩
  have : Std.Irrefl fun a b : ι ↦ f b < f a := ⟨fun _ ↦ lt_irrefl _⟩
  induction j using (Finite.wellFounded_of_trans_of_irrefl fun a b : ι ↦ f b < f a).induction with
  | _ j ih
  choose x hxK hxR using hv
  -- The remainders `v i - x i` at the level of `j` lie in the span of the `v k` strictly above.
  have hxV (i : ι) (hi : f i = f j) : v i - x i ∈ span R (v '' {k | f j < f k}) := by
    refine span_le.mpr ?_ (by simpa only [hi] using hxR i)
    rintro _ ⟨k, hk, rfl⟩
    exact span_mono (Set.image_mono fun k' hk' ↦ lt_of_lt_of_le hk hk') (ih k hk)
  -- So the `x i` at that level are linearly independent, and span the same `K`-subspace as the
  -- `e i` there, which contains `e j`.
  have := Fintype.ofFinite {i // f i = f j}
  have : FiniteDimensional K (span K (Set.range fun i : {i // f i = f j} ↦ e i)) :=
    FiniteDimensional.span_of_finite K (Set.finite_range _)
  have hX : span K (Set.range fun i : {i // f i = f j} ↦ x i) =
      span K (Set.range fun i : {i // f i = f j} ↦ e i) := by
    refine eq_of_le_of_finrank_le (span_le.mpr ?_) ?_
    · rintro _ ⟨i, rfl⟩
      have := hxK i
      rwa [i.property, Set.image_eq_range] at this
    · rw [finrank_span_eq_card (linearIndependent_of_sub_mem_span (K := K) hxV hv')]
      exact finrank_range_le_card _
  have hej : e j ∈ span K (Set.range fun i : {i // f i = f j} ↦ x i) := by
    rw [hX]
    exact subset_span ⟨⟨j, rfl⟩, rfl⟩
  -- Each `x i` there lies in the span of the `v k` at the level of `j` or above.
  refine (span_le (p := (span R (v '' {k | f j ≤ f k})).restrictScalars K)).mpr ?_ hej
  rintro _ ⟨i, rfl⟩
  simp only [SetLike.mem_coe]
  rw [← sub_sub_cancel (v i) (x i)]
  exact sub_mem (subset_span ⟨i, i.property.ge, rfl⟩)
    (span_mono (Set.image_mono (s := {k | f j < f k}) fun _ hk ↦ le_of_lt hk) (hxV i i.property))

/-- **A triangular family spans.** Let `e` be a finite family spanning `M` over a `K`-algebra `R`,
its indices placed at levels `f i` of a preorder. Let each `v i` be a `K`-linear combination of the
`e j` with `f j = f i`, up to an `R`-linear combination of the `e j` with `f i < f j`. If no `v i`
lies in the `R`-span of the `v j` with `j ≠ i` and `f i ≤ f j`, then `v` spans `M` over `R`. -/
theorem span_range_eq_top_of_triangular (he : span R (Set.range e) = ⊤)
    (hv : ∀ i, ∃ x ∈ span K (e '' {j | f j = f i}), v i - x ∈ span R (e '' {j | f i < f j}))
    (hv' : ∀ i, v i ∉ span R (v '' {j | j ≠ i ∧ f i ≤ f j})) :
    span R (Set.range v) = ⊤ :=
  eq_top_iff.mpr <| he.ge.trans <| span_le.mpr <| Set.range_subset_iff.mpr fun j ↦
    span_mono (Set.image_subset_range _ _) (mem_span_image_of_triangular hv hv' j)

/-- **Solutions of a triangular linear system lie in a submodule.** Let `S` be a submodule of a
module over a ring, `r` a strict order on a finite index type, and `c` a family of vectors. Suppose
that for every index `i` with `c i ∉ S`, the equation `e • c i = ∑ j, a i j • c j` holds, the
diagonal gap `e - a i i` is a unit, and `a i j = 0` for `j ≠ i` unless `r j i`. Then every `c i`
lies in `S`. For instance, `S` may be the image of a ring `A` in an `A`-algebra. -/
theorem mem_of_smul_eq_sum_smul {A V T : Type*} [Ring A] [AddCommGroup V] [Module A V] [Fintype T]
    {r : T → T → Prop} [IsTrans T r] [Std.Irrefl r] {S : Submodule A V} {c : T → V} {e : A}
    {a : T → T → A} (h : ∀ i, c i ∉ S → e • c i = ∑ j, a i j • c j)
    (hu : ∀ i, c i ∉ S → IsUnit (e - a i i))
    (ha : ∀ i j, c i ∉ S → j ≠ i → a i j ≠ 0 → r j i) (i : T) : c i ∈ S := by
  classical
  induction i using (Finite.wellFounded_of_trans_of_irrefl r).induction with
  | _ i ih
  by_contra hi
  refine hi ((S.smul_mem_iff_of_isUnit (hu i hi)).1 ?_)
  rw [sub_smul, h i hi, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), add_sub_cancel_left]
  refine sum_mem fun j hj ↦ ?_
  by_cases haj : a i j = 0
  · simp [haj]
  · exact S.smul_mem _ (ih j (ha i j hi (Finset.ne_of_mem_erase hj) haj))

end Submodule
