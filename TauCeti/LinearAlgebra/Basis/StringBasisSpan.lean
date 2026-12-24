/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Valuation.Basic
public import TauCeti.LinearAlgebra.Basis.StringBasis
import TauCeti.Algebra.Module.Submodule.IteratedMap
import TauCeti.LinearAlgebra.Basis.Valuation.Basic
import TauCeti.LinearAlgebra.Basis.Valuation.Triangular

/-!
# Sums of divided powers of a span of string basis vectors

Let `b` be a string basis for operators `F` and `E` on a vector space `V` over a field `K` with a
valuation, let `Fd n` be nonzero multiples of the powers `F ^ n`, and let `K` be an algebra over a
ring `A`. Let `S` be a finite set of indices, and let `C` be the set of all indices that are reached
from `S` by moving down the strings. This file proves that `∑ₙ Fd n (span_A b(S))` is the `A`-span
of `b(C)`, under the following conditions:

* the sum `∑ₙ Fd n (span_K b(S))` is stable under `E`, and for each `c ∈ C` it contains a vector
  that agrees with `b c` modulo vectors whose coordinates have valuation less than `1`;
* the coordinates of the `Fd n (b s)`, `s ∈ S`, lie in `A`;
* if `s ∈ S` is the upper end of its string, then `Fd n (b s)` has coordinate `1` at the index `n`
  steps below `s`, and those of its coordinates that have valuation less than `1` are zero.

For the operators `Fᵢ` and `Eᵢ` on an integrable highest-weight module over a quantized enveloping
algebra, its global basis, the divided powers `Fᵢ^(n)` and `A = ℤ[v, v⁻¹]`, this is the lemma on
which the theorem of Kashiwara rests that the Demazure modules over `A` are spanned by parts of the
global basis. The valuation is that of the local ring at `v = 0`; the last condition holds because
the `Fᵢ^(n) (b s)` are invariant under the bar involution.

## Main results

* `Module.Basis.IsStringBasis.exists_iterate_eq_some_of_mem`: if `∑ₙ Fⁿ (span_K b(S))` is stable
  under `E`, then `S` contains the upper end of the string of each of its elements.
* `Module.Basis.IsStringBasis.iSup_map_eq_span`: under the conditions above, the sum is the `A`-span
  of the `b c`, `c ∈ C`.

## References

* M. Kashiwara, *The crystal base and Littelmann's refined Demazure character formula*,
  Duke Math. J. 71 (1993), 839–858, §3.
* S. Ryom-Hansen, *A q-analogue of Kempf's vanishing theorem*, Mosc. Math. J. 3 (2003),
  173–187, §3.
-/

public section

open Module Submodule

namespace Module.Basis.IsStringBasis

section DivisionRing

variable {K V I : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
  {b : Basis I K V} {F E : End K V} {f e : I → Option I} {φ ε : I → ℕ}
  (h : IsStringBasis b F E f e φ ε)
include h

/-- Moving `m` steps down is inverse to moving `m` steps up. -/
theorem iterate_eq_some_iff {m : ℕ} {i j : I} :
    Option.iterate f m i = some j ↔ Option.iterate e m j = some i := by
  induction m generalizing i with
  | zero => simp [eq_comm]
  | succ m ih =>
    rw [Option.iterate_succ, Option.iterate_succ', Option.bind_eq_some_iff,
      Option.bind_eq_some_iff]
    exact exists_congr fun k => by rw [ih, h.f_eq_some_iff, and_comm]

/-- There are finitely many indices below the elements of a finite set. -/
theorem finite_setOf_iterate_eq_some {S : Set I} (hS : S.Finite) :
    {c | ∃ s ∈ S, ∃ n, Option.iterate f n s = some c}.Finite := by
  refine (hS.biUnion fun s _ => (Set.finite_Iic (φ s)).image fun n =>
    (Option.iterate f n s).getD s).subset ?_
  rintro c ⟨s, hs, n, hn⟩
  have := h.φ_of_iterate_eq_some hn
  exact Set.mem_biUnion hs ⟨n, Set.mem_Iic.2 (by omega), by simp [hn]⟩

/-- If the sum of the images under the powers of `F` of the span of the `b s`, `s ∈ S`, is stable
under `E`, then `S` contains the upper end of the string of each of its elements. -/
theorem exists_iterate_eq_some_of_mem {S : Set I}
    (hE : ∀ x ∈ ⨆ n : ℕ, (span K (b '' S)).map (F ^ n),
      E x ∈ ⨆ n : ℕ, (span K (b '' S)).map (F ^ n)) {s : I} (hs : s ∈ S) :
    ∃ t ∈ S, ε t = 0 ∧ ∃ n, Option.iterate f n t = some s := by
  obtain ⟨t, ht⟩ := h.symm.exists_iterate_eq_some (le_refl (ε s))
  have hεt : ε t = 0 := by have := h.symm.φ_of_iterate_eq_some ht; omega
  refine ⟨t, ?_, hεt, ε s, h.iterate_eq_some_iff.2 ht⟩
  -- The coordinate of `E ^ ε s (b s)` at `t` is not zero.
  obtain ⟨c, hc, h1⟩ := h.symm.F_pow_sub_mem (ε s) s
  rw [ht, Option.elim_some] at h1
  have h2 : b.repr ((E ^ ε s) (b s)) t = c := by
    have h3 : b.repr ((E ^ ε s) (b s) - c • b t) t = 0 := by
      by_contra h0
      have h4 := b.mem_span_image.1 h1 (Finsupp.mem_support_iff.2 h0)
      have h5 := h.symm.ε_of_iterate_eq_some ht
      rw [Set.mem_ofPred_eq] at h4
      omega
    simpa [sub_eq_zero] using h3
  -- A coordinate of a vector of the sum at an index with `ε = 0` comes from an element of `S`.
  have h6 : (E ^ ε s) (b s) ∈ span K (b '' (S ∪ {k | ε k ≠ 0})) := by
    have h7 : ⨆ n : ℕ, (span K (b '' S)).map (F ^ n) ≤ span K (b '' (S ∪ {k | ε k ≠ 0})) := by
      rw [← Submodule.sup_map_iSup_map_pow, Set.image_union, span_union]
      refine sup_le_sup_left ?_ _
      rintro _ ⟨x, -, rfl⟩
      exact h.F_apply_mem x
    refine h7 (Module.End.pow_apply_mem_of_forall_mem _ hE _ ?_)
    exact mem_iSup_of_mem 0 ⟨b s, subset_span ⟨s, hs, rfl⟩, by simp⟩
  have h8 := b.mem_span_image.1 h6 (Finsupp.mem_support_iff.2 (h2.trans_ne hc))
  exact h8.resolve_right fun h9 => h9 hεt

end DivisionRing

variable {K V I Γ₀ A : Type*} [Field K] [AddCommGroup V] [Module K V]
  [LinearOrderedCommGroupWithZero Γ₀] [CommRing A] [Algebra A K] [Module A V] [IsScalarTower A K V]
  {b : Basis I K V} {F E : End K V} {f e : I → Option I} {φ ε : I → ℕ} {Fd : ℕ → End K V}
  {S : Set I}

/-- The sum of the images under nonzero multiples of the powers of `F`. -/
private theorem iSup_map_eq (hFd : ∀ n, ∃ c : K, c ≠ 0 ∧ Fd n = c • F ^ n) (N : Submodule K V) :
    ⨆ n, N.map (Fd n) = ⨆ n : ℕ, N.map (F ^ n) := by
  refine iSup_congr fun n => ?_
  obtain ⟨c, hc, h⟩ := hFd n
  rw [h, Submodule.map_smul _ _ _ hc]

/-- If the coordinate of `Fd n (b s)` at the index `c`, `n` steps below `s`, is `1`, then its
coordinate at `d ≠ c` is zero unless `ε c < ε d`. -/
private theorem ε_lt_of_repr_ne_zero (h : IsStringBasis b F E f e φ ε)
    (hFd : ∀ n, ∃ c : K, c ≠ 0 ∧ Fd n = c • F ^ n) {n : ℕ} {s c d : I}
    (hc : Option.iterate f n s = some c) (hd : d ≠ c) (h0 : b.repr (Fd n (b s)) d ≠ 0) :
    ε c < ε d := by
  obtain ⟨a, -, ha⟩ := hFd n
  obtain ⟨a', -, h1⟩ := h.F_pow_sub_mem n s
  rw [hc, Option.elim_some] at h1
  have h2 : b.repr ((F ^ n) (b s) - a' • b c) d ≠ 0 := fun h3 => h0 <| by
    have h4 : b.repr ((F ^ n) (b s)) d = 0 := by simpa [hd.symm] using h3
    simp [ha, h4]
  rw [h.ε_of_iterate_eq_some hc]
  exact b.mem_span_image.1 h1 (Finsupp.mem_support_iff.2 h2)

/-- The bound for the dimension of the sum by the number of indices below elements of `S`. -/
private theorem rank_iSup_map_le (h : IsStringBasis b F E f e φ ε)
    (hFd : ∀ n, ∃ c : K, c ≠ 0 ∧ Fd n = c • F ^ n) (hfin : S.Finite)
    (hE : ∀ x ∈ ⨆ n, (span K (b '' S)).map (Fd n), E x ∈ ⨆ n, (span K (b '' S)).map (Fd n)) :
    Module.rank K (⨆ n, (span K (b '' S)).map (Fd n) : Submodule K V) ≤
      (h.finite_setOf_iterate_eq_some hfin).toFinset.card := by
  rw [iSup_map_eq hFd] at hE ⊢
  rw [← hfin.coe_toFinset] at hE
  rw [← congrArg (fun S : Set I => ⨆ n : ℕ, (span K (b '' S)).map (F ^ n)) hfin.coe_toFinset]
  refine h.rank_iSup_map_pow_le (fun s hs => ?_) (fun i hi j hj => ?_) hE
  · exact (Set.Finite.mem_toFinset _).2 ⟨s, hfin.mem_toFinset.1 hs, 0, Option.iterate_zero f s⟩
  · obtain ⟨s, hs, n, hn⟩ := (Set.Finite.mem_toFinset _).1 hi
    exact (Set.Finite.mem_toFinset _).2
      ⟨s, hs, n + 1, by rw [Option.iterate_succ', hn, Option.bind_some, hj]⟩

/-- The sum over `A` is contained in the sum over `K`. -/
private theorem iSup_map_restrictScalars_le :
    ⨆ n, (span A (b '' S)).map ((Fd n).restrictScalars A) ≤
      (⨆ n, (span K (b '' S)).map (Fd n)).restrictScalars A := by
  refine iSup_le fun n => ?_
  rintro _ ⟨x, hx, rfl⟩
  exact mem_iSup_of_mem (p := fun n => (span K (b '' S)).map (Fd n)) n
    ⟨x, span_le_restrictScalars A K _ hx, rfl⟩

/-- If the sum over `K` is contained in the `K`-span of the `b c`, `c ∈ C`, and the coordinates of
the `Fd n (b s)` lie in `A`, then the sum over `A` is contained in the `A`-span of the `b c`. -/
private theorem iSup_map_le_span {C : Set I}
    (hC : ⨆ n, (span K (b '' S)).map (Fd n) ≤ span K (b '' C))
    (hA : ∀ s ∈ S, ∀ n j, b.repr (Fd n (b s)) j ∈ (algebraMap A K).range) :
    ⨆ n, (span A (b '' S)).map ((Fd n).restrictScalars A) ≤ span A (b '' C) := by
  refine iSup_le fun n => ?_
  rw [map_span, span_le]
  rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
  have h1 : Fd n (b s) ∈ span K (b '' C) :=
    hC (mem_iSup_of_mem n ⟨b s, subset_span ⟨s, hs, rfl⟩, rfl⟩)
  rw [LinearMap.restrictScalars_apply, SetLike.mem_coe, ← b.linearCombination_repr (Fd n (b s)),
    Finsupp.linearCombination_apply]
  refine sum_mem fun j hj => ?_
  obtain ⟨a, ha⟩ := hA s hs n j
  have h2 : b.repr (Fd n (b s)) j • b j ∈ span A (b '' C) := by
    rw [← ha, algebraMap_smul]
    exact smul_mem _ a (subset_span ⟨j, b.mem_span_image.1 h1 hj, rfl⟩)
  exact h2

/-- **Sums of divided powers of a span of string basis vectors.** Let `S` be a finite set such that
the sum `M` of the images of the `K`-span of the `b s`, `s ∈ S`, under the multiples `Fd n` of the
powers of `F` is stable under `E`. Suppose that

* the coordinates of the `Fd n (b s)`, `s ∈ S`, lie in the image of `A`;
* if `ε s = 0`, then the coordinate of `Fd n (b s)` at the index `n` steps below `s` is `1`, and a
  coordinate of `Fd n (b s)` is zero if its valuation is less than `1`;
* for each index `c` below an element of `S`, the subspace `M` contains a vector which agrees with
  `b c` modulo coordinates of valuation less than `1`.

Then the sum of the images of the `A`-span of the `b s` under the `Fd n` is the `A`-span of the
`b c` for all indices `c` below elements of `S`. In particular, for `A = K`, the subspace `M` is
spanned by these `b c`. -/
theorem iSup_map_eq_span (h : IsStringBasis b F E f e φ ε) (v : Valuation K Γ₀) (hfin : S.Finite)
    (hFd : ∀ n, ∃ c : K, c ≠ 0 ∧ Fd n = c • F ^ n)
    (hE : ∀ x ∈ ⨆ n, (span K (b '' S)).map (Fd n), E x ∈ ⨆ n, (span K (b '' S)).map (Fd n))
    (hA : ∀ s ∈ S, ∀ n j, b.repr (Fd n (b s)) j ∈ (algebraMap A K).range)
    (hone : ∀ s ∈ S, ε s = 0 → ∀ n c, Option.iterate f n s = some c → b.repr (Fd n (b s)) c = 1)
    (hval : ∀ s ∈ S, ε s = 0 → ∀ n j, v (b.repr (Fd n (b s)) j) < 1 → b.repr (Fd n (b s)) j = 0)
    (hx : ∀ c, (∃ s ∈ S, ∃ n, Option.iterate f n s = some c) →
      ∃ x ∈ ⨆ n, (span K (b '' S)).map (Fd n), ∀ j, v (b.repr (x - b c) j) < 1) :
    ⨆ n, (span A (b '' S)).map ((Fd n).restrictScalars A) =
      span A (b '' {c | ∃ s ∈ S, ∃ n, Option.iterate f n s = some c}) := by
  have hC := h.finite_setOf_iterate_eq_some hfin
  set C : Set I := {c | ∃ s ∈ S, ∃ n, Option.iterate f n s = some c}
  have hrank := h.rank_iSup_map_le hFd hfin hE
  -- Each `c ∈ C` is reached from an element of `S` with `ε = 0`.
  have htop (c : I) (hc : c ∈ C) : ∃ s ∈ S, ε s = 0 ∧ ∃ n, Option.iterate f n s = some c := by
    obtain ⟨s, hs, n, hn⟩ := hc
    rw [iSup_map_eq hFd] at hE
    obtain ⟨t, ht, ht0, m, hm⟩ := h.exists_iterate_eq_some_of_mem hE hs
    exact ⟨t, ht, ht0, m + n, by rw [Option.iterate_add, hm, Option.bind_some, hn]⟩
  choose! t htS ht0 m hm using htop
  choose! x hxM hx using hx
  have htA (c : I) (hc : c ∈ C) :
      Fd (m c) (b (t c)) ∈ ⨆ n, (span A (b '' S)).map ((Fd n).restrictScalars A) :=
    mem_iSup_of_mem (m c) ⟨b (t c), subset_span ⟨t c, htS c hc, rfl⟩, rfl⟩
  have hbC {c : I} (hc : c ∈ C) : b c ∈ ⨆ n, (span A (b '' S)).map ((Fd n).restrictScalars A) :=
    b.mem_of_triangular (v := v) (l := ε) (C := hC.toFinset) (t := fun c => Fd (m c) (b (t c)))
      hrank (fun c hc => hxM c (hC.mem_toFinset.1 hc)) (fun c hc => hx c (hC.mem_toFinset.1 hc))
      (fun c hc => htA c (hC.mem_toFinset.1 hc))
      (fun c hc => iSup_map_restrictScalars_le (A := A) (htA c (hC.mem_toFinset.1 hc)))
      (fun c hc => have hc := hC.mem_toFinset.1 hc; hone _ (htS c hc) (ht0 c hc) _ _ (hm c hc))
      (fun c hc d _ => h.ε_lt_of_repr_ne_zero hFd (hm c (hC.mem_toFinset.1 hc)))
      (fun c hc d _ _ => hA _ (htS c (hC.mem_toFinset.1 hc)) _ d)
      (fun c hc j _ => have hc := hC.mem_toFinset.1 hc; hval _ (htS c hc) (ht0 c hc) _ j)
      (hC.mem_toFinset.2 hc)
  have hK := b.span_image_eq_of_valuation_repr_sub_lt_one (v := v) (x := b) hrank
    (fun c hc => iSup_map_restrictScalars_le (A := A) (hbC (hC.mem_toFinset.1 hc))) (by simp)
  rw [hC.coe_toFinset] at hK
  refine le_antisymm (iSup_map_le_span hK.ge hA) (span_le.2 ?_)
  rintro _ ⟨c, hc, rfl⟩
  exact hbC hc

end Module.Basis.IsStringBasis
