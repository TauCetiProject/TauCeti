/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Valuation.Basic
public import TauCeti.LinearAlgebra.Basis.StringBasis.Basic
import TauCeti.LinearAlgebra.Basis.Basic
import TauCeti.LinearAlgebra.Basis.OfTriangular
import TauCeti.LinearAlgebra.Basis.RangeSpan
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
global basis. The valuation is that of the local ring at `v = 0`. The coordinate of `Fᵢ^(n) (b s)`
at the index `n` steps below `s` is the quantum binomial coefficient `[εᵢ s + n choose n]`, which is
`1` if `εᵢ s = 0`. A coordinate of valuation less than `1` is zero because it lies in `ℤ[v, v⁻¹]`
and is invariant under the bar involution.

## Main results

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

variable {K V I Γ₀ A : Type*} [Field K] [AddCommGroup V] [Module K V]
  [LinearOrderedCommGroupWithZero Γ₀] [CommRing A] [Algebra A K] [Module A V] [IsScalarTower A K V]
  {b : Basis I K V} {F E : End K V} {f e : I → Option I} {φ ε : I → ℕ} {Fd : ℕ → End K V}
  {S : Set I}

/-- If `c` is the index `n` steps below `s`, then the coordinate of `Fd n (b s)` at `d ≠ c` is zero
unless `ε c < ε d`. -/
private theorem ε_lt_of_repr_ne_zero (h : IsStringBasis b F E f e φ ε)
    (hFd : ∀ n, ∃ c : K, c ≠ 0 ∧ Fd n = c • F ^ n) {n : ℕ} {s c d : I}
    (hc : Option.iterate f n s = some c) (hd : d ≠ c) (h0 : b.repr (Fd n (b s)) d ≠ 0) :
    ε c < ε d := by
  obtain ⟨a, -, ha⟩ := hFd n
  obtain ⟨a', -, h1⟩ := h.F_pow_sub_mem n s
  rw [hc, Option.elim_some, ← h.ε_of_iterate_eq_some hc] at h1
  by_contra hlt
  have h2 := b.repr_apply_of_sub_smul_mem_span_image_apply_lt (fun k => OrderDual.toDual (ε k))
    (j := d) (by simpa only [OrderDual.toDual_lt_toDual] using hlt)
    (by simpa only [OrderDual.toDual_lt_toDual] using h1)
  rw [Finsupp.single_eq_of_ne hd, mul_zero] at h2
  exact h0 (by rw [ha, LinearMap.smul_apply, map_smul, smul_apply, h2, smul_zero])

/-- The bound for the dimension of the sum by the number of indices below elements of `S`. -/
private theorem rank_iSup_map_le (h : IsStringBasis b F E f e φ ε) (hfin : S.Finite)
    (hE : ∀ x ∈ ⨆ n : ℕ, (span K (b '' S)).map (F ^ n),
      E x ∈ ⨆ n : ℕ, (span K (b '' S)).map (F ^ n)) :
    Module.rank K (⨆ n : ℕ, (span K (b '' S)).map (F ^ n) : Submodule K V) ≤
      (h.finite_setOf_iterate_eq_some hfin).toFinset.card := by
  rw [← hfin.coe_toFinset] at hE
  rw [← congrArg (fun S : Set I => ⨆ n : ℕ, (span K (b '' S)).map (F ^ n)) hfin.coe_toFinset]
  refine h.rank_iSup_map_pow_le (fun s hs => ?_) (fun i hi j hj => ?_) hE
  · exact (Set.Finite.mem_toFinset _).2 ⟨s, hfin.mem_toFinset.1 hs, 0, Option.iterate_zero f s⟩
  · obtain ⟨s, hs, n, hn⟩ := (Set.Finite.mem_toFinset _).1 hi
    exact (Set.Finite.mem_toFinset _).2
      ⟨s, hs, n + 1, by rw [Option.iterate_succ', hn, Option.bind_some, hj]⟩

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
  have hF : ⨆ n, (span K (b '' S)).map (Fd n) = ⨆ n : ℕ, (span K (b '' S)).map (F ^ n) :=
    iSup_congr fun n => by obtain ⟨c, hc, h⟩ := hFd n; rw [h, Submodule.map_smul _ _ _ hc]
  rw [hF] at hE
  have hrank := h.rank_iSup_map_le hfin hE
  rw [← hF] at hrank
  -- The sum over `A` is contained in the sum over `K`.
  have hAK : ⨆ n, (span A (b '' S)).map ((Fd n).restrictScalars A) ≤
      (⨆ n, (span K (b '' S)).map (Fd n)).restrictScalars A := iSup_le fun n =>
    (map_span_le _ _ _).2 fun x hx => mem_iSup_of_mem n (mem_map_of_mem (subset_span hx))
  -- Each `c ∈ C` is reached from an element of `S` with `ε = 0`.
  have htop (c : I) (hc : c ∈ C) : ∃ s ∈ S, ε s = 0 ∧ ∃ n, Option.iterate f n s = some c := by
    obtain ⟨s, hs, n, hn⟩ := hc
    obtain ⟨t, ht, ht0, m, hm⟩ := h.exists_ε_eq_zero_and_iterate_eq_some_of_mem hE hs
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
      (fun c hc => hAK (htA c (hC.mem_toFinset.1 hc)))
      (fun c hc => have hc := hC.mem_toFinset.1 hc; hone _ (htS c hc) (ht0 c hc) _ _ (hm c hc))
      (fun c hc d _ => h.ε_lt_of_repr_ne_zero hFd (hm c (hC.mem_toFinset.1 hc)))
      (fun c hc d _ _ => hA _ (htS c (hC.mem_toFinset.1 hc)) _ d)
      (fun c hc j _ => have hc := hC.mem_toFinset.1 hc; hval _ (htS c hc) (ht0 c hc) _ j)
      (hC.mem_toFinset.2 hc)
  have hK := b.span_image_eq_of_valuation_repr_sub_lt_one (v := v) (x := b) hrank
    (fun c hc => hAK (hbC (hC.mem_toFinset.1 hc))) (by simp)
  rw [hC.coe_toFinset] at hK
  refine le_antisymm (iSup_le fun n => (map_span_le _ _ _).2 ?_) (span_le.2 ?_)
  · rintro _ ⟨s, hs, rfl⟩
    have h1 : Fd n (b s) ∈ span K (b '' C) :=
      hK.ge (mem_iSup_of_mem n (mem_map_of_mem (subset_span ⟨s, hs, rfl⟩)))
    rw [LinearMap.restrictScalars_apply, b.mem_span_image_iff_forall_repr_mem]
    exact fun j => ⟨Set.mem_range.2 (RingHom.mem_range.1 (hA s hs n j)),
      b.mem_span_image_iff_repr_eq_zero.1 h1 j⟩
  · rintro _ ⟨c, hc, rfl⟩
    exact hbC hc

end Module.Basis.IsStringBasis
