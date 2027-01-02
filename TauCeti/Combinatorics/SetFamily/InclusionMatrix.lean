/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Set.PowersetCard
public import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.StdBasis
import TauCeti.Algebra.BigOperators.Finset.Powerset
import TauCeti.Data.Set.PowersetCard

/-!
# The inclusion matrices of `j`-sets against `k`-sets have full row rank when `j + k ≤ n`

For `j ≤ k`, the inclusion matrix `W_(j,k)` of a finite set has a row for each `j`-element subset
`T`, a column for each `k`-element subset `A`, and entry `1` when `T ⊆ A`, `0` otherwise. The row
of `T` is the real vector `T.containsVec k`, the indicator of the `k`-element subsets containing
`T`. Gottlieb's theorem says that these rows are linearly independent when `j ≤ k` and
`j + k ≤ n`, where `n` is the size of the ground set; so their span `U_j` has dimension `C(n, j)`.

The spans `U_0 ⊆ U_1 ⊆ ⋯ ⊆ U_k` are nested and `U_k` is the whole space of functions on the
`k`-element subsets. This filtration of the functions on the `k`-element subsets, with
`dim U_j = C(n, j)` for `j + k ≤ n` (in particular for every `j ≤ k` when `2k ≤ n`), is the
starting point of the spectral analysis of the Johnson scheme `J(n, k)`, whose eigenspaces are the
orthogonal complements of `U_(j - 1)` in `U_j`. The inclusion-row spans also characterize
families with uniform containment counts.

The proof of linear independence is by induction on `j`. A function `f` on the `j + 1`-element
subsets whose sums over the subsets of every `k`-element set vanish is unchanged when one element
of its argument is exchanged for another; this follows from the induction hypothesis on the ground
set with the two exchanged points removed. Such a function is constant, and the constant is `0`
because a `k`-element set has `C(k, j + 1) ≠ 0` subsets of size `j + 1`.

## Main results

* `Finset.apply_eq_apply_of_forall_insert_eq_insert`: a function on the `r + 1`-element subsets of
  `s` that is invariant under exchanging one element for another is constant.
* `Finset.eq_zero_of_forall_sum_powersetCard_eq_zero`: the vanishing form of Gottlieb's theorem,
  for values in a torsion-free additive group.
* `Finset.containsVec`: the indicator of the `k`-element subsets containing a set `T`.
* `Finset.containsVec_mul`: the pointwise product of two indicators is the indicator for the union.
* `Finset.apply_inter_sub_smul_containsVec_mem_span`: a function `B ↦ φ (T ∩ B)` of the
  `k`-element sets is an explicit multiple of `T.containsVec k` modulo the indicators of the proper
  subsets of `T`.
* `Finset.linearIndependent_containsVec`, `Finset.finrank_span_range_containsVec`: for `j ≤ k`
  and `j + k ≤ n`, the vectors `T.containsVec k` with `#T = j` are linearly independent and span a
  space of dimension `C(n, j)`.
* `Finset.card_filter_subset_eq_iff_sum_eq_mul_sum`: uniform containment counts in a sample
  are equivalent to density-scaled sums on the corresponding inclusion-row span.
* `Finset.mem_span_range_containsVec_zero_iff`,
  `Finset.exists_sum_eq_of_mem_span_range_containsVec_one`: `U_0` consists of the constant
  functions, and a member of `U_1` is given by weights on the points.
* `Finset.sum_containsVec_insert`, `Finset.span_range_containsVec_mono`: the spans are nested.
* `Finset.span_range_containsVec_mul`: for `i + j ≤ k`, the pointwise products of the functions in
  `U_i` and in `U_j` span `U_(i + j)`.
* `Finset.span_image_containsVec_ssubset_le`: for `j ≤ k`, the indicators of the proper subsets
  of a set with at most `j + 1` elements lie in the span of the indicators of the `j`-sets.
* `Finset.span_range_containsVec_self_eq_top`: the vectors `T.containsVec k` with `#T = k` span
  everything.
* `Finset.span_range_containsVec_eq_top`: for `j ≤ k` and `n ≤ j + k`, the vectors
  `T.containsVec k` with `#T = j` span everything.

## References

* D. H. Gottlieb, *A certain class of incidence matrices*, Proc. Amer. Math. Soc. 17 (1966),
  1233–1237.
* W. M. Kantor, *On incidence matrices of finite projective and affine spaces*, Math. Z. 124
  (1972), 315–318.
-/

public section

namespace Finset

variable {α : Type*} [DecidableEq α]

/-- A function on the `r + 1`-element subsets of `s` which does not change when one element of its
argument is exchanged for another element of `s` is constant on them: the Johnson graph on the
`r + 1`-element subsets of `s` is connected. -/
theorem apply_eq_apply_of_forall_insert_eq_insert {β : Type*} {s : Finset α} {r : ℕ}
    {g : Finset α → β}
    (hg : ∀ R ⊆ s, #R = r → ∀ x ∈ s, ∀ y ∈ s, x ∉ R → y ∉ R → g (insert x R) = g (insert y R))
    {T T' : Finset α} (hT : T ⊆ s) (hT' : T' ⊆ s) (hTr : #T = r + 1) (hT'r : #T' = r + 1) :
    g T = g T' := by
  induction h : #(T \ T') generalizing T with
  | zero =>
    rw [card_eq_zero, sdiff_eq_empty_iff_subset] at h
    rw [eq_of_subset_of_card_le h (by omega)]
  | succ m ih =>
    have hcard : #(T' \ T) = #(T \ T') := card_sdiff_eq_card_sdiff_iff.2 (hT'r.trans hTr.symm)
    obtain ⟨x, hx⟩ : (T \ T').Nonempty := by rw [← card_pos, h]; omega
    obtain ⟨y, hy⟩ : (T' \ T).Nonempty := by rw [← card_pos, hcard, h]; omega
    rw [mem_sdiff] at hx hy
    have hyR : y ∉ T.erase x := fun hy' => hy.2 (mem_of_mem_erase hy')
    have hR : #(T.erase x) = r := by rw [card_erase_of_mem hx.1]; omega
    -- exchange `x ∈ T \ T'` for `y ∈ T' \ T`, which brings `T` one step closer to `T'`
    calc g T = g (insert x (T.erase x)) := by rw [insert_erase hx.1]
      _ = g (insert y (T.erase x)) :=
        hg _ ((erase_subset _ _).trans hT) hR x (hT hx.1) y (hT' hy.1) (notMem_erase _ _) hyR
      _ = g T' := by
        refine ih (insert_subset (hT' hy.1) ((erase_subset _ _).trans hT))
          (by rw [card_insert_of_notMem hyR, hR]) ?_
        rw [insert_sdiff_of_mem _ hy.1, erase_sdiff_comm, card_erase_of_mem (mem_sdiff.2 hx), h,
          Nat.add_sub_cancel]

omit [DecidableEq α] in
/-- **Gottlieb's theorem**, vanishing form. Let `j ≤ k` and `j + k ≤ #s`, and let `f` be a
function on finite sets with values in a torsion-free additive group whose sum over the
`j`-element subsets of every `k`-element subset of `s` vanishes. Then `f` vanishes on every
`j`-element subset of `s`. Equivalently, the rows of the inclusion matrix of the `j`-element
subsets of `s` against its `k`-element subsets are linearly independent. -/
theorem eq_zero_of_forall_sum_powersetCard_eq_zero {M : Type*} [AddCommGroup M]
    [IsAddTorsionFree M] {s : Finset α} {j k : ℕ} (hjk : j ≤ k) (hs : j + k ≤ #s)
    {f : Finset α → M} (hf : ∀ B ⊆ s, #B = k → ∑ T ∈ B.powersetCard j, f T = 0)
    {T : Finset α} (hTs : T ⊆ s) (hT : #T = j) : f T = 0 := by
  classical
  induction j generalizing s k f T with
  | zero =>
    obtain ⟨B, hBs, hB⟩ := exists_subset_card_eq (s := s) (n := k) (by omega)
    simpa [card_eq_zero.mp hT] using hf B hBs hB
  | succ j ih =>
    -- `f` is unchanged by exchanging one element of a `j + 1`-subset of `s` for another: apply
    -- the induction hypothesis to the difference on the ground set with both points removed
    have hswap : ∀ R ⊆ s, #R = j → ∀ x ∈ s, ∀ y ∈ s, x ∉ R → y ∉ R →
        f (insert x R) = f (insert y R) := by
      intro R hRs hR x hx y hy hxR hyR
      obtain rfl | hxy := eq_or_ne x y
      · rfl
      have hy' : y ∈ s.erase x := mem_erase.2 ⟨hxy.symm, hy⟩
      have hcard : #((s.erase x).erase y) = #s - 2 := by
        rw [card_erase_of_mem hy', card_erase_of_mem hx]
        omega
      refine sub_eq_zero.mp (ih (s := (s.erase x).erase y) (k := k - 1)
        (f := fun R => f (insert x R) - f (insert y R)) (by omega) (by omega) ?_ ?_ hR)
      · intro C hC hCk
        have hxC : x ∉ C := fun h => by simpa using hC h
        have hyC : y ∉ C := fun h => by simpa using hC h
        have hCs : C ⊆ s := hC.trans ((erase_subset _ _).trans (erase_subset _ _))
        have hx' := hf (insert x C) (insert_subset hx hCs)
          (by rw [card_insert_of_notMem hxC]; omega)
        have hy' := hf (insert y C) (insert_subset hy hCs)
          (by rw [card_insert_of_notMem hyC]; omega)
        rw [sum_powersetCard_succ_insert hxC] at hx'
        rw [sum_powersetCard_succ_insert hyC] at hy'
        rw [sum_sub_distrib, eq_neg_of_add_eq_zero_right hx', eq_neg_of_add_eq_zero_right hy',
          sub_self]
      · intro z hz
        simp only [mem_erase]
        exact ⟨fun h => hyR (h ▸ hz), fun h => hxR (h ▸ hz), hRs hz⟩
    -- so `f` is constant on the `j + 1`-subsets of `s`, and summing over those of any `k`-subset
    -- of `s` gives `C(k, j + 1) • f T = 0`
    obtain ⟨B, hBs, hB⟩ := exists_subset_card_eq (s := s) (n := k) (by omega)
    have h := hf B hBs hB
    rw [sum_congr rfl fun T' hT' => apply_eq_apply_of_forall_insert_eq_insert hswap
      ((mem_powersetCard.1 hT').1.trans hBs) hTs (mem_powersetCard.1 hT').2 hT, sum_const,
      card_powersetCard, hB] at h
    exact (nsmul_eq_zero_iff_right (Nat.choose_pos hjk).ne').mp h

/-- The indicator of the `k`-element subsets of `α` containing `T`: the row of `T` in the
inclusion matrix of the `#T`-element subsets against the `k`-element subsets. -/
def containsVec (T : Finset α) (k : ℕ) : Set.powersetCard α k → ℝ :=
  fun A => if T ⊆ A.val then 1 else 0

@[simp]
theorem containsVec_apply (T : Finset α) (k : ℕ) (A : Set.powersetCard α k) :
    T.containsVec k A = if T ⊆ A.val then 1 else 0 :=
  (rfl)

/-- Every `k`-element set contains the empty set. -/
@[simp]
theorem containsVec_empty (k : ℕ) : (∅ : Finset α).containsVec k = 1 := by
  ext A
  simp

/-- A set with more than `k` elements is contained in no `k`-element set. -/
theorem containsVec_eq_zero_of_lt_card {T : Finset α} {k : ℕ} (hk : k < #T) :
    T.containsVec k = 0 := by
  ext A
  simp only [containsVec_apply, Pi.zero_apply, ite_eq_right_iff, one_ne_zero, imp_false]
  intro h
  have := card_le_card h
  rw [Set.powersetCard.card_eq A] at this
  omega

/-- A `k`-element set is contained in exactly one `k`-element set, itself. -/
theorem containsVec_eq_single_of_card_eq {T : Finset α} {k : ℕ} (hT : #T = k) :
    T.containsVec k = Pi.single (Set.powersetCard.ofCard hT) 1 := by
  ext A
  rw [containsVec_apply, Pi.single_apply]
  refine if_congr ⟨fun h => Subtype.ext (eq_of_subset_of_card_le h
    (by rw [Set.powersetCard.card_eq A, hT])).symm, fun h => h ▸ Subset.rfl⟩ rfl rfl

/-- The pointwise product of the indicators of the `k`-element sets containing `T` and of those
containing `T'` is the indicator of the `k`-element sets containing `T ∪ T'`. -/
theorem containsVec_mul (T T' : Finset α) (k : ℕ) :
    T.containsVec k * T'.containsVec k = (T ∪ T').containsVec k := by
  ext A
  simp only [Pi.mul_apply, containsVec_apply, union_subset_iff, ite_zero_mul_ite_zero, mul_one]

/-- **Möbius expansion of a function of `T ∩ B`.** For any `φ : Finset α → ℝ`, the function
`B ↦ φ (T ∩ B)` on the `k`-element sets is `c • T.containsVec k` plus a combination of the
indicators `S.containsVec k` of the proper subsets `S ⊂ T`, where
`c = ∑_{R ⊆ T} (-1)^(#T - #R) φ R`. -/
theorem apply_inter_sub_smul_containsVec_mem_span (φ : Finset α → ℝ) (T : Finset α) (k : ℕ) :
    (fun B : Set.powersetCard α k => φ (T ∩ B.val)) -
        (∑ R ∈ T.powerset, (-1) ^ (#T - #R) * φ R) • T.containsVec k ∈
      Submodule.span ℝ ((fun S => S.containsVec k) '' {S | S ⊂ T}) := by
  induction T using Finset.induction_on generalizing φ with
  | empty =>
    convert Submodule.zero_mem _
    ext B
    simp
  | insert a T ha ih =>
    -- `φ (insert a T ∩ B)` is `φ (T ∩ B)` plus `[a ∈ B] ψ (T ∩ B)`, with `ψ` the difference below
    set ψ : Finset α → ℝ := fun R => φ (insert a R) - φ R
    set c := ∑ R ∈ T.powerset, (-1) ^ (#T - #R) * φ R
    have hmono : Submodule.span ℝ ((fun S => S.containsVec k) '' {S | S ⊂ T}) ≤
        Submodule.span ℝ ((fun S => S.containsVec k) '' {S | S ⊂ insert a T}) :=
      Submodule.span_mono (Set.image_mono fun S hS => ssubset_of_ssubset_of_subset hS
        (subset_insert a T))
    -- multiplying by the indicator of `{a}` sends `S.containsVec k` to `(insert a S).containsVec k`
    have hmul : ∀ v ∈ Submodule.span ℝ ((fun S => S.containsVec k) '' {S | S ⊂ T}),
        ({a} : Finset α).containsVec k * v ∈
          Submodule.span ℝ ((fun S => S.containsVec k) '' {S | S ⊂ insert a T}) := by
      intro v hv
      have := Submodule.mem_map_of_mem
        (f := LinearMap.mulLeft ℝ (({a} : Finset α).containsVec k)) hv
      rw [Submodule.map_span, ← Set.image_comp] at this
      refine Submodule.span_mono ?_ this
      rintro _ ⟨S, hS : S ⊂ T, rfl⟩
      refine ⟨insert a S, ?_, by simp [containsVec_mul]⟩
      refine (insert_subset_insert a hS.subset).ssubset_of_not_subset fun h => hS.not_subset ?_
      intro x hx
      exact (mem_insert.1 (h (mem_insert_of_mem hx))).resolve_left fun hxa => ha (hxa ▸ hx)
    have key : (fun B : Set.powersetCard α k => φ (insert a T ∩ B.val)) -
        (∑ R ∈ (insert a T).powerset, (-1) ^ (#(insert a T) - #R) * φ R) •
          (insert a T).containsVec k =
        ({a} : Finset α).containsVec k * ((fun B : Set.powersetCard α k => ψ (T ∩ B.val)) -
          (∑ R ∈ T.powerset, (-1) ^ (#T - #R) * ψ R) • T.containsVec k) +
        (((fun B : Set.powersetCard α k => φ (T ∩ B.val)) - c • T.containsVec k) +
          c • T.containsVec k) := by
      rw [sum_powerset_insert_neg_one_pow_mul ha, sub_add_cancel, mul_sub, mul_smul_comm,
        containsVec_mul, ← insert_eq]
      ext B
      by_cases haB : a ∈ B.val
      · by_cases hTB : T ⊆ B.val
        · simp [ψ, haB, hTB, insert_subset_iff]
          ring
        · simp [ψ, haB, hTB, insert_inter_of_mem, insert_subset_iff]
      · simp [haB, insert_inter_of_notMem, insert_subset_iff]
    rw [key]
    refine add_mem (hmul _ (ih ψ)) (add_mem (hmono (ih φ)) (Submodule.smul_mem _ _ ?_))
    exact Submodule.subset_span ⟨T, ssubset_insert ha, rfl⟩

/-- The bottom layer `U_0` consists of the constant functions. -/
theorem mem_span_range_containsVec_zero_iff {k : ℕ} {v : Set.powersetCard α k → ℝ} :
    v ∈ Submodule.span ℝ (Set.range fun T : Set.powersetCard α 0 => T.val.containsVec k) ↔
      ∃ c : ℝ, c • (1 : Set.powersetCard α k → ℝ) = v := by
  have h : (Set.range fun T : Set.powersetCard α 0 => T.val.containsVec k) = {1} := by
    refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨⟨∅, card_empty⟩, containsVec_empty k⟩, ?_⟩
    rintro _ ⟨T, rfl⟩
    simp only [card_eq_zero.1 (Set.powersetCard.card_eq T), containsVec_empty]
  rw [h, Submodule.mem_span_singleton]

/-- A function in the layer `U_1` is given by weights on the points. -/
theorem exists_sum_eq_of_mem_span_range_containsVec_one {k : ℕ}
    {v : Set.powersetCard α k → ℝ}
    (hv : v ∈ Submodule.span ℝ (Set.range fun T : Set.powersetCard α 1 => T.val.containsVec k)) :
    ∃ x : α → ℝ, ∀ B, v B = ∑ p ∈ B.val, x p := by
  induction hv using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨T, rfl⟩ := hu
    obtain ⟨p, hp⟩ := card_eq_one.1 (Set.powersetCard.card_eq T)
    exact ⟨Pi.single p 1, fun B => by simp [hp, sum_pi_single']⟩
  | zero => exact ⟨0, fun B => by simp⟩
  | add u w _ _ hu hw =>
    obtain ⟨x, hx⟩ := hu
    obtain ⟨y, hy⟩ := hw
    exact ⟨x + y, fun B => by simp [hx, hy, sum_add_distrib]⟩
  | smul c u _ hu =>
    obtain ⟨x, hx⟩ := hu
    exact ⟨c • x, fun B => by simp [hx, mul_sum]⟩

variable [Fintype α]

/-- **Gottlieb's theorem.** For `j ≤ k` and `j + k ≤ n`, the indicators `T.containsVec k` of the
`j`-element subsets `T` of an `n`-element type, that is the rows of the inclusion matrix of the
`j`-element subsets against the `k`-element subsets, are linearly independent. -/
theorem linearIndependent_containsVec {j k : ℕ} (hjk : j ≤ k) (hk : j + k ≤ Fintype.card α) :
    LinearIndependent ℝ fun T : Set.powersetCard α j => T.val.containsVec k := by
  rw [Fintype.linearIndependent_iff]
  intro g hg T
  let f : Finset α → ℝ := fun T => if h : #T = j then g (Set.powersetCard.ofCard h) else 0
  have key := eq_zero_of_forall_sum_powersetCard_eq_zero (s := univ) (f := f) hjk
    (by rwa [card_univ]) ?_ (subset_univ T.val) (Set.powersetCard.card_eq T)
  · simpa [f, Set.powersetCard.card_eq T] using key
  intro B _ hB
  have hgB := congrFun hg (Set.powersetCard.ofCard hB)
  rw [Finset.sum_apply] at hgB
  simp only [Pi.smul_apply, containsVec_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Pi.zero_apply] at hgB
  calc ∑ T ∈ B.powersetCard j, f T
      = ∑ T ∈ univ.filter fun T : Finset α => #T = j, if T ⊆ B then f T else 0 := by
        rw [← sum_filter]
        congr 1
        ext T
        simp [mem_powersetCard, and_comm]
    _ = ∑ T : Set.powersetCard α j, if T.val ⊆ B then f T.val else 0 :=
        sum_subtype _ (by simp) _
    _ = ∑ T : Set.powersetCard α j, if T.val ⊆ B then g T else 0 :=
        sum_congr rfl fun T _ => by simp [f, Set.powersetCard.card_eq T]
    _ = 0 := hgB

/-- For `j ≤ k` and `j + k ≤ n`, the span of the indicators `T.containsVec k` of the `j`-element
subsets `T` of an `n`-element type has dimension `C(n, j)`. -/
theorem finrank_span_range_containsVec {j k : ℕ} (hjk : j ≤ k) (hk : j + k ≤ Fintype.card α) :
    Module.finrank ℝ
        (Submodule.span ℝ (Set.range fun T : Set.powersetCard α j => T.val.containsVec k)) =
      (Fintype.card α).choose j := by
  rw [finrank_span_eq_card (linearIndependent_containsVec hjk hk), Set.powersetCard.fintypeCard]

/-- Summing the indicators of the sets obtained by adding one point to `T` counts each
`k`-element set containing `T` once for each of its `k - #T` points outside `T`. -/
theorem sum_containsVec_insert (T : Finset α) (k : ℕ) :
    ∑ a ∈ Tᶜ, (insert a T).containsVec k = (k - #T) • T.containsVec k := by
  ext A
  rw [Finset.sum_apply]
  simp only [containsVec_apply, Pi.smul_apply, sum_boole, smul_ite, smul_zero,
    nsmul_eq_mul, mul_one]
  split_ifs with h
  · have : {a ∈ Tᶜ | insert a T ⊆ A.val} = A.val \ T := by
      ext a
      simp only [mem_filter, mem_compl, insert_subset_iff, mem_sdiff]
      tauto
    rw [this, card_sdiff_of_subset h, Set.powersetCard.card_eq A]
  · rw [filter_false_of_mem fun a _ hA => h ((subset_insert a T).trans hA), card_empty,
      Nat.cast_zero]

omit [Fintype α] in
/-- The spans of the indicators `T.containsVec k` of the `i`-element and of the `j`-element subsets
`T` are nested for `i ≤ j ≤ k`. -/
theorem span_range_containsVec_mono [Finite α] {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    Submodule.span ℝ (Set.range fun T : Set.powersetCard α i => T.val.containsVec k) ≤
      Submodule.span ℝ (Set.range fun T : Set.powersetCard α j => T.val.containsVec k) := by
  have := Fintype.ofFinite α
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    refine (ih (by omega)).trans (Submodule.span_le.mpr ?_)
    rintro _ ⟨T, rfl⟩
    have hT : ((k - #T.val : ℕ) : ℝ) ≠ 0 := by
      rw [Set.powersetCard.card_eq T]
      exact_mod_cast (by omega : k - j ≠ 0)
    have h : T.val.containsVec k =
        ((k - #T.val : ℕ) : ℝ)⁻¹ • ∑ a ∈ T.valᶜ, (insert a T.val).containsVec k := by
      rw [sum_containsVec_insert, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hT,
        one_smul]
    simp only [SetLike.mem_coe]
    rw [h]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun a ha => Submodule.subset_span
      ⟨⟨insert a T.val, ?_⟩, rfl⟩)
    rw [Set.powersetCard.mem_iff, card_insert_of_notMem (by simpa using ha),
      Set.powersetCard.card_eq T]

omit [Fintype α] in
/-- For `i + j ≤ k`, the pointwise products of a function in the span of the indicators of the
`i`-element subsets and one in the span of the indicators of the `j`-element subsets span exactly
the span of the indicators of the `(i + j)`-element subsets. -/
theorem span_range_containsVec_mul [Finite α] {i j k : ℕ} (hk : i + j ≤ k) :
    Submodule.span ℝ (Set.range fun T : Set.powersetCard α i => T.val.containsVec k) *
        Submodule.span ℝ (Set.range fun T : Set.powersetCard α j => T.val.containsVec k) =
      Submodule.span ℝ (Set.range fun T : Set.powersetCard α (i + j) => T.val.containsVec k) := by
  rw [Submodule.span_mul_span]
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_mono ?_)
  · rintro _ ⟨_, ⟨S, rfl⟩, _, ⟨T, rfl⟩, rfl⟩
    have hST : #(S.val ∪ T.val) ≤ i + j := by
      simpa only [Set.powersetCard.card_eq] using card_union_le S.val T.val
    simp only [containsVec_mul]
    exact span_range_containsVec_mono hST hk
      (Submodule.subset_span ⟨Set.powersetCard.ofCard rfl, rfl⟩)
  · rintro _ ⟨T, rfl⟩
    obtain ⟨S, hST, hS⟩ := exists_subset_card_eq (s := T.val) (n := i)
      (by rw [Set.powersetCard.card_eq]; omega)
    have hTS : #(T.val \ S) = j := by
      rw [card_sdiff_of_subset hST, hS, Set.powersetCard.card_eq, Nat.add_sub_cancel_left]
    refine ⟨_, ⟨Set.powersetCard.ofCard hS, rfl⟩, _, ⟨Set.powersetCard.ofCard hTS, rfl⟩, ?_⟩
    simp only [containsVec_mul, Set.powersetCard.val_ofCard, union_sdiff_of_subset hST]

omit [Fintype α] in
/-- For `j ≤ k`, the indicators `S.containsVec k` of the proper subsets `S` of a set with at most
`j + 1` elements lie in the span of the indicators of the `j`-element subsets. -/
theorem span_image_containsVec_ssubset_le [Finite α] {T : Finset α} {j k : ℕ}
    (hT : #T ≤ j + 1) (hjk : j ≤ k) :
    Submodule.span ℝ ((fun S => S.containsVec k) '' {S | S ⊂ T}) ≤
      Submodule.span ℝ (Set.range fun S : Set.powersetCard α j => S.val.containsVec k) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨S, hS : S ⊂ T, rfl⟩
  have hS' : #S ≤ j := by
    have := card_lt_card hS
    omega
  exact span_range_containsVec_mono hS' hjk
    (Submodule.subset_span ⟨Set.powersetCard.ofCard rfl, rfl⟩)

omit [Fintype α] in
/-- The indicators `T.containsVec k` of the `k`-element subsets `T` are the standard basis of the
functions on the `k`-element subsets, so they span everything. -/
theorem span_range_containsVec_self_eq_top [Finite α] (k : ℕ) :
    Submodule.span ℝ (Set.range fun T : Set.powersetCard α k => T.val.containsVec k) = ⊤ := by
  have := Fintype.ofFinite α
  have : (fun T : Set.powersetCard α k => T.val.containsVec k) =
      Pi.basisFun ℝ (Set.powersetCard α k) := by
    ext1 T
    rw [Pi.basisFun_apply, containsVec_eq_single_of_card_eq (Set.powersetCard.card_eq T),
      Set.powersetCard.ofCard_coe]
  rw [this, (Pi.basisFun ℝ _).span_eq]

/-- For `j ≤ k` and `n ≤ j + k`, the vectors `T.containsVec k` with `#T = j` span everything: the
span contains that of the `(n - k)`-sets, which has dimension `C(n, n - k) = C(n, k)`. -/
theorem span_range_containsVec_eq_top {j k : ℕ} (hjk : j ≤ k) (hn : Fintype.card α ≤ j + k) :
    Submodule.span ℝ (Set.range fun T : Set.powersetCard α j => T.val.containsVec k) = ⊤ := by
  rcases le_or_gt k (Fintype.card α) with hk | hk
  · refine eq_top_iff.mpr (le_trans (eq_top_iff.mp ?_)
      (span_range_containsVec_mono (i := Fintype.card α - k) (by omega) hjk))
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [finrank_span_range_containsVec (by omega) (by omega), Module.finrank_fintype_fun_eq_card,
      Set.powersetCard.fintypeCard, Nat.choose_symm hk]
  · have : IsEmpty (Set.powersetCard α k) := by
      rw [← Fintype.card_eq_zero_iff, Set.powersetCard.fintypeCard, Nat.choose_eq_zero_of_lt hk]
    exact eq_top_iff.mpr fun v _ => Subsingleton.elim v 0 ▸ Submodule.zero_mem _

end Finset

open Finset

namespace Set.powersetCard

variable {α : Type*} [Fintype α] [DecidableEq α] {t k : ℕ}

/-- Uniform containment counts are equivalent to the sample density sum identity on the
real span of the inclusion rows of all `t`-sets. This includes the empty sample. -/
theorem _root_.Finset.card_filter_subset_eq_iff_sum_eq_mul_sum
    (Y : Finset (powersetCard α k)) :
    (∀ T U : powersetCard α t, #{B ∈ Y | T.val ⊆ B.val} = #{B ∈ Y | U.val ⊆ B.val}) ↔
      ∀ f ∈ Submodule.span ℝ (Set.range fun T : powersetCard α t => T.val.containsVec k),
        ∑ B ∈ Y, f B = (#Y : ℝ) / Fintype.card (powersetCard α k) * ∑ B, f B := by
  by_cases hk : k ≤ Fintype.card α
  case neg =>
    have hY : Y = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun B _ => hk (le_card B)
    simp [hY]
  have hrowZero (htk : ¬ t ≤ k) (T : powersetCard α t) : T.val.containsVec k = 0 :=
    containsVec_eq_zero_of_lt_card (by simpa only [card_eq T] using lt_of_not_ge htk)
  constructor
  · intro h f hf
    induction hf using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨T, rfl⟩ := hg
      by_cases htk : t ≤ k
      · have hc := mul_choose_eq_of_card_filter_subset_eq htk (Y := Y) (fun U => h U T)
        have hne : ((Fintype.card α).choose k : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.choose_ne_zero_iff.mpr hk)
        simp only [containsVec_apply, sum_boole, card_filter_subset_val htk, fintypeCard]
        rw [div_mul_eq_mul_div, eq_div_iff hne]
        exact_mod_cast hc
      · dsimp only
        simp only [hrowZero htk T, Pi.zero_apply, sum_const_zero, mul_zero]
    | zero => simp
    | add f g _ _ hf hg =>
      simp only [Pi.add_apply, sum_add_distrib, hf, hg, mul_add]
    | smul a f _ hf =>
      simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, hf]
      rw [mul_left_comm a]
  · intro h T U
    have hamb : (∑ B, T.val.containsVec k B) = ∑ B, U.val.containsVec k B := by
      by_cases htk : t ≤ k
      · simp only [containsVec_apply, sum_boole, card_filter_subset_val htk]
      · simp only [hrowZero htk T, hrowZero htk U, Pi.zero_apply, sum_const_zero]
    have hT := h (T.val.containsVec k) (Submodule.subset_span ⟨T, rfl⟩)
    have hU := h (U.val.containsVec k) (Submodule.subset_span ⟨U, rfl⟩)
    rw [hamb] at hT
    have heq := hT.trans hU.symm
    simp only [containsVec_apply, sum_boole] at heq
    exact_mod_cast heq

end Set.powersetCard
