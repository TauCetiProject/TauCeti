/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Basic
public import TauCeti.Data.Option.Iterate
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Algebra.Module.Submodule.IteratedMap
import TauCeti.LinearAlgebra.Basis.OfTriangular
import TauCeti.LinearAlgebra.Dimension.CoordinateSubspace

/-!
# Bases that are triangular along strings

Let `F` and `E` be operators on a vector space `V` with a basis `b`. Suppose the index set is a
disjoint union of finite strings, on which partial maps `f` and `e` move one step down and one step
up, and let `φ i` and `ε i` be the numbers of steps below and above `i`. The basis is a *string
basis* if, up to a nonzero scalar, `F (b i)` is `b (f i)` plus a combination of vectors `b k` with
`ε k > ε i + 1`, if the same holds for `E`, `e` and `φ`, and if `F` and `E` shift the weight
`φ i - ε i` by `-2` and `2`.

The global basis of an integrable highest-weight module `V(λ)` over a quantized enveloping algebra
has these properties for the operators `Fᵢ` and `Eᵢ` of each simple root when the parameter is
generic (Kashiwara).

Let `N` be the span of the `b i` for `i` in a finite set `S`, and suppose that the sum `P` of the
subspaces `Fⁿ N` is stable under `E`. We prove that `P` is finite-dimensional, and that its
dimension is at most the size of every finite set `C ⊇ S` that is stable under `f`. No commutation
relation between `E` and `F` and no complete reducibility is used. The bound is one step in a proof
that the Demazure modules of `V(λ)` are spanned by parts of its global basis, a theorem of
Kashiwara.

The definition makes sense over every ring. The leading terms of the powers of `F`, and the
injectivity of `Fᵐ` on the span of the `b i` with `φ i ≥ m`, hold over a domain; the bound for the
dimension is over a division ring.

## Main definitions

* `Module.Basis.IsStringBasis`: string bases.

## Main results

* `Module.Basis.IsStringBasis.symm`: the definition is symmetric in `F` and `E`.
* `Module.Basis.IsStringBasis.F_pow_sub_mem`: the leading term of `Fᵐ (b i)`.
* `Module.Basis.IsStringBasis.exists_ε_eq_zero_and_iterate_eq_some_of_mem`: if `∑ Fⁿ N` is stable
  under `E`, for `N` the span of the `b i` with `i` in a set `S`, then `S` contains the upper end of
  the string of each of its elements.
* `Module.Basis.IsStringBasis.eq_zero_of_F_pow_eq_zero`: `Fᵐ` is injective on the span of the `b i`
  with `φ i ≥ m`.
* `Module.Basis.IsStringBasis.rank_iSup_map_pow_le`: the bound for the dimension of `∑ Fⁿ N`.

## References

* M. Kashiwara, *The crystal base and Littelmann's refined Demazure character formula*,
  Duke Math. J. 71 (1993), 839–858, §3.
-/

public section

open Module Submodule Module.End

namespace Module.Basis

variable {K V I : Type*} [Ring K] [AddCommGroup V] [Module K V]

/-- **String bases.** The partial maps `f` and `e` are inverse to each other, `f` lowers `φ` by one
and raises `ε` by one, and they are defined where `φ`, respectively `ε`, is not zero. Up to a
nonzero scalar `F (b i)` is `b (f i)` modulo the `b k` with `ε k > ε i + 1`, and `E (b i)` is
`b (e i)` modulo the `b k` with `φ k > φ i + 1`. The operators `F` and `E` shift the weight
`φ i - ε i` by `-2` and `2`. The condition on `φ (f i)` follows from the
others; it is included to keep the definition symmetric. -/
structure IsStringBasis (b : Basis I K V) (F E : End K V) (f e : I → Option I) (φ ε : I → ℕ) :
    Prop where
  f_eq_some_iff : ∀ {i j}, f i = some j ↔ e j = some i
  φ_of_f_eq_some : ∀ {i j}, f i = some j → φ i = φ j + 1
  ε_of_f_eq_some : ∀ {i j}, f i = some j → ε j = ε i + 1
  exists_f_eq_some : ∀ {i}, φ i ≠ 0 → ∃ j, f i = some j
  exists_e_eq_some : ∀ {i}, ε i ≠ 0 → ∃ j, e i = some j
  F_sub_mem : ∀ i, ∃ c : K, c ≠ 0 ∧
    F (b i) - c • (f i).elim 0 ⇑b ∈ span K (b '' {k | ε i + 1 < ε k})
  E_sub_mem : ∀ i, ∃ c : K, c ≠ 0 ∧
    E (b i) - c • (e i).elim 0 ⇑b ∈ span K (b '' {k | φ i + 1 < φ k})
  F_mem : ∀ i, F (b i) ∈ span K (b '' {k | (φ k : ℤ) - ε k = φ i - ε i - 2})
  E_mem : ∀ i, E (b i) ∈ span K (b '' {k | (φ k : ℤ) - ε k = φ i - ε i + 2})

namespace IsStringBasis

section Ring

variable {b : Basis I K V} {F E : End K V} {f e : I → Option I} {φ ε : I → ℕ}

/-- The definition is symmetric in the two operators. -/
protected theorem symm (h : IsStringBasis b F E f e φ ε) : IsStringBasis b E F e f ε φ where
  f_eq_some_iff := h.f_eq_some_iff.symm
  φ_of_f_eq_some hij := h.ε_of_f_eq_some (h.f_eq_some_iff.mpr hij)
  ε_of_f_eq_some hij := h.φ_of_f_eq_some (h.f_eq_some_iff.mpr hij)
  exists_f_eq_some := h.exists_e_eq_some
  exists_e_eq_some := h.exists_f_eq_some
  F_sub_mem := h.E_sub_mem
  E_sub_mem := h.F_sub_mem
  F_mem i := span_mono (Set.image_mono fun k hk => by
    simp only [Set.mem_ofPred_eq] at hk ⊢
    omega) (h.E_mem i)
  E_mem i := span_mono (Set.image_mono fun k hk => by
    simp only [Set.mem_ofPred_eq] at hk ⊢
    omega) (h.F_mem i)

variable (h : IsStringBasis b F E f e φ ε)
include h

/-! ### Images of `F` -/

/-- `F` maps the span of the `b k` with `ε k ≥ n` to the span of those with `ε k ≥ n + 1`. -/
theorem F_apply_mem_of_le {n : ℕ} {x : V} (hx : x ∈ span K (b '' {k | n ≤ ε k})) :
    F x ∈ span K (b '' {k | n + 1 ≤ ε k}) := by
  suffices hle : span K (b '' {k | n ≤ ε k}) ≤ (span K (b '' {k | n + 1 ≤ ε k})).comap F from
    mem_comap.mp (hle hx)
  rw [span_le]
  rintro _ ⟨i, hi, rfl⟩
  rw [Set.mem_ofPred_eq] at hi
  obtain ⟨c, -, hc⟩ := h.F_sub_mem i
  rw [SetLike.mem_coe, mem_comap, ← sub_add_cancel (F (b i)) (c • (f i).elim 0 ⇑b)]
  refine add_mem (span_mono (Set.image_mono fun k hk => ?_) hc) (smul_mem _ _ ?_)
  · rw [Set.mem_ofPred_eq] at hk ⊢
    omega
  · cases hfi : f i with
    | none => simp
    | some j => exact subset_span ⟨j, by simp [h.ε_of_f_eq_some hfi, hi], rfl⟩

/-- The image of `F` is contained in the span of the `b k` with `ε k ≠ 0`. -/
theorem F_apply_mem (x : V) : F x ∈ span K (b '' {k | ε k ≠ 0}) := by
  have hx : x ∈ span K (b '' {k | 0 ≤ ε k}) := by simp [b.span_eq]
  simpa only [zero_add, Nat.one_le_iff_ne_zero] using h.F_apply_mem_of_le hx

/-! ### Iterates -/

/-- Moving `m` steps down a string lowers `φ` by `m`. -/
theorem φ_of_iterate_eq_some {m : ℕ} {i j : I} (hj : Option.iterate f m i = some j) :
    φ j + m = φ i := by
  induction m generalizing j with
  | zero => rw [Option.iterate_zero, Option.some_inj] at hj; rw [hj, add_zero]
  | succ m ih =>
    rw [Option.iterate_succ', Option.bind_eq_some_iff] at hj
    obtain ⟨k, hk, hkj⟩ := hj
    have h1 := h.φ_of_f_eq_some hkj
    have h2 := ih hk
    omega

/-- Moving `m` steps down a string raises `ε` by `m`. -/
theorem ε_of_iterate_eq_some {m : ℕ} {i j : I} (hj : Option.iterate f m i = some j) :
    ε j = ε i + m := by
  induction m generalizing j with
  | zero => rw [Option.iterate_zero, Option.some_inj] at hj; rw [hj, add_zero]
  | succ m ih =>
    rw [Option.iterate_succ', Option.bind_eq_some_iff] at hj
    obtain ⟨k, hk, hkj⟩ := hj
    rw [h.ε_of_f_eq_some hkj, ih hk, add_assoc]

/-- One can move `m` steps down from `i` if `m ≤ φ i`. -/
theorem exists_iterate_eq_some {m : ℕ} {i : I} (hi : m ≤ φ i) :
    ∃ j, Option.iterate f m i = some j := by
  induction m with
  | zero => exact ⟨i, Option.iterate_zero f i⟩
  | succ m ih =>
    obtain ⟨k, hk⟩ := ih (by omega)
    have h1 := h.φ_of_iterate_eq_some hk
    obtain ⟨j, hj⟩ := h.exists_f_eq_some (i := k) (by omega)
    exact ⟨j, by rw [Option.iterate_succ', hk, Option.bind_some, hj]⟩

/-- The index `m` steps above a given one is unique. -/
theorem eq_of_iterate_eq_some {m : ℕ} {i j k : I} (hi : Option.iterate f m i = some k)
    (hj : Option.iterate f m j = some k) : i = j := by
  rw [Option.iterate_eq_some_iff_iterate_eq_some fun _ _ => h.f_eq_some_iff] at hi hj
  exact Option.some_inj.1 (hi.symm.trans hj)

/-- There are finitely many indices below the elements of a finite set. -/
theorem finite_setOf_iterate_eq_some {S : Set I} (hS : S.Finite) :
    {c | ∃ s ∈ S, ∃ n, Option.iterate f n s = some c}.Finite := by
  refine (hS.biUnion fun s _ => (Set.finite_Iic (φ s)).image fun n =>
    (Option.iterate f n s).getD s).subset ?_
  rintro c ⟨s, hs, n, hn⟩
  have := h.φ_of_iterate_eq_some hn
  exact Set.mem_biUnion hs ⟨n, Set.mem_Iic.2 (by omega), by simp [hn]⟩

/-- The index `m` steps below `i`, as an element of `I`, for `m ≤ φ i`. -/
private theorem iterate_eq_some_getD {m : ℕ} {i : I} (hi : m ≤ φ i) :
    Option.iterate f m i = some ((Option.iterate f m i).getD i) := by
  obtain ⟨j, hj⟩ := h.exists_iterate_eq_some hi
  rw [hj, Option.getD_some]

private theorem injOn_iterate (m : ℕ) :
    Set.InjOn (fun i => (Option.iterate f m i).getD i) {i | m ≤ φ i} := by
  intro i hi j hj hij
  rw [Set.mem_ofPred_eq] at hi hj
  beta_reduce at hij
  exact h.eq_of_iterate_eq_some (h.iterate_eq_some_getD hi)
    ((h.iterate_eq_some_getD hj).trans (congrArg some hij.symm))

/-- **The leading term of `Fᵐ (b i)`.** Up to a nonzero scalar, `Fᵐ (b i)` is the basis vector `m`
steps below `b i`, or zero if there is none, plus a combination of the `b k` with
`ε k > ε i + m`. -/
theorem F_pow_sub_mem [IsDomain K] (m : ℕ) (i : I) : ∃ c : K, c ≠ 0 ∧
    (F ^ m) (b i) - c • (Option.iterate f m i).elim 0 ⇑b ∈ span K (b '' {k | ε i + m < ε k}) := by
  induction m with
  | zero => exact ⟨1, one_ne_zero, by simp⟩
  | succ m ih =>
    obtain ⟨c, hc, hcF⟩ := ih
    have hF := h.F_apply_mem_of_le (n := ε i + m + 1)
      (by simpa only [Nat.lt_iff_add_one_le] using hcF)
    simp only [← Nat.lt_iff_add_one_le] at hF
    rw [pow_succ', mul_apply_eq_comp, Option.iterate_succ', ← add_assoc]
    cases hk : Option.iterate f m i with
    | none =>
      refine ⟨c, hc, ?_⟩
      simpa only [hk, Option.bind_none, Option.elim_none, smul_zero, sub_zero] using hF
    | some k =>
      obtain ⟨d, hd, hdF⟩ := h.F_sub_mem k
      rw [h.ε_of_iterate_eq_some hk] at hdF
      refine ⟨c * d, mul_ne_zero hc hd, ?_⟩
      have h2 := add_mem hF (smul_mem _ c hdF)
      rwa [hk, Option.elim_some, map_sub, map_smul, smul_sub, smul_smul,
        sub_add_sub_cancel] at h2

/-- If the sum of the images under the powers of `F` of the span of the `b s`, `s ∈ S`, is stable
under `E`, then `S` contains the upper end of the string of each of its elements. -/
theorem exists_ε_eq_zero_and_iterate_eq_some_of_mem [IsDomain K] {S : Set I}
    (hE : ∀ x ∈ ⨆ n : ℕ, (span K (b '' S)).map (F ^ n),
      E x ∈ ⨆ n : ℕ, (span K (b '' S)).map (F ^ n)) {s : I} (hs : s ∈ S) :
    ∃ t ∈ S, ε t = 0 ∧ ∃ n, Option.iterate f n t = some s := by
  obtain ⟨t, ht⟩ := h.symm.exists_iterate_eq_some (le_refl (ε s))
  have hεt : ε t = 0 := by have := h.symm.φ_of_iterate_eq_some ht; omega
  refine ⟨t, ?_, hεt, ε s,
    (Option.iterate_eq_some_iff_iterate_eq_some fun _ _ => h.f_eq_some_iff).2 ht⟩
  -- The coordinate of `E ^ ε s (b s)` at `t` is not zero.
  obtain ⟨c, hc, h1⟩ := h.symm.F_pow_sub_mem (ε s) s
  rw [ht, Option.elim_some, ← h.symm.ε_of_iterate_eq_some ht] at h1
  have h2 : b.repr ((E ^ ε s) (b s)) t = c := by
    rw [b.repr_apply_of_sub_smul_mem_span_image_apply_lt (fun k => OrderDual.toDual (φ k))
      (lt_irrefl _) (by simpa only [OrderDual.toDual_lt_toDual] using h1),
      Finsupp.single_eq_same, mul_one]
  -- A coordinate of a vector of the sum at an index with `ε = 0` comes from an element of `S`.
  have h3 : ⨆ n : ℕ, (span K (b '' S)).map (F ^ n) ≤ span K (b '' (S ∪ {k | ε k ≠ 0})) := by
    rw [← Submodule.sup_map_iSup_map_pow, Set.image_union, span_union]
    refine sup_le_sup_left ?_ _
    rintro _ ⟨x, -, rfl⟩
    exact h.F_apply_mem x
  have h4 : (E ^ ε s) (b s) ∈ span K (b '' (S ∪ {k | ε k ≠ 0})) :=
    h3 (pow_apply_mem_of_forall_mem _ hE _
      (mem_iSup_of_mem 0 ⟨b s, subset_span ⟨s, hs, rfl⟩, by simp⟩))
  have h5 := b.mem_span_image.1 h4 (Finsupp.mem_support_iff.2 (h2.trans_ne hc))
  exact h5.resolve_right fun h6 => h6 hεt

/-! ### Injectivity -/

/-- `Fᵐ` is injective on the span of the `b i` with `φ i ≥ m`. -/
theorem eq_zero_of_F_pow_eq_zero [IsDomain K] {m : ℕ} {x : V}
    (hx : x ∈ span K (b '' {i | m ≤ φ i})) (hF : (F ^ m) x = 0) : x = 0 := by
  choose c hc hcF using h.F_pow_sub_mem m
  -- The leading term has the smallest `ε`, so the indices are ranked by `ε` in the dual order.
  refine LinearMap.disjoint_ker.mp (b.disjoint_span_image_ker_of_sub_smul_mem_span_image_apply_lt
    (fun i => OrderDual.toDual (ε i)) (h.injOn_iterate m)
      (fun i _ => (IsRegular.of_ne_zero (hc i)).right) fun i hi => ?_) x hx hF
  have hi' := h.iterate_eq_some_getD hi
  have hi'' := hcF i
  rw [hi', Option.elim_some] at hi''
  simpa only [OrderDual.toDual_lt_toDual, h.ε_of_iterate_eq_some hi'] using hi''

/-- `F` is injective on the span of the `b i` with `φ i ≠ 0`. -/
theorem eq_zero_of_F_eq_zero [IsDomain K] {x : V} (hx : x ∈ span K (b '' {i | φ i ≠ 0}))
    (hF : F x = 0) : x = 0 :=
  h.eq_zero_of_F_pow_eq_zero (m := 1) (by simpa only [Nat.one_le_iff_ne_zero] using hx)
    (by rwa [pow_one])

/-- `E` is injective on the span of the `b i` with `ε i ≠ 0`. -/
theorem eq_zero_of_E_eq_zero [IsDomain K] {x : V} (hx : x ∈ span K (b '' {i | ε i ≠ 0}))
    (hE : E x = 0) : x = 0 :=
  h.symm.eq_zero_of_F_eq_zero hx hE

end Ring

/-! ### The dimension bound -/

section Bound

variable {K V I : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
  {b : Basis I K V} {F E : End K V} {f e : I → Option I} {φ ε : I → ℕ}
  {P : Submodule K V} {S C : Finset I}

/-- The projection to the span of the `b i` of weight `j`. -/
local notation "π[" j "]" => Basis.restrictProj b fun i => (φ i : ℤ) - ε i = j

variable (h : IsStringBasis b F E f e φ ε)
include h

private theorem proj_F_pow (j : ℤ) (m : ℕ) (x : V) :
    π[j] ((F ^ m) x) = (F ^ m) (π[j + 2 * m] x) := by
  have h1 := restrictProj_pow_apply_of_shift (w := fun i => (φ i : ℤ) - ε i) (d := -2)
    (fun i => by rw [← sub_eq_add_neg]; exact h.F_mem i) (j + 2 * m) m x
  rwa [show j + 2 * (m : ℤ) + m • (-2 : ℤ) = j by rw [nsmul_eq_mul]; ring] at h1

private theorem proj_E_pow (j : ℤ) (m : ℕ) (x : V) :
    π[j + 2 * m] ((E ^ m) x) = (E ^ m) (π[j] x) := by
  have h1 := restrictProj_pow_apply_of_shift (w := fun i => (φ i : ℤ) - ε i) h.E_mem j m x
  rwa [show m • (2 : ℤ) = 2 * m by rw [nsmul_eq_mul, mul_comm]] at h1

private theorem proj_F (j : ℤ) (x : V) : π[j] (F x) = F (π[j + 2] x) := by
  simpa only [Nat.cast_one, mul_one, pow_one] using h.proj_F_pow j 1 x

private theorem proj_E (j : ℤ) (x : V) : π[j + 2] (E x) = E (π[j] x) := by
  simpa only [Nat.cast_one, mul_one, pow_one] using h.proj_E_pow j 1 x

/-- The weight components of `∑ Fⁿ N` vanish for large weights, for `N` spanned by finitely many of
the `b i`. -/
private theorem exists_map_proj_eq_bot (S : Finset I) : ∃ J : ℤ, ∀ j, J < j →
    (⨆ n : ℕ, (span K (b '' S)).map (F ^ n)).map (π[j]) = ⊥ := by
  classical
  obtain ⟨J, hJ⟩ := (S.image fun i => (φ i : ℤ) - ε i).bddAbove
  refine ⟨J, fun j hj => ?_⟩
  rw [Submodule.map_iSup, iSup_eq_bot]
  intro n
  rw [map_span, map_span, span_eq_bot]
  rintro _ ⟨_, ⟨_, ⟨i, hi, rfl⟩, rfl⟩, rfl⟩
  have hiJ : (φ i : ℤ) - ε i ≤ J := hJ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hi))
  rw [h.proj_F_pow, restrictProj_basis, ite_eq_right (by omega), map_zero]

/-- For `j ≥ 0`, a vector of weight `j` in `P` that is a combination of the `b k` with `ε k ≠ 0` is
in the image under `F` of the component of `P` of weight `j + 2`. -/
private theorem mem_map_F (hF : ∀ x ∈ P, F x ∈ P) (hE : ∀ x ∈ P, E x ∈ P)
    {j : ℤ} [FiniteDimensional K (P.map (π[j + 2]))] (hj : 0 ≤ j) {x : V} (hx : x ∈ P)
    (hxj : π[j] x = x) (hxε : x ∈ span K (b '' {k | ε k ≠ 0})) :
    x ∈ (P.map (π[j + 2])).map F := by
  have hEF : ∀ y ∈ P.map (π[j + 2]), (E * F) y ∈ P.map (π[j + 2]) := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨E (F y), hE _ (hF _ hy), by rw [h.proj_E, h.proj_F, mul_apply_eq_comp]⟩
  have hinj : Function.Injective ((E * F).restrict hEF) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨_, y, hy, rfl⟩ h0
    rw [Subtype.ext_iff, LinearMap.coe_restrict_apply, mul_apply_eq_comp,
      ZeroMemClass.coe_zero] at h0
    refine Subtype.ext (h.eq_zero_of_F_eq_zero (span_mono (Set.image_mono fun k hk => ?_)
      (b.restrictProj_mem y)) (h.eq_zero_of_E_eq_zero (h.F_apply_mem _) h0))
    simp only [Set.mem_ofPred_eq] at hk ⊢
    omega
  obtain ⟨⟨y, hy⟩, hyx⟩ := (LinearMap.injective_iff_surjective.mp hinj)
    ⟨E x, ⟨E x, hE x hx, by rw [h.proj_E, hxj]⟩⟩
  rw [Subtype.ext_iff, LinearMap.coe_restrict_apply, mul_apply_eq_comp] at hyx
  refine ⟨y, hy, ?_⟩
  exact sub_eq_zero.mp (h.eq_zero_of_E_eq_zero (sub_mem (h.F_apply_mem y) hxε)
    (by rw [map_sub, hyx, sub_self]))

/-- The component of `P` of weight `j ≥ 0` is contained in the sum of the span of the `b i` of
weight `j` at the top of their strings and the image under `F` of the component of weight
`j + 2`. -/
private theorem map_proj_le_sup (hF : ∀ x ∈ P, F x ∈ P)
    (hE : ∀ x ∈ P, E x ∈ P) (hS : ∀ i ∈ S, b i ∈ P) (hle : P ≤ span K (b '' S) ⊔ P.map F)
    (hSC : S ⊆ C) {j : ℤ} [FiniteDimensional K (P.map (π[j + 2]))] (hj : 0 ≤ j) :
    P.map (π[j]) ≤
      span K (b '' (C.filter fun i => (φ i : ℤ) - ε i = j ∧ ε i = 0 : Finset I)) ⊔
        (P.map (π[j + 2])).map F := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, hy, _, ⟨z, hz, rfl⟩, rfl⟩ := mem_sup.mp (hle hx)
  rw [map_add, h.proj_F]
  refine add_mem ?_ (mem_sup_right ⟨_, ⟨z, hz, rfl⟩, rfl⟩)
  suffices hsp : span K (b '' S) ≤
      (span K (b '' (C.filter fun i => (φ i : ℤ) - ε i = j ∧ ε i = 0 : Finset I)) ⊔
        (P.map (π[j + 2])).map F).comap (π[j]) from hsp hy
  rw [span_le]
  rintro _ ⟨i, hi, rfl⟩
  rw [SetLike.mem_coe, mem_comap, restrictProj_basis]
  split_ifs with hij
  · by_cases h0 : ε i = 0
    · exact mem_sup_left (subset_span
        ⟨i, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hSC hi, hij, h0⟩), rfl⟩)
    · exact mem_sup_right (h.mem_map_F hF hE hj (hS i hi)
        (by rw [restrictProj_basis, ite_eq_left hij]) (subset_span ⟨i, h0, rfl⟩))
  · exact zero_mem _

/-- In a finite set of indices that is stable under `f`, moving `m` steps down embeds the indices of
weight `j + 2 * m` into those of weight `j` with `ε i ≥ m`, for `j ≥ -m`. -/
private theorem card_filter_add_two_mul_le (hC : ∀ i ∈ C, ∀ j, f i = some j → j ∈ C) {j : ℤ} {m : ℕ}
    (hj : 0 ≤ j + m) :
    (C.filter fun i => (φ i : ℤ) - ε i = j + 2 * m).card ≤
      (C.filter fun i => (φ i : ℤ) - ε i = j ∧ m ≤ ε i).card := by
  have hCm (n : ℕ) {i k : I} (hi : i ∈ C) (hk : Option.iterate f n i = some k) : k ∈ C := by
    induction n generalizing k with
    | zero => rw [Option.iterate_zero, Option.some_inj] at hk; exact hk ▸ hi
    | succ n ih =>
      rw [Option.iterate_succ', Option.bind_eq_some_iff] at hk
      obtain ⟨l, hl, hlk⟩ := hk
      exact hC l (ih hl) k hlk
  refine Finset.card_le_card_of_injOn (fun i => (Option.iterate f m i).getD i) (fun i hi => ?_)
    ((h.injOn_iterate m).mono fun i hi => ?_)
  · simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hi ⊢
    have hi' := h.iterate_eq_some_getD (m := m) (i := i) (by omega)
    have h1 := h.φ_of_iterate_eq_some hi'
    have h2 := h.ε_of_iterate_eq_some hi'
    exact ⟨hCm m hi.1 hi', by omega, by omega⟩
  · simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hi ⊢
    omega

/-- For `j ≥ 0`, in a finite set of indices that is stable under `f` there are at least as many
indices of weight `j` as there are of weight `j` at the top of their strings and of weight `j + 2`
together. -/
private theorem card_add_card_le (hC : ∀ i ∈ C, ∀ j, f i = some j → j ∈ C) {j : ℤ} (hj : 0 ≤ j) :
    (C.filter fun i => (φ i : ℤ) - ε i = j ∧ ε i = 0).card +
      (C.filter fun i => (φ i : ℤ) - ε i = j + 2).card ≤
        (C.filter fun i => (φ i : ℤ) - ε i = j).card := by
  have h2 := h.card_filter_add_two_mul_le hC (j := j) (m := 1) (by omega)
  simp only [Nat.cast_one, mul_one, Nat.one_le_iff_ne_zero] at h2
  rw [← Finset.card_filter_add_card_filter_not (s := C.filter fun i => (φ i : ℤ) - ε i = j)
    fun i => ε i = 0, Finset.filter_filter, Finset.filter_filter]
  exact Nat.add_le_add_left h2 _

/-- The dimension of the weight component of `P` of weight `j ≥ 0`. -/
private theorem rank_proj_le {J : ℤ} (hJ : ∀ j, J < j → P.map (π[j]) = ⊥)
    (hF : ∀ x ∈ P, F x ∈ P) (hE : ∀ x ∈ P, E x ∈ P) (hS : ∀ i ∈ S, b i ∈ P)
    (hle : P ≤ span K (b '' S) ⊔ P.map F) (hSC : S ⊆ C)
    (hC : ∀ i ∈ C, ∀ j, f i = some j → j ∈ C) {j : ℤ} (hj : 0 ≤ j) :
    Module.rank K (P.map (π[j])) ≤ (C.filter fun i => (φ i : ℤ) - ε i = j).card := by
  classical
  -- Descending induction on the weight.
  obtain ⟨n, hn⟩ : ∃ n : ℕ, J < j + 2 * n := ⟨(J + 1 - j).toNat, by omega⟩
  induction n generalizing j with
  | zero =>
    rw [hJ j (by push_cast at hn; omega), rank_bot]
    exact zero_le
  | succ n ih =>
    have h0 := ih (j := j + 2) (by omega) (by push_cast at hn; omega)
    have : FiniteDimensional K (P.map (π[j + 2])) :=
      Module.rank_lt_aleph0_iff.mp (h0.trans_lt Cardinal.natCast_lt_aleph0)
    have h1 : Module.rank K (span K (b '' (C.filter fun i => (φ i : ℤ) - ε i = j ∧ ε i = 0 :
        Finset I))) ≤ (C.filter fun i => (φ i : ℤ) - ε i = j ∧ ε i = 0).card := by
      rw [← Finset.coe_image]
      exact (rank_span_finset_le _).trans (Nat.cast_le.mpr Finset.card_image_le)
    calc Module.rank K (P.map (π[j]))
        ≤ _ := Submodule.rank_mono (h.map_proj_le_sup hF hE hS hle hSC hj)
      _ ≤ _ := Submodule.rank_add_le_rank_add_rank _ _
      _ ≤ _ := add_le_add h1 ((rank_map_le F _).trans h0)
      _ ≤ _ := by exact_mod_cast h.card_add_card_le hC hj

/-- The dimension of the weight component of `P` of weight `-m ≤ 0`. -/
private theorem rank_proj_neg_le {J : ℤ} (hJ : ∀ j, J < j → P.map (π[j]) = ⊥)
    (hF : ∀ x ∈ P, F x ∈ P) (hE : ∀ x ∈ P, E x ∈ P) (hS : ∀ i ∈ S, b i ∈ P)
    (hle : P ≤ span K (b '' S) ⊔ P.map F) (hSC : S ⊆ C)
    (hC : ∀ i ∈ C, ∀ j, f i = some j → j ∈ C) (m : ℕ) :
    Module.rank K (P.map (π[-m])) ≤ (C.filter fun i => (φ i : ℤ) - ε i = -m).card := by
  classical
  have hmaps : ∀ x ∈ P.map (π[-m]), (E ^ m) x ∈ P.map (π[m]) := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨(E ^ m) x, pow_apply_mem_of_forall_mem m hE x hx, ?_⟩
    have h1 := h.proj_E_pow (-m) m x
    rwa [show -(m : ℤ) + 2 * m = m by ring] at h1
  have hinj : Function.Injective ((E ^ m).restrict hmaps) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨_, y, hy, rfl⟩ h0
    rw [Subtype.ext_iff, LinearMap.coe_restrict_apply, ZeroMemClass.coe_zero] at h0
    refine Subtype.ext (h.symm.eq_zero_of_F_pow_eq_zero (span_mono (Set.image_mono fun k hk => ?_)
      (b.restrictProj_mem y)) h0)
    simp only [Set.mem_ofPred_eq] at hk ⊢
    omega
  refine (LinearMap.rank_le_of_injective _ hinj).trans
    ((h.rank_proj_le hJ hF hE hS hle hSC hC (Int.natCast_nonneg m)).trans ?_)
  have h1 := h.card_filter_add_two_mul_le hC (j := -m) (m := m) (by omega)
  rw [show -(m : ℤ) + 2 * m = m by ring] at h1
  exact Nat.cast_le.mpr (h1.trans (Finset.card_le_card
    (Finset.monotone_filter_right C fun i _ hi => hi.1)))

/-- **Dimension bound.** Let `b` be a string basis for `F`, `E`, let `N` be the span of the `b i`
for `i` in a finite set `S`, and suppose that `P = ∑ Fⁿ N` is stable under `E`. Then `P` is
finite-dimensional, and its dimension is at most the size of every finite set `C ⊇ S` that is stable
under `f`. -/
theorem rank_iSup_map_pow_le (hSC : S ⊆ C) (hC : ∀ i ∈ C, ∀ j, f i = some j → j ∈ C)
    (hE : ∀ x ∈ ⨆ n : ℕ, (span K (b '' S)).map (F ^ n),
      E x ∈ ⨆ n : ℕ, (span K (b '' S)).map (F ^ n)) :
    Module.rank K (⨆ n : ℕ, (span K (b '' S)).map (F ^ n) : Submodule K V) ≤ C.card := by
  classical
  have hP := Submodule.sup_map_iSup_map_pow F (span K (b '' (S : Set I)))
  obtain ⟨J, hJ⟩ := h.exists_map_proj_eq_bot S
  generalize ⨆ n : ℕ, (span K (b '' (S : Set I))).map (F ^ n) = P at hE hP hJ ⊢
  have hF : ∀ x ∈ P, F x ∈ P := fun x hx =>
    hP.le (mem_sup_right (mem_map_of_mem hx))
  have hS : ∀ i ∈ S, b i ∈ P := fun i hi =>
    hP.le (mem_sup_left (subset_span ⟨i, hi, rfl⟩))
  refine b.rank_le_card_of_rank_map_restrictProj_le (w := fun i => (φ i : ℤ) - ε i) fun j => ?_
  rcases le_total 0 j with hj | hj
  · exact h.rank_proj_le hJ hF hE hS hP.ge hSC hC hj
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr hj)
    obtain rfl : j = -m := by omega
    exact h.rank_proj_neg_le hJ hF hE hS hP.ge hSC hC m

end Bound

end IsStringBasis

end Module.Basis
