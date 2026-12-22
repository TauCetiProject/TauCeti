/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Basic
public import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Int.Interval

/-!
# Bases that are triangular along strings

Let `F` and `E` be operators on a vector space `V` with a basis `b`. Suppose the index set is a
disjoint union of finite strings, on which partial maps `f` and `e` move one step down and one step
up, and let `φ i` and `ε i` be the numbers of steps below and above `i`. The basis is a *string
basis* if, up to a nonzero scalar, `F (b i)` is `b (f i)` plus a combination of vectors `b k` with
`ε k > ε i + 1`, if the same holds for `E`, `e` and `φ`, and if `F` and `E` shift the weight
`φ i - ε i` by `-2` and `2`.

The global basis of an integrable module over a quantized enveloping algebra has these properties
for the operators `Fᵢ` and `Eᵢ` of each simple root when the parameter is generic (Kashiwara).

Let `N` be the span of the `b i` for `i` in a finite set `S`, and suppose that the sum `P` of the
subspaces `Fⁿ N` is stable under `E`. We prove that `P` is finite-dimensional, and that its
dimension is at most the size of every finite set `C ⊇ S` that is stable under `f`. No commutation
relation between `E` and `F` and no complete reducibility is used. The bound is one step in a proof
that the Demazure modules of an integrable module are spanned by parts of its global basis, a
theorem of Kashiwara.

## Main definitions

* `Module.Basis.IsStringBasis`: string bases.

## Main results

* `Module.Basis.IsStringBasis.symm`: the definition is symmetric in `F` and `E`.
* `Module.Basis.IsStringBasis.rank_iSup_map_pow_le`: the bound for the dimension of `∑ Fⁿ N`.

## References

* M. Kashiwara, *The crystal base and Littelmann's refined Demazure character formula*,
  Duke Math. J. 71 (1993), 839–858, §3.
-/

public section

open Module Submodule

namespace Module.Basis

variable {K V I : Type*} [Field K] [AddCommGroup V] [Module K V]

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

/-! ### Injectivity from leading terms -/

/-- A linear map is injective on the span of the `b i`, `i ∈ T`, if on these vectors it has leading
terms `b (g i)` for the order given by `ψ`, where `g` is injective on `T` and shifts `ψ` by `m`. -/
private theorem eq_zero_of_leading {A : End K V} {T : Set I} {g : I → I} {ψ : I → ℕ} {m : ℕ}
    (hg : Set.InjOn g T) (hψ : ∀ i ∈ T, ψ (g i) = ψ i + m)
    (hA : ∀ i ∈ T, ∃ c : K, c ≠ 0 ∧ A (b i) - c • b (g i) ∈ span K (b '' {k | ψ i + m < ψ k}))
    {x : V} (hx : x ∈ span K (b '' T)) (hAx : A x = 0) : x = 0 := by
  classical
  by_contra hne
  have hT : ∀ i ∈ (b.repr x).support, i ∈ T := fun i hi => (b.mem_span_image.mp hx) hi
  obtain ⟨i, hi, hmin⟩ := (b.repr x).support.exists_min_image ψ
    (Finsupp.support_nonempty_iff.mpr (by simpa using hne))
  choose! c hc hcA using hA
  have hcoord (k : I) (hk : k ∈ (b.repr x).support) :
      b.repr (A (b k)) (g i) = if k = i then c i else 0 := by
    have h1 : b.repr (A (b k) - c k • b (g k)) (g i) = 0 := by
      by_contra h0
      have h2 : ψ k + m < ψ (g i) :=
        (b.mem_span_image.mp (hcA k (hT k hk))) (Finsupp.mem_support_iff.mpr h0)
      have := hψ i (hT i hi)
      have := hmin k hk
      omega
    rw [← b.coord_apply, map_sub, sub_eq_zero, coord_apply, coord_apply] at h1
    rw [h1]
    rcases eq_or_ne k i with rfl | hki
    · simp
    · have : g k ≠ g i := fun h => hki (hg (hT k hk) (hT i hi) h)
      simp [hki, this]
  have h0 : b.repr (A x) (g i) = b.repr x i * c i := by
    conv_lhs => rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum]
    rw [← b.coord_apply, map_sum, map_sum]
    have h1 (k : I) (hk : k ∈ (b.repr x).support) : b.coord (g i) (A (b.repr x k • b k)) =
        if k = i then b.repr x i * c i else 0 := by
      rw [map_smul, map_smul, coord_apply, hcoord k hk, smul_eq_mul]
      split_ifs with hki <;> simp [hki]
    rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq', ite_eq_left hi]
  rw [hAx, map_zero, zero_apply] at h0
  exact mul_ne_zero (Finsupp.mem_support_iff.mp hi) (hc i (hT i hi)) h0.symm

variable (h : IsStringBasis b F E f e φ ε)
include h

/-- `F` is injective on the span of the `b i` with `φ i ≠ 0`. -/
theorem eq_zero_of_F_eq_zero {x : V} (hx : x ∈ span K (b '' {i | φ i ≠ 0})) (hF : F x = 0) :
    x = 0 := by
  have hg (i : I) (hi : φ i ≠ 0) : f i = some ((f i).getD i) := by
    obtain ⟨j, hj⟩ := h.exists_f_eq_some hi
    simp [hj]
  refine eq_zero_of_leading (A := F) (g := fun i => (f i).getD i) (ψ := ε) (m := 1)
    (fun i hi j hj hij => ?_) (fun i hi => h.ε_of_f_eq_some (hg i hi)) (fun i hi => ?_) hx hF
  · have h1 := h.f_eq_some_iff.mp (hg i hi)
    have h2 := h.f_eq_some_iff.mp (hg j hj)
    simp only at hij
    rw [hij, h2] at h1
    exact (Option.some_injective _ h1).symm
  · obtain ⟨c, hc, hcF⟩ := h.F_sub_mem i
    refine ⟨c, hc, ?_⟩
    rw [hg i hi] at hcF
    simpa using hcF

/-- `E` is injective on the span of the `b i` with `ε i ≠ 0`. -/
theorem eq_zero_of_E_eq_zero {x : V} (hx : x ∈ span K (b '' {i | ε i ≠ 0})) (hE : E x = 0) :
    x = 0 :=
  h.symm.eq_zero_of_F_eq_zero hx hE

/-- The image of `F` is contained in the span of the `b k` with `ε k ≠ 0`. -/
theorem F_apply_mem (x : V) : F x ∈ span K (b '' {k | ε k ≠ 0}) := by
  suffices hle : (⊤ : Submodule K V) ≤ (span K (b '' {k | ε k ≠ 0})).comap F from hle mem_top
  rw [← b.span_eq, span_le]
  rintro _ ⟨i, rfl⟩
  obtain ⟨c, -, hc⟩ := h.F_sub_mem i
  rw [SetLike.mem_coe, mem_comap, ← sub_add_cancel (F (b i)) (c • (f i).elim 0 ⇑b)]
  refine add_mem (span_mono (Set.image_mono fun k hk => ?_) hc) (smul_mem _ _ ?_)
  · simp only [Set.mem_ofPred_eq] at hk ⊢
    omega
  · cases hfi : f i with
    | none => simp
    | some j => exact subset_span ⟨j, by simp [h.ε_of_f_eq_some hfi], rfl⟩

/-- `F` maps the span of the `b k` with `ε k > n` to the span of those with `ε k > n + 1`. -/
private theorem F_mem_of_lt {n : ℕ} {x : V} (hx : x ∈ span K (b '' {k | n < ε k})) :
    F x ∈ span K (b '' {k | n + 1 < ε k}) := by
  suffices hle : span K (b '' {k | n < ε k}) ≤ (span K (b '' {k | n + 1 < ε k})).comap F from hle hx
  rw [span_le]
  rintro _ ⟨i, hi, rfl⟩
  simp only [Set.mem_ofPred_eq] at hi
  obtain ⟨c, -, hc⟩ := h.F_sub_mem i
  rw [SetLike.mem_coe, mem_comap, ← sub_add_cancel (F (b i)) (c • (f i).elim 0 ⇑b)]
  refine add_mem (span_mono (Set.image_mono fun k hk => ?_) hc) (smul_mem _ _ ?_)
  · simp only [Set.mem_ofPred_eq] at hk ⊢
    omega
  · cases hfi : f i with
    | none => simp
    | some j => exact subset_span ⟨j, by simp [h.ε_of_f_eq_some hfi, hi], rfl⟩

/-! ### Iterates -/

omit h in
/-- One step down, or the identity at the end of a string. -/
private abbrev step (f : I → Option I) (i : I) : I := (f i).getD i

private theorem f_eq_some_step {i : I} (hi : φ i ≠ 0) : f i = some (step f i) := by
  obtain ⟨j, hj⟩ := h.exists_f_eq_some hi
  simp [step, hj]

private theorem φ_iterate {m : ℕ} {i : I} (hi : m ≤ φ i) : φ ((step f)^[m] i) + m = φ i := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 := ih (by omega)
    have h2 := h.φ_of_f_eq_some (h.f_eq_some_step (i := (step f)^[m] i) (by omega))
    rw [Function.iterate_succ_apply']
    omega

private theorem ε_iterate {m : ℕ} {i : I} (hi : m ≤ φ i) : ε ((step f)^[m] i) = ε i + m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 := h.φ_iterate (m := m) (i := i) (by omega)
    have h2 := h.ε_of_f_eq_some (h.f_eq_some_step (i := (step f)^[m] i) (by omega))
    rw [Function.iterate_succ_apply', h2, ih (by omega), add_assoc]

private theorem injOn_iterate (m : ℕ) : Set.InjOn (step f)^[m] {i | m ≤ φ i} := by
  induction m with
  | zero => exact Function.injective_id.injOn
  | succ m ih =>
    intro i hi j hj hij
    simp only [Set.mem_ofPred_eq] at hi hj
    refine ih (show m ≤ φ i by omega) (show m ≤ φ j by omega) ?_
    have hi' := h.φ_iterate (m := m) (i := i) (by omega)
    have hj' := h.φ_iterate (m := m) (i := j) (by omega)
    have h1 := h.f_eq_some_iff.mp (h.f_eq_some_step (i := (step f)^[m] i) (by omega))
    have h2 := h.f_eq_some_iff.mp (h.f_eq_some_step (i := (step f)^[m] j) (by omega))
    simp only [Function.iterate_succ_apply'] at hij
    rw [hij, h2] at h1
    exact (Option.some_injective _ h1).symm

/-- The leading term of `Fᵐ (b i)`. -/
private theorem F_pow_sub_mem (m : ℕ) {i : I} (hi : m ≤ φ i) : ∃ c : K, c ≠ 0 ∧
    (F ^ m) (b i) - c • b ((step f)^[m] i) ∈ span K (b '' {k | ε i + m < ε k}) := by
  induction m with
  | zero => exact ⟨1, one_ne_zero, by simp⟩
  | succ m ih =>
    obtain ⟨c, hc, hcF⟩ := ih (by omega)
    have h1 := h.φ_iterate (m := m) (i := i) (by omega)
    obtain ⟨d, hd, hdF⟩ := h.F_sub_mem ((step f)^[m] i)
    rw [h.f_eq_some_step (by omega), h.ε_iterate (by omega)] at hdF
    refine ⟨c * d, mul_ne_zero hc hd, ?_⟩
    have h2 := add_mem (h.F_mem_of_lt hcF) (smul_mem _ c hdF)
    rw [map_sub, map_smul, smul_sub, smul_smul, sub_add_sub_cancel] at h2
    rw [pow_succ', Function.iterate_succ_apply', ← add_assoc]
    exact h2

/-- `Fᵐ` is injective on the span of the `b i` with `φ i ≥ m`. -/
theorem eq_zero_of_F_pow_eq_zero {m : ℕ} {x : V} (hx : x ∈ span K (b '' {i | m ≤ φ i}))
    (hF : (F ^ m) x = 0) : x = 0 :=
  eq_zero_of_leading (h.injOn_iterate m) (fun _ hi => h.ε_iterate hi)
    (fun _ hi => h.F_pow_sub_mem m hi) hx hF

/-! ### Weight components -/

omit h in
/-- The projection to the span of the `b i` of weight `j`. -/
private noncomputable def proj (b : Basis I K V) (φ ε : I → ℕ) (j : ℤ) : End K V :=
  b.constr K fun i => if (φ i : ℤ) - ε i = j then b i else 0

omit h in
private theorem proj_basis (j : ℤ) (i : I) :
    proj b φ ε j (b i) = if (φ i : ℤ) - ε i = j then b i else 0 :=
  b.constr_basis _ _ _

omit h in
private theorem proj_of_mem {j m : ℤ} {x : V}
    (hx : x ∈ span K (b '' {k | (φ k : ℤ) - ε k = m})) :
    proj b φ ε j x = if m = j then x else 0 := by
  have : Set.EqOn (proj b φ ε j) (if m = j then LinearMap.id else 0 : End K V)
      (b '' {k | (φ k : ℤ) - ε k = m}) := by
    rintro _ ⟨k, hk, rfl⟩
    rw [Set.mem_ofPred_eq] at hk
    rw [proj_basis, hk]
    split_ifs <;> rfl
  rw [LinearMap.eqOn_span this hx]
  split_ifs <;> rfl

omit h in
private theorem repr_proj (j : ℤ) (x : V) (i : I) :
    b.repr (proj b φ ε j x) i = if (φ i : ℤ) - ε i = j then b.repr x i else 0 := by
  classical
  have : b.coord i ∘ₗ proj b φ ε j = if (φ i : ℤ) - ε i = j then b.coord i else 0 := by
    refine b.ext fun k => ?_
    rcases eq_or_ne k i with rfl | hki
    · by_cases hk : (φ k : ℤ) - ε k = j <;> simp [proj_basis, hk]
    · by_cases hk : (φ k : ℤ) - ε k = j <;> by_cases hi : (φ i : ℤ) - ε i = j <;>
        simp [proj_basis, hk, hi, hki]
  have h2 := LinearMap.congr_fun this x
  rw [LinearMap.comp_apply, coord_apply] at h2
  rw [h2]
  split_ifs <;> simp

omit h in
private theorem proj_mem (j : ℤ) (x : V) :
    proj b φ ε j x ∈ span K (b '' {k | (φ k : ℤ) - ε k = j}) := by
  refine b.mem_span_image.mpr fun i hi => ?_
  by_contra hij
  have hij' : ¬ (φ i : ℤ) - ε i = j := hij
  exact Finsupp.mem_support_iff.mp hi (by rw [repr_proj, ite_eq_right hij'])

private theorem proj_F (j : ℤ) (x : V) : proj b φ ε j (F x) = F (proj b φ ε (j + 2) x) := by
  suffices heq : proj b φ ε j ∘ₗ F = F ∘ₗ proj b φ ε (j + 2) from LinearMap.congr_fun heq x
  refine b.ext fun i => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, proj_basis, proj_of_mem (h.F_mem i)]
  by_cases hi : (φ i : ℤ) - ε i = j + 2
  · rw [ite_eq_left hi, ite_eq_left (by omega)]
  · rw [ite_eq_right hi, ite_eq_right (by omega), map_zero]

private theorem proj_E (j : ℤ) (x : V) : proj b φ ε (j + 2) (E x) = E (proj b φ ε j x) := by
  suffices heq : proj b φ ε (j + 2) ∘ₗ E = E ∘ₗ proj b φ ε j from LinearMap.congr_fun heq x
  refine b.ext fun i => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, proj_basis, proj_of_mem (h.E_mem i)]
  by_cases hi : (φ i : ℤ) - ε i = j
  · rw [ite_eq_left hi, ite_eq_left (by omega)]
  · rw [ite_eq_right hi, ite_eq_right (by omega), map_zero]

private theorem proj_E_pow (j : ℤ) (m : ℕ) (x : V) :
    proj b φ ε (j + 2 * m) ((E ^ m) x) = (E ^ m) (proj b φ ε j x) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ← ih, ← h.proj_E]
    congr 2
    push_cast
    ring

private theorem proj_F_pow (j : ℤ) (m : ℕ) (x : V) :
    proj b φ ε j ((F ^ m) x) = (F ^ m) (proj b φ ε (j + 2 * m) x) := by
  induction m generalizing j with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, h.proj_F, ih,
      show j + 2 + 2 * (m : ℤ) = j + 2 * ((m + 1 : ℕ) : ℤ) by push_cast; ring]

/-! ### The dimension bound -/

section Bound

variable {P : Submodule K V} {S C : Finset I}

/-- The weight components of `∑ Fⁿ N` vanish for large weights, for `N` spanned by finitely many of
the `b i`. -/
private theorem exists_map_proj_eq_bot (S : Finset I) : ∃ J : ℤ, ∀ j, J < j →
    (⨆ n : ℕ, (span K (b '' S)).map (F ^ n)).map (proj b φ ε j) = ⊥ := by
  classical
  obtain ⟨J, hJ⟩ := (S.image fun i => (φ i : ℤ) - ε i).bddAbove
  refine ⟨J, fun j hj => ?_⟩
  rw [Submodule.map_iSup, iSup_eq_bot]
  intro n
  rw [map_span, map_span, span_eq_bot]
  rintro _ ⟨_, ⟨_, ⟨i, hi, rfl⟩, rfl⟩, rfl⟩
  have hiJ : (φ i : ℤ) - ε i ≤ J := hJ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hi))
  rw [h.proj_F_pow, proj_basis, ite_eq_right (by omega), map_zero]

/-- For `j ≥ 0`, a vector of weight `j` in `P` that is a combination of the `b k` with `ε k ≠ 0` is
the image under `F` of a vector of `P`. -/
private theorem mem_map_F (hF : ∀ x ∈ P, F x ∈ P) (hE : ∀ x ∈ P, E x ∈ P)
    {j : ℤ} [FiniteDimensional K (P.map (proj b φ ε (j + 2)))] (hj : 0 ≤ j) {x : V} (hx : x ∈ P)
    (hxj : proj b φ ε j x = x) (hxε : x ∈ span K (b '' {k | ε k ≠ 0})) :
    x ∈ (P.map (proj b φ ε (j + 2))).map F := by
  have hEF : ∀ y ∈ P.map (proj b φ ε (j + 2)), (E * F) y ∈ P.map (proj b φ ε (j + 2)) := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨E (F y), hE _ (hF _ hy), by rw [h.proj_E, h.proj_F, mul_apply_eq_comp]⟩
  have hinj : Function.Injective ((E * F).restrict hEF) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨_, y, hy, rfl⟩ h0
    refine Subtype.ext (h.eq_zero_of_F_eq_zero (span_mono (Set.image_mono fun k hk => ?_)
      (proj_mem (j + 2) y)) (h.eq_zero_of_E_eq_zero (h.F_apply_mem _) (congrArg Subtype.val h0)))
    simp only [Set.mem_ofPred_eq] at hk ⊢
    omega
  obtain ⟨⟨y, hy⟩, hyx⟩ := (LinearMap.injective_iff_surjective.mp hinj)
    ⟨E x, ⟨E x, hE x hx, by rw [h.proj_E, hxj]⟩⟩
  have hyx' : E (F y) = E x := congrArg Subtype.val hyx
  refine ⟨y, hy, ?_⟩
  exact sub_eq_zero.mp (h.eq_zero_of_E_eq_zero (sub_mem (h.F_apply_mem y) hxε)
    (by rw [map_sub, hyx', sub_self]))

/-- The component of `P` of weight `j ≥ 0` is contained in the sum of the span of the `b i` of
weight `j` at the top of their strings and the image under `F` of the component of weight
`j + 2`. -/
private theorem map_proj_le_sup (hF : ∀ x ∈ P, F x ∈ P)
    (hE : ∀ x ∈ P, E x ∈ P) (hS : ∀ i ∈ S, b i ∈ P) (hle : P ≤ span K (b '' S) ⊔ P.map F)
    (hSC : S ⊆ C) {j : ℤ} [FiniteDimensional K (P.map (proj b φ ε (j + 2)))] (hj : 0 ≤ j) :
    P.map (proj b φ ε j) ≤
      span K (b '' (C.filter fun i => (φ i : ℤ) - ε i = j ∧ ε i = 0 : Finset I)) ⊔
        (P.map (proj b φ ε (j + 2))).map F := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, hy, _, ⟨z, hz, rfl⟩, rfl⟩ := mem_sup.mp (hle hx)
  rw [map_add, h.proj_F]
  refine add_mem ?_ (mem_sup_right ⟨_, ⟨z, hz, rfl⟩, rfl⟩)
  suffices hsp : span K (b '' S) ≤
      (span K (b '' (C.filter fun i => (φ i : ℤ) - ε i = j ∧ ε i = 0 : Finset I)) ⊔
        (P.map (proj b φ ε (j + 2))).map F).comap (proj b φ ε j) from hsp hy
  rw [span_le]
  rintro _ ⟨i, hi, rfl⟩
  rw [SetLike.mem_coe, mem_comap, proj_basis]
  split_ifs with hij
  · by_cases h0 : ε i = 0
    · exact mem_sup_left (subset_span
        ⟨i, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hSC hi, hij, h0⟩), rfl⟩)
    · exact mem_sup_right (h.mem_map_F hF hE hj (hS i hi) (by rw [proj_basis, ite_eq_left hij])
        (subset_span ⟨i, h0, rfl⟩))
  · exact zero_mem _

/-- For `j ≥ 0`, in a finite set of indices that is stable under `f` there are at least as many
indices of weight `j` as there are of weight `j` at the top of their strings and of weight `j + 2`
together. -/
private theorem card_add_card_le (hC : ∀ i ∈ C, ∀ j, f i = some j → j ∈ C) {j : ℤ} (hj : 0 ≤ j) :
    (C.filter fun i => (φ i : ℤ) - ε i = j ∧ ε i = 0).card +
      (C.filter fun i => (φ i : ℤ) - ε i = j + 2).card ≤
        (C.filter fun i => (φ i : ℤ) - ε i = j).card := by
  classical
  have h2 : (C.filter fun i => (φ i : ℤ) - ε i = j + 2).card ≤
      (C.filter fun i => (φ i : ℤ) - ε i = j ∧ ε i ≠ 0).card := by
    refine Finset.card_le_card_of_injOn (step f) (fun i hi => ?_) fun i hi k hk hik => ?_
    · simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hi ⊢
      have hfi := h.f_eq_some_step (i := i) (by omega)
      have hφ := h.φ_of_f_eq_some hfi
      have hε := h.ε_of_f_eq_some hfi
      exact ⟨hC i hi.1 _ hfi, by omega, by omega⟩
    · simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hi hk
      exact h.injOn_iterate 1 (show 1 ≤ φ i by omega) (show 1 ≤ φ k by omega) (by simpa using hik)
  have h3 : Disjoint (C.filter fun i => (φ i : ℤ) - ε i = j ∧ ε i = 0)
      (C.filter fun i => (φ i : ℤ) - ε i = j ∧ ε i ≠ 0) :=
    Finset.disjoint_filter.mpr fun i _ hi hi' => hi'.2 hi.2
  refine (Nat.add_le_add_left h2 _).trans ?_
  rw [← Finset.card_union_of_disjoint h3]
  exact Finset.card_le_card (Finset.union_subset
    (Finset.monotone_filter_right C fun i _ hi => hi.1)
    (Finset.monotone_filter_right C fun i _ hi => hi.1))

/-- The dimension of the weight component of `P` of weight `j ≥ 0`. -/
private theorem rank_proj_le {J : ℤ} (hJ : ∀ j, J < j → P.map (proj b φ ε j) = ⊥)
    (hF : ∀ x ∈ P, F x ∈ P) (hE : ∀ x ∈ P, E x ∈ P) (hS : ∀ i ∈ S, b i ∈ P)
    (hle : P ≤ span K (b '' S) ⊔ P.map F) (hSC : S ⊆ C)
    (hC : ∀ i ∈ C, ∀ j, f i = some j → j ∈ C) {j : ℤ} (hj : 0 ≤ j) :
    Module.rank K (P.map (proj b φ ε j)) ≤ (C.filter fun i => (φ i : ℤ) - ε i = j).card := by
  classical
  -- Descending induction on the weight.
  obtain ⟨n, hn⟩ : ∃ n : ℕ, J < j + 2 * n := ⟨(J + 1 - j).toNat, by omega⟩
  induction n generalizing j with
  | zero =>
    rw [hJ j (by push_cast at hn; omega), rank_bot]
    exact zero_le
  | succ n ih =>
    have h0 := ih (j := j + 2) (by omega) (by push_cast at hn; omega)
    have : FiniteDimensional K (P.map (proj b φ ε (j + 2))) :=
      Module.rank_lt_aleph0_iff.mp (h0.trans_lt Cardinal.natCast_lt_aleph0)
    have h1 : Module.rank K (span K (b '' (C.filter fun i => (φ i : ℤ) - ε i = j ∧ ε i = 0 :
        Finset I))) ≤ (C.filter fun i => (φ i : ℤ) - ε i = j ∧ ε i = 0).card := by
      rw [← Finset.coe_image]
      exact (rank_span_finset_le _).trans (Nat.cast_le.mpr Finset.card_image_le)
    calc Module.rank K (P.map (proj b φ ε j))
        ≤ _ := Submodule.rank_mono (h.map_proj_le_sup hF hE hS hle hSC hj)
      _ ≤ _ := Submodule.rank_add_le_rank_add_rank _ _
      _ ≤ _ := add_le_add h1 ((rank_map_le F _).trans h0)
      _ ≤ _ := by exact_mod_cast h.card_add_card_le hC hj

/-- The dimension of the weight component of `P` of weight `-m ≤ 0`. -/
private theorem rank_proj_neg_le {J : ℤ} (hJ : ∀ j, J < j → P.map (proj b φ ε j) = ⊥)
    (hF : ∀ x ∈ P, F x ∈ P) (hE : ∀ x ∈ P, E x ∈ P) (hS : ∀ i ∈ S, b i ∈ P)
    (hle : P ≤ span K (b '' S) ⊔ P.map F) (hSC : S ⊆ C)
    (hC : ∀ i ∈ C, ∀ j, f i = some j → j ∈ C) (m : ℕ) :
    Module.rank K (P.map (proj b φ ε (-m))) ≤ (C.filter fun i => (φ i : ℤ) - ε i = -m).card := by
  classical
  have hEm : ∀ x ∈ P, (E ^ m) x ∈ P := by
    induction m with
    | zero => simp
    | succ m ih => exact fun x hx => by rw [pow_succ', mul_apply_eq_comp]; exact hE _ (ih x hx)
  have hmaps : ∀ x ∈ P.map (proj b φ ε (-m)), (E ^ m) x ∈ P.map (proj b φ ε m) := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨(E ^ m) x, hEm x hx, ?_⟩
    rw [← h.proj_E_pow]
    congr 2
    ring
  have hinj : Function.Injective ((E ^ m).restrict hmaps) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨_, y, hy, rfl⟩ h0
    refine Subtype.ext (h.symm.eq_zero_of_F_pow_eq_zero (span_mono (Set.image_mono fun k hk => ?_)
      (proj_mem _ y)) (congrArg Subtype.val h0))
    simp only [Set.mem_ofPred_eq] at hk ⊢
    omega
  refine (LinearMap.rank_le_of_injective _ hinj).trans
    ((h.rank_proj_le hJ hF hE hS hle hSC hC (Int.natCast_nonneg m)).trans ?_)
  have hCm : ∀ n, ∀ i ∈ C, n ≤ φ i → (step f)^[n] i ∈ C := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro i hi hn
      have := h.φ_iterate (m := n) (i := i) (by omega)
      rw [Function.iterate_succ_apply']
      exact hC _ (ih i hi (by omega)) _ (h.f_eq_some_step (by omega))
  refine Nat.cast_le.mpr (Finset.card_le_card_of_injOn (step f)^[m] (fun i hi => ?_)
    ((h.injOn_iterate m).mono fun i hi => ?_))
  · simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hi ⊢
    have h1 := h.φ_iterate (m := m) (i := i) (by omega)
    have h2 := h.ε_iterate (m := m) (i := i) (by omega)
    exact ⟨hCm m i hi.1 (by omega), by omega⟩
  · simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hi ⊢
    omega

omit h in
/-- If the weight components of `P` have dimension at most the number of indices in `C` of the same
weight, then `P` has dimension at most `#C`. -/
private theorem rank_le_card_of_rank_proj_le
    (hbound : ∀ j : ℤ, Module.rank K (P.map (proj b φ ε j)) ≤
      (C.filter fun i => (φ i : ℤ) - ε i = j).card) : Module.rank K P ≤ C.card := by
  classical
  -- `P` is contained in the sum of the weight components for the weights that occur in `C`.
  let W := C.image fun i => (φ i : ℤ) - ε i
  have hsup : P ≤ W.sup fun j => P.map (proj b φ ε j) := by
    intro x hx
    have hsum : x = ∑ j ∈ W, proj b φ ε j x := b.ext_elem fun i => by
      simp only [map_sum, sum_apply, repr_proj, Finset.sum_ite_eq]
      split_ifs with hi
      · rfl
      · by_contra h0
        have h1 : P.map (proj b φ ε ((φ i : ℤ) - ε i)) = ⊥ := by
          have h2 : (C.filter fun k => (φ k : ℤ) - ε k = (φ i : ℤ) - ε i) = ∅ :=
            Finset.filter_eq_empty_iff.mpr fun k hk hki => hi (Finset.mem_image.mpr ⟨k, hk, hki⟩)
          have h3 := hbound ((φ i : ℤ) - ε i)
          rw [h2, Finset.card_empty, Nat.cast_zero] at h3
          exact Submodule.rank_eq_zero.mp (le_antisymm h3 zero_le)
        have h2 : proj b φ ε ((φ i : ℤ) - ε i) x = 0 := by
          have : proj b φ ε ((φ i : ℤ) - ε i) x ∈ P.map (proj b φ ε ((φ i : ℤ) - ε i)) :=
            ⟨x, hx, rfl⟩
          rwa [h1, mem_bot] at this
        have h3 := repr_proj (b := b) (φ := φ) (ε := ε) ((φ i : ℤ) - ε i) x i
        rw [h2, ite_eq_left rfl] at h3
        exact h0 (by simpa using h3.symm)
    rw [hsum]
    exact sum_mem fun j hj => (Finset.le_sup (f := fun j => P.map (proj b φ ε j)) hj) ⟨x, hx, rfl⟩
  have hsumle : ∀ T : Finset ℤ,
      Module.rank K (T.sup fun j => P.map (proj b φ ε j) : Submodule K V) ≤
        ∑ j ∈ T, Module.rank K (P.map (proj b φ ε j)) := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | insert j T hj ih =>
      rw [Finset.sup_insert, Finset.sum_insert hj]
      exact (Submodule.rank_add_le_rank_add_rank _ _).trans (add_le_add le_rfl ih)
  calc Module.rank K P ≤ Module.rank K (W.sup fun j => P.map (proj b φ ε j) : Submodule K V) :=
        Submodule.rank_mono hsup
    _ ≤ ∑ j ∈ W, Module.rank K (P.map (proj b φ ε j)) := hsumle W
    _ ≤ ∑ j ∈ W, ((C.filter fun i => (φ i : ℤ) - ε i = j).card : Cardinal) :=
        Finset.sum_le_sum fun j _ => hbound j
    _ = C.card := by rw [← Nat.cast_sum, ← Finset.card_eq_sum_card_image]

/-- **Dimension bound.** Let `b` be a string basis for `F`, `E`, let `N` be the span of the `b i`
for `i` in a finite set `S`, and suppose that `P = ∑ Fⁿ N` is stable under `E`. Then `P` is
finite-dimensional, and its dimension is at most the size of every finite set `C ⊇ S` that is stable
under `f`. -/
theorem rank_iSup_map_pow_le (hSC : S ⊆ C) (hC : ∀ i ∈ C, ∀ j, f i = some j → j ∈ C)
    (hE : ∀ x ∈ ⨆ n : ℕ, (span K (b '' S)).map (F ^ n),
      E x ∈ ⨆ n : ℕ, (span K (b '' S)).map (F ^ n)) :
    Module.rank K (⨆ n : ℕ, (span K (b '' S)).map (F ^ n) : Submodule K V) ≤ C.card := by
  classical
  set P : Submodule K V := ⨆ n : ℕ, (span K (b '' S)).map (F ^ n) with hPdef
  obtain ⟨J, hJ⟩ := h.exists_map_proj_eq_bot S
  have hNP : span K (b '' S) ≤ P := by
    simpa [Module.End.one_eq_id] using le_iSup (fun n : ℕ => (span K (b '' S)).map (F ^ n)) 0
  have hmapF : P.map F ≤ P := by
    rw [hPdef, Submodule.map_iSup]
    refine iSup_le fun n => ?_
    rw [← Submodule.map_comp, ← Module.End.mul_eq_comp, ← pow_succ']
    exact le_iSup (fun n : ℕ => (span K (b '' S)).map (F ^ n)) (n + 1)
  have hle : P ≤ span K (b '' S) ⊔ P.map F := by
    refine iSup_le fun n => ?_
    cases n with
    | zero => simp [Module.End.one_eq_id]
    | succ n =>
      rw [pow_succ', Module.End.mul_eq_comp, Submodule.map_comp]
      exact le_sup_of_le_right (Submodule.map_mono
        (le_iSup (fun n : ℕ => (span K (b '' S)).map (F ^ n)) n))
  have hF : ∀ x ∈ P, F x ∈ P := fun x hx => hmapF ⟨x, hx, rfl⟩
  have hS : ∀ i ∈ S, b i ∈ P := fun i hi => hNP (subset_span ⟨i, hi, rfl⟩)
  refine rank_le_card_of_rank_proj_le (b := b) (φ := φ) (ε := ε) fun j => ?_
  rcases le_total 0 j with hj | hj
  · exact h.rank_proj_le hJ hF hE hS hle hSC hC hj
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr hj)
    obtain rfl : j = -m := by omega
    exact h.rank_proj_neg_le hJ hF hE hS hle hSC hC m

end Bound

end IsStringBasis

end Module.Basis
