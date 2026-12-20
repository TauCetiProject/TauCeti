/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Steinberg.Monomial.WeylQuotient

/-!
# Silvester's monotone word lemma

Let `S_ι(ℤ) = TauCeti.WeylSteinbergGroup ι ℤ` be the Steinberg group with the Weyl relations over
the integers, acting on integer row vectors from the right through
`φ = TauCeti.WeylSteinbergGroup.toGL`, and let `W_ι(ℤ)` be its monomial subgroup. Milnor's
computation `K₂(ℤ) = ℤ/2` rests on a lemma of Silvester: for a signed standard basis vector `β`,
every element of `S_ι(ℤ)` is a word `x_{q₁} ⋯ x_{qᵣ}` in the signed unit roots `x_{kl}(±1)`
followed by an element of `W_ι(ℤ)`, such that the `ℓ¹` norms of the row vectors
`β φ(x_{q₁} ⋯ x_{qₙ})` never decrease. The equality holds in `S_ι(ℤ)` itself, not only after
mapping to matrices. Applied to an element of the kernel of `φ`, with `β` the last basis vector, it
is the key step in showing that this kernel lies in `W_ι(ℤ)` (Milnor, Lemma 10.7).

## Main results

* `TauCeti.WeylSteinbergGroup.exists_monotone_list_prod_map_x_mul_eq`: Silvester's lemma, for every
  integer multiple `β = a eᵢ` of a standard basis vector.

## Implementation notes

The proof is peak reduction. A monotone word is extended one letter at a time. When the new letter
lowers the norm right after a letter that did not, the two letters are replaced by an equal
product of signed unit roots and an element of `W_ι(ℤ)`, whose intermediate vectors all have norm
below the peak. The replacement depends on how the indices of the two letters meet; there are
seven configurations, each handled for arbitrary indices and signs, so no normalization by
conjugation is needed. One of them uses the Weyl relation
`x_{ij}(s) x_{ji}(-s) = x_{ji}(s) w_{ij}(s)`, which holds in `S_ι(ℤ)` but not in the two-index
Steinberg group. The induction is on the height of the monotone word, then on its length: the
first letter of a replacement is appended to a shorter monotone word of at most the same height,
and each later one to a word of smaller height. Elements of `W_ι(ℤ)` preserve norms and conjugate
signed unit roots to signed unit roots, so they can be moved past later letters.

## References

* J. Milnor, *Introduction to Algebraic K-Theory*, Annals of Mathematics Studies 72 (1971),
  Lemma 10.6, pp. 85–90.
-/

public section

noncomputable section

namespace TauCeti

namespace WeylSteinbergGroup

open IndexedSteinbergGroup (w x)
open Matrix

variable {ι : Type*}

/-! ### Words of signed unit roots and their heights -/

section Heights

variable [Fintype ι] [DecidableEq ι]

/-- A letter of a word in signed unit roots: a pair of distinct indices and a sign. -/
private abbrev Letter (ι : Type*) : Type _ := {p : ι × ι // p.1 ≠ p.2} × ℤˣ

/-- The signed unit root `x_{ij}(ε)` of a letter. -/
private abbrev letter (q : Letter ι) : WeylSteinbergGroup ι ℤ := x q.1.property (q.2 : ℤ)

/-- The letter of `x_{ij}(ε)`. -/
private abbrev mkL {i j : ι} (hij : i ≠ j) (ε : ℤˣ) : Letter ι := (⟨(i, j), hij⟩, ε)

/-- The row vector `v` acted on by the product of a word. -/
private def act (v : ι → ℤ) (L : List (Letter ι)) : ι → ℤ :=
  v ᵥ* (toGL (L.map letter).prod : Matrix ι ι ℤ)

/-- The `ℓ¹` norm of an integer row vector. -/
private def nrm (v : ι → ℤ) : ℤ := ∑ k, |v k|

private theorem act_nil (v : ι → ℤ) : act v [] = v := by
  simp [act]

private theorem act_cons (v : ι → ℤ) (q : Letter ι) (L : List (Letter ι)) :
    act v (q :: L) = act (Function.update v q.1.val.2 (v q.1.val.2 + v q.1.val.1 * q.2)) L := by
  simp only [act, List.map_cons, List.prod_cons, map_mul, Units.val_mul, ← vecMul_vecMul,
    letter, toGL_mk, IndexedSteinbergGroup.toGL_x, vecMul_transvectionUnit]

private theorem act_append (v : ι → ℤ) (L L' : List (Letter ι)) :
    act v (L ++ L') = act (act v L) L' := by
  simp [act, List.prod_append, vecMul_vecMul]

private theorem nrm_update (v : ι → ℤ) (l : ι) (y : ℤ) :
    nrm (Function.update v l y) = nrm v - |v l| + |y| := by
  have h : (fun k ↦ |Function.update v l y k|) = Function.update (fun k ↦ |v k|) l |y| := by
    ext k
    rcases eq_or_ne k l with rfl | hk <;> simp [*]
  simp only [nrm, h, Finset.sum_update_of_mem (Finset.mem_univ l),
    Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ l) fun k ↦ |v k|]
  ring

omit [DecidableEq ι] in
private theorem nrm_nonneg (v : ι → ℤ) : 0 ≤ nrm v :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- The monomial subgroup preserves the `ℓ¹` norm. -/
private theorem nrm_act_eq {β : ι → ℤ} {L : List (Letter ι)} {g z : WeylSteinbergGroup ι ℤ}
    (hg : g ∈ monomialSubgroup ι ℤ) (hz : z = (L.map letter).prod * g) :
    nrm (β ᵥ* (toGL z : Matrix ι ι ℤ)) = nrm (act β L) := by
  rw [hz, map_mul, Units.val_mul, ← vecMul_vecMul]
  exact sum_abs_vecMul_toGL hg _

private theorem monotone_take_append_singleton_iff {β : ι → ℤ} {L : List (Letter ι)}
    {q : Letter ι} : (Monotone fun n ↦ nrm (act β ((L ++ [q]).take n))) ↔
      (Monotone fun n ↦ nrm (act β (L.take n))) ∧ nrm (act β L) ≤ nrm (act β (L ++ [q])) := by
  have hlow (n : ℕ) (hn : n ≤ L.length) : (L ++ [q]).take n = L.take n :=
    List.take_append_of_le_length hn
  have hhigh (n : ℕ) (hn : L.length < n) : (L ++ [q]).take n = L ++ [q] :=
    List.take_of_length_le (by simp; omega)
  constructor
  · intro hf
    refine ⟨?_, ?_⟩
    · have hg : (fun n ↦ nrm (act β (L.take n))) =
          fun n ↦ nrm (act β ((L ++ [q]).take (min n L.length))) := by
        ext n
        rw [hlow _ (min_le_right _ _), ← List.take_take, List.take_length]
      rw [hg]
      exact hf.comp (monotone_id.min monotone_const)
    · simpa [hlow _ le_rfl, hhigh _ (Nat.lt_succ_self _)] using
        hf (Nat.le_succ L.length)
  · rintro ⟨hf, hL⟩
    refine monotone_nat_of_le_succ fun n ↦ ?_
    rcases lt_trichotomy n L.length with hn | rfl | hn
    · rw [hlow _ hn.le, hlow _ hn]
      exact hf (Nat.le_succ n)
    · rwa [hlow _ le_rfl, hhigh _ (Nat.lt_succ_self _), List.take_length]
    · rw [hhigh _ hn, hhigh _ (Nat.lt_succ_of_lt hn)]

/-- An element is *good* for `β` if it is a word in signed unit roots with nondecreasing heights
from `β`, followed by an element of `W_ι(ℤ)`. -/
private def Good (β : ι → ℤ) (z : WeylSteinbergGroup ι ℤ) : Prop :=
  ∃ (L : List (Letter ι)) (g : WeylSteinbergGroup ι ℤ), g ∈ monomialSubgroup ι ℤ ∧
    z = (L.map letter).prod * g ∧ Monotone fun n ↦ nrm (act β (L.take n))

private theorem Good.mul_of_mem {β : ι → ℤ} {z g : WeylSteinbergGroup ι ℤ} (hz : Good β z)
    (hg : g ∈ monomialSubgroup ι ℤ) : Good β (z * g) := by
  obtain ⟨L, g', hg', rfl, hL⟩ := hz
  exact ⟨L, g' * g, mul_mem hg' hg, mul_assoc _ _ _, hL⟩

private theorem good_prod {β : ι → ℤ} {L : List (Letter ι)}
    (hL : Monotone fun n ↦ nrm (act β (L.take n))) : Good β (L.map letter).prod :=
  ⟨L, 1, one_mem _, (mul_one _).symm, hL⟩

/-- Appending a letter to a good element whose height is below `c`, given the appending
statement for monotone words of height below `c`. -/
private theorem good_mul_letter {β : ι → ℤ} {c : ℤ}
    (ih : ∀ (L : List (Letter ι)) (q : Letter ι), (Monotone fun n ↦ nrm (act β (L.take n))) →
      nrm (act β L) < c → Good β ((L.map letter).prod * letter q))
    {y : WeylSteinbergGroup ι ℤ} (hy : Good β y)
    (hc : nrm (β ᵥ* (toGL y : Matrix ι ι ℤ)) < c) (q : Letter ι) : Good β (y * letter q) := by
  obtain ⟨L, g, hg, rfl, hL⟩ := hy
  obtain ⟨p, a, b, hp⟩ := exists_mul_x_mul_inv_eq_of_mem_monomialSubgroup hg q.1.property
  let q' : Letter ι := (p, a * q.2 * b)
  have e : (L.map letter).prod * g * letter q = (L.map letter).prod * letter q' * g := by
    simp only [letter, q', Units.val_mul, ← hp]
    group
  rw [e]
  exact (ih L q' hL (by rwa [← nrm_act_eq hg rfl])).mul_of_mem hg

/-! ### Replacing a peak -/

/-- `y` is a word in signed unit roots followed by an element of `W_ι(ℤ)`, all of whose proper
nonempty prefixes take `v` to vectors of norm below `c`. -/
private def IsReplacement (v : ι → ℤ) (c : ℤ) (y : WeylSteinbergGroup ι ℤ) : Prop :=
  ∃ (R : List (Letter ι)) (g : WeylSteinbergGroup ι ℤ), g ∈ monomialSubgroup ι ℤ ∧
    y = (R.map letter).prod * g ∧ ∀ n, 0 < n → n < R.length → nrm (act v (R.take n)) < c

private theorem act_mkL_cons (v : ι → ℤ) {i j : ι} (hij : i ≠ j) (ε : ℤˣ)
    (L : List (Letter ι)) : act v (mkL hij ε :: L) = act (Function.update v j (v j + v i * ε)) L :=
  act_cons v _ L

private theorem isReplacement_nil {v : ι → ℤ} {c : ℤ} {y : WeylSteinbergGroup ι ℤ}
    (hy : y ∈ monomialSubgroup ι ℤ) : IsReplacement v c y :=
  ⟨[], y, hy, by simp, fun n h0 hn ↦ by simp only [List.length_nil] at hn; omega⟩

private theorem isReplacement_one {v : ι → ℤ} {c : ℤ} (q₁ : Letter ι)
    {g : WeylSteinbergGroup ι ℤ} (hg : g ∈ monomialSubgroup ι ℤ) :
    IsReplacement v c (letter q₁ * g) :=
  ⟨[q₁], g, hg, by simp, fun n h0 hn ↦ by simp only [List.length_singleton] at hn; omega⟩

private theorem isReplacement_two {v : ι → ℤ} {c : ℤ} (q₁ q₂ : Letter ι)
    (h₁ : nrm (act v [q₁]) < c) : IsReplacement v c (letter q₁ * letter q₂) := by
  refine ⟨[q₁, q₂], 1, one_mem _, by simp, fun n h0 hn ↦ ?_⟩
  obtain rfl : n = 1 := by simp at hn; omega
  simpa using h₁

private theorem isReplacement_three {v : ι → ℤ} {c : ℤ} (q₁ q₂ q₃ : Letter ι)
    {g : WeylSteinbergGroup ι ℤ} (hg : g ∈ monomialSubgroup ι ℤ) (h₁ : nrm (act v [q₁]) < c)
    (h₂ : nrm (act v [q₁, q₂]) < c) :
    IsReplacement v c (letter q₁ * letter q₂ * letter q₃ * g) := by
  refine ⟨[q₁, q₂, q₃], g, hg, by simp [mul_assoc], fun n h0 hn ↦ ?_⟩
  simp only [List.length_cons, List.length_nil] at hn
  interval_cases n
  · simpa using h₁
  · simpa using h₂

private theorem isReplacement_four {v : ι → ℤ} {c : ℤ} (q₁ q₂ q₃ q₄ : Letter ι)
    (h₁ : nrm (act v [q₁]) < c) (h₂ : nrm (act v [q₁, q₂]) < c)
    (h₃ : nrm (act v [q₁, q₂, q₃]) < c) :
    IsReplacement v c (letter q₁ * letter q₂ * letter q₃ * letter q₄) := by
  refine ⟨[q₁, q₂, q₃, q₄], 1, one_mem _, by simp [mul_assoc], fun n h0 hn ↦ ?_⟩
  simp only [List.length_cons, List.length_nil] at hn
  interval_cases n
  · simpa using h₁
  · simpa using h₂
  · simpa using h₃

/-- The peak `x_{ij}(s)` followed by `x_{kl}(t)` with `k ≠ j` and `l ∉ {i, j}`: the two letters
commute, and the new middle vector is below the vector before the peak. -/
private theorem isReplacement_commute {v : ι → ℤ} {i j k l : ι} (hij : i ≠ j) (hkl : k ≠ l)
    (hkj : k ≠ j) (hli : l ≠ i) (hlj : l ≠ j) (s t : ℤˣ)
    (hp : nrm v ≤ nrm (act v [mkL hij s]))
    (hq : nrm (act v [mkL hij s, mkL hkl t]) < nrm (act v [mkL hij s])) :
    IsReplacement v (nrm (act v [mkL hij s])) (letter (mkL hij s) * letter (mkL hkl t)) := by
  have e : letter (mkL hij s) * letter (mkL hkl t) = letter (mkL hkl t) * letter (mkL hij s) := by
    simp only [letter, ← QuotientGroup.mk_mul,
      (IndexedSteinbergGroup.commute_x hij hkl hkj.symm hli _ _).eq]
  rw [e]
  refine isReplacement_two _ _ ?_
  simp only [act_mkL_cons, act_nil, nrm_update, Function.update_apply, hkj, hlj,
    ↓reduceIte] at hp hq ⊢
  linarith

/-- The peak `x_{ij}(s)` followed by `x_{ij}(t)`: the descent forces `t = -s`,
and the two letters cancel. -/
private theorem isReplacement_same {v : ι → ℤ} {i j : ι} (hij : i ≠ j) (s t : ℤˣ)
    (hp : nrm v ≤ nrm (act v [mkL hij s]))
    (hq : nrm (act v [mkL hij s, mkL hij t]) < nrm (act v [mkL hij s])) :
    IsReplacement v (nrm (act v [mkL hij s])) (letter (mkL hij s) * letter (mkL hij t)) := by
  by_cases hts : t = s
  · subst hts
    simp only [act_mkL_cons, act_nil, nrm_update, Function.update_apply, hij, ↓reduceIte]
      at hp hq
    rcases Int.units_eq_one_or t with rfl | rfl <;>
      simp only [Units.val_one, Units.val_neg, mul_one, mul_neg, Int.abs_eq_natAbs] at hp hq <;>
      omega
  rw [Int.units_ne_iff_eq_neg.1 hts]
  refine isReplacement_nil ?_
  simp only [letter, ← QuotientGroup.mk_mul, ← IndexedSteinbergGroup.x_add, Units.val_neg,
    add_neg_cancel, IndexedSteinbergGroup.x_zero, QuotientGroup.mk_one]
  exact one_mem _

/-- The peak `x_{ij}(s)` followed by `x_{ji}(t)`: the descent forces `t = -s`,
and `x_{ij}(s) x_{ji}(-s) = x_{ji}(s) w_{ij}(s)` by the Weyl relation. -/
private theorem isReplacement_swap {v : ι → ℤ} {i j : ι} (hij : i ≠ j) (s t : ℤˣ)
    (hp : nrm v ≤ nrm (act v [mkL hij s]))
    (hq : nrm (act v [mkL hij s, mkL hij.symm t]) < nrm (act v [mkL hij s])) :
    IsReplacement v (nrm (act v [mkL hij s]))
      (letter (mkL hij s) * letter (mkL hij.symm t)) := by
  by_cases hts : t = s
  · subst hts
    simp only [act_mkL_cons, act_nil, nrm_update, Function.update_apply, hij, ↓reduceIte]
      at hp hq
    rcases Int.units_eq_one_or t with rfl | rfl <;>
      simp only [Units.val_one, Units.val_neg, mul_one, mul_neg, Int.abs_eq_natAbs] at hp hq <;>
      omega
  rw [Int.units_ne_iff_eq_neg.1 hts]
  have e : letter (mkL hij s) * letter (mkL hij.symm (-s)) =
      letter (mkL hij.symm s) * (w hij s : WeylSteinbergGroup ι ℤ) := by
    rw [← mk_w_symm_neg_inv hij s, IndexedSteinbergGroup.w_def]
    simp only [letter, Int.units_inv_eq_self, inv_neg, neg_neg, Units.val_neg,
      ← QuotientGroup.mk_mul]
    rw [← mul_assoc, ← mul_assoc, ← IndexedSteinbergGroup.x_add, add_neg_cancel,
      IndexedSteinbergGroup.x_zero, one_mul]
  rw [e]
  exact isReplacement_one _ (w_mem_monomialSubgroup hij s)

/-- The peak `x_{ij}(s)` followed by `x_{mj}(t)` for `m ∉ {i, j}`: one of
`x_{mj}(t) x_{ij}(s)`, `x_{im}(st) x_{mj}(t) x_{im}(-st)` and `x_{mi}(ts) x_{ij}(s) x_{mi}(-ts)`
stays below the peak. -/
private theorem isReplacement_col_j {v : ι → ℤ} {i j m : ι} (hij : i ≠ j) (hmi : m ≠ i)
    (hmj : m ≠ j) (s t : ℤˣ) (hp : nrm v ≤ nrm (act v [mkL hij s]))
    (hq : nrm (act v [mkL hij s, mkL hmj t]) < nrm (act v [mkL hij s])) :
    IsReplacement v (nrm (act v [mkL hij s])) (letter (mkL hij s) * letter (mkL hmj t)) := by
  open IndexedSteinbergGroup in
  have e₁ : letter (mkL hij s) * letter (mkL hmj t) = letter (mkL hmj t) * letter (mkL hij s) := by
    simp only [letter, ← QuotientGroup.mk_mul, (commute_x hij hmj hmj.symm hij.symm _ _).eq]
  open IndexedSteinbergGroup in
  have e₂ : letter (mkL hij s) * letter (mkL hmj t) = letter (mkL hmi.symm (s * t)) *
      letter (mkL hmj t) * letter (mkL hmi.symm (-(s * t))) * 1 := by
    simp only [letter, mul_one, ← QuotientGroup.mk_mul, Units.val_mul, Units.val_neg, ← x_inv]
    rw [x_mul_x_mul_inv hmi.symm hmj hij, mul_assoc (s : ℤ), Int.units_coe_mul_self, mul_one]
  open IndexedSteinbergGroup in
  have e₃ : letter (mkL hij s) * letter (mkL hmj t) = letter (mkL hmi (t * s)) *
      letter (mkL hij s) * letter (mkL hmi (-(t * s))) * 1 := by
    simp only [letter, mul_one, ← QuotientGroup.mk_mul, Units.val_mul, Units.val_neg, ← x_inv]
    rw [x_mul_x_mul_inv hmi hij hmj, mul_assoc (t : ℤ), Int.units_coe_mul_self, mul_one,
      (commute_x hij hmj hmj.symm hij.symm _ _).eq]
  by_cases h₁ : nrm (act v [mkL hmj t]) < nrm (act v [mkL hij s])
  · rw [e₁]
    exact isReplacement_two _ _ h₁
  by_cases h₂ : nrm (act v [mkL hmi.symm (s * t)]) < nrm (act v [mkL hij s]) ∧
      nrm (act v [mkL hmi.symm (s * t), mkL hmj t]) < nrm (act v [mkL hij s])
  · rw [e₂]
    exact isReplacement_three _ _ _ (one_mem _) h₂.1 h₂.2
  rw [e₃]
  rw [not_and_or] at h₂
  refine isReplacement_three _ _ _ (one_mem _) ?_ ?_ <;>
  · simp only [act_mkL_cons, act_nil, nrm_update, Function.update_apply, hij.symm, hmj,
      hmj.symm, ↓reduceIte] at hp hq h₁ h₂ ⊢
    rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or t with rfl | rfl <;>
      simp only [Units.val_one, Units.val_neg, mul_one, mul_neg, neg_neg, Int.abs_eq_natAbs]
        at hp hq h₁ h₂ ⊢ <;>
      omega

/-- The peak `x_{ij}(s)` followed by `x_{jm}(t)` for `m ∉ {i, j}`: one of
`x_{im}(st) x_{jm}(t) x_{ij}(s)`, `x_{jm}(t) x_{im}(st) x_{ij}(s)` and
`x_{ji}(s) x_{im}(st) x_{ij}(-s) w_{ij}(s)` stays below the peak. -/
private theorem isReplacement_row_j {v : ι → ℤ} {i j m : ι} (hij : i ≠ j) (him : i ≠ m)
    (hjm : j ≠ m) (s t : ℤˣ) (hp : nrm v ≤ nrm (act v [mkL hij s]))
    (hq : nrm (act v [mkL hij s, mkL hjm t]) < nrm (act v [mkL hij s])) :
    IsReplacement v (nrm (act v [mkL hij s])) (letter (mkL hij s) * letter (mkL hjm t)) := by
  open IndexedSteinbergGroup in
  have e₁ : letter (mkL hij s) * letter (mkL hjm t) = letter (mkL him (s * t)) *
      letter (mkL hjm t) * letter (mkL hij s) * 1 := by
    simp only [letter, mul_one, ← QuotientGroup.mk_mul, Units.val_mul]
    rw [← x_mul_x_mul_inv hij hjm him, inv_mul_cancel_right]
  open IndexedSteinbergGroup in
  have e₂ : letter (mkL hij s) * letter (mkL hjm t) = letter (mkL hjm t) *
      letter (mkL him (s * t)) * letter (mkL hij s) * 1 := by
    simp only [letter, mul_one, ← QuotientGroup.mk_mul, Units.val_mul]
    rw [← (commute_x him hjm hjm.symm him.symm _ _).eq, ← x_mul_x_mul_inv hij hjm him,
      inv_mul_cancel_right]
  open IndexedSteinbergGroup in
  have e₃ : letter (mkL hij s) * letter (mkL hjm t) = letter (mkL hij.symm s) *
      letter (mkL him (s * t)) * letter (mkL hij (-s)) * (w hij s : WeylSteinbergGroup ι ℤ) := by
    have key : x hij.symm (s : ℤ) * x him ((s * t : ℤˣ) : ℤ) * (x hij.symm (s : ℤ))⁻¹ =
        x hjm (t : ℤ) * x him ((s * t : ℤˣ) : ℤ) := by
      rw [x_mul_x_mul_inv hij.symm him hjm, Units.val_mul, ← mul_assoc,
        Int.units_coe_mul_self, one_mul]
    simp only [letter, ← QuotientGroup.mk_mul]
    rw [w_def, Int.units_inv_eq_self, Units.val_neg, ← x_inv, ← x_inv,
      show ∀ a b c : IndexedSteinbergGroup ι ℤ, a * b * c⁻¹ * (c * a⁻¹ * c) = a * b * a⁻¹ * c by
        intro a b c; group, key, ← (commute_x him hjm hjm.symm him.symm _ _).eq, Units.val_mul,
      ← x_mul_x_mul_inv hij hjm him, inv_mul_cancel_right]
  by_cases h₁ : nrm (act v [mkL him (s * t)]) < nrm (act v [mkL hij s]) ∧
      nrm (act v [mkL him (s * t), mkL hjm t]) < nrm (act v [mkL hij s])
  · rw [e₁]
    exact isReplacement_three _ _ _ (one_mem _) h₁.1 h₁.2
  by_cases h₂ : nrm (act v [mkL hjm t]) < nrm (act v [mkL hij s]) ∧
      nrm (act v [mkL hjm t, mkL him (s * t)]) < nrm (act v [mkL hij s])
  · rw [e₂]
    exact isReplacement_three _ _ _ (one_mem _) h₂.1 h₂.2
  rw [e₃]
  rw [not_and_or] at h₁ h₂
  refine isReplacement_three _ _ _ (w_mem_monomialSubgroup hij s) ?_ ?_ <;>
  · simp only [act_mkL_cons, act_nil, nrm_update, Function.update_apply, him, him.symm, hjm,
      hjm.symm, ↓reduceIte] at hp hq h₁ h₂ ⊢
    rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or t with rfl | rfl <;>
      simp only [Units.val_one, Units.val_neg, mul_one, mul_neg, neg_neg, Int.abs_eq_natAbs]
        at hp hq h₁ h₂ ⊢ <;>
      omega

/-- The peak `x_{ij}(s)` followed by `x_{mi}(t)` for `m ∉ {i, j}`: one of
`x_{mi}(t) x_{ij}(s) x_{mj}(-ts)` and `x_{mi}(t) x_{im}(-t) x_{mj}(-ts) x_{im}(t)` stays below
the peak. -/
private theorem isReplacement_col_i {v : ι → ℤ} {i j m : ι} (hij : i ≠ j) (hmi : m ≠ i)
    (hmj : m ≠ j) (s t : ℤˣ) (hp : nrm v ≤ nrm (act v [mkL hij s]))
    (hq : nrm (act v [mkL hij s, mkL hmi t]) < nrm (act v [mkL hij s])) :
    IsReplacement v (nrm (act v [mkL hij s])) (letter (mkL hij s) * letter (mkL hmi t)) := by
  open IndexedSteinbergGroup in
  have h := x_mul_x_mul_inv hmi hij hmj (-(t : ℤ)) (s : ℤ)
  rw [← x_inv, inv_inv, neg_mul] at h
  open IndexedSteinbergGroup in
  have e₁ : letter (mkL hij s) * letter (mkL hmi t) = letter (mkL hmi t) *
      letter (mkL hij s) * letter (mkL hmj (-(t * s))) * 1 := by
    simp only [letter, mul_one, ← QuotientGroup.mk_mul]
    rw [Units.val_neg, Units.val_mul, mul_assoc, ← (commute_x hmj hij hij.symm hmj.symm _ _).eq,
      ← h]
    group
  open IndexedSteinbergGroup in
  have e₂ : letter (mkL hij s) * letter (mkL hmi t) = letter (mkL hmi t) *
      letter (mkL hmi.symm (-t)) * letter (mkL hmj (-(t * s))) * letter (mkL hmi.symm t) := by
    have h₂ := x_mul_x_mul_inv hmi.symm hmj hij (-(t : ℤ)) (-((t : ℤ) * s))
    rw [← x_inv, inv_inv, neg_mul_neg, ← mul_assoc, Int.units_coe_mul_self, one_mul] at h₂
    simp only [letter, ← QuotientGroup.mk_mul]
    rw [Units.val_neg, Units.val_neg, Units.val_mul, ← x_inv hmi.symm (t : ℤ),
      show ∀ a b c : IndexedSteinbergGroup ι ℤ, a * b⁻¹ * c * b = a * (b⁻¹ * c * b) by
        intro a b c; group, h₂, ← (commute_x hmj hij hij.symm hmj.symm _ _).eq, ← h]
    group
  by_cases h₁ : nrm (act v [mkL hmi t]) < nrm (act v [mkL hij s]) ∧
      nrm (act v [mkL hmi t, mkL hij s]) < nrm (act v [mkL hij s])
  · rw [e₁]
    exact isReplacement_three _ _ _ (one_mem _) h₁.1 h₁.2
  rw [e₂]
  rw [not_and_or] at h₁
  refine isReplacement_four _ _ _ _ ?_ ?_ ?_ <;>
  · simp only [act_mkL_cons, act_nil, nrm_update, Function.update_apply, hij, hij.symm, hmi,
      hmj, hmj.symm, ↓reduceIte] at hp hq h₁ ⊢
    rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or t with rfl | rfl <;>
      simp only [Units.val_one, Units.val_neg, mul_one, mul_neg, neg_neg, Int.abs_eq_natAbs]
        at hp hq h₁ ⊢ <;>
      omega

/-- **Removing a peak.** If `x_{q}` raises the norm of `v` (or keeps it) and the next letter
`x_{q'}` lowers it, then `x_q x_{q'}` is a word followed by an element of `W_ι(ℤ)` whose proper
nonempty prefixes take `v` below the peak. -/
private theorem isReplacement_peak {v : ι → ℤ} (p q : Letter ι)
    (hp : nrm v ≤ nrm (act v [p])) (hq : nrm (act v [p, q]) < nrm (act v [p])) :
    IsReplacement v (nrm (act v [p])) (letter p * letter q) := by
  obtain ⟨⟨⟨i, j⟩, hij⟩, s⟩ := p
  obtain ⟨⟨⟨k, l⟩, hkl⟩, t⟩ := q
  dsimp only at hij hkl
  rcases eq_or_ne l j with rfl | hlj
  · rcases eq_or_ne k i with rfl | hki
    · exact isReplacement_same hij s t hp hq
    · exact isReplacement_col_j hij hki hkl s t hp hq
  rcases eq_or_ne l i with rfl | hli
  · rcases eq_or_ne k j with rfl | hkj
    · exact isReplacement_swap hij s t hp hq
    · exact isReplacement_col_i hij hkl hkj s t hp hq
  rcases eq_or_ne k j with rfl | hkj
  · exact isReplacement_row_j hij hli.symm hkl s t hp hq
  · exact isReplacement_commute hij hkl hkj hli hlj s t hp hq

/-! ### Peak reduction -/

/-- Appending a letter to a monotone word of height at most `c`. The induction is on the height,
then on the length of the word. -/
private theorem good_mul_letter_of_monotone {β : ι → ℤ}
    (hβ : ∀ q : Letter ι, nrm β ≤ nrm (act β [q])) (c : ℕ) :
    ∀ (L : List (Letter ι)) (q : Letter ι), (Monotone fun n ↦ nrm (act β (L.take n))) →
      nrm (act β L) ≤ c → Good β ((L.map letter).prod * letter q) := by
  induction c using Nat.strong_induction_on with
  | _ c ihc =>
  have ih : ∀ (L : List (Letter ι)) (q : Letter ι), (Monotone fun n ↦ nrm (act β (L.take n))) →
      nrm (act β L) < c → Good β ((L.map letter).prod * letter q) := fun L q hL hc ↦
    have := nrm_nonneg (act β L)
    ihc (c - 1) (by omega) L q hL (by omega)
  suffices h : ∀ (r : ℕ) (L : List (Letter ι)), L.length = r → ∀ q : Letter ι,
      (Monotone fun n ↦ nrm (act β (L.take n))) → nrm (act β L) ≤ c →
        Good β ((L.map letter).prod * letter q) from fun L ↦ h _ L rfl
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ihr =>
  intro L hr q hL hc
  by_cases hd : nrm (act β L) ≤ nrm (act β (L ++ [q]))
  · exact ⟨L ++ [q], 1, one_mem _, by simp,
      monotone_take_append_singleton_iff.2 ⟨hL, hd⟩⟩
  obtain rfl | ⟨L', p, hLp⟩ := List.eq_nil_or_concat L
  · exact absurd (hβ q) (by simpa [act_nil] using hd)
  rw [List.concat_eq_append] at hLp
  subst hLp
  obtain ⟨hL', hp⟩ := monotone_take_append_singleton_iff.1 hL
  rw [act_append] at hp hc
  replace hd : nrm (act (act β L') [p, q]) < nrm (act (act β L') [p]) := by
    rw [← act_append, ← act_append]
    simpa using not_le.1 hd
  obtain ⟨R, g, hg, heq, hR⟩ := isReplacement_peak (v := act β L') p q hp hd
  -- Append the letters of `R` one at a time: the first to the monotone word `L'`, which is
  -- shorter than `L`, and each later one after a prefix of height below the peak.
  have key (n : ℕ) (hn : n ≤ R.length) :
      Good β ((L'.map letter).prod * ((R.take n).map letter).prod) := by
    induction n with
    | zero => simpa using good_prod hL'
    | succ n ihn =>
      rw [List.take_succ_eq_append_getElem (by omega), List.map_append, List.prod_append,
        ← mul_assoc]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      rcases Nat.eq_zero_or_pos n with rfl | hn0
      · simpa using ihr L'.length (by simp at hr; omega) L' rfl R[0] hL' (hp.trans hc)
      · refine good_mul_letter ih (ihn (by omega)) ?_ _
        rw [map_mul, Units.val_mul, ← vecMul_vecMul]
        exact (hR n hn0 (by omega)).trans_le hc
  have h := (key R.length le_rfl).mul_of_mem hg
  rw [List.take_length, mul_assoc, ← heq, ← mul_assoc] at h
  simpa [List.prod_append, mul_assoc] using h

/-- Every element is good for a row vector that no single signed unit root shortens. -/
private theorem good_of_forall_le {β : ι → ℤ} (hβ : ∀ q : Letter ι, nrm β ≤ nrm (act β [q]))
    (z : WeylSteinbergGroup ι ℤ) : Good β z := by
  obtain ⟨l, rfl⟩ := exists_list_prod_map_x_eq z
  induction l using List.reverseRecOn with
  | nil => exact good_prod (L := []) fun _ _ _ ↦ by simp
  | append_singleton l q ih =>
    rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]
    obtain ⟨L, g, hg, hz, hL⟩ := ih
    refine good_mul_letter (c := nrm (act β L) + 1) (fun L' q' hL' _ ↦
      good_mul_letter_of_monotone hβ (nrm (act β L')).toNat L' q' hL' (Int.self_le_toNat _))
      ⟨L, g, hg, hz, hL⟩ ?_ q
    rw [nrm_act_eq hg hz]
    exact lt_add_one _

/-- **Silvester's monotone word lemma** (Milnor, Lemma 10.6). Let `β = a eᵢ` be an integer
multiple of a standard basis vector, such as a signed standard basis vector. Every element `z` of
`S_ι(ℤ)` is a product `x_{q₁} ⋯ x_{qᵣ} w` of signed unit roots `x_{q} = x_{kl}(±1)` followed by an
element `w` of `W_ι(ℤ)`, such that the `ℓ¹` norms of the row vectors `β x_{q₁} ⋯ x_{qₙ}`,
`n = 0, …, r`, are nondecreasing in `n`. The equality holds in `S_ι(ℤ)`, not only after mapping
to matrices. -/
theorem exists_monotone_list_prod_map_x_mul_eq (i : ι) (a : ℤ)
    (z : WeylSteinbergGroup ι ℤ) :
    ∃ (l : List ({p : ι × ι // p.1 ≠ p.2} × ℤˣ)) (g : WeylSteinbergGroup ι ℤ),
      g ∈ monomialSubgroup ι ℤ ∧
      (l.map fun q ↦ (x q.1.property (q.2 : ℤ) : WeylSteinbergGroup ι ℤ)).prod * g = z ∧
      Monotone fun n ↦ ∑ k, |(Pi.single i a ᵥ* (toGL ((l.take n).map fun q ↦
        (x q.1.property (q.2 : ℤ) : WeylSteinbergGroup ι ℤ)).prod : Matrix ι ι ℤ)) k| := by
  have hβ (q : Letter ι) : nrm (Pi.single i a) ≤ nrm (act (Pi.single i a) [q]) := by
    obtain ⟨⟨⟨k, l⟩, hkl⟩, ε⟩ := q
    dsimp only at hkl
    simp only [act_cons, act_nil, nrm_update]
    rcases eq_or_ne l i with rfl | hli
    · simp [hkl]
    · simp [hli, abs_nonneg]
  obtain ⟨L, g, hg, hz, hL⟩ := good_of_forall_le hβ z
  exact ⟨L, g, hg, hz.symm, hL⟩

end Heights

end WeylSteinbergGroup

end TauCeti
