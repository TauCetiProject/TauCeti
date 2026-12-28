/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Tensor.RankLE
import Mathlib.LinearAlgebra.Matrix.SemiringInverse
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic.Ring

/-!
# Tensors of rank at most `r ≥ 2` are not closed

For at least three parties `p` and `2 ≤ r ≤ n p`, the tensors of rank at most `r` do not form a
closed set, over a field with any topology in which `0` is not isolated.

On three parties the limit is the direct sum of `e₀ ⊗ e₀ ⊗ e₀ + e₀ ⊗ e₁ ⊗ e₁ + e₁ ⊗ e₀ ⊗ e₁`, the
array of `TauCeti.CoordTensor.wTensor`, and the `eᵢ ⊗ eᵢ ⊗ eᵢ` for `2 ≤ i < r`; further parties
carry the factor `e₀`. The limit is not a sum of `r` products, but adding `t e₁ ⊗ e₁ ⊗ e₁` with
`t ≠ 0` makes its first summand the sum of two products
`t⁻¹ (e₀ + t e₁) ⊗ (e₀ + t e₁) ⊗ e₁ + e₀ ⊗ e₀ ⊗ (e₀ - t⁻¹ e₁)`.

Both steps generalize the case of `wTensor`. The two products are those of
`TauCeti.CoordTensor.hasBorderDecomposition_wTensor`, taken from Bläser, with `X = t` and divided
by `t`. The proof that the limit is not a sum of `r` products extends the nilpotence argument of
`TauCeti.CoordTensor.tensorRank_wTensor`.

## Main results

* `TauCeti.not_isClosed_setOf_isRankLE_of_ne`: three distinct parties have dimension at least `r`
  and no party has dimension `0`.
* `TauCeti.not_isClosed_setOf_isRankLE`: all parties, at least three, have dimension at least `r`.

## References

* M. Bläser, *Fast matrix multiplication*, Theory of Computing Library, Graduate Surveys 5
  (2013), pp. 25–26, for the two approximate products.
* W. Hackbusch, *Tensor Spaces and Numerical Tensor Calculus*, 2012: Lemma 9.11, p. 255 (`r = 2`).
* V. de Silva and L.-H. Lim, *Tensor rank and the ill-posedness of the best low-rank approximation
  problem*, SIAM J. Matrix Anal. Appl. 30 (2008), 1084–1127, for general `r`.
-/

public section

open Filter Finset Matrix
open scoped Topology

namespace TauCeti

/-- The entry at `(a, b, c)` of `t e₁ ⊗ e₁ ⊗ e₁` plus the limit tensor
`e₀ ⊗ e₀ ⊗ e₀ + e₀ ⊗ e₁ ⊗ e₁ + e₁ ⊗ e₀ ⊗ e₁ + ∑ i ∈ Ico 2 r, eᵢ ⊗ eᵢ ⊗ eᵢ`. -/
private def limitCoeff {F : Type*} [Zero F] [One F] (t : F) (r a b c : ℕ) : F :=
  if a = 1 ∧ b = 1 ∧ c = 1 then t
  else if (c < 2 ∧ a + b = c) ∨ (2 ≤ c ∧ c < r ∧ a = c ∧ b = c) then 1 else 0

/-- For `t ≠ 0` and `r ≥ 2` the array `limitCoeff t r` is a sum of `r` products. -/
private theorem exists_sum_range_eq_limitCoeff {F : Type*} [Field F] {t : F} (ht : t ≠ 0) {r : ℕ}
    (hr : 2 ≤ r) : ∃ u v : ℕ → ℕ → F, ∀ a b c,
      ∑ i ∈ range r, u a i * u b i * v c i = limitCoeff t r a b c := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hr
  let u (a i : ℕ) : F := if a = if i = 1 then 0 else i then 1 else if i = 0 ∧ a = 1 then t else 0
  let v (c i : ℕ) : F := if i = 0 then if c = 1 then t⁻¹ else 0
    else if i = 1 then if c = 0 then 1 else if c = 1 then -t⁻¹ else 0 else if c = i then 1 else 0
  refine ⟨u, v, fun a b c ↦ ?_⟩
  rw [sum_range_succ', sum_range_succ']
  rcases a with _ | _ | a <;> rcases b with _ | _ | b <;> rcases c with _ | _ | c <;>
    simp [u, v, limitCoeff, ht] <;> grind

/-- Over a nontrivial commutative semiring and for `r ≥ 2`, the `r × r × r` array
`limitCoeff 0 r` is not a sum of `r` products. -/
private theorem not_forall_sum_eq_limitCoeff {F : Type*} [CommSemiring F] [Nontrivial F] {r : ℕ}
    (hr : 2 ≤ r) (A B C : Matrix (Fin r) (Fin r) F) :
    ¬ ∀ a b c : Fin r, ∑ i, A a i * B b i * C c i = limitCoeff 0 r a b c := by
  intro h
  obtain ⟨z, hz⟩ : ∃ z : Fin r, (z : ℕ) = 0 := ⟨⟨0, by omega⟩, rfl⟩
  obtain ⟨o, ho⟩ : ∃ o : Fin r, (o : ℕ) = 1 := ⟨⟨1, by omega⟩, rfl⟩
  have hmul (a b : Fin r) :
      C *ᵥ (fun i ↦ A a i * B b i) = fun c : Fin r ↦ limitCoeff 0 r a b c := funext fun c ↦ by
    simp only [← h, mulVec, dotProduct, mul_comm (C c _)]
  -- The unit vectors are among these images of `C`, so `C` has a right inverse `D`.
  let D : Matrix (Fin r) (Fin r) F := .of fun i k ↦ A (if k = o then z else k) i * B k i
  have hCD : C * D = 1 := by
    ext c k
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [D, of_apply, mul_comm (C c _) (A _ _ * B _ _), h]
    grind [limitCoeff]
  have hinj := mulVec_injective_of_isUnit (.of_mul_eq_one D hCD)
  have h₁₁ : (fun i ↦ A o i * B o i) = 0 :=
    hinj (by simp only [hmul, mulVec_zero, funext_iff, Pi.zero_apply]; grind [limitCoeff])
  have h₁₀ : (fun i ↦ A o i * B z i) = fun i ↦ A z i * B o i :=
    hinj (by simp only [hmul]; grind [limitCoeff])
  -- Hence `1` is a sum of nilpotents.
  have h1 : (1 : F) = ∑ i, A z i * B o i * C o i := by simp [h, limitCoeff, ho, hz]
  refine not_isNilpotent_one (h1 ▸ isNilpotent_sum fun i _ ↦
    (Commute.all _ _).isNilpotent_mul_right ⟨2, ?_⟩)
  calc (A z i * B o i) ^ 2 = A o i * B z i * (A z i * B o i) := by rw [congrFun h₁₀ i, sq]
    _ = A z i * B z i * (A o i * B o i) := by ring
    _ = 0 := by rw [congrFun h₁₁ i, Pi.zero_apply, mul_zero]

variable {ι : Type*} [Fintype ι] {n : ι → ℕ} {F : Type*} [Field F] [TopologicalSpace F]
  [(𝓝[≠] (0 : F)).NeBot]

/-- **Rank `r ≥ 2` is not closed**: over a field with a topology in which `0` is not isolated, if
no party has dimension `0` and three distinct parties have dimension at least `r ≥ 2`, then the
tensors of rank at most `r` do not form a closed set. -/
theorem not_isClosed_setOf_isRankLE_of_ne [∀ p, NeZero (n p)] {p₀ p₁ p₂ : ι} (h₀₁ : p₀ ≠ p₁)
    (h₀₂ : p₀ ≠ p₂) (h₁₂ : p₁ ≠ p₂) {r : ℕ} (hr : 2 ≤ r) (h₀ : r ≤ n p₀) (h₁ : r ≤ n p₁)
    (h₂ : r ≤ n p₂) : ¬ IsClosed {T : (∀ p, Fin (n p)) → F | IsRankLE r T} := by
  classical
  intro hcl
  let O : Finset ι := univ \ {p₀, p₁, p₂}
  have hprod (f : ι → F) : ∏ p, f p = f p₀ * f p₁ * (f p₂ * ∏ p ∈ O, f p) := by
    rw [← prod_sdiff (subset_univ {p₀, p₁, p₂}), mul_comm, prod_insert (by simp [h₀₁, h₀₂]),
      prod_pair h₁₂]
    ring
  let S (t : F) (x : ∀ p, Fin (n p)) : F :=
    if ∀ p ∈ O, (x p : ℕ) = 0 then limitCoeff t r (x p₀) (x p₁) (x p₂) else 0
  have hS (t : F) (ht : t ≠ 0) : IsRankLE r (S t) := by
    obtain ⟨u, v, huv⟩ := exists_sum_range_eq_limitCoeff ht hr
    refine isRankLE_iff.2 ⟨fun p ↦ .of fun y i ↦ if p ∈ O then if (y : ℕ) = 0 then 1 else 0
      else if p = p₂ then v y i else u y i, funext fun x ↦ ?_⟩
    have hO : p₀ ∉ O ∧ p₁ ∉ O ∧ p₂ ∉ O := by simp [O]
    simp only [of_apply, hprod, prod_ite_of_true (s := O) (p := (· ∈ O)) fun _ hp ↦ hp,
      prod_boole, ← mul_assoc, ← sum_mul]
    simp [S, hO, h₀₂, h₁₂, ← huv, ← Fin.sum_univ_eq_sum_range]
  have hlim : Tendsto S (𝓝[≠] 0) (𝓝 (S 0)) := tendsto_pi_nhds.2 fun x ↦ by
    dsimp only [S, limitCoeff]
    split_ifs <;> first | exact tendsto_const_nhds | exact tendsto_id'.2 nhdsWithin_le_nhds
  obtain ⟨A, hA⟩ := isRankLE_iff.1 (hcl.mem_of_tendsto hlim (eventually_mem_nhdsWithin.mono hS))
  -- Fix the coordinate `0` at the other parties and absorb their factors into that of `p₂`.
  refine not_forall_sum_eq_limitCoeff hr (.of fun a i ↦ A p₀ (a.castLE h₀) i)
    (.of fun b i ↦ A p₁ (b.castLE h₁) i)
    (.of fun c i ↦ A p₂ (c.castLE h₂) i * ∏ p ∈ O, A p 0 i) fun a b c ↦ ?_
  let x : ∀ p, Fin (n p) := Function.update (Function.update (Function.update 0 p₂ (c.castLE h₂))
    p₁ (b.castLE h₁)) p₀ (a.castLE h₀)
  have hxO (p : ι) (hp : p ∈ O) : x p = 0 := by
    simp [x, show p ≠ p₀ ∧ p ≠ p₁ ∧ p ≠ p₂ by simpa [O] using hp]
  have hAO (i : Fin r) : ∏ p ∈ O, A p (x p) i = ∏ p ∈ O, A p 0 i :=
    prod_congr rfl fun p hp ↦ by rw [hxO p hp]
  have hAx := (congrFun hA x).symm
  simp only [hprod, hAO, S] at hAx
  rw [ite_eq_left fun p hp ↦ by simp [hxO p hp]] at hAx
  simpa [x, h₀₁.symm, h₀₂.symm, h₁₂.symm] using hAx

/-- **Rank `r ≥ 2` is not closed**: over a field with a topology in which `0` is not isolated, with
at least three parties, all of dimension at least `r ≥ 2`, the tensors of rank at most `r` do not
form a closed set. -/
theorem not_isClosed_setOf_isRankLE (hι : 3 ≤ Fintype.card ι) {r : ℕ} (hr : 2 ≤ r)
    (hn : ∀ p, r ≤ n p) : ¬ IsClosed {T : (∀ p, Fin (n p)) → F | IsRankLE r T} := by
  obtain ⟨p₀, p₁, p₂, h₀₁, h₀₂, h₁₂⟩ := Fintype.two_lt_card_iff.1 hι
  have (p : ι) : NeZero (n p) := ⟨by have := hn p; omega⟩
  exact not_isClosed_setOf_isRankLE_of_ne h₀₁ h₀₂ h₁₂ hr (hn _) (hn _) (hn _)

end TauCeti
