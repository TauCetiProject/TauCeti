/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.NeuralNetwork.ReLU.Constructions
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Nat.Log
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Maxima of affine maps with logarithmic depth

A binary tree of depth-`2`, width-`3` two-argument maximum gadgets
`max a b = σ(a - b) + σ(b) - σ(-b)` computes the maximum of `2 ^ k` real coordinates in depth
`k + 1`, with hidden width `3 * 2 ^ (k - i)` at hidden layer `i` (`1 ≤ i ≤ k`). Precomposing with
an affine map merges into the first layer without increasing depth or hidden widths, so the
maximum of any nonempty finite family of at most `2 ^ k` affine maps on `ℝⁿ` is computed at depth
`k + 1`. Padding any nonempty finite family `s` to `2 ^ ⌈log₂ |s|⌉` maps by repeating one member
gives depth `Nat.clog 2 s.card + 1`.

Combining networks of the same positive depth in parallel yields arbitrary finite real linear
combinations of maxima of at most `m` affine maps at depth `Nat.clog 2 m + 1`, with hidden widths
scaled by the number of summands. In particular, every signed sum (indeed every real linear
combination) of maxima of `n + 1` affine maps on `ℝⁿ` is computed at depth
`Nat.clog 2 (n + 1) + 1`. Every `ContinuousAffineMap ℝ (Fin n → ℝ) ℝ` gives an
`(Fin n → ℝ) →ᵃ[ℝ] ℝ` via `.toAffineMap` with the same underlying function, so stating the
results for `AffineMap` avoids unnecessary topological hypotheses.

Finally, `not_reluNetComputes_depth_two_max_three` proves that `(x₀, x₁) ↦ max 0 (max x₀ x₁)` on
`ℝ²` cannot be computed by any depth-`2` ReLU network, showing sharpness of the logarithmic depth
bound `Nat.clog 2 3 + 1 = 3`.

## Main statements

* `TauCeti.reluNetComputes_const`: every constant function on `ℝⁿ` is computed at every positive
  depth with all hidden widths `0`.
* `TauCeti.reluNetComputes_sum_mul`: a finite real linear combination of functions computed at the
  same positive depth `L` is computed at depth `L` with summed hidden widths.
* `TauCeti.reluNetComputes_max_two`: `(x₀, x₁) ↦ max x₀ x₁` is computed with widths `![2, 3, 1]`.
* `TauCeti.reluNetComputes_sup'_pow_two`: the maximum of `2 ^ k` coordinates is computed at depth
  `k + 1` with hidden widths `3 * 2 ^ (k - i)`.
* `TauCeti.reluNetComputes_sup'_affine_pow_two`,
  `TauCeti.reluNetComputes_sup'_affine_of_card_le`,
  `TauCeti.reluNetComputes_sup'_affine_clog`: maxima of `2 ^ k`, at most `2 ^ k`, or arbitrarily
  many affine maps on `ℝⁿ` at logarithmic depth.
* `TauCeti.reluNetComputes_sum_mul_sup'_affine_of_card_le_pow`,
  `TauCeti.reluNetComputes_sum_mul_sup'_affine_of_card_le`,
  `TauCeti.reluNetComputes_sum_mul_sup'_affine`: finite real linear combinations of maxima of
  affine maps at depth `Nat.clog 2 m + 1` (in particular `Nat.clog 2 (n + 1) + 1` for maxima of
  `n + 1` affine maps).
* `TauCeti.not_reluNetComputes_depth_two_max_three`: no ReLU network of depth `2` computes
  `(x₀, x₁) ↦ max 0 (max x₀ x₁)` on `ℝ²`.

## References

* Raman Arora, Amitabh Basu, Poorya Mianjy and Anirbit Mukherjee, *Understanding Deep Neural
  Networks with Rectified Linear Units*, ICLR 2018, Lemma D.3.
* Christoph Hertrich, Amitabh Basu, Marco Di Summa and Martin Skutella, *Towards lower bounds on
  the depth of ReLU neural networks*, SIAM J. Discrete Math. 37 (2023), Lemma 1.2, Figures 1–2,
  and Section 1.
-/

public section

namespace TauCeti

open Matrix

/-! ### Auxiliary network operations -/

/-- Computability depends on the depth and widths only through their values. -/
theorem ReLUNetComputes.congr_widths {L L' n : ℕ} {d : Fin (L + 1) → ℕ} {d' : Fin (L' + 1) → ℕ}
    {f : (Fin n → ℝ) → ℝ} (h : ReLUNetComputes d f) (hL : L = L')
    (hd : ∀ i : Fin (L + 1), d' (Fin.cast (by rw [hL]) i) = d i) : ReLUNetComputes d' f :=
  reluNetComputes_iff_reluNetRealizes.mpr
    ((reluNetComputes_iff_reluNetRealizes.mp h).congr_widths hL hd)

/-- Precomposing a scalar network of depth `L ≥ 1` with an affine map `x ↦ W *ᵥ x + b` keeps the
depth and all hidden widths, changing only the input width to `n`. -/
theorem ReLUNetComputes.comp_affine {L n k : ℕ} {d : Fin (L + 1) → ℕ} (hL : L ≠ 0)
    {h : (Fin k → ℝ) → ℝ} (hh : ReLUNetComputes d h) (W : Matrix (Fin k) (Fin n) ℝ)
    (b : Fin k → ℝ) :
    ReLUNetComputes (Fin.cons n (Fin.tail d) : Fin (L + 1) → ℕ) fun x => h (W *ᵥ x + b) :=
  reluNetComputes_iff_reluNetRealizes.mpr
    ((reluNetComputes_iff_reluNetRealizes.mp hh).comp_affine hL W b)

/-- Vector-valued version of `reluNetComputes_const` with output width `1` and zero hidden widths,
proved by induction on the depth `L ≥ 1`. -/
private theorem reluNetRealizes_const {L : ℕ} (hL : L ≠ 0) (n : ℕ) (c : ℝ) :
    ReLUNetRealizes
      (fun i : Fin (L + 1) => if i = 0 then n else if i = Fin.last L then 1 else 0)
      fun (_ : Fin n → ℝ) (_ : Fin 1) => c := by
  induction L generalizing n with
  | zero => exact absurd rfl hL
  | succ L ih =>
    rcases L with _ | L
    · exact reluNetRealizes_depth_one_iff.mpr ⟨by simp, by simp, 0, fun _ => c, fun _ => by simp⟩
    · have h0 := (ih (Nat.succ_ne_zero L) 0).comp_relu_affine (Nat.succ_ne_zero L)
        (0 : Matrix (Fin 0) (Fin n) ℝ) 0
      refine h0.congr_widths rfl fun i => ?_
      refine Fin.cases (by simp) (fun j => ?_) i
      simp only [Fin.cast_eq_self, Fin.cons_succ, Fin.succ_ne_zero, ↓reduceIte]
      by_cases hj : j = Fin.last (L + 1)
      · subst hj
        simp [Fin.succ_last]
      · have hj' : j.succ ≠ Fin.last (L + 2) := by
          intro h
          exact hj (Fin.succ_injective _ (h.trans (Fin.succ_last (L + 1)).symm))
        simp only [hj, hj', ↓reduceIte]
        split_ifs <;> rfl

/-- Every constant function on `ℝⁿ` is computed at every depth `L ≥ 1` with all hidden layers of
width `0`: the output bias supplies the constant regardless of the empty hidden layers. -/
theorem reluNetComputes_const {L : ℕ} (hL : L ≠ 0) (n : ℕ) (c : ℝ) :
    ReLUNetComputes
      (fun i : Fin (L + 1) => if i = 0 then n else if i = Fin.last L then 1 else 0)
      fun _ : Fin n → ℝ => c :=
  reluNetComputes_iff_reluNetRealizes.mpr (reluNetRealizes_const hL n c)

/-- A finite real linear combination `x ↦ ∑ j ∈ s, c j * f j x` of functions computed by ReLU
networks of the same positive depth `L` is computed at depth `L`, with each hidden width the sum
of the corresponding hidden widths of the summands. -/
theorem reluNetComputes_sum_mul {L n : ℕ} (hL : L ≠ 0) {ι : Type*} (s : Finset ι)
    (d : ι → Fin (L + 1) → ℕ) (f : ι → (Fin n → ℝ) → ℝ)
    (hf : ∀ j ∈ s, ReLUNetComputes (d j) (f j)) (c : ι → ℝ) :
    ReLUNetComputes
      (fun i => if i = 0 then n else if i = Fin.last L then 1 else ∑ j ∈ s, d j i)
      fun x => ∑ j ∈ s, c j * f j x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using reluNetComputes_const hL n 0
  | insert a s ha ih =>
    have hfa : ReLUNetComputes (d a) (f a) := hf a (Finset.mem_insert_self a s)
    have hfs := ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hadd := hfa.mul_add_mul_add_const hfs hL (c a) 1 0
    have hfun : (fun x => c a * f a x + 1 * ∑ j ∈ s, c j * f j x + 0) =
        fun x => ∑ j ∈ insert a s, c j * f j x := by
      funext x
      simp [Finset.sum_insert ha]
    rw [hfun] at hadd
    refine hadd.congr_widths rfl fun i => ?_
    simp only [Fin.cast_eq_self, mem_hiddenLayers]
    by_cases h0 : i = 0
    · subst h0
      simp [hfa.input_width]
    · by_cases hl : i = Fin.last L
      · subst hl
        simp [h0, hfa.output_width]
      · simp [h0, hl, Finset.sum_insert ha]

/-! ### Binary-tree maxima of coordinates -/

/-- The maximum of two real numbers is computed by a ReLU network of depth `2` and hidden width
`3`, via `max a b = σ(a - b) + σ(b) - σ(-b)` (Hertrich et al., Figure 1). -/
theorem reluNetComputes_max_two :
    ReLUNetComputes ![2, 3, 1] fun x : Fin 2 → ℝ => max (x 0) (x 1) := by
  refine reluNetComputes_depth_two_iff.mpr
    ⟨![![1, -1], ![0, 1], ![0, -1]], 0, ![1, 1, -1], 0, fun x => ?_⟩
  have h1 : max 0 (x 1) - max 0 (-x 1) = x 1 := by
    rw [max_comm 0, max_comm 0]
    exact max_zero_sub_max_neg_zero_eq_self (x 1)
  have h2 : max 0 (x 0 - x 1) + x 1 = max (x 0) (x 1) := by
    rw [← max_add_add_right, zero_add, sub_add_cancel, max_comm]
  simp only [Fin.sum_univ_three, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
    Pi.zero_apply, add_zero, one_mul, zero_mul, neg_mul, zero_add, ← sub_eq_add_neg, zero_sub]
  linarith

/-- Splitting a maximum over `Fin (a + b)` into the maximum of the first `a` and last `b`
entries. -/
private theorem sup'_fin_add {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (x : Fin (a + b) → ℝ) :
    Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) x =
      max (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, ha⟩⟩) (x ∘ Fin.castAdd b))
        (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hb⟩⟩) (x ∘ Fin.natAdd a)) := by
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun i _ => ?_
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · exact le_trans (Finset.le_sup' (x ∘ Fin.castAdd b) (Finset.mem_univ j)) (le_max_left _ _)
    · exact le_trans (Finset.le_sup' (x ∘ Fin.natAdd a) (Finset.mem_univ j)) (le_max_right _ _)
  · refine max_le ?_ ?_
    · exact Finset.sup'_le _ _ fun j _ => Finset.le_sup' x (Finset.mem_univ (Fin.castAdd b j))
    · exact Finset.sup'_le _ _ fun j _ => Finset.le_sup' x (Finset.mem_univ (Fin.natAdd a j))

/-- Reindexing the input dimension along a proof `n = m` preserves `ReLUNetComputes`. -/
private theorem reluNetComputes_cast_input {L n m : ℕ} {d : Fin (L + 1) → ℕ} (hnm : n = m)
    {f : (Fin n → ℝ) → ℝ} (hf : ReLUNetComputes d f) :
    ReLUNetComputes d fun x : Fin m → ℝ => f (x ∘ Fin.cast hnm) := by
  subst hnm
  exact hf

/-- Width arithmetic for the inductive step of the binary-tree maximum network. -/
private theorem maxTreeWidth_append_step (k : ℕ) (i : Fin (k + 3)) :
    (fun i : Fin (k + 3) =>
      if i = 0 then 2 ^ (k + 1)
      else if i = Fin.last (k + 2) then 1
      else 3 * 2 ^ (k + 1 - i.val)) i =
      (Fin.append
        (Fin.init
          ((fun j : Fin (k + 2) =>
              if j = 0 then 2 ^ k
              else if j = Fin.last (k + 1) then 1
              else 3 * 2 ^ (k - j.val)) +
            fun j : Fin (k + 2) =>
              if j = 0 then 2 ^ k
              else if j = Fin.last (k + 1) then 1
              else 3 * 2 ^ (k - j.val)))
        (Fin.tail (![2, 3, 1] : Fin 3 → ℕ)) : Fin ((k + 1) + 2) → ℕ) i := by
  refine Fin.addCases (m := k + 1) (n := 2) (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left]
    simp only [Fin.init, Pi.add_apply, Fin.ext_iff, Fin.val_castAdd, Fin.val_castSucc,
      Fin.val_zero, Fin.val_last]
    have hj : j.val < k + 1 := j.isLt
    by_cases hj0 : j.val = 0
    · simp only [hj0, ↓reduceIte]
      rw [pow_succ, mul_two]
    · have hne1 : j.val ≠ k + 2 := by omega
      have hne2 : j.val ≠ k + 1 := by omega
      simp only [hj0, hne1, hne2, ↓reduceIte]
      have hsub : k + 1 - j.val = (k - j.val) + 1 := by omega
      rw [hsub, pow_succ, mul_two]
      ring
  · rw [Fin.append_right]
    fin_cases j
    · simp [Fin.ext_iff, Fin.tail]
    · simp [Fin.ext_iff, Fin.tail]

/-- The maximum of `2 ^ k` real coordinates is computed by a ReLU network of depth `k + 1` with
hidden widths `3 * 2 ^ (k - i)` at layer `i` (`1 ≤ i ≤ k`), obtained by pairing inputs through a
binary tree of depth-`2`, width-`3` maxima (Hertrich et al., Lemma 1.2 and Figure 2; Arora et al.,
Lemma D.3). -/
theorem reluNetComputes_sup'_pow_two (k : ℕ) :
    ReLUNetComputes
      (fun i : Fin (k + 2) =>
        if i = 0 then 2 ^ k else if i = Fin.last (k + 1) then 1 else 3 * 2 ^ (k - i.val))
      fun x : Fin (2 ^ k) → ℝ => Finset.univ.sup' Finset.univ_nonempty x := by
  induction k with
  | zero =>
    refine reluNetComputes_iff_reluNetRealizes.mpr
      (reluNetRealizes_depth_one_iff.mpr ⟨by simp, by simp, 1, 0, fun x => ?_⟩)
    funext i
    obtain rfl := Subsingleton.elim i 0
    simp
  | succ k ih =>
    have hpar := (reluNetComputes_iff_reluNetRealizes.mp ih).parallel
      (reluNetComputes_iff_reluNetRealizes.mp ih)
    have hcomp := reluNetComputes_max_two.comp hpar (Nat.succ_ne_zero k)
    have hpow : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by rw [pow_succ, mul_two]
    have hpos : 0 < 2 ^ k := by positivity
    have hcast := reluNetComputes_cast_input hpow hcomp
    have hfun :
        (fun x : Fin (2 ^ (k + 1)) → ℝ =>
          ((fun y : Fin 2 → ℝ => max (y 0) (y 1)) ∘
            fun z : Fin (2 ^ k + 2 ^ k) → ℝ =>
              Fin.append
                (fun _ : Fin 1 =>
                  Finset.univ.sup' Finset.univ_nonempty (z ∘ Fin.castAdd (2 ^ k)))
                (fun _ : Fin 1 =>
                  Finset.univ.sup' Finset.univ_nonempty (z ∘ Fin.natAdd (2 ^ k))))
            (x ∘ Fin.cast hpow)) =
        fun x : Fin (2 ^ (k + 1)) → ℝ => Finset.univ.sup' Finset.univ_nonempty x := by
      funext x
      have h0 : (0 : Fin (1 + 1)) = Fin.castAdd 1 0 := rfl
      have h1 : (1 : Fin (1 + 1)) = Fin.natAdd 1 0 := rfl
      have hsplit := sup'_fin_add hpos hpos (x ∘ Fin.cast hpow)
      simp only [Function.comp_apply] at hsplit ⊢
      rw [h0, h1, Fin.append_left, Fin.append_right, ← hsplit]
      refine le_antisymm
        (Finset.sup'_le _ _ fun i _ => Finset.le_sup' x (Finset.mem_univ (Fin.cast hpow i)))
        (Finset.sup'_le _ _ fun i _ => ?_)
      simpa only [Fin.cast_cast, Fin.cast_refl, id_eq] using
        Finset.le_sup' (fun j => x (Fin.cast hpow j)) (Finset.mem_univ (Fin.cast hpow.symm i))
    rw [hfun] at hcast
    exact hcast.congr_widths rfl (maxTreeWidth_append_step k)

/-! ### Maxima of affine maps with logarithmic depth -/

/-- Any finite family of affine maps on `ℝⁿ` is given by `x ↦ W *ᵥ x + b`. -/
private theorem affineMap_family_eq_mulVec_add {n m : ℕ}
    (ℓ : Fin m → (Fin n → ℝ) →ᵃ[ℝ] ℝ) :
    ∃ (W : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ),
      ∀ x i, (W *ᵥ x + b) i = ℓ i x := by
  refine ⟨Matrix.of fun i j => (ℓ i).linear (Pi.single j 1), fun i => ℓ i 0, fun x i => ?_⟩
  have hx : x = ∑ j : Fin n, x j • Pi.single j (1 : ℝ) := by
    funext k
    simp [Pi.single_apply]
  have hlin : (ℓ i).linear x = ∑ j : Fin n, (ℓ i).linear (Pi.single j 1) * x j := by
    conv_lhs => rw [hx]
    simp [map_sum, map_smul, mul_comm]
  have hdecomp : ℓ i x = (ℓ i).linear x + ℓ i 0 := by
    simpa only [vadd_eq_add, add_zero] using (ℓ i).map_vadd 0 x
  simp only [Pi.add_apply, mulVec, dotProduct, Matrix.of_apply, hdecomp, hlin]

/-- The maximum of `2 ^ k` affine maps on `ℝⁿ` is computed by a ReLU network of depth `k + 1`
with hidden widths `3 * 2 ^ (k - i)` at layer `i` (`1 ≤ i ≤ k`) (Hertrich et al., Lemma 1.2;
Arora et al., Lemma D.3). -/
theorem reluNetComputes_sup'_affine_pow_two {n : ℕ} (k : ℕ)
    (ℓ : Fin (2 ^ k) → (Fin n → ℝ) →ᵃ[ℝ] ℝ) :
    ReLUNetComputes
      (fun i : Fin (k + 2) =>
        if i = 0 then n else if i = Fin.last (k + 1) then 1 else 3 * 2 ^ (k - i.val))
      fun x => Finset.univ.sup' Finset.univ_nonempty fun i => ℓ i x := by
  obtain ⟨W, b, hWb⟩ := affineMap_family_eq_mulVec_add ℓ
  have h := (reluNetComputes_sup'_pow_two k).comp_affine (Nat.succ_ne_zero k) W b
  have hfun : (fun x => Finset.univ.sup' Finset.univ_nonempty (W *ᵥ x + b)) =
      fun x => Finset.univ.sup' Finset.univ_nonempty fun i => ℓ i x := by
    funext x
    congr 1
    funext i
    exact hWb x i
  rw [hfun] at h
  refine h.congr_widths rfl fun i => ?_
  refine Fin.cases (by simp) (fun j => ?_) i
  simp [Fin.tail]

/-- The maximum of a nonempty finite family of at most `2 ^ k` affine maps on `ℝⁿ` is computed by
a ReLU network of depth `k + 1` with hidden widths `3 * 2 ^ (k - i)` at layer `i` (`1 ≤ i ≤ k`),
by repeating one member to pad the family to `2 ^ k` maps. -/
theorem reluNetComputes_sup'_affine_of_card_le {n k : ℕ} {ι : Type*} {s : Finset ι}
    (hs : s.Nonempty) (hcard : s.card ≤ 2 ^ k) (ℓ : ι → (Fin n → ℝ) →ᵃ[ℝ] ℝ) :
    ReLUNetComputes
      (fun i : Fin (k + 2) =>
        if i = 0 then n else if i = Fin.last (k + 1) then 1 else 3 * 2 ^ (k - i.val))
      fun x => s.sup' hs fun i => ℓ i x := by
  have ⟨i₀, hi₀⟩ := hs
  let φ : Fin (2 ^ k) → ι := fun j =>
    if h : j.val < s.card then (s.equivFin.symm ⟨j.val, h⟩).val else i₀
  have hφ_mem : ∀ j, φ j ∈ s := fun j => by
    dsimp [φ]
    split_ifs with h
    · exact (s.equivFin.symm ⟨j.val, h⟩).property
    · exact hi₀
  have hφ_surj : ∀ a ∈ s, ∃ j, φ j = a := fun a ha => by
    let e := s.equivFin ⟨a, ha⟩
    refine ⟨⟨e.val, lt_of_lt_of_le e.isLt hcard⟩, ?_⟩
    simp [φ, e, e.isLt]
  have hfun : (fun x => Finset.univ.sup' Finset.univ_nonempty fun j => ℓ (φ j) x) =
      fun x => s.sup' hs fun i => ℓ i x := by
    funext x
    apply le_antisymm
    · exact Finset.sup'_le _ _ fun j _ => Finset.le_sup' (fun i => ℓ i x) (hφ_mem j)
    · refine Finset.sup'_le _ _ fun a ha => ?_
      obtain ⟨j, rfl⟩ := hφ_surj a ha
      exact Finset.le_sup' (fun j => ℓ (φ j) x) (Finset.mem_univ j)
  rw [← hfun]
  exact reluNetComputes_sup'_affine_pow_two k fun j => ℓ (φ j)

/-- The maximum of a nonempty finite family `s` of affine maps on `ℝⁿ` is computed by a ReLU
network of depth `Nat.clog 2 s.card + 1` with hidden widths `3 * 2 ^ (Nat.clog 2 s.card - i)`
at layer `i`. -/
theorem reluNetComputes_sup'_affine_clog {n : ℕ} {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (ℓ : ι → (Fin n → ℝ) →ᵃ[ℝ] ℝ) :
    ReLUNetComputes
      (fun i : Fin (Nat.clog 2 s.card + 2) =>
        if i = 0 then n
        else if i = Fin.last (Nat.clog 2 s.card + 1) then 1
        else 3 * 2 ^ (Nat.clog 2 s.card - i.val))
      fun x => s.sup' hs fun i => ℓ i x :=
  reluNetComputes_sup'_affine_of_card_le hs (Nat.le_pow_clog Nat.one_lt_two s.card) ℓ

/-! ### Linear combinations of maxima of affine maps -/

/-- A finite real linear combination of maxima of at most `2 ^ k` affine maps on `ℝⁿ` is computed
by a ReLU network of depth `k + 1` with hidden widths `t.card * (3 * 2 ^ (k - i))` at layer `i`
(`1 ≤ i ≤ k`). -/
theorem reluNetComputes_sum_mul_sup'_affine_of_card_le_pow {n k : ℕ} {κ ι : Type*}
    (t : Finset κ) (c : κ → ℝ) (s : κ → Finset ι) (hs : ∀ j, (s j).Nonempty)
    (hcard : ∀ j ∈ t, (s j).card ≤ 2 ^ k) (ℓ : κ → ι → (Fin n → ℝ) →ᵃ[ℝ] ℝ) :
    ReLUNetComputes
      (fun i : Fin (k + 2) =>
        if i = 0 then n
        else if i = Fin.last (k + 1) then 1
        else t.card * (3 * 2 ^ (k - i.val)))
      fun x => ∑ j ∈ t, c j * (s j).sup' (hs j) fun i => ℓ j i x := by
  let d : Fin (k + 2) → ℕ := fun i =>
    if i = 0 then n else if i = Fin.last (k + 1) then 1 else 3 * 2 ^ (k - i.val)
  have h := reluNetComputes_sum_mul (Nat.succ_ne_zero k) t (fun _ => d)
    (fun j x => (s j).sup' (hs j) fun i => ℓ j i x)
    (fun j hj => reluNetComputes_sup'_affine_of_card_le (hs j) (hcard j hj) (ℓ j)) c
  refine h.congr_widths rfl fun i => ?_
  by_cases h0 : i = 0
  · subst h0
    simp
  · by_cases hl : i = Fin.last (k + 1)
    · subst hl
      simp
    · simp [d, h0, hl]

/-- A finite real linear combination of maxima of at most `m` affine maps on `ℝⁿ` is computed by a
ReLU network of depth `Nat.clog 2 m + 1` with hidden widths
`t.card * (3 * 2 ^ (Nat.clog 2 m - i))` at layer `i` (Hertrich et al., Lemma 1.2; Arora et al.,
Lemma D.3). -/
theorem reluNetComputes_sum_mul_sup'_affine_of_card_le {n m : ℕ} {κ ι : Type*}
    (t : Finset κ) (c : κ → ℝ) (s : κ → Finset ι) (hs : ∀ j, (s j).Nonempty)
    (hcard : ∀ j ∈ t, (s j).card ≤ m) (ℓ : κ → ι → (Fin n → ℝ) →ᵃ[ℝ] ℝ) :
    ReLUNetComputes
      (fun i : Fin (Nat.clog 2 m + 2) =>
        if i = 0 then n
        else if i = Fin.last (Nat.clog 2 m + 1) then 1
        else t.card * (3 * 2 ^ (Nat.clog 2 m - i.val)))
      fun x => ∑ j ∈ t, c j * (s j).sup' (hs j) fun i => ℓ j i x :=
  reluNetComputes_sum_mul_sup'_affine_of_card_le_pow t c s hs
    (fun j hj => (hcard j hj).trans (Nat.le_pow_clog Nat.one_lt_two m)) ℓ

/-- A real linear combination of `q` maxima of `m + 1` affine maps on `ℝⁿ` is computed by a ReLU
network of depth `Nat.clog 2 (m + 1) + 1` with hidden widths
`q * (3 * 2 ^ (Nat.clog 2 (m + 1) - i))` at layer `i`. Taking `m = n` gives depth
`⌈log₂ (n + 1)⌉ + 1` for every signed sum of maxima of `n + 1` affine maps (Hertrich et al.,
Lemma 1.2; Arora et al., Lemma D.3). -/
theorem reluNetComputes_sum_mul_sup'_affine {n q m : ℕ} (c : Fin q → ℝ)
    (ℓ : Fin q → Fin (m + 1) → (Fin n → ℝ) →ᵃ[ℝ] ℝ) :
    ReLUNetComputes
      (fun i : Fin (Nat.clog 2 (m + 1) + 2) =>
        if i = 0 then n
        else if i = Fin.last (Nat.clog 2 (m + 1) + 1) then 1
        else q * (3 * 2 ^ (Nat.clog 2 (m + 1) - i.val)))
      fun x => ∑ j, c j * Finset.univ.sup' Finset.univ_nonempty fun i => ℓ j i x := by
  have h := reluNetComputes_sum_mul_sup'_affine_of_card_le (m := m + 1)
    (Finset.univ : Finset (Fin q)) c (fun _ => (Finset.univ : Finset (Fin (m + 1))))
    (fun _ => Finset.univ_nonempty) (fun _ _ => by simp) ℓ
  simpa using h

/-! ### Depth lower bound and worked examples -/

/-- Away from zero, the rectifier is locally affine, so its centered second difference vanishes. -/
private theorem secondDiff_max_zero_of_abs_lt {s t : ℝ} (h : |t| < |s|) :
    max 0 (s + t) + max 0 (s - t) - 2 * max 0 s = 0 := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have hlt : |t| < -s := by simpa [abs_of_neg hs] using h
    have h1 : s + t ≤ 0 := by linarith [(abs_lt.mp hlt).right]
    have h2 : s - t ≤ 0 := by linarith [(abs_lt.mp hlt).left]
    rw [max_eq_left h1, max_eq_left h2, max_eq_left hs.le]
    ring
  · exact absurd h (by simp [abs_nonneg])
  · have hlt : |t| < s := by simpa [abs_of_pos hs] using h
    have h1 : 0 ≤ s + t := by linarith [(abs_lt.mp hlt).left]
    have h2 : 0 ≤ s - t := by linarith [(abs_lt.mp hlt).right]
    rw [max_eq_right h1, max_eq_right h2, max_eq_right hs.le]
    ring

/-- For a finite family of affine lines `α i * t + b i`, choosing `a` past all roots ensures that
the zeros at `a` and `-a` coincide. -/
private theorem exists_pos_diag_zero_iff {k : ℕ} (α b : Fin k → ℝ) :
    ∃ a : ℝ, 0 < a ∧ ∀ i, (α i * a + b i = 0 ↔ α i * (-a) + b i = 0) := by
  let a : ℝ := 1 + ∑ i, |b i| / |α i|
  have ha : 0 < a := by
    have hnn : 0 ≤ ∑ i, |b i| / |α i| :=
      Finset.sum_nonneg fun i _ => div_nonneg (abs_nonneg _) (abs_nonneg _)
    linarith
  refine ⟨a, ha, fun i => ?_⟩
  by_cases hα : α i = 0
  · simp [hα]
  · have hle : |b i| / |α i| ≤ ∑ j, |b j| / |α j| :=
      Finset.single_le_sum (f := fun j => |b j| / |α j|)
        (fun j _ => div_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ i)
    have hmul : |b i| < a * |α i| := (div_lt_iff₀ (abs_pos.mpr hα)).mp (by linarith)
    have hne : ∀ s : ℝ, |s| = a → α i * s + b i ≠ 0 := fun s hs heq => by
      have habs : |α i * s| = |b i| := by rw [eq_neg_of_add_eq_zero_left heq, abs_neg]
      rw [abs_mul, hs, mul_comm] at habs
      linarith
    exact iff_of_false (hne a (abs_of_pos ha)) (hne (-a) (by rw [abs_neg, abs_of_pos ha]))

/-- If `0 < ε ≤ 1 / M` with `0 < M` and `|γ| / |d| < M` for `d ≠ 0`, then `|γ * ε| < |d|`. -/
private theorem abs_mul_lt_of_div_lt {γ d ε M : ℝ} (hd : d ≠ 0) (hε : 0 < ε) (hM : 0 < M)
    (hεM : ε ≤ 1 / M) (hlt : |γ| / |d| < M) : |γ * ε| < |d| := by
  rw [abs_mul, abs_of_pos hε]
  have h1 : |γ| < M * |d| := (div_lt_iff₀ (abs_pos.mpr hd)).mp hlt
  have h2 : |γ| * ε ≤ |γ| * (1 / M) := mul_le_mul_of_nonneg_left hεM (abs_nonneg _)
  have h3 : |γ| * (1 / M) < |d| := by
    rw [mul_one_div, div_lt_iff₀ hM]
    linarith
  linarith

/-- Expanding the transverse second difference along `(1, -1)` of a depth-`2` ReLU network on
`ℝ²` at `(s, s)` as a sum of per-unit second differences. -/
private theorem depth_two_secondDiff_eq_sum {k : ℕ} (w : Fin k → Fin 2 → ℝ) (b v : Fin k → ℝ)
    (c s ε : ℝ) :
    (∑ i, v i * max 0 (w i ⬝ᵥ ![s + ε, s - ε] + b i) + c) +
      (∑ i, v i * max 0 (w i ⬝ᵥ ![s - ε, s + ε] + b i) + c) -
      2 * (∑ i, v i * max 0 (w i ⬝ᵥ ![s, s] + b i) + c) =
    ∑ i, v i * (max 0 (((w i 0 + w i 1) * s + b i) + (w i 0 - w i 1) * ε) +
      max 0 (((w i 0 + w i 1) * s + b i) - (w i 0 - w i 1) * ε) -
      2 * max 0 ((w i 0 + w i 1) * s + b i)) := by
  have hterm : ∀ i,
      v i * max 0 (w i ⬝ᵥ ![s + ε, s - ε] + b i) +
        v i * max 0 (w i ⬝ᵥ ![s - ε, s + ε] + b i) -
        2 * (v i * max 0 (w i ⬝ᵥ ![s, s] + b i)) =
      v i * (max 0 (((w i 0 + w i 1) * s + b i) + (w i 0 - w i 1) * ε) +
        max 0 (((w i 0 + w i 1) * s + b i) - (w i 0 - w i 1) * ε) -
        2 * max 0 ((w i 0 + w i 1) * s + b i)) := fun i => by
    simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring_nf
  rw [mul_add, Finset.mul_sum]
  have hsum : (∑ i, v i * max 0 (w i ⬝ᵥ ![s + ε, s - ε] + b i)) +
      (∑ i, v i * max 0 (w i ⬝ᵥ ![s - ε, s + ε] + b i)) -
      (∑ i, 2 * (v i * max 0 (w i ⬝ᵥ ![s, s] + b i))) =
      ∑ i, v i * (max 0 (((w i 0 + w i 1) * s + b i) + (w i 0 - w i 1) * ε) +
        max 0 (((w i 0 + w i 1) * s + b i) - (w i 0 - w i 1) * ε) -
        2 * max 0 ((w i 0 + w i 1) * s + b i)) := by
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← hterm]
  linarith

/-- Any depth-`2` ReLU network on `ℝ²` has the same transverse second difference along `(1, -1)`
at `(a, a)` and `(-a, -a)` for some `0 < ε < a`, because its breakpoints form a union of full
lines rather than half-lines. -/
private theorem exists_diag_secondDiff_eq {k : ℕ} (w : Fin k → Fin 2 → ℝ) (b v : Fin k → ℝ)
    (c : ℝ) :
    ∃ a ε : ℝ, 0 < ε ∧ ε < a ∧
      let g : (Fin 2 → ℝ) → ℝ := fun x => ∑ i, v i * max 0 (w i ⬝ᵥ x + b i) + c
      g ![a + ε, a - ε] + g ![a - ε, a + ε] - 2 * g ![a, a] =
        g ![-a + ε, -a - ε] + g ![-a - ε, -a + ε] - 2 * g ![-a, -a] := by
  let α : Fin k → ℝ := fun i => w i 0 + w i 1
  let γ : Fin k → ℝ := fun i => w i 0 - w i 1
  obtain ⟨a, ha, hzero⟩ := exists_pos_diag_zero_iff α b
  let M : ℝ := 1 + ∑ i, (|γ i| / |α i * a + b i| + |γ i| / |α i * (-a) + b i|)
  have hM : 1 ≤ M := by
    have : 0 ≤ ∑ i, (|γ i| / |α i * a + b i| + |γ i| / |α i * (-a) + b i|) :=
      Finset.sum_nonneg fun i _ => add_nonneg (div_nonneg (abs_nonneg _) (abs_nonneg _))
        (div_nonneg (abs_nonneg _) (abs_nonneg _))
    linarith
  let ε : ℝ := min (a / 2) (1 / M)
  have hεpos : 0 < ε := lt_min (by linarith) (div_pos one_pos (by linarith))
  have hεlt : ε < a := (min_le_left _ _).trans_lt (by linarith)
  have hεM : ε ≤ 1 / M := min_le_right _ _
  refine ⟨a, ε, hεpos, hεlt, ?_⟩
  dsimp only
  rw [depth_two_secondDiff_eq_sum w b v c a ε, depth_two_secondDiff_eq_sum w b v c (-a) ε]
  refine Finset.sum_congr rfl fun i _ => ?_
  change v i * (max 0 ((α i * a + b i) + γ i * ε) + max 0 ((α i * a + b i) - γ i * ε) -
      2 * max 0 (α i * a + b i)) =
    v i * (max 0 ((α i * (-a) + b i) + γ i * ε) + max 0 ((α i * (-a) + b i) - γ i * ε) -
      2 * max 0 (α i * (-a) + b i))
  by_cases hi : α i * a + b i = 0
  · rw [hi, (hzero i).mp hi]
  · have hi' : α i * (-a) + b i ≠ 0 := mt (hzero i).mpr hi
    have hsum_le : |γ i| / |α i * a + b i| + |γ i| / |α i * (-a) + b i| ≤
        ∑ j, (|γ j| / |α j * a + b j| + |γ j| / |α j * (-a) + b j|) :=
      Finset.single_le_sum (f := fun j => |γ j| / |α j * a + b j| + |γ j| / |α j * (-a) + b j|)
        (fun j _ => add_nonneg (div_nonneg (abs_nonneg _) (abs_nonneg _))
          (div_nonneg (abs_nonneg _) (abs_nonneg _))) (Finset.mem_univ i)
    have hnn1 : 0 ≤ |γ i| / |α i * a + b i| := div_nonneg (abs_nonneg _) (abs_nonneg _)
    have hnn2 : 0 ≤ |γ i| / |α i * (-a) + b i| := div_nonneg (abs_nonneg _) (abs_nonneg _)
    rw [secondDiff_max_zero_of_abs_lt (abs_mul_lt_of_div_lt hi hεpos (by linarith) hεM
        (by linarith)),
      secondDiff_max_zero_of_abs_lt (abs_mul_lt_of_div_lt hi' hεpos (by linarith) hεM
        (by linarith))]

/-- No ReLU network of depth `2` computes `(x₀, x₁) ↦ max 0 (max x₀ x₁)` on `ℝ²` (Mukherjee and
Basu; Hertrich et al., Section 1): depth `3 = ⌈log₂ 3⌉ + 1` is sharp for maxima of three affine
maps on `ℝ²`. -/
theorem not_reluNetComputes_depth_two_max_three {d : Fin 3 → ℕ} :
    ¬ ReLUNetComputes d fun x : Fin 2 → ℝ => max 0 (max (x 0) (x 1)) := by
  intro h
  have hd : ReLUNetComputes ![2, d 1, 1] fun x : Fin 2 → ℝ => max 0 (max (x 0) (x 1)) := by
    refine h.congr_widths rfl fun i => ?_
    fin_cases i
    · exact h.input_width.symm
    · rfl
    · exact h.output_width.symm
  obtain ⟨w, b, v, c, hf⟩ := reluNetComputes_depth_two_iff.mp hd
  obtain ⟨a, ε, hεpos, hεlt, heq⟩ := exists_diag_secondDiff_eq w b v c
  dsimp only at heq
  simp only [← hf, Matrix.cons_val_zero, Matrix.cons_val_one] at heq
  have h1 : max 0 (max (a + ε) (a - ε)) = a + ε := by
    rw [max_eq_left (by linarith : a - ε ≤ a + ε), max_eq_right (by linarith)]
  have h2 : max 0 (max (a - ε) (a + ε)) = a + ε := by
    rw [max_eq_right (by linarith : a - ε ≤ a + ε), max_eq_right (by linarith)]
  have h3 : max 0 (max a a) = a := by
    rw [max_self, max_eq_right (by linarith)]
  have h4 : max 0 (max (-a + ε) (-a - ε)) = 0 := by
    rw [max_eq_left (by linarith : -a - ε ≤ -a + ε), max_eq_left (by linarith)]
  have h5 : max 0 (max (-a - ε) (-a + ε)) = 0 := by
    rw [max_eq_right (by linarith : -a - ε ≤ -a + ε), max_eq_left (by linarith)]
  have h6 : max 0 (max (-a) (-a)) = 0 := by
    rw [max_self, max_eq_left (by linarith)]
  rw [h1, h2, h3, h4, h5, h6] at heq
  linarith

/-- Worked example: at `k = 0`, a single affine map on `ℝⁿ` is computed at depth `1` with widths
`![n, 1]`. -/
example {n : ℕ} (ℓ : (Fin n → ℝ) →ᵃ[ℝ] ℝ) :
    ReLUNetComputes ![n, 1] fun x => ℓ x := by
  have h := reluNetComputes_sup'_affine_pow_two 0 (fun _ : Fin 1 => ℓ)
  have hfun : (fun x => Finset.univ.sup' Finset.univ_nonempty fun _ : Fin (2 ^ 0) => ℓ x) =
      fun x => ℓ x := by
    funext x
    simp
  rw [hfun] at h
  refine h.congr_widths rfl fun i => ?_
  fin_cases i <;> rfl

/-- Worked example (Hertrich et al., Figure 2): the maximum of four real numbers is computed by a
ReLU network of depth `3` with hidden widths `6` and `3`. -/
example :
    ReLUNetComputes ![4, 6, 3, 1]
      fun x : Fin 4 → ℝ => Finset.univ.sup' Finset.univ_nonempty x := by
  refine (reluNetComputes_sup'_pow_two 2).congr_widths rfl fun i => ?_
  fin_cases i <;> rfl

/-- Worked example: the ceiling binary logarithms `Nat.clog 2 (n + 1)` for `n = 0, 1, 2, 3, 4` are
`0, 1, 2, 2, 3`. -/
example : ([0, 1, 2, 3, 4].map fun n => Nat.clog 2 (n + 1)) = [0, 1, 2, 2, 3] := by
  decide

/-- Worked example: `(x₀, x₁) ↦ max 0 (max x₀ x₁)` on `ℝ²` is computed by a ReLU network of depth
`3` with hidden widths `6` and `3` (matching `not_reluNetComputes_depth_two_max_three`). -/
example :
    ReLUNetComputes ![2, 6, 3, 1] fun x : Fin 2 → ℝ => max 0 (max (x 0) (x 1)) := by
  let ℓ : Fin 3 → (Fin 2 → ℝ) →ᵃ[ℝ] ℝ :=
    ![AffineMap.const ℝ (Fin 2 → ℝ) 0,
      (LinearMap.proj 0).toAffineMap,
      (LinearMap.proj 1).toAffineMap]
  have h := reluNetComputes_sup'_affine_clog (s := (Finset.univ : Finset (Fin 3)))
    Finset.univ_nonempty ℓ
  have hfun : (fun x : Fin 2 → ℝ => Finset.univ.sup' Finset.univ_nonempty fun i => ℓ i x) =
      fun x : Fin 2 → ℝ => max 0 (max (x 0) (x 1)) := by
    funext x
    simp [Fin.univ_succ, ℓ]
  rw [hfun] at h
  refine h.congr_widths (by decide) fun i => ?_
  fin_cases i <;> decide

/-- Sharpness of `hL : L ≠ 0` in `reluNetComputes_const`, `ReLUNetComputes.comp_affine`, and
`reluNetComputes_sum_mul`: no ReLU network of depth `0` computes the constant zero function on
`ℝ`. -/
example (d : Fin 1 → ℕ) : ¬ ReLUNetComputes d fun _ : Fin 1 → ℝ => (0 : ℝ) := by
  intro h
  obtain ⟨_, heq, hfun⟩ := reluNetRealizes_depth_zero_iff.mp
    (reluNetComputes_iff_reluNetRealizes.mp h)
  have h1 := congrFun (hfun fun _ => 1) 0
  simp at h1

/-- Sharpness of `hcard : s.card ≤ 2 ^ k` at `k = 0` (and optimality of depth `2` for
`reluNetComputes_max_two`): no ReLU network of depth `1` computes `(x₀, x₁) ↦ max x₀ x₁`. -/
example (d : Fin 2 → ℕ) : ¬ ReLUNetComputes d fun x : Fin 2 → ℝ => max (x 0) (x 1) := by
  intro h
  obtain ⟨_, _, W, b, hfun⟩ := reluNetRealizes_depth_one_iff.mp
    (reluNetComputes_iff_reluNetRealizes.mp h)
  have h00 := congrFun (hfun ![0, 0]) 0
  have h10 := congrFun (hfun ![1, 0]) 0
  have h01 := congrFun (hfun ![0, 1]) 0
  have h11 := congrFun (hfun ![1, 1]) 0
  simp only [Pi.add_apply, mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_zero, add_zero, zero_add, mul_one] at h00 h10 h01 h11
  norm_num at h00 h10 h01 h11
  linarith

end TauCeti
