/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.ExchangeMatrix.Diagram.Orientation
public import TauCeti.LinearAlgebra.RootSystem.FiniteType.Basic

import TauCeti.Data.Fin.Basic
import Mathlib.Algebra.Order.Star.Rat
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quasi-Cartan companions and positive definiteness obstructions

A *quasi-Cartan companion* of a skew-symmetrizable integer matrix `B` with positive symmetrizer
`s` is an integer matrix `A` with diagonal entries `2`, off-diagonal absolute values `|A i j| =
|B i j|`, and `s i * A i j = s j * A j i`. Unlike the Cartan companion `B.cartanCompanion`, whose
off-diagonal entries are all nonpositive, a quasi-Cartan companion may carry positive off-diagonal
entries.

Following Barot, Geiss, and Zelevinsky, a quasi-Cartan companion `A` whose symmetrization
`fun i j ↦ (s i : ℚ) * (A i j : ℚ)` is positive definite satisfies two fundamental obstructions:
1. every off-diagonal entry product satisfies `|B i j * B j i| ≤ 3`;
2. along every chordless cycle in `h.diagram`, the product of `-Int.sign (A (v a) (v (a + 1)))` is
   `-1`.

## Main definitions

* `Matrix.IsQuasiCartanCompanion`: a symmetrizable integer matrix matching `B` in off-diagonal
  absolute values with diagonal `2`.

## Main results

* `Matrix.IsSkewSymmetrizer.isQuasiCartanCompanion_cartanCompanion`: the Cartan companion is a
  quasi-Cartan companion.
* `Matrix.IsQuasiCartanCompanion.abs_mul_le_three_of_posDef`: positive definiteness forces
  `|B i j * B j i| ≤ 3`.
* `Matrix.IsQuasiCartanCompanion.prod_neg_sign_chordlessCycle_of_posDef`: positive definiteness
  forces admissibility along every chordless cycle.
* `Matrix.IsQuasiCartanCompanion.sign_triangle_of_posDef`: positive definiteness forces the sign
  consistency condition on every chordless 3-cycle.

## References

* M. Barot, C. Geiss, and A. Zelevinsky, *Cluster algebras of finite type and positive
  symmetrizable matrices*, J. London Math. Soc. (2) 73 (2006), 545–564, Definition 1.1 and
  Theorem 1.2.
-/

public section

open Matrix TauCeti

namespace Matrix

/-- A matrix `A` is a *quasi-Cartan companion* of `B` with respect to `s` if it has diagonal `2`,
matches `B` in off-diagonal absolute values, and is symmetrized by `s`. -/
@[mk_iff]
structure IsQuasiCartanCompanion {K : Type*} (B : Matrix K K ℤ) (s : K → ℤ)
    (A : Matrix K K ℤ) : Prop where
  /-- Diagonal entries are `2`. -/
  diag : ∀ i, A i i = 2
  /-- Off-diagonal entries agree in absolute value with `B`. -/
  abs_offDiag : ∀ i j, i ≠ j → |A i j| = |B i j|
  /-- The symmetrizer `s` symmetrizes `A`. -/
  symmetrizes : ∀ i j, s i * A i j = s j * A j i

namespace IsQuasiCartanCompanion

variable {K L : Type*} {B : Matrix K K ℤ} {s : K → ℤ} {A : Matrix K K ℤ}

/-- Negating `B` preserves quasi-Cartan companions. -/
protected theorem neg (hA : B.IsQuasiCartanCompanion s A) :
    (-B).IsQuasiCartanCompanion s A where
  diag := hA.diag
  abs_offDiag i j hij := by simp [hA.abs_offDiag i j hij]
  symmetrizes := hA.symmetrizes

/-- Restriction along an injective map preserves quasi-Cartan companions. -/
theorem submatrix (hA : B.IsQuasiCartanCompanion s A) {f : L → K}
    (hf : Function.Injective f) :
    (B.submatrix f f).IsQuasiCartanCompanion (s ∘ f) (A.submatrix f f) where
  diag i := hA.diag (f i)
  abs_offDiag _ _ hij := hA.abs_offDiag _ _ (hf.ne hij)
  symmetrizes i j := hA.symmetrizes (f i) (f j)

/-- An off-diagonal entry of a quasi-Cartan companion vanishes iff the entry of `B` does. -/
theorem apply_eq_zero_iff (hA : B.IsQuasiCartanCompanion s A) {i j : K} (hij : i ≠ j) :
    A i j = 0 ↔ B i j = 0 := by
  rw [← abs_eq_zero, hA.abs_offDiag i j hij, abs_eq_zero]

/-- Under a positive symmetrizer, the vanishing pattern of a quasi-Cartan companion is symmetric. -/
theorem apply_eq_zero_iff_symm (h : B.IsSkewSymmetrizer s) (hA : B.IsQuasiCartanCompanion s A)
    {i j : K} : A i j = 0 ↔ A j i = 0 := by
  have hsi : s i ≠ 0 := (h.pos i).ne'
  have hsj : s j ≠ 0 := (h.pos j).ne'
  rw [← mul_right_inj' hsi, mul_zero, hA.symmetrizes i j, mul_eq_zero, or_iff_right hsj]

/-- Under a positive symmetrizer, transposed entries of a quasi-Cartan companion share the same
sign. -/
theorem sign_symm (h : B.IsSkewSymmetrizer s) (hA : B.IsQuasiCartanCompanion s A) (i j : K) :
    Int.sign (A j i) = Int.sign (A i j) := by
  have hsi : 0 < s i := h.pos i
  have hsj : 0 < s j := h.pos j
  have hsym := hA.symmetrizes i j
  rcases lt_trichotomy (A i j) 0 with hneg | hz | hpos
  · have hneg' : A j i < 0 := by nlinarith
    simp [Int.sign_eq_neg_one_of_neg hneg, Int.sign_eq_neg_one_of_neg hneg']
  · have hz' : A j i = 0 := (hA.apply_eq_zero_iff_symm h).mp hz
    simp [hz, hz']
  · have hpos' : 0 < A j i := by nlinarith
    simp [Int.sign_eq_one_of_pos hpos, Int.sign_eq_one_of_pos hpos']

/-- For `i ≠ j`, `A i j * A j i = |B i j * B j i|`. -/
theorem apply_mul_apply_eq_abs_mul (h : B.IsSkewSymmetrizer s)
    (hA : B.IsQuasiCartanCompanion s A) {i j : K} (hij : i ≠ j) :
    A i j * A j i = |B i j * B j i| := by
  have hsi : 0 < s i := h.pos i
  have hsj : 0 < s j := h.pos j
  have hsym := hA.symmetrizes i j
  have hnonneg : 0 ≤ A i j * A j i := by
    rcases le_total (A i j) 0 with hle | hge
    · have hle' : A j i ≤ 0 := by nlinarith
      exact mul_nonneg_of_nonpos_of_nonpos hle hle'
    · have hge' : 0 ≤ A j i := by nlinarith
      exact mul_nonneg hge hge'
  rw [← abs_of_nonneg hnonneg, abs_mul, hA.abs_offDiag i j hij, hA.abs_offDiag j i hij.symm,
    ← abs_mul]

/-- The rational symmetrization `fun i j ↦ (s i : ℚ) * (A i j : ℚ)` is symmetric. -/
theorem isSymm_symmetrization (hA : B.IsQuasiCartanCompanion s A) :
    (Matrix.of fun i j ↦ (s i : ℚ) * (A i j : ℚ)).IsSymm := by
  ext i j
  simp only [transpose_apply, Matrix.of_apply]
  exact_mod_cast hA.symmetrizes j i

end IsQuasiCartanCompanion

namespace IsSkewSymmetrizer

/-- The Cartan companion is a quasi-Cartan companion for every skew-symmetrizer. -/
theorem isQuasiCartanCompanion_cartanCompanion {K : Type*} [DecidableEq K] {B : Matrix K K ℤ}
    {s : K → ℤ} (h : B.IsSkewSymmetrizer s) :
    B.IsQuasiCartanCompanion s B.cartanCompanion where
  diag := B.cartanCompanion_apply_self
  abs_offDiag _ _ hij := by simp [hij]
  symmetrizes := h.mul_cartanCompanion_apply

end IsSkewSymmetrizer

/-! ### Positive definiteness obstructions -/

section PosDefObstructions

variable {K : Type*} {B : Matrix K K ℤ} {s : K → ℤ} {A : Matrix K K ℤ}

/-- If the symmetrization of `A` is positive definite, then `|B i j * B j i| ≤ 3` for `i ≠ j`. -/
theorem IsQuasiCartanCompanion.abs_mul_le_three_of_posDef (h : B.IsSkewSymmetrizer s)
    (hA : B.IsQuasiCartanCompanion s A)
    (hpd : (Matrix.of fun i j ↦ (s i : ℚ) * (A i j : ℚ)).PosDef) {i j : K} (hij : i ≠ j) :
    |B i j * B j i| ≤ 3 := by
  have he : Function.Injective ![i, j] := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp_all
  have hpd2 := hpd.submatrix he
  set x : Fin 2 → ℚ := ![2 * (s j : ℚ), -((s i : ℚ) * (A i j : ℚ))] with hx
  have hsi : (0 : ℚ) < s i := Int.cast_pos.mpr (h.pos i)
  have hsj : (0 : ℚ) < s j := Int.cast_pos.mpr (h.pos j)
  have hne : x ≠ 0 := fun hz ↦ by
    have h0 := congrFun hz 0
    simp only [hx, Matrix.cons_val_zero, Pi.zero_apply] at h0
    linarith
  have hpos := hpd2.dotProduct_mulVec_pos hne
  have hcalc : star x ⬝ᵥ ((Matrix.of fun a b ↦ (s a : ℚ) * (A a b : ℚ)).submatrix
      ![i, j] ![i, j] *ᵥ x) =
      2 * (s i : ℚ) * (s j : ℚ) ^ 2 * (4 - (A i j : ℚ) * (A j i : ℚ)) := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.submatrix_apply,
      Matrix.of_apply, star_trivial, hx, Matrix.cons_val_zero, Matrix.cons_val_one,
      hA.diag i, hA.diag j]
    push_cast
    ring
  rw [hcalc] at hpos
  have hfac : 0 < 2 * (s i : ℚ) * (s j : ℚ) ^ 2 := by positivity
  have hlt : (A i j : ℚ) * (A j i : ℚ) < 4 := by
    nlinarith [(mul_pos_iff_of_pos_left hfac).mp hpos]
  have hltZ : A i j * A j i < 4 := by exact_mod_cast hlt
  rw [← hA.apply_mul_apply_eq_abs_mul h hij]
  omega

private theorem sign_mul_sign_of_ne_zero {x : ℤ} (hx : x ≠ 0) :
    Int.sign x * Int.sign x = 1 := by
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · simp [Int.sign_eq_neg_one_of_neg hneg]
  · simp [Int.sign_eq_one_of_pos hpos]

private theorem prod_neg_sign_eq_one_or_neg_one (h : B.IsSkewSymmetrizer s)
    (hA : B.IsQuasiCartanCompanion s A) {m : ℕ} [NeZero m] {v : Fin m → K}
    (hv : h.diagram.IsChordlessCycle v) (a : Fin m) :
    -Int.sign (A (v a) (v (a + 1))) = 1 ∨ -Int.sign (A (v a) (v (a + 1))) = -1 := by
  classical
  have hadj := hv.adj_succ a
  have hvne : v a ≠ v (a + 1) := hv.injective.ne (fun hEq ↦
    h.diagram.graph.ne_of_adj hadj (congrArg v hEq))
  have hBne : B (v a) (v (a + 1)) ≠ 0 := by
    rw [h.diagram_graph, diagramGraph_adj] at hadj
    simpa [hvne] using hadj.2.1
  have hAne : A (v a) (v (a + 1)) ≠ 0 := ((hA.apply_eq_zero_iff hvne).not).mpr hBne
  rcases lt_or_gt_of_ne hAne with hneg | hpos
  · left; simp [Int.sign_eq_neg_one_of_neg hneg]
  · right; simp [Int.sign_eq_one_of_pos hpos]

private theorem prefixProd_mul_next {m : ℕ} [NeZero m] (g : Fin m → ℤ)
    (hg : ∀ a, g a = 1 ∨ g a = -1) (hprod : ∏ a : Fin m, g a = 1) (a : Fin m) :
    let ε : Fin m → ℤ := fun c ↦ ∏ r ∈ Finset.univ.filter (fun r : Fin m ↦ r.val < c.val), g r
    ε a * ε (a + 1) = g a := by
  intro ε
  have hεsq (c : Fin m) : ε c * ε c = 1 := by
    have hsq : ∀ r ∈ Finset.univ.filter (fun r : Fin m ↦ r.val < c.val), g r * g r = 1 := by
      intro r _; rcases hg r with hr | hr <;> simp [hr]
    simpa only [ε, ← Finset.prod_mul_distrib] using Finset.prod_eq_one hsq
  by_cases ha : a.val + 1 < m
  · have hfil : Finset.univ.filter (fun r : Fin m ↦ r.val < (a + 1).val) =
        insert a (Finset.univ.filter (fun r : Fin m ↦ r.val < a.val)) := by
      ext r
      have hval : (a + 1).val = a.val + 1 := by
        rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod, Nat.mod_eq_of_lt ha]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, hval,
        Fin.ext_iff]
      omega
    have hnot : a ∉ Finset.univ.filter (fun r : Fin m ↦ r.val < a.val) := by simp
    have hstep : ε (a + 1) = g a * ε a := by
      dsimp only [ε]
      rw [hfil, Finset.prod_insert hnot]
    rw [hstep, mul_left_comm, hεsq a, mul_one]
  · have ha' : a.val + 1 = m := by have := a.isLt; omega
    have ha0 : a + 1 = 0 := (Fin.add_one_eq_zero_iff a).mpr ha'
    have hε0 : ε (a + 1) = 1 := by simp [ε, ha0]
    have hfil : insert a (Finset.univ.filter (fun r : Fin m ↦ r.val < a.val)) = Finset.univ := by
      ext r
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
        Fin.ext_iff]
      have := r.isLt
      omega
    have hnot : a ∉ Finset.univ.filter (fun r : Fin m ↦ r.val < a.val) := by simp
    have hmul : g a * ε a = 1 := by
      dsimp only [ε]
      rw [← Finset.prod_insert hnot, hfil, hprod]
    have hgsq : g a * g a = 1 := by rcases hg a with h1 | h1 <;> simp [h1]
    rw [hε0, mul_one]
    calc ε a = (g a * g a) * ε a := by rw [hgsq, one_mul]
      _ = g a * (g a * ε a) := by ring
      _ = g a := by rw [hmul, mul_one]

private theorem neg_sign_mul_self_le_neg_one {x : ℤ} (hx : x ≠ 0) :
    -Int.sign x * x ≤ -1 := by
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · simp [Int.sign_eq_neg_one_of_neg hneg]; omega
  · simp [Int.sign_eq_one_of_pos hpos]; omega

private theorem posDef_signConjugate {m : ℕ} {s : K → ℤ} {A : Matrix K K ℤ}
    {v : Fin m → K} (hv : Function.Injective v)
    (hpd : (Matrix.of fun i j ↦ (s i : ℚ) * (A i j : ℚ)).PosDef)
    {ε : Fin m → ℤ} (hε : ∀ a, ε a = 1 ∨ ε a = -1) :
    (Matrix.of fun a b ↦ (s (v a) : ℚ) * ((ε a * ε b * A (v a) (v b) : ℤ) : ℚ)).PosDef := by
  let D : Matrix (Fin m) (Fin m) ℚ := Matrix.diagonal fun a ↦ (ε a : ℚ)
  have hDinj : Function.Injective D.mulVec := by
    intro x y hxy
    funext a
    have ha := congrFun hxy a
    simp only [D, Matrix.mulVec_diagonal] at ha
    have hne : (ε a : ℚ) ≠ 0 := by rcases hε a with h1 | h1 <;> simp [h1]
    exact mul_left_cancel₀ hne ha
  have heq : (Matrix.of fun a b ↦ (s (v a) : ℚ) * ((ε a * ε b * A (v a) (v b) : ℤ) : ℚ)) =
      Dᴴ * (Matrix.of fun i j ↦ (s i : ℚ) * (A i j : ℚ)).submatrix v v * D := by
    ext a b
    simp only [D, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
      Matrix.submatrix_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single b (fun c _ hc ↦ by simp [hc]) (by simp),
      Finset.sum_eq_single a (fun c _ hc ↦ by simp [hc]) (by simp)]
    simp only [ite_true, star_trivial]
    push_cast
    ring
  rw [heq]
  exact (hpd.submatrix hv).conjTranspose_mul_mul_same hDinj

private theorem prod_eq_one_or_neg_one {ι : Type*} (s : Finset ι) (g : ι → ℤ)
    (hg : ∀ x, g x = 1 ∨ g x = -1) :
    ∏ x ∈ s, g x = 1 ∨ ∏ x ∈ s, g x = -1 := by
  classical
  induction s using Finset.induction_on with
  | empty => left; simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha]
    rcases hg a with h1 | h1 <;> rcases ih with h2 | h2 <;> simp [h1, h2]

private theorem signConjugate_nonpos_offDiag (h : B.IsSkewSymmetrizer s)
    (hA : B.IsQuasiCartanCompanion s A) {m : ℕ} [NeZero m] {v : Fin m → K}
    (hv : h.diagram.IsChordlessCycle v) (ε : Fin m → ℤ)
    (hεmul : ∀ a, ε a * ε (a + 1) = -Int.sign (A (v a) (v (a + 1))))
    (hg : ∀ a, -Int.sign (A (v a) (v (a + 1))) = 1 ∨ -Int.sign (A (v a) (v (a + 1))) = -1)
    {a b : Fin m} (hab : a ≠ b) :
    ε a * ε b * A (v a) (v b) ≤ 0 := by
  classical
  by_cases h1 : b = a + 1
  · subst h1
    have hAne : A (v a) (v (a + 1)) ≠ 0 := by
      rcases hg a with h' | h' <;> intro hz <;> simp [hz] at h'
    rw [hεmul a]
    exact (neg_sign_mul_self_le_neg_one hAne).trans (by norm_num)
  · by_cases h2 : a = b + 1
    · subst h2
      have hAne : A (v (b + 1)) (v b) ≠ 0 := by
        rw [ne_eq, hA.apply_eq_zero_iff_symm h]
        rcases hg b with h' | h' <;> intro hz <;> simp [hz] at h'
      have heq : ε (b + 1) * ε b = -Int.sign (A (v (b + 1)) (v b)) := by
        rw [mul_comm, hεmul b, hA.sign_symm h]
      rw [heq]
      exact (neg_sign_mul_self_le_neg_one hAne).trans (by norm_num)
    · have hadj : ¬h.diagram.graph.Adj (v a) (v b) := by
        rw [hv.adj_iff]; rintro (h' | h') <;> contradiction
      rw [h.diagram_graph, diagramGraph_adj] at hadj
      have hB0 : B (v a) (v b) = 0 := by
        by_contra hBne
        have hcne : B.cartanCompanion (v a) (v b) ≠ 0 := by simpa [hv.injective.ne hab] using hBne
        exact hadj ⟨hv.injective.ne hab, hcne,
          (by simpa [hv.injective.ne hab.symm] using (h.apply_eq_zero_iff.not).mp hBne :
            B.cartanCompanion (v b) (v a) ≠ 0)⟩
      have hA0 : A (v a) (v b) = 0 := (hA.apply_eq_zero_iff (hv.injective.ne hab)).mpr hB0
      simp [hA0]

private theorem isFiniteType_signConjugate (h : B.IsSkewSymmetrizer s)
    (hA : B.IsQuasiCartanCompanion s A)
    (hpd : (Matrix.of fun i j ↦ (s i : ℚ) * (A i j : ℚ)).PosDef)
    {m : ℕ} [NeZero m] {v : Fin m → K} (hv : h.diagram.IsChordlessCycle v)
    (hprod : ∏ a : Fin m, (-Int.sign (A (v a) (v (a + 1)))) = 1) : False := by
  let g : Fin m → ℤ := fun a ↦ -Int.sign (A (v a) (v (a + 1)))
  have hg : ∀ a, g a = 1 ∨ g a = -1 := prod_neg_sign_eq_one_or_neg_one h hA hv
  let ε : Fin m → ℤ := fun c ↦ ∏ r ∈ Finset.univ.filter (fun r : Fin m ↦ r.val < c.val), g r
  have hε : ∀ c, ε c = 1 ∨ ε c = -1 := fun c ↦ prod_eq_one_or_neg_one _ g hg
  have hεmul : ∀ a, ε a * ε (a + 1) = g a := prefixProd_mul_next g hg hprod
  let T : Matrix (Fin m) (Fin m) ℤ := Matrix.of fun a b ↦ ε a * ε b * A (v a) (v b)
  have hTdiag : ∀ a, T a a = 2 := fun a ↦ by
    have hsq : ε a * ε a = 1 := by rcases hε a with h1 | h1 <;> simp [h1]
    simp [T, hsq, hA.diag]
  have hTnonpos : ∀ a b : Fin m, a ≠ b → T a b ≤ 0 := fun a b hab ↦
    signConjugate_nonpos_offDiag h hA hv ε hεmul hg hab
  have hTft : TauCeti.IsFiniteType T :=
    TauCeti.isFiniteType_of hTdiag hTnonpos (fun a ↦ Int.cast_pos.mpr (h.pos (v a)))
      (posDef_signConjugate hv.injective hpd hε)
  obtain ⟨a, ha⟩ := hTft.exists_apply_succ_eq_zero hv.three_le Function.injective_id
  have hAne : A (v a) (v (a + 1)) ≠ 0 := by
    rcases hg a with h' | h' <;> intro hz <;> simp [g, hz] at h'
  have hle : T a (a + 1) ≤ -1 := by
    simpa only [T, Matrix.of_apply, hεmul a] using neg_sign_mul_self_le_neg_one hAne
  dsimp only [T, Matrix.of_apply] at ha hle
  simp only [id_eq] at ha
  linarith

/-- Along every chordless cycle in `h.diagram`, the product of `-Int.sign (A (v a) (v (a + 1)))` is
`-1`. -/
theorem IsQuasiCartanCompanion.prod_neg_sign_chordlessCycle_of_posDef (h : B.IsSkewSymmetrizer s)
    (hA : B.IsQuasiCartanCompanion s A)
    (hpd : (Matrix.of fun i j ↦ (s i : ℚ) * (A i j : ℚ)).PosDef)
    {m : ℕ} [NeZero m] {v : Fin m → K} (hv : h.diagram.IsChordlessCycle v) :
    ∏ a : Fin m, (-Int.sign (A (v a) (v (a + 1)))) = -1 := by
  rcases prod_eq_one_or_neg_one Finset.univ
      (fun a ↦ -Int.sign (A (v a) (v (a + 1))))
      (prod_neg_sign_eq_one_or_neg_one h hA hv) with h1 | hm1
  · exact False.elim (isFiniteType_signConjugate h hA hpd hv h1)
  · exact hm1

private theorem isChordlessCycle_three_of_ne_zero (h : B.IsSkewSymmetrizer s)
    {i j k : K} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hBij : B i j ≠ 0) (hBjk : B j k ≠ 0) (hBki : B k i ≠ 0) :
    h.diagram.IsChordlessCycle ![i, j, k] := by
  classical
  let v : Fin 3 → K := ![i, j, k]
  have hv_inj : Function.Injective v := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp_all [v]
  have hadj (a b : Fin 3) (hab : a ≠ b) : h.diagram.graph.Adj (v a) (v b) := by
    rw [h.diagram_graph, diagramGraph_adj]
    refine ⟨hv_inj.ne hab, ?_, ?_⟩
    · fin_cases a <;> fin_cases b <;> simp_all [v, h.apply_eq_zero_iff]
    · fin_cases a <;> fin_cases b <;> simp_all [v, h.apply_eq_zero_iff]
  refine ⟨le_rfl, hv_inj, fun a b ↦ ⟨fun h' ↦ ?_, fun h' ↦ ?_⟩⟩
  · have hab : a ≠ b := fun he ↦ h.diagram.graph.ne_of_adj h' (congrArg v he)
    fin_cases a <;> fin_cases b <;> simp_all
  · rcases h' with rfl | rfl
    · exact hadj _ _ (by revert a; decide)
    · exact hadj _ _ (by revert b; decide)

/-- On any chordless 3-cycle `{i, j, k}` of `h.diagram`, a positive definite quasi-Cartan
companion satisfies `Int.sign (A i j) = Int.sign (A i k) * Int.sign (A k j)`. -/
theorem IsQuasiCartanCompanion.sign_triangle_of_posDef (h : B.IsSkewSymmetrizer s)
    (hA : B.IsQuasiCartanCompanion s A)
    (hpd : (Matrix.of fun i j ↦ (s i : ℚ) * (A i j : ℚ)).PosDef)
    {i j k : K} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hBij : B i j ≠ 0) (hBjk : B j k ≠ 0) (hBki : B k i ≠ 0) :
    Int.sign (A i j) = Int.sign (A i k) * Int.sign (A k j) := by
  have hprod := hA.prod_neg_sign_chordlessCycle_of_posDef h hpd
    (isChordlessCycle_three_of_ne_zero h hij hik hjk hBij hBjk hBki)
  rw [Fin.prod_univ_three] at hprod
  have hprod' : -(Int.sign (A i j)) * -(Int.sign (A j k)) * -(Int.sign (A k i)) = -1 := by
    simpa [Fin.reduceAdd] using hprod
  have hsign : Int.sign (A i j) * Int.sign (A j k) * Int.sign (A k i) = 1 := by linarith
  have hjk_sq : Int.sign (A k j) * Int.sign (A k j) = 1 := sign_mul_sign_of_ne_zero
    (((hA.apply_eq_zero_iff hjk.symm).not).mpr ((h.apply_eq_zero_iff.not).mp hBjk))
  have hki_sq : Int.sign (A i k) * Int.sign (A i k) = 1 := sign_mul_sign_of_ne_zero
    (((hA.apply_eq_zero_iff hik).not).mpr ((h.apply_eq_zero_iff.not).mp hBki))
  rw [← hA.sign_symm h j k, ← hA.sign_symm h k i] at hsign
  calc Int.sign (A i j) = Int.sign (A i j) * (Int.sign (A k j) * Int.sign (A k j)) *
      (Int.sign (A i k) * Int.sign (A i k)) := by rw [hjk_sq, hki_sq, mul_one, mul_one]
    _ = (Int.sign (A i j) * Int.sign (A k j) * Int.sign (A i k)) *
        (Int.sign (A i k) * Int.sign (A k j)) := by ring
    _ = Int.sign (A i k) * Int.sign (A k j) := by rw [hsign, one_mul]

end PosDefObstructions

end Matrix
