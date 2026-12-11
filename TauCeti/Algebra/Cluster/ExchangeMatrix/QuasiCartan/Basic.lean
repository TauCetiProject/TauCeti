/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.ExchangeMatrix.Diagram.Orientation
public import TauCeti.LinearAlgebra.RootSystem.FiniteType.Basic

import TauCeti.Algebra.BigOperators.Fin
import TauCeti.Algebra.BigOperators.Ring.Finset
import TauCeti.Combinatorics.SimpleGraph.Cohomology.Holonomy
import TauCeti.Data.Fin.Basic
import TauCeti.Data.Int.Sign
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
* `Matrix.IsQuasiCartanCompanion.prod_neg_sign_eq_neg_one_of_posDef`: positive definiteness
  forces the sign condition `∏ -sign = -1` along every chordless cycle.
* `Matrix.IsQuasiCartanCompanion.sign_eq_sign_mul_sign_of_posDef`: positive definiteness
  forces the sign consistency condition on every chordless 3-cycle.
* `Matrix.IsQuasiCartanCompanion.det_eq_det_cartanCompanion_of_isAcyclic`: on an acyclic diagram,
  every quasi-Cartan companion is diagonally sign-conjugate to the Cartan companion, so the two have
  the same determinant.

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

private theorem prod_neg_sign_eq_one_or_neg_one (h : B.IsSkewSymmetrizer s)
    (hA : B.IsQuasiCartanCompanion s A) {m : ℕ} [NeZero m] {v : Fin m → K}
    (hv : h.diagram.IsChordlessCycle v) (a : Fin m) :
    -Int.sign (A (v a) (v (a + 1))) = 1 ∨ -Int.sign (A (v a) (v (a + 1))) = -1 := by
  obtain ⟨hvne, hBne⟩ := h.diagram_graph_adj_iff.mp (hv.adj_succ a)
  have hAne : A (v a) (v (a + 1)) ≠ 0 := ((hA.apply_eq_zero_iff hvne).not).mpr hBne
  rcases lt_or_gt_of_ne hAne with hneg | hpos
  · left; simp [Int.sign_eq_neg_one_of_neg hneg]
  · right; simp [Int.sign_eq_one_of_pos hpos]

private theorem signConjugate_nonpos_offDiag (h : B.IsSkewSymmetrizer s)
    (hA : B.IsQuasiCartanCompanion s A) {m : ℕ} [NeZero m] {v : Fin m → K}
    (hv : h.diagram.IsChordlessCycle v) (ε : Fin m → ℤ)
    (hεmul : ∀ a, ε a * ε (a + 1) = -Int.sign (A (v a) (v (a + 1))))
    {a b : Fin m} (hab : a ≠ b) :
    ε a * ε b * A (v a) (v b) ≤ 0 := by
  classical
  by_cases h1 : b = a + 1
  · subst h1
    rw [hεmul a, neg_mul, Int.sign_mul_self_eq_abs]
    exact neg_nonpos.mpr (abs_nonneg _)
  · by_cases h2 : a = b + 1
    · subst h2
      rw [mul_comm (ε (b + 1)) (ε b), hεmul b, hA.sign_symm h, neg_mul, Int.sign_mul_self_eq_abs]
      exact neg_nonpos.mpr (abs_nonneg _)
    · have hadj : ¬h.diagram.graph.Adj (v a) (v b) := by
        rw [hv.adj_iff]; rintro (h' | h') <;> contradiction
      have hB0 : B (v a) (v b) = 0 := by
        by_contra hBne
        exact hadj (h.diagram_graph_adj_iff.mpr ⟨hv.injective.ne hab, hBne⟩)
      have hA0 : A (v a) (v b) = 0 := (hA.apply_eq_zero_iff (hv.injective.ne hab)).mpr hB0
      simp [hA0]

private theorem isFiniteType_signConjugate (h : B.IsSkewSymmetrizer s)
    (hA : B.IsQuasiCartanCompanion s A)
    (hpd : (Matrix.of fun i j ↦ (s i : ℚ) * (A i j : ℚ)).PosDef)
    {m : ℕ} [NeZero m] {v : Fin m → K} (hv : h.diagram.IsChordlessCycle v)
    (hprod : ∏ a : Fin m, (-Int.sign (A (v a) (v (a + 1)))) = 1) : False := by
  let g : Fin m → ℤ := fun a ↦ -Int.sign (A (v a) (v (a + 1)))
  have hg : ∀ a, g a = 1 ∨ g a = -1 := prod_neg_sign_eq_one_or_neg_one h hA hv
  let ε : Fin m → ℤ := fun c ↦ Fin.partialProd g c.castSucc
  have hg_sq : (powMonoidHom 2 : ℤ →* ℤ) ∘ g = fun _ ↦ 1 := by
    funext a
    rcases hg a with ha | ha <;> simp [ha]
  have hε_sq (c : Fin m) : ε c * ε c = 1 := by
    rw [← sq]
    simpa [ε, hg_sq, Fin.partialProd] using
      Fin.map_partialProd (powMonoidHom 2 : ℤ →* ℤ) g c.castSucc
  have hεmul (a : Fin m) : ε a * ε (a + 1) = g a := by
    rw [← finRotate_apply a]
    simp only [ε, Fin.partialProd_castSucc_finRotate_eq_mul_of_prod_eq_one g hprod,
      ← mul_assoc, hε_sq a, one_mul]
  let T : Matrix (Fin m) (Fin m) ℤ := Matrix.of fun a b ↦ ε a * ε b * A (v a) (v b)
  have hTdiag (a : Fin m) : T a a = 2 := by simp [T, hε_sq, hA.diag]
  have hTnonpos : ∀ a b : Fin m, a ≠ b → T a b ≤ 0 := fun a b hab ↦
    signConjugate_nonpos_offDiag h hA hv ε hεmul hab
  have hTpd : (Matrix.of fun a b ↦ (s (v a) : ℚ) * (T a b : ℚ)).PosDef := by
    let D : Matrix (Fin m) (Fin m) ℚ := Matrix.diagonal fun a ↦ (ε a : ℚ)
    have hD : IsUnit D := by
      refine Matrix.isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun a ↦ isUnit_iff_ne_zero.mpr ?_)
      exact_mod_cast left_ne_zero_of_mul_eq_one (hε_sq a)
    have heq : (Matrix.of fun a b ↦ (s (v a) : ℚ) * (T a b : ℚ)) =
        Dᴴ * (Matrix.of fun i j ↦ (s i : ℚ) * (A i j : ℚ)).submatrix v v * D := by
      ext a b
      simp only [D, T, Matrix.diagonal_conjTranspose, star_trivial, Matrix.mul_diagonal,
        Matrix.diagonal_mul, Matrix.submatrix_apply, Matrix.of_apply, Int.cast_mul]
      ring
    rw [heq]
    exact (hpd.submatrix hv.injective).conjTranspose_mul_mul_same
      (Matrix.mulVec_injective_of_isUnit hD)
  have hTft : TauCeti.IsFiniteType T :=
    TauCeti.isFiniteType_of hTdiag hTnonpos (fun a ↦ Int.cast_pos.mpr (h.pos (v a))) hTpd
  obtain ⟨a, ha⟩ := hTft.exists_apply_succ_eq_zero hv.three_le Function.injective_id
  have hAne : A (v a) (v (a + 1)) ≠ 0 := by
    rcases hg a with h' | h' <;> intro hz <;> simp [g, hz] at h'
  have hle : T a (a + 1) ≤ -1 := by
    simp only [T, Matrix.of_apply, hεmul a, g, neg_mul, Int.sign_mul_self_eq_abs]
    exact neg_le_neg (Int.one_le_abs hAne)
  dsimp only [T, Matrix.of_apply] at ha hle
  simp only [id_eq] at ha
  linarith

/-- If the symmetrization of `A` is positive definite, then along every chordless cycle in
`h.diagram` the product of `-Int.sign (A (v a) (v (a + 1)))` is `-1`. -/
theorem IsQuasiCartanCompanion.prod_neg_sign_eq_neg_one_of_posDef (h : B.IsSkewSymmetrizer s)
    (hA : B.IsQuasiCartanCompanion s A)
    (hpd : (Matrix.of fun i j ↦ (s i : ℚ) * (A i j : ℚ)).PosDef)
    {m : ℕ} [NeZero m] {v : Fin m → K} (hv : h.diagram.IsChordlessCycle v) :
    ∏ a : Fin m, (-Int.sign (A (v a) (v (a + 1)))) = -1 := by
  rcases Finset.prod_eq_one_or_neg_one Finset.univ
      (fun a _ ↦ prod_neg_sign_eq_one_or_neg_one h hA hv a) with h1 | hm1
  · exact False.elim (isFiniteType_signConjugate h hA hpd hv h1)
  · exact hm1

/-- On any chordless 3-cycle `{i, j, k}` of `h.diagram`, a positive definite quasi-Cartan
companion satisfies `Int.sign (A i j) = Int.sign (A i k) * Int.sign (A k j)`. -/
theorem IsQuasiCartanCompanion.sign_eq_sign_mul_sign_of_posDef (h : B.IsSkewSymmetrizer s)
    (hA : B.IsQuasiCartanCompanion s A)
    (hpd : (Matrix.of fun i j ↦ (s i : ℚ) * (A i j : ℚ)).PosDef)
    {i j k : K} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hBij : B i j ≠ 0) (hBjk : B j k ≠ 0) (hBki : B k i ≠ 0) :
    Int.sign (A i j) = Int.sign (A i k) * Int.sign (A k j) := by
  have hprod := hA.prod_neg_sign_eq_neg_one_of_posDef h hpd
    (h.isChordlessCycle_three_of_ne_zero hij hik hjk hBij hBjk hBki)
  rw [Fin.prod_univ_three] at hprod
  have hprod' : -(Int.sign (A i j)) * -(Int.sign (A j k)) * -(Int.sign (A k i)) = -1 := by
    simpa [Fin.reduceAdd] using hprod
  have hsign : Int.sign (A i j) * Int.sign (A j k) * Int.sign (A k i) = 1 := by linarith
  have hAkj : A k j ≠ 0 :=
    (hA.apply_eq_zero_iff hjk.symm).not.mpr (h.apply_eq_zero_iff.not.mp hBjk)
  have hAik : A i k ≠ 0 :=
    (hA.apply_eq_zero_iff hik).not.mpr (h.apply_eq_zero_iff.not.mp hBki)
  rw [← hA.sign_symm h j k, ← hA.sign_symm h k i] at hsign
  calc Int.sign (A i j) = Int.sign (A i j) * (Int.sign (A k j) * Int.sign (A k j)) *
      (Int.sign (A i k) * Int.sign (A i k)) := by
        rw [Int.sign_mul_sign_of_ne_zero hAkj, Int.sign_mul_sign_of_ne_zero hAik, mul_one, mul_one]
    _ = (Int.sign (A i j) * Int.sign (A k j) * Int.sign (A i k)) *
        (Int.sign (A i k) * Int.sign (A k j)) := by ring
    _ = Int.sign (A i k) * Int.sign (A k j) := by rw [hsign, one_mul]

end PosDefObstructions

section AcyclicDeterminant

variable {K : Type*} [DecidableEq K] {B : Matrix K K ℤ} {s : K → ℤ} {A : Matrix K K ℤ}

private theorem exists_sign_mul_eq_of_isAcyclic {K : Type*} [DecidableEq K]
    {B : Matrix K K ℤ} {s : K → ℤ} {A : Matrix K K ℤ} (h : B.IsSkewSymmetrizer s)
    (hA : B.IsQuasiCartanCompanion s A)
    (hacyc : (diagramGraph B.cartanCompanion).IsAcyclic) :
    ∃ ε : K → ℤˣ, ∀ ⦃i j : K⦄, i ≠ j → B i j ≠ 0 →
      (ε i : ℤ) * (ε j : ℤ) = if 0 < A i j then -1 else 1 := by
  let G := diagramGraph B.cartanCompanion
  let σ : G.Dart → ℤˣ := fun d ↦ if 0 < A d.fst d.snd then -1 else 1
  have hσ : σ ∈ G.oneCochains ℤˣ := SimpleGraph.mem_oneCochains_iff.mpr fun d ↦ by
    have hpos : 0 < A d.snd d.fst ↔ 0 < A d.fst d.snd := by
      rw [← Int.sign_eq_one_iff_pos, ← Int.sign_eq_one_iff_pos, hA.sign_symm h]
    simp [σ, hpos]
  obtain ⟨ε, hε⟩ := SimpleGraph.FirstCohomology.mk_eq_one_iff.mp
    (hacyc.firstCohomology_mk_eq_one ⟨σ, hσ⟩)
  refine ⟨ε, fun i j hij hBij ↦ ?_⟩
  have hadj : G.Adj i j := by
    simp [G, diagramGraph_adj, hij, hBij, (h.apply_eq_zero_iff (i := i) (j := j)).not.mp hBij]
  have := congrArg (fun c : G.oneCochains ℤˣ ↦ ((c : G.Dart → ℤˣ) ⟨(i, j), hadj⟩ : ℤ)) hε
  simpa [σ, div_eq_mul_inv, mul_comm, Int.units_inv_eq_self, apply_ite (fun x : ℤˣ ↦ (x : ℤ))]
    using this

/-- When the diagram of `B` is acyclic, every quasi-Cartan companion `A` of `B` is entrywise
diagonally sign-conjugate to `B.cartanCompanion`. -/
theorem IsQuasiCartanCompanion.exists_sign_eq_mul_cartanCompanion_mul_of_isAcyclic
    (h : B.IsSkewSymmetrizer s) (hA : B.IsQuasiCartanCompanion s A)
    (hacyc : (diagramGraph B.cartanCompanion).IsAcyclic) :
    ∃ ε : K → ℤˣ, ∀ i j, A i j = (ε i : ℤ) * B.cartanCompanion i j * (ε j : ℤ) := by
  obtain ⟨ε, hε⟩ := exists_sign_mul_eq_of_isAcyclic h hA hacyc
  refine ⟨ε, fun i j ↦ ?_⟩
  by_cases hij : i = j
  · subst hij
    rw [hA.diag i, B.cartanCompanion_apply_self i]
    calc (2 : ℤ) = (ε i : ℤ) * (ε i : ℤ) * 2 := by rw [Int.units_coe_mul_self (ε i), one_mul]
      _ = (ε i : ℤ) * 2 * (ε i : ℤ) := by ring
  · by_cases hBij : B i j = 0
    · rw [(hA.apply_eq_zero_iff hij).mpr hBij, B.cartanCompanion_apply_of_ne hij, hBij]
      simp
    · have hprod : (ε i : ℤ) * (ε j : ℤ) = if 0 < A i j then -1 else 1 := hε hij hBij
      have habs : |A i j| = -B.cartanCompanion i j := by
        rw [hA.abs_offDiag i j hij, B.cartanCompanion_apply_of_ne hij, neg_neg]
      have hAne : A i j ≠ 0 := (hA.apply_eq_zero_iff hij).not.mpr hBij
      calc A i j = (if 0 < A i j then -1 else 1) * (-|A i j|) := by
            rcases lt_trichotomy (A i j) 0 with hneg | hz | hpos
            · simp [not_lt.mpr hneg.le, abs_of_neg hneg]
            · exact absurd hz hAne
            · simp [hpos, abs_of_pos hpos]
        _ = ((ε i : ℤ) * (ε j : ℤ)) * B.cartanCompanion i j := by rw [hprod, habs, neg_neg]
        _ = (ε i : ℤ) * B.cartanCompanion i j * (ε j : ℤ) := by ring

/-- When the diagram of `B` is acyclic, every quasi-Cartan companion of `B` has the same
determinant as `B.cartanCompanion`. -/
theorem IsQuasiCartanCompanion.det_eq_det_cartanCompanion_of_isAcyclic [Fintype K]
    (h : B.IsSkewSymmetrizer s) (hA : B.IsQuasiCartanCompanion s A)
    (hacyc : (diagramGraph B.cartanCompanion).IsAcyclic) :
    A.det = B.cartanCompanion.det := by
  obtain ⟨ε, hε⟩ := hA.exists_sign_eq_mul_cartanCompanion_mul_of_isAcyclic h hacyc
  let D : Matrix K K ℤ := Matrix.diagonal fun i ↦ (ε i : ℤ)
  have hmat : A = D * B.cartanCompanion * D := by
    ext i j
    simp [D, hε i j, mul_assoc]
  have hD_sq : D.det * D.det = 1 := by
    rw [Matrix.det_diagonal, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    exact Int.units_coe_mul_self (ε i)
  rw [hmat, Matrix.det_mul, Matrix.det_mul]
  calc D.det * B.cartanCompanion.det * D.det
      = (D.det * D.det) * B.cartanCompanion.det := by ring
    _ = B.cartanCompanion.det := by rw [hD_sq, one_mul]

end AcyclicDeterminant

end Matrix
