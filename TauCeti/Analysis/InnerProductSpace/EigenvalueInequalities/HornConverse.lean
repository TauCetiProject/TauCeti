/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.LinearAlgebra.Matrix.Minor

import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Gram
import TauCeti.Analysis.Matrix.Eigenvalues.Interlacing
import TauCeti.Analysis.Matrix.LDL
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Horn's converse of Weyl's theorem and Mirsky's lemma

Horn's converse (`Matrix.exists_upperTriangular_singularValues_eq`) realizes decreasing nonnegative
`σ` and `μ` over `ℝ` or `ℂ` (allowing zeros) satisfying Weyl's product bounds with equal full
products as singular values and diagonal of an upper-triangular matrix, via `2 × 2` orthogonal
rotations (Horn 1954; Chan and Li 1983) and a diagonal phase adjustment. Adjacent `2 × 2` unitary
conjugations reorder upper-triangular diagonals
(`Matrix.exists_unitary_conj_isUpperTriangular_diag_comp`), yielding the unordered Horn converse
(`Matrix.exists_upperTriangular_singularValues_eq_of_forall_prod_le`) and both directions of
Mirsky's lemma (`Matrix.PosDef.prod_leadingPrincipalMinor_ratio_le`,
`Matrix.PosDef.prod_leadingPrincipalMinor_ratio_eq`,
`Matrix.PosDef.prod_sortDesc_leadingPrincipalMinor_ratio_le`, and
`Matrix.exists_posDef_eigenvalues₀_eq_and_leadingPrincipalMinor_eq`).

## References

* A. Horn, Proc. Amer. Math. Soc. **5** (1954), 4–7; N. N. Chan and K.-H. Li, J. Math. Anal. Appl.
  **91** (1983), 562–566.
* R. A. Horn and C. R. Johnson, *Topics in Matrix Analysis*, 1991, Lemma 3.6.2 and Theorem 3.6.6;
  A. W. Marshall, I. Olkin and B. C. Arnold, *Inequalities: Theory of Majorization*, 2011, 9.E.5–6.
-/

public section

open Finset Matrix
open scoped ComplexOrder

namespace Matrix

/-! ### Plane embeddings, block extensions, and cyclic shifts -/

private def embedTwo {m : ℕ} {𝕜 : Type*} [Zero 𝕜] [One 𝕜]
    (i₀ i₁ : Fin m) (A : Matrix (Fin 2) (Fin 2) 𝕜) : Matrix (Fin m) (Fin m) 𝕜 :=
  Matrix.of fun i j ↦
    if i = i₀ then (if j = i₀ then A 0 0 else if j = i₁ then A 0 1 else 0)
    else if i = i₁ then (if j = i₀ then A 1 0 else if j = i₁ then A 1 1 else 0)
    else if i = j then 1 else 0

private theorem embedTwo_eq_zero_of_ne {m : ℕ} {𝕜 : Type*} [Zero 𝕜] [One 𝕜] {i₀ i₁ i j : Fin m}
    {A : Matrix (Fin 2) (Fin 2) 𝕜} (hij : i ≠ j)
    (h : ¬ ((i = i₀ ∨ i = i₁) ∧ (j = i₀ ∨ j = i₁))) : embedTwo i₀ i₁ A i j = 0 := by
  simp only [embedTwo, of_apply]; split_ifs <;> simp_all

private theorem embedTwo_conjTranspose {m : ℕ} {𝕜 : Type*} [Semiring 𝕜] [StarRing 𝕜]
    {i₀ i₁ : Fin m} (h : i₀ ≠ i₁) (A : Matrix (Fin 2) (Fin 2) 𝕜) :
    (embedTwo i₀ i₁ A)ᴴ = embedTwo i₀ i₁ Aᴴ := by
  ext i j; simp only [conjTranspose_apply, embedTwo, of_apply]
  by_cases hi0 : i = i₀ <;> by_cases hj0 : j = i₀
  · simp [hi0, hj0]
  · by_cases hj1 : j = i₁ <;> simp [hi0, hj0, hj1, h.symm]
  · by_cases hi1 : i = i₁ <;> simp [hi0, hj0, hi1, h.symm]
  · by_cases hi1 : i = i₁ <;> by_cases hj1 : j = i₁ <;>
      by_cases hij : i = j <;> simp [hi0, hi1, hj0, hj1, hij, h.symm, eq_comm]

private theorem embedTwo_mul {m : ℕ} {𝕜 : Type*} [Semiring 𝕜] {i₀ i₁ : Fin m} (h : i₀ ≠ i₁)
    (A B : Matrix (Fin 2) (Fin 2) 𝕜) :
    embedTwo i₀ i₁ (A * B) = embedTwo i₀ i₁ A * embedTwo i₀ i₁ B := by
  ext i j; rw [Matrix.mul_apply]
  by_cases hi : i = i₀ ∨ i = i₁
  · rw [Finset.sum_eq_add i₀ i₁ h (fun k _ hk ↦ by
      rcases hi with rfl | rfl <;> simp [embedTwo, hk.left, hk.right, h.symm]) (by simp) (by simp)]
    rcases hi with rfl | rfl <;> (simp only [embedTwo, of_apply, ↓reduceIte, h.symm,
      Matrix.mul_apply, Fin.sum_univ_two]; split_ifs <;> simp)
  · rw [not_or] at hi
    rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [embedTwo, hi.left, hi.right, hki.symm])
      (by simp)]; simp [embedTwo, hi.left, hi.right]

private theorem embedTwo_mem_unitaryGroup {m : ℕ} {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜]
    {i₀ i₁ : Fin m} (h : i₀ ≠ i₁) {A : Matrix (Fin 2) (Fin 2) 𝕜}
    (hA : A ∈ unitaryGroup (Fin 2) 𝕜) : embedTwo i₀ i₁ A ∈ unitaryGroup (Fin m) 𝕜 := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose] at hA ⊢
  rw [embedTwo_conjTranspose h, ← embedTwo_mul h, hA]
  ext i j; simp only [embedTwo, of_apply, Matrix.one_apply]; split_ifs <;> simp_all

private def blockSucc {k : ℕ} {𝕜 : Type*} [Zero 𝕜] [One 𝕜] (A : Matrix (Fin k) (Fin k) 𝕜) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) 𝕜 :=
  Matrix.of fun i j ↦
    Fin.cases (Fin.cases 1 (fun _ ↦ 0) j) (fun i' ↦ Fin.cases 0 (fun j' ↦ A i' j') j) i

private theorem blockSucc_mem_unitaryGroup {k : ℕ} {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜]
    {A : Matrix (Fin k) (Fin k) 𝕜} (hA : A ∈ unitaryGroup (Fin k) 𝕜) :
    blockSucc A ∈ unitaryGroup (Fin (k + 1)) 𝕜 := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose] at hA ⊢
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;>
    simp [blockSucc, Matrix.one_apply, Ne.symm (Fin.succ_ne_zero _)]
  simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hA i') j'

private noncomputable def shiftCycle {m : ℕ} (p : Fin (m + 1)) : Equiv.Perm (Fin (m + 2)) :=
  Equiv.ofBijective (Fin.cases p.castSucc p.castSucc.succAbove) <|
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i j hij ↦
      Fin.cases (fun j hij ↦ Fin.cases (fun _ ↦ rfl)
        (fun _ h ↦ absurd h.symm (Fin.succAbove_ne _ _)) j hij)
        (fun _ j hij ↦ Fin.cases (fun h ↦ absurd h (Fin.succAbove_ne _ _))
          (fun _ h ↦ congrArg Fin.succ (Fin.succAbove_right_injective h)) j hij) i j hij, rfl⟩

private theorem permMatrix_mul_diagonal_mul_conjTranspose {m : ℕ} (τ : Equiv.Perm (Fin m))
    (d : Fin m → ℝ) : τ.permMatrix ℝ * diagonal d * (τ.permMatrix ℝ)ᴴ = diagonal (d ∘ τ) := by
  ext i j; rw [Matrix.mul_apply]; simp only [mul_diagonal, conjTranspose_apply, star_trivial,
    Equiv.Perm.permMatrix]; rw [Finset.sum_eq_single (τ i) (fun _ _ hki ↦ by simp [hki.symm])
      (by simp)]; by_cases hij : i = j <;> simp [hij, Ne.symm]

/-! ### Two-by-two orthogonal mixing and inductive log-majorization step -/

private theorem rot2_mem_unitaryGroup {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) :
    !![c, -s; s, c] ∈ unitaryGroup (Fin 2) ℝ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose]; ext i j; fin_cases i <;> fin_cases j <;>
    simp only [conjTranspose_apply, star_trivial, Matrix.mul_apply, Fin.sum_univ_two, of_apply,
      cons_val_zero, cons_val_one, Matrix.one_apply, Fin.zero_eta, Fin.mk_one, Fin.isValue,
      ↓reduceIte, zero_ne_one, one_ne_zero] <;> nlinarith

private theorem exists_unitary_mul_diagonal_mul_unitary_two_pos {a b x : ℝ}
    (hb : 0 ≤ b) (hba : b < a) (hbx : b ≤ x) (hxa : x ≤ a) (hx : 0 < x) :
    ∃ (Q P : unitaryGroup (Fin 2) ℝ) (y : ℝ),
      (Q : Matrix (Fin 2) (Fin 2) ℝ) * diagonal ![a, b] * P = !![x, y; 0, a * b / x] := by
  have hden : 0 < a ^ 2 - b ^ 2 := by nlinarith
  set c := √((x ^ 2 - b ^ 2) / (a ^ 2 - b ^ 2)); set s := √((a ^ 2 - x ^ 2) / (a ^ 2 - b ^ 2))
  have hc2 : c ^ 2 = (x ^ 2 - b ^ 2) / (a ^ 2 - b ^ 2) :=
    Real.sq_sqrt (div_nonneg (by nlinarith) hden.le)
  have hs2 : s ^ 2 = (a ^ 2 - x ^ 2) / (a ^ 2 - b ^ 2) :=
    Real.sq_sqrt (div_nonneg (by nlinarith) hden.le)
  have hcs : c ^ 2 + s ^ 2 = 1 := by rw [hc2, hs2]; field_simp [hden.ne']; ring
  have hacs : a ^ 2 * c ^ 2 + b ^ 2 * s ^ 2 = x ^ 2 := by rw [hc2, hs2]; field_simp [hden.ne']; ring
  set c' := a * c / x; set s' := -(b * s / x)
  refine ⟨⟨!![c', -s'; s', c'], rot2_mem_unitaryGroup (by
      simp only [c', s']; field_simp [hx.ne']; nlinarith)⟩,
    ⟨_, rot2_mem_unitaryGroup hcs⟩, (-(a ^ 2 - b ^ 2) * c * s) / x, ?_⟩
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]; simp_rw [mul_diagonal]
  fin_cases i <;> fin_cases j <;> simp only [c', s', of_apply, cons_val_zero, cons_val_one,
    Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
    (field_simp [hx.ne']; first | nlinarith | linear_combination a * b * hcs)

private theorem exists_unitary_mul_diagonal_mul_unitary_two {a b x : ℝ}
    (hb : 0 ≤ b) (hbx : b ≤ x) (hxa : x ≤ a) :
    ∃ (Q P : unitaryGroup (Fin 2) ℝ) (y z : ℝ),
      (Q : Matrix (Fin 2) (Fin 2) ℝ) * diagonal ![a, b] * P = !![x, y; 0, z] ∧
      b ≤ z ∧ z ≤ a ∧ x * z = a * b ∧ (x = 0 → z = 0) := by
  rcases (hbx.trans hxa).eq_or_lt with hba | hba
  · have hxa' : x = a := le_antisymm hxa (hba ▸ hbx)
    exact ⟨1, 1, 0, a, by ext i j; fin_cases i <;> fin_cases j <;> simp [hxa', hba],
      hba.le, le_rfl, by rw [hxa', hba], fun hx ↦ hxa' ▸ hx⟩
  · rcases (hb.trans hbx).eq_or_lt with hx0 | hxpos
    · have hx : x = 0 := hx0.symm; have hb0 : b = 0 := le_antisymm (hx ▸ hbx) hb
      exact ⟨1, ⟨!![0, 1; 1, 0], by
          rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
          ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]⟩, a, 0,
        by ext i j; fin_cases i <;> fin_cases j <;> simp [hx, hb0, Matrix.mul_apply],
        hb0.le, hb0 ▸ hba.le, by simp [hx, hb0], fun _ ↦ rfl⟩
    · obtain ⟨Q, P, y, hQP⟩ :=
        exists_unitary_mul_diagonal_mul_unitary_two_pos hb hba hbx hxa hxpos
      exact ⟨Q, P, y, a * b / x, hQP, (le_div_iff₀ hxpos).mpr (by nlinarith),
        (div_le_iff₀ hxpos).mpr (by nlinarith), mul_div_cancel₀ _ hxpos.ne',
        fun hx ↦ absurd hx hxpos.ne'⟩

private theorem exists_adj_bracket : ∀ {m : ℕ} {σ : Fin (m + 2) → ℝ} {x : ℝ},
    σ (Fin.last (m + 1)) ≤ x → x ≤ σ 0 → ∃ p : Fin (m + 1), σ p.succ ≤ x ∧ x ≤ σ p.castSucc
  | 0, _, _, hlo, hhi => ⟨0, hlo, hhi⟩
  | _ + 1, σ, x, hlo, hhi => if h1 : σ 1 ≤ x then ⟨0, h1, hhi⟩ else
      let ⟨p, hp1, hp2⟩ := exists_adj_bracket (σ := fun i ↦ σ i.succ) hlo (le_of_not_ge h1)
      ⟨p.succ, hp1, hp2⟩

private theorem mul_prod_succ_filter_lt {m : ℕ} (r : Fin (m + 2) → ℝ) (k : ℕ) :
    r 0 * ∏ i : Fin (m + 1) with i.val < k, r i.succ =
      ∏ j : Fin (m + 2) with j.val < k + 1, r j := by
  rw [← Finset.mul_prod_erase (Finset.univ.filter fun j : Fin (m + 2) ↦ j.val < k + 1) r
    (Finset.mem_filter.mpr ⟨Finset.mem_univ (0 : Fin (m + 2)), by simp⟩)]; congr 1
  refine Finset.prod_bij (fun i _ ↦ i.succ) (fun i hi ↦ Finset.mem_erase.mpr ⟨Fin.succ_ne_zero i,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.succ_lt_succ (Finset.mem_filter.mp hi).right⟩⟩)
    (fun _ _ _ _ h ↦ Fin.succ_injective _ h) (fun j hj ↦ by
      obtain ⟨hne, hjS⟩ := Finset.mem_erase.mp hj; obtain ⟨i, rfl⟩ := Fin.eq_succ_of_ne_zero hne
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Nat.lt_of_succ_lt_succ (Finset.mem_filter.mp hjS).right⟩, rfl⟩) (fun _ _ ↦ rfl)

private theorem mul_prod_reduced_eq {m : ℕ} {σ : Fin (m + 2) → ℝ} {r₀ z : ℝ}
    (p : Fin (m + 1)) (hprod : r₀ * z = σ p.castSucc * σ p.succ) (k : ℕ) (hk : p.val < k) :
    r₀ * ∏ i : Fin (m + 1) with i.val < k, (if i = p then z else σ (p.castSucc.succAbove i)) =
      ∏ j : Fin (m + 2) with j.val < k + 1, σ j := by
  let T : Finset (Fin (m + 1)) := Finset.univ.filter fun i ↦ i.val < k
  let S : Finset (Fin (m + 2)) := Finset.univ.filter fun j ↦ j.val < k + 1
  have hlt (i : Fin (m + 1)) : (p.castSucc.succAbove i).val < k + 1 ↔ i.val < k := by
    by_cases h : i < p
    · rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.mpr h), Fin.val_castSucc]
      exact ⟨fun _ ↦ lt_trans h hk, fun hi ↦ Nat.lt_succ_of_lt hi⟩
    · rw [Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.mpr (not_lt.mp h)),
        Fin.val_succ]; exact Nat.succ_lt_succ_iff
  have hS : ∏ j ∈ S.erase p.castSucc, σ j = ∏ i ∈ T, σ (p.castSucc.succAbove i) :=
    (Finset.prod_bij (fun i _ ↦ p.castSucc.succAbove i)
      (fun i hi ↦ Finset.mem_erase.mpr ⟨Fin.succAbove_ne _ _, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (hlt i).mpr (Finset.mem_filter.mp hi).right⟩⟩)
      (fun _ _ _ _ h ↦ Fin.succAbove_right_injective h)
      (fun j hj ↦ by
        obtain ⟨hne, hjS⟩ := Finset.mem_erase.mp hj; obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hne
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (hlt i).mp (Finset.mem_filter.mp hjS).right⟩, rfl⟩) (fun _ _ ↦ rfl)).symm
  have htail : ∏ i ∈ T.erase p, (if i = p then z else σ (p.castSucc.succAbove i)) =
      ∏ i ∈ T.erase p, σ (p.castSucc.succAbove i) := Finset.prod_congr rfl fun _ hi ↦
    ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hi).left
  have hpT : p ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
  rw [← Finset.mul_prod_erase S σ (a := p.castSucc) (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simp; omega⟩), hS, ← Finset.mul_prod_erase T _ hpT,
    ← Finset.mul_prod_erase T _ hpT, Fin.succAbove_of_le_castSucc _ _ le_rfl, htail]
  simp only [↓reduceIte, ← mul_assoc, hprod]

private theorem hornStep_antitone_nonneg {m : ℕ} {σ : Fin (m + 2) → ℝ}
    (hσ : Antitone σ) (hσ0 : 0 ≤ σ) {p : Fin (m + 1)} {z : ℝ}
    (hzlo : σ p.succ ≤ z) (hzhi : z ≤ σ p.castSucc) :
    let σ' : Fin (m + 1) → ℝ := fun i ↦ if i = p then z else σ (p.castSucc.succAbove i)
    Antitone σ' ∧ 0 ≤ σ' := by
  intro σ'
  refine ⟨fun a b hab ↦ ?_, fun _ ↦ by
    simp only [σ']; split_ifs; exacts [(hσ0 p.succ).trans hzlo, hσ0 _]⟩
  simp only [σ']; by_cases hap : a = p <;> by_cases hbp : b = p
  · simp [hap, hbp]
  · subst hap; simp only [hbp, ↓reduceIte,
      Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.mpr hab)]
    exact (hσ (Fin.succ_le_succ_iff.mpr hab)).trans hzlo
  · subst hbp; simp only [hap, ↓reduceIte, Fin.succAbove_of_castSucc_lt _ _
      (Fin.castSucc_lt_castSucc_iff.mpr (lt_of_le_of_ne hab hap))]
    exact hzhi.trans (hσ (Fin.castSucc_le_castSucc_iff.mpr hab))
  · simp only [hap, hbp, ↓reduceIte]; exact hσ ((Fin.strictMono_succAbove _).monotone hab)

private theorem hornStep_logMajorization {m : ℕ} {σ r : Fin (m + 2) → ℝ}
    (hσ : Antitone σ) (hσ0 : 0 ≤ σ) (hr : Antitone r) (hr0 : 0 ≤ r)
    (hle : ∀ k, ∏ i : Fin (m + 2) with i.val < k, r i ≤ ∏ i : Fin (m + 2) with i.val < k, σ i)
    (heq : ∏ i, r i = ∏ i, σ i) {p : Fin (m + 1)} {z : ℝ} (hr0_le : r 0 ≤ σ p.castSucc)
    (hzlo : σ p.succ ≤ z) (hzhi : z ≤ σ p.castSucc)
    (hprod : r 0 * z = σ p.castSucc * σ p.succ) (hz0 : r 0 = 0 → z = 0) :
    let σ' : Fin (m + 1) → ℝ := fun i ↦ if i = p then z else σ (p.castSucc.succAbove i)
    (∀ k, ∏ i : Fin (m + 1) with i.val < k, r i.succ ≤ ∏ i : Fin (m + 1) with i.val < k, σ' i) ∧
      ∏ i : Fin (m + 1), r i.succ = ∏ i : Fin (m + 1), σ' i := by
  intro σ'; have hσ'0 : 0 ≤ σ' := (hornStep_antitone_nonneg hσ hσ0 hzlo hzhi).right
  rcases (hr0 0).eq_or_lt with hr00 | hr0pos
  · have hri : r (0 : Fin (m + 1)).succ = 0 :=
      le_antisymm ((hr (Fin.zero_le _)).trans hr00.symm.le) (hr0 _)
    refine ⟨fun k ↦ by cases k with | zero => simp | succ k =>
      rw [Finset.prod_eq_zero (f := fun i : Fin (m + 1) ↦ r i.succ)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ (0 : Fin (m + 1)), by simp⟩) hri]
      exact Finset.prod_nonneg fun i _ ↦ hσ'0 i,
      by rw [Finset.prod_eq_zero (f := fun i : Fin (m + 1) ↦ r i.succ) (Finset.mem_univ 0) hri,
        Finset.prod_eq_zero (Finset.mem_univ p) (by simp [σ', hz0 hr00.symm])]⟩
  · refine ⟨fun k ↦ ?_, ?_⟩
    · by_cases hkp : k ≤ p.val
      · refine Finset.prod_le_prod₀ (fun i _ ↦ hr0 i.succ) fun i hi ↦ ?_
        have hip : i < p := Fin.lt_def.mpr (lt_of_lt_of_le (Finset.mem_filter.mp hi).right hkp)
        simp only [σ', hip.ne, ↓reduceIte,
          Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.mpr hip)]
        exact (hr (Fin.zero_le _)).trans
          (hr0_le.trans (hσ (Fin.castSucc_le_castSucc_iff.mpr hip.le)))
      · refine le_of_mul_le_mul_left ?_ hr0pos
        rw [mul_prod_succ_filter_lt r k, mul_prod_reduced_eq p hprod k (not_le.mp hkp)]
        exact hle (k + 1)
    · have hf (t : ℕ) : (Finset.univ.filter fun i : Fin t ↦ i.val < t) = Finset.univ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact i.isLt
      have h1 := mul_prod_succ_filter_lt r (m + 1)
      have h2 := mul_prod_reduced_eq p hprod (m + 1) p.isLt; rw [hf, hf] at h1 h2
      exact mul_left_cancel₀ hr0pos.ne' (by rw [h1, h2, heq])

/-! ### Horn's converse of Weyl's theorem -/

private theorem embedTwo_mixed_entries {m : ℕ} (σ : Fin (m + 2) → ℝ) (p : Fin (m + 1))
    (Q₂ P₂ : Matrix (Fin 2) (Fin 2) ℝ) {r₀ y z : ℝ}
    (hQP : Q₂ * diagonal ![σ p.castSucc, σ p.succ] * P₂ = !![r₀, y; 0, z]) :
    let C := embedTwo 0 p.succ Q₂ * diagonal (σ ∘ shiftCycle p) * embedTwo 0 p.succ P₂
    let σ' : Fin (m + 1) → ℝ := fun i ↦ if i = p then z else σ (p.castSucc.succAbove i)
    C 0 0 = r₀ ∧ (∀ i : Fin (m + 1), C i.succ 0 = 0) ∧
      (∀ i j : Fin (m + 1), C i.succ j.succ = diagonal σ' i j) := by
  intro C σ'; have h0p : (0 : Fin (m + 2)) ≠ p.succ := (Fin.succ_ne_zero p).symm
  have hsum2 (i j : Fin (m + 2)) (hi : i = 0 ∨ i = p.succ) :
      C i j = embedTwo 0 p.succ Q₂ i 0 * σ p.castSucc * embedTwo 0 p.succ P₂ 0 j +
        embedTwo 0 p.succ Q₂ i p.succ * σ p.succ * embedTwo 0 p.succ P₂ p.succ j := by
    dsimp only [C]; rw [Matrix.mul_apply]; simp_rw [mul_diagonal]
    rw [Finset.sum_eq_add 0 p.succ h0p (fun _ _ hk ↦ by
      rcases hi with rfl | rfl <;> simp [embedTwo, hk.left, hk.right, h0p.symm])
      (by simp) (by simp)]
    simp only [Function.comp_apply,
      show shiftCycle p p.succ = p.succ from Fin.succAbove_of_le_castSucc _ _ le_rfl]; rfl
  have h2 (a b : Fin 2) :
      C (if a = 0 then 0 else p.succ) (if b = 0 then 0 else p.succ) = !![r₀, y; 0, z] a b := by
    rw [← hQP, hsum2 _ _ (by fin_cases a <;> simp)]; fin_cases a <;> fin_cases b <;>
      simp [embedTwo, h0p.symm, Matrix.mul_apply, Fin.sum_univ_two, diagonal_apply]
  have hrow (i : Fin (m + 1)) (hip : i ≠ p) (j : Fin (m + 2)) :
      C i.succ j = σ (p.castSucc.succAbove i) * embedTwo 0 p.succ P₂ i.succ j := by
    have hi0 := Fin.succ_ne_zero i; have hip' : i.succ ≠ p.succ := (Fin.succ_injective _).ne hip
    dsimp only [C]; rw [Matrix.mul_apply]; simp_rw [mul_diagonal]
    rw [Finset.sum_eq_single i.succ (fun _ _ hki ↦ by simp [embedTwo, hi0, hip', hki.symm])
      (by simp)]
    simp only [embedTwo, of_apply, hi0, hip', ↓reduceIte, one_mul, Function.comp_apply]; rfl
  refine ⟨by simpa using h2 0 0, fun i ↦ ?_, fun i j ↦ ?_⟩
  · by_cases hip : i = p
    · rw [hip]; simpa using h2 1 0
    · rw [hrow i hip 0]; simp [embedTwo, Fin.succ_ne_zero i, hip]
  · by_cases hip : i = p
    · by_cases hjp : j = p
      · rw [hip, hjp, diagonal_apply_eq]; simp only [σ', ↓reduceIte]; simpa using h2 1 1
      · rw [hip, hsum2 p.succ j.succ (Or.inr rfl)]
        simp [embedTwo, h0p.symm, Fin.succ_ne_zero j, hjp, Ne.symm hjp]
    · rw [hrow i hip j.succ]; have hip' : i.succ ≠ p.succ := (Fin.succ_injective _).ne hip
      by_cases hij : i = j
      · subst hij; simp [embedTwo, Fin.succ_ne_zero i, hip', σ', hip]
      · simp [embedTwo, Fin.succ_ne_zero i, hip', hij, Fin.succ_inj]

private theorem blockSucc_mul_mul_blockSucc {k : ℕ} (U V : Matrix (Fin k) (Fin k) ℝ)
    (C : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) (h0 : ∀ i : Fin k, C i.succ 0 = 0) :
    (blockSucc U * C * blockSucc V) 0 0 = C 0 0 ∧
    (∀ i : Fin k, (blockSucc U * C * blockSucc V) i.succ 0 = 0) ∧
    (∀ i j : Fin k, (blockSucc U * C * blockSucc V) i.succ j.succ =
      (U * C.submatrix Fin.succ Fin.succ * V) i j) := by
  have hL00 : (blockSucc U * C) 0 0 = C 0 0 := by
    rw [Matrix.mul_apply, Fin.sum_univ_succ]; simp [blockSucc]
  have hLs0 (i : Fin k) : (blockSucc U * C) i.succ 0 = 0 := by
    rw [Matrix.mul_apply, Fin.sum_univ_succ]; simp [blockSucc, h0]
  have hLss (i l : Fin k) : (blockSucc U * C) i.succ l.succ =
      (U * C.submatrix Fin.succ Fin.succ) i l := by
    rw [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.mul_apply]; simp [blockSucc]
  have hV0 (l : Fin k) : blockSucc V l.succ 0 = 0 := rfl
  refine ⟨by rw [Matrix.mul_apply, Fin.sum_univ_succ, show blockSucc V 0 0 = 1 from rfl, hL00,
      mul_one, Finset.sum_eq_zero fun l _ ↦ by rw [hV0 l, mul_zero], add_zero],
    fun i ↦ ?_, fun i j ↦ ?_⟩
  · rw [Matrix.mul_apply, Fin.sum_univ_succ, hLs0, zero_mul, zero_add]
    exact Finset.sum_eq_zero fun l _ ↦ by rw [hV0 l, mul_zero]
  · rw [Matrix.mul_apply, Fin.sum_univ_succ, show blockSucc V 0 j.succ = 0 from rfl, mul_zero,
      zero_add, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [hLss]; rfl

private theorem hornStep_assemble {m : ℕ} {σ r : Fin (m + 2) → ℝ} (p : Fin (m + 1))
    (Q₂ P₂ : unitaryGroup (Fin 2) ℝ) {y z : ℝ}
    (hQP : (Q₂ : Matrix (Fin 2) (Fin 2) ℝ) * diagonal ![σ p.castSucc, σ p.succ] * P₂ =
      !![r 0, y; 0, z])
    {M' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} {U' V' : unitaryGroup (Fin (m + 1)) ℝ}
    (hM'tri : M'.BlockTriangular id) (hM'diag : ∀ i, M' i i = r i.succ)
    (hM'svd : M' = (U' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) *
      diagonal (fun i ↦ if i = p then z else σ (p.castSucc.succAbove i)) *
      (V' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)) :
    ∃ (M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) (U V : unitaryGroup (Fin (m + 2)) ℝ),
      M.BlockTriangular id ∧ (∀ i, M i i = r i) ∧
      M = (U : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) * diagonal σ * V := by
  let τ := shiftCycle p; have h0p : (0 : Fin (m + 2)) ≠ p.succ := (Fin.succ_ne_zero p).symm
  set C := embedTwo 0 p.succ Q₂.val * diagonal (σ ∘ τ) * embedTwo 0 p.succ P₂.val
  obtain ⟨hC00, hCs0, hCss⟩ := embedTwo_mixed_entries σ p Q₂.val P₂.val hQP
  have hsubC : C.submatrix Fin.succ Fin.succ =
      diagonal (fun i ↦ if i = p then z else σ (p.castSucc.succAbove i)) := Matrix.ext hCss
  obtain ⟨hM00, hMs0, hMss⟩ := blockSucc_mul_mul_blockSucc U'.val V'.val C hCs0
  let τU : unitaryGroup (Fin (m + 2)) ℝ := ⟨τ.permMatrix ℝ, permMatrix_mem_unitary τ⟩
  refine ⟨blockSucc U'.val * C * blockSucc V'.val,
    ⟨blockSucc U'.val, blockSucc_mem_unitaryGroup U'.property⟩ *
      ⟨embedTwo 0 p.succ Q₂.val, embedTwo_mem_unitaryGroup h0p Q₂.property⟩ * τU,
    star τU * ⟨embedTwo 0 p.succ P₂.val, embedTwo_mem_unitaryGroup h0p P₂.property⟩ *
      ⟨blockSucc V'.val, blockSucc_mem_unitaryGroup V'.property⟩,
    fun i j hji ↦ Fin.cases (fun h ↦ absurd h (Fin.not_lt_zero _)) (fun i' hji ↦
      Fin.cases (fun _ ↦ hMs0 i') (fun j' hji' ↦ by
        rw [hMss, hsubC, ← hM'svd]; exact hM'tri (Fin.succ_lt_succ_iff.mp hji')) j hji) i hji,
    fun i ↦ Fin.cases (hM00.trans hC00) (fun i' ↦ by rw [hMss, hsubC, ← hM'svd, hM'diag]) i,
    by simp only [C, τU, Submonoid.coe_mul, ← permMatrix_mul_diagonal_mul_conjTranspose τ σ,
        Matrix.mul_assoc]; rfl⟩

/-- **Horn's converse of Weyl's theorem (real nonnegative form with explicit orthogonal SVD).** -/
theorem exists_upperTriangular_eq_unitary_mul_diagonal_mul_unitary :
    ∀ {n : ℕ} {σ r : Fin n → ℝ}, Antitone σ → 0 ≤ σ → Antitone r → 0 ≤ r →
      (∀ k, ∏ i : Fin n with i.val < k, r i ≤ ∏ i : Fin n with i.val < k, σ i) →
      ∏ i, r i = ∏ i, σ i →
      ∃ (M : Matrix (Fin n) (Fin n) ℝ) (U V : unitaryGroup (Fin n) ℝ),
        M.BlockTriangular id ∧ (∀ i, M i i = r i) ∧
        M = (U : Matrix (Fin n) (Fin n) ℝ) * diagonal σ * V
  | 0, _, _, _, _, _, _, _, _ =>
    ⟨0, 1, 1, fun i ↦ i.elim0, fun i ↦ i.elim0, by ext i; exact i.elim0⟩
  | 1, σ, r, _, _, _, _, _, heq => by
    have h0 : r 0 = σ 0 := by simpa [Fin.prod_univ_one] using heq
    exact ⟨diagonal σ, 1, 1, blockTriangular_diagonal σ, fun i ↦ by fin_cases i; simp [h0], by simp⟩
  | m + 2, σ, r, hσ, hσ0, hr, hr0, hle, heq => by
    have hr0_le : r 0 ≤ σ 0 := by
      have h1 := hle 1; rw [show (Finset.univ.filter fun i : Fin (m + 2) ↦ i.val < 1) = {0} by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff, Fin.val_zero, Nat.lt_one_iff]] at h1; simpa using h1
    have hlast_le : σ (Fin.last (m + 1)) ≤ r 0 := by
      by_contra hlt; push Not at hlt
      have hall (i : Fin (m + 2)) : r i < σ i :=
        (hr (Fin.zero_le i)).trans_lt (hlt.trans_le (hσ (Fin.le_last i)))
      refine ne_of_lt (show ∏ i : Fin (m + 2), r i < ∏ i : Fin (m + 2), σ i from ?_) heq
      rw [Fin.prod_univ_succ (f := r), Fin.prod_univ_succ (f := σ)]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun (i : Fin (m + 1)) _
          ↦ hr0 i.succ) fun (i : Fin (m + 1)) _ ↦ (hall i.succ).le) (hr0 0))
        (mul_lt_mul_of_pos_right (hall 0)
          (Finset.prod_pos fun (i : Fin (m + 1)) _ ↦ (hr0 i.succ).trans_lt (hall i.succ)))
    obtain ⟨p, hp1, hp2⟩ := exists_adj_bracket hlast_le hr0_le
    obtain ⟨Q₂, P₂, _, z, hQP, hzlo, hzhi, hprod, hz0⟩ :=
      exists_unitary_mul_diagonal_mul_unitary_two (hσ0 p.succ) hp1 hp2
    obtain ⟨hσ', hσ'0⟩ := hornStep_antitone_nonneg hσ hσ0 hzlo hzhi
    obtain ⟨hle', heq'⟩ := hornStep_logMajorization hσ hσ0 hr hr0 hle heq hp2 hzlo hzhi hprod hz0
    obtain ⟨_, _, _, hM'tri, hM'diag, hM'svd⟩ :=
      exists_upperTriangular_eq_unitary_mul_diagonal_mul_unitary hσ' hσ'0
        (fun _ _ hab ↦ hr (Fin.succ_le_succ_iff.mpr hab)) (fun i ↦ hr0 i.succ) hle' heq'
    exact hornStep_assemble p Q₂ P₂ hQP hM'tri hM'diag hM'svd

/-- **Horn's converse of Weyl's theorem.** Decreasing nonnegative `σ` and `μ : Fin n → 𝕜`
satisfying Weyl's product bounds with equal full products are realized by an upper-triangular
matrix over `𝕜`. -/
theorem exists_upperTriangular_singularValues_eq {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {σ : Fin n → ℝ} {μ : Fin n → 𝕜}
    (hσ : Antitone σ) (hσ0 : 0 ≤ σ) (hμ : Antitone fun i ↦ ‖μ i‖)
    (hle : ∀ k, ∏ i : Fin n with i.val < k, ‖μ i‖ ≤ ∏ i : Fin n with i.val < k, σ i)
    (heq : ∏ i, ‖μ i‖ = ∏ i, σ i) :
    ∃ M : Matrix (Fin n) (Fin n) 𝕜, M.BlockTriangular id ∧ (∀ i, M i i = μ i) ∧
      ∀ i : Fin n, (Matrix.toEuclideanLin M).singularValues i = σ i := by
  obtain ⟨M₀, U₀, V₀, htri₀, hdiag₀, hsvd₀⟩ :=
    exists_upperTriangular_eq_unitary_mul_diagonal_mul_unitary hσ hσ0 hμ (fun _ ↦ norm_nonneg _)
      hle heq
  let f : ℝ →+* 𝕜 := algebraMap ℝ 𝕜; have hf (x : ℝ) : f (star x) = star (f x) := by simp [f]
  let phase : Fin n → 𝕜 := fun i ↦ if μ i = 0 then 1 else μ i / (‖μ i‖ : 𝕜)
  have hphase (i : Fin n) : phase i ∈ unitary 𝕜 := by
    rw [Unitary.mem_iff]; by_cases h : μ i = 0
    · simp [phase, h]
    · have hn : (‖μ i‖ : 𝕜) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h
      have hmul : star (μ i) * μ i = (‖μ i‖ : 𝕜) ^ 2 := by rw [RCLike.star_def, RCLike.conj_mul]
      simp only [phase, h, ↓reduceIte, star_div₀, RCLike.star_def, RCLike.conj_ofReal]
      constructor <;> (field_simp [hn]; rw [← RCLike.star_def]; linear_combination hmul)
  let D : unitaryGroup (Fin n) 𝕜 := ⟨diagonal phase, diagonal_mem_unitary.mpr <|
    Unitary.mem_iff.mpr ⟨funext fun i ↦ (Unitary.mem_iff.mp (hphase i)).left,
      funext fun i ↦ (Unitary.mem_iff.mp (hphase i)).right⟩⟩
  refine ⟨D.val * M₀.map f, (blockTriangular_diagonal phase).mul (htri₀.map f), fun i ↦ ?_,
    fun i ↦ singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary (D.val * M₀.map f) σ
      hσ0 hσ (D * ⟨U₀.val.map f, map_mem_unitary f hf U₀.property⟩)
      ⟨V₀.val.map f, map_mem_unitary f hf V₀.property⟩ ?_ i⟩
  · simp only [D, diagonal_mul, map_apply, hdiag₀ i, f, RCLike.algebraMap_eq_ofReal]
    by_cases h : μ i = 0
    · simp [phase, h]
    · simp [phase, h, div_mul_cancel₀ _ (show (‖μ i‖ : 𝕜) ≠ 0 by
        exact_mod_cast norm_ne_zero_iff.mpr h)]
  · simp only [Submonoid.coe_mul, hsvd₀, Matrix.map_mul, Matrix.mul_assoc,
      show (diagonal σ).map f = diagonal (fun j ↦ (σ j : 𝕜)) by
        ext i j; by_cases hij : i = j <;> simp [hij, f]]

/-! ### Unitary diagonal reordering of upper-triangular matrices -/

private theorem exists_unitary_conj_upperTriangular_swap_two {𝕜 : Type*} [RCLike 𝕜] (a b c : 𝕜) :
    ∃ Q : unitaryGroup (Fin 2) 𝕜,
      ((Q : Matrix (Fin 2) (Fin 2) 𝕜)ᴴ * !![a, c; 0, b] * Q) 1 0 = 0 ∧
      ((Q : Matrix (Fin 2) (Fin 2) 𝕜)ᴴ * !![a, c; 0, b] * Q) 0 0 = b ∧
      ((Q : Matrix (Fin 2) (Fin 2) 𝕜)ᴴ * !![a, c; 0, b] * Q) 1 1 = a := by
  by_cases hab : a = b
  · exact ⟨1, by simp [hab], by simp [hab], by simp [hab]⟩
  · have hpos : 0 < ‖b - a‖ ^ 2 + ‖c‖ ^ 2 :=
      add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hab))))
        (sq_nonneg _)
    set r : ℝ := √(‖b - a‖ ^ 2 + ‖c‖ ^ 2)
    have hrK : (r : 𝕜) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
    have hr2 : (r : 𝕜) ^ 2 = star c * c + star (b - a) * (b - a) := by
      rw [← RCLike.ofReal_pow, Real.sq_sqrt hpos.le, RCLike.ofReal_add, RCLike.ofReal_pow,
        RCLike.ofReal_pow, ← RCLike.conj_mul, ← RCLike.conj_mul, add_comm]; rfl
    set α : 𝕜 := c / (r : 𝕜); set β : 𝕜 := (b - a) / (r : 𝕜)
    have hnorm : star α * α + star β * β = 1 := by
      simp only [α, β, star_div₀, show star (r : 𝕜) = (r : 𝕜) from RCLike.conj_ofReal r]
      field_simp [hrK]; linear_combination -hr2
    let Qm : Matrix (Fin 2) (Fin 2) 𝕜 := !![α, -star β; β, star α]
    have hQ : Qm ∈ unitaryGroup (Fin 2) 𝕜 := by
      rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
      ext i j; fin_cases i <;> fin_cases j <;> simp only [Qm, conjTranspose_apply,
        Matrix.mul_apply, Fin.sum_univ_two, of_apply, cons_val_zero, cons_val_one, Matrix.one_apply,
        Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, star_neg,
        star_star] <;> (first | ring1 | linear_combination hnorm)
    have h1 : a * α + c * β = b * α := by simp only [α, β]; field_simp [hrK]; ring
    have h2 : b * α - c * β = a * α := by simp only [α, β]; field_simp [hrK]; ring
    refine ⟨⟨Qm, hQ⟩, ?_, ?_, ?_⟩ <;> simp only [Qm, conjTranspose_apply, Matrix.mul_apply,
      Fin.sum_univ_two, of_apply, cons_val_zero, cons_val_one, Fin.isValue, star_neg, star_star]
    · linear_combination -β * h1
    · linear_combination star α * h1 + b * hnorm
    · linear_combination star α * h2 + a * hnorm

private theorem embedTwo_conj_submatrix_two {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜] {n : ℕ}
    {M : Matrix (Fin n) (Fin n) 𝕜} {a b : Fin n} (hne : a ≠ b) (hMba : M b a = 0)
    (Q : Matrix (Fin 2) (Fin 2) 𝕜) (x y : Fin 2) :
    ((embedTwo a b Q)ᴴ * M * embedTwo a b Q) (if x = 0 then a else b) (if y = 0 then a else b) =
      (Qᴴ * !![M a a, M a b; 0, M b b] * Q) x y := by
  have hs (f : Fin n → 𝕜) (hx : ∀ r, r ≠ a → r ≠ b → f r = 0) : ∑ r, f r = f a + f b :=
    Finset.sum_eq_add a b hne (fun r _ hr ↦ hx r hr.left hr.right) (by simp) (by simp)
  simp only [Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm,
    hs _ (fun _ ha hb ↦ Finset.sum_eq_zero fun _ _ ↦ by
      fin_cases x <;> simp [embedTwo, ha, hb, hne, hne.symm]),
    hs _ (fun _ ha hb ↦ by fin_cases y <;> simp [embedTwo, ha, hb, hne, hne.symm]),
    hs _ (fun _ ha hb ↦ by fin_cases y <;> simp [embedTwo, ha, hb, hne, hne.symm])]
  fin_cases x <;> fin_cases y <;> (simp only [embedTwo, of_apply, conjTranspose_apply, ↓reduceIte,
    hne.symm, hMba, Fin.sum_univ_two, cons_val_zero, cons_val_one, Fin.isValue, Fin.zero_eta,
    Fin.mk_one, one_ne_zero, mul_zero, zero_mul, add_zero, zero_add]; ring)

private theorem embedTwo_conj_isUpperTriangular {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜] {n : ℕ}
    {M : Matrix (Fin n) (Fin n) 𝕜} (hM : M.BlockTriangular id) {a b : Fin n}
    (hab : b.val = a.val + 1) {Q : Matrix (Fin 2) (Fin 2) 𝕜}
    (hQ10 : (Qᴴ * !![M a a, M a b; 0, M b b] * Q) 1 0 = 0) :
    ((embedTwo a b Q)ᴴ * M * embedTwo a b Q).BlockTriangular id := by
  have hne : a ≠ b := Fin.ne_of_lt (by rw [Fin.lt_def]; omega)
  have hMba : M b a = 0 := hM (show a < b by rw [Fin.lt_def]; omega)
  intro i j hji; dsimp only [id_eq] at hji
  by_cases hij : i = b ∧ j = a
  · rw [hij.left, hij.right]; simpa using (embedTwo_conj_submatrix_two hne hMba Q 1 0).trans hQ10
  · simp only [Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun s _ ↦ ?_
    by_cases h1 : i = r ∨ ((i = a ∨ i = b) ∧ (r = a ∨ r = b))
    · by_cases h2 : s = j ∨ ((s = a ∨ s = b) ∧ (j = a ∨ j = b))
      · have hsr : s < r := by
          have hjiv : j.val < i.val := hji
          have hba : ¬ (i.val = b.val ∧ j.val = a.val) :=
            fun h ↦ hij ⟨Fin.ext h.left, Fin.ext h.right⟩
          rw [Fin.lt_def]; rcases h1 with rfl | ⟨rfl | rfl, rfl | rfl⟩ <;>
            rcases h2 with rfl | ⟨rfl | rfl, rfl | rfl⟩ <;> omega
        rw [hM hsr, mul_zero, zero_mul]
      · rw [embedTwo_eq_zero_of_ne (not_or.mp h2).left (not_or.mp h2).right, mul_zero]
    · rw [embedTwo_conjTranspose hne,
        embedTwo_eq_zero_of_ne (not_or.mp h1).left (not_or.mp h1).right, zero_mul, zero_mul]

private theorem exists_unitary_conj_isUpperTriangular_adjSwap {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {M : Matrix (Fin n) (Fin n) 𝕜} (hM : M.BlockTriangular id)
    {a b : Fin n} (hab : b.val = a.val + 1) :
    ∃ U : unitaryGroup (Fin n) 𝕜, ((U : Matrix (Fin n) (Fin n) 𝕜)ᴴ * M * U).BlockTriangular id ∧
      ∀ i, ((U : Matrix (Fin n) (Fin n) 𝕜)ᴴ * M * U) i i =
        M (Equiv.swap a b i) (Equiv.swap a b i) := by
  have hne : a ≠ b := Fin.ne_of_lt (by rw [Fin.lt_def]; omega)
  have hMba : M b a = 0 := hM (show a < b by rw [Fin.lt_def]; omega)
  obtain ⟨Q, hQ10, hQ00, hQ11⟩ :=
    exists_unitary_conj_upperTriangular_swap_two (M a a) (M b b) (M a b)
  let U : unitaryGroup (Fin n) 𝕜 := ⟨embedTwo a b Q.val, embedTwo_mem_unitaryGroup hne Q.property⟩
  refine ⟨U, embedTwo_conj_isUpperTriangular hM hab hQ10, fun i ↦ ?_⟩
  by_cases hia : i = a
  · rw [hia, Equiv.swap_apply_left]
    simpa [U] using (embedTwo_conj_submatrix_two hne hMba Q.val 0 0).trans hQ00
  · by_cases hib : i = b
    · rw [hib, Equiv.swap_apply_right]
      simpa [U] using (embedTwo_conj_submatrix_two hne hMba Q.val 1 1).trans hQ11
    · rw [Equiv.swap_apply_of_ne_of_ne hia hib]; simp only [Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm, Finset.sum_eq_single i (fun _ _ hri ↦ Finset.sum_eq_zero fun _ _ ↦ by
        simp [U, embedTwo, hia, hib, hri]) (by simp),
        Finset.sum_eq_single i (fun _ _ hsi ↦ by simp [U, embedTwo, hia, hib, hsi]) (by simp)]
      simp [U, embedTwo, hia, hib]

open Equiv in
private theorem swap_eq_conj_adj {α : Type*} [DecidableEq α] {a b c : α}
    (hca : c ≠ a) (hba : b ≠ a) (hbc : b ≠ c) :
    swap a b = swap c b * (swap a c * swap c b) := by
  ext x; simp only [Perm.coe_mul, Function.comp_apply]
  rcases eq_or_ne x a with rfl | hxa
  · rw [swap_apply_left, swap_apply_of_ne_of_ne hca.symm hba.symm, swap_apply_left, swap_apply_left]
  · rcases eq_or_ne x b with rfl | hxb
    · rw [swap_apply_right, swap_apply_right, swap_apply_right,
        swap_apply_of_ne_of_ne hca.symm hba.symm]
    · rcases eq_or_ne x c with rfl | hxc
      · rw [swap_apply_of_ne_of_ne hca hbc.symm, swap_apply_left, swap_apply_of_ne_of_ne hba hbc,
          swap_apply_right]
      · rw [swap_apply_of_ne_of_ne hxa hxb, swap_apply_of_ne_of_ne hxc hxb,
          swap_apply_of_ne_of_ne hxa hxc, swap_apply_of_ne_of_ne hxc hxb]

/-- **Unitary diagonal reordering of upper-triangular matrices.** Any upper-triangular matrix `M`
over `ℝ` or `ℂ` is unitarily similar to an upper-triangular matrix with diagonal `M (π i) (π i)`. -/
theorem exists_unitary_conj_isUpperTriangular_diag_comp {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {M : Matrix (Fin n) (Fin n) 𝕜} (hM : M.BlockTriangular id) (π : Equiv.Perm (Fin n)) :
    ∃ U : unitaryGroup (Fin n) 𝕜,
      ((U : Matrix (Fin n) (Fin n) 𝕜)ᴴ * M * U).BlockTriangular id ∧
      ∀ i, ((U : Matrix (Fin n) (Fin n) 𝕜)ᴴ * M * U) i i = M (π i) (π i) := by
  let P (σ : Equiv.Perm (Fin n)) : Prop :=
    ∀ N : Matrix (Fin n) (Fin n) 𝕜, N.BlockTriangular id →
      ∃ U : unitaryGroup (Fin n) 𝕜, ((U : Matrix (Fin n) (Fin n) 𝕜)ᴴ * N * U).BlockTriangular id ∧
        ∀ i, ((U : Matrix (Fin n) (Fin n) 𝕜)ᴴ * N * U) i i = N (σ i) (σ i)
  have hmul {σ₁ σ₂} (h₁ : P σ₁) (h₂ : P σ₂) : P (σ₁ * σ₂) := fun N hN ↦ by
    obtain ⟨U₁, ht₁, hd₁⟩ := h₁ N hN; obtain ⟨U₂, ht₂, hd₂⟩ := h₂ (U₁.valᴴ * N * U₁.val) ht₁
    refine ⟨U₁ * U₂, by simpa only [Submonoid.coe_mul, conjTranspose_mul, Matrix.mul_assoc] using
      ht₂, fun i ↦ by simpa only [Submonoid.coe_mul, conjTranspose_mul, Matrix.mul_assoc,
      Equiv.Perm.mul_apply] using (hd₂ i).trans (hd₁ (σ₂ i))⟩
  have hswap_d : ∀ d (a b : Fin n), b.val = a.val + d → P (Equiv.swap a b) := fun d ↦ by
    induction d with
    | zero => exact fun a b hab N hN ↦ (Fin.ext (by omega) : a = b) ▸
        ⟨1, by simpa using hN, fun _ ↦ by simp⟩
    | succ k ih =>
      cases k with
      | zero => exact fun _ _ hab _ hN ↦ exists_unitary_conj_isUpperTriangular_adjSwap hN hab
      | succ k' =>
        intro a b hab; let c : Fin n := ⟨b.val - 1, by omega⟩
        have hcb : b.val = c.val + 1 := by simp only [c]; omega
        rw [swap_eq_conj_adj (Fin.ne_of_gt (show a < c by rw [Fin.lt_def]; simp only [c]; omega))
          (Fin.ne_of_gt (show a < b by rw [Fin.lt_def]; omega))
          (Fin.ne_of_gt (show c < b by rw [Fin.lt_def]; simp only [c]; omega))]
        exact hmul (fun _ hN ↦ exists_unitary_conj_isUpperTriangular_adjSwap hN hcb)
          (hmul (ih a c (by simp only [c]; omega))
            (fun _ hN ↦ exists_unitary_conj_isUpperTriangular_adjSwap hN hcb))
  refine (?_ : P π) M hM
  induction π using Equiv.Perm.swap_induction_on with
  | one => exact fun _ hN ↦ ⟨1, by simpa [Submonoid.coe_one] using hN, fun _ ↦ by simp⟩
  | swap_mul _ x y _ ih =>
    refine hmul ?_ ih; rcases le_total x.val y.val with _ | _
    · exact hswap_d (y.val - x.val) x y (by omega)
    · rw [Equiv.swap_comm]; exact hswap_d (x.val - y.val) y x (by omega)

private theorem card_filter_val_lt (n k : ℕ) :
    (Finset.univ.filter fun i : Fin n ↦ i.val < k).card = min k n := by
  rw [← Finset.card_map Fin.valEmbedding, show (Finset.univ.filter fun i : Fin n ↦ i.val < k).map
      Fin.valEmbedding = Finset.range (min k n) by
    ext x; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Finset.mem_range, lt_min_iff]
    exact ⟨fun ⟨a, ha, hax⟩ ↦ ⟨hax ▸ ha, hax ▸ a.isLt⟩, fun ⟨hxk, hxn⟩ ↦ ⟨⟨x, hxn⟩, hxk, rfl⟩⟩,
    Finset.card_range]

private theorem filter_card_map_lt {n m : ℕ} (hm : m = n) (π : Equiv.Perm (Fin n)) (k : ℕ) :
    (Finset.univ.filter fun j : Fin m ↦
        j.val < ((Finset.univ.filter fun i : Fin n ↦ i.val < k).map π.toEmbedding).card) =
      Finset.univ.filter fun j : Fin m ↦ j.val < k := by
  ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.card_map,
    card_filter_val_lt, lt_min_iff]; exact ⟨fun h ↦ h.left, fun h ↦ ⟨h, hm ▸ j.isLt⟩⟩

/-- **Horn's converse of Weyl's theorem (unordered diagonal form).** -/
theorem exists_upperTriangular_singularValues_eq_of_forall_prod_le {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {σ : Fin n → ℝ} {μ : Fin n → 𝕜} (hσ : Antitone σ) (hσ0 : 0 ≤ σ)
    (hle : ∀ s : Finset (Fin n), ∏ i ∈ s, ‖μ i‖ ≤ ∏ j : Fin n with j.val < s.card, σ j)
    (heq : ∏ i, ‖μ i‖ = ∏ i, σ i) :
    ∃ M : Matrix (Fin n) (Fin n) 𝕜, M.BlockTriangular id ∧ (∀ i, M i i = μ i) ∧
      ∀ i : Fin n, (Matrix.toEuclideanLin M).singularValues i = σ i := by
  let π := Tuple.sortDesc fun i ↦ ‖μ i‖
  have hle' (k : ℕ) :
      ∏ i : Fin n with i.val < k, ‖(μ ∘ π) i‖ ≤ ∏ i : Fin n with i.val < k, σ i := by
    let s := (Finset.univ.filter fun i : Fin n ↦ i.val < k).map π.toEmbedding
    rw [show ∏ i : Fin n with i.val < k, ‖(μ ∘ π) i‖ = ∏ i ∈ s, ‖μ i‖ by simp [s, Finset.prod_map],
      ← filter_card_map_lt rfl π k]; exact hle s
  have heq' : ∏ i, ‖(μ ∘ π) i‖ = ∏ i, σ i := by
    change ∏ i, ‖μ (π i)‖ = ∏ i, σ i; rw [Equiv.prod_comp π fun i ↦ ‖μ i‖, heq]
  obtain ⟨M₀, htri₀, hdiag₀, hsing₀⟩ := exists_upperTriangular_singularValues_eq hσ hσ0
    (Tuple.antitone_sortDesc fun i ↦ ‖μ i‖) hle' heq'
  obtain ⟨U, htri, hdiag⟩ := exists_unitary_conj_isUpperTriangular_diag_comp htri₀ π⁻¹
  refine ⟨U.valᴴ * M₀ * U.val, htri, fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [hdiag i, hdiag₀]; exact congrArg μ (Equiv.apply_symm_apply π i)
  · rw [singularValues_toEuclideanLin_mul_unitary, ← star_eq_conjTranspose,
      show (star U.val : Matrix (Fin n) (Fin n) 𝕜) = ((star U : unitaryGroup (Fin n) 𝕜) :
        Matrix (Fin n) (Fin n) 𝕜) from rfl, singularValues_toEuclideanLin_unitary_mul M₀ (star U),
      hsing₀ i]

/-! ### Mirsky's lemma -/

private theorem isLowerSet_filter_lt {n : ℕ} (k : ℕ) :
    IsLowerSet ((Finset.univ.filter fun j : Fin n ↦ j.val < k : Finset (Fin n)) : Set (Fin n)) :=
  fun _ _ hab ha ↦ Finset.mem_coe.mpr (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, lt_of_le_of_lt hab (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).right⟩)

private theorem principalMinor_conjTranspose_mul_self_of_isUpperTriangular {𝕜 : Type*} [RCLike 𝕜]
    {n : ℕ} {R : Matrix (Fin n) (Fin n) 𝕜} (hR : R.IsUpperTriangular) {r : Fin n → ℝ}
    (hdiag : ∀ i, R i i = (r i : 𝕜)) {s : Finset (Fin n)} (hs : IsLowerSet (s : Set (Fin n))) :
    (Rᴴ * R).principalMinor s = ((∏ i ∈ s, r i ^ 2 : ℝ) : 𝕜) := by
  have hRH : Rᴴ.IsLowerTriangular := fun _ _ hij ↦ by
    rw [conjTranspose_apply, hR (OrderDual.toDual_lt_toDual.mp hij), star_zero]
  rw [principalMinor_def, hRH.submatrix_mul R Subtype.val_injective (by simpa using hs) Subtype.val,
    det_mul, ← principalMinor_def, ← principalMinor_def,
    hRH.principalMinor_eq_prod_diag OrderDual.toDual.injective,
    hR.principalMinor_eq_prod_diag Function.injective_id, ← Finset.prod_mul_distrib,
    RCLike.ofReal_prod]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [conjTranspose_apply, hdiag i, RCLike.star_def, RCLike.conj_ofReal, RCLike.ofReal_pow, sq]

private theorem leadingPrincipalMinor_ratio_of_cholesky {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {R : Matrix (Fin n) (Fin n) 𝕜} (hR : R.IsUpperTriangular) {r : Fin n → ℝ}
    (hr : ∀ i, 0 < r i) (hdiag : ∀ i, R i i = (r i : 𝕜)) (i : Fin n) :
    RCLike.re ((Rᴴ * R).principalMinor (Finset.Iic i)) /
      RCLike.re ((Rᴴ * R).principalMinor (Finset.Iio i)) = r i ^ 2 := by
  rw [principalMinor_conjTranspose_mul_self_of_isUpperTriangular hR hdiag
      (by rw [Finset.coe_Iic]; exact IsLowerSet.Iic i),
    principalMinor_conjTranspose_mul_self_of_isUpperTriangular hR hdiag
      (by rw [Finset.coe_Iio]; exact IsLowerSet.Iio i),
    RCLike.ofReal_re, RCLike.ofReal_re, show Finset.Iic i = insert i (Finset.Iio i) by
      ext j; simp [le_iff_eq_or_lt], Finset.prod_insert (by simp),
    mul_div_cancel_right₀ _ (Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero 2 (hr j).ne')]

private theorem cholesky_diag_ratio {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.PosDef) :
    ∃ (R : Matrix (Fin n) (Fin n) 𝕜) (r : Fin n → ℝ), R.IsUpperTriangular ∧ (∀ i, 0 < r i) ∧
      (∀ i, R i i = (r i : 𝕜)) ∧ Rᴴ * R = A ∧
      ∀ i, RCLike.re (A.principalMinor (Finset.Iic i)) /
        RCLike.re (A.principalMinor (Finset.Iio i)) = r i ^ 2 := by
  obtain ⟨R, hRtri, hRpos, hgram⟩ := hA.exists_isUpperTriangular_conjTranspose_mul_self_eq
  have hdiag (j : Fin n) : R j j = (RCLike.re (R j j) : 𝕜) := by
    obtain ⟨x, -, hx⟩ := RCLike.pos_iff_exists_ofReal.mp (hRpos j); simp [← hx]
  exact ⟨R, fun j ↦ RCLike.re (R j j), hRtri, fun j ↦ (RCLike.pos_iff.mp (hRpos j)).left, hdiag,
    hgram, fun j ↦ hgram ▸ leadingPrincipalMinor_ratio_of_cholesky hRtri
      (fun k ↦ (RCLike.pos_iff.mp (hRpos k)).left) hdiag j⟩

private theorem exists_perm_image_lt_card {n : ℕ} (s : Finset (Fin n)) :
    ∃ π : Equiv.Perm (Fin n),
      (Finset.univ.filter fun j : Fin n ↦ j.val < s.card).map π.toEmbedding = s := by
  let t : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ j.val < s.card
  have ht : t.card = s.card := by
    rw [card_filter_val_lt, min_eq_left (s.card_le_univ.trans_eq (Fintype.card_fin n))]
  let e₁ : {x // x ∈ t} ≃ {x // x ∈ s} := Fintype.equivOfCardEq (by simp [ht])
  let e₂ : {x // x ∉ t} ≃ {x // x ∉ s} :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_subtype_compl, Fintype.card_coe, ht])
  let π := (Equiv.sumCompl (· ∈ t)).symm.trans ((e₁.sumCongr e₂).trans (Equiv.sumCompl (· ∈ s)))
  refine ⟨π, ?_⟩; ext y; simp only [Finset.mem_map, Equiv.toEmbedding_apply]; refine ⟨?_, ?_⟩
  · rintro ⟨x, hx, rfl⟩; simp [π, Equiv.sumCompl_symm_apply_of_pos (show x ∈ t from hx),
      (e₁ ⟨x, hx⟩).property]
  · intro hy; exact ⟨(e₁.symm ⟨y, hy⟩).val, (e₁.symm ⟨y, hy⟩).property, by
      simp [π, Equiv.sumCompl_symm_apply_of_pos (e₁.symm ⟨y, hy⟩).property]⟩

private theorem posDef_re_principalMinor_le_prod_eigenvalues₀ {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {B : Matrix (Fin n) (Fin n) 𝕜} (hB : B.PosDef) (t : Finset (Fin n)) :
    RCLike.re (B.principalMinor t) ≤
      ∏ j : Fin (Fintype.card (Fin n)) with j.val < t.card, hB.isHermitian.eigenvalues₀ j := by
  let f : t ↪ Fin n := Function.Embedding.subtype _
  have hsub := hB.submatrix (Subtype.val_injective (p := (· ∈ t)))
  have hle : Fintype.card t ≤ Fintype.card (Fin n) := Fintype.card_le_of_embedding f
  rw [principalMinor_def, hsub.isHermitian.det_eq_prod_eigenvalues₀, ← RCLike.ofReal_prod,
    RCLike.ofReal_re]
  refine (Finset.prod_le_prod₀ (fun k _ ↦ (hsub.isHermitian.posDef_iff_eigenvalues₀_pos.mp
    hsub k).le) fun k _ ↦ hB.isHermitian.eigenvalues₀_submatrix_le f k).trans_eq ?_
  exact Finset.prod_bij (fun k _ ↦ Fin.castLE hle k) (fun k _ ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by rw [Fin.val_castLE, ← Fintype.card_coe]; exact k.isLt⟩)
    (fun _ _ _ _ h ↦ Fin.castLE_injective hle h) (fun j hj ↦ ⟨⟨j.val, by
      rw [Fintype.card_coe]; exact (Finset.mem_filter.mp hj).right⟩, Finset.mem_univ _,
      Fin.ext rfl⟩) (fun _ _ ↦ rfl)

/-- Every consecutive leading principal minor ratio of a positive-definite matrix is positive. -/
theorem PosDef.leadingPrincipalMinor_ratio_pos {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.PosDef) (i : Fin n) :
    0 < RCLike.re (A.principalMinor (Finset.Iic i)) /
      RCLike.re (A.principalMinor (Finset.Iio i)) := by
  obtain ⟨_, r, -, hr, -, -, h⟩ := cholesky_diag_ratio hA; exact h i ▸ sq_pos_of_pos (hr i)

/-- **Mirsky's lemma (forward direction, subset form).** Any `k`-subset product of consecutive
leading principal minor ratios of a positive-definite `A` is at most the top `k` eigenvalues. -/
theorem PosDef.prod_leadingPrincipalMinor_ratio_le {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.PosDef) (s : Finset (Fin n)) :
    ∏ i ∈ s, (RCLike.re (A.principalMinor (Finset.Iic i)) /
        RCLike.re (A.principalMinor (Finset.Iio i))) ≤
      ∏ j : Fin (Fintype.card (Fin n)) with j.val < s.card, hA.isHermitian.eigenvalues₀ j := by
  obtain ⟨R, r, hRtri, -, hdiag, hgram, hratio⟩ := cholesky_diag_ratio hA
  simp_rw [hratio]; obtain ⟨π, hπ⟩ := exists_perm_image_lt_card s
  obtain ⟨U, hR'tri, hR'diag⟩ := exists_unitary_conj_isUpperTriangular_diag_comp hRtri π
  let B : Matrix (Fin n) (Fin n) 𝕜 := U.valᴴ * A * U.val
  have hU := mem_unitary_iff_conjTranspose.mp U.property
  have hBgram : (U.valᴴ * R * U.val)ᴴ * (U.valᴴ * R * U.val) = B := by
    simp only [B, ← hgram, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U.val, hU.right, Matrix.one_mul]
  have hBpos : B.PosDef := hA.conjTranspose_mul_mul_same fun _ _ hxy ↦ by
    have := congrArg (U.valᴴ *ᵥ ·) hxy; simpa [Matrix.mulVec_mulVec, hU.left] using this
  have hBeig : hBpos.isHermitian.eigenvalues₀ = hA.isHermitian.eigenvalues₀ := by
    have hBeq : B = (star U).val * A * star (star U).val := by simp [B, star_eq_conjTranspose]
    exact (IsHermitian.eigenvalues₀_congr hBeq hBpos.isHermitian (hBeq ▸ hBpos.isHermitian)).trans
      (hA.isHermitian.eigenvalues₀_mul_mul_star (star U).property (hBeq ▸ hBpos.isHermitian))
  let t : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ j.val < s.card
  have ht : t.card = s.card := by
    rw [card_filter_val_lt, min_eq_left (s.card_le_univ.trans_eq (Fintype.card_fin n))]
  rw [show ∏ i ∈ s, r i ^ 2 = RCLike.re (B.principalMinor t) by
      rw [← hBgram, principalMinor_conjTranspose_mul_self_of_isUpperTriangular hR'tri
        (fun j ↦ (hR'diag j).trans (hdiag (π j))) (isLowerSet_filter_lt s.card), RCLike.ofReal_re]
      conv_lhs => rw [← hπ]
      rw [Finset.prod_map]; rfl,
    ← hBeig, ← ht]; exact posDef_re_principalMinor_le_prod_eigenvalues₀ hBpos t

/-- **Mirsky's lemma (forward direction, full-product equality).** -/
theorem PosDef.prod_leadingPrincipalMinor_ratio_eq {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.PosDef) :
    ∏ i : Fin n, (RCLike.re (A.principalMinor (Finset.Iic i)) /
        RCLike.re (A.principalMinor (Finset.Iio i))) =
      ∏ j : Fin (Fintype.card (Fin n)), hA.isHermitian.eigenvalues₀ j := by
  obtain ⟨_, _, hRtri, -, hdiag, hgram, hratio⟩ := cholesky_diag_ratio hA; simp_rw [hratio]
  have hdet := principalMinor_conjTranspose_mul_self_of_isUpperTriangular hRtri hdiag
    (s := Finset.univ) (fun _ _ _ _ ↦ by simp)
  rw [hgram, principalMinor_univ, hA.isHermitian.det_eq_prod_eigenvalues₀,
    ← RCLike.ofReal_prod] at hdet; exact (RCLike.ofReal_injective hdet).symm

/-- **Mirsky's lemma (forward direction, sorted prefix-product form).** -/
theorem PosDef.prod_sortDesc_leadingPrincipalMinor_ratio_le {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.PosDef) (k : ℕ) :
    let δ : Fin n → ℝ := fun i ↦
      RCLike.re (A.principalMinor (Finset.Iic i)) / RCLike.re (A.principalMinor (Finset.Iio i))
    ∏ i : Fin n with i.val < k, (δ ∘ Tuple.sortDesc δ) i ≤
      ∏ j : Fin (Fintype.card (Fin n)) with j.val < k, hA.isHermitian.eigenvalues₀ j := by
  intro δ; let π := Tuple.sortDesc δ
  let s := (Finset.univ.filter fun i : Fin n ↦ i.val < k).map π.toEmbedding
  rw [show ∏ i : Fin n with i.val < k, (δ ∘ π) i = ∏ i ∈ s, δ i by simp [s, Finset.prod_map],
    ← filter_card_map_lt (Fintype.card_fin n) π k]; exact hA.prod_leadingPrincipalMinor_ratio_le s

/-- **Mirsky's lemma (converse direction).** Positive decreasing `lam` and positive `δ`
log-majorized by `lam` are realized by a positive-definite matrix over `ℝ` or `ℂ`. -/
theorem exists_posDef_eigenvalues₀_eq_and_leadingPrincipalMinor_eq {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {lam δ : Fin n → ℝ} (hlam : Antitone lam) (hlam0 : ∀ i, 0 < lam i) (hδ0 : ∀ i, 0 < δ i)
    (hle : ∀ s : Finset (Fin n), ∏ i ∈ s, δ i ≤ ∏ j : Fin n with j.val < s.card, lam j)
    (heq : ∏ i, δ i = ∏ i, lam i) :
    ∃ (A : Matrix (Fin n) (Fin n) 𝕜) (hA : A.PosDef),
      (∀ i : Fin n, hA.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i) = lam i) ∧
      (∀ k : ℕ, A.principalMinor (Finset.univ.filter fun j : Fin n ↦ j.val < k) =
        ((∏ j : Fin n with j.val < k, δ j : ℝ) : 𝕜)) ∧
      (∀ i : Fin n, RCLike.re (A.principalMinor (Finset.Iic i)) /
        RCLike.re (A.principalMinor (Finset.Iio i)) = δ i) := by
  let r : Fin n → ℝ := fun i ↦ √(δ i); have hr (i : Fin n) : 0 < r i := Real.sqrt_pos.mpr (hδ0 i)
  have hnorm (i : Fin n) : ‖(r i : 𝕜)‖ = r i := RCLike.norm_of_nonneg (hr i).le
  obtain ⟨R, hRtri, hRdiag, hRsing⟩ :=
    exists_upperTriangular_singularValues_eq_of_forall_prod_le (μ := fun i ↦ (r i : 𝕜))
      (fun _ _ h ↦ Real.sqrt_le_sqrt (hlam h)) (fun _ ↦ Real.sqrt_nonneg _)
      (fun s ↦ by simp_rw [hnorm, r, ← Real.sqrt_prod _ (fun i _ ↦ (hδ0 i).le),
          ← Real.sqrt_prod _ (fun j _ ↦ (hlam0 j).le)]; exact Real.sqrt_le_sqrt (hle s))
      (by simp_rw [hnorm, r, ← Real.sqrt_prod _ (fun i _ ↦ (hδ0 i).le),
          ← Real.sqrt_prod _ (fun i _ ↦ (hlam0 i).le)]; exact congrArg Real.sqrt heq)
  have hRdet : IsUnit R.det := isUnit_iff_ne_zero.mpr <| by
    rw [hRtri.det_eq_prod_diag Function.injective_id]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ by rw [hRdiag i]; exact_mod_cast (hr i).ne'
  have hApos : (Rᴴ * R).PosDef := by
    have hRinj : Function.Injective R.mulVec := fun _ _ hxy ↦ by
      have := congrArg (R⁻¹ *ᵥ ·) hxy; simpa [mulVec_mulVec, nonsing_inv_mul R hRdet] using this
    simpa using PosDef.one.conjTranspose_mul_mul_same hRinj
  refine ⟨Rᴴ * R, hApos, fun i ↦ ?_, fun k ↦ ?_, fun i ↦ ?_⟩
  · rw [IsHermitian.eigenvalues₀_congr rfl hApos.isHermitian (isHermitian_conjTranspose_mul_self R),
      eigenvalues₀_conjTranspose_mul_self_eq_sq_singularValues R]
    simp only [Fin.val_cast, hRsing i, Real.sq_sqrt (hlam0 i).le]
  · rw [principalMinor_conjTranspose_mul_self_of_isUpperTriangular hRtri hRdiag
      (isLowerSet_filter_lt k)]
    exact congrArg RCLike.ofReal (Finset.prod_congr rfl fun j _ ↦ Real.sq_sqrt (hδ0 j).le)
  · rw [leadingPrincipalMinor_ratio_of_cholesky hRtri hr hRdiag i]; exact Real.sq_sqrt (hδ0 i).le

/-! ### Examples and sharpness checks -/

private theorem prod_filter_lt_fin2 {f g : Fin 2 → ℝ} (h0 : f 0 ≤ g 0)
    (h01 : f 0 * f 1 ≤ g 0 * g 1) : ∀ k : ℕ,
    ∏ i : Fin 2 with i.val < k, f i ≤ ∏ i : Fin 2 with i.val < k, g i
  | 0 => by simp
  | 1 => by
    rw [show (Finset.univ.filter fun i : Fin 2 ↦ i.val < 1) = {0} by ext i; fin_cases i <;> simp]
    simpa using h0
  | k + 2 => by
    rw [show (Finset.univ.filter fun i : Fin 2 ↦ i.val < k + 2) = Finset.univ by
      ext i; fin_cases i <;> simp, Fin.prod_univ_two, Fin.prod_univ_two]; exact h01

/-- Realization of `μ = (2, 1/2)` and `σ = (3, 1/3)` over `ℂ`. -/
example : ∃ M : Matrix (Fin 2) (Fin 2) ℂ, M.BlockTriangular id ∧
    (∀ i, M i i = ![(2 : ℂ), 1 / 2] i) ∧
    ∀ i : Fin 2, (Matrix.toEuclideanLin M).singularValues i = ![(3 : ℝ), 1 / 3] i :=
  exists_upperTriangular_singularValues_eq (σ := ![(3 : ℝ), 1 / 3]) (μ := ![(2 : ℂ), 1 / 2])
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all; norm_num)
    (fun i ↦ by fin_cases i <;> norm_num)
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all; norm_num)
    (prod_filter_lt_fin2 (by norm_num) (by norm_num)) (by simp [Fin.prod_univ_two])

/-- Realization with zero eigenvalues: `μ = (0, 0)` and `σ = (1, 0)`. -/
example : ∃ M : Matrix (Fin 2) (Fin 2) ℂ, M.BlockTriangular id ∧
    (∀ i, M i i = ![(0 : ℂ), 0] i) ∧
    ∀ i : Fin 2, (Matrix.toEuclideanLin M).singularValues i = ![(1 : ℝ), 0] i :=
  exists_upperTriangular_singularValues_eq (σ := ![(1 : ℝ), 0]) (μ := ![(0 : ℂ), 0])
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all)
    (fun i ↦ by fin_cases i <;> norm_num)
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all)
    (prod_filter_lt_fin2 (by norm_num) (by norm_num)) (by simp [Fin.prod_univ_two])

open scoped Matrix.Norms.Frobenius in
/-- Sharpness of `hμ`: `σ = (2, 2)`, `μ = (1, 4)` fail since `17 ≤ ‖M‖_F² = 8` is impossible. -/
example : ¬ ∃ M : Matrix (Fin 2) (Fin 2) ℂ, M.BlockTriangular id ∧
    (∀ i, M i i = ![(1 : ℂ), 4] i) ∧
    ∀ i : Fin 2, (Matrix.toEuclideanLin M).singularValues i = ![(2 : ℝ), 2] i := by
  rintro ⟨M, -, hdiag, hsing⟩; have hfrob := Matrix.frobenius_norm_sq_eq_sum_sq_singularValues M
  rw [Fintype.card_fin, min_self, Finset.sum_range_succ, Finset.sum_range_one,
    show (Matrix.toEuclideanLin M).singularValues 0 = 2 from hsing 0,
    show (Matrix.toEuclideanLin M).singularValues 1 = 2 from hsing 1] at hfrob
  have hnn : 0 ≤ ∑ i : Fin 2, ∑ j : Fin 2, ‖M i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  rw [show ‖M‖ ^ 2 = ∑ i : Fin 2, ∑ j : Fin 2, ‖M i j‖ ^ 2 by
      rw [Matrix.frobenius_norm_def, ← Real.rpow_natCast, ← Real.rpow_mul hnn]; norm_num,
    Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, hdiag 0, hdiag 1] at hfrob
  norm_num at hfrob; nlinarith [sq_nonneg ‖M 0 1‖, sq_nonneg ‖M 1 0‖]

/-- Sharpness of `heq`: `σ = (2, 1)`, `μ = (1, 1)` fail since `‖det M‖ = 1 ≠ 2`. -/
example : ¬ ∃ M : Matrix (Fin 2) (Fin 2) ℂ, M.BlockTriangular id ∧
    (∀ i, M i i = ![(1 : ℂ), 1] i) ∧
    ∀ i : Fin 2, (Matrix.toEuclideanLin M).singularValues i = ![(2 : ℝ), 1] i := by
  rintro ⟨M, htri, hdiag, hsing⟩; have hdet := Matrix.norm_det_eq_prod_singularValues M
  rw [htri.det_eq_prod_diag Function.injective_id, Fin.prod_univ_two, hdiag 0, hdiag 1,
    show (∏ i : Fin (Fintype.card (Fin 2)), (Matrix.toEuclideanLin M).singularValues i) = 2 by
      rw [show Fintype.card (Fin 2) = 2 from Fintype.card_fin 2, Fin.prod_univ_two, Fin.val_zero,
        Fin.val_one, show (Matrix.toEuclideanLin M).singularValues 0 = 2 from hsing 0,
        show (Matrix.toEuclideanLin M).singularValues 1 = 1 from hsing 1]; norm_num] at hdet
  norm_num at hdet

end Matrix
