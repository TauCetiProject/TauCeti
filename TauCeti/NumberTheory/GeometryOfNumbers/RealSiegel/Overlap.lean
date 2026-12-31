/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Integer
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.NumberTheory.GeometryOfNumbers.RealSiegel.Domain
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Topology
import Mathlib.Analysis.CStarAlgebra.Matrix
import TauCeti.Algebra.Order.BigOperators.Group.Finset
import TauCeti.Algebra.Order.Ring.MulGrowth
import TauCeti.Data.Rat.BoundedDen
import TauCeti.Data.Rat.Cast.Order
import TauCeti.LinearAlgebra.Matrix.AbsoluteValue
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.LinearAlgebra.Matrix.Integer
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Denominator

/-!
# Overlaps of Siegel domains in `GLₙ(ℝ)`

Let `Σ = Σₙ(u, t)` be a standard Siegel domain in `GLₙ(ℝ)`, with `t > 0`. Its translates by `GLₙ(ℤ)`
cover `GLₙ(ℝ)` as soon as `u` is large and `t` is small. This file proves the complementary
**Siegel property**: `Σ` meets only finitely many of these translates. More generally there are only
finitely many `γ` in `GLₙ(ℚ)` for which the denominators of `γ` and `γ⁻¹` are at most `d` and
`γ c₁ Σ` meets `c₂ Σ`, where `c₁` and `c₂` are fixed rational matrices. Together the two statements
say that `Σ` is a fundamental set for `GLₙ(ℤ)`; the form with denominators and translates is the one
needed for arithmetic subgroups of other reductive groups embedded in `GLₙ`. The condition on the
denominators holds when `γ` lies in a fixed compact set of `GLₙ(𝔸_f)`, where `𝔸_f` is the ring of
finite adeles of `ℚ`; this is the form used for sets in `GLₙ(𝔸)`.

The finiteness comes from a bound over `ℝ` which does not mention integers. If the nonzero entries
of `γ⁻¹` are at least `δ > 0` in absolute value and `γ Σ` meets `Σ`, then the entries of `γ` are
bounded in terms of `n`, `u`, `t` and `δ`. To see this, write a common point as
`γ (v a k) = w b l`, with `v`, `w` upper unitriangular, `a`, `b` positive diagonal and `k`, `l`
orthogonal. Then `γ = w (b qᵀ a⁻¹) v⁻¹` with `q = k lᵀ` orthogonal, so it suffices to bound the
entries `bᵢ qⱼᵢ / aⱼ` of the middle factor. There are two cases.

* Some entry of `γ⁻¹` in a row `k ≥ j` and a column `l ≤ i` is nonzero, hence at least `δ` in
  absolute value. As `γ⁻¹ = v a q b⁻¹ w⁻¹`, this entry only involves `aₘ` for `m ≥ k` and `bₘ⁻¹`
  for `m ≤ l`. The entries of `a` and `b` do not increase by more than a constant factor, so these
  are at most constant multiples of `aⱼ` and `bᵢ⁻¹`, and `δ` is at most a constant times `aⱼ / bᵢ`.
* All these entries of `γ⁻¹` vanish. Then so do the corresponding entries of `a q`, and `qⱼᵢ = 0`.

## Main declarations

* `TauCeti.RealSiegel.exists_abs_apply_le_of_smul_standardDomain_inter_nonempty`: the bound over
  `ℝ`.
* `TauCeti.RealSiegel.finite_setOf_smul_standardDomain_inter_smul_nonempty`: finiteness of overlaps
  for rational matrices with bounded denominators and two rational translates.
* `TauCeti.RealSiegel.finite_setOf_smul_standardDomain_inter_nonempty`: the same for one domain.
* `TauCeti.RealSiegel.finite_setOf_mem_and_smul_standardDomain_inter_smul_nonempty`: finiteness of
  overlaps for the rational matrices in a compact set of `GLₙ(𝔸_f)`.
* `TauCeti.RealSiegel.finite_setOf_int_smul_standardDomain_inter_nonempty`: the Siegel property for
  `GLₙ(ℤ)`.

## References

* A. Borel, *Some finiteness properties of adele groups over number fields*, Publ. Math. IHÉS 16
  (1963), Section 3 (the finiteness statement; the proof here is different).
-/

public section

open IsDedekindDomain Matrix
open scoped Pointwise

namespace TauCeti.RealSiegel

variable {n : ℕ}

/-- One bound `B` controls the unipotent and diagonal coordinates of all points of `Σₙ(u, t)`: the
entries of `v` and of `v⁻¹` are at most `B`, and `aⱼ ≤ B aᵢ` for `i ≤ j`. -/
private theorem exists_bound (n : ℕ) (u : ℝ) {t : ℝ} (ht : 0 < t) :
    ∃ B : ℝ, 0 ≤ B ∧
      (∀ v : Matrix (Fin n) (Fin n) ℝ, v.IsUpperUnitriangular → (∀ i j, i < j → |v i j| ≤ u) →
        (∀ i j, |v i j| ≤ B) ∧ ∀ i j, |v⁻¹ i j| ≤ B) ∧
      ∀ a : Fin n → ℝ, (∀ i, 0 < a i) → (∀ i j, i ⋖ j → t ≤ a i / a j) →
        ∀ i j, i ≤ j → a j ≤ B * a i := by
  set s : ℝ := max t⁻¹ 1
  have hs : 1 ≤ s := le_max_right _ _
  set r : ℝ := max u 1
  have hr : 0 ≤ r := zero_le_one.trans (le_max_right _ _)
  refine ⟨max (max r (n.factorial * max r 1 ^ n)) (s ^ n),
    hr.trans ((le_max_left _ _).trans (le_max_left _ _)), fun v hv hvu ↦ ?_,
    fun a ha hat i j hij ↦ ?_⟩
  · have hvr (i j : Fin n) : |v i j| ≤ r := by
      obtain hij | rfl | hij := lt_trichotomy i j
      · exact (hvu i j hij).trans (le_max_left _ _)
      · simp [hv.apply_diag, r]
      · simpa [hv.isUpperTriangular hij] using hr
    refine ⟨fun i j ↦ (hvr i j).trans ((le_max_left _ _).trans (le_max_left _ _)), fun i j ↦ ?_⟩
    refine le_trans ?_ ((le_max_right _ _).trans (le_max_left _ _))
    rw [inv_def, hv.det_eq_one, Ring.inverse_one, one_smul]
    simpa only [Fintype.card_fin] using abs_adjugate_apply_le hvr i j
  · -- The inverses `aᵢ⁻¹` drop by at most a factor `s` from one index to the next.
    have hstep (i j : Fin n) (hij : i ⋖ j) : (a i)⁻¹ ≤ s * (a j)⁻¹ :=
      calc (a i)⁻¹ ≤ (t * a j)⁻¹ :=
            inv_anti₀ (mul_pos ht (ha j)) ((le_div_iff₀ (ha j)).1 (hat i j hij))
        _ = t⁻¹ * (a j)⁻¹ := mul_inv _ _
        _ ≤ s * (a j)⁻¹ :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (inv_nonneg.2 (ha j).le)
    have h := le_pow_sub_mul_of_forall_covBy (zero_le_one.trans hs) hstep hij
    rw [← div_eq_mul_inv, le_div_iff₀ (ha j), inv_mul_le_iff₀ (ha i), mul_comm] at h
    exact h.trans <| mul_le_mul_of_nonneg_right
      ((pow_le_pow_right₀ hs (by omega)).trans (le_max_right _ _)) (ha i).le

section Core

variable {B δ : ℝ} {M v w q : Matrix (Fin n) (Fin n) ℝ} {a b : Fin n → ℝ}

/-- Row `k` of `v * diagonal a * q` is at most a constant times `aₖ`. -/
private theorem abs_mul_diagonal_mul_apply_le (hB : 0 ≤ B) (hv : v.IsUpperUnitriangular)
    (ha : ∀ i, 0 < a i) (hq : q ∈ orthogonalGroup (Fin n) ℝ) (hvB : ∀ i j, |v i j| ≤ B)
    (haB : ∀ i j, i ≤ j → a j ≤ B * a i) (k l : Fin n) :
    |(v * diagonal a * q) k l| ≤ n * (B * (B * a k)) := by
  rw [Matrix.mul_apply]
  refine (Finset.abs_sum_le_card_nsmul (B := B * (B * a k)) fun m _ ↦ ?_).trans_eq (by simp)
  rw [mul_diagonal, abs_mul, abs_mul, abs_of_pos (ha m)]
  obtain hmk | hkm := lt_or_ge m k
  · simpa [hv.isUpperTriangular hmk] using mul_nonneg hB (mul_nonneg hB (ha k).le)
  · exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (ha m).le)
      (entry_norm_bound_of_unitary hq m l)).trans
        (mul_le_mul (hvB k m) (haB k m hkm) (ha m).le hB)

/-- If `M * w * diagonal b = v * diagonal a * q`, then the entries of `M` in the rows from `j` on
and the columns up to `i` are at most a constant times `aⱼ / bᵢ`. -/
private theorem abs_apply_mul_le (hB : 0 ≤ B) (hv : v.IsUpperUnitriangular)
    (hw : w.IsUpperUnitriangular) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hq : q ∈ orthogonalGroup (Fin n) ℝ) (hvB : ∀ i j, |v i j| ≤ B) (hwB : ∀ i j, |w⁻¹ i j| ≤ B)
    (haB : ∀ i j, i ≤ j → a j ≤ B * a i) (hbB : ∀ i j, i ≤ j → b j ≤ B * b i)
    (h : M * w * diagonal b = v * diagonal a * q) {i j k l : Fin n} (hjk : j ≤ k) (hli : l ≤ i) :
    |M k l| * b i ≤ n ^ 2 * B ^ 5 * a j := by
  have hM : b i • M = v * diagonal a * q * (diagonal (fun m ↦ b i / b m) * w⁻¹) := by
    have hbb : diagonal b * diagonal (fun m ↦ b i / b m) = b i • 1 := by
      simp [diagonal_mul_diagonal, mul_div_cancel₀ _ (hb _).ne', smul_one_eq_diagonal]
    rw [← h, Matrix.mul_assoc _ (diagonal b), ← Matrix.mul_assoc (diagonal b), hbb,
      Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
      mul_nonsing_inv_cancel_right _ _ hw.isUnit_det]
  have hkl : |M k l| * b i = |(b i • M) k l| := by
    rw [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (hb i), mul_comm]
  rw [hkl, hM, Matrix.mul_apply]
  refine (Finset.abs_sum_le_card_nsmul (B := n * (B * (B * (B * a j))) * (B * B))
    fun m _ ↦ ?_).trans_eq (by simp; ring)
  have hrow : |(v * diagonal a * q) k m| ≤ n * (B * (B * (B * a j))) := by
    refine (abs_mul_diagonal_mul_apply_le hB hv ha hq hvB haB k m).trans ?_
    gcongr
    exact haB j k hjk
  rw [abs_mul, diagonal_mul]
  refine mul_le_mul hrow ?_ (abs_nonneg _) ((abs_nonneg _).trans hrow)
  obtain hlm | hml := lt_or_ge l m
  · simpa [hw.inv.isUpperTriangular hlm] using mul_nonneg hB hB
  · rw [abs_mul, abs_of_pos (div_pos (hb i) (hb m))]
    exact mul_le_mul ((div_le_iff₀ (hb m)).2 (hbB m i (hml.trans hli))) (hwB m l) (abs_nonneg _) hB

/-- If the entries of `M` in the rows from `j` on and the columns up to `i` vanish, and
`M * w * diagonal b = v * diagonal a * q`, then `q j i = 0`. -/
private theorem apply_eq_zero_of_forall_eq_zero (hv : v.IsUpperUnitriangular)
    (hw : w.IsUpperUnitriangular) {i j : Fin n} (haj : a j ≠ 0)
    (h : M * w * diagonal b = v * diagonal a * q) (hM : ∀ k, j ≤ k → ∀ l ≤ i, M k l = 0) :
    q j i = 0 := by
  have hzero (k : Fin n) (hk : j ≤ k) : (M * w * diagonal b) k i = 0 := by
    rw [mul_diagonal, Matrix.mul_apply, Finset.sum_eq_zero fun m _ ↦ ?_, zero_mul]
    obtain hmi | him := le_or_gt m i
    · rw [hM k hk m hmi, zero_mul]
    · rw [hw.isUpperTriangular him, mul_zero]
  have hq : diagonal a * q = v⁻¹ * (M * w * diagonal b) := by
    rw [h, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ hv.isUnit_det]
  have hji : (diagonal a * q) j i = 0 := by
    rw [hq, ← col_apply (v⁻¹ * _) i j, col_mul_eq_mulVec_col]
    refine hv.inv.isUpperTriangular.mulVec_apply_eq_zero fun k hk ↦ ?_
    rw [col_apply, hzero k hk]
  rw [diagonal_mul] at hji
  exact (mul_eq_zero.1 hji).resolve_left haj

/-- The main estimate: the entry `bᵢ qⱼᵢ / aⱼ` is bounded, because `δ bᵢ` is at most a constant
times `aⱼ` unless `qⱼᵢ = 0`. -/
private theorem abs_mul_apply_div_le (hδ : 0 < δ) (hB : 0 ≤ B) (hv : v.IsUpperUnitriangular)
    (hw : w.IsUpperUnitriangular) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hq : q ∈ orthogonalGroup (Fin n) ℝ) (hvB : ∀ i j, |v i j| ≤ B) (hwB : ∀ i j, |w⁻¹ i j| ≤ B)
    (haB : ∀ i j, i ≤ j → a j ≤ B * a i) (hbB : ∀ i j, i ≤ j → b j ≤ B * b i)
    (hM : ∀ i j, M i j ≠ 0 → δ ≤ |M i j|)
    (h : M * w * diagonal b = v * diagonal a * q) (i j : Fin n) :
    |b i * q j i / a j| ≤ n ^ 2 * B ^ 5 / δ := by
  by_cases H : ∃ k ≥ j, ∃ l ≤ i, M k l ≠ 0
  · obtain ⟨k, hjk, l, hli, hkl⟩ := H
    rw [abs_div, abs_mul, abs_of_pos (ha j), abs_of_pos (hb i), div_le_div_iff₀ (ha j) hδ]
    calc b i * |q j i| * δ ≤ b i * |M k l| :=
          mul_le_mul (mul_le_of_le_one_right (hb i).le (entry_norm_bound_of_unitary hq j i))
            (hM k l hkl) hδ.le (hb i).le
      _ = |M k l| * b i := mul_comm _ _
      _ ≤ _ := abs_apply_mul_le hB hv hw ha hb hq hvB hwB haB hbB h hjk hli
  · push Not at H
    rw [apply_eq_zero_of_forall_eq_zero hv hw (ha j).ne' h H, mul_zero, zero_div, abs_zero]
    positivity

/-- Solving `g (v a k) = w b l` for `g`, with `k` and `l` orthogonal. -/
private theorem eq_mul_mul_inv {g k l : Matrix (Fin n) (Fin n) ℝ} (hv : v.IsUpperUnitriangular)
    (ha : ∀ i, a i ≠ 0) (hk : k ∈ orthogonalGroup (Fin n) ℝ)
    (h : g * (v * diagonal a * k) = w * diagonal b * l) :
    g = w * (diagonal b * (k * lᵀ)ᵀ * diagonal a⁻¹) * v⁻¹ := by
  have hkt : k * kᵀ = 1 := (mem_orthogonalGroup_iff _ _).1 hk
  have hav : diagonal a * diagonal a⁻¹ = 1 := by
    simp [diagonal_mul_diagonal, mul_inv_cancel₀ (ha _)]
  calc g = g * (v * diagonal a * k) * kᵀ * diagonal a⁻¹ * v⁻¹ := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc k, hkt, Matrix.one_mul, ← Matrix.mul_assoc (diagonal a), hav,
          Matrix.one_mul, mul_nonsing_inv v hv.isUnit_det, Matrix.mul_one]
    _ = _ := by
        rw [h]
        simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]

end Core

/-- **Overlaps of Siegel domains bound the translating matrix.** For fixed `n`, `u`, `t > 0` and
`δ > 0` there is one bound `C` such that the entries of `γ` are at most `C` in absolute value
whenever `γ Σₙ(u, t)` meets `Σₙ(u, t)` and every nonzero entry of `γ⁻¹` is at least `δ` in absolute
value. -/
theorem exists_abs_apply_le_of_smul_standardDomain_inter_nonempty (n : ℕ) (u : ℝ) {t δ : ℝ}
    (ht : 0 < t) (hδ : 0 < δ) :
    ∃ C, ∀ γ : GL (Fin n) ℝ,
      (∀ i j, (γ⁻¹ : GL (Fin n) ℝ) i j ≠ 0 → δ ≤ |(γ⁻¹ : GL (Fin n) ℝ) i j|) →
        (γ • standardDomain n u t ∩ standardDomain n u t).Nonempty → ∀ i j, |γ i j| ≤ C := by
  obtain ⟨B, hB, hentry, hratio⟩ := exists_bound n u ht
  refine ⟨n * (n * (B * (n ^ 2 * B ^ 5 / δ)) * B), fun γ hγ ⟨y, hy, hy'⟩ ↦ ?_⟩
  obtain ⟨x, hx', rfl⟩ := Set.mem_smul_set.1 hy
  obtain ⟨v, a, k, hv, ha, hk, hvu, hat, hx⟩ := mem_standardDomain_iff.1 hx'
  obtain ⟨w, b, l, hw, hb, hl, hwu, hbt, hy⟩ := mem_standardDomain_iff.1 hy'
  rw [smul_eq_mul, Units.val_mul] at hy
  have hlt : l * lᵀ = 1 := (mem_orthogonalGroup_iff _ _).1 hl
  have hq : k * lᵀ ∈ orthogonalGroup (Fin n) ℝ := mul_mem hk (transpose_mem_unitaryGroup_iff.2 hl)
  have hM : (γ⁻¹ : GL (Fin n) ℝ) * w * diagonal b = v * diagonal a * (k * lᵀ) := by
    rw [← Matrix.mul_assoc, ← hx, ← Units.inv_mul_cancel_left γ (x : Matrix (Fin n) (Fin n) ℝ), hy]
    simp only [Matrix.mul_assoc, hlt, Matrix.mul_one]
  have hmid (i j : Fin n) :
      |(diagonal b * (k * lᵀ)ᵀ * diagonal a⁻¹) i j| ≤ n ^ 2 * B ^ 5 / δ := by
    rw [mul_diagonal, diagonal_mul, transpose_apply, Pi.inv_apply, ← div_eq_mul_inv]
    exact abs_mul_apply_div_le hδ hB hv hw ha hb hq (hentry v hv hvu).1 (hentry w hw hwu).2
      (hratio a ha hat) (hratio b hb hbt) hγ hM i j
  have hγ' : (γ : Matrix (Fin n) (Fin n) ℝ) =
      w * (diagonal b * (k * lᵀ)ᵀ * diagonal a⁻¹) * v⁻¹ :=
    eq_mul_mul_inv hv (fun i ↦ (ha i).ne') hk (hx ▸ hy)
  intro i j
  rw [congr_fun₂ hγ' i j]
  simpa only [Fintype.card_fin] using
    abs_mul_apply_le (abs_mul_apply_le (hentry w hw hwu).1 hmid) (hentry v hv hvu).2 i j

/-- **Finiteness of overlaps of a Siegel domain.** For `t > 0` there are only finitely many `γ` in
`GLₙ(ℚ)` such that the denominators of `γ` and of `γ⁻¹` are at most `d` and `γ Σₙ(u, t)` meets
`Σₙ(u, t)`. -/
theorem finite_setOf_smul_standardDomain_inter_nonempty (n d : ℕ) (u : ℝ) {t : ℝ} (ht : 0 < t) :
    {γ : GL (Fin n) ℚ | (γ : Matrix (Fin n) (Fin n) ℚ).den ≤ d ∧
      ((γ⁻¹ : GL (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℚ).den ≤ d ∧
        (GeneralLinearGroup.map (Rat.castHom ℝ) γ • standardDomain n u t ∩
          standardDomain n u t).Nonempty}.Finite := by
  obtain ⟨C, hC⟩ := exists_abs_apply_le_of_smul_standardDomain_inter_nonempty n u ht
    (δ := ((d : ℝ) + 1)⁻¹) (by positivity)
  refine .of_finite_image ((Metric.isBounded_closedBall (x := (0 : ℝ)) (r := C)
    |>.finite_setOf_matrix_den_le d).subset ?_) Units.val_injective.injOn
  rintro _ ⟨γ, ⟨hd, hd', hγ⟩, rfl⟩
  refine ⟨hd, fun i j ↦ ?_⟩
  rw [mem_closedBall_zero_iff, Real.norm_eq_abs, ← Rat.coe_castHom,
    ← GeneralLinearGroup.map_apply]
  refine hC _ (fun i j hij ↦ ?_) hγ i j
  rw [← map_inv, GeneralLinearGroup.map_apply, Rat.coe_castHom] at hij ⊢
  have hden : (((γ⁻¹ : GL (Fin n) ℚ) i j).den : ℝ) ≤ d + 1 := by
    exact_mod_cast ((den_apply_le _ i j).trans hd').trans d.le_succ
  exact (inv_anti₀ (mod_cast Rat.den_pos _) hden).trans
    (Rat.inv_den_le_abs (Rat.cast_ne_zero.1 hij))

/-- **Finiteness of overlaps of two rational translates of a Siegel domain.** For `t > 0` and fixed
`c₁` and `c₂` in `GLₙ(ℚ)` there are only finitely many `γ` in `GLₙ(ℚ)` such that the denominators of
`γ` and of `γ⁻¹` are at most `d` and `γ c₁ Σₙ(u, t)` meets `c₂ Σₙ(u, t)`. -/
theorem finite_setOf_smul_standardDomain_inter_smul_nonempty (d : ℕ) (c₁ c₂ : GL (Fin n) ℚ) (u : ℝ)
    {t : ℝ} (ht : 0 < t) :
    {γ : GL (Fin n) ℚ | (γ : Matrix (Fin n) (Fin n) ℚ).den ≤ d ∧
      ((γ⁻¹ : GL (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℚ).den ≤ d ∧
        (GeneralLinearGroup.map (Rat.castHom ℝ) (γ * c₁) • standardDomain n u t ∩
          GeneralLinearGroup.map (Rat.castHom ℝ) c₂ • standardDomain n u t).Nonempty}.Finite := by
  -- Replace `γ` by `c₂⁻¹ * γ * c₁`, whose denominators are still bounded.
  let D (c₁ c₂ : GL (Fin n) ℚ) : ℕ :=
    ((c₁⁻¹ : GL (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℚ).den * d *
      (c₂ : Matrix (Fin n) (Fin n) ℚ).den
  have hD {c₁ c₂ γ : GL (Fin n) ℚ} (hγ : (γ : Matrix (Fin n) (Fin n) ℚ).den ≤ d) :
      ((c₁⁻¹ * γ * c₂ : GL (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℚ).den ≤ D c₁ c₂ := by
    rw [Units.val_mul, Units.val_mul]
    refine (den_mul_le _ _).trans (Nat.mul_le_mul_right _ ((den_mul_le _ _).trans ?_))
    exact Nat.mul_le_mul_left _ hγ
  refine ((finite_setOf_smul_standardDomain_inter_nonempty n (max (D c₂ c₁) (D c₁ c₂)) u
    ht).preimage (f := fun γ ↦ c₂⁻¹ * γ * c₁) fun γ _ γ' _ h ↦ by simpa using h).subset ?_
  rintro γ ⟨hγ, hγ', hne⟩
  refine ⟨(hD hγ).trans (le_max_left _ _), ?_, ?_⟩
  · rw [show (c₂⁻¹ * γ * c₁)⁻¹ = c₁⁻¹ * γ⁻¹ * c₂ by group]
    exact (hD hγ').trans (le_max_right _ _)
  · beta_reduce
    rw [mul_assoc, map_mul, map_inv, mul_smul]
    rwa [← Set.smul_set_nonempty (a := GeneralLinearGroup.map (Rat.castHom ℝ) c₂),
      Set.smul_set_inter, smul_inv_smul]

/-- **Finiteness of overlaps for a compact finite part.** For `t > 0`, fixed `c₁` and `c₂` in
`GLₙ(ℚ)` and a compact set `C` in `GLₙ(𝔸_f)` there are only finitely many `γ` in `GLₙ(ℚ)` such that
`γ` lies in `C` and `γ c₁ Σₙ(u, t)` meets `c₂ Σₙ(u, t)`. -/
theorem finite_setOf_mem_and_smul_standardDomain_inter_smul_nonempty
    {C : Set (GL (Fin n) (FiniteAdeleRing ℤ ℚ))} (hC : IsCompact C) (c₁ c₂ : GL (Fin n) ℚ) (u : ℝ)
    {t : ℝ} (ht : 0 < t) :
    {γ : GL (Fin n) ℚ | GeneralLinearGroup.map (algebraMap ℚ (FiniteAdeleRing ℤ ℚ)) γ ∈ C ∧
      (GeneralLinearGroup.map (Rat.castHom ℝ) (γ * c₁) • standardDomain n u t ∩
        GeneralLinearGroup.map (Rat.castHom ℝ) c₂ • standardDomain n u t).Nonempty}.Finite := by
  obtain ⟨d, hd, h⟩ := FiniteAdeleRing.exists_forall_den_dvd_of_isCompact hC
  exact (finite_setOf_smul_standardDomain_inter_smul_nonempty d c₁ c₂ u ht).subset fun γ hγ ↦
    ⟨Nat.le_of_dvd (Nat.pos_of_ne_zero hd) (h γ hγ.1).1,
      Nat.le_of_dvd (Nat.pos_of_ne_zero hd) (h γ hγ.1).2, hγ.2⟩

/-- **The Siegel property for `GLₙ(ℤ)`**: for `t > 0`, the Siegel domain `Σₙ(u, t)` meets only
finitely many of its translates by `GLₙ(ℤ)`. -/
theorem finite_setOf_int_smul_standardDomain_inter_nonempty (n : ℕ) (u : ℝ) {t : ℝ} (ht : 0 < t) :
    {γ : GL (Fin n) ℤ | (GeneralLinearGroup.map (Int.castRingHom ℝ) γ • standardDomain n u t ∩
      standardDomain n u t).Nonempty}.Finite := by
  refine ((finite_setOf_smul_standardDomain_inter_nonempty n 1 u ht).preimage
    (GeneralLinearGroup.map_injective (Int.castRingHom ℚ).injective_int).injOn).subset ?_
  have hden (γ : GL (Fin n) ℤ) :
      (GeneralLinearGroup.map (Int.castRingHom ℚ) γ : Matrix (Fin n) (Fin n) ℚ).den ≤ 1 := by
    rw [GeneralLinearGroup.val_map_apply, Int.coe_castRingHom, den_map_intCast]
  intro γ hγ
  refine ⟨hden γ, ?_, ?_⟩
  · rw [← map_inv]
    exact hden γ⁻¹
  · rwa [← GeneralLinearGroup.map_comp_apply, ← GeneralLinearGroup.map_comp,
      RingHom.ext_int ((Rat.castHom ℝ).comp (Int.castRingHom ℚ)) (Int.castRingHom ℝ)]

end TauCeti.RealSiegel
