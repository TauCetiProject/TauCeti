/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.FieldTheory.IsRealClosed.Real
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.Algebra.BigOperators.Fin
import TauCeti.Algebra.Polynomial.Degree.IsMonicOfDegree
import TauCeti.Analysis.SpecialFunctions.Pow.Vandermonde
import TauCeti.FieldTheory.RealClosure.IVT
import TauCeti.LinearAlgebra.Lagrange
import TauCeti.LinearAlgebra.Matrix.Determinant.Cauchy
import TauCeti.Order.Fin.Interlacing
import TauCeti.Probability.Distributions.Dirichlet.Density

/-!
# The Dixon–Anderson integral

For nodes `a₀ < a₁ < ⋯ < aₙ` and exponents `sⱼ > 0`, the Dixon–Anderson integral is

`∫ |∏_{i<j} (xⱼ - xᵢ)| ∏ᵢ ∏ⱼ |xᵢ - aⱼ| ^ (sⱼ - 1) dx =
  ∏ⱼ Γ(sⱼ) / Γ(∑ⱼ sⱼ) ∏_{i<j} |aᵢ - aⱼ| ^ (sᵢ + sⱼ - 1)`,

over the configurations `a₀ < x₁ < a₁ < x₂ < ⋯ < xₙ < aₙ` that interlace the nodes. For `n = 1` it
is the Beta integral over an interval, and it is the inductive step of Anderson's proof of Selberg's
integral.

The proof substitutes `wⱼ`, the residue of `∏ᵢ (X - xᵢ) / ∏ⱼ (X - aⱼ)` at `aⱼ`. The residues are
positive because `x` interlaces the nodes, and they sum to `1`. Conversely, Lagrange interpolation
and the intermediate value theorem recover an interlacing `x` from positive residues of sum `1`. So
the residues at `a₁, …, aₙ` map the interlacing configurations bijectively onto the open simplex.
The Jacobian matrix is a Cauchy matrix up to a scaling of its rows, and the integral becomes
Dirichlet's integral, the normalization `TauCeti.Probability.lintegral_dirichletChartPDF_eq_one` of
the Dirichlet density.

## Main results

* `TauCeti.lintegral_dixonAnderson`, `TauCeti.integrableOn_dixonAnderson` and
  `TauCeti.integral_dixonAnderson`: the Dixon–Anderson integral.

## References

* A. L. Dixon, *Generalization of Legendre's formula `K E' - (K - E) K' = π / 2`*, Proc. London
  Math. Soc. (2) 3 (1905), 206–224.
* G. W. Anderson, *A short proof of Selberg's generalized beta formula*, Forum Math. 3 (1991),
  415–417.
* P. J. Forrester, S. O. Warnaar, *The importance of the Selberg integral*, Bull. Amer. Math. Soc.
  45 (2008), 489–534.
-/

public section

noncomputable section

open Finset MeasureTheory Matrix Polynomial Set
open scoped ENNReal

namespace TauCeti

variable {n : ℕ} {a : Fin (n + 1) → ℝ} {x : Fin n → ℝ}

/-- The box of the points `x` with `a₀ < x₁ < a₁ < ⋯ < xₙ < aₙ`. -/
private def interlacingBox (a : Fin (n + 1) → ℝ) : Set (Fin n → ℝ) :=
  Set.univ.pi fun i ↦ Ioo (a i.castSucc) (a i.succ)

/-- The residue of `∏ᵢ (X - xᵢ) / ∏ⱼ (X - aⱼ)` at the node `aⱼ`. -/
private def residue (a : Fin (n + 1) → ℝ) (x : Fin n → ℝ) (j : Fin (n + 1)) : ℝ :=
  ∏ i, (a j - x i) / (a j - a (j.succAbove i))

/-- An interlacing point strictly interlaces the nodes in the reversed order of `ℝ`, the convention
of `TauCeti.Order.Fin.Interlacing`. -/
private theorem interlacing_toDual (hx : x ∈ interlacingBox a) (i : Fin n) :
    OrderDual.toDual (a i.succ) < OrderDual.toDual (x i) ∧
      OrderDual.toDual (x i) < OrderDual.toDual (a i.castSucc) :=
  ⟨(hx i trivial).2, (hx i trivial).1⟩

private theorem strictMono_of_mem_interlacingBox (hx : x ∈ interlacingBox a) : StrictMono x :=
  strictAnti_toDual_comp_iff.1 (strictAnti_left_of_strictInterlacing (interlacing_toDual hx))

private theorem ne_of_mem_interlacingBox (hx : x ∈ interlacingBox a) (j : Fin (n + 1))
    (i : Fin n) : a j ≠ x i :=
  ne_of_strictInterlacing (interlacing_toDual hx) i j

private theorem prod_sub_succAbove_eq_eval_derivative_nodal (a : Fin (n + 1) → ℝ)
    (j : Fin (n + 1)) : ∏ i, (a j - a (j.succAbove i)) =
      (derivative (Lagrange.nodal univ a)).eval (a j) := by
  rw [Lagrange.eval_nodal_derivative_eval_node_eq (Finset.mem_univ j), Lagrange.eval_nodal,
    ← Fin.prod_univ_succAbove_eq_erase]

/-- The residues are the Lagrange weights of `∏ᵢ (X - xᵢ)` at the nodes, which are positive when `x`
interlaces the nodes. -/
private theorem residue_pos (hx : x ∈ interlacingBox a) (j : Fin (n + 1)) :
    0 < residue a x j := by
  have h := Lagrange.nodalWeight_mul_eval_nodal_pos (x := fun j ↦ -a j) (y := fun i ↦ -x i)
    (fun i ↦ ⟨neg_lt_neg (hx i trivial).2, neg_lt_neg (hx i trivial).1⟩) j
  rw [Lagrange.nodalWeight, ← Fin.prod_univ_succAbove_eq_erase, Lagrange.eval_nodal,
    ← Finset.prod_mul_distrib] at h
  refine h.trans_eq (Finset.prod_congr rfl fun i _ ↦ ?_)
  rw [neg_sub_neg, neg_sub_neg, ← neg_sub (a j), ← neg_sub (a j), inv_neg, neg_mul_neg,
    inv_mul_eq_div]

/-- The residues sum to `1`, the leading coefficient of `∏ᵢ (X - xᵢ)`. -/
private theorem sum_residue (ha : Function.Injective a) (x : Fin n → ℝ) :
    ∑ j, residue a x j = 1 := by
  have hdeg : (∏ i, (X - C (x i))).degree = (n : WithBot ℕ) := by
    rw [degree_prod]
    simp
  have h := Lagrange.leadingCoeff_eq_sum (s := univ) (v := a) ha.injOn
    (P := ∏ i, (X - C (x i))) (by rw [hdeg]; simp)
  rw [(monic_prod_X_sub_C x univ).leadingCoeff] at h
  rw [h]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Fin.prod_univ_succAbove_eq_erase, residue, Finset.prod_div_distrib, eval_prod]
  simp

/-- Interlacing points are determined by the residues. -/
private theorem injOn_residue (ha : StrictMono a) :
    InjOn (fun x i ↦ residue a x (Fin.succ i)) (interlacingBox a) := by
  intro x hx y hy hxy
  have hres (j : Fin (n + 1)) : residue a x j = residue a y j := by
    refine Fin.cases ?_ (fun i ↦ congrFun hxy i) j
    have h := (sum_residue ha.injective x).trans (sum_residue ha.injective y).symm
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Finset.sum_congr rfl fun i _ ↦ congrFun hxy i] at h
    exact add_right_cancel h
  have hpoly : ∏ i, (X - C (x i)) = ∏ i, (X - C (y i)) := by
    refine Polynomial.eq_of_degree_le_of_eval_index_eq univ ha.injective.injOn ?_ ?_ ?_ fun j _ ↦ ?_
    · rw [degree_prod]
      simpa using mod_cast n.le_succ
    · simp [degree_prod]
    · rw [(monic_prod_X_sub_C x univ).leadingCoeff, (monic_prod_X_sub_C y univ).leadingCoeff]
    · have h := hres j
      simp only [residue, Finset.prod_div_distrib] at h
      have hD : ∏ i, (a j - a (j.succAbove i)) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ ↦
        sub_ne_zero.2 (ha.injective.ne (Fin.succAbove_ne j i).symm)
      simpa [eval_prod] using (div_left_inj₀ hD).1 h
  funext i
  have hroot : eval (x i) (∏ l, (X - C (y l))) = 0 := by
    rw [← hpoly, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  rw [eval_prod, Finset.prod_eq_zero_iff] at hroot
  obtain ⟨l, -, hl⟩ := hroot
  have hxl : x i = y l := by simpa [sub_eq_zero] using hl
  have hxi := hx i trivial
  have hyl := hy l trivial
  rcases lt_trichotomy i l with h | rfl | h
  · linarith [hxi.2, hyl.1, ha.monotone (Fin.succ_le_castSucc_iff.2 h)]
  · exact hxl
  · linarith [hxi.1, hyl.2, ha.monotone (Fin.succ_le_castSucc_iff.2 h)]

/-- The products of the gaps from two consecutive nodes to the others have opposite signs. -/
private theorem prod_sub_succAbove_mul_neg (ha : StrictMono a) (i : Fin n) :
    (∏ l, (a i.castSucc - a (i.castSucc.succAbove l))) *
      ∏ l, (a i.succ - a (i.succ.succAbove l)) < 0 := by
  rw [prod_sub_succAbove_eq_eval_derivative_nodal, prod_sub_succAbove_eq_eval_derivative_nodal]
  have h := mul_pos (Lagrange.neg_one_pow_mul_eval_derivative_nodal_pos_of_strictMono ha i.castSucc)
    (Lagrange.neg_one_pow_mul_eval_derivative_nodal_pos_of_strictMono ha i.succ)
  -- The two signs are `(-1) ^ (m + 1)` and `(-1) ^ m` for `m = n - (i + 1)`.
  have hi : n + 1 - 1 - (i.castSucc : ℕ) = n + 1 - 1 - (i.succ : ℕ) + 1 := by
    simp only [Fin.val_castSucc, Fin.val_succ]
    omega
  rwa [hi, pow_succ, mul_neg_one, mul_mul_mul_comm, neg_mul, ← mul_pow, neg_one_mul, neg_neg,
    one_pow, neg_one_mul, neg_pos] at h

/-- Every point of the open simplex is the residue vector of an interlacing point. -/
private theorem exists_residue_eq (ha : StrictMono a) {w : Fin (n + 1) → ℝ} (hw : ∀ j, 0 < w j)
    (hsum : ∑ j, w j = 1) : ∃ x ∈ interlacingBox a, residue a x = w := by
  -- The polynomial `P` with values `wⱼ ∏_{i ≠ j} (aⱼ - aᵢ)` at the nodes is monic of degree `n` and
  -- changes sign between consecutive nodes, so it is `∏ᵢ (X - xᵢ)` for an interlacing `x`.
  set D : Fin (n + 1) → ℝ := fun j ↦ ∏ i, (a j - a (j.succAbove i))
  have hD (j : Fin (n + 1)) : D j ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ ↦
    sub_ne_zero.2 (ha.injective.ne (Fin.succAbove_ne j i).symm)
  set P : ℝ[X] := Lagrange.interpolate univ a fun j ↦ w j * D j
  have hPeval (j : Fin (n + 1)) : P.eval (a j) = w j * D j :=
    Lagrange.eval_interpolate_at_node _ ha.injective.injOn (Finset.mem_univ j)
  have hPdeg : P.degree < (univ : Finset (Fin (n + 1))).card :=
    Lagrange.degree_interpolate_lt _ ha.injective.injOn
  have hPcoeff : P.coeff n = 1 := by
    have h := Lagrange.coeff_eq_sum (s := univ) ha.injective.injOn hPdeg
    rw [Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel] at h
    rw [h, ← hsum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Fin.prod_univ_succAbove_eq_erase, hPeval, mul_div_assoc, div_self (hD j), mul_one]
  have hroot (i : Fin n) : ∃ t ∈ Ioo (a i.castSucc) (a i.succ), P.eval t = 0 := by
    refine P.exists_root_Ioo_of_mul_neg (ha i.castSucc_lt_succ) ?_
    rw [hPeval, hPeval, mul_mul_mul_comm]
    exact mul_neg_of_pos_of_neg (mul_pos (hw _) (hw _)) (prod_sub_succAbove_mul_neg ha i)
  choose x hx hx0 using hroot
  refine ⟨x, fun i _ ↦ hx i, ?_⟩
  have hxinj : Function.Injective x :=
    (strictMono_of_mem_interlacingBox fun i _ ↦ hx i).injective
  have hPQ : P = ∏ i, (X - C (x i)) := by
    refine Polynomial.eq_of_degree_sub_lt_of_eval_index_eq univ hxinj.injOn ?_ fun i _ ↦ ?_
    · have hP : P.IsMonicOfDegree n := (isMonicOfDegree_iff P n).2
        ⟨natDegree_le_of_degree_le ((Lagrange.degree_interpolate_le _
          ha.injective.injOn).trans_eq (by simp)), hPcoeff⟩
      have hQ : (∏ i, (X - C (x i))).IsMonicOfDegree n :=
        ⟨by simp, monic_prod_X_sub_C x univ⟩
      simpa using hP.degree_sub_lt hQ
    · rw [hx0, eval_prod, Finset.prod_eq_zero (Finset.mem_univ i) (by simp)]
  funext j
  have h := hPeval j
  rw [hPQ, eval_prod] at h
  rw [residue, Finset.prod_div_distrib, div_eq_iff (hD j)]
  simpa using h

/-- The Jacobian matrix of the residues. -/
private def residueJacobian (a : Fin (n + 1) → ℝ) (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  of fun i l ↦ -residue a x i.succ * (a i.succ + -x l)⁻¹

private theorem hasFDerivAt_residue (hx : x ∈ interlacingBox a) :
    HasFDerivAt (fun x (i : Fin n) ↦ residue a x i.succ)
      (residueJacobian a x).mulVecLin.toContinuousLinearMap x := by
  refine hasFDerivAt_pi'' fun i ↦ ?_
  have hne (l : Fin n) : a i.succ - x l ≠ 0 := sub_ne_zero.2 (ne_of_mem_interlacingBox hx _ l)
  have h := (HasFDerivAt.finsetProd (u := univ) (x := x)
    (g := fun l (x : Fin n → ℝ) ↦ (a i.succ - x l) / (a i.succ - a (i.succ.succAbove l)))
    (g' := fun l ↦ (a i.succ - a (i.succ.succAbove l))⁻¹ •
      -(ContinuousLinearMap.proj l : (Fin n → ℝ) →L[ℝ] ℝ)) fun l _ ↦ by
      simpa only [div_eq_inv_mul, smul_eq_mul] using
        ((hasFDerivAt_apply l x).const_sub (a i.succ)).const_mul
          (a i.succ - a (i.succ.succAbove l))⁻¹)
  refine h.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [residueJacobian, mulVec, dotProduct, of_apply, smul_neg, _root_.sum_apply,
    _root_.neg_apply, _root_.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap', mulVecLin_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [residue, ← Finset.mul_prod_erase _ _ (Finset.mem_univ l), ← sub_eq_add_neg]
  generalize ∏ m ∈ univ.erase l, (a i.succ - x m) / (a i.succ - a (i.succ.succAbove m)) = q
  field_simp [hne l]

/-- The Jacobian determinant of the residues, by Cauchy's determinant formula. -/
private theorem abs_det_residueJacobian (hx : x ∈ interlacingBox a) :
    |(residueJacobian a x).det| = |(vandermonde x).det| * (|(vandermonde (a ∘ Fin.succ)).det| /
      ∏ i : Fin n, ∏ l, |a i.succ - a (i.succ.succAbove l)|) := by
  have hne (i l : Fin n) : a i.succ + -x l ≠ 0 := by
    simpa only [← sub_eq_add_neg] using sub_ne_zero.2 (ne_of_mem_interlacingBox hx i.succ l)
  have hne' : ∏ i : Fin n, ∏ l, |a i.succ + -x l| ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ ↦ Finset.prod_ne_zero_iff.2 fun l _ ↦ abs_ne_zero.2 (hne i l)
  have h1 := det_mul_column (fun i : Fin n ↦ -residue a x i.succ)
    (of fun i l : Fin n ↦ (a i.succ + -x l)⁻¹)
  simp only [of_apply] at h1
  have hV : ∏ i, ∏ j ∈ Finset.Ioi i, |-x j - -x i| = |(vandermonde x).det| := by
    rw [det_vandermonde, Finset.abs_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Finset.abs_prod]
    exact Finset.prod_congr rfl fun j _ ↦ by rw [neg_sub_neg, abs_sub_comm]
  rw [residueJacobian, h1, det_cauchy _ _ hne, abs_mul, abs_div]
  simp only [Finset.abs_prod, abs_neg, abs_mul, Finset.prod_mul_distrib, residue, abs_div]
  rw [hV, det_vandermonde (a ∘ Fin.succ)]
  simp only [Finset.abs_prod, Finset.prod_div_distrib, Function.comp_apply, ← sub_eq_add_neg]
  simp only [← sub_eq_add_neg] at hne'
  field_simp

/-- The product of the powered gaps from each node to the others, regrouped by pairs of nodes. -/
private theorem prod_prod_succAbove_rpow (ha : Function.Injective a) (t : Fin (n + 1) → ℝ) :
    ∏ j, (∏ l, |a j - a (j.succAbove l)|) ^ t j =
      ∏ i, ∏ j ∈ Finset.Ioi i, |a i - a j| ^ (t i + t j) := by
  have h := Finset.prod_prod_Ioi_mul_eq_prod_prod_off_diag fun j i ↦ |a i - a j| ^ t i
  refine Eq.trans ?_ (h.symm.trans ?_)
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← Real.finsetProd_rpow _ _ fun _ _ ↦ abs_nonneg _, Finset.compl_singleton,
      ← Fin.prod_univ_succAbove_eq_erase]
  · refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j hj ↦ ?_
    have hij : 0 < |a i - a j| :=
      abs_pos.2 (sub_ne_zero.2 (ha.ne (Finset.mem_Ioi.1 hj).ne))
    rw [abs_sub_comm (a j), ← Real.rpow_add hij]

/-- The powers of the gaps from the nodes and the Vandermonde determinant of the nodes combine to
the pair product of the Dixon–Anderson integral. -/
private theorem prod_prod_succAbove_rpow_mul_abs_det (ha : Function.Injective a)
    (s : Fin (n + 1) → ℝ) :
    (∏ j, (∏ l, |a j - a (j.succAbove l)|) ^ (s j - 1)) * |(vandermonde a).det| =
      ∏ i, ∏ j ∈ Finset.Ioi i, |a i - a j| ^ (s i + s j - 1) := by
  rw [prod_prod_succAbove_rpow ha, ← Real.rpow_one |(vandermonde a).det|,
    abs_det_vandermonde_rpow_eq_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  rw [← Real.rpow_add (abs_pos.2 (sub_ne_zero.2 (ha.ne (Finset.mem_Ioi.1 hj).ne)))]
  congr 1
  ring

/-- The constant factor of the Jacobian determinant is the reciprocal of the Vandermonde
determinant of all the nodes. -/
private theorem abs_det_vandermonde_succ_div (ha : Function.Injective a) :
    |(vandermonde (a ∘ Fin.succ)).det| / ∏ i : Fin n, ∏ l, |a i.succ - a (i.succ.succAbove l)| =
      |(vandermonde a).det|⁻¹ := by
  have hV0 : |(vandermonde a).det| =
      (∏ l, |a 0 - a (Fin.succAbove 0 l)|) * |(vandermonde (a ∘ Fin.succ)).det| := by
    simp only [det_vandermonde, Fin.prod_univ_succ, Fin.prod_Ioi_zero, Fin.prod_Ioi_succ, abs_mul,
      Finset.abs_prod, Fin.zero_succAbove, Function.comp_apply, abs_sub_comm (a 0)]
  have hsq : ∏ j, ∏ l, |a j - a (j.succAbove l)| = |(vandermonde a).det| ^ 2 := by
    rw [← Real.rpow_two, abs_det_vandermonde_rpow_eq_prod, ← one_add_one_eq_two]
    simpa only [Pi.one_apply, Real.rpow_one] using prod_prod_succAbove_rpow ha 1
  rw [Fin.prod_univ_succ] at hsq
  have hV : |(vandermonde a).det| ≠ 0 := abs_ne_zero.2 (det_vandermonde_ne_zero_iff.2 ha)
  have hP : ∏ i : Fin n, ∏ l, |a i.succ - a (i.succ.succAbove l)| ≠ 0 :=
    right_ne_zero_of_mul (hsq.trans_ne (pow_ne_zero 2 hV))
  rw [div_eq_iff hP, eq_inv_mul_iff_mul_eq₀ hV]
  refine mul_left_cancel₀ (left_ne_zero_of_mul (hV0.symm.trans_ne hV)) ?_
  rw [hsq, mul_left_comm, ← hV0, sq]

/-- The Jacobian determinant of the residues turns Dirichlet's integrand, evaluated at the residues,
into the Dixon–Anderson integrand. -/
private theorem abs_det_residueJacobian_mul (ha : StrictMono a) (hx : x ∈ interlacingBox a)
    (s : Fin (n + 1) → ℝ) :
    |(residueJacobian a x).det| * ∏ j, residue a x j ^ (s j - 1) =
      (∏ i, ∏ j ∈ Finset.Ioi i, |a i - a j| ^ (s i + s j - 1))⁻¹ *
        (|(vandermonde x).det| * ∏ i, ∏ j, |x i - a j| ^ (s j - 1)) := by
  have hD (j : Fin (n + 1)) : 0 < ∏ l, |a j - a (j.succAbove l)| := Finset.prod_pos fun i _ ↦
    abs_pos.2 (sub_ne_zero.2 (ha.injective.ne (Fin.succAbove_ne j i).symm))
  have hres (j : Fin (n + 1)) : residue a x j ^ (s j - 1) =
      (∏ i, |x i - a j| ^ (s j - 1)) / (∏ l, |a j - a (j.succAbove l)|) ^ (s j - 1) := by
    rw [← abs_of_pos (residue_pos hx j), residue, Finset.abs_prod]
    simp only [abs_div, Finset.prod_div_distrib]
    rw [Real.div_rpow (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (hD j).le,
      ← Real.finsetProd_rpow _ _ fun _ _ ↦ abs_nonneg _]
    simp only [abs_sub_comm (a j) (x _)]
  rw [abs_det_residueJacobian hx, abs_det_vandermonde_succ_div ha.injective,
    Finset.prod_congr rfl fun j _ ↦ hres j, Finset.prod_div_distrib,
    ← prod_prod_succAbove_rpow_mul_abs_det ha.injective, Finset.prod_comm, mul_inv]
  ring

/-- Dirichlet's integral in the form that the substitution needs: for positive
`s : Fin (n + 1) → ℝ`, the integral of `∏ᵢ wᵢ ^ (sᵢ₊₁ - 1) * (1 - ∑ᵢ wᵢ) ^ (s₀ - 1)` over the open
simplex `{wᵢ > 0, ∑ᵢ wᵢ < 1}` in `ℝⁿ` is `∏ⱼ Γ(sⱼ) / Γ(∑ⱼ sⱼ)`. It is the normalization of the
Dirichlet density in the chart that drops the coordinate `0`, with the coordinates away from `0`
numbered by `Fin n`. -/
private theorem lintegral_prod_rpow_mul_one_sub_sum_rpow {n : ℕ} {s : Fin (n + 1) → ℝ}
    (hs : ∀ j, 0 < s j) :
    ∫⁻ w in {w : Fin n → ℝ | (∀ i, 0 < w i) ∧ ∑ i, w i < 1},
        ENNReal.ofReal ((∏ i, w i ^ (s i.succ - 1)) * (1 - ∑ i, w i) ^ (s 0 - 1)) =
      ENNReal.ofReal ((∏ j, Real.Gamma (s j)) / Real.Gamma (∑ j, s j)) := by
  have hG : 0 < Real.Gamma (∑ j, s j) :=
    Real.Gamma_pos_of_pos (Finset.sum_pos (fun j _ ↦ hs j) Finset.univ_nonempty)
  have hP : 0 < ∏ j, Real.Gamma (s j) := Finset.prod_pos fun j _ ↦ Real.Gamma_pos_of_pos (hs j)
  let e : Fin n ≃ {j : Fin (n + 1) // j ≠ 0} := finSuccAboveEquiv 0
  have he (i : Fin n) : (e i : Fin (n + 1)) = i.succ := by
    simp [e, finSuccAboveEquiv_apply]
  have hmp := volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) e
  have hval (w : Fin n → ℝ) (i : Fin n) :
      MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e w (e i) = w i :=
    Equiv.piCongrLeft_apply_apply (fun _ ↦ ℝ) e w i
  have hset : MeasurableSet {w : Fin n → ℝ | (∀ i, 0 < w i) ∧ ∑ i, w i < 1} := by
    measurability
  have h := Probability.lintegral_dirichletChartPDF_eq_one hs 0
  rw [← hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)] at h
  have hK : ENNReal.ofReal (Real.Gamma (∑ j, s j) / ∏ j, Real.Gamma (s j)) ≠ 0 := by
    simpa using div_pos hG hP
  rw [← ENNReal.mul_right_inj hK ENNReal.ofReal_ne_top, ← ENNReal.ofReal_mul (by positivity),
    div_mul_div_comm, mul_comm (Real.Gamma _), div_self (by positivity), ENNReal.ofReal_one, ← h,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator hset]
  refine lintegral_congr fun w ↦ ?_
  have hmem : MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e w ∈ Probability.dirichletChartRegion 0 ↔
      w ∈ {w : Fin n → ℝ | (∀ i, 0 < w i) ∧ ∑ i, w i < 1} := by
    rw [Probability.mem_dirichletChartRegion_iff, ← e.forall_congr_right, ← Equiv.sum_comp e]
    simp only [hval, mem_ofPred_eq]
  by_cases hw : w ∈ {w : Fin n → ℝ | (∀ i, 0 < w i) ∧ ∑ i, w i < 1}
  · rw [indicator_of_mem hw, Probability.dirichletChartPDF_of_mem _ (hmem.2 hw),
      ← Equiv.sum_comp e, ← Equiv.prod_comp e, ← ENNReal.ofReal_mul (by positivity)]
    simp only [hval, he, mul_assoc]
  · rw [indicator_of_notMem hw, Probability.dirichletChartPDF_of_notMem _ (mt hmem.1 hw)]

/-- **The Dixon–Anderson integral**, in the form of an extended nonnegative integral. For nodes
`a₀ < a₁ < ⋯ < aₙ` and exponents `sⱼ > 0`, the integral of
`|∏_{i<j} (xⱼ - xᵢ)| ∏ᵢ ∏ⱼ |xᵢ - aⱼ| ^ (sⱼ - 1)` over the interlacing configurations
`a₀ < x₁ < a₁ < x₂ < ⋯ < xₙ < aₙ` is
`∏ⱼ Γ(sⱼ) / Γ(∑ⱼ sⱼ) ∏_{i<j} |aᵢ - aⱼ| ^ (sᵢ + sⱼ - 1)`. -/
theorem lintegral_dixonAnderson (ha : StrictMono a)
    {s : Fin (n + 1) → ℝ} (hs : ∀ j, 0 < s j) :
    ∫⁻ x in Set.univ.pi fun i : Fin n ↦ Ioo (a i.castSucc) (a i.succ),
        ENNReal.ofReal (|(vandermonde x).det| * ∏ i, ∏ j, |x i - a j| ^ (s j - 1)) =
      ENNReal.ofReal ((∏ j, Real.Gamma (s j)) / Real.Gamma (∑ j, s j) *
        ∏ i, ∏ j ∈ Finset.Ioi i, |a i - a j| ^ (s i + s j - 1)) := by
  set K := ∏ i, ∏ j ∈ Finset.Ioi i, |a i - a j| ^ (s i + s j - 1)
  have hK : 0 < K := Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j hj ↦ Real.rpow_pos_of_pos
    (abs_pos.2 (sub_ne_zero.2 (ha.injective.ne (Finset.mem_Ioi.1 hj).ne))) _
  have hbox : MeasurableSet (interlacingBox a) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  have himage : (fun x (i : Fin n) ↦ residue a x i.succ) '' interlacingBox a =
      {w : Fin n → ℝ | (∀ i, 0 < w i) ∧ ∑ i, w i < 1} := by
    refine Subset.antisymm ?_ fun w hw ↦ ?_
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨fun i ↦ residue_pos hx _, ?_⟩
      have h := sum_residue ha.injective x
      rw [Fin.sum_univ_succ] at h
      linarith [residue_pos hx 0]
    · obtain ⟨x, hx, hxw⟩ := exists_residue_eq ha (w := Fin.cons (1 - ∑ i, w i) w)
        (Fin.cases (by simpa using hw.2) fun i ↦ by simpa using hw.1 i)
        (by simp [Fin.sum_univ_succ])
      exact ⟨x, hx, funext fun i ↦ by simp [hxw]⟩
  have hdir := lintegral_prod_rpow_mul_one_sub_sum_rpow hs
  rw [← himage, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hbox
    (fun x hx ↦ (hasFDerivAt_residue hx).hasFDerivWithinAt) (injOn_residue ha)] at hdir
  have hcongr : ∀ x ∈ interlacingBox a,
      ENNReal.ofReal |((residueJacobian a x).mulVecLin.toContinuousLinearMap).det| *
        ENNReal.ofReal ((∏ i : Fin n, residue a x i.succ ^ (s i.succ - 1)) *
          (1 - ∑ i : Fin n, residue a x i.succ) ^ (s 0 - 1)) =
      ENNReal.ofReal K⁻¹ * ENNReal.ofReal (|(vandermonde x).det| *
        ∏ i, ∏ j, |x i - a j| ^ (s j - 1)) := by
    intro x hx
    have h0 : 1 - ∑ i : Fin n, residue a x i.succ = residue a x 0 := by
      rw [← sum_residue ha.injective x, Fin.sum_univ_succ, add_sub_cancel_right]
    rw [h0, ← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul (inv_nonneg.2 hK.le),
      ← abs_det_residueJacobian_mul ha hx s, Fin.prod_univ_succ, ContinuousLinearMap.det,
      LinearMap.coe_toContinuousLinearMap, det_mulVecLin, mul_comm (residue a x 0 ^ _)]
  rw [setLIntegral_congr_fun hbox hcongr, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hdir
  rw [mul_comm _ K, ENNReal.ofReal_mul hK.le, ← hdir, ← mul_assoc, ← ENNReal.ofReal_mul hK.le,
    mul_inv_cancel₀ hK.ne', ENNReal.ofReal_one, one_mul, interlacingBox]

private theorem measurable_dixonAnderson_integrand (a s : Fin (n + 1) → ℝ) :
    Measurable fun x : Fin n → ℝ ↦
      |(vandermonde x).det| * ∏ i, ∏ j, |x i - a j| ^ (s j - 1) := by
  simp only [det_vandermonde]
  fun_prop

private theorem dixonAnderson_integrand_nonneg (a s : Fin (n + 1) → ℝ) (x : Fin n → ℝ) :
    0 ≤ |(vandermonde x).det| * ∏ i, ∏ j, |x i - a j| ^ (s j - 1) := by
  positivity

/-- The integrand of the Dixon–Anderson integral is integrable over the interlacing
configurations. -/
theorem integrableOn_dixonAnderson (ha : StrictMono a) {s : Fin (n + 1) → ℝ} (hs : ∀ j, 0 < s j) :
    IntegrableOn (fun x ↦ |(vandermonde x).det| * ∏ i, ∏ j, |x i - a j| ^ (s j - 1))
      (Set.univ.pi fun i : Fin n ↦ Ioo (a i.castSucc) (a i.succ)) := by
  rw [IntegrableOn, ← lintegral_ofReal_ne_top_iff_integrable
    (measurable_dixonAnderson_integrand a s).aestronglyMeasurable
    (.of_forall (dixonAnderson_integrand_nonneg a s)), lintegral_dixonAnderson ha hs]
  exact ENNReal.ofReal_ne_top

/-- **The Dixon–Anderson integral**. For nodes `a₀ < a₁ < ⋯ < aₙ` and exponents `sⱼ > 0`, the
integral of `|∏_{i<j} (xⱼ - xᵢ)| ∏ᵢ ∏ⱼ |xᵢ - aⱼ| ^ (sⱼ - 1)` over the interlacing configurations
`a₀ < x₁ < a₁ < x₂ < ⋯ < xₙ < aₙ` is
`∏ⱼ Γ(sⱼ) / Γ(∑ⱼ sⱼ) ∏_{i<j} |aᵢ - aⱼ| ^ (sᵢ + sⱼ - 1)`. -/
theorem integral_dixonAnderson (ha : StrictMono a) {s : Fin (n + 1) → ℝ} (hs : ∀ j, 0 < s j) :
    ∫ x in Set.univ.pi fun i : Fin n ↦ Ioo (a i.castSucc) (a i.succ),
        |(vandermonde x).det| * ∏ i, ∏ j, |x i - a j| ^ (s j - 1) =
      (∏ j, Real.Gamma (s j)) / Real.Gamma (∑ j, s j) *
        ∏ i, ∏ j ∈ Finset.Ioi i, |a i - a j| ^ (s i + s j - 1) := by
  have hΓ : 0 ≤ (∏ j, Real.Gamma (s j)) / Real.Gamma (∑ j, s j) :=
    div_nonneg (Finset.prod_nonneg fun j _ ↦ (Real.Gamma_pos_of_pos (hs j)).le)
      (Real.Gamma_pos_of_pos (Finset.sum_pos (fun j _ ↦ hs j) Finset.univ_nonempty)).le
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall (dixonAnderson_integrand_nonneg a s))
    (measurable_dixonAnderson_integrand a s).aestronglyMeasurable, lintegral_dixonAnderson ha hs,
    ENNReal.toReal_ofReal (mul_nonneg hΓ (by positivity))]

end TauCeti
