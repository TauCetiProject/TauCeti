/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.FieldTheory.IsRealClosed.Real
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.Algebra.BigOperators.Fin
import TauCeti.Analysis.Convex.CoordinateSimplex
import TauCeti.Analysis.Convex.Measure
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Analysis.SpecialFunctions.Gamma.Dirichlet.Simplex
import TauCeti.Analysis.SpecialFunctions.Pow.Vandermonde
import TauCeti.FieldTheory.RealClosure.IVT
import TauCeti.LinearAlgebra.Lagrange
import TauCeti.LinearAlgebra.Matrix.Determinant.Cauchy
import TauCeti.LinearAlgebra.Vandermonde
import TauCeti.Order.Fin.Interlacing
import TauCeti.RingTheory.Polynomial.Roots
import TauCeti.RingTheory.Polynomial.Vieta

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
Dirichlet's integral over the simplex (`TauCeti.lintegral_simplex_dirichlet`).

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
  ⟨(hx i trivial).2.dual, (hx i trivial).1.dual⟩

private theorem strictMono_nodes_of_mem_interlacingBox (hx : x ∈ interlacingBox a) :
    StrictMono a :=
  strictAnti_toDual_comp_iff.1 (strictAnti_right_of_strictInterlacing (interlacing_toDual hx))

private theorem strictMono_of_mem_interlacingBox (hx : x ∈ interlacingBox a) : StrictMono x :=
  strictAnti_toDual_comp_iff.1 (strictAnti_left_of_strictInterlacing (interlacing_toDual hx))

private theorem ne_of_mem_interlacingBox (hx : x ∈ interlacingBox a) (j : Fin (n + 1))
    (i : Fin n) : a j ≠ x i :=
  ne_of_apply_ne OrderDual.toDual (ne_of_strictInterlacing (interlacing_toDual hx) i j)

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
  have h := Lagrange.leadingCoeff_eq_sum (s := univ) (v := a) ha.injOn
    (P := Lagrange.nodal univ x) (by simp [Lagrange.degree_nodal])
  rw [Lagrange.nodal_monic.leadingCoeff] at h
  rw [h]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Fin.prod_univ_succAbove_eq_erase, residue, Finset.prod_div_distrib, Lagrange.eval_nodal]

/-- Interlacing points are determined by the residues. -/
private theorem injOn_residue (a : Fin (n + 1) → ℝ) :
    InjOn (fun x i ↦ residue a x (Fin.succ i)) (interlacingBox a) := by
  intro x hx y hy hxy
  have ha := strictMono_nodes_of_mem_interlacingBox hx
  have hres (j : Fin (n + 1)) : residue a x j = residue a y j := by
    refine Fin.cases ?_ (fun i ↦ congrFun hxy i) j
    have h := (sum_residue ha.injective x).trans (sum_residue ha.injective y).symm
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Finset.sum_congr rfl fun i _ ↦ congrFun hxy i] at h
    exact add_right_cancel h
  have hdeg (z : Fin n → ℝ) :
      (Lagrange.nodal univ z).degree < (univ : Finset (Fin (n + 1))).card := by
    rw [Lagrange.degree_nodal, Nat.cast_lt]
    simp
  have hpoly : Lagrange.nodal univ x = Lagrange.nodal univ y := by
    refine Polynomial.eq_of_degrees_lt_of_eval_index_eq univ ha.injective.injOn (hdeg x) (hdeg y)
      fun j _ ↦ ?_
    have h := hres j
    simp only [residue, Finset.prod_div_distrib] at h
    rwa [← Lagrange.eval_derivative_nodal_univ_eq_prod_succAbove, div_left_inj₀
      (Lagrange.eval_derivative_nodal_ne_zero (Finset.mem_univ j) fun _ _ hij ↦
        ha.injective.ne hij.symm), ← Lagrange.eval_nodal, ← Lagrange.eval_nodal] at h
  -- The roots agree up to a permutation, and both `x` and `y` are increasing.
  rw [Lagrange.nodal_eq, Lagrange.nodal_eq] at hpoly
  obtain ⟨σ, hσ⟩ := exists_perm_of_prod_X_sub_C_eq_prod_X_sub_C hpoly
  obtain rfl : y = x ∘ σ := funext hσ
  simpa using Tuple.unique_monotone (f := x) (σ := 1)
    (by simpa using (strictMono_of_mem_interlacingBox hx).monotone)
    (strictMono_of_mem_interlacingBox hy).monotone

/-- Every point of the open simplex is the residue vector of an interlacing point. -/
private theorem exists_residue_eq (ha : StrictMono a) {w : Fin (n + 1) → ℝ} (hw : ∀ j, 0 < w j)
    (hsum : ∑ j, w j = 1) : ∃ x ∈ interlacingBox a, residue a x = w := by
  -- The polynomial `P` with values `wⱼ ∏_{i ≠ j} (aⱼ - aᵢ)` at the nodes is monic of degree `n` and
  -- changes sign between consecutive nodes, so it is `∏ᵢ (X - xᵢ)` for an interlacing `x`.
  set D : Fin (n + 1) → ℝ := fun j ↦ (derivative (Lagrange.nodal univ a)).eval (a j)
  have hD (j : Fin (n + 1)) : D j ≠ 0 :=
    Lagrange.eval_derivative_nodal_ne_zero (Finset.mem_univ j) fun _ _ h ↦ ha.injective.ne h.symm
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
    rw [← Fin.prod_univ_succAbove_eq_erase, ← Lagrange.eval_derivative_nodal_univ_eq_prod_succAbove,
      hPeval, mul_div_assoc, div_self (hD j), mul_one]
  have hroot (i : Fin n) : ∃ t ∈ Ioo (a i.castSucc) (a i.succ), P.eval t = 0 := by
    refine P.exists_root_Ioo_of_mul_neg (ha i.castSucc_lt_succ) ?_
    rw [hPeval, hPeval, mul_mul_mul_comm]
    exact mul_neg_of_pos_of_neg (mul_pos (hw _) (hw _))
      (Lagrange.eval_derivative_nodal_castSucc_mul_eval_derivative_nodal_succ_neg ha i)
  choose x hx hx0 using hroot
  refine ⟨x, fun i _ ↦ hx i, ?_⟩
  have hxinj : Function.Injective x :=
    (strictMono_of_mem_interlacingBox fun i _ ↦ hx i).injective
  have hP : P.IsMonicOfDegree n := (isMonicOfDegree_iff P n).2
    ⟨natDegree_le_of_degree_le ((Lagrange.degree_interpolate_le _
      ha.injective.injOn).trans_eq (by simp)), hPcoeff⟩
  have hPQ : P = Lagrange.nodal univ x := by
    rw [Lagrange.nodal_eq]
    exact eq_prod_X_sub_C_of_monic_of_isRoot hP.monic (by simp [hP.natDegree_eq]) hxinj.injOn
      fun i _ ↦ hx0 i
  funext j
  have h := hPeval j
  rw [hPQ, Lagrange.eval_nodal] at h
  rwa [residue, Finset.prod_div_distrib, ← Lagrange.eval_derivative_nodal_univ_eq_prod_succAbove,
    div_eq_iff (hD j)]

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
    simpa only [neg_sub_neg, Real.rpow_one] using (abs_det_vandermonde_rpow_eq_prod x 1).symm
  rw [residueJacobian, h1, det_cauchy _ _ hne, abs_mul, abs_div]
  simp only [Finset.abs_prod, abs_neg, abs_mul, Finset.prod_mul_distrib, residue, abs_div]
  rw [hV, det_vandermonde (a ∘ Fin.succ)]
  simp only [Finset.abs_prod, Finset.prod_div_distrib, Function.comp_apply, ← sub_eq_add_neg]
  simp only [← sub_eq_add_neg] at hne'
  field_simp

/-- The Jacobian determinant of the residues turns Dirichlet's integrand, evaluated at the residues,
into the Dixon–Anderson integrand. -/
private theorem abs_det_residueJacobian_mul (hx : x ∈ interlacingBox a) (s : Fin (n + 1) → ℝ) :
    |(residueJacobian a x).det| * ∏ j, residue a x j ^ (s j - 1) =
      (∏ i, ∏ j ∈ Finset.Ioi i, |a i - a j| ^ (s i + s j - 1))⁻¹ *
        (|(vandermonde x).det| * ∏ i, ∏ j, |x i - a j| ^ (s j - 1)) := by
  have ha := strictMono_nodes_of_mem_interlacingBox hx
  have hres (j : Fin (n + 1)) : residue a x j ^ (s j - 1) =
      (∏ i, |x i - a j| ^ (s j - 1)) / (∏ l, |a j - a (j.succAbove l)|) ^ (s j - 1) := by
    rw [← abs_of_pos (residue_pos hx j), residue, Finset.abs_prod]
    simp only [abs_div, Finset.prod_div_distrib]
    rw [Real.div_rpow (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
        (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _),
      ← Real.finsetProd_rpow _ _ fun _ _ ↦ abs_nonneg _]
    simp only [abs_sub_comm (a j) (x _)]
  have hV : |(vandermonde (a ∘ Fin.succ)).det| ≠ 0 := abs_ne_zero.2
    (det_vandermonde_ne_zero_iff.2 (ha.injective.comp (Fin.succ_injective n)))
  have hpair := prod_prod_abs_sub_succAbove_rpow_mul_abs_det_vandermonde_rpow ha.injective
    (fun j ↦ s j - 1) 1
  rw [Real.rpow_one] at hpair
  simp only [show ∀ i j, s i - 1 + (s j - 1) + 1 = s i + s j - 1 from fun i j ↦ by ring] at hpair
  rw [abs_det_residueJacobian hx, ← abs_det_vandermonde_mul_abs_det_vandermonde_comp_succ,
    div_mul_cancel_right₀ hV, Finset.prod_congr rfl fun j _ ↦ hres j, Finset.prod_div_distrib,
    ← hpair, Finset.prod_comm, mul_inv]
  ring

/-- The residues at the nodes `a₁, …, aₙ` map the interlacing configurations onto the open
simplex. -/
private theorem image_residue_interlacingBox (ha : StrictMono a) :
    (fun x (i : Fin n) ↦ residue a x i.succ) '' interlacingBox a =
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
  -- Dirichlet's integral, with `s₀` as the exponent of `1 - ∑ᵢ wᵢ`, over the open simplex.
  have hsimplex : {w : Fin n → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i ≤ 1} = coordinateSimplex (Fin n) :=
    (Set.ext (mem_coordinateSimplex (Fin n))).symm
  have hdir := lintegral_simplex_dirichlet (Fin.snoc (fun i ↦ s i.succ) (s 0) : Fin (n + 1) → ℝ)
    (Fin.lastCases (by simpa using hs 0) fun i ↦ by simpa using hs i.succ)
  simp only [Fin.prod_univ_castSucc, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
    at hdir
  rw [mul_comm _ (Real.Gamma (s 0)), add_comm _ (s 0), ← Fin.prod_univ_succ fun j ↦
      Real.Gamma (s j), ← Fin.sum_univ_succ, hsimplex,
    (convex_coordinateSimplex (Fin n)).restrict_eq_restrict_interior volume,
    interior_coordinateSimplex, ← image_residue_interlacingBox ha,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hbox
      (fun x hx ↦ (hasFDerivAt_residue hx).hasFDerivWithinAt) (injOn_residue a)] at hdir
  have hcongr : ∀ x ∈ interlacingBox a,
      ENNReal.ofReal |((residueJacobian a x).mulVecLin.toContinuousLinearMap).det| *
        ENNReal.ofReal ((1 - ∑ i : Fin n, residue a x i.succ) ^ (s 0 - 1) *
          ∏ i : Fin n, residue a x i.succ ^ (s i.succ - 1)) =
      ENNReal.ofReal K⁻¹ * ENNReal.ofReal (|(vandermonde x).det| *
        ∏ i, ∏ j, |x i - a j| ^ (s j - 1)) := by
    intro x hx
    have h0 : 1 - ∑ i : Fin n, residue a x i.succ = residue a x 0 := by
      rw [← sum_residue ha.injective x, Fin.sum_univ_succ, add_sub_cancel_right]
    rw [h0, ← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul (inv_nonneg.2 hK.le),
      ← abs_det_residueJacobian_mul hx s, Fin.prod_univ_succ, ContinuousLinearMap.det,
      LinearMap.coe_toContinuousLinearMap, det_mulVecLin]
  rw [setLIntegral_congr_fun hbox hcongr, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hdir
  rw [mul_comm _ K, ENNReal.ofReal_mul hK.le, ← hdir, ← mul_assoc, ← ENNReal.ofReal_mul hK.le,
    mul_inv_cancel₀ hK.ne', ENNReal.ofReal_one, one_mul, interlacingBox]

private theorem measurable_dixonAnderson_integrand (a s : Fin (n + 1) → ℝ) :
    Measurable fun x : Fin n → ℝ ↦
      |(vandermonde x).det| * ∏ i, ∏ j, |x i - a j| ^ (s j - 1) := by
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
