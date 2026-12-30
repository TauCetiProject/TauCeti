/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.FieldTheory.IsRealClosed.Real
import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.Analysis.Convex.CoordinateSimplex
import TauCeti.Analysis.Convex.Measure
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Analysis.SpecialFunctions.Gamma.Dirichlet.Simplex
import TauCeti.Analysis.SpecialFunctions.Pow.Vandermonde
import TauCeti.LinearAlgebra.Lagrange
import TauCeti.LinearAlgebra.Lagrange.Interlacing
import TauCeti.LinearAlgebra.Matrix.Determinant.Cauchy
import TauCeti.LinearAlgebra.Vandermonde
import TauCeti.Order.Fin.Interlacing

/-!
# The Dixon–Anderson integral

For nodes `a₀ < a₁ < ⋯ < aₙ` and exponents `sⱼ > 0`, the Dixon–Anderson integral is

`∫ |∏_{i<j} (xⱼ - xᵢ)| ∏ᵢ ∏ⱼ |xᵢ - aⱼ| ^ (sⱼ - 1) dx =
  ∏ⱼ Γ(sⱼ) / Γ(∑ⱼ sⱼ) ∏_{i<j} |aᵢ - aⱼ| ^ (sᵢ + sⱼ - 1)`,

over the configurations `a₀ < x₁ < a₁ < x₂ < ⋯ < xₙ < aₙ` that interlace the nodes. For `n = 1` it
is the Beta integral over an interval, and it is the inductive step of Anderson's proof of Selberg's
integral.

The proof substitutes `wⱼ`, the residue of `∏ᵢ (X - xᵢ) / ∏ⱼ (X - aⱼ)` at `aⱼ`. The residues are
the Lagrange weights of `x`, which map the interlacing configurations bijectively onto the positive
weights of sum `1` (`Lagrange.bijOn_nodalWeight_mul_eval_nodal_of_strictMono`). So the residues at
`a₁, …, aₙ` map the interlacing configurations bijectively onto the open simplex.
The Jacobian matrix is a Cauchy matrix up to a scaling of its rows, and the integral becomes
Dirichlet's integral over the simplex (`TauCeti.lintegral_simplex_dirichlet`).

## Main results

* `TauCeti.lintegral_dixonAnderson_mul`: the change of variables from interlacing configurations to
  the simplex, for the Dixon–Anderson integrand times any function of the Lagrange weights.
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

open Finset MeasureTheory Matrix Set
open scoped ENNReal

namespace TauCeti

variable {n : ℕ} {a : Fin (n + 1) → ℝ} {x : Fin n → ℝ}

/-- The box of the points `x` with `a₀ < x₁ < a₁ < ⋯ < xₙ < aₙ`. -/
private def interlacingBox (a : Fin (n + 1) → ℝ) : Set (Fin n → ℝ) :=
  Set.univ.pi fun i ↦ Ioo (a i.castSucc) (a i.succ)

/-- The residue of `∏ᵢ (X - xᵢ) / ∏ⱼ (X - aⱼ)` at the node `aⱼ`. -/
private def residue (a : Fin (n + 1) → ℝ) (x : Fin n → ℝ) (j : Fin (n + 1)) : ℝ :=
  Lagrange.nodalWeight univ a j * (Lagrange.nodal univ x).eval (a j)

private theorem residue_eq_prod (a : Fin (n + 1) → ℝ) (x : Fin n → ℝ) (j : Fin (n + 1)) :
    residue a x j = ∏ i, (a j - x i) / (a j - a (j.succAbove i)) := by
  rw [residue, Lagrange.nodalWeight_eq_eval_derivative_nodal (Finset.mem_univ j),
    Lagrange.eval_derivative_nodal_univ_eq_prod_succAbove, Lagrange.eval_nodal, inv_mul_eq_div,
    Finset.prod_div_distrib]

private theorem strictMono_nodes_of_mem_interlacingBox (hx : x ∈ interlacingBox a) :
    StrictMono a :=
  strictMono_right_of_strictInterlacing fun i ↦ hx i trivial

private theorem ne_of_mem_interlacingBox (hx : x ∈ interlacingBox a) (j : Fin (n + 1))
    (i : Fin n) : a j ≠ x i :=
  ne_of_strictInterlacing' (fun i ↦ hx i trivial) i j

/-- The residues are the Lagrange weights, so they map the interlacing configurations bijectively
onto the positive weights of sum `1`. -/
private theorem bijOn_residue (ha : StrictMono a) :
    BijOn (residue a) (interlacingBox a) {w | (∀ j, 0 < w j) ∧ ∑ j, w j = 1} := by
  have hbox : interlacingBox a = {x | ∀ i, a i.castSucc < x i ∧ x i < a i.succ} := by
    ext x
    simp only [interlacingBox, Set.mem_univ_pi, Set.mem_Ioo, Set.mem_ofPred_eq]
  rw [hbox]
  exact (Lagrange.bijOn_nodalWeight_mul_eval_nodal_of_strictMono ha).congr fun x _ ↦
    funext fun j ↦ by rw [residue]

private theorem residue_pos (hx : x ∈ interlacingBox a) (j : Fin (n + 1)) : 0 < residue a x j :=
  ((bijOn_residue (strictMono_nodes_of_mem_interlacingBox hx)).mapsTo hx).1 j

private theorem sum_residue (hx : x ∈ interlacingBox a) : ∑ j, residue a x j = 1 :=
  ((bijOn_residue (strictMono_nodes_of_mem_interlacingBox hx)).mapsTo hx).2

/-- The residue at `a₀` is what the others are missing to `1`. -/
private theorem cons_one_sub_sum_residue_succ (hx : x ∈ interlacingBox a) :
    (Fin.cons (1 - ∑ i : Fin n, residue a x i.succ) fun i ↦ residue a x i.succ :
      Fin (n + 1) → ℝ) = residue a x := by
  rw [← sum_residue hx, Fin.sum_univ_succ, add_sub_cancel_right]
  exact Fin.cons_self_tail (residue a x)

/-- The residues at the nodes `a₁, …, aₙ` map the interlacing configurations bijectively onto the
open simplex: the residue at `a₀` is what is missing to `1`. -/
private theorem bijOn_residue_succ (ha : StrictMono a) :
    BijOn (fun x (i : Fin n) ↦ residue a x i.succ) (interlacingBox a)
      {w | (∀ i, 0 < w i) ∧ ∑ i, w i < 1} := by
  have htail : BijOn (fun (w : Fin (n + 1) → ℝ) (i : Fin n) ↦ w i.succ)
      {w | (∀ j, 0 < w j) ∧ ∑ j, w j = 1} {w | (∀ i, 0 < w i) ∧ ∑ i, w i < 1} := by
    refine InvOn.bijOn (f' := fun w ↦ Fin.cons (1 - ∑ i, w i) w) ⟨fun w hw ↦ ?_, fun w _ ↦ ?_⟩
      (fun w hw ↦ ⟨fun i ↦ hw.1 i.succ, ?_⟩) fun w hw ↦ ⟨?_, ?_⟩
    · refine funext (Fin.cases ?_ fun i ↦ Fin.cons_succ _ _ i)
      simp only [Fin.cons_zero, ← hw.2, Fin.sum_univ_succ, add_sub_cancel_right]
    · simp only [Fin.cons_succ]
    · simp only [← hw.2, Fin.sum_univ_succ w, lt_add_iff_pos_left, hw.1 0]
    · exact Fin.cases (by simpa using hw.2) fun i ↦ by simpa using hw.1 i
    · simp [Fin.sum_univ_succ]
  exact htail.comp (bijOn_residue ha)

/-- The Jacobian matrix of the residues. -/
private def residueJacobian (a : Fin (n + 1) → ℝ) (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  of fun i l ↦ -residue a x i.succ * (a i.succ + -x l)⁻¹

private theorem hasFDerivAt_residue (hx : x ∈ interlacingBox a) :
    HasFDerivAt (fun x (i : Fin n) ↦ residue a x i.succ)
      (residueJacobian a x).mulVecLin.toContinuousLinearMap x := by
  refine hasFDerivAt_pi'' fun i ↦ ?_
  simp only [residue_eq_prod]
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
  rw [residue_eq_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ l), ← sub_eq_add_neg]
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
  simp only [Finset.abs_prod, abs_neg, abs_mul, Finset.prod_mul_distrib, residue_eq_prod, abs_div]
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
    rw [← abs_of_pos (residue_pos hx j), residue_eq_prod, Finset.abs_prod]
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

/-- `TauCeti.abs_det_residueJacobian_mul` for the extended nonnegative integrands of the change of
variables, with Dirichlet's integrand in the residues at `a₁, …, aₙ`. -/
private theorem ofReal_abs_det_residueJacobian_mul (hx : x ∈ interlacingBox a)
    (s : Fin (n + 1) → ℝ) :
    ENNReal.ofReal |((residueJacobian a x).mulVecLin.toContinuousLinearMap).det| *
        ENNReal.ofReal ((1 - ∑ i : Fin n, residue a x i.succ) ^ (s 0 - 1) *
          ∏ i : Fin n, residue a x i.succ ^ (s i.succ - 1)) =
      ENNReal.ofReal (∏ i, ∏ j ∈ Finset.Ioi i, |a i - a j| ^ (s i + s j - 1))⁻¹ *
        ENNReal.ofReal (|(vandermonde x).det| * ∏ i, ∏ j, |x i - a j| ^ (s j - 1)) := by
  have h₀ : 1 - ∑ i : Fin n, residue a x i.succ = residue a x 0 :=
    congrFun (cons_one_sub_sum_residue_succ hx) 0
  have hdet : ((residueJacobian a x).mulVecLin.toContinuousLinearMap).det =
      (residueJacobian a x).det := by
    rw [ContinuousLinearMap.det, LinearMap.coe_toContinuousLinearMap, det_mulVecLin]
  rw [h₀, hdet, ← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul (by positivity),
    ← abs_det_residueJacobian_mul hx s, Fin.prod_univ_succ]

/-- **The Dixon–Anderson change of variables.** For nodes `a₀ < a₁ < ⋯ < aₙ`, the substitution of
the Lagrange weights `wⱼ = ∏ᵢ (aⱼ - xᵢ) / ∏_{k ≠ j} (aⱼ - aₖ)` turns the integral of the
Dixon–Anderson integrand times a function of the weights over the interlacing configurations
`a₀ < x₁ < a₁ < x₂ < ⋯ < xₙ < aₙ` into `∏_{i<j} |aᵢ - aⱼ| ^ (sᵢ + sⱼ - 1)` times the integral of
Dirichlet's integrand `∏ⱼ wⱼ ^ (sⱼ - 1)` times that function over the open simplex, in the
coordinates `w₁, …, wₙ`. -/
theorem lintegral_dixonAnderson_mul (ha : StrictMono a) (s : Fin (n + 1) → ℝ)
    (f : (Fin (n + 1) → ℝ) → ℝ≥0∞) :
    ∫⁻ x in Set.univ.pi fun i : Fin n ↦ Ioo (a i.castSucc) (a i.succ),
        ENNReal.ofReal (|(vandermonde x).det| * ∏ i, ∏ j, |x i - a j| ^ (s j - 1)) *
          f (fun j ↦ Lagrange.nodalWeight univ a j * (Lagrange.nodal univ x).eval (a j)) =
      ENNReal.ofReal (∏ i, ∏ j ∈ Finset.Ioi i, |a i - a j| ^ (s i + s j - 1)) *
        ∫⁻ w in {w : Fin n → ℝ | (∀ i, 0 < w i) ∧ ∑ i, w i < 1},
          ENNReal.ofReal ((1 - ∑ i, w i) ^ (s 0 - 1) * ∏ i, w i ^ (s i.succ - 1)) *
            f (Fin.cons (1 - ∑ i, w i) w) := by
  set K := ∏ i, ∏ j ∈ Finset.Ioi i, |a i - a j| ^ (s i + s j - 1)
  have hK : 0 < K := Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j hj ↦ Real.rpow_pos_of_pos
    (abs_pos.2 (sub_ne_zero.2 (ha.injective.ne (Finset.mem_Ioi.1 hj).ne))) _
  have hbox : MeasurableSet (interlacingBox a) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  have hres (x : Fin n → ℝ) : (fun j ↦ Lagrange.nodalWeight univ a j *
      (Lagrange.nodal univ x).eval (a j)) = residue a x := funext fun j ↦ by rw [residue]
  simp only [hres]
  rw [← interlacingBox]
  calc ∫⁻ x in interlacingBox a, ENNReal.ofReal (|(vandermonde x).det| *
        ∏ i, ∏ j, |x i - a j| ^ (s j - 1)) * f (residue a x)
      = ENNReal.ofReal K * ∫⁻ x in interlacingBox a, ENNReal.ofReal K⁻¹ *
          (ENNReal.ofReal (|(vandermonde x).det| * ∏ i, ∏ j, |x i - a j| ^ (s j - 1)) *
            f (residue a x)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_inv_of_pos hK,
          ENNReal.mul_inv_cancel_left (ENNReal.ofReal_pos.2 hK).ne' ENNReal.ofReal_ne_top]
    _ = ENNReal.ofReal K * ∫⁻ x in interlacingBox a,
          ENNReal.ofReal |((residueJacobian a x).mulVecLin.toContinuousLinearMap).det| *
            (ENNReal.ofReal ((1 - ∑ i : Fin n, residue a x i.succ) ^ (s 0 - 1) *
              ∏ i : Fin n, residue a x i.succ ^ (s i.succ - 1)) *
                f (Fin.cons (1 - ∑ i : Fin n, residue a x i.succ)
                  fun i ↦ residue a x i.succ)) := by
        refine congrArg _ (setLIntegral_congr_fun hbox fun x hx ↦ ?_)
        simp only [← mul_assoc, ofReal_abs_det_residueJacobian_mul hx s,
          cons_one_sub_sum_residue_succ hx, K]
    _ = _ := by
        rw [← (bijOn_residue_succ ha).image_eq,
          lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hbox
            (fun x hx ↦ (hasFDerivAt_residue hx).hasFDerivWithinAt) (bijOn_residue_succ ha).injOn]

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
  -- Dirichlet's integral, with `s₀` as the exponent of `1 - ∑ᵢ wᵢ`, over the open simplex.
  have hsimplex : {w : Fin n → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i ≤ 1} = coordinateSimplex (Fin n) :=
    (Set.ext (mem_coordinateSimplex (Fin n))).symm
  have hdir := lintegral_simplex_dirichlet (Fin.snoc (fun i ↦ s i.succ) (s 0) : Fin (n + 1) → ℝ)
    (Fin.lastCases (by simpa using hs 0) fun i ↦ by simpa using hs i.succ)
  simp only [Fin.prod_univ_castSucc, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
    at hdir
  have hprod : (∏ i : Fin n, Real.Gamma (s i.succ)) * Real.Gamma (s 0) = ∏ j, Real.Gamma (s j) := by
    rw [Fin.prod_univ_succ, mul_comm]
  have hsum : ∑ i : Fin n, s i.succ + s 0 = ∑ j, s j := by rw [Fin.sum_univ_succ, add_comm]
  rw [hprod, hsum, hsimplex,
    (convex_coordinateSimplex (Fin n)).restrict_eq_restrict_interior volume,
    interior_coordinateSimplex] at hdir
  have h := lintegral_dixonAnderson_mul ha s 1
  simp only [Pi.one_apply, mul_one] at h
  rw [h, hdir, mul_comm, ENNReal.ofReal_mul]
  exact div_nonneg (Finset.prod_nonneg fun j _ ↦ (Real.Gamma_pos_of_pos (hs j)).le)
    (Real.Gamma_pos_of_pos (Finset.sum_pos (fun j _ ↦ hs j) Finset.univ_nonempty)).le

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
