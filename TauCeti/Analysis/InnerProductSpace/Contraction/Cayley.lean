/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import TauCeti.Algebra.Ring.CayleyChart
import Mathlib.Algebra.Polynomial.Homogenize
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley
import TauCeti.Analysis.InnerProductSpace.Coercive
import TauCeti.Analysis.InnerProductSpace.Contraction.DiscAlgebra
import TauCeti.Analysis.Polynomial.AtInfinity

/-!
# Cayley transform and rational von Neumann inequality

For a bounded operator `A : E →L[𝕜] E` on a real or complex inner product space `E`
(`[RCLike 𝕜]`) with nonpositive numerical range (`∀ x, RCLike.re ⟪A x, x⟫_𝕜 ≤ 0`), the Cayley
transform `TauCeti.cayleyCoord (1 : E →L[𝕜] E) (-A) = (1 + A) * Ring.inverse (1 - A)` is a
contraction (`‖TauCeti.cayleyCoord 1 (-A)‖ ≤ 1`).

On a complex Hilbert space `H`, combining this contraction property with the disc-algebra form of
von Neumann's inequality (`ContinuousLinearMap.norm_discAlgebraCalculus_le`), we prove von
Neumann's inequality for rational functions of `A` bounded on the closed left half-plane
`{z : ℂ | z.re ≤ 0}`:
`‖Polynomial.aeval A p * Ring.inverse (Polynomial.aeval A q)‖ ≤ c` whenever `q` has no roots in
`{z | z.re ≤ 0}` and `‖p.eval z / q.eval z‖ ≤ c` there.

## Main statements

* `ContinuousLinearMap.norm_cayleyCoord_one_neg_le_one`: the Cayley transform
  `TauCeti.cayleyCoord 1 (-A)` is a contraction.
* `ContinuousLinearMap.norm_aeval_mul_ringInverse_le_of_re_inner_nonpos`: **von Neumann's inequality
  for rational functions of operators with nonpositive numerical range**.

## References

* J. von Neumann, *Eine Spektraltheorie für allgemeine Operatoren eines unitären Raumes*,
  Math. Nachr. **4** (1951), 258–281.
-/

public section

namespace ContinuousLinearMap

open Complex Filter Metric Polynomial Set TauCeti TauCeti.DiscAlgebra Topology
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

section Cayley

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- The Cayley transform `TauCeti.cayleyCoord 1 (-A) = (1 + A) * Ring.inverse (1 - A)` of a
bounded operator `A` with nonpositive numerical range is a contraction. -/
-- nolint: placement (Hilbert-space contraction theorem intentionally lives in Contraction/Cayley)
theorem norm_cayleyCoord_one_neg_le_one {A : E →L[𝕜] E}
    (hA : ∀ x : E, RCLike.re ⟪A x, x⟫_𝕜 ≤ 0) :
    ‖cayleyCoord (1 : E →L[𝕜] E) (-A)‖ ≤ 1 := by
  by_cases hu : IsUnit ((1 : E →L[𝕜] E) - A)
  · refine opNorm_le_bound _ zero_le_one fun y => ?_
    rw [one_mul]
    set x : E := Ring.inverse ((1 : E →L[𝕜] E) - A) y
    have hxy : ((1 : E →L[𝕜] E) - A) x = y := apply_ringInverse_apply hu y
    have hVy : cayleyCoord (1 : E →L[𝕜] E) (-A) y = ((1 : E →L[𝕜] E) + A) x := by
      rw [cayleyCoord_neg, mul_def, comp_apply]
    rw [hVy, ← hxy]
    have hadd : ‖((1 : E →L[𝕜] E) + A) x‖ ^ 2 =
        ‖x‖ ^ 2 + 2 * RCLike.re ⟪A x, x⟫_𝕜 + ‖A x‖ ^ 2 := by
      have h := norm_add_sq (𝕜 := 𝕜) (A x) x
      rw [add_apply, one_def, id_apply, add_comm]
      linarith
    have hsub : ‖((1 : E →L[𝕜] E) - A) x‖ ^ 2 =
        ‖x‖ ^ 2 - 2 * RCLike.re ⟪A x, x⟫_𝕜 + ‖A x‖ ^ 2 := by
      have h := norm_sub_sq (𝕜 := 𝕜) x (A x)
      have hre : RCLike.re ⟪x, A x⟫_𝕜 = RCLike.re ⟪A x, x⟫_𝕜 := by
        rw [← inner_conj_symm, RCLike.conj_re]
      rw [sub_apply, one_def, id_apply]
      linarith
    have hsq : ‖((1 : E →L[𝕜] E) + A) x‖ ^ 2 ≤ ‖((1 : E →L[𝕜] E) - A) x‖ ^ 2 := by
      linarith [hA x]
    nlinarith [norm_nonneg (((1 : E →L[𝕜] E) + A) x), norm_nonneg (((1 : E →L[𝕜] E) - A) x)]
  · rw [cayleyCoord_neg, Ring.inverse_non_unit _ hu, mul_zero, norm_zero]
    exact zero_le_one

end Cayley

section RationalVonNeumann

variable [CompleteSpace H]

/-- Homogenized Cayley-transformed polynomial `p.homogenize d` evaluated at `(X - 1, X + 1)`. -/
private noncomputable def cayleyPoly (d : ℕ) (p : ℂ[X]) : ℂ[X] :=
  MvPolynomial.aeval ![Polynomial.X - 1, Polynomial.X + 1] (p.homogenize d)

private theorem eval_cayleyPoly_eq (d : ℕ) (p : ℂ[X]) (ζ : ℂ) :
    (cayleyPoly d p).eval ζ = MvPolynomial.eval ![ζ - 1, ζ + 1] (p.homogenize d) := by
  rw [cayleyPoly, ← Polynomial.coe_evalRingHom, MvPolynomial.aeval_def, MvPolynomial.hom_eval₂]
  have hring : (Polynomial.evalRingHom ζ).comp (algebraMap ℂ ℂ[X]) = RingHom.id ℂ := by
    ext; simp
  have hvec : (fun i => Polynomial.evalRingHom ζ (![Polynomial.X - 1, Polynomial.X + 1] i)) =
      ![ζ - 1, ζ + 1] := by
    ext i; fin_cases i <;> simp
  rw [hring, hvec, MvPolynomial.eval₂_id]

private theorem eval_cayleyPoly_of_ne_neg_one {d : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ d)
    {ζ : ℂ} (hζ : ζ ≠ -1) :
    (cayleyPoly d p).eval ζ = (ζ + 1) ^ d * p.eval ((ζ - 1) / (ζ + 1)) := by
  have hζ1 : ζ + 1 ≠ 0 := by intro h; exact hζ (eq_neg_of_add_eq_zero_left h)
  rw [eval_cayleyPoly_eq, Polynomial.eval_homogenize hp ![ζ - 1, ζ + 1] hζ1, mul_comm]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]

private theorem eval_cayleyPoly_neg_one (d : ℕ) (p : ℂ[X]) :
    (cayleyPoly d p).eval (-1) = p.coeff d * (-2 : ℂ) ^ d := by
  rw [eval_cayleyPoly_eq, Polynomial.homogenize, map_sum,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_eq_single d]
  · simp [MvPolynomial.eval_monomial, Finsupp.prod_fintype, Fin.prod_univ_two]
    norm_num
  · intro k hk hkd
    have hlt : k < d := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hkd
    simp [MvPolynomial.eval_monomial, Finsupp.prod_fintype, Fin.prod_univ_two,
      zero_pow (Nat.sub_ne_zero_of_lt hlt)]
  · intro hd
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) hd

omit [CompleteSpace H] in
private theorem isUnit_two_clm : IsUnit (2 : H →L[ℂ] H) := by
  have h2 : (2 : H →L[ℂ] H) = algebraMap ℂ (H →L[ℂ] H) 2 := (map_ofNat _ 2).symm
  rw [h2]
  exact (IsUnit.mk0 (2 : ℂ) two_ne_zero).map (algebraMap ℂ (H →L[ℂ] H))

private theorem aeval_cayleyPoly_eq {A : H →L[ℂ] H}
    (hA : ∀ x : H, (⟪A x, x⟫_ℂ).re ≤ 0) {d : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ d) :
    Polynomial.aeval (R := ℂ) (cayleyCoord (1 : H →L[ℂ] H) (-A)) (cayleyPoly d p) =
      ((1 : H →L[ℂ] H) + cayleyCoord (1 : H →L[ℂ] H) (-A)) ^ d *
        Polynomial.aeval (R := ℂ) A p := by
  -- Use the involution `cayleyCoord 1 V = -A`, i.e., `A = (V - 1) * Ring.inverse (1 + V)`.
  set V : H →L[ℂ] H := cayleyCoord (1 : H →L[ℂ] H) (-A)
  have hu1 : IsUnit ((1 : H →L[ℂ] H) + (-A)) := by
    rw [← sub_eq_add_neg]
    exact isUnit_one_sub_of_re_inner_nonpos (𝕜 := ℂ) (fun x => by simpa using hA x)
  have hu : IsUnit ((1 : H →L[ℂ] H) + V) :=
    isUnit_one_add_cayleyCoord_one isUnit_two_clm (-A)
  have hAeq : A = (V - 1) * Ring.inverse (1 + V) := by
    have hinv := cayleyCoord_one_cayleyCoord_one isUnit_two_clm hu1
    have hneg : A = -cayleyCoord (1 : H →L[ℂ] H) V := by rw [hinv, neg_neg]
    rw [hneg, cayleyCoord_def, ← neg_mul, neg_sub]
  have hcomm_V : Commute (1 + V) (V - 1) := by
    simp only [Commute, SemiconjBy, mul_sub, sub_mul, add_mul, mul_add, one_mul, mul_one]; abel
  have hcomm_inv : Commute (1 + V) (Ring.inverse (1 + V)) := by
    rw [Commute, SemiconjBy, Ring.mul_inverse_cancel _ hu, Ring.inverse_mul_cancel _ hu]
  have hcomm_inv_V : Commute (Ring.inverse (1 + V)) (V - 1) := by
    refine hu.mul_left_cancel (hu.mul_right_cancel ?_)
    simp only [mul_assoc, Ring.inverse_mul_cancel _ hu, mul_one]
    rw [← mul_assoc, Ring.mul_inverse_cancel _ hu, one_mul, hcomm_V.eq]
  -- Induct on polynomials of degree `≤ d`.
  refine Polynomial.induction_with_natDegree_le
    (fun p => Polynomial.aeval (R := ℂ) V (cayleyPoly d p) =
      ((1 : H →L[ℂ] H) + V) ^ d * Polynomial.aeval (R := ℂ) A p) d ?_ ?_ ?_ p hp
  · simp [cayleyPoly]
  · intro k a _ hkd
    have hmon : cayleyPoly d (Polynomial.C a * Polynomial.X ^ k) =
        Polynomial.C a * (Polynomial.X - 1) ^ k * (Polynomial.X + 1) ^ (d - k) := by
      rw [Polynomial.C_mul_X_pow_eq_monomial, cayleyPoly, Polynomial.homogenize_monomial hkd,
        MvPolynomial.aeval_monomial]
      simp [Finsupp.prod_fintype, Fin.prod_univ_two, mul_assoc]
    rw [hmon]
    simp only [map_mul, map_pow, map_sub, map_add, Polynomial.aeval_C, Polynomial.aeval_X, map_one]
    rw [← mul_assoc ((1 + V) ^ d), (Algebra.commutes a ((1 + V) ^ d)).symm, mul_assoc, mul_assoc]
    congr 1
    rw [add_comm V 1, hAeq, hcomm_inv_V.symm.mul_pow]
    have h1 : (1 + V) ^ k * (Ring.inverse (1 + V)) ^ k = 1 := by
      rw [← hcomm_inv.mul_pow, Ring.mul_inverse_cancel _ hu, one_pow]
    have hpow : (1 + V) ^ d = (1 + V) ^ (d - k) * (1 + V) ^ k := by
      rw [← pow_add, tsub_add_cancel_of_le hkd]
    calc (V - 1) ^ k * (1 + V) ^ (d - k)
        = (1 + V) ^ (d - k) * (V - 1) ^ k := ((hcomm_V.pow_left (d - k)).pow_right k).symm
      _ = (1 + V) ^ (d - k) * (((1 + V) ^ k * (Ring.inverse (1 + V)) ^ k) * (V - 1) ^ k) := by
            rw [h1, one_mul]
      _ = (1 + V) ^ d * ((V - 1) ^ k * (Ring.inverse (1 + V)) ^ k) := by
            rw [hpow, mul_assoc, mul_assoc, ((hcomm_inv_V.pow_left k).pow_right k).eq]
  · intro p₁ p₂ _ _ hp₁ hp₂
    simp only [cayleyPoly, Polynomial.homogenize_add, map_add, mul_add] at hp₁ hp₂ ⊢
    rw [hp₁, hp₂]

/-- Given `p, q : ℂ[X]` with `p.natDegree ≤ q.natDegree`, `q` nonvanishing on `{z | z.re ≤ 0}`,
and `‖p(z) / q(z)‖ ≤ c` there, the Cayley-transformed rational function `cayleyPoly d p /
cayleyPoly d q` defines an element `G : discAlgebra 0 1` bounded by `c`. -/
private theorem exists_discAlgebra_cayleyRational {p q : ℂ[X]}
    (hdeg : p.natDegree ≤ q.natDegree) (hq : ∀ z : ℂ, z.re ≤ 0 → q.eval z ≠ 0)
    {c : ℝ} (hc : ∀ z : ℂ, z.re ≤ 0 → ‖p.eval z / q.eval z‖ ≤ c) :
    ∃ G : discAlgebra 0 1,
      (∀ ζ ∈ closedBall (0 : ℂ) 1, ‖DiscAlgebra.extend G ζ‖ ≤ c) ∧
      G * Polynomial.aeval (R := ℂ) (coord 0 1) (cayleyPoly q.natDegree q) =
        Polynomial.aeval (R := ℂ) (coord 0 1) (cayleyPoly q.natDegree p) := by
  have hq0 : q ≠ 0 := by rintro rfl; exact hq 0 (by simp) (by simp)
  set d : ℕ := q.natDegree
  set P : ℂ[X] := cayleyPoly d p
  set Q : ℂ[X] := cayleyPoly d q
  -- `Q` does not vanish anywhere on `closedBall 0 1`.
  have hQ_ne : ∀ ζ ∈ closedBall (0 : ℂ) 1, Q.eval ζ ≠ 0 := by
    intro ζ hζ
    by_cases hne : ζ = -1
    · subst hne
      rw [eval_cayleyPoly_neg_one]
      exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hq0) (pow_ne_zero d (by norm_num))
    · have hζ1 : ζ + 1 ≠ 0 := by intro h; exact hne (eq_neg_of_add_eq_zero_left h)
      rw [eval_cayleyPoly_of_ne_neg_one (d := d) (p := q) le_rfl hne]
      have hnorm : ‖ζ‖ ≤ 1 := by simpa [mem_closedBall, dist_eq_norm] using hζ
      exact mul_ne_zero (pow_ne_zero d hζ1)
        (hq _ (Complex.re_sub_one_div_add_one_nonpos_of_norm_le_one hnorm))
  set g : ℂ → ℂ := fun ζ => P.eval ζ / Q.eval ζ
  have hg_cont : ContinuousOn g (closedBall 0 1) :=
    P.continuous.continuousOn.div Q.continuous.continuousOn hQ_ne
  have hg_diff : DifferentiableOn ℂ g (ball 0 1) :=
    P.differentiable.differentiableOn.div Q.differentiable.differentiableOn
      fun ζ hζ => hQ_ne ζ (ball_subset_closedBall hζ)
  have hg_eq : ∀ {ζ : ℂ}, ζ ≠ -1 →
      g ζ = p.eval ((ζ - 1) / (ζ + 1)) / q.eval ((ζ - 1) / (ζ + 1)) := by
    intro ζ hne
    have hζ1 : ζ + 1 ≠ 0 := by intro h; exact hne (eq_neg_of_add_eq_zero_left h)
    simp only [g, P, Q]
    rw [eval_cayleyPoly_of_ne_neg_one (d := d) (p := p) hdeg hne,
      eval_cayleyPoly_of_ne_neg_one (d := d) (p := q) le_rfl hne]
    exact mul_div_mul_left _ _ (pow_ne_zero d hζ1)
  have hbound : ∀ ζ ∈ closedBall (0 : ℂ) 1, ζ ≠ -1 → ‖g ζ‖ ≤ c := fun ζ hζ hne => by
    rw [hg_eq hne]
    have hnorm : ‖ζ‖ ≤ 1 := by simpa [mem_closedBall, dist_eq_norm] using hζ
    exact hc _ (Complex.re_sub_one_div_add_one_nonpos_of_norm_le_one hnorm)
  refine ⟨DiscAlgebra.of 0 1 g hg_cont hg_diff, fun ζ hζ => ?_, ?_⟩
  · -- Pointwise bound `‖g ζ‖ ≤ c` on `closedBall 0 1` via continuity on `closure (ball 0 1)`.
    rw [DiscAlgebra.extend_of g hg_cont hg_diff hζ]
    by_cases hne : ζ = -1
    · subst hne
      exact le_on_closure (s := ball (0 : ℂ) 1)
        (fun w hw => hbound w (ball_subset_closedBall hw) (by rintro rfl; simp at hw))
        (by rw [closure_ball _ one_ne_zero]; exact hg_cont.norm)
        continuousOn_const (by rw [closure_ball _ one_ne_zero]; simp)
    · exact hbound ζ hζ hne
  · refine DiscAlgebra.ext fun ζ hζ => ?_
    rw [extend_mul, Pi.mul_apply, DiscAlgebra.extend_of g hg_cont hg_diff hζ,
      extend_aeval_coord Q hζ, extend_aeval_coord P hζ]
    exact div_mul_cancel₀ _ (hQ_ne ζ hζ)

/-- The closed left half-plane `{z : ℂ | z.re ≤ 0}` is unbounded. -/
private theorem not_isBounded_setOf_re_nonpos : ¬ Bornology.IsBounded {z : ℂ | z.re ≤ 0} := by
  intro hb
  obtain ⟨R, hR⟩ := hb.subset_ball 0
  have hmem : (-((max R 0 + 1 : ℝ) : ℂ)) ∈ {z : ℂ | z.re ≤ 0} := by
    simp only [Set.mem_ofPred_eq, Complex.neg_re, Complex.ofReal_re]
    linarith [le_max_right R 0]
  have hlt : ‖(-((max R 0 + 1 : ℝ) : ℂ))‖ < R := by
    simpa [mem_ball, dist_eq_norm] using hR hmem
  rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (by linarith [le_max_right R 0])] at hlt
  linarith [le_max_left R 0]

/-- **Von Neumann's inequality for rational functions of operators with nonpositive numerical
range.** Let `A : H →L[ℂ] H` be a bounded operator on a complex Hilbert space with
`∀ x, (⟪A x, x⟫_ℂ).re ≤ 0`, and let `p, q : ℂ[X]` be complex polynomials such that `q` has no
roots in `{z : ℂ | z.re ≤ 0}` and `‖p.eval z / q.eval z‖ ≤ c` for all `z` with `z.re ≤ 0`.
Then `‖Polynomial.aeval A p * Ring.inverse (Polynomial.aeval A q)‖ ≤ c`. -/
theorem norm_aeval_mul_ringInverse_le_of_re_inner_nonpos
    {A : H →L[ℂ] H} (hA : ∀ x : H, (⟪A x, x⟫_ℂ).re ≤ 0)
    (p q : ℂ[X]) (hq : ∀ z : ℂ, z.re ≤ 0 → q.eval z ≠ 0)
    {c : ℝ} (hc : ∀ z : ℂ, z.re ≤ 0 → ‖p.eval z / q.eval z‖ ≤ c) :
    ‖Polynomial.aeval (R := ℂ) A p * Ring.inverse (Polynomial.aeval (R := ℂ) A q)‖ ≤ c := by
  by_cases hp : p = 0
  · subst hp
    simpa using (norm_nonneg _).trans (hc 0 (by simp))
  have hq0 : q ≠ 0 := by
    rintro rfl
    exact hq 0 (by simp) (by simp)
  have hdeg : p.natDegree ≤ q.natDegree :=
    Polynomial.natDegree_le_of_forall_norm_eval_div_le hq0 not_isBounded_setOf_re_nonpos
      fun z hz => hc z hz
  obtain ⟨G, hG_bound, hG_mul⟩ := exists_discAlgebra_cayleyRational hdeg hq hc
  set V : H →L[ℂ] H := cayleyCoord (1 : H →L[ℂ] H) (-A)
  have hV : ‖V‖ ≤ 1 := norm_cayleyCoord_one_neg_le_one hA
  have hcalc_mul : discAlgebraCalculus V hV G *
      Polynomial.aeval (R := ℂ) V (cayleyPoly q.natDegree q) =
      Polynomial.aeval (R := ℂ) V (cayleyPoly q.natDegree p) := by
    rw [← discAlgebraCalculus_aeval_coord hV, ← discAlgebraCalculus_aeval_coord hV, ← map_mul,
      hG_mul]
  rw [aeval_cayleyPoly_eq hA le_rfl, aeval_cayleyPoly_eq hA hdeg] at hcalc_mul
  have hcomm_G : Commute (discAlgebraCalculus V hV G) ((1 : H →L[ℂ] H) + V) := by
    have h1V : (1 : H →L[ℂ] H) + V = discAlgebraCalculus V hV (1 + coord 0 1) := by simp
    rw [h1V, Commute, SemiconjBy, ← map_mul, ← map_mul, mul_comm]
  have huV : IsUnit ((1 : H →L[ℂ] H) + V) :=
    isUnit_one_add_cayleyCoord_one isUnit_two_clm (-A)
  have hcancel : discAlgebraCalculus V hV G * Polynomial.aeval (R := ℂ) A q =
      Polynomial.aeval (R := ℂ) A p := by
    refine (huV.pow q.natDegree).mul_left_cancel ?_
    rw [← mul_assoc, ← (hcomm_G.pow_right q.natDegree).eq, mul_assoc]
    exact hcalc_mul
  have hG_eq : discAlgebraCalculus V hV G =
      Polynomial.aeval (R := ℂ) A p * Ring.inverse (Polynomial.aeval (R := ℂ) A q) := by
    rw [← hcancel, mul_assoc, Ring.mul_inverse_cancel _ (isUnit_aeval_of_re_inner_nonpos hA q hq),
      mul_one]
  rw [← hG_eq]
  exact norm_discAlgebraCalculus_le_of_forall_norm_le hV G hG_bound

end RationalVonNeumann

end ContinuousLinearMap
