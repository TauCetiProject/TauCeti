/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.MvPolynomial.GenericLine
public import TauCeti.Analysis.Analytic.Order

/-!
# Ambient order from Puiseux root contacts

If a plane polynomial splits after `y = a 0 + t ^ N` into analytic roots `r i t`, with
a nonvanishing analytic leading factor, its ambient order at a specified point is computed
by their contact orders with the second coordinate of that point:

`N * order(p, a) = ∑ i, min N (analyticOrderAt (r i · - a 1) 0)`.

The formula includes repeated roots and branches identically zero. It differs from
the multiplicity in the vertical fiber: for `z² - y`, the fiber has multiplicity two
at zero but the ambient order is one. Generic lines avoid cancellation at roots
whose contact order equals the ramification exponent. This is the transverse-slice
calculation used to recover ambient order on root sections from ramified splittings.

## References

S. McCallum, A. Parusiński, L. Paunescu, *Validity proof of Lazard's method for CAD
construction*, Journal of Symbolic Computation 92 (2019), Section 4.
-/

public section

open Filter Topology MvPolynomial

namespace MvPolynomial

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {ι : Type*} [Fintype ι]

/-- The leading factor `u` of a Puiseux splitting is analytic at `0`, whether or not the roots are:
near `0` it is the coefficient of `z ^ card ι` in `p (a 0 + t ^ N, z)`, a polynomial in `t`. -/
private theorem analyticAt_of_eval_eq_mul_prod (p : MvPolynomial (Fin 2) 𝕜) (a : Fin 2 → 𝕜)
    {N : ℕ} {r : ι → 𝕜 → 𝕜} {u : 𝕜 → 𝕜}
    (hsplit : ∀ᶠ t in 𝓝 (0 : 𝕜), ∀ z : 𝕜,
      eval ![a 0 + t ^ N, z] p = u t * ∏ i, (z - r i t)) : AnalyticAt 𝕜 u 0 := by
  let P : Polynomial (Polynomial 𝕜) :=
    aeval ![Polynomial.C (Polynomial.C (a 0) + Polynomial.X ^ N), Polynomial.X] p
  have hP (t z : 𝕜) : (P.map (Polynomial.evalRingHom t)).eval z = eval ![a 0 + t ^ N, z] p := by
    clear hsplit
    induction p using MvPolynomial.induction_on with
    | C c => simp [P, Polynomial.algebraMap_apply]
    | add p q hp hq => simp_all [P]
    | mul_X p i hp => fin_cases i <;> simp_all [P]
  refine (analyticAt_id.aeval_polynomial (P.coeff (Fintype.card ι))).congr ?_
  filter_upwards [hsplit] with t ht
  have hmap : P.map (Polynomial.evalRingHom t) =
      Polynomial.C (u t) * ∏ i, (Polynomial.X - Polynomial.C (r i t)) :=
    Polynomial.funext fun z ↦ by simp [hP, ht, Polynomial.eval_prod]
  have hlead : (∏ i, (Polynomial.X - Polynomial.C (r i t))).coeff (Fintype.card ι) = 1 := by
    have h := (Polynomial.monic_prod_X_sub_C (r · t) Finset.univ).coeff_natDegree
    rwa [Polynomial.natDegree_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C (r i t),
      Finset.sum_congr rfl fun i _ ↦ Polynomial.natDegree_X_sub_C (r i t), Finset.sum_const,
      Finset.card_univ, smul_eq_mul, mul_one] at h
  have hcoeff := congrArg (fun q : Polynomial 𝕜 ↦ q.coeff (Fintype.card ι)) hmap
  simpa [Polynomial.coeff_C_mul, hlead, Polynomial.aeval_def] using hcoeff

/-- An analytic Puiseux splitting computes the ambient order of a plane polynomial
from the contact orders of all root labels with the second coordinate of the point.
The leading factor `u` is only assumed nonzero at `0`: the splitting makes it analytic there. Root
labels may repeat or vanish identically. -/
theorem orderAt_mul_eq_sum_min_of_puiseux (p : MvPolynomial (Fin 2) 𝕜) (a : Fin 2 → 𝕜)
    {N : ℕ} {r : ι → 𝕜 → 𝕜} {u : 𝕜 → 𝕜}
    (hr : ∀ i, AnalyticAt 𝕜 (r i) 0) (hu0 : u 0 ≠ 0)
    (hsplit : ∀ᶠ t in 𝓝 (0 : 𝕜), ∀ z : 𝕜,
      eval ![a 0 + t ^ N, z] p = u t * ∏ i, (z - r i t)) :
    p.orderAt a * N = ∑ i, min (N : ℕ∞) (analyticOrderAt (fun t ↦ r i t - a 1) 0) := by
  classical
  rcases N.eq_zero_or_pos with rfl | hN
  · simp
  have hu : AnalyticAt 𝕜 u 0 := analyticAt_of_eval_eq_mul_prod p a hsplit
  have hp : p ≠ 0 := by
    intro hp
    -- A point `z` of the fiber over `0` that is not a root.
    obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset
      (Finset.univ.image fun i ↦ r i 0)
    have hprod : ∏ i, (z - r i 0) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ ↦ by
      apply sub_ne_zero.2
      intro heq
      exact hz (Finset.mem_image.2 ⟨i, Finset.mem_univ _, heq.symm⟩)
    have := hsplit.self_of_nhds z
    simp only [hp, map_zero, zero_pow hN.ne'] at this
    exact mul_ne_zero hu0 hprod this.symm
  choose b hb using fun i ↦
    TauCeti.exists_analyticOrderAt_monomial_sub_eq_min (fun t ↦ r i t - a 1) N
  obtain ⟨c, hc, horder⟩ := p.exists_analyticOrderAt_eval_finTwo_eq hp a
    (insert 0 (Finset.univ.image b))
  have hc0 : c ≠ 0 := fun h ↦ hc (by simp [h])
  have hcb (i : ι) : c ≠ b i := fun h ↦ hc (by simp [h])
  have hline : AnalyticAt 𝕜 (fun t : 𝕜 ↦ eval ![a 0 + t, a 1 + c * t] p) 0 := by
    have hcoord (i : Fin 2) : AnalyticAt 𝕜 (fun t : 𝕜 ↦ ![a 0 + t, a 1 + c * t] i) 0 := by
      fin_cases i
      · exact analyticAt_const.add analyticAt_id
      · exact analyticAt_const.add (analyticAt_const.mul analyticAt_id)
    simpa only [aeval_eq_eval] using AnalyticAt.aeval_mvPolynomial hcoord p
  have hram := TauCeti.analyticOrderAt_comp_pow_zero hline hN
  have hfactor : analyticOrderAt (fun t : 𝕜 ↦ eval ![a 0 + t ^ N, a 1 + c * t ^ N] p) 0 =
      ∑ i, min (N : ℕ∞) (analyticOrderAt (fun t ↦ r i t - a 1) 0) := by
    have heq : (fun t : 𝕜 ↦ eval ![a 0 + t ^ N, a 1 + c * t ^ N] p) =ᶠ[𝓝 0]
        (fun t ↦ u t * ∏ i, (c * t ^ N - (r i t - a 1))) :=
      hsplit.mono fun t ht ↦ by
        simpa only [sub_sub_eq_add_sub, add_comm] using ht (a 1 + c * t ^ N)
    have hprodA : AnalyticAt 𝕜 (fun t : 𝕜 ↦ ∏ i, (c * t ^ N - (r i t - a 1))) 0 :=
      Finset.analyticAt_fun_prod Finset.univ fun i _ ↦
        (analyticAt_const.mul (analyticAt_id.pow N)).sub ((hr i).sub analyticAt_const)
    have hmul := analyticOrderAt_mul hu hprodA
    simp only [Pi.mul_def] at hmul
    rw [analyticOrderAt_congr heq, hmul, hu.analyticOrderAt_eq_zero.2 hu0, zero_add]
    have hprod := TauCeti.analyticOrderAt_prod
      (s := Finset.univ) (F := fun i t ↦ c * t ^ N - (r i t - a 1))
      (fun i _ ↦ (analyticAt_const.mul (analyticAt_id.pow N)).sub ((hr i).sub analyticAt_const))
    simp only [Finset.prod_fn] at hprod
    rw [hprod]
    exact Finset.sum_congr rfl fun i _ ↦ hb i c hc0 (hcb i)
  rw [horder] at hram
  exact hram.symm.trans hfactor

end MvPolynomial
