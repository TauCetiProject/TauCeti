/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Cusp.Shift
public import TauCeti.NumberTheory.ModularForms.Derivative.Cofactor
public import TauCeti.NumberTheory.ModularForms.ModularCovariantDifferentialEquations.CuspIndicial
public import TauCeti.NumberTheory.ModularForms.QExpansion.Laurent
import TauCeti.Analysis.Calculus.ContDiff.Matrix
import TauCeti.Analysis.Complex.Basic
import TauCeti.Analysis.Complex.Periodic.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.IdentityTheorem

/-!
# Laurent expansions of monic Serre coefficients at width one

For holomorphic components with shifted cusp germs, each signed cofactor has the same
exponential factor, including the last cofactor (the modular Wronskian). It cancels in
the monic coefficients. Only the remaining analytic determinants enter Laurent division,
even for nonreal shifts or coincident leading exponents.

We use the last-row convention of `TauCeti.cofactorCoeff` for the operator in T. Gannon,
*The theory of vector-valued modular forms for the modular group*, arXiv:1310.4458v1,
§2.4, Lemma 2.2(b), equation (16). The cusp expansion uses `shiftedSerreCuspGerm`.
Analytic continuation in the upper half-plane turns the slit-plane identities for these
germs into identities at every sufficiently large height.
-/

public noncomputable section

open Filter UpperHalfPlane Function.Periodic
open scoped Topology Manifold

namespace TauCeti.ModularCovariantDifferentialEquations

open TauCeti.UpperHalfPlane

/-- On the logarithmic lift, the integer and complex shifts combine into one exponential. -/
theorem cuspPrefactor_eq_qParam (n : ℤ) (r : ℂ) {q : ℂ} (hq : q ≠ 0) :
    cuspPrefactor n r q = qParam 1 (((n : ℂ) + r) * invQParam 1 q) := by
  rw [cuspPrefactor_def, add_mul, TauCeti.Periodic.qParam_add, mul_comm]
  congr 1
  · have h := TauCeti.Periodic.qParam_zpow (h := 1) (invQParam 1 q) n
    rw [qParam_right_inv one_ne_zero hq] at h
    rw [h, qParam, ← mul_assoc]
  · simp [qParam, mul_assoc]

private theorem eventuallyEq_lift_of_isCuspRep {n : ℤ} {r : ℂ} {f : ℍ → ℂ} {v : ℂ → ℂ}
    {q : ℂ} (hq : q ∈ Complex.slitPlane) (h : ∀ᶠ z in 𝓝 q, IsCuspRep n r f v z) :
    f ∘ ofComplex =ᶠ[𝓝 (invQParam 1 q)] complexShiftCuspPullback 1 (n + r) v := by
  rw [← map_invQParam_nhds 1 one_ne_zero hq, eventuallyEq_map]
  filter_upwards [h, eventually_ne_nhds (Complex.slitPlane_ne_zero hq)] with z hz hz0
  rw [isCuspRep_iff, cuspFunction_of_ne_zero hz0, cuspPrefactor_eq_qParam n r hz0] at hz
  simp only [Function.comp_apply, complexShiftCuspPullback_apply, qParam_right_inv one_ne_zero hz0,
    hz]

/-- A shifted analytic representation on the slit disc determines the holomorphic function
on a whole high half-plane. In particular no choice of logarithm is needed on that half-plane. -/
theorem eventuallyEq_complexShiftCuspPullback_of_isCuspRep {n : ℤ} {r : ℂ} {f : ℍ → ℂ}
    {v : ℂ → ℂ} (hf : MDiff f) (hv : AnalyticAt ℂ v 0)
    (h : ∀ᶠ q in 𝓝[≠] (0 : ℂ), q ∈ Complex.slitPlane → IsCuspRep n r f v q) :
    f =ᶠ[atImInfty] fun τ ↦ complexShiftCuspPullback 1 (n + r) v τ := by
  obtain ⟨R, hR⟩ := (atImInfty_mem _).mp ((tendsto_qParam_atImInfty zero_lt_one).eventually
    (hv.eventually_analyticAt.filter_mono nhdsWithin_le_nhds))
  let S := {z : ℂ | max R 0 < z.im}
  have hleft : AnalyticOnNhd ℂ (f ∘ ofComplex) S := by
    intro z hz
    exact (UpperHalfPlane.mdifferentiable_iff.mp hf).analyticAt
      (isOpen_upperHalfPlaneSet.mem_nhds (lt_of_le_of_lt (le_max_right R 0) hz))
  have hright : AnalyticOnNhd ℂ (complexShiftCuspPullback 1 (n + r) v) S := by
    intro z hz
    simp only [S, Set.mem_ofPred, max_lt_iff] at hz
    obtain ⟨hzR, hz0⟩ := hz
    have ha : AnalyticAt ℂ v (qParam 1 z) := hR ⟨z, hz0⟩ hzR.le
    rw [funext (complexShiftCuspPullback_apply 1 (n + r) v)]
    have hq := (differentiable_qParam (h := 1)).analyticAt
    have hm : AnalyticAt ℂ (fun z : ℂ ↦ (n + r) * z) z := analyticAt_const.mul analyticAt_id
    exact ((hq _).comp hm).mul (ha.comp (hq _))
  -- Choose a positive real parameter so its lift has an open neighbourhood of agreement.
  have ht := Complex.tendsto_ofReal_nhdsGT_nhdsNE 0
  have hhigh : ∀ᶠ q in 𝓝[≠] (0 : ℂ), invQParam 1 q ∈ S :=
    (invQParam_tendsto zero_lt_one).eventually (preimage_mem_comap (Ioi_mem_atTop _))
  have hpos : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  obtain ⟨x, hx, hxS, hxnear⟩ := (hpos.and
    (ht.eventually (hhigh.and (eventually_nhdsNE_eventually_nhds_iff.mpr h)))).exists
  have hslit := Complex.ofReal_mem_slitPlane.mpr hx
  have heq := eventuallyEq_lift_of_isCuspRep hslit (hxnear.mp
    ((Complex.isOpen_slitPlane.eventually_mem hslit).mono fun _ hz himp ↦ himp hz))
  have hall := hleft.eqOn_of_preconnected_of_eventuallyEq hright
    (convex_halfSpace_im_gt _).isPreconnected hxS heq
  refine (atImInfty_mem _).mpr ⟨max R 0 + 1, fun τ hτ ↦ ?_⟩
  simpa only [Set.mem_ofPred, Function.comp_apply, ofComplex_apply] using
    hall (x := (τ : ℂ)) (lt_of_lt_of_le (lt_add_one _) hτ)

/-- Every changing-weight iterate keeps the actual shift of the component on a high
half-plane, with analytic factor given by the shifted Serre recurrence. -/
theorem HasShiftedCuspGerm.eventuallyEq_serreIter {n : ℤ} {r : ℂ} {f : ℍ → ℂ} {v : ℂ → ℂ}
    (h : HasShiftedCuspGerm n r f v) (hf : MDiff f) (k : ℤ) (j : ℕ) :
    serreIter k j f =ᶠ[atImInfty] fun τ ↦
      complexShiftCuspPullback 1 (n + r) (shiftedSerreCuspGerm k n r v j) τ :=
  eventuallyEq_complexShiftCuspPullback_of_isCuspRep (mdifferentiable_serreIter hf k j)
    (analyticAt_shiftedSerreCuspGerm_zero ((hasShiftedCuspGerm_iff ..).mp h).1 j)
    (h.eventually_isCuspRep_shiftedSerreCuspGerm k j)

variable {s : ℕ}

/-- The signed minor after extracting the exponential factor from every row. The last
index gives the denominator of the monic coefficients, with the same row factors removed. -/
def cofactorCuspGerm (k : ℤ) (n : Fin s → ℤ) (r : Fin s → ℂ) (v : Fin s → ℂ → ℂ)
    (l : Fin (s + 1)) (q : ℂ) : ℂ :=
  (-1) ^ (s + l : ℕ) * (Matrix.of fun i t : Fin s ↦
    shiftedSerreCuspGerm k (n i) (r i) (v i) (l.succAbove t) q).det

theorem cofactorCuspGerm_apply (k : ℤ) (n : Fin s → ℤ) (r : Fin s → ℂ) (v : Fin s → ℂ → ℂ)
    (l : Fin (s + 1)) (q : ℂ) :
    cofactorCuspGerm k n r v l q = (-1) ^ (s + l : ℕ) * (Matrix.of fun i t : Fin s ↦
      shiftedSerreCuspGerm k (n i) (r i) (v i) (l.succAbove t) q).det := (rfl)

variable {F : Fin s → ℍ → ℂ} {n : Fin s → ℤ} {r : Fin s → ℂ} {v : Fin s → ℂ → ℂ}

/-- After removing the shifts, every cofactor is analytic at the cusp. -/
theorem analyticAt_cofactorCuspGerm (hv : ∀ i, AnalyticAt ℂ (v i) 0)
    (k : ℤ) (n : Fin s → ℤ) (r : Fin s → ℂ) (l : Fin (s + 1)) :
    AnalyticAt ℂ (cofactorCuspGerm k n r v l) 0 := by
  rw [funext (cofactorCuspGerm_apply k n r v l)]
  refine analyticAt_const.mul (AnalyticAt.matrix_det (M := fun q ↦ Matrix.of fun i t : Fin s ↦
    shiftedSerreCuspGerm k (n i) (r i) (v i) (l.succAbove t) q) ?_)
  exact fun i t ↦ analyticAt_shiftedSerreCuspGerm_zero (hv i) _

/-- Every omitted column gives the same product of row factors, independent of its order. -/
theorem eventuallyEq_cofactorCoeff (hF : ∀ i, MDiff (F i))
    (hg : ∀ i, HasShiftedCuspGerm (n i) (r i) (F i) (v i)) (k : ℤ) (l : Fin (s + 1)) :
    cofactorCoeff k F l =ᶠ[atImInfty] fun τ ↦
      (∏ i, qParam 1 (((n i : ℂ) + r i) * τ)) * cofactorCuspGerm k n r v l (qParam 1 τ) := by
  have hj : ∀ᶠ τ in atImInfty, ∀ i t : Fin s,
      serreIter k (l.succAbove t) (F i) τ =
        complexShiftCuspPullback 1 (n i + r i)
          (shiftedSerreCuspGerm k (n i) (r i) (v i) (l.succAbove t)) τ :=
    eventually_all.mpr fun i ↦ eventually_all.mpr fun t ↦
      (hg i).eventuallyEq_serreIter (hF i) k _
  filter_upwards [hj] with τ hτ
  rw [cofactorCoeff_apply, cofactorCuspGerm_apply, mul_left_comm]
  simp_rw [hτ, complexShiftCuspPullback_apply]
  rw [← Matrix.det_mul_column]
  simp only [Matrix.of_apply]

/-- The ratio of two cofactors is the pullback of a ratio of analytic determinants.
This identity uses pointwise division, including the convention at zeros. -/
theorem eventuallyEq_cofactorCoeff_div (hF : ∀ i, MDiff (F i))
    (hg : ∀ i, HasShiftedCuspGerm (n i) (r i) (F i) (v i)) (k : ℤ) (l m : Fin (s + 1)) :
    cofactorCoeff k F l / cofactorCoeff k F m =ᶠ[atImInfty]
      fun τ ↦ (cofactorCuspGerm k n r v l / cofactorCuspGerm k n r v m) (qParam 1 τ) := by
  filter_upwards [eventuallyEq_cofactorCoeff hF hg k l,
    eventuallyEq_cofactorCoeff hF hg k m] with τ hl hm
  rw [Pi.div_apply, Pi.div_apply, hl, hm, mul_div_mul_left _ _ (Finset.prod_ne_zero_iff.mpr
    fun _ _ ↦ qParam_ne_zero _)]

/-- A nonzero cofactor has no zeros sufficiently high in the upper half-plane. The
analytic determinant may vanish at zero, but only to finite order. -/
theorem eventually_ne_zero_cofactorCoeff (hF : ∀ i, MDiff (F i))
    (hg : ∀ i, HasShiftedCuspGerm (n i) (r i) (F i) (v i)) {k : ℤ} {l : Fin (s + 1)}
    (hne : cofactorCoeff k F l ≠ 0) :
    ∀ᶠ τ in atImInfty, cofactorCoeff k F l τ ≠ 0 := by
  have ha := analyticAt_cofactorCuspGerm (fun i ↦ ((hasShiftedCuspGerm_iff ..).mp (hg i)).1)
    k n r l
  have heq := eventuallyEq_cofactorCoeff hF hg k l
  have ht := tendsto_qParam_atImInfty zero_lt_one
  rcases ha.eventually_eq_zero_or_eventually_ne_zero with hz | hz
  · refine (hne (eq_of_eventuallyEq_atImInfty
      ((UpperHalfPlane.mdifferentiable_iff.mp (mdifferentiable_cofactorCoeff hF k l)).analyticOnNhd
        isOpen_upperHalfPlaneSet) analyticOnNhd_const ?_)).elim
    filter_upwards [heq, ht.eventually (hz.filter_mono nhdsWithin_le_nhds)] with τ hτ hq
    rw [hτ, hq, mul_zero, Pi.zero_apply]
  · filter_upwards [heq, ht.eventually hz] with τ hτ hq
    rw [hτ]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ qParam_ne_zero _) hq

variable (hF : ∀ i, MDiff (F i)) (hg : ∀ i, HasShiftedCuspGerm (n i) (r i) (F i) (v i))
include hF hg

/-- The actual width-one cusp function of the quotient agrees on a punctured neighbourhood
of zero with the quotient of the two signed analytic germs. -/
theorem eventuallyEq_cuspFunction_cofactorCoeff_div (k : ℤ) (l m : Fin (s + 1)) :
    cuspFunction 1 (cofactorCoeff k F l / cofactorCoeff k F m) =ᶠ[𝓝[≠] 0]
      cofactorCuspGerm k n r v l / cofactorCuspGerm k n r v m := by
  have ht := tendsto_comap_im_ofComplex.comp (invQParam_tendsto zero_lt_one)
  refine EventuallyEq.trans ?_ (cuspFunction_comp_qParam_eventuallyEq_nhdsNE zero_lt_one)
  filter_upwards [self_mem_nhdsWithin, ht.eventually (eventuallyEq_cofactorCoeff_div hF hg k l m)]
    with q hq heq
  rw [cuspFunction_of_ne_zero hq, cuspFunction_of_ne_zero hq]
  exact heq

/-- Monic Serre coefficients are meromorphic at the width-one cusp, without any
noncancellation assumption on the leading terms of the Wronskian. -/
theorem meromorphicAt_cuspFunction_cofactorCoeff_div_modularWronskian (k : ℤ)
    (l : Fin (s + 1)) :
    MeromorphicAt (cuspFunction 1 (cofactorCoeff k F l / modularWronskian k F)) 0 := by
  have ha := analyticAt_cofactorCuspGerm (fun i ↦ ((hasShiftedCuspGerm_iff ..).mp (hg i)).1)
    k n r
  have heq := eventuallyEq_cuspFunction_cofactorCoeff_div hF hg k l (Fin.last s)
  rw [cofactorCoeff_last] at heq
  exact ((ha l).meromorphicAt.div (ha _).meromorphicAt).congr heq.symm

/-- The Laurent expansion of a monic coefficient is the quotient of two ordinary power
series, obtained from the analytic signed minors after removing the common shifts. -/
theorem laurentQExpansion_cofactorCoeff_div_modularWronskian (k : ℤ) (l : Fin (s + 1)) :
    laurentQExpansion 1 (cofactorCoeff k F l / modularWronskian k F) =
      (qExpansion 1 (fun τ ↦ cofactorCuspGerm k n r v l (qParam 1 τ)) : LaurentSeries ℂ) /
        (qExpansion 1 (fun τ ↦ cofactorCuspGerm k n r v (Fin.last s) (qParam 1 τ)) :
          LaurentSeries ℂ) := by
  let G := fun j (τ : ℍ) ↦ cofactorCuspGerm k n r v j (qParam 1 τ)
  have ha (j) : AnalyticAt ℂ (cuspFunction 1 (G j)) 0 := by
    have hj := analyticAt_cofactorCuspGerm (fun i ↦ ((hasShiftedCuspGerm_iff ..).mp (hg i)).1)
      k n r j
    exact hj.congr (cuspFunction_comp_qParam_eventuallyEq zero_lt_one hj.continuousAt).symm
  have heq := eventuallyEq_cofactorCoeff_div hF hg k l (Fin.last s)
  rw [cofactorCoeff_last] at heq
  have hdiv : cofactorCoeff k F l / modularWronskian k F =ᶠ[atImInfty] G l / G (Fin.last s) := heq
  rw [laurentQExpansion_eq_of_eventuallyEq zero_lt_one hdiv,
    laurentQExpansion_div (ha _).meromorphicAt (ha _).meromorphicAt,
    laurentQExpansion_of_analyticAt (ha _), laurentQExpansion_of_analyticAt (ha _)]

/-- The Laurent series converges to the actual cofactor quotient at all sufficiently
large heights. No periodicity assumption on the individual components is required. -/
theorem hasSum_laurentQExpansion_cofactorCoeff_div_modularWronskian (k : ℤ) (l : Fin (s + 1)) :
    ∀ᶠ τ : ℍ in atImInfty, HasSum (fun j : ℤ ↦
      (laurentQExpansion 1 (cofactorCoeff k F l / modularWronskian k F)).coeff j *
        qParam 1 τ ^ j) (cofactorCoeff k F l τ / modularWronskian k F τ) := by
  let g := cofactorCuspGerm k n r v l / cofactorCuspGerm k n r v (Fin.last s)
  let G := fun τ : ℍ ↦ g (qParam 1 τ)
  have heq := eventuallyEq_cofactorCoeff_div hF hg k l (Fin.last s)
  rw [cofactorCoeff_last] at heq
  have hm : MeromorphicAt (cuspFunction 1 G) 0 := by
    have ha := meromorphicAt_cuspFunction_cofactorCoeff_div_modularWronskian hF hg k l
    have hc := eventuallyEq_cuspFunction_cofactorCoeff_div hF hg k l (Fin.last s)
    rw [cofactorCoeff_last] at hc
    exact ha.congr (hc.trans (cuspFunction_comp_qParam_eventuallyEq_nhdsNE zero_lt_one).symm)
  have hp : Function.Periodic (G ∘ ofComplex) (1 : ℝ) :=
    periodic_qParam_comp_ofComplex.comp g
  filter_upwards [heq, hasSum_laurentQExpansion zero_lt_one hp hm] with τ hτ hsum
  rw [laurentQExpansion_eq_of_eventuallyEq zero_lt_one heq]
  rw [Pi.div_apply] at hτ
  rw [hτ]
  exact hsum

omit hF hg in
/-- At a regular point, normalizing the last-row determinant by its leading coefficient
gives exactly the monic operator on the Serre jet of any test function. -/
theorem monicSerreOperator_cofactorCoeff_div_modularWronskian {k : ℤ} {τ : ℍ}
    (hτ : modularWronskian k F τ ≠ 0) (y : ℍ → ℂ) :
    monicSerreOperator s (fun j ↦ cofactorCoeff k F j.castSucc / modularWronskian k F)
      (fun j ↦ serreIter k j y) τ = cofactorOperator k F y τ / modularWronskian k F τ := by
  rw [monicSerreOperator_apply, cofactorOperator_eq_sum, Finset.sum_apply, Fin.sum_univ_castSucc]
  simp only [Pi.div_apply, Pi.mul_apply, cofactorCoeff_last, Fin.val_last, Fin.val_castSucc,
    add_div, Finset.sum_div, mul_div_cancel_left₀ _ hτ, div_mul_eq_mul_div]
  rw [add_comm]

/-- The convergent Laurent coefficients give an exact monic equation for every component
high in the cusp. Nonvanishing as a function suffices, even if the Wronskian has zeros
elsewhere in the upper half-plane. -/
theorem eventually_monicSerreOperator_laurentQExpansion_eq_zero {k : ℤ}
    (hW : modularWronskian k F ≠ 0) :
    ∀ᶠ τ in atImInfty, ∀ i, monicSerreOperator s
      (fun l z ↦ ∑' j : ℤ,
        (laurentQExpansion 1 (cofactorCoeff k F l.castSucc / modularWronskian k F)).coeff j *
          qParam 1 z ^ j) (fun j ↦ serreIter k j (F i)) τ = 0 := by
  have hreg := eventually_ne_zero_cofactorCoeff hF hg (k := k) (l := Fin.last s)
    (by rwa [cofactorCoeff_last])
  simp only [cofactorCoeff_last] at hreg
  filter_upwards [hreg, eventually_all.mpr
    (hasSum_laurentQExpansion_cofactorCoeff_div_modularWronskian hF hg k)] with τ hτ hsum
  intro i
  have heq := monicSerreOperator_cofactorCoeff_div_modularWronskian hτ (F i)
  rw [cofactorOperator_component, Pi.zero_apply, zero_div] at heq
  simp only [monicSerreOperator_apply, Pi.div_apply] at heq ⊢
  simp_rw [fun l ↦ (hsum l).tsum_eq]
  exact heq

end TauCeti.ModularCovariantDifferentialEquations
