/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomMatrices.MatrixBrownian.Basic
import TauCeti.Probability.BrownianMotion.Regularity
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Pi
import TauCeti.Probability.Process.PointAvoidance
import TauCeti.Probability.RandomMatrices.GaussianEnsemble.EigenvalueGap

/-!
# No eigenvalue collisions for Hermitian matrix Brownian motion

Let `H t = matrixBrownian 2 n H₀ B t` be complex Hermitian matrix Brownian motion with independent
Brownian coordinates, started at an arbitrary Hermitian matrix `H₀`, which may have multiple
eigenvalues. This file proves that almost surely the ordered eigenvalues of `H t` are distinct at
all times `t > 0` simultaneously.

The proof uses no stochastic calculus. At a time `t ≥ a > 0` the law of `H t` is at most a constant
times the law of `√(2 t)` times the GUE, so by the repulsion of the GUE eigenvalues the probability
that two of them are within `ε` is `O(ε ^ 3)`, uniformly in `t ≥ a`. The ordered eigenvalues are
Lipschitz functions of the matrix, so their differences have Hölder paths of every exponent below
`1 / 2`, and `TauCeti.Probability.ae_forall_edist_pos_of_measure_edist_le` applies, since
`3 > 2`. For real symmetric matrix Brownian motion (`β = 1`) the exponent is `2`, and this argument
does not apply.

## Main results

* `TauCeti.Probability.exists_measure_abs_eigenvalues₀_matrixBrownian_sub_le`: the probability of a
  small eigenvalue gap at a fixed time, uniformly in the times `t ≥ a`.
* `TauCeti.Probability.ae_forall_strictAnti_eigenvalues₀_matrixBrownian`: almost surely the
  eigenvalues are distinct at all positive times.

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press (2010), §4.3.1, Theorem 4.3.2.
-/

public section

open Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace TauCeti.Probability

variable {n : ℕ}

open Polynomial in
/-- The ordered eigenvalues of the Gaussian ensemble are homogeneous in the array for nonnegative
scalars. -/
private theorem eigenvalues₀_gaussianEnsemble_smul (β : ℕ) (g : Fin n × Fin n → ℝ) {c : ℝ}
    (hc : 0 ≤ c) :
    (isHermitian_gaussianEnsemble β n (c • g)).eigenvalues₀ =
      c • (isHermitian_gaussianEnsemble β n g).eigenvalues₀ := by
  have hA := isHermitian_gaussianEnsemble β n g
  refine IsHermitian.eigenvalues₀_eq_of_charpoly_eq _ (hA.eigenvalues₀_antitone.const_smul hc) ?_
  rw [gaussianEnsemble_smul, RCLike.real_smul_eq_coe_smul (K := ℂ),
    charpoly_smul_eq_prod_X_sub_C hA.charpoly_eq]
  refine Fintype.prod_equiv (Fintype.equivOfCardEq (Fintype.card_fin _)).symm _ _ fun i ↦ ?_
  simp [hA.eigenvalues₀_equivOfCardEq_symm]

/-- For independent Gaussian coordinates of variance `v ≥ a > 0` and arbitrary means `h`, two given
ordered eigenvalues of the Hermitian ensemble are within `ε` with probability at most `C ε ^ 3`,
where `C` does not depend on `v`. -/
private theorem exists_pi_gaussianReal_abs_eigenvalues₀_sub_le (h : Fin n × Fin n → ℝ) {a : ℝ≥0}
    (ha : 0 < a) {i j : Fin (Fintype.card (Fin n))} (hij : i ≠ j) :
    ∃ C : ℝ≥0, ∀ v ≥ a, ∀ ε : ℝ≥0, Measure.pi (fun ij ↦ gaussianReal (h ij) v)
      {g | |(isHermitian_gaussianEnsemble 2 n g).eigenvalues₀ i -
        (isHermitian_gaussianEnsemble 2 n g).eigenvalues₀ j| ≤ ε} ≤ C * (ε : ℝ≥0∞) ^ 3 := by
  obtain ⟨C, hC⟩ := exists_measure_abs_eigenvalues₀_gaussianEnsemble_sub_le (.inr rfl) n hij
  refine ⟨(∏ ij, (√2 * Real.exp (h ij ^ 2 / (2 * a))).toNNReal) * (C * (NNReal.sqrt (2 * a))⁻¹ ^ 3),
    fun v hv ε ↦ ?_⟩
  have hv0 : 0 < v := ha.trans_le hv
  refine ((pi_gaussianReal_le_smul_pi_gaussianReal_zero h hv0.ne') _).trans ?_
  rw [_root_.smul_apply, smul_eq_mul, pi_gaussianReal_zero_eq_map_smul, ENNReal.coe_mul, mul_assoc]
  have hmeas : MeasurableSet {g : Fin n × Fin n → ℝ |
      |(isHermitian_gaussianEnsemble 2 n g).eigenvalues₀ i -
        (isHermitian_gaussianEnsemble 2 n g).eigenvalues₀ j| ≤ ε} :=
    measurableSet_le (by fun_prop) measurable_const
  rw [Measure.map_apply (by fun_prop) hmeas]
  gcongr
  · rw [ENNReal.ofNNReal_finsetProd]
    refine Finset.prod_le_prod fun ij _ ↦ ENNReal.ofReal_le_ofReal ?_
    have : (0 : ℝ) < a := ha
    gcongr
  · calc _ ≤ Measure.pi (fun _ : Fin n × Fin n ↦ gaussianReal 0 1)
          {g | |(isHermitian_gaussianEnsemble 2 n g).eigenvalues₀ i -
            (isHermitian_gaussianEnsemble 2 n g).eigenvalues₀ j| ≤
              ((NNReal.sqrt (2 * a))⁻¹ * ε : ℝ≥0)} := by
          refine measure_mono fun g (hg : |_| ≤ _) ↦ ?_
          rw [eigenvalues₀_gaussianEnsemble_smul 2 g (Real.sqrt_nonneg _), Pi.smul_apply,
            Pi.smul_apply, ← smul_sub, smul_eq_mul, abs_mul,
            abs_of_nonneg (Real.sqrt_nonneg _)] at hg
          rw [mem_ofPred_eq, NNReal.coe_mul, NNReal.coe_inv, Real.coe_sqrt,
            ← div_eq_inv_mul, le_div_iff₀' (by positivity)]
          refine le_trans ?_ hg
          gcongr
      _ ≤ _ := (hC _).trans_eq (by push_cast; ring)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {H₀ : Matrix (Fin n) (Fin n) ℂ}
  {B : Fin n × Fin n → ℝ≥0 → Ω → ℝ}

/-- **Small eigenvalue gaps at a fixed time.** For complex Hermitian matrix Brownian motion with
independent pre-Brownian coordinates, started at a Hermitian matrix, two given ordered eigenvalues
at time `t` are within `ε` of each other with probability at most `C ε ^ 3`, with one constant `C`
for all times `t ≥ a`, where `a > 0`. -/
theorem exists_measure_abs_eigenvalues₀_matrixBrownian_sub_le
    (hB : ∀ ij, IsPreBrownianReal (B ij) P) (hindep : iIndepFun (fun ij ω t ↦ B ij t ω) P)
    (hH₀ : H₀.IsHermitian) {a : ℝ≥0} (ha : 0 < a) {i j : Fin (Fintype.card (Fin n))}
    (hij : i ≠ j) :
    ∃ C : ℝ≥0, ∀ t ≥ a, ∀ ε : ℝ≥0,
      P {ω | |(isHermitian_matrixBrownian (β := 2) (B := B) hH₀ t ω).eigenvalues₀ i -
        (isHermitian_matrixBrownian (β := 2) (B := B) hH₀ t ω).eigenvalues₀ j| ≤ ε} ≤
          C * (ε : ℝ≥0∞) ^ 3 := by
  obtain ⟨h, rfl⟩ := exists_gaussianEnsemble_eq (β := 2) (by decide) hH₀
  obtain ⟨C, hC⟩ := exists_pi_gaussianReal_abs_eigenvalues₀_sub_le h ha hij
  refine ⟨C, fun t ht ε ↦ ?_⟩
  have hlaw : HasLaw (fun ω ij ↦ h ij + B ij t ω)
      (Measure.pi fun ij ↦ gaussianReal (h ij) t) P := by
    refine iIndepFun.hasLaw_pi (fun ij ↦ ?_)
      (hindep.comp (fun ij f ↦ h ij + f t) fun _ ↦ by fun_prop)
    simpa using gaussianReal_const_add ((hB ij).hasLaw_eval t) (h ij)
  refine le_trans (le_of_eq ?_) (hC t ht ε)
  rw [← hlaw.map_eq, Measure.map_apply_of_aemeasurable hlaw.aemeasurable
    (measurableSet_le (by fun_prop) measurable_const)]
  congr 1
  ext ω
  have hω : (isHermitian_matrixBrownian (β := 2) (B := B) hH₀ t ω).eigenvalues₀ =
      (isHermitian_gaussianEnsemble 2 n fun ij ↦ h ij + B ij t ω).eigenvalues₀ :=
    IsHermitian.eigenvalues₀_congr (by rw [matrixBrownian_def, ← gaussianEnsemble_add]; rfl) _ _
  simp [hω]

omit [MeasurableSpace Ω] in
/-- Along a path with Hölder continuous coordinates, the difference of two ordered eigenvalues of
matrix Brownian motion is Hölder continuous with the same exponent. -/
private theorem exists_holderOnWith_eigenvalues₀_sub (β : ℕ) (hH₀ : H₀.IsHermitian) {ω : Ω}
    {T γ : ℝ≥0} (hω : ∀ ij, ∃ K : ℝ≥0, HolderOnWith K γ (B ij · ω) (Iic T))
    (i j : Fin (Fintype.card (Fin n))) :
    ∃ K : ℝ≥0, HolderOnWith K γ (fun t ↦
      (isHermitian_matrixBrownian (β := β) (B := B) hH₀ t ω).eigenvalues₀ i -
        (isHermitian_matrixBrownian (β := β) (B := B) hH₀ t ω).eigenvalues₀ j) (Iic T) := by
  choose K hK using hω
  have hpi : HolderOnWith (Finset.univ.sup K) γ (fun t ij ↦ B ij t ω) (Iic T) :=
    fun s hs t ht ↦ edist_pi_le_iff.2 fun ij ↦
      ((hK ij).mono_const (Finset.le_sup (Finset.mem_univ ij))) s hs t ht
  have hlip (k : Fin (Fintype.card (Fin n))) : LipschitzWith (NNReal.sqrt 2 / NNReal.sqrt n)
      fun x : EuclideanSpace ℝ (Fin n × Fin n) ↦
        (hH₀.add (isHermitian_gaussianEnsemble β n x.ofLp)).eigenvalues₀ k :=
    lipschitzWith_iff_norm_sub_le.2 fun x y ↦
      ((hH₀.add (isHermitian_gaussianEnsemble β n x.ofLp)).abs_eigenvalues₀_sub_le_norm
        (hH₀.add (isHermitian_gaussianEnsemble β n y.ofLp)) k).trans <| by
          rw [add_sub_add_left_eq_sub]
          exact l2_opNorm_gaussianEnsemble_sub_le β n x y
  have h := (((hlip i).sub (hlip j)).comp
    (PiLp.lipschitzWith_toLp 2 fun _ : Fin n × Fin n ↦ ℝ)).holderWith.comp_holderOnWith hpi
  rw [one_mul] at h
  simp only [matrixBrownian_def]
  exact ⟨_, h⟩

/-- **No collisions at positive times** (Anderson–Guionnet–Zeitouni, Theorem 4.3.2, for `β = 2`).
For complex Hermitian matrix Brownian motion with independent Brownian coordinates, started at any
Hermitian matrix `H₀`, almost surely the ordered eigenvalues are strictly decreasing at every time
`t > 0`, also when `H₀` has multiple eigenvalues. -/
theorem ae_forall_strictAnti_eigenvalues₀_matrixBrownian
    (hB : ∀ ij, IsBrownianReal (B ij) P) (hindep : iIndepFun (fun ij ω t ↦ B ij t ω) P)
    (hH₀ : H₀.IsHermitian) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t →
      StrictAnti (isHermitian_matrixBrownian (β := 2) (B := B) hH₀ t ω).eigenvalues₀ := by
  have hpair (k : ℕ) (i j : Fin (Fintype.card (Fin n))) (hij : i ≠ j) :
      ∀ᵐ ω ∂P, ∀ t ∈ Icc ((k : ℝ≥0) + 1)⁻¹ (k + 1),
        0 < edist ((isHermitian_matrixBrownian (β := 2) (B := B) hH₀ t ω).eigenvalues₀ i -
          (isHermitian_matrixBrownian (β := 2) (B := B) hH₀ t ω).eigenvalues₀ j) 0 := by
    obtain ⟨C, hC⟩ := exists_measure_abs_eigenvalues₀_matrixBrownian_sub_le
      (fun ij ↦ (hB ij).toIsPreBrownianReal) hindep hH₀ (a := ((k : ℝ≥0) + 1)⁻¹) (by positivity) hij
    refine ae_forall_edist_pos_of_measure_edist_le (γ := 5 / 12) (C := C) (p := 3) ?_ ?_
      (by norm_num)
    · filter_upwards [ae_all_iff.2 fun ij ↦ (hB ij).ae_exists_holderOnWith] with ω hω
      obtain ⟨K, hK⟩ := exists_holderOnWith_eigenvalues₀_sub 2 hH₀
        (fun ij ↦ hω ij (5 / 12) (by norm_num) (k + 1)) i j
      exact ⟨K, hK.mono Icc_subset_Iic_self⟩
    · intro t ht ε
      convert hC t ht.1 ε using 2
      · ext ω
        rw [mem_ofPred_eq, edist_zero_right, Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_coe]
        rfl
      · norm_num
  filter_upwards [ae_all_iff.2 fun k ↦ ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦
    ae_all_iff.2 (hpair k i j)] with ω hω t ht
  obtain ⟨k, hk⟩ := exists_nat_ge (max t t⁻¹)
  have hk' : ((k : ℝ≥0) + 1)⁻¹ ≤ t :=
    inv_le_of_inv_le₀ ht ((le_max_right _ _).trans (hk.trans le_self_add))
  refine (IsHermitian.eigenvalues₀_antitone _).strictAnti_of_injective fun i j h ↦ ?_
  by_contra hij
  exact (hω k i j hij t ⟨hk', (le_max_left _ _).trans (hk.trans le_self_add)⟩).ne'
    (by simp [h])

end TauCeti.Probability
