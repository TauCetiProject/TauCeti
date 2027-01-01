/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomMatrices.MatrixBrownian.Basic
import TauCeti.Probability.BrownianMotion.Regularity
import TauCeti.Probability.Process.PointAvoidance
import TauCeti.Probability.RandomMatrices.GaussianEnsemble.EigenvalueGap
import TauCeti.Topology.MetricSpace.Holder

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
* `TauCeti.Probability.ae_forall_strictAnti_eigenvalues₀_matrixBrownian_two`: almost surely the
  eigenvalues are distinct at all positive times.

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press (2010), §4.3.1, Theorem 4.3.2.
-/

public section

open Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace TauCeti.Probability

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {H₀ : Matrix (Fin n) (Fin n) ℂ}
  {B : Fin n × Fin n → ℝ≥0 → Ω → ℝ}

/-- **Small eigenvalue gaps at a fixed time.** For real symmetric or complex Hermitian
matrix Brownian motion with independent pre-Brownian coordinates, two given ordered eigenvalues
at time `t` are within `ε` of each other with probability at most `C ε ^ (β + 1)`, with one constant
`C` for all times `t ≥ a`, where `a > 0`. -/
theorem exists_measure_abs_eigenvalues₀_matrixBrownian_sub_le {β : ℕ} (hβ : β = 1 ∨ β = 2)
    (hB : ∀ ij, IsPreBrownianReal (B ij) P) (hindep : iIndepFun (fun ij ω t ↦ B ij t ω) P)
    (hH₀ : H₀.IsHermitian) (hreal : β = 1 → ∀ i j, (H₀ i j).im = 0)
    {a : ℝ≥0} (ha : 0 < a) {i j : Fin (Fintype.card (Fin n))}
    (hij : i ≠ j) :
    ∃ C : ℝ≥0, ∀ t ≥ a, ∀ ε : ℝ≥0,
      P {ω | |(isHermitian_matrixBrownian (β := β) (B := B) hH₀ t ω).eigenvalues₀ i -
        (isHermitian_matrixBrownian (β := β) (B := B) hH₀ t ω).eigenvalues₀ j| ≤ ε} ≤
          C * (ε : ℝ≥0∞) ^ (β + 1) := by
  obtain ⟨h, rfl⟩ := exists_gaussianEnsemble_eq hH₀ hreal
  obtain ⟨C, hC⟩ := exists_pi_gaussianReal_abs_eigenvalues₀_sub_le hβ h ha hij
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
  have hω : (isHermitian_matrixBrownian (β := β) (B := B) hH₀ t ω).eigenvalues₀ =
      (isHermitian_gaussianEnsemble β n fun ij ↦ h ij + B ij t ω).eigenvalues₀ :=
    IsHermitian.eigenvalues₀_congr
      (by rw [matrixBrownian_def, ← gaussianEnsemble_add, Pi.add_def]) _ _
  simp [hω]

omit [MeasurableSpace Ω] in
/-- Along a path with Hölder continuous coordinates, the difference of two ordered eigenvalues of
matrix Brownian motion is Hölder continuous with the same exponent. -/
private theorem exists_holderOnWith_eigenvalues₀_sub (β : ℕ) (g : Fin n × Fin n → ℝ) {ω : Ω}
    {T γ : ℝ≥0} (hω : ∀ ij, ∃ K : ℝ≥0, HolderOnWith K γ (B ij · ω) (Iic T))
    (i j : Fin (Fintype.card (Fin n))) :
    ∃ K : ℝ≥0, HolderOnWith K γ (fun t ↦
      (isHermitian_matrixBrownian (β := β) (B := B)
        (isHermitian_gaussianEnsemble β n g) t ω).eigenvalues₀ i -
        (isHermitian_matrixBrownian (β := β) (B := B)
        (isHermitian_gaussianEnsemble β n g) t ω).eigenvalues₀ j) (Iic T) := by
  obtain ⟨K, hK⟩ := exists_forall_holderOnWith_of_finite hω
  have hpi : HolderOnWith K γ (fun t ij ↦ B ij t ω) (Iic T) :=
    fun s hs t ht ↦ edist_pi_le_iff.2 fun ij ↦ hK ij s hs t ht
  have hlip := (lipschitzWith_eigenvalues₀_gaussianEnsemble β n i).sub
    (lipschitzWith_eigenvalues₀_gaussianEnsemble β n j)
  have h := (hlip.comp (PiLp.lipschitzWith_toLp 2 fun _ : Fin n × Fin n ↦ ℝ)).comp_holderOnWith
    ((isometry_add_left g).comp_holderOnWith hpi)
  exact ⟨_, by simpa only [Function.comp_def, WithLp.ofLp_toLp, gaussianEnsemble_add,
    matrixBrownian_def] using h⟩

/-- **No collisions at positive times** (Anderson–Guionnet–Zeitouni, Theorem 4.3.2, for `β = 2`).
For complex Hermitian matrix Brownian motion with independent Brownian coordinates, started at any
Hermitian matrix `H₀`, almost surely the ordered eigenvalues are strictly decreasing at every time
`t > 0`, also when `H₀` has multiple eigenvalues. -/
theorem ae_forall_strictAnti_eigenvalues₀_matrixBrownian_two
    (hB : ∀ ij, IsBrownianReal (B ij) P) (hindep : iIndepFun (fun ij ω t ↦ B ij t ω) P)
    (hH₀ : H₀.IsHermitian) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t →
      StrictAnti (isHermitian_matrixBrownian (β := 2) (B := B) hH₀ t ω).eigenvalues₀ := by
  have hpair (k : ℕ) (i j : Fin (Fintype.card (Fin n))) (hij : i ≠ j) :
      ∀ᵐ ω ∂P, ∀ t ∈ Icc ((k : ℝ≥0) + 1)⁻¹ (k + 1),
        0 < edist ((isHermitian_matrixBrownian (β := 2) (B := B) hH₀ t ω).eigenvalues₀ i -
          (isHermitian_matrixBrownian (β := 2) (B := B) hH₀ t ω).eigenvalues₀ j) 0 := by
    obtain ⟨C, hC⟩ := exists_measure_abs_eigenvalues₀_matrixBrownian_sub_le (.inr rfl)
      (fun ij ↦ (hB ij).toIsPreBrownianReal) hindep hH₀ (by simp)
      (a := ((k : ℝ≥0) + 1)⁻¹) (by positivity) hij
    refine ae_forall_edist_pos_of_measure_edist_le (γ := 5 / 12) (C := C) (p := 3) ?_ ?_
      (by norm_num)
    · filter_upwards [ae_all_iff.2 fun ij ↦ (hB ij).ae_exists_holderOnWith] with ω hω
      obtain ⟨g, rfl⟩ := exists_gaussianEnsemble_eq (β := 2) hH₀ (by simp)
      obtain ⟨K, hK⟩ := exists_holderOnWith_eigenvalues₀_sub 2 g
        (fun ij ↦ hω ij (5 / 12) (by norm_num) (k + 1)) i j
      exact ⟨K, hK.mono Icc_subset_Iic_self⟩
    · intro t ht ε
      convert hC t ht.1 ε using 2
      · ext ω
        rw [mem_ofPred_eq, edist_zero_right, Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_coe,
          mem_ofPred_eq]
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
