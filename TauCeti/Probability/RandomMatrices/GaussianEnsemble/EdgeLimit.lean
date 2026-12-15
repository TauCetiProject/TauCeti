/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Spectrum
public import TauCeti.Probability.RandomMatrices.GaussianEnsemble.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.ProductMeasure
import TauCeti.Probability.RandomMatrix.Wigner.Edge.Limit

/-!
# Edge limits of the Gaussian orthogonal and unitary ensembles

The largest eigenvalue of `gaussianEnsemble β N` tends to `2`, the smallest tends to `-2`, and
the Euclidean operator norm tends to `2`. For `β ≠ 1` the matrix is the GUE matrix, so the
statements hold for every `β`.

Take one array `ω : ℕ × ℕ → ℝ` of independent standard Gaussians, under the product law
`Measure.infinitePi fun _ ↦ gaussianReal 0 1`. The ensembles built from its `N × N` corners are
the normalized corners of a single Wigner matrix. Its upper entries are `ω (i, j)` for `β = 1`,
and `(ω (i, j) + I ω (j, i)) / √2` otherwise. Its diagonal entries are `√2 ω (i, i)` or
`ω (i, i)`. Distinct upper entries read disjoint pairs of coordinates, so they are independent.
They share a centred law with second absolute moment `1` and Gaussian moments of every order. The
edge limit of Wigner matrices therefore applies, and both extreme eigenvalues converge almost
surely. The operator norm of a Hermitian matrix is the larger of the absolute values of its
extreme eigenvalues, so it converges almost surely as well.

Almost sure convergence implies convergence in probability. Convergence in probability depends
only on the law of each array, so it holds for any arrays with independent standard Gaussian
coordinates, on any probability spaces, with no coupling across sizes.

## Main results

* `TauCeti.Probability.ae_tendsto_eigenvalues₀_gaussianEnsemble_infinitePi`: almost surely,
  for the corners of one Gaussian array, the largest eigenvalue tends to `2` and the smallest
  to `-2`.
* `TauCeti.Probability.ae_tendsto_l2_opNorm_gaussianEnsemble_infinitePi`: almost surely, for the
  corners of one Gaussian array, the operator norm tends to `2`.
* `TauCeti.Probability.tendsto_measure_le_abs_eigenvalues₀_zero_gaussianEnsemble_sub_two`,
  `TauCeti.Probability.tendsto_measure_le_abs_eigenvalues₀_last_gaussianEnsemble_add_two` and
  `TauCeti.Probability.tendsto_measure_le_abs_l2_opNorm_gaussianEnsemble_sub_two`: for arrays
  with independent standard Gaussian coordinates, the largest eigenvalue tends to `2`, the
  smallest to `-2` and the operator norm to `2`, in probability.

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press (2010), §2.1.6.
* Z. D. Bai, *Methodologies in spectral analysis of large dimensional random matrices, a review*,
  Statistica Sinica 9 (1999), Theorem 2.12.
-/

public section

noncomputable section

open Filter MeasureTheory Matrix ProbabilityTheory
open scoped Topology NNReal Matrix.Norms.L2Operator

namespace TauCeti.Probability

/-- The above-diagonal entry of the coupled Wigner matrix, as a function of the pair
`(ω (i, j), ω (j, i))`. -/
private def upperEntry (β : ℕ) (p : ℝ × ℝ) : ℂ :=
  if β = 1 then (p.1 : ℂ) else ((p.1 : ℂ) + Complex.I * p.2) / (Real.sqrt 2 : ℝ)

/-- The diagonal entry of the coupled Wigner matrix, as a function of `ω (i, i)`. -/
private def diagEntry (β : ℕ) (x : ℝ) : ℝ :=
  if β = 1 then Real.sqrt 2 * x else x

/-- The upper entries of the Wigner matrix whose corners are the Gaussian ensembles of the
corners of `ω`. -/
private def coupledUpper (β : ℕ) (ij : StrictUpper) (ω : ℕ × ℕ → ℝ) : ℂ :=
  upperEntry β (ω ij.val, ω (ij.val.2, ij.val.1))

/-- The diagonal entries of the Wigner matrix whose corners are the Gaussian ensembles of the
corners of `ω`. -/
private def coupledDiag (β : ℕ) (i : ℕ) (ω : ℕ × ℕ → ℝ) : ℝ :=
  diagEntry β (ω (i, i))

private theorem measurable_upperEntry (β : ℕ) : Measurable (upperEntry β) := by
  unfold upperEntry
  split_ifs <;> fun_prop

/-- The Gaussian ensemble of the `n × n` corner of `ω` is the `n`th normalized corner of the
coupled Wigner matrix. -/
private theorem gaussianEnsemble_corner_eq (β n : ℕ) (ω : ℕ × ℕ → ℝ) :
    gaussianEnsemble β n (fun p ↦ ω (p.1.val, p.2.val)) =
      wignerMatrix (coupledUpper β) (coupledDiag β) n ω := by
  ext i j
  rw [gaussianEnsemble_apply]
  rcases lt_trichotomy i j with h | rfl | h
  · rw [wignerMatrix_apply_of_lt _ _ _ h]
    by_cases hβ : β = 1 <;> simp [coupledUpper, upperEntry, h, h.ne, hβ]
  · rw [wignerMatrix_apply_self]
    by_cases hβ : β = 1 <;> simp [coupledDiag, diagEntry, hβ]
  · rw [wignerMatrix_apply_of_gt _ _ _ h]
    by_cases hβ : β = 1 <;>
      simp [coupledUpper, upperEntry, h.not_gt, h.ne', sub_eq_add_neg, hβ, Complex.conj_ofReal]

/-- Distinct upper entries of the coupled Wigner matrix read disjoint pairs of coordinates, so
they are independent under the product of standard Gaussians. -/
private theorem iIndepFun_coupledUpper (β : ℕ) :
    iIndepFun (coupledUpper β) (Measure.infinitePi fun _ : ℕ × ℕ ↦ gaussianReal 0 1) := by
  have hdisj : Pairwise (Function.onFun Disjoint fun ij : StrictUpper ↦
      ({ij.val, (ij.val.2, ij.val.1)} : Set (ℕ × ℕ))) := by
    rintro ⟨⟨a, b⟩, hab⟩ ⟨⟨c, d⟩, hcd⟩ hne
    simp only [ne_eq, Subtype.mk.injEq, Prod.mk.injEq] at hne
    simp only [Function.onFun, Set.disjoint_insert_left, Set.disjoint_insert_right,
      Set.disjoint_singleton, Set.mem_insert_iff, Set.mem_singleton_iff, ne_eq, Prod.mk.injEq]
    omega
  rw [iIndepFun_iff_iIndep]
  refine iIndep_of_iIndep_of_le ((iIndepFun_eval_infinitePi _).iIndep_blockSigma
    (fun _ _ _ ↦ measurable_pi_apply _) hdisj) fun ij ↦ ?_
  exact Measurable.comap_le <| (measurable_upperEntry β).comp <|
    (measurable_blockSigma_of_mem (Z := fun i (x : ℕ × ℕ → ℝ) ↦ x i)
      (Set.mem_insert _ _)).prodMk
      (measurable_blockSigma_of_mem (Z := fun i (x : ℕ × ℕ → ℝ) ↦ x i)
        (Set.mem_insert_of_mem _ rfl))

/-- Each upper entry of the coupled Wigner matrix has the law of `upperEntry β` under a pair of
independent standard Gaussians. -/
private theorem identDistrib_coupledUpper (β : ℕ) (ij : StrictUpper) :
    IdentDistrib (coupledUpper β ij) (upperEntry β)
      (Measure.infinitePi fun _ : ℕ × ℕ ↦ gaussianReal 0 1)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  have hne : ij.val ≠ (ij.val.2, ij.val.1) := fun h ↦ ij.property.ne (congrArg Prod.fst h)
  have hpair : IdentDistrib (fun ω : ℕ × ℕ → ℝ ↦ (ω ij.val, ω (ij.val.2, ij.val.1))) id
      (Measure.infinitePi fun _ : ℕ × ℕ ↦ gaussianReal 0 1)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    ⟨by fun_prop, aemeasurable_id, by rw [Measure.infinitePi_map_eval_prod hne, Measure.map_id]⟩
  exact hpair.comp (measurable_upperEntry β)

/-- Each diagonal entry of the coupled Wigner matrix has the law of `diagEntry β` under a
standard Gaussian. -/
private theorem identDistrib_coupledDiag (β : ℕ) (i : ℕ) :
    IdentDistrib (coupledDiag β i) (diagEntry β)
      (Measure.infinitePi fun _ : ℕ × ℕ ↦ gaussianReal 0 1) (gaussianReal 0 1) := by
  have heval : IdentDistrib (fun ω : ℕ × ℕ → ℝ ↦ ω (i, i)) id
      (Measure.infinitePi fun _ : ℕ × ℕ ↦ gaussianReal 0 1) (gaussianReal 0 1) :=
    ⟨(measurable_pi_apply _).aemeasurable, aemeasurable_id,
      by rw [Measure.infinitePi_map_eval, Measure.map_id]⟩
  exact heval.comp (by unfold diagEntry; split_ifs <;> fun_prop)

private theorem memLp_ofReal_fst :
    MemLp (fun p : ℝ × ℝ ↦ (p.1 : ℂ)) 4 ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
  ((memLp_id_gaussianReal 4).comp_fst _).ofReal

private theorem memLp_ofReal_snd :
    MemLp (fun p : ℝ × ℝ ↦ (p.2 : ℂ)) 4 ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
  ((memLp_id_gaussianReal 4).comp_snd _).ofReal

private theorem memLp_upperEntry (β : ℕ) :
    MemLp (upperEntry β) 4 ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  unfold upperEntry
  split_ifs
  · exact memLp_ofReal_fst
  · simpa only [div_eq_mul_inv, Pi.add_apply] using
      (memLp_ofReal_fst.add (memLp_ofReal_snd.const_mul Complex.I)).mul_const _

private theorem integral_upperEntry (β : ℕ) :
    ∫ p, upperEntry β p ∂(gaussianReal 0 1).prod (gaussianReal 0 1) = 0 := by
  have h₁ : ∫ p : ℝ × ℝ, (p.1 : ℂ) ∂(gaussianReal 0 1).prod (gaussianReal 0 1) = 0 := by
    rw [integral_fun_fst (f := fun x : ℝ ↦ (x : ℂ)), integral_complex_ofReal,
      integral_id_gaussianReal]
    simp
  have h₂ : ∫ p : ℝ × ℝ, (p.2 : ℂ) ∂(gaussianReal 0 1).prod (gaussianReal 0 1) = 0 := by
    rw [integral_fun_snd (f := fun x : ℝ ↦ (x : ℂ)), integral_complex_ofReal,
      integral_id_gaussianReal]
    simp
  unfold upperEntry
  split_ifs with hβ
  · exact h₁
  · rw [integral_div, integral_add (memLp_ofReal_fst.integrable (by norm_num))
      ((memLp_ofReal_snd.integrable (by norm_num)).const_mul _), integral_const_mul, h₁, h₂]
    simp

private theorem integral_norm_upperEntry_sq (β : ℕ) :
    ∫ p, ‖upperEntry β p‖ ^ 2 ∂(gaussianReal 0 1).prod (gaussianReal 0 1) = 1 := by
  have h₁ : ∫ p : ℝ × ℝ, p.1 ^ 2 ∂(gaussianReal 0 1).prod (gaussianReal 0 1) = 1 := by
    simp [integral_fun_fst (f := fun x : ℝ ↦ x ^ 2), integral_sq_gaussianReal]
  have h₂ : ∫ p : ℝ × ℝ, p.2 ^ 2 ∂(gaussianReal 0 1).prod (gaussianReal 0 1) = 1 := by
    simp [integral_fun_snd (f := fun x : ℝ ↦ x ^ 2), integral_sq_gaussianReal]
  unfold upperEntry
  split_ifs with hβ
  · simpa [Complex.norm_real, sq_abs] using h₁
  · have hnorm (p : ℝ × ℝ) :
        ‖((p.1 : ℂ) + Complex.I * p.2) / (Real.sqrt 2 : ℝ)‖ ^ 2 = (p.1 ^ 2 + p.2 ^ 2) / 2 := by
      rw [norm_div, div_pow, Complex.sq_norm, mul_comm Complex.I, Complex.normSq_add_mul_I,
        Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt zero_le_two]
    simp_rw [hnorm]
    rw [integral_div, integral_add, h₁, h₂]
    · norm_num
    · exact ((memLp_id_gaussianReal 2).comp_fst _).integrable_sq
    · exact ((memLp_id_gaussianReal 2).comp_snd _).integrable_sq

private theorem memLp_diagEntry (β : ℕ) : MemLp (diagEntry β) 2 (gaussianReal 0 1) := by
  unfold diagEntry
  split_ifs
  · exact (memLp_id_gaussianReal 2).const_mul _
  · exact memLp_id_gaussianReal 2

/-- **Edge limits of the GOE and GUE for the corners of one Gaussian array.** Under the product
of standard Gaussians on `ℕ × ℕ → ℝ`, almost surely the largest eigenvalue of the Gaussian
ensemble of the `(n + 1) × (n + 1)` corner tends to `2` and the smallest tends to `-2`. -/
theorem ae_tendsto_eigenvalues₀_gaussianEnsemble_infinitePi (β : ℕ) :
    ∀ᵐ (ω : ℕ × ℕ → ℝ) ∂(Measure.infinitePi fun _ : ℕ × ℕ ↦ gaussianReal 0 1),
      Tendsto (fun n : ℕ ↦ (isHermitian_gaussianEnsemble β (n + 1)
          (fun p ↦ ω (p.1.val, p.2.val))).eigenvalues₀ ⟨0, Fintype.card_pos⟩) atTop (𝓝 2) ∧
      Tendsto (fun n : ℕ ↦ (isHermitian_gaussianEnsemble β (n + 1)
          (fun p ↦ ω (p.1.val, p.2.val))).eigenvalues₀
            ⟨Fintype.card (Fin (n + 1)) - 1, Nat.sub_one_lt Fintype.card_ne_zero⟩)
        atTop (𝓝 (-2)) := by
  have h := (iIndepFun_coupledUpper β).ae_tendsto_eigenvalues₀_zero_and_card_sub_one_wignerMatrix
    (identDistrib_coupledUpper β) (memLp_upperEntry β) (integral_upperEntry β) (v := 1)
    (by simpa using integral_norm_upperEntry_sq β) (identDistrib_coupledDiag β)
    (memLp_diagEntry β)
  simp only [NNReal.coe_one, Real.sqrt_one, mul_one] at h
  filter_upwards [h] with ω hω
  simpa only [gaussianEnsemble_corner_eq] using hω

/-- **The operator norm of the GOE and GUE for the corners of one Gaussian array.** Under the
product of standard Gaussians on `ℕ × ℕ → ℝ`, almost surely the Euclidean operator norm of the
Gaussian ensemble of the `(n + 1) × (n + 1)` corner tends to `2`. -/
theorem ae_tendsto_l2_opNorm_gaussianEnsemble_infinitePi (β : ℕ) :
    ∀ᵐ (ω : ℕ × ℕ → ℝ) ∂(Measure.infinitePi fun _ : ℕ × ℕ ↦ gaussianReal 0 1),
      Tendsto (fun n : ℕ ↦ ‖gaussianEnsemble β (n + 1) fun p ↦ ω (p.1.val, p.2.val)‖)
        atTop (𝓝 2) := by
  filter_upwards [ae_tendsto_eigenvalues₀_gaussianEnsemble_infinitePi β] with ω hω
  simp_rw [(isHermitian_gaussianEnsemble β _ _).l2_opNorm_eq_max_abs_eigenvalues₀]
  simpa using hω.1.abs.max hω.2.abs

variable {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)} {P : ∀ n, Measure (Ω n)}
  {G : ∀ n, Ω n → Fin (n + 1) × Fin (n + 1) → ℝ}

/-- Convergence in probability through the coupling: if functionals `F n` of the corners of one
Gaussian array converge almost surely to `c`, then `F n (G n)` converges to `c` in probability for
any arrays `G n` with independent standard Gaussian coordinates. -/
private theorem tendsto_measure_le_abs_sub_of_ae_tendsto_infinitePi
    (hG : ∀ n, HasLaw (G n) (Measure.pi fun _ ↦ gaussianReal 0 1) (P n))
    {F : ∀ n : ℕ, (Fin (n + 1) × Fin (n + 1) → ℝ) → ℝ} (hF : ∀ n, Measurable (F n)) {c : ℝ}
    (h : ∀ᵐ (ω : ℕ × ℕ → ℝ) ∂(Measure.infinitePi fun _ : ℕ × ℕ ↦ gaussianReal 0 1),
      Tendsto (fun n ↦ F n fun p ↦ ω (p.1.val, p.2.val)) atTop (𝓝 c))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ P n {ω | ε ≤ |F n (G n ω) - c|}) atTop (𝓝 0) := by
  -- The corners of the product array have the same law as the arrays `G n`.
  have hcorner (n : ℕ) : HasLaw (fun (ω : ℕ × ℕ → ℝ) (p : Fin (n + 1) × Fin (n + 1)) ↦
      ω (p.1.val, p.2.val)) (Measure.pi fun _ ↦ gaussianReal 0 1)
      (Measure.infinitePi fun _ : ℕ × ℕ ↦ gaussianReal 0 1) := by
    have hinj : Function.Injective fun p : Fin (n + 1) × Fin (n + 1) ↦ (p.1.val, p.2.val) :=
      fun p q hpq ↦ by
        simp only [Prod.mk.injEq] at hpq
        exact Prod.ext (Fin.ext hpq.1) (Fin.ext hpq.2)
    have h := measurePreserving_infinitePi_comp_of_injective
      (fun _ : ℕ × ℕ ↦ gaussianReal 0 1) hinj
    exact ⟨h.measurable.aemeasurable, by rw [h.map_eq, Measure.infinitePi_eq_pi]⟩
  have hS (n : ℕ) : MeasurableSet {g | ε ≤ |F n g - c|} :=
    measurableSet_le measurable_const (by fun_prop)
  have heq (n : ℕ) : P n {ω | ε ≤ |F n (G n ω) - c|} =
      Measure.infinitePi (fun _ : ℕ × ℕ ↦ gaussianReal 0 1)
        {ω | ε ≤ |F n (fun p ↦ ω (p.1.val, p.2.val)) - c|} :=
    calc P n {ω | ε ≤ |F n (G n ω) - c|}
        = (P n).map (G n) {g | ε ≤ |F n g - c|} :=
          (Measure.map_apply_of_aemeasurable (hG n).aemeasurable (hS n)).symm
      _ = (Measure.infinitePi fun _ : ℕ × ℕ ↦ gaussianReal 0 1).map
            (fun ω p ↦ ω (p.1.val, p.2.val)) {g | ε ≤ |F n g - c|} := by
          rw [(hG n).map_eq, (hcorner n).map_eq]
      _ = _ := Measure.map_apply_of_aemeasurable (hcorner n).aemeasurable (hS n)
  simp_rw [heq]
  have hmeas (n : ℕ) : AEStronglyMeasurable (fun ω : ℕ × ℕ → ℝ ↦
      F n fun p ↦ ω (p.1.val, p.2.val)) (Measure.infinitePi fun _ : ℕ × ℕ ↦ gaussianReal 0 1) :=
    ((hF n).comp_aemeasurable (hcorner n).aemeasurable).aestronglyMeasurable
  simpa only [Real.dist_eq] using
    tendstoInMeasure_iff_dist.1 (tendstoInMeasure_of_tendsto_ae (g := fun _ ↦ c) hmeas h) ε hε

/-- The eigenvalue `eigenvalues₀ k` of the Gaussian ensemble is a measurable function of the
array. -/
private theorem measurable_eigenvalues₀_gaussianEnsemble (β n : ℕ)
    (k : Fin (Fintype.card (Fin n))) :
    Measurable fun g : Fin n × Fin n → ℝ ↦ (isHermitian_gaussianEnsemble β n g).eigenvalues₀ k :=
  (measurable_pi_apply k).comp <| measurable_eigenvalues₀.comp
    (measurable_gaussianEnsemble.subtype_mk (h := isHermitian_gaussianEnsemble β n))

/-- **The largest eigenvalue of the GOE and GUE tends to `2` in probability.** Let `G n` be
arrays with independent standard Gaussian coordinates, on possibly different probability spaces.
For every `ε > 0`, the probability that the largest eigenvalue of `gaussianEnsemble β N (G n)`,
`N = n + 1`, is at distance at least `ε` from `2` tends to `0`. For `β ≠ 1` the matrix is the GUE
matrix, so this holds for every `β`. -/
theorem tendsto_measure_le_abs_eigenvalues₀_zero_gaussianEnsemble_sub_two (β : ℕ)
    (hG : ∀ n, HasLaw (G n) (Measure.pi fun _ ↦ gaussianReal 0 1) (P n)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ P n {ω | ε ≤ |(isHermitian_gaussianEnsemble β (n + 1) (G n ω)).eigenvalues₀
      ⟨0, Fintype.card_pos⟩ - 2|}) atTop (𝓝 0) :=
  tendsto_measure_le_abs_sub_of_ae_tendsto_infinitePi hG
    (fun n ↦ measurable_eigenvalues₀_gaussianEnsemble β (n + 1) _)
    ((ae_tendsto_eigenvalues₀_gaussianEnsemble_infinitePi β).mono fun _ h ↦ h.1) hε

/-- **The smallest eigenvalue of the GOE and GUE tends to `-2` in probability.** Let `G n` be
arrays with independent standard Gaussian coordinates, on possibly different probability spaces.
For every `ε > 0`, the probability that the smallest eigenvalue of `gaussianEnsemble β N (G n)`,
`N = n + 1`, is at distance at least `ε` from `-2` tends to `0`. -/
theorem tendsto_measure_le_abs_eigenvalues₀_last_gaussianEnsemble_add_two (β : ℕ)
    (hG : ∀ n, HasLaw (G n) (Measure.pi fun _ ↦ gaussianReal 0 1) (P n)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ P n {ω | ε ≤ |(isHermitian_gaussianEnsemble β (n + 1) (G n ω)).eigenvalues₀
      ⟨Fintype.card (Fin (n + 1)) - 1, Nat.sub_one_lt Fintype.card_ne_zero⟩ + 2|})
      atTop (𝓝 0) := by
  simpa only [sub_neg_eq_add] using tendsto_measure_le_abs_sub_of_ae_tendsto_infinitePi hG
    (fun n ↦ measurable_eigenvalues₀_gaussianEnsemble β (n + 1) _)
    ((ae_tendsto_eigenvalues₀_gaussianEnsemble_infinitePi β).mono fun _ h ↦ h.2) hε

/-- **The operator norm of the GOE and GUE tends to `2` in probability.** Let `G n` be arrays with
independent standard Gaussian coordinates, on possibly different probability spaces. For every
`ε > 0`, the probability that the Euclidean operator norm of `gaussianEnsemble β N (G n)`,
`N = n + 1`, is at distance at least `ε` from `2` tends to `0`. -/
theorem tendsto_measure_le_abs_l2_opNorm_gaussianEnsemble_sub_two (β : ℕ)
    (hG : ∀ n, HasLaw (G n) (Measure.pi fun _ ↦ gaussianReal 0 1) (P n)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ P n {ω | ε ≤ |‖gaussianEnsemble β (n + 1) (G n ω)‖ - 2|}) atTop (𝓝 0) :=
  tendsto_measure_le_abs_sub_of_ae_tendsto_infinitePi hG
    (fun _ ↦ (continuous_norm.comp continuous_gaussianEnsemble).measurable)
    (ae_tendsto_l2_opNorm_gaussianEnsemble_infinitePi β) hε

end TauCeti.Probability
