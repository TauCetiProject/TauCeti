/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import TauCeti.Analysis.Matrix.UnitaryGroup.Torus
public import TauCeti.Probability.RandomMatrices.CircularUnitary.Kernel
public import TauCeti.RepresentationTheory.Compact.Haar
public import TauCeti.Topology.Algebra.UnitaryGroup
import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.Cayley
import TauCeti.Analysis.Matrix.UnitaryGroup.Weyl
import TauCeti.Data.Fin.StrictAnti
import TauCeti.LinearAlgebra.Vandermonde
import TauCeti.MeasureTheory.Measure.Haar.Matrix.Unitary
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.MeasureTheory.Measure.SelfAdjointMatrix.SpectralIntegration
import TauCeti.Probability.Distributions.OrderStatistic.Joint
import TauCeti.Probability.Independence.InfinitePi

/-!
# Weyl's integration formula on `U(n)`

A unitary matrix with Haar probability law is `V diag(e^{iθ₁}, …, e^{iθₙ}) V⁻¹` for independent
eigenangles `θ` and eigenvectors `V`: the angles have the density
`((2π) ^ n n!)⁻¹ ∏_{i<j} |e^{iθⱼ} - e^{iθᵢ}|²` on `[0, 2π) ^ n`, which is the determinantal ensemble
of the characters `TauCeti.Probability.cueFunction k`, `k < n`, and `V` is Haar distributed on
`U(n)` (`TauCeti.haarProb_unitaryGroup_eq_map`). For a class function `f` the conjugation
disappears, and this is **Weyl's integration formula**

`∫ f(U) dU = ((2π) ^ n n!)⁻¹ ∫_{[0, 2π) ^ n} f(diag(e^{iθ})) ∏_{i<j} |e^{iθⱼ} - e^{iθᵢ}|² dθ`

(`TauCeti.lintegral_haarProb_unitaryGroup_of_conj_eq`,
`TauCeti.integral_haarProb_unitaryGroup_of_conj_eq`). So the circular unitary ensemble, the Haar
probability law of `U(n)`, has the eigenangle density above.

The proof goes through the Hermitian matrices. In Cayley coordinates `U = (1 + i H) (1 - i H)⁻¹` the
Haar probability is `|det (1 - i H)|^(-2 n) dH` up to a constant, and the spectral decomposition of
Lebesgue measure on Hermitian matrices writes `H = V diag(x) V⁻¹` with `V` Haar distributed and `x`
of density `∏_{i<j} (xⱼ - xᵢ)²` on the strictly decreasing chamber. The eigenvalues of `-U`, which
is again Haar distributed, are `e^{iθⱼ}` for the angles `θⱼ = π + 2 arctan xⱼ ∈ (0, 2π)`. These
angles turn `∏ⱼ (1 + xⱼ²)⁻ⁿ ∏_{i<j} (xⱼ - xᵢ)² dx` into a multiple of
`∏_{i<j} |e^{iθⱼ} - e^{iθᵢ}|² dθ`, since
`|e^{iθⱼ} - e^{iθᵢ}|² = 4 (xⱼ - xᵢ)² / ((1 + xᵢ²) (1 + xⱼ²))` and `dθⱼ = 2 dxⱼ / (1 + xⱼ²)`. The
constant is fixed by the total mass, `TauCeti.Probability.integral_prod_norm_exp_mul_I_sub_sq`.

## Main results

* `TauCeti.haarProb_unitaryGroup_eq_map`: Haar probability on `U(n)` is the law of
  `V diag(e^{iθ}) V⁻¹` for independent CUE eigenangles `θ` and a Haar unitary `V`.
* `TauCeti.map_haarProb_unitaryGroup_of_conj_eq`: the law of a class function of a Haar unitary
  matrix.
* `TauCeti.lintegral_haarProb_unitaryGroup_of_conj_eq`,
  `TauCeti.integral_haarProb_unitaryGroup_of_conj_eq`: Weyl's integration formula for nonnegative
  class functions and for class functions with values in a real normed space.

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press (2010), Proposition 4.1.6 and (4.1.6).
* L. K. Hua, *Harmonic Analysis of Functions of Several Complex Variables in the Classical Domains*,
  American Mathematical Society (1963), Chapter III (the Cayley coordinates).
* H. Weyl, *The Classical Groups*, Princeton University Press (1939), Chapter VII.
-/

public section

noncomputable section

open Complex Finset Matrix Matrix.UnitaryGroup MeasureTheory
open scoped ENNReal Nat TauCeti.SelfAdjointMatrix

namespace TauCeti

variable {n : ℕ}

/-! ### Cayley transforms of diagonal matrices -/

/-- Minus the Cayley transform of a real diagonal matrix `diag(x)` is the diagonal unitary matrix
with the entries `e^{iθⱼ}` at the Cayley angles `θⱼ = π + 2 arctan xⱼ`. -/
private theorem neg_cayley_selfAdjointDiagonal (x : Fin n → ℝ) :
    -Matrix.UnitaryGroup.cayley (selfAdjointDiagonal x) =
      unitaryTorusHom (Fin n) fun j ↦ Circle.exp (cayleyAngle (x j)) := by
  have h (t : ℝ) : (Circle.exp (cayleyAngle t) : ℂ) = -exp (↑(2 * Real.arctan t) * I) := by
    rw [Circle.coe_exp, cayleyAngle_def, ofReal_add, add_mul, exp_add, exp_pi_mul_I, neg_one_mul]
  refine Subtype.ext ?_
  simp only [Unitary.coe_neg, coe_cayley, coe_selfAdjointDiagonal, coe_unitaryTorusHom, h]
  exact (congrArg _ (cayley_diagonal_ofReal x)).trans (diagonal_neg _)

/-- The Cayley density of a Hermitian matrix with eigenvalues `x` is `∏ⱼ (1 + xⱼ²)`. -/
private theorem normSq_det_one_sub_I_smul_selfAdjointConj (V : unitaryGroup (Fin n) ℂ)
    (x : Fin n → ℝ) :
    normSq (1 - I • (selfAdjointConj V (selfAdjointDiagonal x) :
      Matrix (Fin n) (Fin n) ℂ)).det = ∏ j, (1 + x j ^ 2) := by
  have hV : (V : Matrix (Fin n) (Fin n) ℂ) * (V : Matrix (Fin n) (Fin n) ℂ)ᴴ = 1 :=
    mem_unitaryGroup_iff.1 V.property
  have h : 1 - I • (selfAdjointConj V (selfAdjointDiagonal x) : Matrix (Fin n) (Fin n) ℂ) =
      V * diagonal (fun j ↦ 1 - I * (x j : ℂ)) * (V : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
    have hd : diagonal (fun j ↦ 1 - I * (x j : ℂ)) =
        (1 : Matrix (Fin n) (Fin n) ℂ) - I • diagonal fun j ↦ (x j : ℂ) := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    rw [hd, coe_selfAdjointConj_apply, coe_selfAdjointDiagonal, RCLike.ofReal_eq_complex_ofReal,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hV, Matrix.mul_smul, Matrix.smul_mul]
  rw [h, det_mul_right_comm, hV, Matrix.one_mul, det_diagonal, map_prod]
  refine prod_congr rfl fun j _ ↦ ?_
  simp [normSq_apply, sq]

/-- The CUE eigenangle density at the Cayley angles of `x`, times the Jacobian `∏ⱼ 2 / (1 + xⱼ²)`
of the Cayley angles, is a constant times `|det V(x)|² ∏ⱼ (1 + xⱼ²)⁻ⁿ`. -/
private theorem exists_prod_norm_exp_cayleyAngle_sub_sq_mul_prod (n : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : Fin n → ℝ,
      (∏ i, ∏ j ∈ Ioi i, ‖exp (cayleyAngle (x j) * I) - exp (cayleyAngle (x i) * I)‖ ^ 2) *
          ∏ i, (2 * (1 + x i ^ 2)⁻¹) =
        c * (|(vandermonde x).det| ^ 2 * ((∏ i, (1 + x i ^ 2)) ^ n)⁻¹) := by
  refine ⟨(∏ i : Fin n, ∏ _j ∈ Ioi i, 4) * 2 ^ n, by positivity, fun x ↦ ?_⟩
  have hn : ((∏ i, (1 + x i ^ 2)⁻¹) ^ (n - 1)) * ∏ i, (1 + x i ^ 2)⁻¹ =
      ((∏ i, (1 + x i ^ 2)) ^ n)⁻¹ := by
    rcases n with _ | n
    · simp
    · rw [Nat.add_sub_cancel, ← pow_succ, prod_inv_distrib, inv_pow]
  have hw := prod_prod_Ioi_mul fun i ↦ (1 + x i ^ 2)⁻¹
  rw [Fintype.card_fin] at hw
  have hv : ∏ i, ∏ j ∈ Ioi i, (x j - x i) ^ 2 = |(vandermonde x).det| ^ 2 := by
    simp only [sq_abs, det_vandermonde, prod_pow]
  rw [← hn, ← hw, ← hv]
  simp only [norm_exp_cayleyAngle_mul_I_sub_sq, div_eq_mul_inv, mul_inv, prod_mul_distrib,
    prod_const, card_univ, Fintype.card_fin]
  ring

/-! ### The change of variables -/

/-- The product `n`-fold Cayley angle map carries Lebesgue measure on `ℝⁿ` with the density
`∏ⱼ 2 / (1 + xⱼ²)` to Lebesgue measure on `[0, 2π)ⁿ`. -/
private theorem measurePreserving_pi_cayleyAngle (n : ℕ) :
    MeasurePreserving (fun (x : Fin n → ℝ) i ↦ cayleyAngle (x i))
      ((volume : Measure (Fin n → ℝ)).withDensity fun x ↦
        ENNReal.ofReal (∏ i, (2 * (1 + x i ^ 2)⁻¹)))
      (Measure.pi fun _ ↦ volume.restrict (Set.Ico 0 (2 * Real.pi))) := by
  have h := measurePreserving_pi (fun _ : Fin n ↦ _) (fun _ : Fin n ↦ _)
    fun _ ↦ measurePreserving_cayleyAngle
  rw [pi_withDensity _ fun _ ↦ by fun_prop] at h
  have hd (x : Fin n → ℝ) : ∏ i, ENNReal.ofReal (2 * (1 + x i ^ 2)⁻¹) =
      ENNReal.ofReal (∏ i, (2 * (1 + x i ^ 2)⁻¹)) :=
    (ENNReal.ofReal_prod_of_nonneg fun i _ ↦ by positivity).symm
  simp_rw [hd, Measure.restrict_congr_set Ioo_ae_eq_Ico] at h
  exact h

/-- The Haar average `∫ f(V diag(e^{iθ}) V⁻¹) dV` over the conjugates of the diagonal unitary
matrix with eigenangles `θ` does not depend on the order of the angles. -/
private theorem lintegral_conj_unitaryTorusHom_comp_perm (f : unitaryGroup (Fin n) ℂ → ℝ≥0∞)
    (z : Fin n → Circle) (σ : Equiv.Perm (Fin n)) :
    ∫⁻ V, f (V * unitaryTorusHom (Fin n) (z ∘ σ) * V⁻¹) ∂haarProb (unitaryGroup (Fin n) ℂ) =
      ∫⁻ V, f (V * unitaryTorusHom (Fin n) z * V⁻¹) ∂haarProb (unitaryGroup (Fin n) ℂ) := by
  let P : unitaryGroup (Fin n) ℂ := permutationUnitary σ⁻¹
  have hP : P * unitaryTorusHom (Fin n) z * P⁻¹ = unitaryTorusHom (Fin n) (z ∘ σ) := by
    have h := unitaryTorusNormalizer_mul_unitaryTorusHom_mul_inv
      ⟨permutationUnitary σ⁻¹, permutationUnitary_mem_normalizer σ⁻¹⟩ z
    rw [unitaryTorusNormalizerPerm_permutationUnitary] at h
    exact h
  rw [← lintegral_mul_right_eq_self
    (fun V ↦ f (V * unitaryTorusHom (Fin n) z * V⁻¹)) P]
  refine lintegral_congr fun V ↦ ?_
  rw [← hP]
  group

/-- The map `(θ, V) ↦ V diag(e^{iθ}) V⁻¹` is measurable. -/
private theorem measurable_conj_unitaryTorusHom_circleExp :
    Measurable fun p : (Fin n → ℝ) × unitaryGroup (Fin n) ℂ ↦
      p.2 * unitaryTorusHom (Fin n) (fun j ↦ Circle.exp (p.1 j)) * p.2⁻¹ :=
  Continuous.measurable (by fun_prop)

/-- Weyl's integration formula with an unspecified constant, in the coordinates of the strictly
decreasing chamber of Hermitian eigenvalues. -/
private theorem exists_lintegral_haarProb_eq_setLIntegral_strictAnti (n : ℕ) :
    ∃ C : ℝ≥0∞, ∀ f : unitaryGroup (Fin n) ℂ → ℝ≥0∞, Measurable f →
      ∫⁻ U, f U ∂haarProb (unitaryGroup (Fin n) ℂ) =
        C * ∫⁻ x in {x : Fin n → ℝ | StrictAnti x},
          ENNReal.ofReal (|(vandermonde x).det| ^ 2 * ((∏ i, (1 + x i ^ 2)) ^ n)⁻¹) *
            ∫⁻ V, f (V * unitaryTorusHom (Fin n) (fun j ↦ Circle.exp (cayleyAngle (x j))) * V⁻¹)
              ∂haarProb (unitaryGroup (Fin n) ℂ) := by
  obtain ⟨c, -, hc⟩ := exists_lintegral_selfAdjoint_spectral (n := n) (𝕜 := ℂ)
  refine ⟨ENNReal.ofReal (2 ^ n ^ 2 / unitaryGroupVolume n) *
    (ENNReal.ofReal ((2 : ℝ) ^ (-(((n : ℝ) * ((n : ℝ) - 1)) / 2))) * c), fun f hf ↦ ?_⟩
  rw [← lintegral_mul_left_eq_self f (-1), lintegral_haarProb_eq_lintegral_cayley,
    hermitianLebesgue_eq_smul_volume, lintegral_smul_measure, hc _ ?_, smul_eq_mul]
  · simp_rw [mul_assoc]
    congr 3
    refine lintegral_congr fun x ↦ ?_
    rw [finrank_real_complex, ENNReal.ofReal_mul (by positivity), mul_assoc]
    congr 1
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun V ↦ ?_
    rw [normSq_det_one_sub_I_smul_selfAdjointConj, cayley_selfAdjointConj,
      ← neg_cayley_selfAdjointDiagonal, neg_one_mul, ← neg_mul, ← mul_neg, mul_assoc]
  · exact (((Continuous.measurable (by fun_prop)).inv).ennreal_ofReal.mul
      (hf.comp (continuous_const.mul continuous_cayley).measurable)).aemeasurable

/-- Folding a symmetric integral over `ℝⁿ` onto the strictly decreasing chamber. -/
private theorem lintegral_eq_factorial_mul_setLIntegral_strictAnti {G : (Fin n → ℝ) → ℝ≥0∞}
    (hGσ : ∀ (σ : Equiv.Perm (Fin n)) x, G (x ∘ σ) = G x) :
    ∫⁻ x, G x = n ! * ∫⁻ x in {x : Fin n → ℝ | StrictAnti x}, G x := by
  have hρ (σ : Equiv.Perm (Fin n)) : MeasurePreserving (fun x : Fin n → ℝ ↦ x ∘ σ)
      volume volume := by
    rw [volume_pi]
    simpa only [withDensity_one] using
      measurePreserving_comp_perm_withDensity_pi (ν := (volume : Measure ℝ)) (f := 1) (σ := σ)
        fun _ ↦ rfl
  rw [Probability.lintegral_eq_factorial_mul_setLIntegral_setOf_strictMono_comp hρ
    (Probability.ae_injective_pi fun _ ↦ volume) hGσ Fin.revPerm, setOf_strictMono_comp_revPerm]

/-- **The change of variables `θⱼ = π + 2 arctan xⱼ`** in integrals against the squared
Vandermonde product of the points `e^{iθⱼ}` over `[0, 2π)ⁿ`. -/
private theorem exists_lintegral_prod_norm_exp_sub_sq_mul_eq (n : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ Φ : (Fin n → ℝ) → ℝ≥0∞, Measurable Φ →
      ∫⁻ θ, ENNReal.ofReal (∏ i : Fin n, ∏ j ∈ Ioi i, ‖exp (θ j * I) - exp (θ i * I)‖ ^ 2) * Φ θ
          ∂Measure.pi (fun _ ↦ volume.restrict (Set.Ico 0 (2 * Real.pi))) =
        ENNReal.ofReal c * ∫⁻ x : Fin n → ℝ,
          ENNReal.ofReal (|(vandermonde x).det| ^ 2 * ((∏ i, (1 + x i ^ 2)) ^ n)⁻¹) *
            Φ fun i ↦ cayleyAngle (x i) := by
  obtain ⟨c, hc, h⟩ := exists_prod_norm_exp_cayleyAngle_sub_sq_mul_prod n
  refine ⟨c, hc, fun Φ hΦ ↦ ?_⟩
  have hangle := measurePreserving_pi_cayleyAngle n
  let W (θ : Fin n → ℝ) : ℝ≥0∞ :=
    ENNReal.ofReal (∏ i : Fin n, ∏ j ∈ Ioi i, ‖exp (θ j * I) - exp (θ i * I)‖ ^ 2) * Φ θ
  have hW : Measurable W := (Continuous.measurable (by fun_prop)).ennreal_ofReal.mul hΦ
  have hJ : Measurable fun x : Fin n → ℝ ↦ ENNReal.ofReal (∏ i, (2 * (1 + x i ^ 2)⁻¹)) := by
    fun_prop
  rw [← hangle.lintegral_comp hW, lintegral_withDensity_eq_lintegral_mul _ hJ
    (g := fun x ↦ W fun i ↦ cayleyAngle (x i)) (hW.comp hangle.measurable),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun x ↦ ?_
  simp only [W, Pi.mul_apply]
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul hc.le, ← h, mul_comm (∏ i, _)]

/-- **Weyl's integration formula**, for the Haar average over conjugates and with an unspecified
constant. -/
private theorem exists_lintegral_haarProb_eq_mul_lintegral_pi (n : ℕ) :
    ∃ C : ℝ≥0∞, ∀ f : unitaryGroup (Fin n) ℂ → ℝ≥0∞, Measurable f →
      ∫⁻ U, f U ∂haarProb (unitaryGroup (Fin n) ℂ) =
        C * ∫⁻ θ, ENNReal.ofReal
            (∏ i : Fin n, ∏ j ∈ Ioi i, ‖exp (θ j * I) - exp (θ i * I)‖ ^ 2) *
            ∫⁻ V, f (V * unitaryTorusHom (Fin n) (fun j ↦ Circle.exp (θ j)) * V⁻¹)
              ∂haarProb (unitaryGroup (Fin n) ℂ)
          ∂Measure.pi fun _ ↦ volume.restrict (Set.Ico 0 (2 * Real.pi)) := by
  obtain ⟨C, hC⟩ := exists_lintegral_haarProb_eq_setLIntegral_strictAnti n
  obtain ⟨c, hc, hcW⟩ := exists_lintegral_prod_norm_exp_sub_sq_mul_eq n
  refine ⟨C * ((n ! : ℝ≥0∞)⁻¹ * (ENNReal.ofReal c)⁻¹), fun f hf ↦ ?_⟩
  let Φ (θ : Fin n → ℝ) : ℝ≥0∞ :=
    ∫⁻ V, f (V * unitaryTorusHom (Fin n) (fun j ↦ Circle.exp (θ j)) * V⁻¹)
      ∂haarProb (unitaryGroup (Fin n) ℂ)
  have hΦ : Measurable Φ :=
    Measurable.lintegral_prod_right (hf.comp measurable_conj_unitaryTorusHom_circleExp)
  let G (x : Fin n → ℝ) : ℝ≥0∞ :=
    ENNReal.ofReal (|(vandermonde x).det| ^ 2 * ((∏ i, (1 + x i ^ 2)) ^ n)⁻¹) *
      Φ fun i ↦ cayleyAngle (x i)
  have hGσ (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) : G (x ∘ σ) = G x := by
    have h1 : Φ (fun i ↦ cayleyAngle ((x ∘ σ) i)) = Φ fun i ↦ cayleyAngle (x i) :=
      lintegral_conj_unitaryTorusHom_comp_perm f (fun j ↦ Circle.exp (cayleyAngle (x j))) σ
    have h2 : ∏ i, (1 + (x ∘ σ) i ^ 2) = ∏ i, (1 + x i ^ 2) :=
      Equiv.prod_comp σ fun i ↦ 1 + x i ^ 2
    simp only [G]
    rw [h1, h2, abs_det_vandermonde_comp_perm]
  have hn : (n ! : ℝ≥0∞) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.2 hc).ne'
  rw [hC f hf, hcW Φ hΦ, lintegral_eq_factorial_mul_setLIntegral_strictAnti hGσ, mul_assoc C,
    mul_assoc (_⁻¹), ENNReal.inv_mul_cancel_left hc0 ENNReal.ofReal_ne_top,
    ENNReal.inv_mul_cancel_left hn (ENNReal.natCast_ne_top _)]

/-! ### Weyl's integration formula -/

/-- **Eigenangles and eigenvectors of a Haar unitary matrix** (Anderson–Guionnet–Zeitouni,
Proposition 4.1.6): the Haar probability law of `U(n)` is the law of `V diag(e^{iθ}) V⁻¹` for
independent `θ`, with density `((2π) ^ n n!)⁻¹ ∏_{i<j} |e^{iθⱼ} - e^{iθᵢ}|²` on `[0, 2π) ^ n`
(`TauCeti.Probability.determinantalEnsemble_cueFunction`), and `V` with Haar probability law. -/
theorem haarProb_unitaryGroup_eq_map (n : ℕ) :
    haarProb (unitaryGroup (Fin n) ℂ) =
      ((determinantalEnsemble (volume.restrict (Set.Ico 0 (2 * Real.pi)))
        (fun k : Fin n ↦ Probability.cueFunction k)).prod
          (haarProb (unitaryGroup (Fin n) ℂ))).map
        fun p ↦ p.2 * unitaryTorusHom (Fin n) (fun j ↦ Circle.exp (p.1 j)) * p.2⁻¹ := by
  obtain ⟨C, hC⟩ := exists_lintegral_haarProb_eq_mul_lintegral_pi n
  have hC1 : C = ENNReal.ofReal ((2 * Real.pi) ^ n * n !)⁻¹ := by
    have h := hC 1 measurable_one
    simp only [Pi.one_apply, lintegral_one, measure_univ, mul_one,
      Probability.lintegral_prod_norm_exp_mul_I_sub_sq] at h
    rw [ENNReal.ofReal_inv_of_pos (by positivity)]
    exact ENNReal.eq_inv_of_mul_eq_one_left h.symm
  refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
  have hfm : Measurable fun p : (Fin n → ℝ) × unitaryGroup (Fin n) ℂ ↦
      f (p.2 * unitaryTorusHom (Fin n) (fun j ↦ Circle.exp (p.1 j)) * p.2⁻¹) :=
    hf.comp measurable_conj_unitaryTorusHom_circleExp
  rw [hC f hf, lintegral_map hf measurable_conj_unitaryTorusHom_circleExp,
    lintegral_prod _ hfm.aemeasurable,
    Probability.determinantalEnsemble_cueFunction,
    lintegral_withDensity_eq_lintegral_mul _ (Continuous.measurable (by fun_prop)).ennreal_ofReal
      hfm.lintegral_prod_right,
    ← lintegral_const_mul' _ _ (hC1 ▸ ENNReal.ofReal_ne_top)]
  refine lintegral_congr fun θ ↦ ?_
  rw [Pi.mul_apply, hC1, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]

/-- An almost everywhere measurable class function on `U(n)` stays almost everywhere measurable
on the diagonal matrices `diag(e^{iθ})`, for the CUE eigenangle law of `θ`. -/
theorem aemeasurable_comp_unitaryTorusHom_circleExp {X : Type*} [MeasurableSpace X]
    {f : unitaryGroup (Fin n) ℂ → X} (hf : AEMeasurable f (haarProb (unitaryGroup (Fin n) ℂ)))
    (hfc : ∀ U V, f (V * U * V⁻¹) = f U) :
    AEMeasurable (fun θ : Fin n → ℝ ↦ f (unitaryTorusHom (Fin n) fun j ↦ Circle.exp (θ j)))
      (determinantalEnsemble (volume.restrict (Set.Ico 0 (2 * Real.pi)))
        (fun k : Fin n ↦ Probability.cueFunction k)) := by
  have hm := measurable_conj_unitaryTorusHom_circleExp (n := n)
  obtain ⟨g, hg, h⟩ := hf
  rw [haarProb_unitaryGroup_eq_map] at h
  have h' := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae
    (ae_of_ae_map hm.aemeasurable h))
  -- By Fubini, some fixed conjugation agrees with the measurable version at almost every `θ`.
  obtain ⟨V, hV⟩ := h'.exists
  refine ⟨_, hg.comp (hm.comp (measurable_id.prodMk (measurable_const (a := V)))),
    hV.mono fun θ hθ ↦ ?_⟩
  simpa only [Prod.swap_prod_mk, hfc, Function.comp_apply, id] using hθ

/-- **The law of a class function of a Haar unitary matrix** `U` is the law of the same function of
`diag(e^{iθ})` for `θ` with the density `((2π) ^ n n!)⁻¹ ∏_{i<j} |e^{iθⱼ} - e^{iθᵢ}|²` on
`[0, 2π) ^ n`. -/
theorem map_haarProb_unitaryGroup_of_conj_eq {X : Type*} [MeasurableSpace X]
    {f : unitaryGroup (Fin n) ℂ → X} (hf : AEMeasurable f (haarProb (unitaryGroup (Fin n) ℂ)))
    (hfc : ∀ U V, f (V * U * V⁻¹) = f U) :
    (haarProb (unitaryGroup (Fin n) ℂ)).map f =
      (determinantalEnsemble (volume.restrict (Set.Ico 0 (2 * Real.pi)))
        (fun k : Fin n ↦ Probability.cueFunction k)).map
          fun θ ↦ f (unitaryTorusHom (Fin n) fun j ↦ Circle.exp (θ j)) := by
  have hT := aemeasurable_comp_unitaryTorusHom_circleExp hf hfc
  have hm := measurable_conj_unitaryTorusHom_circleExp (n := n)
  have hfst : MeasurePreserving (Prod.fst : (Fin n → ℝ) × unitaryGroup (Fin n) ℂ → Fin n → ℝ)
      ((determinantalEnsemble (volume.restrict (Set.Ico 0 (2 * Real.pi)))
        (fun k : Fin n ↦ Probability.cueFunction k)).prod (haarProb (unitaryGroup (Fin n) ℂ)))
      (determinantalEnsemble (volume.restrict (Set.Ico 0 (2 * Real.pi)))
        (fun k : Fin n ↦ Probability.cueFunction k)) := measurePreserving_fst
  have hf' := hf
  rw [haarProb_unitaryGroup_eq_map] at hf'
  conv_lhs => rw [haarProb_unitaryGroup_eq_map]
  rw [AEMeasurable.map_map_of_aemeasurable hf' hm.aemeasurable]
  conv_rhs => rw [← hfst.map_eq]
  rw [AEMeasurable.map_map_of_aemeasurable (hfst.map_eq.symm ▸ hT) measurable_fst.aemeasurable]
  simp only [Function.comp_def, hfc]

/-- **Weyl's integration formula** for nonnegative class functions `f` on `U(n)`
(Anderson–Guionnet–Zeitouni, (4.1.6)):
`∫ f(U) dU = ((2π) ^ n n!)⁻¹ ∫_{[0, 2π) ^ n} f(diag(e^{iθ})) ∏_{i<j} |e^{iθⱼ} - e^{iθᵢ}|² dθ`. -/
theorem lintegral_haarProb_unitaryGroup_of_conj_eq {f : unitaryGroup (Fin n) ℂ → ℝ≥0∞}
    (hf : AEMeasurable f (haarProb (unitaryGroup (Fin n) ℂ)))
    (hfc : ∀ U V, f (V * U * V⁻¹) = f U) :
    ∫⁻ U, f U ∂haarProb (unitaryGroup (Fin n) ℂ) =
      ENNReal.ofReal ((2 * Real.pi) ^ n * n !)⁻¹ *
        ∫⁻ θ, ENNReal.ofReal
            (∏ i : Fin n, ∏ j ∈ Ioi i, ‖exp (θ j * I) - exp (θ i * I)‖ ^ 2) *
            f (unitaryTorusHom (Fin n) fun j ↦ Circle.exp (θ j))
          ∂Measure.pi fun _ ↦ volume.restrict (Set.Ico 0 (2 * Real.pi)) := by
  have hT := aemeasurable_comp_unitaryTorusHom_circleExp hf hfc
  have h := congrArg (fun ν ↦ ∫⁻ t, t ∂ν) (map_haarProb_unitaryGroup_of_conj_eq hf hfc)
  simp only [lintegral_map' aemeasurable_id' hf, lintegral_map' aemeasurable_id' hT] at h
  rw [Probability.determinantalEnsemble_cueFunction] at h hT
  rw [h, lintegral_withDensity_eq_lintegral_mul₀'
    (Continuous.measurable (by fun_prop)).ennreal_ofReal.aemeasurable hT,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun θ ↦ ?_
  rw [Pi.mul_apply, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]

/-- **Weyl's integration formula** for class functions `f` on `U(n)` with values in a real normed
space:
`∫ f(U) dU = ((2π) ^ n n!)⁻¹ ∫_{[0, 2π) ^ n} ∏_{i<j} |e^{iθⱼ} - e^{iθᵢ}|² f(diag(e^{iθ})) dθ`. -/
theorem integral_haarProb_unitaryGroup_of_conj_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : unitaryGroup (Fin n) ℂ → E}
    (hf : AEStronglyMeasurable f (haarProb (unitaryGroup (Fin n) ℂ)))
    (hfc : ∀ U V, f (V * U * V⁻¹) = f U) :
    ∫ U, f U ∂haarProb (unitaryGroup (Fin n) ℂ) =
      ((2 * Real.pi) ^ n * n !)⁻¹ •
        ∫ θ, (∏ i : Fin n, ∏ j ∈ Ioi i, ‖exp (θ j * I) - exp (θ i * I)‖ ^ 2) •
            f (unitaryTorusHom (Fin n) fun j ↦ Circle.exp (θ j))
          ∂Measure.pi fun _ ↦ volume.restrict (Set.Ico 0 (2 * Real.pi)) := by
  have hf' := hf
  rw [haarProb_unitaryGroup_eq_map] at hf'
  have hw : Measurable fun θ : Fin n → ℝ ↦ ((2 * Real.pi) ^ n * n !)⁻¹ *
      ∏ i : Fin n, ∏ j ∈ Ioi i, ‖exp (θ j * I) - exp (θ i * I)‖ ^ 2 :=
    Continuous.measurable (by fun_prop)
  conv_lhs => rw [haarProb_unitaryGroup_eq_map]
  rw [integral_map measurable_conj_unitaryTorusHom_circleExp.aemeasurable hf']
  simp only [hfc]
  rw [integral_fun_fst fun θ : Fin n → ℝ ↦ f (unitaryTorusHom (Fin n) fun j ↦ Circle.exp (θ j)),
    probReal_univ, one_smul, Probability.determinantalEnsemble_cueFunction,
    integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top), ← integral_smul]
  refine integral_congr_ae (.of_forall fun θ ↦ ?_)
  simp only [ENNReal.toReal_ofReal (show 0 ≤ ((2 * Real.pi) ^ n * n !)⁻¹ * ∏ i : Fin n,
    ∏ j ∈ Ioi i, ‖exp (θ j * I) - exp (θ i * I)‖ ^ 2 by positivity), mul_smul]

end TauCeti
