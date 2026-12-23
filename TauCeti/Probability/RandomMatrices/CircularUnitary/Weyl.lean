/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import TauCeti.Analysis.Matrix.UnitaryGroup.Eigenflag
public import TauCeti.Probability.RandomMatrices.CircularUnitary.Kernel
public import TauCeti.RepresentationTheory.Compact.Haar
public import TauCeti.Topology.Algebra.UnitaryGroup
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.Matrix.UnitaryGroup.MaximalTorus
import TauCeti.LinearAlgebra.Vandermonde
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.MeasureTheory.MeasurableSpace.Embedding
import TauCeti.MeasureTheory.Measure.CayleyAngle
import TauCeti.MeasureTheory.Measure.Haar.Matrix.Unitary
import TauCeti.MeasureTheory.Measure.SelfAdjointMatrix.SpectralIntegration
import TauCeti.Probability.Distributions.OrderStatistic.Joint
import TauCeti.Topology.MetricSpace.Polish.Matrix

/-!
# Weyl's integration formula on `U(n)`

A unitary matrix with Haar probability law is `V diag(e^{iθ₁}, …, e^{iθₙ}) V⁻¹` for independent
eigenangles `θ` and eigenvectors `V`: the angles have the density
`((2π) ^ n n!)⁻¹ ∏_{i<j} |e^{iθⱼ} - e^{iθᵢ}|²` on `[0, 2π) ^ n`, which is the determinantal ensemble
of the characters `TauCeti.Probability.cueFunction k`, `k < n`, and `V` is Haar distributed on
`U(n)` (`TauCeti.haarProb_unitaryGroup_eq_map`). The matrix depends on `V` only through the
eigenflag, its class modulo the diagonal torus `T`, so it is also given by the eigenangles and an
independent Haar distributed eigenflag in `U(n) ⧸ T`
(`TauCeti.haarProb_unitaryGroup_eq_map_unitaryOfEigenflag`). For a class function `f` that is
almost everywhere measurable for Haar measure, or almost everywhere strongly measurable when its
values lie in a normed space, the conjugation disappears, and this is **Weyl's integration formula**

`∫ f(U) dU = ((2π) ^ n n!)⁻¹ ∫_{[0, 2π) ^ n} f(diag(e^{iθ})) ∏_{i<j} |e^{iθⱼ} - e^{iθᵢ}|² dθ`

(`TauCeti.lintegral_haarProb_unitaryGroup_of_conjInvariant`,
`TauCeti.integral_haarProb_unitaryGroup_of_conjInvariant`). So the circular unitary ensemble, the
Haar probability law of `U(n)`, has the eigenangle density above.

The proof goes through the Hermitian matrices. In Cayley coordinates `U = (1 + i H) (1 - i H)⁻¹` the
Haar probability is `|det (1 - i H)|^(-2 n) dH` up to a constant
(`TauCeti.lintegral_haarProb_unitaryGroup_eq_lintegral_cayley`). The spectral decomposition of
Lebesgue measure on Hermitian matrices, `TauCeti.exists_lintegral_selfAdjoint_spectral`
(Anderson–Guionnet–Zeitouni, Theorem 2.5.2), writes `H = V diag(x) V⁻¹` with `V` Haar distributed
and `x` of density proportional to `∏_{i<j} (xⱼ - xᵢ)²` on the strictly decreasing chamber. The
eigenvalues of `-U`, which is again Haar distributed, are `e^{iθⱼ}` for the angles
`θⱼ = π + 2 arctan xⱼ ∈ (0, 2π)`. These angles turn `∏ⱼ (1 + xⱼ²)⁻ⁿ ∏_{i<j} (xⱼ - xᵢ)² dx` into a
multiple of `∏_{i<j} |e^{iθⱼ} - e^{iθᵢ}|² dθ`, since
`|e^{iθⱼ} - e^{iθᵢ}|² = 4 (xⱼ - xᵢ)² / ((1 + xᵢ²) (1 + xⱼ²))` and `dθⱼ = 2 dxⱼ / (1 + xⱼ²)`. The
constant is fixed by the total mass, `TauCeti.Probability.integral_prod_norm_exp_mul_I_sub_sq`.

## Main results

* `TauCeti.haarProb_unitaryGroup_eq_map`: Haar probability on `U(n)` is the law of
  `V diag(e^{iθ}) V⁻¹` for independent CUE eigenangles `θ` and a Haar unitary `V`.
* `TauCeti.haarProb_unitaryGroup_eq_map_unitaryOfEigenflag`: the same with the eigenflag `V T` in
  place of `V`.
* `TauCeti.map_haarProb_unitaryGroup_of_conjInvariant`: the law of a Haar-a.e. measurable class
  function of a Haar unitary matrix.
* `TauCeti.lintegral_haarProb_unitaryGroup_of_conjInvariant`,
  `TauCeti.integral_haarProb_unitaryGroup_of_conjInvariant`: Weyl's integration formula for
  Haar-a.e. measurable nonnegative class functions and for Haar-a.e. strongly measurable class
  functions with values in a real normed space.

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press (2010), Theorem 2.5.2, Proposition 4.1.6 and (4.1.6).
* L. K. Hua, *Harmonic Analysis of Functions of Several Complex Variables in the Classical Domains*,
  American Mathematical Society (1963), Chapter III (the Cayley coordinates).
* H. Weyl, *The Classical Groups*, Princeton University Press (1939), Chapter VII.
-/

public section

noncomputable section

open Complex Finset Matrix Matrix.UnitaryGroup MeasureTheory ProbabilityTheory
open scoped ENNReal Nat TauCeti.SelfAdjointMatrix

namespace TauCeti

variable {n : ℕ}

/-! ### The change of variables -/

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
  rw [← lintegral_mul_left_eq_self f (-1), lintegral_haarProb_unitaryGroup_eq_lintegral_cayley,
    hermitianLebesgue_eq_smul_volume, lintegral_smul_measure, hc _ ?_, smul_eq_mul]
  · simp_rw [mul_assoc]
    congr 3
    refine lintegral_congr fun x ↦ ?_
    rw [finrank_real_complex, ENNReal.ofReal_mul (by positivity), mul_assoc]
    congr 1
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun V ↦ ?_
    rw [normSq_det_one_sub_I_smul_selfAdjointConj_diagonal, selfAdjoint.cayley_selfAdjointConj,
      ← selfAdjoint.neg_cayley_selfAdjointDiagonal, neg_one_mul, ← neg_mul, ← mul_neg, mul_assoc]
  · exact (((Continuous.measurable (by fun_prop)).inv).ennreal_ofReal.mul
      (hf.comp (continuous_const.mul selfAdjoint.continuous_cayley).measurable)).aemeasurable

/-- **The change of variables `θⱼ = π + 2 arctan xⱼ`** in integrals against the squared
Vandermonde product of the points `e^{iθⱼ}` over `[0, 2π)ⁿ`. -/
private theorem exists_lintegral_prod_norm_exp_sub_sq_mul_eq (n : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ Φ : (Fin n → ℝ) → ℝ≥0∞,
      ∫⁻ θ, ENNReal.ofReal (∏ i : Fin n, ∏ j ∈ Ioi i, ‖exp (θ j * I) - exp (θ i * I)‖ ^ 2) * Φ θ
          ∂Measure.pi (fun _ ↦ volume.restrict (Set.Ico 0 (2 * Real.pi))) =
        ENNReal.ofReal c * ∫⁻ x : Fin n → ℝ,
          ENNReal.ofReal (|(vandermonde x).det| ^ 2 * ((∏ i, (1 + x i ^ 2)) ^ n)⁻¹) *
            Φ fun i ↦ cayleyAngle (x i) := by
  obtain ⟨c, hc, h⟩ := exists_prod_norm_exp_cayleyAngle_sub_sq_mul_prod n
  refine ⟨c, hc, fun Φ ↦ ?_⟩
  have hangle := measurePreserving_pi_cayleyAngle (Fin n)
  simp_rw [Measure.restrict_congr_set Ioo_ae_eq_Ico] at hangle
  let W (θ : Fin n → ℝ) : ℝ≥0∞ :=
    ENNReal.ofReal (∏ i : Fin n, ∏ j ∈ Ioi i, ‖exp (θ j * I) - exp (θ i * I)‖ ^ 2) * Φ θ
  have hemb : MeasurableEmbedding fun (x : Fin n → ℝ) i ↦ cayleyAngle (x i) :=
    .piMap (fun _ ↦ measurableEmbedding_cayleyAngle) (Set.to_countable _)
  have hJ : Measurable fun x : Fin n → ℝ ↦ ENNReal.ofReal (∏ i, (2 * (1 + x i ^ 2)⁻¹)) := by
    fun_prop
  rw [← hangle.lintegral_comp_emb hemb W, lintegral_withDensity_eq_lintegral_mul_non_measurable _ hJ
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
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
  rw [hC f hf, hcW Φ, volume_pi,
    Probability.lintegral_pi_eq_factorial_mul_setLIntegral_setOf_strictAnti measurableSet_lt' hGσ,
    mul_assoc C, mul_assoc (_⁻¹), ENNReal.inv_mul_cancel_left hc0 ENNReal.ofReal_ne_top,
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

/-- **Eigenangles and eigenflag of a Haar unitary matrix**: the Haar probability law of `U(n)` is
the law of the unitary matrix with the eigenvalues `e^{iθ}` and the eigenflag `q`, where the vector
`θ` and the eigenflag `q` are independent, `θ` has the density
`((2π) ^ n n!)⁻¹ ∏_{i<j} |e^{iθⱼ} - e^{iθᵢ}|²` on `[0, 2π) ^ n`, and `q` has the image of Haar
probability on the flag manifold `U(n) ⧸ T`, for the diagonal torus `T`. -/
theorem haarProb_unitaryGroup_eq_map_unitaryOfEigenflag (n : ℕ) :
    haarProb (unitaryGroup (Fin n) ℂ) =
      ((determinantalEnsemble (volume.restrict (Set.Ico 0 (2 * Real.pi)))
        (fun k : Fin n ↦ Probability.cueFunction k)).prod
          ((haarProb (unitaryGroup (Fin n) ℂ)).map
            (QuotientGroup.mk (s := unitaryTorus (Fin n))))).map
        fun p ↦ unitaryOfEigenflag (fun j ↦ Circle.exp (p.1 j)) p.2 := by
  -- `U(n)` is a compact subset of a Polish space and the torus is closed, so the quotient σ-algebra
  -- on the flag manifold is its Borel σ-algebra.
  have : PolishSpace (unitaryGroup (Fin n) ℂ) :=
    Matrix.isCompact_unitaryGroup.isClosed.polishSpace
  have : IsClosed (unitaryTorus (Fin n) : Set (unitaryGroup (Fin n) ℂ)) :=
    isTorus_unitaryTorus.isClosed
  have hq : Measurable (QuotientGroup.mk (s := unitaryTorus (Fin n))) :=
    QuotientGroup.continuous_mk.measurable
  have hm : Measurable fun p : (Fin n → ℝ) × (unitaryGroup (Fin n) ℂ ⧸ unitaryTorus (Fin n)) ↦
      unitaryOfEigenflag (fun j ↦ Circle.exp (p.1 j)) p.2 :=
    (continuous_unitaryOfEigenflag.comp
      (f := fun p : (Fin n → ℝ) × (unitaryGroup (Fin n) ℂ ⧸ unitaryTorus (Fin n)) ↦
        (fun j ↦ Circle.exp (p.1 j), p.2)) (by fun_prop)).measurable
  have h := Measure.map_prod_map (determinantalEnsemble (volume.restrict (Set.Ico 0 (2 * Real.pi)))
    fun k : Fin n ↦ Probability.cueFunction k) (haarProb (unitaryGroup (Fin n) ℂ)) measurable_id hq
  rw [Measure.map_id] at h
  rw [h, Measure.map_map hm (measurable_id.prodMap hq)]
  simpa only [Function.comp_def, Prod.map_fst, Prod.map_snd, id_eq, unitaryOfEigenflag_mk] using
    haarProb_unitaryGroup_eq_map n

/-- An almost everywhere measurable class function on `U(n)` stays almost everywhere measurable
on the diagonal matrices `diag(e^{iθ})`, for the CUE eigenangle law of `θ`. -/
theorem aemeasurable_comp_unitaryTorusHom_circleExp_of_conjInvariant {X : Type*} [MeasurableSpace X]
    {f : unitaryGroup (Fin n) ℂ → X} (hf : AEMeasurable f (haarProb (unitaryGroup (Fin n) ℂ)))
    (hfc : ∀ U V, f (V * U * V⁻¹) = f U) :
    AEMeasurable (fun θ : Fin n → ℝ ↦ f (unitaryTorusHom (Fin n) fun j ↦ Circle.exp (θ j)))
      (determinantalEnsemble (volume.restrict (Set.Ico 0 (2 * Real.pi)))
        (fun k : Fin n ↦ Probability.cueFunction k)) := by
  rw [haarProb_unitaryGroup_eq_map] at hf
  -- For almost every fixed conjugation `V`, the section in `θ` is almost everywhere measurable.
  obtain ⟨V, hV⟩ := (hf.comp_measurable
    measurable_conj_unitaryTorusHom_circleExp).prod_swap.prodMk_left.exists
  simpa only [Function.comp_apply, Prod.swap_prod_mk, hfc] using hV

/-- **The law of a class function of a Haar unitary matrix** `U`, for a class function that is
almost everywhere measurable for Haar measure, is the law of the same function of `diag(e^{iθ})` for
`θ` with the density `((2π) ^ n n!)⁻¹ ∏_{i<j} |e^{iθⱼ} - e^{iθᵢ}|²` on `[0, 2π) ^ n`. -/
theorem map_haarProb_unitaryGroup_of_conjInvariant {X : Type*} [MeasurableSpace X]
    {f : unitaryGroup (Fin n) ℂ → X} (hf : AEMeasurable f (haarProb (unitaryGroup (Fin n) ℂ)))
    (hfc : ∀ U V, f (V * U * V⁻¹) = f U) :
    (haarProb (unitaryGroup (Fin n) ℂ)).map f =
      (determinantalEnsemble (volume.restrict (Set.Ico 0 (2 * Real.pi)))
        (fun k : Fin n ↦ Probability.cueFunction k)).map
          fun θ ↦ f (unitaryTorusHom (Fin n) fun j ↦ Circle.exp (θ j)) := by
  have hT := aemeasurable_comp_unitaryTorusHom_circleExp_of_conjInvariant hf hfc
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

/-- **Weyl's integration formula** for nonnegative class functions `f` on `U(n)` that are almost
everywhere measurable for Haar measure (Anderson–Guionnet–Zeitouni, (4.1.6)):
`∫ f(U) dU = ((2π) ^ n n!)⁻¹ ∫_{[0, 2π) ^ n} f(diag(e^{iθ})) ∏_{i<j} |e^{iθⱼ} - e^{iθᵢ}|² dθ`. -/
theorem lintegral_haarProb_unitaryGroup_of_conjInvariant {f : unitaryGroup (Fin n) ℂ → ℝ≥0∞}
    (hf : AEMeasurable f (haarProb (unitaryGroup (Fin n) ℂ)))
    (hfc : ∀ U V, f (V * U * V⁻¹) = f U) :
    ∫⁻ U, f U ∂haarProb (unitaryGroup (Fin n) ℂ) =
      ENNReal.ofReal ((2 * Real.pi) ^ n * n !)⁻¹ *
        ∫⁻ θ, ENNReal.ofReal
            (∏ i : Fin n, ∏ j ∈ Ioi i, ‖exp (θ j * I) - exp (θ i * I)‖ ^ 2) *
            f (unitaryTorusHom (Fin n) fun j ↦ Circle.exp (θ j))
          ∂Measure.pi fun _ ↦ volume.restrict (Set.Ico 0 (2 * Real.pi)) := by
  have hT := aemeasurable_comp_unitaryTorusHom_circleExp_of_conjInvariant hf hfc
  have h := (IdentDistrib.mk hf hT (map_haarProb_unitaryGroup_of_conjInvariant hf hfc)).lintegral_eq
  rw [Probability.determinantalEnsemble_cueFunction] at h hT
  rw [h, lintegral_withDensity_eq_lintegral_mul₀'
    (Continuous.measurable (by fun_prop)).ennreal_ofReal.aemeasurable hT,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun θ ↦ ?_
  rw [Pi.mul_apply, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]

/-- **Weyl's integration formula** for class functions `f` on `U(n)` with values in a real normed
space that are almost everywhere strongly measurable for Haar measure:
`∫ f(U) dU = ((2π) ^ n n!)⁻¹ ∫_{[0, 2π) ^ n} ∏_{i<j} |e^{iθⱼ} - e^{iθᵢ}|² f(diag(e^{iθ})) dθ`. -/
theorem integral_haarProb_unitaryGroup_of_conjInvariant {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : unitaryGroup (Fin n) ℂ → E}
    (hf : AEStronglyMeasurable f (haarProb (unitaryGroup (Fin n) ℂ)))
    (hfc : ∀ U V, f (V * U * V⁻¹) = f U) :
    ∫ U, f U ∂haarProb (unitaryGroup (Fin n) ℂ) =
      ((2 * Real.pi) ^ n * n !)⁻¹ •
        ∫ θ, (∏ i : Fin n, ∏ j ∈ Ioi i, ‖exp (θ j * I) - exp (θ i * I)‖ ^ 2) •
            f (unitaryTorusHom (Fin n) fun j ↦ Circle.exp (θ j))
          ∂Measure.pi fun _ ↦ volume.restrict (Set.Ico 0 (2 * Real.pi)) := by
  borelize E
  have hT := aemeasurable_comp_unitaryTorusHom_circleExp_of_conjInvariant hf.aemeasurable hfc
  have hw : Measurable fun θ : Fin n → ℝ ↦ ((2 * Real.pi) ^ n * n !)⁻¹ *
      ∏ i : Fin n, ∏ j ∈ Ioi i, ‖exp (θ j * I) - exp (θ i * I)‖ ^ 2 :=
    Continuous.measurable (by fun_prop)
  rw [(IdentDistrib.mk hf.aemeasurable hT
      (map_haarProb_unitaryGroup_of_conjInvariant hf.aemeasurable hfc)).integral_eq,
    Probability.determinantalEnsemble_cueFunction,
    TauCeti.MeasureTheory.integral_withDensity_ofReal hw.aemeasurable
      (.of_forall fun _ ↦ by positivity), ← integral_smul]
  simp only [mul_smul]

end TauCeti
