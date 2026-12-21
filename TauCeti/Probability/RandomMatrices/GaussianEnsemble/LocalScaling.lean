/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Determinantal.Correlation
public import TauCeti.Probability.Determinantal.Count
public import TauCeti.Probability.Determinantal.ExponentialMoment
public import TauCeti.Probability.Determinantal.Map
public import TauCeti.Probability.RandomMatrices.GaussianEnsemble.Eigenvalues
import TauCeti.Probability.Determinantal.GeneratingFunction

/-!
# Rescaled GUE eigenvalues

The eigenvalues of the GUE, counted with multiplicity, form a determinantal point process on `ℝ`
with the Hermite kernel `Kₙ(x, y) = ∑_{k<n} φₖ(x) φₖ(y)` with respect to Lebesgue measure
(Anderson–Guionnet–Zeitouni, Lemma 3.2.2), where `φₖ` are the dilated Hermite functions
`TauCeti.Probability.hermiteEnsembleFunction n k`. Local limits look at the eigenvalues through an
affine rescaling `λ ↦ c (λ - a)`: for the bulk, `a = E` and `c = n ρ_sc(E)`; for the soft edge,
`a = 2` and `c = n ^ (2/3)` (Anderson–Guionnet–Zeitouni, Theorems 3.1.1 and 3.1.4). This file
gives the exact finite-`n` structure of the rescaled eigenvalues, the input of those limits.

The rescaled eigenvalues `c (λᵢ - a)`, `c ≠ 0`, form a determinantal point process with the
rescaled kernel `|c|⁻¹ Kₙ(a + c⁻¹ x, a + c⁻¹ y)`, so their `k`-point correlation functions are
`|c|⁻ᵏ det [Kₙ(a + c⁻¹ xᵢ, a + c⁻¹ xⱼ)]`. Their joint count law on any family of windows is the
count law of the finite determinantal ensemble of the rescaled functions
`|c|^(-1/2) φₖ(a + c⁻¹ y)`, and the probability that a bounded window holds no rescaled
eigenvalue is the Fredholm series `∑ₖ (-1)ᵏ / k! ∫_{Bᵏ} det [K'ₙ(xᵢ, xⱼ)] dx` of the rescaled
kernel, the finite-`n` form of the gap probabilities whose limits are Fredholm determinants of the
sine and Airy kernels.

## Main results

* `TauCeti.Probability.isDeterminantal_ofTuple_orderedEigenvalues_gueMeasure`: the GUE eigenvalue
  point process is determinantal with the Hermite kernel.
* `TauCeti.Probability.isDeterminantal_ofTuple_mul_sub_orderedEigenvalues_gueMeasure`: the
  rescaled eigenvalues form a determinantal point process with the rescaled Hermite kernel.
* `TauCeti.Probability.map_particleCount_mul_sub_orderedEigenvalues_gueMeasure`: the joint count
  law of the rescaled eigenvalues is the count law of the rescaled Hermite ensemble.
* `measureReal_gueMeasure_particleCount_mul_sub_orderedEigenvalues_eq_zero_eq_tsum`: the gap
  probability of the rescaled eigenvalues as a Fredholm series.

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*,
  Cambridge University Press (2010), Lemma 3.2.2, Theorems 3.1.1 and 3.1.4, and (3.1.6).
-/

public section

noncomputable section

open MeasureTheory Matrix Set Module selfAdjoint
open scoped ENNReal

namespace TauCeti.Probability

variable {n : ℕ}

/-- **The GUE eigenvalues form a determinantal point process** (Anderson–Guionnet–Zeitouni,
Lemma 3.2.2): the point measure `∑ᵢ δ_{λᵢ}` of the GUE eigenvalues, counted with multiplicity, is
a determinantal point process with the Hermite kernel `Kₙ` with respect to Lebesgue measure. -/
theorem isDeterminantal_ofTuple_orderedEigenvalues_gueMeasure :
    IsDeterminantal (gueMeasure n) (fun H ↦ PointMeasure.ofTuple (orderedEigenvalues H))
      (hermiteKernel n) volume := by
  have h := isDeterminantal_determinantalEnsemble (μ := volume)
    (φ := fun k : Fin n ↦ hermiteEnsembleFunction n k)
    (fun k ↦ (continuous_hermiteEnsembleFunction n k).measurable)
    (fun k ↦ memLp_two_hermiteEnsembleFunction n k)
    integral_hermiteEnsembleFunction_mul_star_hermiteEnsembleFunction
  rw [← hermiteBetaEnsemble_two_eq_determinantalEnsemble] at h
  have hlaw : (gueMeasure n).map (fun H ↦ PointMeasure.ofTuple (orderedEigenvalues H)) =
      (hermiteBetaEnsemble 2 n).map PointMeasure.ofTuple :=
    map_comp_orderedEigenvalues_gueMeasure PointMeasure.measurable_ofTuple
      fun σ x ↦ PointMeasure.ofTuple_comp_equiv x σ
  refine (isDeterminantal_map_iff (N := fun H ↦ PointMeasure.ofTuple (orderedEigenvalues H))
    (PointMeasure.measurable_ofTuple.comp continuous_orderedEigenvalues.measurable)).1 ?_
  have hk : hermiteKernel n = finiteRankKernel fun k : Fin n ↦ hermiteEnsembleFunction n k :=
    funext₂ (hermiteKernel_def n)
  rw [hlaw, hk]
  exact h.map

/-- **Rescaled GUE eigenvalues form a determinantal point process.** For `c ≠ 0` and `a`, the
point measure of the rescaled eigenvalues `c (λᵢ - a)` is a determinantal point process with the
rescaled Hermite kernel `|c|⁻¹ Kₙ(a + c⁻¹ x, a + c⁻¹ y)` with respect to Lebesgue measure. -/
theorem isDeterminantal_ofTuple_mul_sub_orderedEigenvalues_gueMeasure {c : ℝ} (hc : c ≠ 0)
    (a : ℝ) :
    IsDeterminantal (gueMeasure n)
      (fun H ↦ PointMeasure.ofTuple fun i ↦ c * (orderedEigenvalues H i - a))
      (fun x y ↦ |c|⁻¹ * hermiteKernel n (a + c⁻¹ * x) (a + c⁻¹ * y)) volume := by
  simpa only [PointMeasure.map_ofTuple, Function.comp_def, Homeomorph.trans_apply,
    Homeomorph.coe_subRight, Homeomorph.smulOfNeZero_apply, finrank_self, pow_one,
    RCLike.ofReal_real_eq_id, id, smul_eq_mul] using
    (isDeterminantal_ofTuple_orderedEigenvalues_gueMeasure (n := n)).map_smul_sub hc a

/-- The kernel `|c|⁻¹ Kₙ(a + c⁻¹ y, a + c⁻¹ z)` of the rescaled GUE eigenvalues has positive
semidefinite kernel matrices at every tuple of points. -/
theorem isAEPSDKernel_mul_hermiteKernel (c a : ℝ) :
    IsAEPSDKernel (fun y z ↦ |c|⁻¹ * hermiteKernel n (a + c⁻¹ * y) (a + c⁻¹ * z)) volume := by
  refine isAEPSDKernel_iff.2 fun k ↦ Filter.Eventually.of_forall fun x ↦ ?_
  have hsub : (Matrix.of fun y z ↦ |c|⁻¹ * hermiteKernel n (a + c⁻¹ * y) (a + c⁻¹ * z)).submatrix
      x x = |c|⁻¹ • Matrix.of fun i j ↦
        finiteRankKernel (fun k : Fin n ↦ hermiteEnsembleFunction n k)
          ((fun y ↦ a + c⁻¹ * y) (x i)) ((fun y ↦ a + c⁻¹ * y) (x j)) := by
    ext i j
    simp [hermiteKernel_def]
  rw [hsub]
  exact (posSemidef_finiteRankKernel _ _).smul (inv_nonneg.2 (abs_nonneg c))

/-- **Joint count laws of rescaled GUE eigenvalues.** For `c ≠ 0`, `a` and a family of measurable
windows `B j`, the joint law of the numbers of rescaled eigenvalues `c (λᵢ - a)` in the windows is
the count law of the finite determinantal ensemble of the rescaled dilated Hermite functions
`|c|^(-1/2) φₖ(a + c⁻¹ y)`, `k < n`. -/
theorem map_particleCount_mul_sub_orderedEigenvalues_gueMeasure {κ : Type*} {B : κ → Set ℝ}
    (hB : ∀ j, MeasurableSet (B j)) {c : ℝ} (hc : c ≠ 0) (a : ℝ) :
    (gueMeasure n).map (fun H j ↦ particleCount (fun i ↦ c * (orderedEigenvalues H i - a)) (B j)) =
      determinantalCountLaw volume
        (fun (k : Fin n) y ↦ √|c|⁻¹ * hermiteEnsembleFunction n k (a + c⁻¹ * y)) B := by
  have hf : Measurable fun x : ℝ ↦ c * (x - a) := by fun_prop
  have hcount : Measurable fun (x : Fin n → ℝ) j ↦ particleCount x (B j) :=
    Measurable.of_eval fun j ↦ measurable_particleCount (hB j)
  have hens := map_smul_sub_determinantalEnsemble (𝕜 := ℝ) (μ := (volume : Measure ℝ)) hc a
    (fun k : Fin n ↦ hermiteEnsembleFunction n k)
  simp only [finrank_self, pow_one, smul_eq_mul, RCLike.ofReal_real_eq_id, id] at hens
  have h1 : (fun (H : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) j ↦
      particleCount (fun i ↦ c * (orderedEigenvalues H i - a)) (B j)) =
      fun H j ↦ particleCount (orderedEigenvalues H) ((fun x ↦ c * (x - a)) ⁻¹' B j) :=
    funext fun H ↦ funext fun j ↦
      particleCount_preimage (fun x ↦ c * (x - a)) (orderedEigenvalues H) (B j)
  rw [h1, map_particleCount_orderedEigenvalues_gueMeasure fun j ↦ hf (hB j),
    determinantalCountLaw_def, determinantalCountLaw_def, ← hens,
    Measure.map_map hcount (by fun_prop)]
  congr 1
  funext x j
  exact (particleCount_preimage (fun x ↦ c * (x - a)) x (B j)).symm

/-- **Gap probabilities of rescaled GUE eigenvalues** as Fredholm series. For `c ≠ 0`, `a` and a
measurable window `B` with compact closure, the probability that no rescaled eigenvalue
`c (λᵢ - a)` lies in `B` is `∑ₖ (-1)ᵏ / k! ∫_{Bᵏ} det [K'ₙ(xᵢ, xⱼ)] dx` for the rescaled Hermite
kernel `K'ₙ(x, y) = |c|⁻¹ Kₙ(a + c⁻¹ x, a + c⁻¹ y)` (Anderson–Guionnet–Zeitouni, (3.1.6)). -/
theorem measureReal_gueMeasure_particleCount_mul_sub_orderedEigenvalues_eq_zero_eq_tsum
    {B : Set ℝ} (hB : MeasurableSet B) (hBc : IsCompact (closure B)) {c : ℝ} (hc : c ≠ 0) (a : ℝ) :
    (gueMeasure n).real {H | particleCount (fun i ↦ c * (orderedEigenvalues H i - a)) B = 0} =
      ∑' k : ℕ, (-1 : ℝ) ^ k / k.factorial *
        ∫ x in univ.pi fun _ : Fin k ↦ B, ((Matrix.of fun y z ↦
          |c|⁻¹ * hermiteKernel n (a + c⁻¹ * y) (a + c⁻¹ * z)).submatrix x x).det := by
  classical
  set K : ℝ → ℝ → ℝ := fun y z ↦ |c|⁻¹ * hermiteKernel n (a + c⁻¹ * y) (a + c⁻¹ * z) with hK
  have hcont : Continuous fun y ↦ K y y := by
    simp only [hK, hermiteKernel_eq_sum]
    fun_prop
  have hpsd : IsAEPSDKernel K volume := isAEPSDKernel_mul_hermiteKernel c a
  have hfin : ∫⁻ x in B, ENNReal.ofReal (RCLike.re (K x x)) ≠ ∞ :=
    ((hcont.continuousOn.integrableOn_compact hBc).mono_set subset_closure).lintegral_lt_top.ne
  have h := (isDeterminantal_ofTuple_mul_sub_orderedEigenvalues_gueMeasure (n := n) hc a
    ).measureReal_count_eq_zero_eq_tsum hpsd hB hBc hfin
  simp only [RCLike.re_to_real, ← volume_pi] at h
  rw [hK, ← h]
  congr 1
  ext H
  simp only [mem_ofPred_eq, PointMeasure.count_ofTuple _ hB, Nat.cast_eq_zero,
    particleCount_def]

end TauCeti.Probability
