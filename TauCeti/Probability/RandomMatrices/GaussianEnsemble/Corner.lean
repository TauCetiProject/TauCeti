/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomMatrices.GaussianEnsemble.Eigenvalues
import TauCeti.Analysis.Matrix.Eigenvalues.Largest
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Corners of the Gaussian ensembles

Write `Hₙ(g)` for the Gaussian ensemble matrix `TauCeti.Probability.gaussianEnsemble β n g` of the
array `g`. Its entries carry the factor `1 / √n`, so `√n Hₙ(g)` has entries that do not depend on
`n`, and a principal submatrix of `√n Hₙ(g)` of size `m`, with rows and columns in increasing
order, is `√m Hₘ(g')` for the corresponding subarray `g'` of `g`.

If `g` has independent standard Gaussian coordinates, so does `g'`. Since the largest eigenvalue
does not increase when passing to a principal submatrix, the distribution function of
`√n λ_max(Hₙ)` decreases with `n`. This compares the ensembles of neighbouring sizes.

## Main results

* `TauCeti.Probability.sqrt_smul_submatrix_gaussianEnsemble`: a principal submatrix of `√n Hₙ(g)` is
  `√m Hₘ(g')`.
* `TauCeti.Probability.sqrt_mul_iSup_eigenvalues_gaussianEnsemble_le`:
  `√m λ_max(Hₘ(g')) ≤ √n λ_max(Hₙ(g))`.
* `TauCeti.Probability.measureReal_sqrt_mul_iSup_eigenvalues_gaussianEnsemble_le_of_le`: the
  distribution function of `√n λ_max(Hₙ)` decreases with `n`.
-/

public section

open MeasureTheory ProbabilityTheory Matrix

namespace TauCeti.Probability

variable {m n : ℕ}

/-- **A principal submatrix of a Gaussian ensemble** is, up to the normalization, the Gaussian
ensemble matrix of a subarray: for increasing `f : Fin m → Fin n`, the submatrix of `√n Hₙ(g)` with
rows and columns `f` is `√m Hₘ` of the array `(i, j) ↦ g (f i, f j)`. -/
theorem sqrt_smul_submatrix_gaussianEnsemble (β : ℕ) {f : Fin m → Fin n} (hf : StrictMono f)
    (g : Fin n × Fin n → ℝ) :
    √(n : ℝ) • (gaussianEnsemble β n g).submatrix f f =
      √(m : ℝ) • gaussianEnsemble β m fun p ↦ g (f p.1, f p.2) := by
  ext i j
  have hm : (√(m : ℝ) : ℂ) ≠ 0 := by
    have := i.pos
    exact_mod_cast (by positivity : √(m : ℝ) ≠ 0)
  have hn : (√(n : ℝ) : ℂ) ≠ 0 := by
    have := (f i).pos
    exact_mod_cast (by positivity : √(n : ℝ) ≠ 0)
  simp only [Matrix.smul_apply, submatrix_apply, gaussianEnsemble_apply, hf.injective.eq_iff,
    hf.lt_iff_lt, Complex.real_smul]
  rw [mul_inv_cancel_left₀ hn, mul_inv_cancel_left₀ hm]

/-- The largest eigenvalue of `√m Hₘ`, for a subarray of `g` along an increasing map
`f : Fin m → Fin n`, is at most the largest eigenvalue of `√n Hₙ(g)`. -/
theorem sqrt_mul_iSup_eigenvalues_gaussianEnsemble_le [NeZero m] (β : ℕ) {f : Fin m → Fin n}
    (hf : StrictMono f) (g : Fin n × Fin n → ℝ) :
    √(m : ℝ) * ⨆ i, (isHermitian_gaussianEnsemble β m fun p ↦ g (f p.1, f p.2)).eigenvalues i ≤
      √(n : ℝ) * ⨆ i, (isHermitian_gaussianEnsemble β n g).eigenvalues i := by
  have hn := (isHermitian_gaussianEnsemble β n g).smul (k := √(n : ℝ)) (.all _)
  have hm := (isHermitian_gaussianEnsemble β m fun p ↦ g (f p.1, f p.2)).smul
    (k := √(m : ℝ)) (.all _)
  rw [← IsHermitian.iSup_eigenvalues_smul _ (Real.sqrt_nonneg _) hn,
    ← IsHermitian.iSup_eigenvalues_smul _ (Real.sqrt_nonneg _) hm]
  have h := hn.iSup_eigenvalues_submatrix_le ⟨f, hf.injective⟩
  simpa only [Function.Embedding.coeFn_mk, submatrix_smul, Pi.smul_apply,
    sqrt_smul_submatrix_gaussianEnsemble β hf g] using h

/-- **The distribution functions of `√n λ_max(Hₙ)` decrease with `n`.** Let `G` and `G'` have
independent standard Gaussian coordinates and sizes `m ≤ n`, `m ≠ 0`. Then
`P(√n λ_max(Hₙ) ≤ t) ≤ P(√m λ_max(Hₘ) ≤ t)`. -/
theorem measureReal_sqrt_mul_iSup_eigenvalues_gaussianEnsemble_le_of_le [NeZero m] (β : ℕ)
    (hmn : m ≤ n) {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
    {P' : Measure Ω'} {G : Ω → Fin m × Fin m → ℝ} {G' : Ω' → Fin n × Fin n → ℝ}
    (hG : HasLaw G (Measure.pi fun _ ↦ gaussianReal 0 1) P)
    (hG' : HasLaw G' (Measure.pi fun _ ↦ gaussianReal 0 1) P') (t : ℝ) :
    P'.real {ω | √(n : ℝ) * ⨆ i, (isHermitian_gaussianEnsemble β n (G' ω)).eigenvalues i ≤ t} ≤
      P.real {ω | √(m : ℝ) * ⨆ i, (isHermitian_gaussianEnsemble β m (G ω)).eigenvalues i ≤ t} := by
  have : IsProbabilityMeasure P' := hG'.isProbabilityMeasure_iff.2 inferInstance
  have hf : StrictMono (Fin.castLE hmn) := Fin.strictMono_castLE hmn
  have hS (N : ℕ) : MeasurableSet {g : Fin N × Fin N → ℝ |
      √(N : ℝ) * ⨆ i, (isHermitian_gaussianEnsemble β N g).eigenvalues i ≤ t} :=
    measurableSet_le (measurable_iSup_eigenvalues_gaussianEnsemble.const_mul _) measurable_const
  -- The upper left corner of the array `G'` has the law of `G`.
  have hc : HasLaw (fun ω (p : Fin m × Fin m) ↦ G' ω (Fin.castLE hmn p.1, Fin.castLE hmn p.2))
      (Measure.pi fun _ ↦ gaussianReal 0 1) P' :=
    (measurePreserving_pi_comp_embedding (fun _ : Fin n × Fin n ↦ gaussianReal 0 1)
      ⟨Prod.map (Fin.castLE hmn) (Fin.castLE hmn),
        hf.injective.prodMap hf.injective⟩).hasLaw.comp hG'
  rw [hG.measureReal_eq (hS m), ← hc.measureReal_eq (hS m)]
  exact measureReal_mono fun ω hω ↦
    (sqrt_mul_iSup_eigenvalues_gaussianEnsemble_le β hf (G' ω)).trans hω

end TauCeti.Probability
