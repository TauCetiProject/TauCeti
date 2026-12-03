/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.Sobolev
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.Decay
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Peetre

/-!
# Elements of `H^s` with a prescribed Fourier transform

Let `E` be a finite-dimensional real inner product space. A tempered distribution `u` lies in the
Bessel-potential space `H^s` when `⟨η⟩ ^ s 𝓕 u`, for `⟨η⟩ = (1 + ‖η‖ ^ 2) ^ (1 / 2)`, is an `L²`
function. Conversely, every function `F` with `⟨η⟩ ^ s F` square integrable is the Fourier
transform of an element of `H^s`: the inverse Fourier transform of `⟨η⟩ ^ (-s)` times the `L²`
function `⟨η⟩ ^ s F`.

For an integrable function `f`, whose tempered distribution has the Fourier transform given by
the Fourier integral `𝓕 f`, membership in `H^s` is therefore the square integrability of
`⟨η⟩ ^ s 𝓕 f`. A Hölder bound `‖f (· + h) - f‖₁ ≤ C ‖h‖ ^ α` on the `L¹` modulus of continuity
makes `𝓕 f` decay like `⟨η⟩ ^ (-α)`, which puts `f` in `H^s` for every `s < α - n / 2`, where
`n` is the dimension of `E`. This is how functions with a power singularity, such as
`|x| ^ (-a)` times a cutoff on the line, are placed in the Sobolev scale.

## Main declarations

* `TemperedDistribution.smulLeftCLM_one_add_norm_sq_rpow_neg_toLp_apply`: multiplying the `L²`
  function `⟨η⟩ ^ s F` by `⟨η⟩ ^ (-s)` gives back the function `F`.
* `TemperedDistribution.exists_memSobolev_fourier_apply_eq_integral`: a function `F` with
  `⟨η⟩ ^ s F` square integrable is the Fourier transform of an element of `H^s`.
* `TemperedDistribution.memSobolev_toL1_iff_memLp_fourier`: an integrable function lies in `H^s`
  exactly when `⟨η⟩ ^ s 𝓕 f` is square integrable.
* `TemperedDistribution.memSobolev_toL1_of_integral_norm_sub_le`: an integrable function with
  `‖f (· + h) - f‖₁ ≤ C ‖h‖ ^ α` for `‖h‖ ≤ 1` lies in `H^s` for `s < α - n / 2`.
-/

public section

noncomputable section

open Complex MeasureTheory
open scoped SchwartzMap FourierTransform

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

namespace TemperedDistribution

/-- **Pairing a weighted `L²` function with the weight `⟨η⟩ ^ (-s)`.** If
`⟨η⟩ ^ s F = (1 + ‖η‖ ^ 2) ^ (s / 2) F` is square integrable, then multiplying this `L²` function,
viewed as a tempered distribution, by `⟨η⟩ ^ (-s)` gives the function `F`:
`g ↦ ∫ g η • F η`. -/
theorem smulLeftCLM_one_add_norm_sq_rpow_neg_toLp_apply {s : ℝ} {F : E → ℂ}
    (hF : MemLp (fun η ↦ (1 + ‖η‖ ^ 2) ^ (s / 2) • F η) 2 volume) (g : 𝓢(E, ℂ)) :
    smulLeftCLM ℂ (fun η : E ↦ (((1 + ‖η‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ))
      (hF.toLp _ : 𝓢'(E, ℂ)) g = ∫ η, g η • F η := by
  have hw : (fun η : E ↦ (((1 + ‖η‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ)).HasTemperateGrowth := by
    fun_prop
  rw [smulLeftCLM_apply_apply, Lp.toTemperedDistribution_apply]
  refine integral_congr_ae (hF.coeFn_toLp.mono fun η hη ↦ ?_)
  dsimp only at hη ⊢
  rw [hη, SchwartzMap.smulLeftCLM_apply_apply hw]
  have hpos : (0 : ℝ) < 1 + ‖η‖ ^ 2 := by positivity
  have hne : (((1 + ‖η‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (Real.rpow_pos_of_pos hpos _).ne'
  simp only [neg_div, Real.rpow_neg hpos.le, smul_eq_mul, Complex.real_smul, ofReal_inv]
  field_simp

/-- **An element of `H^s` with a prescribed Fourier transform.** If `F` is a function with
`⟨η⟩ ^ s F = (1 + ‖η‖ ^ 2) ^ (s / 2) F` square integrable, then some element `u` of the
Bessel-potential space `H^s` has Fourier transform the function `F`: `𝓕 u g = ∫ g η • F η` for
every Schwartz function `g`. -/
theorem exists_memSobolev_fourier_apply_eq_integral {s : ℝ} {F : E → ℂ}
    (hF : MemLp (fun η ↦ (1 + ‖η‖ ^ 2) ^ (s / 2) • F η) 2 volume) :
    ∃ u : 𝓢'(E, ℂ), MemSobolev s 2 u ∧ ∀ g : 𝓢(E, ℂ), 𝓕 u g = ∫ η, g η • F η := by
  -- `u` is the inverse Fourier transform of `⟨η⟩ ^ (-s)` times the `L²` function `⟨η⟩ ^ s F`.
  set w : E → ℂ := fun η ↦ (((1 + ‖η‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ)
  have hw : w.HasTemperateGrowth := by fun_prop
  have hb : (fun η : E ↦ (((1 + ‖η‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)).HasTemperateGrowth := by fun_prop
  have hwb : (w * fun η : E ↦ (((1 + ‖η‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) = fun _ ↦ 1 := by
    funext η
    simp only [w, Pi.mul_apply]
    rw [← ofReal_mul, TauCeti.one_add_norm_sq_rpow_neg_mul_rpow, ofReal_one]
  set v : 𝓢'(E, ℂ) := smulLeftCLM ℂ w (hF.toLp _ : 𝓢'(E, ℂ))
  have hv : 𝓕 (𝓕⁻ v) = v := FourierTransform.fourier_fourierInv_eq v
  refine ⟨𝓕⁻ v, memSobolev_iff_exists_smulLeftCLM_fourier.2 ⟨hF.toLp _, ?_⟩, fun g ↦ ?_⟩
  · rw [hv, smulLeftCLM_smulLeftCLM_apply hw hb, hwb, smulLeftCLM_const, one_smul]
  · rw [hv]
    exact smulLeftCLM_one_add_norm_sq_rpow_neg_toLp_apply hF g

/-- **Sobolev regularity of an integrable function, on the Fourier side.** The tempered
distribution of an integrable function `f` lies in `H^s` exactly when `⟨η⟩ ^ s 𝓕 f`, with `𝓕 f`
the Fourier integral, is square integrable. -/
theorem memSobolev_toL1_iff_memLp_fourier {s : ℝ} {f : E → ℂ} (hf : Integrable f) :
    MemSobolev s 2 ((hf.toL1 f : Lp ℂ 1 (volume : Measure E)) : 𝓢'(E, ℂ)) ↔
      MemLp (fun η ↦ (1 + ‖η‖ ^ 2) ^ (s / 2) • 𝓕 f η) 2 volume := by
  have hT (g : 𝓢(E, ℂ)) : 𝓕 ((hf.toL1 f : Lp ℂ 1 (volume : Measure E)) : 𝓢'(E, ℂ)) g =
      ∫ η, g η • 𝓕 f η :=
    Lp.fourier_toTemperedDistribution_apply _ hf (Integrable.coeFn_toL1 hf) g
  constructor
  · intro hmem
    obtain ⟨g, hg⟩ := memSobolev_iff_exists_smulLeftCLM_fourier.1 hmem
    -- `fun_prop` times out on this goal with the imports of this file.
    have hw : (fun η : E ↦ (((1 + ‖η‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)).HasTemperateGrowth :=
      Complex.hasTemperateGrowth_ofReal.comp
        (Function.hasTemperateGrowth_one_add_norm_sq_rpow E (s / 2))
    have hcont : Continuous fun η ↦ (1 + ‖η‖ ^ 2) ^ (s / 2) • 𝓕 f η := by
      refine Continuous.smul (M := ℝ) ?_ hf.continuous_fourier
      exact (continuous_const.add (continuous_norm.pow 2)).rpow_const fun _ ↦
        Or.inl (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)).ne'
    -- The `L²` function `g` represents `⟨η⟩ ^ s 𝓕 f`.
    refine (Lp.memLp g).ae_eq (Lp.ae_eq_of_toTemperedDistribution_apply_eq g
      hcont.locallyIntegrable fun φ ↦ ?_)
    rw [← hg, smulLeftCLM_apply_apply, hT]
    refine integral_congr_ae (.of_forall fun η ↦ ?_)
    dsimp only
    rw [SchwartzMap.smulLeftCLM_apply_apply hw]
    simp only [smul_eq_mul, Complex.real_smul]
    ring
  · intro hF
    obtain ⟨u, hu, hFu⟩ := exists_memSobolev_fourier_apply_eq_integral hF
    have h𝓕 : 𝓕 u = 𝓕 ((hf.toL1 f : Lp ℂ 1 (volume : Measure E)) : 𝓢'(E, ℂ)) := by
      ext g
      rw [hFu, hT]
    have hu' : u = ((hf.toL1 f : Lp ℂ 1 (volume : Measure E)) : 𝓢'(E, ℂ)) := by
      simpa using congrArg 𝓕⁻ h𝓕
    exact hu' ▸ hu

/-- **Sobolev regularity from an `L¹` modulus of continuity.** Let `n` be the dimension of `E`.
If an integrable function `f` satisfies `∫ ‖f (x + h) - f x‖ dx ≤ C ‖h‖ ^ α` for `‖h‖ ≤ 1`, then
its tempered distribution lies in `H^s` for every `s` with `n < 2 (α - s)`. -/
theorem memSobolev_toL1_of_integral_norm_sub_le {s C α : ℝ} {f : E → ℂ} (hf : Integrable f)
    (hC : ∀ h : E, ‖h‖ ≤ 1 → ∫ x, ‖f (x + h) - f x‖ ≤ C * ‖h‖ ^ α)
    (hs : (Module.finrank ℝ E : ℝ) < 2 * (α - s)) :
    MemSobolev s 2 ((hf.toL1 f : Lp ℂ 1 (volume : Measure E)) : 𝓢'(E, ℂ)) := by
  refine (memSobolev_toL1_iff_memLp_fourier hf).2 ?_
  obtain ⟨K, hK⟩ := TauCeti.exists_norm_fourier_le_mul_one_add_norm_sq_rpow hf hC
  have hpos (η : E) : 0 < 1 + ‖η‖ ^ 2 := by positivity
  have hcont (r : ℝ) : Continuous fun η : E ↦ (1 + ‖η‖ ^ 2) ^ r :=
    (continuous_const.add (continuous_norm.pow 2)).rpow_const fun η ↦ Or.inl (hpos η).ne'
  -- The majorant `K ⟨η⟩ ^ (s - α)` is square integrable since `2 (α - s) > n`.
  have hg : MemLp (fun η : E ↦ K * (1 + ‖η‖ ^ 2) ^ ((s - α) / 2)) 2 volume := by
    refine MemLp.const_mul ?_ K
    refine (memLp_two_iff_integrable_sq (hcont _).aestronglyMeasurable).2 ?_
    refine (integrable_rpow_neg_one_add_norm_sq hs).congr (.of_forall fun η ↦ ?_)
    dsimp only
    rw [← Real.rpow_mul_natCast (hpos η).le]
    congr 1
    push_cast
    ring
  refine hg.of_le ((hcont _).aestronglyMeasurable.smul hf.continuous_fourier.aestronglyMeasurable)
    (.of_forall fun η ↦ ?_)
  rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (hpos η).le _)]
  calc (1 + ‖η‖ ^ 2) ^ (s / 2) * ‖𝓕 f η‖
      ≤ (1 + ‖η‖ ^ 2) ^ (s / 2) * (K * (1 + ‖η‖ ^ 2) ^ (-α / 2)) := by gcongr; exact hK η
    _ = K * (1 + ‖η‖ ^ 2) ^ ((s - α) / 2) := by
        rw [mul_left_comm, ← Real.rpow_add (hpos η)]
        ring_nf
    _ ≤ ‖K * (1 + ‖η‖ ^ 2) ^ ((s - α) / 2)‖ := Real.le_norm_self _

end TemperedDistribution
