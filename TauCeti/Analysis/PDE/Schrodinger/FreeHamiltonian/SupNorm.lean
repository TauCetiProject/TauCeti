/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Schrodinger.FreeHamiltonian.Basic
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Lp

/-!
# The supremum norm on the domain of the free Hamiltonian

Let `E` be a real inner product space of dimension `d < 4` and `F` a complex Hilbert space. A
function `u` in `H²(E; F)`, the domain of `-Δ`, is essentially bounded. This file bounds its
supremum norm by `‖u‖₂` and `‖Δu‖₂`.

On the Fourier side `(1 + ‖ξ‖² / R²) 𝓕 u` is `𝓕 (u - Δu / (4π²R²))`, which is square integrable,
and for `d < 4` the function `(1 + ‖ξ‖² / R²)⁻¹` is square integrable with `L²` norm `K R^(d/2)`.
By the Cauchy–Schwarz inequality `𝓕 u` is integrable, and Fourier inversion gives
`‖u‖∞ ≤ K R^(d/2) (‖u‖₂ + ‖Δu‖₂ / (4π²R²))` for every `R > 0`. For large `R` the coefficient of
`‖Δu‖₂` is as small as one likes. The choice `R² = ‖Δu‖₂ / ‖u‖₂` gives the
Gagliardo–Nirenberg inequality `‖u‖∞ ≤ C ‖u‖₂^(1 - d/4) ‖Δu‖₂^(d/4)`.

The operator `-Δ` is `TauCeti.freeHamiltonian` at mass `1/2`.

## Main results

* `TauCeti.integrable_fourier_of_mem_domain_freeHamiltonian`: `𝓕 u` is integrable for
  `u ∈ H²(E; F)`.
* `TauCeti.exists_eLpNorm_top_le_of_mem_domain_freeHamiltonian`: the bound of `‖u‖∞` with a free
  parameter `R`.
* `TauCeti.memLp_top_of_mem_domain_freeHamiltonian`: functions in `H²(E; F)` are essentially
  bounded.
* `TauCeti.exists_eLpNorm_top_le_rpow_mul_rpow_freeHamiltonian`: the Gagliardo–Nirenberg
  inequality on the domain of `-Δ`.
* `TauCeti.exists_eLpNorm_top_le_rpow_mul_rpow_laplacian`: the same for `u ∈ L²` with
  distributional Laplacian in `L²`.

## References

* G. Teschl, *Mathematical Methods in Quantum Mechanics*, Lemma 10.1.
-/

public section

noncomputable section

namespace TauCeti

open Filter InnerProductSpace Laplacian MeasureTheory Module Set TemperedDistribution Topology
open scoped ENNReal FourierTransform SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F] {m : ℝ}

/-- In dimension less than four `(1 + ‖ξ‖²)⁻¹` is square integrable. -/
private theorem memLp_inv_one_add_norm_sq (hd : finrank ℝ E < 4) :
    MemLp (fun ξ : E ↦ (1 + ‖ξ‖ ^ 2)⁻¹) 2 volume := by
  have hd' : (finrank ℝ E : ℝ) < 2 * 2 := by
    norm_num
    exact_mod_cast hd
  simpa only [neg_div, div_self (two_ne_zero' ℝ), Real.rpow_neg_one] using
    memLp_rpow_neg_one_add_norm_sq (V := E) volume hd'

variable (E) in
/-- The `L²` norm of `(1 + ‖ξ‖²)⁻¹`. -/
private def weightNorm : ℝ := (eLpNorm (fun ξ : E ↦ (1 + ‖ξ‖ ^ 2)⁻¹) 2 volume).toReal

private theorem weightNorm_nonneg : 0 ≤ weightNorm E := ENNReal.toReal_nonneg

/-- The `L²` norm of `(1 + ‖ξ / R‖²)⁻¹` is `R^(d/2)` times that of `(1 + ‖ξ‖²)⁻¹`. -/
private theorem eLpNorm_weight (hd : finrank ℝ E < 4) {R : ℝ} (hR : 0 < R) :
    eLpNorm (fun ξ : E ↦ (1 + ‖R⁻¹ • ξ‖ ^ 2)⁻¹) 2 volume =
      ENNReal.ofReal (weightNorm E * R ^ ((finrank ℝ E : ℝ) / 2)) := by
  rw [Measure.eLpNorm_comp_inv_smul volume (fun ξ : E ↦ (1 + ‖ξ‖ ^ 2)⁻¹) hR.ne' 2, abs_of_pos hR,
    ENNReal.toReal_ofNat, mul_comm, ENNReal.ofReal_mul weightNorm_nonneg, weightNorm,
    ENNReal.ofReal_toReal (memLp_inv_one_add_norm_sq hd).eLpNorm_ne_top]

/-- In dimension `d < 4` the function `(1 + ‖ξ / R‖²)⁻¹` is square integrable. -/
private theorem memLp_weight (hd : finrank ℝ E < 4) {R : ℝ} (hR : 0 < R) :
    MemLp (fun ξ : E ↦ (1 + ‖R⁻¹ • ξ‖ ^ 2)⁻¹) 2 volume :=
  (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (eLpNorm_weight hd hR ▸ ENNReal.ofReal_lt_top)

/-- The Fourier transform of `u - Δu / (4π²R²)` is `(1 + ‖ξ / R‖²) 𝓕 u`, so `𝓕 u` is the product
of `(1 + ‖ξ / R‖²)⁻¹` and of a function in `L²`. -/
private theorem fourier_ae_eq_weight_smul {R : ℝ} (hR : 0 < R)
    (u : (freeHamiltonian (E := E) F (1 / 2)).domain) :
    ⇑(𝓕 (u : Lp F 2 (volume : Measure E)) : Lp F 2 (volume : Measure E)) =ᵐ[volume]
      (fun ξ : E ↦ (1 + ‖R⁻¹ • ξ‖ ^ 2)⁻¹) •
        ⇑(𝓕 (u : Lp F 2 (volume : Measure E)) + ((4 * Real.pi ^ 2 * R ^ 2 : ℝ) : ℂ)⁻¹ •
          𝓕 (freeHamiltonian F (1 / 2) u) : Lp F 2 (volume : Measure E)) := by
  filter_upwards [coeFn_fourier_freeHamiltonian u,
    Lp.coeFn_add (𝓕 (u : Lp F 2 (volume : Measure E)) : Lp F 2 (volume : Measure E))
      (((4 * Real.pi ^ 2 * R ^ 2 : ℝ) : ℂ)⁻¹ • 𝓕 (freeHamiltonian F (1 / 2) u)),
    Lp.coeFn_smul (((4 * Real.pi ^ 2 * R ^ 2 : ℝ) : ℂ)⁻¹)
      (𝓕 (freeHamiltonian F (1 / 2) u) : Lp F 2 (volume : Measure E))] with ξ h₁ h₂ h₃
  set g : F := (𝓕 (u : Lp F 2 (volume : Measure E)) : Lp F 2 (volume : Measure E)) ξ
  have hw : (0 : ℝ) < 1 + ‖R⁻¹ • ξ‖ ^ 2 := by positivity
  have hs : (((4 * Real.pi ^ 2 * R ^ 2 : ℝ) : ℂ)⁻¹ *
      ((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 / (2 * (1 / 2)) : ℝ) : ℂ)) = ((‖R⁻¹ • ξ‖ ^ 2 : ℝ) : ℂ) := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR.le), ← Complex.ofReal_inv,
      ← Complex.ofReal_mul]
    congr 1
    have := Real.pi_ne_zero
    field_simp
  rw [Pi.smul_apply', h₂, Pi.add_apply, h₃, Pi.smul_apply, h₁, smul_smul, hs, Complex.coe_smul]
  rw [show g + ‖R⁻¹ • ξ‖ ^ 2 • g = (1 + ‖R⁻¹ • ξ‖ ^ 2) • g by rw [add_smul, one_smul],
    inv_smul_smul₀ hw.ne']

/-- **The Fourier transform of a function in `H²` is integrable** in dimension less than four. -/
theorem integrable_fourier_of_mem_domain_freeHamiltonian (hd : finrank ℝ E < 4)
    (hm : m ≠ 0) {u : Lp F 2 (volume : Measure E)} (hu : u ∈ (freeHamiltonian F m).domain) :
    Integrable (𝓕 u : Lp F 2 (volume : Measure E)) := by
  rw [domain_freeHamiltonian_eq hm one_half_pos.ne'] at hu
  exact memLp_one_iff_integrable.1 <|
    (MemLp.smul (r := 1) (memLp_weight hd one_pos) (Lp.memLp _)).ae_eq
      (fourier_ae_eq_weight_smul one_pos ⟨u, hu⟩).symm

/-- The `L¹` norm of the Fourier transform of a function in `H²`. -/
private theorem eLpNorm_one_fourier_le (hd : finrank ℝ E < 4) {R : ℝ} (hR : 0 < R)
    (u : (freeHamiltonian (E := E) F (1 / 2)).domain) :
    eLpNorm (𝓕 (u : Lp F 2 (volume : Measure E)) : Lp F 2 (volume : Measure E)) 1 volume ≤
      ENNReal.ofReal (weightNorm E * R ^ ((finrank ℝ E : ℝ) / 2) *
        (‖(u : Lp F 2 (volume : Measure E))‖ +
          ‖freeHamiltonian F (1 / 2) u‖ / (4 * Real.pi ^ 2 * R ^ 2))) := by
  set G : Lp F 2 (volume : Measure E) := 𝓕 (u : Lp F 2 (volume : Measure E)) +
    ((4 * Real.pi ^ 2 * R ^ 2 : ℝ) : ℂ)⁻¹ • 𝓕 (freeHamiltonian F (1 / 2) u)
  have hG : ‖G‖ ≤ ‖(u : Lp F 2 (volume : Measure E))‖ +
      ‖freeHamiltonian F (1 / 2) u‖ / (4 * Real.pi ^ 2 * R ^ 2) := by
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_smul, Lp.norm_fourier_eq, Lp.norm_fourier_eq, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), inv_mul_eq_div]
  have hK : 0 ≤ weightNorm E * R ^ ((finrank ℝ E : ℝ) / 2) :=
    mul_nonneg weightNorm_nonneg (Real.rpow_nonneg hR.le _)
  calc eLpNorm (𝓕 (u : Lp F 2 (volume : Measure E)) : Lp F 2 (volume : Measure E)) 1 volume
      = eLpNorm ((fun ξ : E ↦ (1 + ‖R⁻¹ • ξ‖ ^ 2)⁻¹) • ⇑G) 1 volume :=
        eLpNorm_congr_ae (fourier_ae_eq_weight_smul hR u)
    _ ≤ eLpNorm (fun ξ : E ↦ (1 + ‖R⁻¹ • ξ‖ ^ 2)⁻¹) 2 volume * eLpNorm G 2 volume :=
        eLpNorm_smul_le_mul_eLpNorm (memLp_weight hd hR).aestronglyMeasurable
          (Lp.aestronglyMeasurable G)
    _ = ENNReal.ofReal (weightNorm E * R ^ ((finrank ℝ E : ℝ) / 2) * ‖G‖) := by
        rw [eLpNorm_weight hd hR, ENNReal.ofReal_mul hK, Lp.norm_def,
          ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top G)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hG hK)

/-- **The supremum norm on `H²`, with a parameter.** In dimension `d < 4` there is a constant `K`
with `‖u‖∞ ≤ K R^(d/2) (‖u‖₂ + ‖Δu‖₂ / (4π²R²))` for every `u` in the domain of `-Δ` and every
`R > 0`. -/
theorem exists_eLpNorm_top_le_of_mem_domain_freeHamiltonian (hd : finrank ℝ E < 4) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (R : ℝ), 0 < R → ∀ u : (freeHamiltonian (E := E) F (1 / 2)).domain,
      eLpNorm (u : Lp F 2 (volume : Measure E)) ∞ volume ≤
        ENNReal.ofReal (K * R ^ ((finrank ℝ E : ℝ) / 2) *
          (‖(u : Lp F 2 (volume : Measure E))‖ +
            ‖freeHamiltonian F (1 / 2) u‖ / (4 * Real.pi ^ 2 * R ^ 2))) :=
  ⟨weightNorm E, weightNorm_nonneg, fun _ hR u ↦
    (Lp.eLpNorm_top_le_eLpNorm_one_fourier
      (integrable_fourier_of_mem_domain_freeHamiltonian hd one_half_pos.ne' u.property)).trans
      (eLpNorm_one_fourier_le hd hR u)⟩

/-- **Functions in `H²` are essentially bounded** in dimension less than four. -/
theorem memLp_top_of_mem_domain_freeHamiltonian (hd : finrank ℝ E < 4) (hm : m ≠ 0)
    {u : Lp F 2 (volume : Measure E)} (hu : u ∈ (freeHamiltonian F m).domain) :
    MemLp u ∞ volume := by
  rw [domain_freeHamiltonian_eq hm one_half_pos.ne'] at hu
  obtain ⟨K, -, hK⟩ := exists_eLpNorm_top_le_of_mem_domain_freeHamiltonian (F := F) hd
  exact (memLp_iff_eLpNorm_of_pos (by simp)).2
    ((hK 1 one_pos ⟨u, hu⟩).trans_lt ENNReal.ofReal_lt_top)

/-- A quantity bounded by `K R^s a` for every `R > 0`, with `s > 0`, is zero. -/
private theorem eq_zero_of_forall_le_ofReal_mul_rpow {x : ℝ≥0∞} {K a s : ℝ} (hs : 0 < s)
    (h : ∀ R : ℝ, 0 < R → x ≤ ENNReal.ofReal (K * R ^ s * a)) : x = 0 := by
  have hlim : Tendsto (fun R : ℝ ↦ ENNReal.ofReal (K * R ^ s * a)) (𝓝[>] 0) (𝓝 0) := by
    have h₁ := (Real.continuous_rpow_const hs.le).tendsto 0
    rw [Real.zero_rpow hs.ne'] at h₁
    have h₂ := ENNReal.tendsto_ofReal ((h₁.const_mul K).mul_const a)
    rw [mul_zero, zero_mul, ENNReal.ofReal_zero] at h₂
    exact h₂.mono_left nhdsWithin_le_nhds
  exact nonpos_iff_eq_zero.1 (ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono h))

/-- **The Gagliardo–Nirenberg inequality on the domain of `-Δ`.** In dimension `d < 4` there is a
constant `C` with `‖u‖∞ ≤ C ‖u‖₂^(1 - d/4) ‖Δu‖₂^(d/4)`. In dimension three the exponents are `1/4`
and `3/4`. -/
theorem exists_eLpNorm_top_le_rpow_mul_rpow_freeHamiltonian (hd : finrank ℝ E < 4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : (freeHamiltonian (E := E) F (1 / 2)).domain,
      eLpNorm (u : Lp F 2 (volume : Measure E)) ∞ volume ≤
        ENNReal.ofReal (C * ‖(u : Lp F 2 (volume : Measure E))‖ ^ (1 - (finrank ℝ E : ℝ) / 4) *
          ‖freeHamiltonian F (1 / 2) u‖ ^ ((finrank ℝ E : ℝ) / 4)) := by
  obtain ⟨K, hK₀, hK⟩ := exists_eLpNorm_top_le_of_mem_domain_freeHamiltonian (E := E) (F := F) hd
  set d : ℝ := (finrank ℝ E : ℝ)
  have hd₀ : 0 ≤ d := Nat.cast_nonneg _
  refine ⟨K * (1 + (4 * Real.pi ^ 2)⁻¹), by positivity, fun u ↦ ?_⟩
  set a := ‖(u : Lp F 2 (volume : Measure E))‖
  set b := ‖freeHamiltonian F (1 / 2) u‖
  have ha₀ : 0 ≤ a := norm_nonneg _
  have hb₀ : 0 ≤ b := norm_nonneg _
  have hKu (R : ℝ) (hR : 0 < R) : eLpNorm (u : Lp F 2 (volume : Measure E)) ∞ volume ≤
      ENNReal.ofReal (K * R ^ (d / 2) * (a + b / (4 * Real.pi ^ 2 * R ^ 2))) := hK R hR u
  -- For `u = 0` the left-hand side is zero.
  rcases ha₀.eq_or_lt with ha | ha
  · have hu : eLpNorm (u : Lp F 2 (volume : Measure E)) ∞ volume = 0 := by
      rw [eLpNorm_eq_zero_iff ENNReal.top_ne_zero, ← Lp.eq_zero_iff_ae_eq_zero]
      exact norm_eq_zero.1 ha.symm
    rw [hu]
    exact zero_le
  rcases hb₀.eq_or_lt with hb | hb
  · rcases hd₀.eq_or_lt with h₀ | h₀
    · -- In dimension zero the choice `R = 1` suffices.
      refine (hKu 1 one_pos).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [← hb, ← h₀]
      simp only [zero_div, Real.rpow_zero, sub_zero, Real.rpow_one, add_zero, mul_one]
      have : 0 ≤ K * (4 * Real.pi ^ 2)⁻¹ * a := by positivity
      linarith
    · -- If `Δu = 0`, let `R` tend to zero.
      refine (eq_zero_of_forall_le_ofReal_mul_rpow (half_pos h₀) (K := K) (a := a)
        fun R hR ↦ ?_).trans_le zero_le
      have := hKu R hR
      rwa [← hb, zero_div, add_zero] at this
  -- Otherwise take `R² = ‖Δu‖₂ / ‖u‖₂`.
  have hq : 0 < b / a := div_pos hb ha
  refine (hKu √(b / a) (Real.sqrt_pos.2 hq)).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  have h₁ : √(b / a) ^ (d / 2) = a ^ (-(d / 4)) * b ^ (d / 4) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hq.le, show 1 / 2 * (d / 2) = d / 4 by ring,
      Real.div_rpow hb.le ha.le, Real.rpow_neg ha.le, div_eq_inv_mul]
  have h₂ : a ^ (1 - d / 4) = a * a ^ (-(d / 4)) := by
    rw [sub_eq_add_neg, Real.rpow_add ha, Real.rpow_one]
  have h₃ : b / (4 * Real.pi ^ 2 * (b / a)) = (4 * Real.pi ^ 2)⁻¹ * a := by
    field_simp
  rw [h₁, h₂, Real.sq_sqrt hq.le, h₃]
  ring

/-- **The Gagliardo–Nirenberg inequality for the distributional Laplacian.** In dimension `d < 4`
there is a constant `C` with `‖u‖∞ ≤ C ‖u‖₂^(1 - d/4) ‖Δu‖₂^(d/4)` for every `u ∈ L²` whose
distributional Laplacian is in `L²`. -/
theorem exists_eLpNorm_top_le_rpow_mul_rpow_laplacian (hd : finrank ℝ E < 4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u h : Lp F 2 (volume : Measure E), Δ (u : 𝓢'(E, F)) = (h : 𝓢'(E, F)) →
      eLpNorm u ∞ volume ≤
        ENNReal.ofReal (C * ‖u‖ ^ (1 - (finrank ℝ E : ℝ) / 4) *
          ‖h‖ ^ ((finrank ℝ E : ℝ) / 4)) := by
  obtain ⟨C, hC₀, hC⟩ :=
    exists_eLpNorm_top_le_rpow_mul_rpow_freeHamiltonian (E := E) (F := F) hd
  refine ⟨C, hC₀, fun u h hu ↦ ?_⟩
  have hg : (u, -h) ∈ (freeHamiltonian F (1 / 2)).graph := by
    rw [mem_graph_freeHamiltonian_iff_laplacian (by norm_num), hu]
    congr 1
    rw [show (-(2 * ((1 / 2 : ℝ) : ℂ))) = -1 by push_cast; ring, neg_one_smul, neg_neg]
  obtain ⟨v, rfl, hv⟩ := (LinearPMap.mem_graph_iff _).1 hg
  have := hC v
  rwa [show freeHamiltonian F (1 / 2) v = -h from hv, norm_neg] at this

end TauCeti
