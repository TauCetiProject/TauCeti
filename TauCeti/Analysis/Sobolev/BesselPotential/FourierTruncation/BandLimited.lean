/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.BesselPotential.FourierTruncation
public import TauCeti.Analysis.Sobolev.BesselPotential.FourierWeight
public import TauCeti.Analysis.Sobolev.BesselPotential.Operator
import TauCeti.Analysis.Sobolev.BesselPotential.LineDeriv

/-!
# Band-limited elements of `Hˢ`

An element `u` of the Bessel-potential space `Hˢ(E, F)` is **band-limited** at level `N` when its
Fourier truncation `P_N u` (`BesselPotentialSpace.truncationCLM`) is `u`: its Fourier transform
vanishes for `‖ξ‖ > N`. This file collects how the truncations of two levels, the inclusions
`Hˢ ⊆ Hʳ` and the truncated Laplacian `Δ_N` (`BesselPotentialSpace.laplacianTruncationCLM`) act
on each other and on band-limited elements.

* For `M ≤ N`, `P_N P_M = P_M P_N = P_M`
  (`BesselPotentialSpace.truncationCLM_truncationCLM_of_le`,
  `BesselPotentialSpace.truncationCLM_truncationCLM_of_le'`).
* The truncations and the truncated Laplacian commute with the inclusions
  (`BesselPotentialSpace.inclusion_truncationCLM`, `BesselPotentialSpace.truncationCLM_inclusion`,
  `BesselPotentialSpace.inclusion_laplacianTruncationCLM`).
* On a field band-limited at level `M`, the truncated Laplacians of all levels `N ≥ M` agree
  (`BesselPotentialSpace.laplacianTruncationCLM_eq_of_truncationCLM_eq`), and they are the
  Laplacian `Δ : Hˢ → H^{s-2}` (`BesselPotentialSpace.inclusion_laplacianTruncationCLM_eq`).

The comparisons go through the Fourier transform `BesselPotentialSpace.fourierFun`, which determines
an element of `Hˢ` (`BesselPotentialSpace.ext_of_fourierFun_ae_eq`); the Fourier transform of the
Laplacian is `-4π² ‖ξ‖²` times that of `u` (`BesselPotentialSpace.fourierFun_laplacianCLM`).
-/

public section

noncomputable section

open MeasureTheory FourierTransform Module
open scoped BesselPotentialSpace Real RealInnerProductSpace

namespace BesselPotentialSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F] {r s t : ℝ}

/-! ### Two levels of truncation -/

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- For `M ≤ N` the truncation symbol of level `N` times that of level `M` is that of level `M`. -/
theorem truncationSymbol_mul_truncationSymbol_of_le {M N : ℝ} (h : M ≤ N) (a b : ℝ) (ξ : E) :
    truncationSymbol N a ξ * truncationSymbol M b ξ = truncationSymbol M (a + b) ξ := by
  by_cases hξ : ξ ∈ Metric.closedBall (0 : E) M
  · rw [truncationSymbol_of_mem (Metric.closedBall_subset_closedBall h hξ),
      truncationSymbol_of_mem hξ, truncationSymbol_of_mem hξ, ← Complex.ofReal_mul,
      ← Real.rpow_add (by positivity), add_div]
  · rw [truncationSymbol_of_notMem hξ, truncationSymbol_of_notMem hξ, mul_zero]

/-- **Truncation at two levels**: for `M ≤ N`, `P_N P_M = P_M`. -/
theorem truncationCLM_truncationCLM_of_le {M N : ℝ} (h : M ≤ N) (u : H^{t}(E, F)) :
    truncationCLM N r s (truncationCLM M s t u) = truncationCLM M r t u := by
  refine ext_of_fourier_toLp_ae_eq ?_
  filter_upwards [coeFn_fourier_toLp_truncationCLM (r := r) N (truncationCLM M s t u),
    coeFn_fourier_toLp_truncationCLM (r := s) M u, coeFn_fourier_toLp_truncationCLM (r := r) M u]
    with ξ h₁ h₂ h₃
  rw [h₁, h₂, h₃, smul_smul, truncationSymbol_mul_truncationSymbol_of_le h,
    show r - s + (s - t) = r - t by ring]

/-- **Truncation at two levels**: for `M ≤ N`, `P_M P_N = P_M`. -/
theorem truncationCLM_truncationCLM_of_le' {M N : ℝ} (h : M ≤ N) (u : H^{t}(E, F)) :
    truncationCLM M r s (truncationCLM N s t u) = truncationCLM M r t u := by
  refine ext_of_fourier_toLp_ae_eq ?_
  filter_upwards [coeFn_fourier_toLp_truncationCLM (r := r) M (truncationCLM N s t u),
    coeFn_fourier_toLp_truncationCLM (r := s) N u, coeFn_fourier_toLp_truncationCLM (r := r) M u]
    with ξ h₁ h₂ h₃
  rw [h₁, h₂, h₃, smul_smul, mul_comm, truncationSymbol_mul_truncationSymbol_of_le h,
    show s - t + (r - s) = r - t by ring]

/-- A field band-limited at level `M` is band-limited at every level `N ≥ M`. -/
theorem truncationCLM_eq_of_le {M N : ℝ} (h : M ≤ N) {u : H^{s}(E, F)}
    (hu : truncationCLM M s s u = u) : truncationCLM N s s u = u := by
  rw [← hu, truncationCLM_truncationCLM_of_le h]

/-! ### Truncations and inclusions -/

/-- The truncations commute with the inclusions: `P_N : Hᵗ → Hʳ` factors through `Hˢ`. -/
theorem inclusion_truncationCLM (h : r ≤ s) (N : ℝ) (u : H^{t}(E, F)) :
    inclusion h (truncationCLM N s t u) = truncationCLM N r t u :=
  ext (by rw [toDistr_inclusion]; exact toDistr_truncationCLM_eq_of_toDistr_eq N rfl)

/-- The truncations commute with the inclusions: `P_N : Hᵗ → Hʳ` restricts `P_N : Hˢ → Hʳ`. -/
theorem truncationCLM_inclusion (h : s ≤ t) (N : ℝ) (u : H^{t}(E, F)) :
    truncationCLM N r s (inclusion h u) = truncationCLM N r t u :=
  ext (toDistr_truncationCLM_eq_of_toDistr_eq N (toDistr_inclusion h u))

/-- The truncated Laplacian commutes with the inclusions. -/
theorem inclusion_laplacianTruncationCLM (h : r ≤ s) (N : ℝ) (u : H^{s}(E, F)) :
    inclusion h (laplacianTruncationCLM N s u) = laplacianTruncationCLM N r (inclusion h u) := by
  refine ext_of_fourier_toLp_ae_eq ?_
  filter_upwards [coeFn_fourier_toLp_inclusion h (laplacianTruncationCLM N s u),
    coeFn_fourier_toLp_laplacianTruncationCLM N u,
    coeFn_fourier_toLp_laplacianTruncationCLM N (inclusion h u),
    coeFn_fourier_toLp_inclusion h u] with ξ h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄, smul_comm]

/-! ### The Fourier transform of band-limited fields -/

/-- An element of `Hˢ` is determined by its Fourier transform. -/
theorem ext_of_fourierFun_ae_eq {u v : H^{s}(E, F)}
    (h : u.fourierFun =ᵐ[volume] v.fourierFun) : u = v :=
  ext_of_fourier_toLp_ae_eq (by
    filter_upwards [h] with ξ hξ
    rw [← one_add_norm_sq_rpow_smul_fourierFun, hξ, one_add_norm_sq_rpow_smul_fourierFun])

/-- The Fourier transform does not see the order at which an element is regarded. -/
theorem fourierFun_copy {s' : ℝ} (u : H^{s}(E, F)) (h : s = s') :
    (u.copy s' h).fourierFun = u.fourierFun := by
  subst h
  funext ξ
  rw [fourierFun_apply, fourierFun_apply, toLp_copy u rfl]

/-- The Fourier transform of a finite sum, almost everywhere. -/
theorem fourierFun_sum {ι : Type*} (S : Finset ι) (u : ι → H^{s}(E, F)) :
    ∀ᵐ ξ ∂volume, (∑ i ∈ S, u i).fourierFun ξ = ∑ i ∈ S, (u i).fourierFun ξ := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    filter_upwards [fourierFun_smul (0 : ℂ) (0 : H^{s}(E, F))] with ξ hξ
    simpa using hξ
  | insert i S hi ih =>
    filter_upwards [fourierFun_add (u i) (∑ j ∈ S, u j), ih] with ξ h₁ h₂
    rw [Finset.sum_insert hi, Finset.sum_insert hi, h₁, Pi.add_apply, h₂]

/-- **The Fourier transform of the Laplacian**: `𝓕 (Δu) = -4π² ‖ξ‖² 𝓕 u`. -/
theorem fourierFun_laplacianCLM (u : H^{s + 2}(E, F)) :
    ∀ᵐ ξ ∂volume, (laplacianCLM s u).fourierFun ξ =
      ((-(4 * π ^ 2 * ‖ξ‖ ^ 2) : ℝ) : ℂ) • u.fourierFun ξ := by
  set b := stdOrthonormalBasis ℝ E
  set u' : H^{s + 1 + 1}(E, F) := u.copy (s + 1 + 1) (by ring)
  have hd (i : Fin (finrank ℝ E)) : ∀ᵐ ξ ∂volume,
      (lineDerivCLM ENNReal.one_lt_two ENNReal.ofNat_ne_top (b i)
        (lineDerivCLM (s := s + 1) ENNReal.one_lt_two ENNReal.ofNat_ne_top (b i) u')).fourierFun ξ =
        ((2 * π * Complex.I) * ((⟪ξ, b i⟫ : ℝ) : ℂ)) ^ 2 • u.fourierFun ξ := by
    filter_upwards [fourierFun_lineDerivCLM (b i)
      (lineDerivCLM (s := s + 1) ENNReal.one_lt_two ENNReal.ofNat_ne_top (b i) u'),
      fourierFun_lineDerivCLM (b i) u'] with ξ h₁ h₂
    rw [h₁, h₂, fourierFun_copy, smul_smul, sq]
  rw [laplacianCLM_eq_sum_lineDerivCLM b u]
  filter_upwards [fourierFun_sum Finset.univ fun i ↦ lineDerivCLM ENNReal.one_lt_two
    ENNReal.ofNat_ne_top (b i) (lineDerivCLM (s := s + 1) ENNReal.one_lt_two
      ENNReal.ofNat_ne_top (b i) u'), ae_all_iff.2 hd] with ξ h₁ h₂
  rw [h₁, Finset.sum_congr rfl fun i _ ↦ h₂ i, ← Finset.sum_smul]
  congr 1
  have hsum : ∑ i, ((⟪ξ, b i⟫ : ℝ) : ℂ) ^ 2 = ((‖ξ‖ ^ 2 : ℝ) : ℂ) := by
    exact_mod_cast b.sum_sq_inner_left ξ
  simp_rw [mul_pow, ← Finset.mul_sum, hsum]
  push_cast
  linear_combination (4 * π ^ 2 * ‖ξ‖ ^ 2 : ℂ) * Complex.I_sq

/-- The Fourier transform of a field band-limited at level `N` vanishes for `‖ξ‖ > N`. -/
theorem coeFn_fourier_toLp_ae_eq_of_truncationCLM_eq {N : ℝ} {u : H^{s}(E, F)}
    (hu : truncationCLM N s s u = u) :
    ⇑(𝓕 u.toLp : Lp F 2 (volume : Measure E)) =ᵐ[volume]
      fun ξ ↦ truncationSymbol N 0 ξ • (𝓕 u.toLp : Lp F 2 (volume : Measure E)) ξ := by
  have h := coeFn_fourier_toLp_truncationCLM (r := s) N u
  rwa [hu, sub_self] at h

/-! ### The truncated Laplacian of band-limited fields -/

/-- On a field band-limited at level `M`, the truncated Laplacians of all levels `N ≥ M` agree. -/
theorem laplacianTruncationCLM_eq_of_truncationCLM_eq {M N : ℝ} (h : M ≤ N) {u : H^{s}(E, F)}
    (hu : truncationCLM M s s u = u) :
    laplacianTruncationCLM N s u = laplacianTruncationCLM M s u := by
  refine ext_of_fourier_toLp_ae_eq ?_
  filter_upwards [coeFn_fourier_toLp_laplacianTruncationCLM N u,
    coeFn_fourier_toLp_laplacianTruncationCLM M u,
    coeFn_fourier_toLp_ae_eq_of_truncationCLM_eq hu] with ξ h₁ h₂ h₃
  rw [h₁, h₂, h₃, smul_smul, smul_smul]
  congr 1
  by_cases hξ : ξ ∈ Metric.closedBall (0 : E) M
  · rw [sqrtNegLaplacianTruncationSymbol_of_mem hξ,
      sqrtNegLaplacianTruncationSymbol_of_mem (Metric.closedBall_subset_closedBall h hξ)]
  · rw [truncationSymbol_of_notMem hξ, mul_zero, mul_zero]

/-- **The truncated Laplacian of a band-limited field is its Laplacian.** If `u ∈ Hˢ` is
band-limited at level `N`, then `Δ_N u ∈ Hˢ`, regarded in `H^{s-2}`, is `Δu`. -/
theorem inclusion_laplacianTruncationCLM_eq {N : ℝ} {u : H^{s}(E, F)}
    (hu : truncationCLM N s s u = u) :
    inclusion (by linarith) (laplacianTruncationCLM N s u) =
      laplacianCLM (s - 2) (u.copy (s - 2 + 2) (by ring)) := by
  refine ext_of_fourierFun_ae_eq ?_
  filter_upwards [fourierFun_inclusion (by linarith : s - 2 ≤ s) (laplacianTruncationCLM N s u),
    fourierFun_laplacianCLM (s := s - 2) (u.copy (s - 2 + 2) (by ring)),
    coeFn_fourier_toLp_laplacianTruncationCLM N u,
    coeFn_fourier_toLp_ae_eq_of_truncationCLM_eq hu] with ξ h₁ h₂ h₃ h₄
  rw [h₁, h₂, fourierFun_copy, fourierFun_apply, fourierFun_apply, h₃, h₄]
  simp only [smul_smul]
  congr 1
  by_cases hξ : ξ ∈ Metric.closedBall (0 : E) N
  · rw [sqrtNegLaplacianTruncationSymbol_of_mem hξ]
    push_cast
    ring
  · rw [truncationSymbol_of_notMem hξ, mul_zero, mul_zero, mul_zero]

/-- **High frequencies are small in `L²`.** For `0 ≤ m ≤ n`, the band `P_n u - P_m u` of
`u ∈ Hˢ`, `s ≥ 0`, satisfies `‖P_n u - P_m u‖_{L²} ≤ (1 + m²)^{-s/2} ‖u - P_m u‖_{Hˢ}`. -/
theorem norm_inclusion_truncationCLM_sub_truncationCLM_le (h0 : 0 ≤ s) {m n : ℝ} (hm : 0 ≤ m)
    (h : m ≤ n) (u : H^{s}(E, F)) :
    ‖inclusion h0 (truncationCLM n s s u - truncationCLM m s s u)‖ ≤
      (1 + m ^ 2) ^ (-s / 2) * ‖u - truncationCLM m s s u‖ := by
  have hz : truncationCLM m 0 s (truncationCLM n s s u - truncationCLM m s s u) = 0 := by
    rw [map_sub, truncationCLM_truncationCLM_of_le' h, truncationCLM_truncationCLM, sub_self]
  have h₁ := norm_inclusion_sub_truncationCLM_le h0 hm
    (truncationCLM n s s u - truncationCLM m s s u)
  rw [hz, sub_zero, zero_sub] at h₁
  refine h₁.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have h₂ : truncationCLM n s s u - truncationCLM m s s u =
      truncationCLM n s s (u - truncationCLM m s s u) := by
    rw [map_sub, truncationCLM_truncationCLM_of_le h]
  rw [h₂]
  exact norm_truncationCLM_apply_le_of_le (le_refl s) n (u - truncationCLM m s s u)

/-- For `0 ≤ n ≤ n'` and `s ≥ 0`, `‖P_{n'} W - P_n W‖_{L²} ≤ (1 + n²)^{-s/2} ‖W‖_{Hˢ}`. -/
theorem norm_truncationCLM_sub_truncationCLM_le (h0 : 0 ≤ s) {n n' : ℝ} (hn : 0 ≤ n)
    (h : n ≤ n') (W : H^{s}(E, F)) :
    ‖truncationCLM n' 0 s W - truncationCLM n 0 s W‖ ≤ (1 + n ^ 2) ^ (-s / 2) * ‖W‖ := by
  have h₁ : truncationCLM n' 0 s W - truncationCLM n 0 s W =
      truncationCLM n' 0 0 (inclusion h0 W - truncationCLM n 0 s W) := by
    rw [map_sub, truncationCLM_inclusion, truncationCLM_truncationCLM_of_le h]
  rw [h₁]
  refine (norm_truncationCLM_apply_le_of_le le_rfl _ _).trans ?_
  simpa only [zero_sub] using norm_inclusion_sub_truncationCLM_le h0 hn W

end BesselPotentialSpace
