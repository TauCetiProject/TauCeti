/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.BesselPotential.FourierTruncation
public import TauCeti.Analysis.Sobolev.BesselPotential.FourierWeight
public import TauCeti.Analysis.Sobolev.BesselPotential.Operator
import TauCeti.Analysis.Sobolev.BesselPotential.Distribution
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
  `BesselPotentialSpace.truncationCLM_truncationCLM_of_le'`), so `P_N P_M` gains derivatives at the
  cost of the level `M` (`BesselPotentialSpace.norm_truncationCLM_truncationCLM_le_of_le`).
* The truncations and the truncated Laplacian commute with the inclusions
  (`BesselPotentialSpace.inclusion_truncationCLM`, `BesselPotentialSpace.truncationCLM_inclusion`,
  `BesselPotentialSpace.inclusion_laplacianTruncationCLM`).
* On a field band-limited at level `M`, the truncated Laplacians of all levels `N ≥ M` agree
  (`BesselPotentialSpace.laplacianTruncationCLM_eq_of_truncationCLM_eq`), and they are the
  Laplacian `Δ : Hˢ → H^{s-2}`
  (`BesselPotentialSpace.inclusion_laplacianTruncationCLM_eq_laplacianCLM`).
* For every `u ∈ Hˢ` and every level `N`, `‖Δ_N u‖_{Hʳ} ≤ ‖Δ‖ ‖u‖_{Hˢ}` for `r ≤ s - 2`
  (`BesselPotentialSpace.norm_inclusion_laplacianTruncationCLM_le`).

The comparisons go through the Fourier transform `BesselPotentialSpace.fourierFun`, which determines
an element of `Hˢ` (`BesselPotentialSpace.ext_of_fourierFun_ae_eq`); the Fourier transform of the
Laplacian is `-4π² ‖ξ‖²` times that of `u` (`BesselPotentialSpace.fourierFun_laplacianCLM`).
The high frequencies of `u ∈ Hˢ` are small in every `Hʳ`, `r ≤ s`
(`BesselPotentialSpace.norm_inclusion_truncationCLM_sub_truncationCLM_le`,
`BesselPotentialSpace.norm_truncationCLM_sub_truncationCLM_le`).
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
  rw [h₁, h₂, h₃, smul_smul, truncationSymbol_mul_truncationSymbol_of_le h, sub_add_sub_cancel]

/-- **Truncation at two levels**: for `M ≤ N`, `P_M P_N = P_M`. -/
theorem truncationCLM_truncationCLM_of_le' {M N : ℝ} (h : M ≤ N) (u : H^{t}(E, F)) :
    truncationCLM M r s (truncationCLM N s t u) = truncationCLM M r t u := by
  refine ext_of_fourier_toLp_ae_eq ?_
  filter_upwards [coeFn_fourier_toLp_truncationCLM (r := r) M (truncationCLM N s t u),
    coeFn_fourier_toLp_truncationCLM (r := s) N u, coeFn_fourier_toLp_truncationCLM (r := r) M u]
    with ξ h₁ h₂ h₃
  rw [h₁, h₂, h₃, smul_smul, mul_comm, truncationSymbol_mul_truncationSymbol_of_le h,
    sub_add_sub_cancel']

/-- A field band-limited at level `M` is band-limited at every level `N ≥ M`. -/
theorem truncationCLM_eq_of_le {M N : ℝ} (h : M ≤ N) {u : H^{s}(E, F)}
    (hu : truncationCLM M s s u = u) : truncationCLM N s s u = u := by
  rw [← hu, truncationCLM_truncationCLM_of_le h]

/-- **Truncation at two levels gains derivatives at the cost of the lower level**: for `M ≤ N`
and `t ≤ r`, `‖P_N P_M u‖_{Hʳ} ≤ (1 + M²) ^ ((r - t) / 2) ‖u‖_{Hᵗ}`. -/
theorem norm_truncationCLM_truncationCLM_le_of_le {M N : ℝ} (h : M ≤ N) (htr : t ≤ r)
    (u : H^{t}(E, F)) :
    ‖truncationCLM N r s (truncationCLM M s t u)‖ ≤ (1 + M ^ 2) ^ ((r - t) / 2) * ‖u‖ := by
  rw [truncationCLM_truncationCLM_of_le h]
  exact norm_truncationCLM_apply_le htr M u

/-! ### Truncations and inclusions -/

/-- The truncations commute with the inclusions: `P_N : Hᵗ → Hʳ` factors through `Hˢ`. -/
@[simp]
theorem inclusion_truncationCLM (h : r ≤ s) (N : ℝ) (u : H^{t}(E, F)) :
    inclusion h (truncationCLM N s t u) = truncationCLM N r t u :=
  ext (by rw [toDistr_inclusion]; exact toDistr_truncationCLM_eq_of_toDistr_eq N rfl)

/-- The truncations commute with the inclusions: `P_N : Hᵗ → Hʳ` restricts `P_N : Hˢ → Hʳ`. -/
@[simp]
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
theorem inclusion_laplacianTruncationCLM_eq_laplacianCLM {N : ℝ} {u : H^{s}(E, F)}
    (hu : truncationCLM N s s u = u) :
    inclusion (by linarith) (laplacianTruncationCLM N s u) =
      laplacianCLM (s - 2) (u.copy (s - 2 + 2) (by ring)) := by
  refine ext_of_fourierFun_ae_eq ?_
  filter_upwards [fourierFun_inclusion (by linarith : s - 2 ≤ s) (laplacianTruncationCLM N s u),
    fourierFun_laplacianCLM (r := s - 2) (u.copy (s - 2 + 2) (by ring)),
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

/-- For every `u ∈ Hˢ` and every level `N`, `‖Δ_N u‖_{Hʳ} ≤ ‖Δ‖ ‖u‖_{Hˢ}` for `r ≤ s - 2`,
where `Δ : Hˢ → H^{s-2}` is the Laplacian. -/
theorem norm_inclusion_laplacianTruncationCLM_le (hr : r ≤ s - 2) (N : ℝ) (u : H^{s}(E, F)) :
    ‖inclusion (r := r) (by linarith) (laplacianTruncationCLM N s u)‖ ≤
      ‖laplacianCLM (E := E) (F := F) (s - 2)‖ * ‖u‖ := by
  -- The symbol of `Δ_N` vanishes outside the ball `‖ξ‖ ≤ N`, so `Δ_N u = Δ_N (P_N u)`.
  have hP : laplacianTruncationCLM N s (truncationCLM N s s u) =
      laplacianTruncationCLM N s u := by
    refine ext_of_fourier_toLp_ae_eq ?_
    filter_upwards [coeFn_fourier_toLp_laplacianTruncationCLM N (truncationCLM N s s u),
      coeFn_fourier_toLp_truncationCLM (r := s) N u,
      coeFn_fourier_toLp_laplacianTruncationCLM N u] with ξ h₁ h₂ h₃
    rw [h₁, h₂, h₃, smul_smul, sub_self]
    congr 1
    by_cases hξ : ξ ∈ Metric.closedBall (0 : E) N
    · simp [truncationSymbol_of_mem hξ]
    · simp [sqrtNegLaplacianTruncationSymbol_of_notMem hξ]
  rw [← hP, ← inclusion_inclusion (r := s - 2) (by linarith) hr,
    inclusion_laplacianTruncationCLM_eq_laplacianCLM (truncationCLM_truncationCLM N u)]
  exact (norm_inclusion_apply_le _ _).trans <| (ContinuousLinearMap.le_opNorm _ _).trans <| by
    rw [norm_copy]
    exact mul_le_mul_of_nonneg_left (norm_truncationCLM_apply_le_of_le le_rfl N u) (norm_nonneg _)

/-- **High frequencies are small in lower norms.** For `0 ≤ m ≤ n` and `r ≤ s`, the band
`P_n u - P_m u` of `u ∈ Hˢ` satisfies
`‖P_n u - P_m u‖_{Hʳ} ≤ (1 + m²)^{(r-s)/2} ‖u - P_m u‖_{Hˢ}`. -/
theorem norm_inclusion_truncationCLM_sub_truncationCLM_le (hrs : r ≤ s) {m n : ℝ} (hm : 0 ≤ m)
    (h : m ≤ n) (u : H^{s}(E, F)) :
    ‖inclusion hrs (truncationCLM n s s u - truncationCLM m s s u)‖ ≤
      (1 + m ^ 2) ^ ((r - s) / 2) * ‖u - truncationCLM m s s u‖ := by
  have hz : truncationCLM m r s (truncationCLM n s s u - truncationCLM m s s u) = 0 := by
    rw [map_sub, truncationCLM_truncationCLM_of_le' h, truncationCLM_truncationCLM, sub_self]
  have h₁ := norm_inclusion_sub_truncationCLM_le hrs hm
    (truncationCLM n s s u - truncationCLM m s s u)
  rw [hz, sub_zero] at h₁
  refine h₁.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have h₂ : truncationCLM n s s u - truncationCLM m s s u =
      truncationCLM n s s (u - truncationCLM m s s u) := by
    rw [map_sub, truncationCLM_truncationCLM_of_le h]
  rw [h₂]
  exact norm_truncationCLM_apply_le_of_le (le_refl s) n (u - truncationCLM m s s u)

/-- For `0 ≤ n ≤ n'` and `r ≤ s`, `‖P_{n'} W - P_n W‖_{Hʳ} ≤ (1 + n²)^{(r-s)/2} ‖W‖_{Hˢ}`. -/
theorem norm_truncationCLM_sub_truncationCLM_le (hrs : r ≤ s) {n n' : ℝ} (hn : 0 ≤ n)
    (h : n ≤ n') (W : H^{s}(E, F)) :
    ‖truncationCLM n' r s W - truncationCLM n r s W‖ ≤ (1 + n ^ 2) ^ ((r - s) / 2) * ‖W‖ := by
  have h₁ : truncationCLM n' r s W - truncationCLM n r s W =
      truncationCLM n' r r (inclusion hrs W - truncationCLM n r s W) := by
    rw [map_sub, truncationCLM_inclusion, truncationCLM_truncationCLM_of_le h]
  rw [h₁]
  exact (norm_truncationCLM_apply_le_of_le le_rfl _ _).trans
    (norm_inclusion_sub_truncationCLM_le hrs hn W)

end BesselPotentialSpace
