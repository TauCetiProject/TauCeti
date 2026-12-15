/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.L2Multiplier.Basic
public import TauCeti.Analysis.Sobolev.BesselPotential.Conjugation
public import TauCeti.Analysis.Sobolev.BesselPotential.FourierOperatorMultiplier
public import TauCeti.Analysis.Sobolev.BesselPotential.ZeroAtInfty
import TauCeti.Analysis.Fourier.Postcomposition
import TauCeti.Analysis.Sobolev.BesselPotential.Duality
import TauCeti.Analysis.Sobolev.BesselPotential.Schwartz

/-!
# Scalar Fourier multipliers and Fourier truncation on `Hˢ`

Let `m ∈ L^∞(E)` be a bounded scalar symbol. The Fourier multiplier `T_m` on `L²`
(`MeasureTheory.Lp.fourierMultiplierCLM`), transported through the isometries `u ↦ J^s u` of `Hˢ`
and `Hʳ` onto `L²`, is a bounded operator `Hˢ → Hʳ`
(`BesselPotentialSpace.fourierMultiplierLinftyCLM r s m`). It multiplies the weighted Fourier
transform `⟨ξ⟩ ^ s û(ξ)` of `u ∈ Hˢ`, an `L²` function, by `m ξ`; so on the tempered
distributions of `Hˢ` (not on arbitrary ones) it multiplies the function `û` by
`m ξ ⟨ξ⟩ ^ (s - r)`. It commutes with every operator-valued Fourier multiplier, such as the Leray
projection, with the inclusions `Hˢ ⊆ Hʳ` when it preserves the order
(`BesselPotentialSpace.inclusion_fourierMultiplierLinftyCLM`), and with the conjugation of the
values when `m (-ξ) = conj (m ξ)`.

The **Fourier truncation** `P_N` to the frequencies `‖ξ‖ ≤ N` has the symbol
`1_{‖ξ‖ ≤ N} ⟨ξ⟩ ^ (r - s)` on the weighted `L²` Fourier representatives, from `Hˢ` to `Hʳ`
(`BesselPotentialSpace.truncationCLM N r s`). The truncations of all orders agree as
distributions on the overlaps of their domains: elements of `Hˢ` and `Hᵗ` that are the same
distribution have truncations that are the same distribution
(`BesselPotentialSpace.toDistr_truncationCLM_eq_of_toDistr_eq`), so a band-limited element of `Hˢ`
lies in every `Hʳ`, with `‖P_N u‖_{Hʳ} ≤ ⟨N⟩ ^ (r - s) ‖u‖_{Hˢ}` for `r ≥ s`
(`BesselPotentialSpace.norm_truncationCLM_apply_le`). For `r ≤ s` the frequencies `‖ξ‖ > N` of
`u ∈ Hˢ` have `Hʳ` norm at most `⟨N⟩ ^ (r - s) ‖u‖_{Hˢ}`
(`BesselPotentialSpace.norm_inclusion_sub_truncationCLM_le`), and `P_N u → u` in `Hˢ`
(`BesselPotentialSpace.tendsto_truncationCLM_self`). Above the Sobolev threshold the lift
`P_N u ∈ Hʳ` of a band-limited `u` has the continuous representative of `u`
(`BesselPotentialSpace.toZeroAtInfty_truncationCLM_of_eq`). On `Hˢ`, `P_N` is an orthogonal
projection that commutes with the Leray projection and with conjugation.

The **truncated Laplacian** `Δ_N = -A_N²`, where `A_N = (-Δ_N) ^ (1 / 2)` has the symbol
`2π ‖ξ‖ 1_{‖ξ‖ ≤ N}` (`BesselPotentialSpace.sqrtNegLaplacianTruncationCLM`), is a bounded operator
on `Hˢ` with symbol `-4π² ‖ξ‖² 1_{‖ξ‖ ≤ N}`
(`BesselPotentialSpace.coeFn_fourier_toLp_laplacianTruncationCLM`), and it is dissipative:
`Re ⟪Δ_N u, u⟫_{Hˢ} = -‖A_N u‖² ≤ 0` (`BesselPotentialSpace.re_inner_laplacianTruncationCLM_self`).

These are the operators of the Fourier-truncated Euler and Navier–Stokes equations
`∂ₜu = -P_N ℙ ((u · ∇) P_N u) + ν Δ_N u`, the approximations used in the proof of Kato's existence
theorem.

## Main declarations

* `BesselPotentialSpace.fourierMultiplierLinftyCLM r s m : Hˢ(E, F) →L[ℂ] Hʳ(E, F)`, with
  `BesselPotentialSpace.coeFn_fourier_toLp_fourierMultiplierLinftyCLM`,
  `BesselPotentialSpace.norm_fourierMultiplierLinftyCLM_apply_le`,
  `BesselPotentialSpace.fourierOperatorMultiplierCLM_fourierMultiplierLinftyCLM` and
  `BesselPotentialSpace.fourierMultiplierLinftyCLM_conjPostcomp`.
* `BesselPotentialSpace.truncationCLM N r s : Hˢ(E, F) →L[ℂ] Hʳ(E, F)`, the Fourier truncation,
  with symbol `BesselPotentialSpace.truncationSymbol N (r - s)`
  (`BesselPotentialSpace.coeFn_fourier_toLp_truncationCLM`).
* `BesselPotentialSpace.sqrtNegLaplacianTruncationCLM N s`, the operator `A_N` on `Hˢ`, with symbol
  `BesselPotentialSpace.sqrtNegLaplacianTruncationSymbol N`
  (`BesselPotentialSpace.coeFn_fourier_toLp_sqrtNegLaplacianTruncationCLM`).
* `BesselPotentialSpace.laplacianTruncationCLM N s`, the truncated Laplacian `Δ_N = -A_N²` on `Hˢ`.
-/

public section

noncomputable section

open MeasureTheory TemperedDistribution Filter Topology
open FourierTransform
open scoped ENNReal BesselPotentialSpace ComplexConjugate InnerProductSpace Real

namespace BesselPotentialSpace

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F] [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G] {r s t : ℝ}

/-! ### Scalar Fourier multipliers between the spaces `Hˢ` -/

variable (r s) in
/-- The **scalar Fourier multiplier** `Hˢ → Hʳ` with bounded symbol `m`: the `L²` multiplier
`MeasureTheory.Lp.fourierMultiplierCLM m` transported through the isometries `u ↦ J^s u` of `Hˢ`
and `Hʳ` onto `L²`. It multiplies the weighted Fourier transform `⟨ξ⟩ ^ s û(ξ)` by `m ξ`
(`BesselPotentialSpace.coeFn_fourier_toLp_fourierMultiplierLinftyCLM`), so on tempered
distributions it multiplies `û` by `m ξ ⟨ξ⟩ ^ (s - r)`. -/
def fourierMultiplierLinftyCLM (m : Lp ℂ ∞ (volume : Measure E)) :
    H^{s}(E, F) →L[ℂ] H^{r}(E, F) :=
  (toLpₗᵢ E F r 2).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    Lp.fourierMultiplierCLM F m ∘L
      (toLpₗᵢ E F s 2).toContinuousLinearEquiv.toContinuousLinearMap

variable (m m₁ m₂ : Lp ℂ ∞ (volume : Measure E))

/-- The `L²` part of `T_m u` is the `L²` multiplier applied to the `L²` part of `u`. -/
@[simp]
theorem toLp_fourierMultiplierLinftyCLM (u : H^{s}(E, F)) :
    (fourierMultiplierLinftyCLM r s m u).toLp = Lp.fourierMultiplierCLM F m u.toLp := by
  simp only [fourierMultiplierLinftyCLM, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv]
  rw [toLpₗᵢ_symm_apply_eq_ofLp, toLp_ofLp, toLpₗᵢ_apply]

/-- **The symbol.** The weighted Fourier transform of `T_m u` is `m ξ` times that of `u`. -/
theorem coeFn_fourier_toLp_fourierMultiplierLinftyCLM (u : H^{s}(E, F)) :
    ⇑(𝓕 (fourierMultiplierLinftyCLM r s m u).toLp : Lp F 2 (volume : Measure E)) =ᵐ[volume]
      fun ξ ↦ m ξ • (𝓕 u.toLp : Lp F 2 (volume : Measure E)) ξ := by
  rw [toLp_fourierMultiplierLinftyCLM, Lp.fourier_fourierMultiplierCLM]
  filter_upwards [Lp.coeFn_lpSMul (r := 2) m (𝓕 u.toLp : Lp F 2 (volume : Measure E))]
    with ξ h
  rw [h, Pi.smul_apply']

/-- The scalar multiplier with symbol `m` has norm at most `‖m‖_∞` from `Hˢ` to `Hʳ`. -/
theorem norm_fourierMultiplierLinftyCLM_apply_le (u : H^{s}(E, F)) :
    ‖fourierMultiplierLinftyCLM r s m u‖ ≤ ‖m‖ * ‖u‖ := by
  rw [← norm_toLp_eq, ← norm_toLp_eq u, toLp_fourierMultiplierLinftyCLM]
  exact Lp.norm_fourierMultiplierCLM_apply_le m _

/-- The composition of two scalar multipliers is the multiplier with the product symbol. -/
theorem fourierMultiplierLinftyCLM_fourierMultiplierLinftyCLM (u : H^{t}(E, F)) :
    fourierMultiplierLinftyCLM r s m₁ (fourierMultiplierLinftyCLM s t m₂ u) =
      fourierMultiplierLinftyCLM r t (m₁ • m₂ : Lp ℂ ∞ (volume : Measure E)) u := by
  refine injective_toLp E F r 2 ?_
  simp only [toLp_fourierMultiplierLinftyCLM, Lp.fourierMultiplierCLM_fourierMultiplierCLM_apply]

/-- Two scalar multipliers commute: `T_{m₁} T_{m₂} = T_{m₂} T_{m₁}` from `Hˢ` to `Hʳ`. -/
theorem fourierMultiplierLinftyCLM_comm (u : H^{s}(E, F)) :
    fourierMultiplierLinftyCLM r s m₁ (fourierMultiplierLinftyCLM s s m₂ u) =
      fourierMultiplierLinftyCLM r r m₂ (fourierMultiplierLinftyCLM r s m₁ u) := by
  refine injective_toLp E F r 2 ?_
  simp only [toLp_fourierMultiplierLinftyCLM]
  exact Lp.fourierMultiplierCLM_fourierMultiplierCLM_comm m₁ m₂ u.toLp

/-- A scalar multiplier with real symbol is self-adjoint on `Hˢ`. -/
theorem inner_fourierMultiplierLinftyCLM_left {m : Lp ℂ ∞ (volume : Measure E)} (hm : star m = m)
    (u v : H^{s}(E, F)) :
    ⟪fourierMultiplierLinftyCLM s s m u, v⟫_ℂ = ⟪u, fourierMultiplierLinftyCLM s s m v⟫_ℂ := by
  rw [← inner_toLp_toLp, ← inner_toLp_toLp, toLp_fourierMultiplierLinftyCLM,
    toLp_fourierMultiplierLinftyCLM]
  exact (Lp.isSelfAdjoint_fourierMultiplierCLM hm).isSymmetric _ _

/-- **Scalar and operator-valued multipliers commute**, for instance a scalar multiplier and the
Leray projection. -/
theorem fourierOperatorMultiplierCLM_fourierMultiplierLinftyCLM
    (p : Lp (F →L[ℂ] G) ∞ (volume : Measure E)) (u : H^{s}(E, F)) :
    fourierOperatorMultiplierCLM r p (fourierMultiplierLinftyCLM r s m u) =
      fourierMultiplierLinftyCLM r s m (fourierOperatorMultiplierCLM s p u) := by
  refine ext_of_fourier_toLp_ae_eq ?_
  filter_upwards [coeFn_fourier_toLp_fourierOperatorMultiplierCLM p
      (fourierMultiplierLinftyCLM r s m u),
    coeFn_fourier_toLp_fourierMultiplierLinftyCLM m u,
    coeFn_fourier_toLp_fourierMultiplierLinftyCLM m (fourierOperatorMultiplierCLM s p u),
    coeFn_fourier_toLp_fourierOperatorMultiplierCLM p u] with ξ h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄, map_smul]

/-- **Scalar multipliers commute with the inclusions** `Hˢ ⊆ Hʳ`, `r ≤ s`. -/
theorem inclusion_fourierMultiplierLinftyCLM (h : r ≤ s) (u : H^{s}(E, F)) :
    inclusion h (fourierMultiplierLinftyCLM s s m u) =
      fourierMultiplierLinftyCLM r r m (inclusion h u) := by
  refine ext_of_fourier_toLp_ae_eq ?_
  filter_upwards [coeFn_fourier_toLp_inclusion h (fourierMultiplierLinftyCLM s s m u),
    coeFn_fourier_toLp_fourierMultiplierLinftyCLM (r := s) m u,
    coeFn_fourier_toLp_fourierMultiplierLinftyCLM (r := r) m (inclusion h u),
    coeFn_fourier_toLp_inclusion h u] with ξ h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄, smul_comm]

/-- **Conjugation.** If `m (-ξ) = conj (m ξ)`, the scalar multiplier with symbol `m` commutes with
a conjugate-linear map applied to the values. -/
theorem fourierMultiplierLinftyCLM_conjPostcomp {m : Lp ℂ ∞ (volume : Measure E)}
    (hm : ∀ᵐ ξ, m ξ = conj (m (-ξ))) (L : F →L⋆[ℂ] G) (u : H^{s}(E, F)) :
    fourierMultiplierLinftyCLM r s m (conjPostcomp E s 2 L u) =
      conjPostcomp E r 2 L (fourierMultiplierLinftyCLM r s m u) := by
  refine injective_toLp E G r 2 ?_
  simp only [toLp_fourierMultiplierLinftyCLM, toLp_conjPostcomp]
  exact Lp.fourierMultiplierCLM_conj_compLp hm L u.toLp

/-! ### The truncation symbols -/

/-- The weight `⟨ξ⟩ ^ a = (1 + ‖ξ‖²) ^ (a / 2)` cut off to the closed ball `‖ξ‖ ≤ N`. -/
def truncationSymbol (N a : ℝ) (ξ : E) : ℂ :=
  (Metric.closedBall (0 : E) N).indicator (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (a / 2) : ℝ) : ℂ)) ξ

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem measurable_truncationSymbol (N a : ℝ) : Measurable (truncationSymbol (E := E) N a) :=
  Measurable.indicator (by fun_prop) Metric.isClosed_closedBall.measurableSet

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Cutting off to the balls `‖ξ‖ ≤ M` and `‖ξ‖ ≤ N` is cutting off to the smaller one. -/
theorem truncationSymbol_mul_truncationSymbol_min (M N a b : ℝ) (ξ : E) :
    truncationSymbol M a ξ * truncationSymbol N b ξ = truncationSymbol (min M N) (a + b) ξ := by
  have h : Metric.closedBall (0 : E) (min M N) = Metric.closedBall 0 M ∩ Metric.closedBall 0 N := by
    ext
    simp
  unfold truncationSymbol
  rw [h, ← Set.inter_indicator_mul]
  congr 1
  ext η
  rw [← Complex.ofReal_mul, ← Real.rpow_add (by positivity), add_div]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
@[simp]
theorem truncationSymbol_mul_truncationSymbol (N a b : ℝ) (ξ : E) :
    truncationSymbol N a ξ * truncationSymbol N b ξ = truncationSymbol N (a + b) ξ := by
  rw [truncationSymbol_mul_truncationSymbol_min, min_self]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem weight_mul_truncationSymbol (N a b : ℝ) (ξ : E) :
    (((1 + ‖ξ‖ ^ 2) ^ (a / 2) : ℝ) : ℂ) * truncationSymbol N b ξ =
      truncationSymbol N (a + b) ξ := by
  unfold truncationSymbol
  by_cases hξ : ξ ∈ Metric.closedBall (0 : E) N
  · rw [Set.indicator_of_mem hξ, Set.indicator_of_mem hξ, ← Complex.ofReal_mul,
      ← Real.rpow_add (by positivity), add_div]
  · rw [Set.indicator_of_notMem hξ, Set.indicator_of_notMem hξ, mul_zero]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The truncation symbol is even. -/
@[simp]
theorem truncationSymbol_neg (N a : ℝ) (ξ : E) :
    truncationSymbol N a (-ξ) = truncationSymbol N a ξ := by
  classical
  unfold truncationSymbol
  simp only [Set.indicator_apply, Metric.mem_closedBall, dist_zero_right, norm_neg]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The truncation symbol is real. -/
@[simp]
theorem conj_truncationSymbol (N a : ℝ) (ξ : E) :
    conj (truncationSymbol N a ξ) = truncationSymbol N a ξ := by
  classical
  unfold truncationSymbol
  rw [Set.indicator_apply]
  split_ifs <;> simp only [Complex.conj_ofReal, map_zero]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem norm_truncationSymbol_le_one {a : ℝ} (ha : a ≤ 0) (N : ℝ) (ξ : E) :
    ‖truncationSymbol N a ξ‖ ≤ 1 := by
  unfold truncationSymbol
  by_cases hξ : ξ ∈ Metric.closedBall (0 : E) N
  · rw [Set.indicator_of_mem hξ, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [norm_nonneg ξ]) (by linarith)
  · rw [Set.indicator_of_notMem hξ, norm_zero]
    exact zero_le_one

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem norm_truncationSymbol_le {a : ℝ} (ha : 0 ≤ a) (N : ℝ) (ξ : E) :
    ‖truncationSymbol N a ξ‖ ≤ (1 + N ^ 2) ^ (a / 2) := by
  unfold truncationSymbol
  by_cases hξ : ξ ∈ Metric.closedBall (0 : E) N
  · rw [Set.indicator_of_mem hξ, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hξN : ‖ξ‖ ≤ N := by simpa using hξ
    exact Real.rpow_le_rpow (by positivity)
      (by nlinarith [pow_le_pow_left₀ (norm_nonneg ξ) hξN 2]) (by linarith)
  · rw [Set.indicator_of_notMem hξ, norm_zero]
    positivity

theorem memLp_truncationSymbol (N a : ℝ) : MemLp (truncationSymbol (E := E) N a) ∞ volume :=
  memLp_top_of_bound (measurable_truncationSymbol N a).aestronglyMeasurable
    (max 1 ((1 + N ^ 2) ^ (a / 2))) (.of_forall fun ξ ↦ by
      rcases le_total a 0 with ha | ha
      · exact (norm_truncationSymbol_le_one ha N ξ).trans (le_max_left _ _)
      · exact (norm_truncationSymbol_le ha N ξ).trans (le_max_right _ _))

/-- The truncation symbol as an element of `L^∞`. -/
def truncationSymbolLinfty (N a : ℝ) : Lp ℂ ∞ (volume : Measure E) :=
  (memLp_truncationSymbol N a).toLp _

theorem coeFn_truncationSymbolLinfty (N a : ℝ) :
    ⇑(truncationSymbolLinfty (E := E) N a) =ᵐ[volume] truncationSymbol N a :=
  (memLp_truncationSymbol N a).coeFn_toLp

theorem star_truncationSymbolLinfty (N a : ℝ) :
    star (truncationSymbolLinfty (E := E) N a) = truncationSymbolLinfty N a := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_star (truncationSymbolLinfty (E := E) N a),
    coeFn_truncationSymbolLinfty (E := E) N a] with ξ h₁ h₂
  rw [h₁, Pi.star_apply, h₂, Complex.star_def, conj_truncationSymbol]

/-! ### The Fourier truncation -/

/-- The **Fourier truncation** `Hˢ → Hʳ` to the frequencies `‖ξ‖ ≤ N`: the scalar multiplier with
symbol `1_{‖ξ‖ ≤ N} ⟨ξ⟩ ^ (r - s)` on the weighted `L²` Fourier transforms `⟨ξ⟩ ^ s û` of
`u ∈ Hˢ`. It multiplies the function `û` by `1_{‖ξ‖ ≤ N}`, so truncations of different orders agree
as distributions on elements of `Hˢ` and `Hᵗ` that are the same distribution
(`BesselPotentialSpace.toDistr_truncationCLM_eq_of_toDistr_eq`). -/
def truncationCLM (N r s : ℝ) : H^{s}(E, F) →L[ℂ] H^{r}(E, F) :=
  fourierMultiplierLinftyCLM r s (truncationSymbolLinfty N (r - s))

theorem truncationCLM_def (N r s : ℝ) :
    truncationCLM (E := E) (F := F) N r s =
      fourierMultiplierLinftyCLM r s (truncationSymbolLinfty N (r - s)) :=
  (rfl)

/-- The weighted Fourier transform of the truncation `P_N u ∈ Hʳ` of `u ∈ Hˢ` is
`1_{‖ξ‖ ≤ N} ⟨ξ⟩ ^ (r - s)` times that of `u`. -/
theorem coeFn_fourier_toLp_truncationCLM (N : ℝ) (u : H^{s}(E, F)) :
    ⇑(𝓕 (truncationCLM N r s u).toLp : Lp F 2 (volume : Measure E)) =ᵐ[volume]
      fun ξ ↦ truncationSymbol N (r - s) ξ • (𝓕 u.toLp : Lp F 2 (volume : Measure E)) ξ := by
  filter_upwards [coeFn_fourier_toLp_fourierMultiplierLinftyCLM (r := r)
      (truncationSymbolLinfty N (r - s)) u,
    coeFn_truncationSymbolLinfty (E := E) N (r - s)] with ξ h₁ h₂
  rw [← h₂]
  exact h₁

/-- **The truncations of all orders agree.** If `u ∈ Hˢ` and `v ∈ Hᵗ` are the same tempered
distribution, so are their truncations `P_N u ∈ Hʳ` and `P_N v ∈ H^{r'}`. -/
theorem toDistr_truncationCLM_eq_of_toDistr_eq {r' : ℝ} (N : ℝ) {u : H^{s}(E, F)}
    {v : H^{t}(E, F)} (h : u.toDistr = v.toDistr) :
    (truncationCLM N r s u).toDistr = (truncationCLM N r' t v).toDistr := by
  refine toDistr_eq_of_fourier_toLp_ae_eq ?_
  filter_upwards [coeFn_fourier_toLp_truncationCLM (r := r') N v,
    coeFn_fourier_toLp_truncationCLM (r := r) N u, fourier_toLp_ae_eq_of_toDistr_eq h]
    with ξ h₁ h₂ h₃
  rw [h₁, h₂, h₃, smul_smul, smul_smul, mul_comm (truncationSymbol _ _ _),
    weight_mul_truncationSymbol, weight_mul_truncationSymbol,
    show t - s + (r' - t) = r' - r + (r - s) by ring]

/-- A band-limited element of `Hˢ`, `P_N u = u`, is the distribution `P_N u ∈ Hʳ` for every
real `r`, so it lies in every `Hʳ`. -/
theorem toDistr_truncationCLM_eq_of_eq {N : ℝ} {u : H^{s}(E, F)} (h : truncationCLM N s s u = u) :
    (truncationCLM N r s u).toDistr = u.toDistr := by
  conv_rhs => rw [← h]
  exact toDistr_truncationCLM_eq_of_toDistr_eq N rfl

/-- **Composition of truncations.** Truncating to the frequencies `‖ξ‖ ≤ N` and then to `‖ξ‖ ≤ M`
is truncating to `‖ξ‖ ≤ min M N`. -/
theorem truncationCLM_truncationCLM_min (M N : ℝ) (u : H^{t}(E, F)) :
    truncationCLM M r s (truncationCLM N s t u) = truncationCLM (min M N) r t u := by
  refine ext_of_fourier_toLp_ae_eq ?_
  filter_upwards [coeFn_fourier_toLp_truncationCLM (r := r) M (truncationCLM N s t u),
    coeFn_fourier_toLp_truncationCLM (r := s) N u,
    coeFn_fourier_toLp_truncationCLM (r := r) (min M N) u] with ξ h₁ h₂ h₃
  rw [h₁, h₂, h₃, smul_smul, truncationSymbol_mul_truncationSymbol_min, sub_add_sub_cancel]

/-- **Composition of truncations** with the same cutoff. In particular the truncation `P_N` on `Hˢ`
is idempotent. -/
@[simp]
theorem truncationCLM_truncationCLM (N : ℝ) (u : H^{t}(E, F)) :
    truncationCLM N r s (truncationCLM N s t u) = truncationCLM N r t u := by
  rw [truncationCLM_truncationCLM_min, min_self]

/-- **Nested truncations.** For `N ≤ M`, truncating to the frequencies `‖ξ‖ ≤ N` and then to
`‖ξ‖ ≤ M` is truncating to `‖ξ‖ ≤ N`. -/
theorem truncationCLM_truncationCLM_of_le {N M : ℝ} (h : N ≤ M) (u : H^{t}(E, F)) :
    truncationCLM M r s (truncationCLM N s t u) = truncationCLM N r t u := by
  rw [truncationCLM_truncationCLM_min, min_eq_right h]

/-- **Nested truncations.** For `M ≤ N`, truncating to the frequencies `‖ξ‖ ≤ N` and then to
`‖ξ‖ ≤ M` is truncating to `‖ξ‖ ≤ M`. -/
theorem truncationCLM_truncationCLM_of_ge {N M : ℝ} (h : M ≤ N) (u : H^{t}(E, F)) :
    truncationCLM M r s (truncationCLM N s t u) = truncationCLM M r t u := by
  rw [truncationCLM_truncationCLM_min, min_eq_left h]

/-- **The truncation commutes with the inclusions** `Hˢ ⊆ Hʳ`, `r ≤ s`. -/
@[simp]
theorem inclusion_truncationCLM (h : r ≤ s) (N : ℝ) (u : H^{t}(E, F)) :
    inclusion h (truncationCLM N s t u) = truncationCLM N r t u :=
  ext (by rw [toDistr_inclusion]; exact toDistr_truncationCLM_eq_of_toDistr_eq N rfl)

/-- Truncating the inclusion of `u ∈ Hˢ` in `Hʳ` is truncating `u`. -/
@[simp]
theorem truncationCLM_inclusion (h : r ≤ s) (N : ℝ) (u : H^{s}(E, F)) :
    truncationCLM N t r (inclusion h u) = truncationCLM N t s u :=
  ext (toDistr_truncationCLM_eq_of_toDistr_eq N (toDistr_inclusion h u))

/-- **The truncation gains as many derivatives as wanted**, at the cost `⟨N⟩ ^ (r - s)`: for
`s ≤ r`, `‖P_N u‖_{Hʳ} ≤ (1 + N²) ^ ((r - s) / 2) ‖u‖_{Hˢ}`. -/
theorem norm_truncationCLM_apply_le (h : s ≤ r) (N : ℝ) (u : H^{s}(E, F)) :
    ‖truncationCLM N r s u‖ ≤ (1 + N ^ 2) ^ ((r - s) / 2) * ‖u‖ :=
  norm_le_of_fourier_toLp (by
    filter_upwards [coeFn_fourier_toLp_truncationCLM (r := r) N u] with ξ hξ
    rw [hξ, norm_smul]
    exact mul_le_mul_of_nonneg_right (norm_truncationSymbol_le (by linarith) N ξ)
      (norm_nonneg _))

/-- For `r ≤ s`, the truncation `Hˢ → Hʳ` has norm at most `1`. -/
theorem norm_truncationCLM_apply_le_of_le (h : r ≤ s) (N : ℝ) (u : H^{s}(E, F)) :
    ‖truncationCLM N r s u‖ ≤ ‖u‖ := by
  simpa only [one_mul] using norm_le_of_fourier_toLp (C := 1) (by
    filter_upwards [coeFn_fourier_toLp_truncationCLM (r := r) N u] with ξ hξ
    rw [hξ, norm_smul, one_mul]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (norm_truncationSymbol_le_one (by linarith) N ξ))

/-- **The tail of the truncation.** For `r ≤ s` and `N ≥ 0`, the frequencies `‖ξ‖ > N` of
`u ∈ Hˢ` have `Hʳ` norm at most `(1 + N²) ^ ((r - s) / 2) ‖u‖_{Hˢ}`. -/
theorem norm_inclusion_sub_truncationCLM_le (h : r ≤ s) {N : ℝ} (hN : 0 ≤ N)
    (u : H^{s}(E, F)) :
    ‖inclusion h u - truncationCLM N r s u‖ ≤ (1 + N ^ 2) ^ ((r - s) / 2) * ‖u‖ := by
  refine norm_le_of_fourier_toLp ?_
  rw [toLp_sub, fourier_sub]
  filter_upwards [Lp.coeFn_sub (𝓕 (inclusion h u).toLp : Lp F 2 (volume : Measure E))
      (𝓕 (truncationCLM N r s u).toLp), coeFn_fourier_toLp_inclusion h u,
    coeFn_fourier_toLp_truncationCLM (r := r) N u] with ξ h₁ h₂ h₃
  rw [h₁, Pi.sub_apply, h₂, h₃, ← sub_smul, norm_smul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  unfold truncationSymbol
  by_cases hξ : ξ ∈ Metric.closedBall (0 : E) N
  · rw [Set.indicator_of_mem hξ, sub_self, norm_zero]
    positivity
  · rw [Set.indicator_of_notMem hξ, sub_zero, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    have hξN : N ≤ ‖ξ‖ := (by simpa using hξ : N < ‖ξ‖).le
    exact Real.rpow_le_rpow_of_nonpos (by positivity)
      (by nlinarith [pow_le_pow_left₀ hN hξN 2]) (by linarith)

/-- **The tail of the truncation in `L²`.** For `0 ≤ s` and `N ≥ 0`, the frequencies `‖ξ‖ > N` of
`u ∈ Hˢ` have `L²` norm at most `(1 + N²) ^ (-s / 2) ‖u‖_{Hˢ}`. -/
theorem norm_inclusionLp_sub_truncationCLM_le (hs : 0 ≤ s) {N : ℝ} (hN : 0 ≤ N)
    (u : H^{s}(E, F)) :
    ‖inclusionLp hs (u - truncationCLM N s s u)‖ ≤ (1 + N ^ 2) ^ (-s / 2) * ‖u‖ := by
  rw [← toLp_inclusion, norm_toLp_eq (inclusion hs (u - truncationCLM N s s u)), map_sub,
    inclusion_truncationCLM, ← zero_sub s]
  exact norm_inclusion_sub_truncationCLM_le hs hN u

/-- **The truncation converges to the identity** on `Hˢ` as `N → ∞` along the integers. -/
theorem tendsto_truncationCLM_self (u : H^{s}(E, F)) :
    Tendsto (fun n : ℕ ↦ truncationCLM n s s u) atTop (𝓝 u) := by
  have h := Lp.tendsto_fourierMultiplierCLM_apply_self (F := F) (C := 1) (l := atTop)
    (m := fun n : ℕ ↦ truncationSymbolLinfty (E := E) n (s - s))
    (.of_forall fun n ↦ by
      filter_upwards [coeFn_truncationSymbolLinfty (E := E) n (s - s)] with ξ hξ
      rw [hξ]
      exact norm_truncationSymbol_le_one (by simp) _ ξ)
    (by
      filter_upwards [ae_all_iff.2 fun n : ℕ ↦ coeFn_truncationSymbolLinfty (E := E) n (s - s)]
        with ξ hξ
      simp only [hξ]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ⌈‖ξ‖⌉₊] with n hn
      have hξn : ξ ∈ Metric.closedBall (0 : E) n := by
        simpa using (Nat.le_ceil ‖ξ‖).trans (by exact_mod_cast hn)
      rw [truncationSymbol, Set.indicator_of_mem hξn, sub_self, zero_div, Real.rpow_zero,
        Complex.ofReal_one])
    u.toLp
  have h2 := ((toLpₗᵢ E F s 2).symm.continuous.tendsto _).comp h
  rw [toLpₗᵢ_symm_apply_eq_ofLp, ofLp_toLp] at h2
  refine Tendsto.congr (fun n ↦ injective_toLp E F s 2 ?_) h2
  rw [Function.comp_apply, toLpₗᵢ_symm_apply_eq_ofLp, toLp_ofLp, truncationCLM_def,
    toLp_fourierMultiplierLinftyCLM]

/-- **Continuous representatives of band-limited fields.** For `s, r > dim E / 2`, the lift
`P_N u ∈ Hʳ` of a band-limited `u ∈ Hˢ`, `P_N u = u`, has the continuous representative of `u`. -/
theorem toZeroAtInfty_truncationCLM_of_eq {N : ℝ} {u : H^{s}(E, F)}
    (h : truncationCLM N s s u = u) (hs : Module.finrank ℝ E < 2 * s)
    (hr : Module.finrank ℝ E < 2 * r) :
    toZeroAtInfty hr (truncationCLM N r s u) = toZeroAtInfty hs u :=
  toZeroAtInfty_congr (toDistr_truncationCLM_eq_of_eq h)

/-! ### The truncation on `Hˢ` -/

/-- The truncation `P_N` on `Hˢ` is self-adjoint. -/
theorem inner_truncationCLM_left (N : ℝ) (u v : H^{s}(E, F)) :
    ⟪truncationCLM N s s u, v⟫_ℂ = ⟪u, truncationCLM N s s v⟫_ℂ :=
  inner_fourierMultiplierLinftyCLM_left (star_truncationSymbolLinfty N _) u v

/-- For `0 ≤ s` and `0 ≤ t`, the truncations `P_N` on `Hˢ` and `Hᵗ` are symmetric to each other for
the `L²` inner product. -/
theorem inner_inclusionLp_truncationCLM_left (hs : 0 ≤ s) (ht : 0 ≤ t) (N : ℝ) (u : H^{s}(E, F))
    (v : H^{t}(E, F)) :
    ⟪inclusionLp hs (truncationCLM N s s u), inclusionLp ht v⟫_ℂ =
      ⟪inclusionLp hs u, inclusionLp ht (truncationCLM N t t v)⟫_ℂ := by
  rw [inner_inclusionLp_inclusionLp, inner_inclusionLp_inclusionLp, inclusion_truncationCLM,
    inclusion_truncationCLM, ← truncationCLM_inclusion hs, ← truncationCLM_inclusion ht,
    inner_truncationCLM_left]

/-- The truncation commutes with every operator-valued Fourier multiplier, such as the Leray
projection. -/
theorem fourierOperatorMultiplierCLM_truncationCLM (N : ℝ)
    (p : Lp (F →L[ℂ] G) ∞ (volume : Measure E)) (u : H^{s}(E, F)) :
    fourierOperatorMultiplierCLM r p (truncationCLM N r s u) =
      truncationCLM N r s (fourierOperatorMultiplierCLM s p u) :=
  fourierOperatorMultiplierCLM_fourierMultiplierLinftyCLM _ p u

/-- The truncation commutes with a conjugate-linear map applied to the values. -/
theorem truncationCLM_conjPostcomp (N : ℝ) (L : F →L⋆[ℂ] G) (u : H^{s}(E, F)) :
    truncationCLM N r s (conjPostcomp E s 2 L u) = conjPostcomp E r 2 L (truncationCLM N r s u) :=
  fourierMultiplierLinftyCLM_conjPostcomp
    (Lp.ae_eq_conj_neg_of_ae_eq (coeFn_truncationSymbolLinfty N _) fun ξ ↦ by
      rw [truncationSymbol_neg, conj_truncationSymbol]) L u

/-! ### The truncated Laplacian -/

/-- The symbol `2π ‖ξ‖` of `(-Δ) ^ (1 / 2)`, cut off to the closed ball `‖ξ‖ ≤ N`. -/
def sqrtNegLaplacianTruncationSymbol (N : ℝ) (ξ : E) : ℂ :=
  (Metric.closedBall (0 : E) N).indicator (fun ξ ↦ ((2 * π * ‖ξ‖ : ℝ) : ℂ)) ξ

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The symbol of `(-Δ_N) ^ (1 / 2)` is even. -/
@[simp]
theorem sqrtNegLaplacianTruncationSymbol_neg (N : ℝ) (ξ : E) :
    sqrtNegLaplacianTruncationSymbol N (-ξ) = sqrtNegLaplacianTruncationSymbol N ξ := by
  classical
  unfold sqrtNegLaplacianTruncationSymbol
  simp only [Set.indicator_apply, Metric.mem_closedBall, dist_zero_right, norm_neg]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The symbol of `(-Δ_N) ^ (1 / 2)` is real. -/
@[simp]
theorem conj_sqrtNegLaplacianTruncationSymbol (N : ℝ) (ξ : E) :
    conj (sqrtNegLaplacianTruncationSymbol N ξ) = sqrtNegLaplacianTruncationSymbol N ξ := by
  classical
  unfold sqrtNegLaplacianTruncationSymbol
  rw [Set.indicator_apply]
  split_ifs <;> simp only [Complex.conj_ofReal, map_zero]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem norm_sqrtNegLaplacianTruncationSymbol_le (N : ℝ) (ξ : E) :
    ‖sqrtNegLaplacianTruncationSymbol N ξ‖ ≤ 2 * π * |N| := by
  unfold sqrtNegLaplacianTruncationSymbol
  by_cases hξ : ξ ∈ Metric.closedBall (0 : E) N
  · rw [Set.indicator_of_mem hξ, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hξN : ‖ξ‖ ≤ N := by simpa using hξ
    gcongr
    exact hξN.trans (le_abs_self N)
  · rw [Set.indicator_of_notMem hξ, norm_zero]
    positivity

theorem memLp_sqrtNegLaplacianTruncationSymbol (N : ℝ) :
    MemLp (sqrtNegLaplacianTruncationSymbol (E := E) N) ∞ volume :=
  memLp_top_of_bound (Measurable.indicator (by fun_prop)
    Metric.isClosed_closedBall.measurableSet).aestronglyMeasurable (2 * π * |N|)
    (.of_forall (norm_sqrtNegLaplacianTruncationSymbol_le N))

/-- The symbol of `(-Δ_N) ^ (1 / 2)` as an element of `L^∞`. -/
def sqrtNegLaplacianTruncationSymbolLinfty (N : ℝ) : Lp ℂ ∞ (volume : Measure E) :=
  (memLp_sqrtNegLaplacianTruncationSymbol N).toLp _

theorem coeFn_sqrtNegLaplacianTruncationSymbolLinfty (N : ℝ) :
    ⇑(sqrtNegLaplacianTruncationSymbolLinfty (E := E) N) =ᵐ[volume]
      sqrtNegLaplacianTruncationSymbol N :=
  (memLp_sqrtNegLaplacianTruncationSymbol N).coeFn_toLp

theorem star_sqrtNegLaplacianTruncationSymbolLinfty (N : ℝ) :
    star (sqrtNegLaplacianTruncationSymbolLinfty (E := E) N) =
      sqrtNegLaplacianTruncationSymbolLinfty N := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_star (sqrtNegLaplacianTruncationSymbolLinfty (E := E) N),
    coeFn_sqrtNegLaplacianTruncationSymbolLinfty (E := E) N] with ξ h₁ h₂
  rw [h₁, Pi.star_apply, h₂, Complex.star_def, conj_sqrtNegLaplacianTruncationSymbol]

/-- The operator `A_N = (-Δ_N) ^ (1 / 2)` on `Hˢ`, with symbol `2π ‖ξ‖ 1_{‖ξ‖ ≤ N}`
(`BesselPotentialSpace.coeFn_fourier_toLp_sqrtNegLaplacianTruncationCLM`). -/
def sqrtNegLaplacianTruncationCLM (N s : ℝ) : H^{s}(E, F) →L[ℂ] H^{s}(E, F) :=
  fourierMultiplierLinftyCLM s s (sqrtNegLaplacianTruncationSymbolLinfty N)

theorem sqrtNegLaplacianTruncationCLM_def (N s : ℝ) :
    sqrtNegLaplacianTruncationCLM (E := E) (F := F) N s =
      fourierMultiplierLinftyCLM s s (sqrtNegLaplacianTruncationSymbolLinfty N) :=
  (rfl)

/-- The weighted Fourier transform of `A_N u` is `2π ‖ξ‖ 1_{‖ξ‖ ≤ N}` times that of `u`. -/
theorem coeFn_fourier_toLp_sqrtNegLaplacianTruncationCLM (N : ℝ) (u : H^{s}(E, F)) :
    ⇑(𝓕 (sqrtNegLaplacianTruncationCLM N s u).toLp : Lp F 2 (volume : Measure E)) =ᵐ[volume]
      fun ξ ↦ sqrtNegLaplacianTruncationSymbol N ξ •
        (𝓕 u.toLp : Lp F 2 (volume : Measure E)) ξ := by
  filter_upwards [coeFn_fourier_toLp_fourierMultiplierLinftyCLM (r := s)
      (sqrtNegLaplacianTruncationSymbolLinfty N) u,
    coeFn_sqrtNegLaplacianTruncationSymbolLinfty (E := E) N] with ξ h₁ h₂
  rw [← h₂]
  exact h₁

/-- The **truncated Laplacian** `Δ_N = -A_N²` on `Hˢ`, with symbol `-4π² ‖ξ‖² 1_{‖ξ‖ ≤ N}`
(`BesselPotentialSpace.coeFn_fourier_toLp_laplacianTruncationCLM`). -/
def laplacianTruncationCLM (N s : ℝ) : H^{s}(E, F) →L[ℂ] H^{s}(E, F) :=
  -(sqrtNegLaplacianTruncationCLM N s ∘L sqrtNegLaplacianTruncationCLM N s)

theorem laplacianTruncationCLM_def (N s : ℝ) :
    laplacianTruncationCLM (E := E) (F := F) N s =
      -(sqrtNegLaplacianTruncationCLM N s ∘L sqrtNegLaplacianTruncationCLM N s) :=
  (rfl)

/-- The weighted Fourier transform of `Δ_N u` is `-(2π ‖ξ‖ 1_{‖ξ‖ ≤ N}) ^ 2` times that of `u`. -/
theorem coeFn_fourier_toLp_laplacianTruncationCLM (N : ℝ) (u : H^{s}(E, F)) :
    ⇑(𝓕 (laplacianTruncationCLM N s u).toLp : Lp F 2 (volume : Measure E)) =ᵐ[volume]
      fun ξ ↦ (-sqrtNegLaplacianTruncationSymbol N ξ ^ 2) •
        (𝓕 u.toLp : Lp F 2 (volume : Measure E)) ξ := by
  rw [laplacianTruncationCLM_def, neg_apply, ContinuousLinearMap.comp_apply, toLp_neg,
    FourierTransform.fourier_neg]
  filter_upwards [Lp.coeFn_neg (𝓕 (sqrtNegLaplacianTruncationCLM N s
      (sqrtNegLaplacianTruncationCLM N s u)).toLp : Lp F 2 (volume : Measure E)),
    coeFn_fourier_toLp_sqrtNegLaplacianTruncationCLM N (sqrtNegLaplacianTruncationCLM N s u),
    coeFn_fourier_toLp_sqrtNegLaplacianTruncationCLM N u] with ξ h₁ h₂ h₃
  rw [h₁, Pi.neg_apply, h₂, h₃, smul_smul, neg_smul, sq]

/-- **The truncated Laplacian is dissipative**: `Re ⟪Δ_N u, u⟫_{Hˢ} = -‖A_N u‖² ≤ 0`. -/
theorem re_inner_laplacianTruncationCLM_self (N : ℝ) (u : H^{s}(E, F)) :
    (⟪laplacianTruncationCLM N s u, u⟫_ℂ).re = -‖sqrtNegLaplacianTruncationCLM N s u‖ ^ 2 := by
  have h : ⟪sqrtNegLaplacianTruncationCLM N s (sqrtNegLaplacianTruncationCLM N s u), u⟫_ℂ =
      ⟪sqrtNegLaplacianTruncationCLM N s u, sqrtNegLaplacianTruncationCLM N s u⟫_ℂ :=
    inner_fourierMultiplierLinftyCLM_left (star_sqrtNegLaplacianTruncationSymbolLinfty N) _ u
  rw [laplacianTruncationCLM_def, neg_apply, ContinuousLinearMap.comp_apply,
    inner_neg_left, h, Complex.neg_re, inner_self_eq_norm_sq_to_K]
  norm_cast

theorem re_inner_laplacianTruncationCLM_self_nonpos (N : ℝ) (u : H^{s}(E, F)) :
    (⟪laplacianTruncationCLM N s u, u⟫_ℂ).re ≤ 0 := by
  rw [re_inner_laplacianTruncationCLM_self]
  exact neg_nonpos.2 (sq_nonneg _)

/-- The truncated Laplacian is bounded, with norm at most `4π² N²`. -/
theorem norm_laplacianTruncationCLM_apply_le (N : ℝ) (u : H^{s}(E, F)) :
    ‖laplacianTruncationCLM N s u‖ ≤ (2 * π * |N|) ^ 2 * ‖u‖ := by
  have hA (v : H^{s}(E, F)) : ‖sqrtNegLaplacianTruncationCLM N s v‖ ≤ 2 * π * |N| * ‖v‖ :=
    (norm_fourierMultiplierLinftyCLM_apply_le _ v).trans (mul_le_mul_of_nonneg_right
      (Lp.norm_le_of_ae_bound_top (by positivity) (by
        filter_upwards [coeFn_sqrtNegLaplacianTruncationSymbolLinfty (E := E) N] with ξ hξ
        rw [hξ]
        exact norm_sqrtNegLaplacianTruncationSymbol_le N ξ)) (norm_nonneg v))
  rw [laplacianTruncationCLM_def, neg_apply, norm_neg,
    ContinuousLinearMap.comp_apply, sq, mul_assoc]
  exact (hA _).trans (mul_le_mul_of_nonneg_left (hA u) (by positivity))

/-- The truncated Laplacian commutes with the truncations, of any orders. -/
theorem laplacianTruncationCLM_truncationCLM (N M : ℝ) (u : H^{s}(E, F)) :
    laplacianTruncationCLM N r (truncationCLM M r s u) =
      truncationCLM M r s (laplacianTruncationCLM N s u) := by
  simp only [laplacianTruncationCLM_def, neg_apply, ContinuousLinearMap.comp_apply,
    map_neg, sqrtNegLaplacianTruncationCLM_def, truncationCLM_def]
  rw [fourierMultiplierLinftyCLM_comm (truncationSymbolLinfty M (r - s)),
    fourierMultiplierLinftyCLM_comm (truncationSymbolLinfty M (r - s))]

/-- For `N ≤ M`, the truncated Laplacians `Δ_N` and `Δ_M` agree on the frequencies `‖ξ‖ ≤ N`. -/
theorem laplacianTruncationCLM_truncationCLM_of_le {N M : ℝ} (h : N ≤ M) (u : H^{s}(E, F)) :
    laplacianTruncationCLM M r (truncationCLM N r s u) =
      laplacianTruncationCLM N r (truncationCLM N r s u) := by
  refine ext_of_fourier_toLp_ae_eq ?_
  filter_upwards [coeFn_fourier_toLp_laplacianTruncationCLM M (truncationCLM N r s u),
    coeFn_fourier_toLp_laplacianTruncationCLM N (truncationCLM N r s u),
    coeFn_fourier_toLp_truncationCLM (r := r) N u] with ξ h₁ h₂ h₃
  rw [h₁, h₂, h₃, smul_smul, smul_smul]
  congr 1
  by_cases hξ : ξ ∈ Metric.closedBall (0 : E) N
  · unfold sqrtNegLaplacianTruncationSymbol
    rw [Set.indicator_of_mem hξ, Set.indicator_of_mem (Metric.closedBall_subset_closedBall h hξ)]
  · unfold truncationSymbol
    rw [Set.indicator_of_notMem hξ, mul_zero, mul_zero]

/-- **The truncated Laplacian commutes with the inclusions** `Hˢ ⊆ Hʳ`, `r ≤ s`. -/
theorem inclusion_laplacianTruncationCLM (h : r ≤ s) (N : ℝ) (u : H^{s}(E, F)) :
    inclusion h (laplacianTruncationCLM N s u) = laplacianTruncationCLM N r (inclusion h u) := by
  simp only [laplacianTruncationCLM_def, neg_apply, ContinuousLinearMap.comp_apply, map_neg,
    sqrtNegLaplacianTruncationCLM_def, inclusion_fourierMultiplierLinftyCLM]

/-- For `0 ≤ s`, the truncated Laplacian on `Hˢ` is dissipative for the `L²` inner product. -/
theorem re_inner_inclusionLp_laplacianTruncationCLM_self_nonpos (hs : 0 ≤ s) (N : ℝ)
    (u : H^{s}(E, F)) :
    (⟪inclusionLp hs (laplacianTruncationCLM N s u), inclusionLp hs u⟫_ℂ).re ≤ 0 := by
  rw [inner_inclusionLp_inclusionLp, inclusion_laplacianTruncationCLM]
  exact re_inner_laplacianTruncationCLM_self_nonpos N _

/-- The truncated Laplacian commutes with every operator-valued Fourier multiplier. -/
theorem fourierOperatorMultiplierCLM_laplacianTruncationCLM (N : ℝ)
    (p : Lp (F →L[ℂ] G) ∞ (volume : Measure E)) (u : H^{s}(E, F)) :
    fourierOperatorMultiplierCLM s p (laplacianTruncationCLM N s u) =
      laplacianTruncationCLM N s (fourierOperatorMultiplierCLM s p u) := by
  simp only [laplacianTruncationCLM_def, neg_apply, ContinuousLinearMap.comp_apply,
    map_neg, sqrtNegLaplacianTruncationCLM_def,
    fourierOperatorMultiplierCLM_fourierMultiplierLinftyCLM]

/-- The truncated Laplacian commutes with a conjugate-linear map applied to the values. -/
theorem laplacianTruncationCLM_conjPostcomp (N : ℝ) (L : F →L⋆[ℂ] G) (u : H^{s}(E, F)) :
    laplacianTruncationCLM N s (conjPostcomp E s 2 L u) =
      conjPostcomp E s 2 L (laplacianTruncationCLM N s u) := by
  have hm := Lp.ae_eq_conj_neg_of_ae_eq (coeFn_sqrtNegLaplacianTruncationSymbolLinfty (E := E) N)
    fun ξ ↦ by rw [sqrtNegLaplacianTruncationSymbol_neg, conj_sqrtNegLaplacianTruncationSymbol]
  simp only [laplacianTruncationCLM_def, neg_apply, ContinuousLinearMap.comp_apply,
    sqrtNegLaplacianTruncationCLM_def, fourierMultiplierLinftyCLM_conjPostcomp hm, map_neg]

end BesselPotentialSpace
