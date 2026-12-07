/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert
public import Mathlib.Algebra.Star.StarProjection
public import TauCeti.Analysis.Calculus.IteratedFDeriv.Indicator
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# The Riesz projection on the real line

The **Riesz projection** `P₊ = TauCeti.rieszProjection F` is the Fourier multiplier on `L²(ℝ, F)`
with symbol `1_{(0, ∞)}`: it keeps the positive frequencies of a function and removes the negative
ones. Its symbol is discontinuous at the origin, but it is locally constant away from it
(`TauCeti.contDiffOn_indicator_Ioi`, `TauCeti.iteratedFDeriv_indicator_Ioi`), so it satisfies
Mihlin's condition of every order with constant `1`:

`‖D^k 1_{(0, ∞)} ξ‖ ≤ 1 / |ξ| ^ k` for every `k` and every `ξ ≠ 0`

(`TauCeti.norm_iteratedFDeriv_indicator_Ioi_le`). This file proves:

* `P₊ = (1 + i H) / 2`, where `H = R_1` is the Hilbert transform, with symbol `-i sign ξ`
  (`TauCeti.rieszProjection_eq_smul_add`);
* `P₊ f = f` exactly when `𝓕 f` vanishes almost everywhere on `(-∞, 0]`, and `P₊ f = 0` exactly
  when it vanishes almost everywhere on `(0, ∞)` (`TauCeti.rieszProjection_eq_self_iff`,
  `TauCeti.rieszProjection_eq_zero_iff`);
* `P₊` is an orthogonal projection, a self-adjoint idempotent
  (`TauCeti.isStarProjection_rieszProjection`), of norm `1` (`TauCeti.norm_rieszProjection`);
* `P₊` is bounded in the `Lᵖ` norm for `1 < p < ∞`, by the Mihlin–Hörmander multiplier theorem
  (`TauCeti.exists_eLpNorm_rieszProjection_le`);
* `P₊` is not bounded in the `L¹` norm (`TauCeti.not_exists_eLpNorm_one_rieszProjection_le`)
  nor in the `L^∞` norm (`TauCeti.not_exists_eLpNorm_top_rieszProjection_le`): otherwise
  `H = -i (2 P₊ - 1)` would be, and it is not
  (`TauCeti.not_exists_eLpNorm_one_rieszTransform_real_le`,
  `TauCeti.not_exists_eLpNorm_top_rieszTransform_real_le`).

## References

* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Sections 5.1 and 6.2 (Section 4.1 for
  the analogue on the circle).
* E. M. Stein, *Singular Integrals and Differentiability Properties of Functions*, Chapter II, §1
  and Chapter IV, §3.
-/

public section

noncomputable section

open scoped ENNReal NNReal FourierTransform Topology
open MeasureTheory Set Filter ContinuousLinearMap

namespace TauCeti

/-! ### The symbol -/

/-- **Mihlin's condition for `1_{(0, ∞)}`.** The indicator of `(0, ∞)` times a constant `c`
satisfies Mihlin's condition of every order with constant `‖c‖`:
`‖D^k (c 1_{(0, ∞)}) ξ‖ ≤ ‖c‖ / |ξ| ^ k` for every `k` and every `ξ ≠ 0`. For `c = 1` this is the
symbol of the Riesz projection. -/
theorem norm_iteratedFDeriv_indicator_Ioi_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : E) (k : ℕ) {ξ : ℝ} (hξ : ξ ≠ 0) :
    ‖iteratedFDeriv ℝ k ((Ioi (0 : ℝ)).indicator fun _ ↦ c) ξ‖ ≤ ‖c‖ / ‖ξ‖ ^ k := by
  rcases eq_or_ne k 0 with rfl | hk
  · rw [norm_iteratedFDeriv_zero, pow_zero, div_one]
    exact norm_indicator_le_norm_self _ ξ
  · rw [iteratedFDeriv_indicator_Ioi c hk hξ, norm_zero]
    positivity

/-- The symbol `1_{(0, ∞)}` of the Riesz projection is essentially bounded. -/
private theorem memLp_indicator_Ioi : MemLp ((Ioi (0 : ℝ)).indicator fun _ ↦ (1 : ℂ)) ∞ volume :=
  (memLp_top_const (1 : ℂ)).indicator measurableSet_Ioi.nullMeasurableSet

/-- The symbol `1_{(0, ∞)}` of the Riesz projection, as an element of `L^∞(ℝ)`. -/
def rieszProjectionSymbolLp : Lp ℂ ∞ (volume : Measure ℝ) :=
  memLp_indicator_Ioi.toLp _

theorem coeFn_rieszProjectionSymbolLp :
    rieszProjectionSymbolLp =ᵐ[volume] (Ioi (0 : ℝ)).indicator fun _ ↦ (1 : ℂ) :=
  memLp_indicator_Ioi.coeFn_toLp

/-- The symbol of the Riesz projection is real. -/
@[simp]
theorem star_rieszProjectionSymbolLp : star rieszProjectionSymbolLp = rieszProjectionSymbolLp := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_star rieszProjectionSymbolLp, coeFn_rieszProjectionSymbolLp]
    with ξ h₁ h₂
  rw [h₁, Pi.star_apply, h₂]
  by_cases hξ : ξ ∈ Ioi (0 : ℝ) <;> simp [hξ]

/-- The symbol of the Riesz projection is idempotent. -/
private theorem rieszProjectionSymbolLp_smul_self :
    (rieszProjectionSymbolLp • rieszProjectionSymbolLp : Lp ℂ ∞ (volume : Measure ℝ)) =
      rieszProjectionSymbolLp := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_lpSMul (r := ∞) rieszProjectionSymbolLp rieszProjectionSymbolLp,
    coeFn_rieszProjectionSymbolLp] with ξ h₁ h₂
  rw [h₁, Pi.smul_apply', h₂]
  by_cases hξ : ξ ∈ Ioi (0 : ℝ) <;> simp [hξ]

/-- The `L^∞` norm of the symbol of the Riesz projection is `1`. -/
@[simp]
theorem norm_rieszProjectionSymbolLp : ‖rieszProjectionSymbolLp‖ = 1 := by
  refine le_antisymm (Lp.norm_le_of_ae_bound_top zero_le_one ?_) ?_
  · filter_upwards [coeFn_rieszProjectionSymbolLp] with ξ hξ
    rw [hξ]
    exact (norm_indicator_le_norm_self (fun _ ↦ (1 : ℂ)) ξ).trans_eq norm_one
  -- The symbol is continuous at `ξ = 1`, where it is `1`.
  simpa using Lp.norm_le_norm_top_of_ae_eq_of_continuousAt coeFn_rieszProjectionSymbolLp
    ((contDiffOn_indicator_Ioi (1 : ℂ) (n := 0)).continuousOn.continuousAt
      (isOpen_compl_singleton.mem_nhds one_ne_zero))

/-! ### The Riesz projection on `L²` -/

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

variable (F) in
/-- The **Riesz projection** `P₊` on `L²(ℝ, F)`: the Fourier multiplier with symbol `1_{(0, ∞)}`,
which keeps the positive frequencies of a function. -/
def rieszProjection : Lp F 2 (volume : Measure ℝ) →L[ℂ] Lp F 2 (volume : Measure ℝ) :=
  Lp.fourierMultiplierCLM F rieszProjectionSymbolLp

theorem rieszProjection_def :
    rieszProjection F = Lp.fourierMultiplierCLM F rieszProjectionSymbolLp := (rfl)

/-- On the Fourier side, the Riesz projection multiplies by `1_{(0, ∞)}`. -/
@[simp]
theorem fourier_rieszProjection (f : Lp F 2 (volume : Measure ℝ)) :
    𝓕 (rieszProjection F f) = (rieszProjectionSymbolLp • 𝓕 f : Lp F 2 (volume : Measure ℝ)) :=
  Lp.fourier_fourierMultiplierCLM _ _

/-- On the Fourier side, the Riesz projection multiplies by `1_{(0, ∞)}`, almost everywhere. -/
theorem coeFn_fourier_rieszProjection (f : Lp F 2 (volume : Measure ℝ)) :
    𝓕 (rieszProjection F f) =ᵐ[volume]
      fun ξ ↦ (Ioi (0 : ℝ)).indicator (fun _ ↦ (1 : ℂ)) ξ •
        (𝓕 f : Lp F 2 (volume : Measure ℝ)) ξ := by
  rw [fourier_rieszProjection]
  filter_upwards [Lp.coeFn_lpSMul (r := 2) rieszProjectionSymbolLp (𝓕 f),
    coeFn_rieszProjectionSymbolLp] with ξ h₁ h₂
  rw [h₁, Pi.smul_apply', h₂]

/-- The Riesz projection fixes exactly the functions without negative frequencies: `P₊ f = f` if
and only if `𝓕 f` vanishes almost everywhere on `(-∞, 0]`. -/
theorem rieszProjection_eq_self_iff {f : Lp F 2 (volume : Measure ℝ)} :
    rieszProjection F f = f ↔
      ∀ᵐ ξ ∂volume, ξ ≤ 0 → (𝓕 f : Lp F 2 (volume : Measure ℝ)) ξ = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · filter_upwards [h ▸ coeFn_fourier_rieszProjection f] with ξ hξ hξ0
    rwa [indicator_of_notMem (notMem_Ioi.2 hξ0), zero_smul] at hξ
  · refine (FourierTransform.fourierEquiv ℂ (Lp F 2 (volume : Measure ℝ))).injective ?_
    rw [FourierTransform.fourierEquiv_apply, FourierTransform.fourierEquiv_apply]
    refine Lp.ext ?_
    filter_upwards [coeFn_fourier_rieszProjection f, h] with ξ h₁ h₂
    rw [h₁]
    rcases lt_or_ge 0 ξ with hξ | hξ
    · rw [indicator_of_mem (mem_Ioi.2 hξ), one_smul]
    · rw [indicator_of_notMem (notMem_Ioi.2 hξ), zero_smul, h₂ hξ]

/-- The Riesz projection annihilates exactly the functions without positive frequencies:
`P₊ f = 0` if and only if `𝓕 f` vanishes almost everywhere on `(0, ∞)`. -/
theorem rieszProjection_eq_zero_iff {f : Lp F 2 (volume : Measure ℝ)} :
    rieszProjection F f = 0 ↔
      ∀ᵐ ξ ∂volume, 0 < ξ → (𝓕 f : Lp F 2 (volume : Measure ℝ)) ξ = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h0 : ⇑(𝓕 (rieszProjection F f) : Lp F 2 (volume : Measure ℝ)) =ᵐ[volume] 0 := by
      rw [h, FourierTransform.fourier_zero]
      exact Lp.coeFn_zero _ _ _
    filter_upwards [coeFn_fourier_rieszProjection f, h0] with ξ h₁ h₂ hξ
    rwa [h₂, Pi.zero_apply, indicator_of_mem (mem_Ioi.2 hξ), one_smul, eq_comm] at h₁
  · refine (FourierTransform.fourierEquiv ℂ (Lp F 2 (volume : Measure ℝ))).injective ?_
    rw [map_zero, FourierTransform.fourierEquiv_apply]
    refine Lp.ext ?_
    filter_upwards [coeFn_fourier_rieszProjection f, h, Lp.coeFn_zero F 2 volume]
      with ξ h₁ h₂ h₃
    rw [h₁, h₃, Pi.zero_apply]
    rcases lt_or_ge 0 ξ with hξ | hξ
    · rw [indicator_of_mem (mem_Ioi.2 hξ), one_smul, h₂ hξ]
    · rw [indicator_of_notMem (notMem_Ioi.2 hξ), zero_smul]

/-- **The Riesz projection and the Hilbert transform.** `P₊ = (1 + i H) / 2`, where `H = R_1` is
the Hilbert transform: away from the origin, `1_{(0, ∞)} ξ = (1 + i (-i sign ξ)) / 2`. -/
theorem rieszProjection_eq_smul_add :
    rieszProjection F = (2⁻¹ : ℂ) • (ContinuousLinearMap.id ℂ (Lp F 2 (volume : Measure ℝ)) +
      Complex.I • rieszTransform F (1 : ℝ)) := by
  set c : Lp ℂ ∞ (volume : Measure ℝ) := (memLp_top_const (1 : ℂ)).toLp _
  have hc : c =ᵐ[volume] fun _ ↦ (1 : ℂ) := (memLp_top_const (1 : ℂ)).coeFn_toLp
  have hsymbol : rieszProjectionSymbolLp =
      (2⁻¹ : ℂ) • (c + Complex.I • rieszSymbolLp (1 : ℝ)) := by
    apply Lp.ext
    filter_upwards [coeFn_rieszProjectionSymbolLp,
      Lp.coeFn_smul (2⁻¹ : ℂ) (c + Complex.I • rieszSymbolLp (1 : ℝ)),
      Lp.coeFn_add c (Complex.I • rieszSymbolLp (1 : ℝ)),
      Lp.coeFn_smul Complex.I (rieszSymbolLp (1 : ℝ)), hc, coeFn_rieszSymbolLp (1 : ℝ),
      Measure.ae_ne volume 0] with ξ h₁ h₂ h₃ h₄ h₅ h₆ hξ
    simp only [h₁, h₂, Pi.smul_apply, h₃, Pi.add_apply, h₄, h₅, h₆, rieszSymbol_real, one_mul,
      smul_eq_mul]
    rcases hξ.lt_or_gt with hξ | hξ
    · simp [indicator_of_notMem (notMem_Ioi.2 hξ.le), Real.sign_of_neg hξ]
    · simp [indicator_of_mem (mem_Ioi.2 hξ), Real.sign_of_pos hξ]
      norm_num
  rw [rieszProjection_def, rieszTransform_def, hsymbol, Lp.fourierMultiplierCLM_smul,
    Lp.fourierMultiplierCLM_add, Lp.fourierMultiplierCLM_smul,
    Lp.fourierMultiplierCLM_of_ae_eq_const hc, one_smul]

/-- The Riesz projection is idempotent: `P₊ ∘ P₊ = P₊`. -/
@[simp]
theorem rieszProjection_compL_rieszProjection :
    rieszProjection F ∘L rieszProjection F = rieszProjection F := by
  rw [rieszProjection_def, Lp.fourierMultiplierCLM_compL_fourierMultiplierCLM,
    rieszProjectionSymbolLp_smul_self]

/-- The Riesz projection is idempotent: `P₊ (P₊ f) = P₊ f`. -/
@[simp]
theorem rieszProjection_rieszProjection_apply (f : Lp F 2 (volume : Measure ℝ)) :
    rieszProjection F (rieszProjection F f) = rieszProjection F f := by
  rw [← comp_apply, rieszProjection_compL_rieszProjection]

/-- The Riesz projection is self-adjoint, since its symbol is real. -/
theorem isSelfAdjoint_rieszProjection : IsSelfAdjoint (rieszProjection F) :=
  Lp.isSelfAdjoint_fourierMultiplierCLM star_rieszProjectionSymbolLp

/-- The Riesz projection is an orthogonal projection: a self-adjoint idempotent. -/
theorem isStarProjection_rieszProjection : IsStarProjection (rieszProjection F) :=
  ⟨by rw [IsIdempotentElem, mul_def, rieszProjection_compL_rieszProjection],
    isSelfAdjoint_rieszProjection⟩

/-- The Riesz projection has operator norm `1` on `L²(ℝ, F)` for nonzero `F`. -/
@[simp]
theorem norm_rieszProjection [Nontrivial F] : ‖rieszProjection F‖ = 1 := by
  rw [rieszProjection_def, Lp.norm_fourierMultiplierCLM, norm_rieszProjectionSymbolLp]

/-! ### Boundedness on `Lᵖ` -/

/-- **The Riesz projection is bounded on `Lᵖ`** for `1 < p < ∞`: there is `C` with
`‖P₊ f‖_p ≤ C ‖f‖_p` for every `f ∈ L²(ℝ, F)`. Its symbol satisfies Mihlin's condition
(`TauCeti.norm_iteratedFDeriv_indicator_Ioi_le`), so this is an instance of the Mihlin–Hörmander
multiplier theorem. -/
theorem exists_eLpNorm_rieszProjection_le {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ f : Lp F 2 (volume : Measure ℝ),
      eLpNorm (rieszProjection F f) p volume ≤ C * eLpNorm f p volume := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_fourierMultiplierCLM_le_of_norm_iteratedFDeriv_le
    (V := ℝ) (F := F) (N := 1) (by simp) hp hp_top
  refine ⟨C, fun f ↦ ?_⟩
  have h := hC (contDiffOn_indicator_Ioi (1 : ℂ)) (A := 1)
    (fun k _ ξ hξ ↦ by simpa using norm_iteratedFDeriv_indicator_Ioi_le (1 : ℂ) k hξ)
    _ coeFn_rieszProjectionSymbolLp f
  rwa [ENNReal.coe_one, mul_one, ← rieszProjection_def] at h

/-- A bound `‖P₊ f‖_p ≤ C ‖f‖_p` on the Riesz projection, `1 ≤ p`, gives the bound
`‖H f‖_p ≤ (2 C + 1) ‖f‖_p` on the Hilbert transform `H = -i (2 P₊ - 1)`. -/
private theorem eLpNorm_rieszTransform_le_of_eLpNorm_rieszProjection_le {p : ℝ≥0∞} (hp : 1 ≤ p)
    {C : ℝ≥0} (hC : ∀ f : Lp F 2 (volume : Measure ℝ),
      eLpNorm (rieszProjection F f) p volume ≤ C * eLpNorm f p volume)
    (f : Lp F 2 (volume : Measure ℝ)) :
    eLpNorm (rieszTransform F (1 : ℝ) f) p volume ≤ ↑(2 * C + 1) * eLpNorm f p volume := by
  -- `H f = -i (2 P₊ f - f)`.
  have hH : rieszTransform F (1 : ℝ) f = (-Complex.I) • ((2 : ℂ) • rieszProjection F f - f) := by
    rw [rieszProjection_eq_smul_add]
    simp [smul_smul]
  have hae : ⇑(rieszTransform F (1 : ℝ) f) =ᵐ[volume]
      (-Complex.I) • ((2 : ℂ) • ⇑(rieszProjection F f) - ⇑f) := by
    rw [hH]
    filter_upwards [Lp.coeFn_smul (-Complex.I) ((2 : ℂ) • rieszProjection F f - f),
      Lp.coeFn_sub ((2 : ℂ) • rieszProjection F f) f,
      Lp.coeFn_smul (2 : ℂ) (rieszProjection F f)] with x h₁ h₂ h₃
    simp only [h₁, Pi.smul_apply, h₂, Pi.sub_apply, h₃]
  have hI : ‖-Complex.I‖ₑ = 1 := by simp [eNorm_eq_nnNorm]
  have h2 : ‖(2 : ℂ)‖ₑ = 2 := by simp [eNorm_eq_nnNorm]
  rw [eLpNorm_congr_ae hae, eLpNorm_const_smul, hI, one_mul]
  calc eLpNorm ((2 : ℂ) • ⇑(rieszProjection F f) - ⇑f) p volume
      ≤ eLpNorm ((2 : ℂ) • ⇑(rieszProjection F f)) p volume + eLpNorm f p volume :=
        eLpNorm_sub_le hp
    _ ≤ 2 * (C * eLpNorm f p volume) + eLpNorm f p volume := by
        rw [eLpNorm_const_smul, h2]
        gcongr
        exact hC f
    _ = ↑(2 * C + 1) * eLpNorm f p volume := by
        push_cast
        ring

/-- **The Riesz projection is not bounded on `L¹`.** For nonzero `F` there is no constant `C` with
`‖P₊ f‖₁ ≤ C ‖f‖₁` for every `f ∈ L²(ℝ, F)`: otherwise the Hilbert transform `H = -i (2 P₊ - 1)`
would satisfy such a bound, and it does not
(`TauCeti.not_exists_eLpNorm_one_rieszTransform_real_le`). -/
theorem not_exists_eLpNorm_one_rieszProjection_le [Nontrivial F] :
    ¬ ∃ C : ℝ≥0, ∀ f : Lp F 2 (volume : Measure ℝ),
      eLpNorm (rieszProjection F f) 1 volume ≤ C * eLpNorm f 1 volume := fun ⟨C, hC⟩ ↦
  not_exists_eLpNorm_one_rieszTransform_real_le (F := F) one_ne_zero
    ⟨2 * C + 1, eLpNorm_rieszTransform_le_of_eLpNorm_rieszProjection_le le_rfl hC⟩

/-- **The Riesz projection is not bounded on `L^∞`.** For nonzero `F` there is no constant `C`
with `‖P₊ f‖_∞ ≤ C ‖f‖_∞` for every `f ∈ L²(ℝ, F)`: otherwise the Hilbert transform
`H = -i (2 P₊ - 1)` would satisfy such a bound, and it does not
(`TauCeti.not_exists_eLpNorm_top_rieszTransform_real_le`). -/
theorem not_exists_eLpNorm_top_rieszProjection_le [Nontrivial F] :
    ¬ ∃ C : ℝ≥0, ∀ f : Lp F 2 (volume : Measure ℝ),
      eLpNorm (rieszProjection F f) ∞ volume ≤ C * eLpNorm f ∞ volume := fun ⟨C, hC⟩ ↦
  not_exists_eLpNorm_top_rieszTransform_real_le (F := F) one_ne_zero
    ⟨2 * C + 1, eLpNorm_rieszTransform_le_of_eLpNorm_rieszProjection_le le_top hC⟩

end TauCeti
