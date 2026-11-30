/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert
public import Mathlib.Algebra.Star.StarProjection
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
* `P₊` is an orthogonal projection, a self-adjoint idempotent
  (`TauCeti.isStarProjection_rieszProjection`), of norm `1` (`TauCeti.norm_rieszProjection`);
* `P₊` is bounded in the `Lᵖ` norm for `1 < p < ∞`, by the Mihlin–Hörmander multiplier theorem
  (`TauCeti.exists_eLpNorm_rieszProjection_le`);
* `P₊` is not bounded in the `L¹` norm (`TauCeti.not_exists_eLpNorm_one_rieszProjection_le`):
  otherwise `H = -i (2 P₊ - 1)` would be, and it is not
  (`TauCeti.not_exists_eLpNorm_one_rieszTransform_real_le`).

## References

* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Sections 4.1 and 6.2.
* E. M. Stein, *Singular Integrals and Differentiability Properties of Functions*, Chapter II, §1
  and Chapter IV, §3.
-/

public section

noncomputable section

open scoped ENNReal NNReal FourierTransform Topology
open MeasureTheory Set Filter ContinuousLinearMap

namespace TauCeti

/-! ### The symbol -/

section Indicator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
/-- Away from `a`, the indicator of `(a, ∞)` is locally constant. -/
private theorem indicator_Ioi_eventuallyEq {a ξ : ℝ} (hξ : ξ ≠ a) (c : E) :
    (Ioi a).indicator (fun _ ↦ c) =ᶠ[𝓝 ξ] fun _ ↦ (Ioi a).indicator (fun _ ↦ c) ξ := by
  rcases hξ.lt_or_gt with hξ | hξ
  · filter_upwards [Iio_mem_nhds hξ] with x hx
    rw [indicator_of_notMem (notMem_Ioi.2 hx.le), indicator_of_notMem (notMem_Ioi.2 hξ.le)]
  · filter_upwards [Ioi_mem_nhds hξ] with x hx
    rw [indicator_of_mem hx, indicator_of_mem (mem_Ioi.2 hξ)]

/-- The indicator of `(a, ∞)` times a constant is smooth, indeed analytic, away from `a`. -/
theorem contDiffOn_indicator_Ioi {a : ℝ} (c : E) {n : WithTop ℕ∞} :
    ContDiffOn ℝ n ((Ioi a).indicator fun _ ↦ c) {a}ᶜ := fun _ hξ ↦
  (contDiffAt_const.congr_of_eventuallyEq (indicator_Ioi_eventuallyEq hξ c)).contDiffWithinAt

/-- Away from `a`, every derivative of positive order of the indicator of `(a, ∞)` times a
constant vanishes. -/
theorem iteratedFDeriv_indicator_Ioi {a : ℝ} (c : E) {k : ℕ} (hk : k ≠ 0) {ξ : ℝ} (hξ : ξ ≠ a) :
    iteratedFDeriv ℝ k ((Ioi a).indicator fun _ ↦ c) ξ = 0 := by
  rw [((indicator_Ioi_eventuallyEq hξ c).iteratedFDeriv ℝ k).eq_of_nhds,
    iteratedFDeriv_const_of_ne hk]
  rfl

/-- **Mihlin's condition for `1_{(0, ∞)}`.** The indicator of `(0, ∞)` times a constant `c`
satisfies Mihlin's condition of every order with constant `‖c‖`:
`‖D^k (c 1_{(0, ∞)}) ξ‖ ≤ ‖c‖ / |ξ| ^ k` for every `k` and every `ξ ≠ 0`. For `c = 1` this is the
symbol of the Riesz projection. -/
theorem norm_iteratedFDeriv_indicator_Ioi_le (c : E) (k : ℕ) {ξ : ℝ} (hξ : ξ ≠ 0) :
    ‖iteratedFDeriv ℝ k ((Ioi (0 : ℝ)).indicator fun _ ↦ c) ξ‖ ≤ ‖c‖ / ‖ξ‖ ^ k := by
  rcases eq_or_ne k 0 with rfl | hk
  · rw [norm_iteratedFDeriv_zero, pow_zero, div_one]
    exact norm_indicator_le_norm_self _ ξ
  · rw [iteratedFDeriv_indicator_Ioi c hk hξ, norm_zero]
    positivity

end Indicator

/-- The symbol `1_{(0, ∞)}` of the Riesz projection is essentially bounded. -/
private theorem memLp_indicator_Ioi : MemLp ((Ioi (0 : ℝ)).indicator (1 : ℝ → ℂ)) ∞ volume :=
  (memLp_top_const (1 : ℂ)).indicator measurableSet_Ioi.nullMeasurableSet

/-- The symbol `1_{(0, ∞)}` of the Riesz projection, as an element of `L^∞(ℝ)`. -/
def rieszProjectionSymbolLp : Lp ℂ ∞ (volume : Measure ℝ) :=
  memLp_indicator_Ioi.toLp _

theorem coeFn_rieszProjectionSymbolLp :
    rieszProjectionSymbolLp =ᵐ[volume] (Ioi (0 : ℝ)).indicator (1 : ℝ → ℂ) :=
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
    exact (norm_indicator_le_norm_self (1 : ℝ → ℂ) ξ).trans_eq norm_one
  -- The symbol is continuous at `ξ = 1`, where it is `1`.
  simpa using Lp.norm_le_norm_top_of_ae_eq_of_continuousAt coeFn_rieszProjectionSymbolLp
    (((contDiffOn_indicator_Ioi (1 : ℂ) (n := 0)).continuousOn.continuousAt
      (isOpen_compl_singleton.mem_nhds one_ne_zero)) : ContinuousAt ((Ioi (0 : ℝ)).indicator 1) 1)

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
  rw [rieszProjection_def]
  simpa using hC (contDiffOn_indicator_Ioi (1 : ℂ)) (A := 1)
    (fun k _ ξ hξ ↦ by simpa using norm_iteratedFDeriv_indicator_Ioi_le (1 : ℂ) k hξ)
    _ coeFn_rieszProjectionSymbolLp f

/-- **The Riesz projection is not bounded on `L¹`.** For nonzero `F` there is no constant `C` with
`‖P₊ f‖₁ ≤ C ‖f‖₁` for every `f ∈ L²(ℝ, F)`: otherwise the Hilbert transform `H = -i (2 P₊ - 1)`
would satisfy such a bound, and it does not
(`TauCeti.not_exists_eLpNorm_one_rieszTransform_real_le`). -/
theorem not_exists_eLpNorm_one_rieszProjection_le [Nontrivial F] :
    ¬ ∃ C : ℝ≥0, ∀ f : Lp F 2 (volume : Measure ℝ),
      eLpNorm (rieszProjection F f) 1 volume ≤ C * eLpNorm f 1 volume := by
  rintro ⟨C, hC⟩
  refine not_exists_eLpNorm_one_rieszTransform_real_le (F := F) one_ne_zero ⟨2 * C + 1, fun f ↦ ?_⟩
  -- `H f = -i (2 P₊ f - f)`.
  have hH : rieszTransform F (1 : ℝ) f = (-Complex.I) • ((2 : ℂ) • rieszProjection F f - f) := by
    rw [rieszProjection_eq_smul_add, smul_apply, add_apply, smul_apply, id_apply, smul_smul,
      mul_inv_cancel₀ two_ne_zero, one_smul, add_sub_cancel_left, smul_smul]
    simp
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
  calc eLpNorm ((2 : ℂ) • ⇑(rieszProjection F f) - ⇑f) 1 volume
      ≤ eLpNorm ((2 : ℂ) • ⇑(rieszProjection F f)) 1 volume + eLpNorm f 1 volume :=
        eLpNorm_sub_le le_rfl
    _ ≤ 2 * (C * eLpNorm f 1 volume) + eLpNorm f 1 volume := by
        rw [eLpNorm_const_smul, h2]
        gcongr
        exact hC f
    _ = ↑(2 * C + 1) * eLpNorm f 1 volume := by
        push_cast
        ring

end TauCeti
