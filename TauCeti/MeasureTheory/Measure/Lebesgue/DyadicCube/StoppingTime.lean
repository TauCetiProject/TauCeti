/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube.Carleson
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.InnerProductSpace.Cone
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Dyadic stopping-time decomposition and cone bounds

In the Auscher–Hofmann–Lacey–McIntosh–Tchamitchian local `T(b)` proof of Kato's square root
conjecture, each dyadic cube `Q` and vector `w` with `‖w‖ ≤ 1` in a real or complex Hilbert
space `E` (`[RCLike 𝕜] [InnerProductSpace 𝕜 E] [CompleteSpace E]`) carry a test function
`F ∈ L²(Q, E)` whose
average on `Q` satisfies `Re ⟪w, ⨍_Q F⟫ ≥ β > 3/4` and whose `L²` average on `Q` is bounded
by `M`. Stopping on the maximal dyadic subcubes `Q' ⊆ Q` where either
`Re ⟪w, ⨍_{Q'} F⟫ ≤ 3/4` or `⨍_{Q'} ‖F‖ ≥ (4 η)⁻¹` leaves a good set `Q \ ⋃ Q'` of measure
at least `η |Q|` with `η ∈ (0, 1)` depending only on `M` and `β`. On the corresponding
sawtooth `R_Q \ ⋃ R_{Q'}`, every vector `γ ∈ E` in the `η`-cone around `w` satisfies
`‖γ‖ ≤ 2 ‖⟪γ, S_t F(x)⟫‖`, where `S_t F(x)` is the dyadic averaging operator at scale `t`.

## Main declarations

* `TauCeti.dyadicScale`: the integer scale `⌈log₂ t⌉` with `2^{j - 1} < t ≤ 2^j`.
* `TauCeti.dyadicAverage`: the dyadic averaging operator `S_t F(x) = ⨍_{Q_t(x)} F`, with
  characteristic lemmas for constants, zero, addition, and scalar multiplication.
* `TauCeti.stoppingTimeDensity`: the explicit density parameter `η ∈ (0, 1)` depending only on
  the `L²` average bound `M` and the lower bound `β > 3/4`.
* `TauCeti.exists_stoppingCubes_sawtooth`: the stopping-time / sawtooth decomposition theorem on
  dyadic cubes for real or complex inner product spaces.

## References

* P. Auscher, S. Hofmann, M. Lacey, A. McIntosh and Ph. Tchamitchian, *The solution of the Kato
  square root problem for second order elliptic operators on `ℝⁿ`*, Ann. of Math. (2) 156 (2002),
  633–654.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {ι : Type*}

/-! ### Dyadic scale and dyadic averaging operator -/

/-- The dyadic scale `⌈log₂ t⌉` of a height `t : ℝ`, satisfying
`2^{dyadicScale t - 1} < t ≤ 2^{dyadicScale t}` for `t > 0`. -/
noncomputable def dyadicScale (t : ℝ) : ℤ := ⌈Real.logb 2 t⌉

/-- Definitional unfolding of `dyadicScale`. -/
theorem dyadicScale_def (t : ℝ) : dyadicScale t = ⌈Real.logb 2 t⌉ := (rfl)

/-- For `t ≥ 0`, `dyadicScale t` coincides with Mathlib's base-2 ceiling logarithm
`Int.clog 2 t`. -/
theorem dyadicScale_eq_clog {t : ℝ} (ht : 0 ≤ t) : dyadicScale t = Int.clog 2 t := by
  simpa only [dyadicScale_def, Nat.cast_ofNat] using Real.ceil_logb_natCast (b := 2) ht

/-- Every real `t` satisfies `t ≤ 2^{dyadicScale t}`. -/
theorem le_zpow_dyadicScale (t : ℝ) : t ≤ (2 : ℝ) ^ dyadicScale t := by
  by_cases ht : 0 ≤ t
  · rw [dyadicScale_eq_clog ht]
    exact_mod_cast Int.self_le_zpow_clog (by decide : 1 < 2) t
  · exact (le_of_not_ge ht).trans (zpow_nonneg zero_le_two _)

/-- For `t > 0`, `2^{dyadicScale t - 1} < t`. -/
theorem zpow_dyadicScale_sub_one_lt {t : ℝ} (ht : 0 < t) :
    (2 : ℝ) ^ (dyadicScale t - 1) < t := by
  rw [dyadicScale_eq_clog ht.le]
  exact_mod_cast Int.zpow_pred_clog_lt_self (by decide : 1 < 2) ht

/-- If `0 < t ≤ 2^k`, then `dyadicScale t ≤ k`. -/
theorem dyadicScale_le_of_le_zpow {t : ℝ} {k : ℤ} (ht : 0 < t) (htk : t ≤ (2 : ℝ) ^ k) :
    dyadicScale t ≤ k := by
  rw [dyadicScale_eq_clog ht.le]
  exact (Int.le_zpow_iff_clog_le (by decide : 1 < 2) ht).1 (by exact_mod_cast htk)

/-- For `t > 0`, the point `(x, t)` lies in the Carleson box of the dyadic cube at scale
`dyadicScale t` containing `x`. -/
theorem mem_dyadicCarlesonBox_dyadicScale (x : ι → ℝ) {t : ℝ} (ht : 0 < t) :
    (x, t) ∈ dyadicCarlesonBox (dyadicScale t) (dyadicIndex (dyadicScale t) x) :=
  mem_dyadicCarlesonBox.2 ⟨mem_dyadicCube_dyadicIndex _ x, ht, le_zpow_dyadicScale t⟩

/-- The **dyadic averaging operator** `S_t F(x) = ⨍_{Q_t(x)} F`, averaging `F` over the unique
dyadic cube of side length `2^{⌈log₂ t⌉}` containing `x`. -/
noncomputable def dyadicAverage [Fintype ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : (ι → ℝ) → E) (x : ι → ℝ) (t : ℝ) : E :=
  ⨍ y in dyadicCube (dyadicScale t) (dyadicIndex (dyadicScale t) x), F y ∂volume

/-- Definitional unfolding of `dyadicAverage`. -/
theorem dyadicAverage_def [Fintype ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : (ι → ℝ) → E) (x : ι → ℝ) (t : ℝ) :
    dyadicAverage F x t =
      ⨍ y in dyadicCube (dyadicScale t) (dyadicIndex (dyadicScale t) x), F y ∂volume := (rfl)

/-- The dyadic average of a constant function is that constant. -/
@[simp]
theorem dyadicAverage_const [Fintype ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (c : E) (x : ι → ℝ) (t : ℝ) :
    dyadicAverage (fun _ => c) x t = c :=
  setAverage_const (volume_dyadicCube_pos _ _).ne' (volume_dyadicCube_ne_top _ _) c

/-- The dyadic average of the zero function is zero. -/
@[simp]
theorem dyadicAverage_zero [Fintype ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : ι → ℝ) (t : ℝ) :
    dyadicAverage (0 : (ι → ℝ) → E) x t = 0 := by
  simp [dyadicAverage_def]

/-- Additivity of the dyadic averaging operator for locally integrable functions. -/
theorem dyadicAverage_add [Fintype ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F G : (ι → ℝ) → E} {x : ι → ℝ} {t : ℝ}
    (hF : IntegrableOn F (dyadicCube (dyadicScale t) (dyadicIndex (dyadicScale t) x)) volume)
    (hG : IntegrableOn G (dyadicCube (dyadicScale t) (dyadicIndex (dyadicScale t) x)) volume) :
    dyadicAverage (F + G) x t = dyadicAverage F x t + dyadicAverage G x t :=
  average_add hF hG

/-- Scalar homogeneity of the dyadic averaging operator. -/
@[simp]
theorem dyadicAverage_smul [Fintype ι] {𝕜 E : Type*} [NormedDivisionRing 𝕜]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Module 𝕜 E] [NormSMulClass 𝕜 E]
    [SMulCommClass ℝ 𝕜 E] (c : 𝕜) (F : (ι → ℝ) → E) (x : ι → ℝ) (t : ℝ) :
    dyadicAverage (c • F) x t = c • dyadicAverage F x t := by
  simp only [dyadicAverage_def, setAverage_eq, Pi.smul_apply, integral_smul, smul_comm]

/-- The norm of the dyadic average is at most the dyadic average of the norm. -/
theorem norm_dyadicAverage_le [Fintype ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : (ι → ℝ) → E) (x : ι → ℝ) (t : ℝ) :
    ‖dyadicAverage F x t‖ ≤
      ⨍ y in dyadicCube (dyadicScale t) (dyadicIndex (dyadicScale t) x), ‖F y‖ ∂volume := by
  rw [dyadicAverage_def, setAverage_eq, setAverage_eq, norm_smul, Measure.real_def,
    Real.norm_of_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg), smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _)
    (inv_nonneg.2 ENNReal.toReal_nonneg)

/-! ### Stopping-time density and sawtooth decomposition -/

/-- The explicit density parameter `η ∈ (0, 1)` for the stopping-time decomposition, depending
only on the `L²` average bound `M > 0` and the lower bound `β > 3/4` on `Re ⟪w, ⨍_Q F⟫`. -/
noncomputable def stoppingTimeDensity (M β : ℝ) : ℝ :=
  min (1 / 2) ((β - 3 / 4) ^ 2 / (2 * M * (1 + 4 * √M)))

/-- Definitional unfolding of `stoppingTimeDensity`. -/
theorem stoppingTimeDensity_def (M β : ℝ) :
    stoppingTimeDensity M β = min (1 / 2) ((β - 3 / 4) ^ 2 / (2 * M * (1 + 4 * √M))) := (rfl)

/-- `stoppingTimeDensity M β` is strictly positive whenever `M > 0` and `β > 3/4`. -/
theorem stoppingTimeDensity_pos {M β : ℝ} (hM : 0 < M) (hβ : (3 : ℝ) / 4 < β) :
    0 < stoppingTimeDensity M β := by
  refine lt_min (by norm_num) ?_
  have hnum : 0 < (β - 3 / 4) ^ 2 := sq_pos_of_pos (sub_pos.2 hβ)
  have hden : 0 < 2 * M * (1 + 4 * √M) := by positivity
  exact div_pos hnum hden

/-- `stoppingTimeDensity M β` is strictly less than `1`. -/
theorem stoppingTimeDensity_lt_one (M β : ℝ) : stoppingTimeDensity M β < 1 :=
  (min_le_left _ _).trans_lt (by norm_num)

section Fintype

variable [Fintype ι]

/-- Average `L¹` bound `⨍_Q ‖F‖ ≤ √M` from `∫_Q ‖F‖² ≤ M |Q|`. -/
private theorem setAverage_norm_le_sqrt_of_setIntegral_sq_le {E : Type*} [NormedAddCommGroup E]
    {k : ℤ} {m : ι → ℤ} {F : (ι → ℝ) → E} {M : ℝ}
    (hF : MemLp F 2 (volume.restrict (dyadicCube k m)))
    (hL2 : ∫ x in dyadicCube k m, ‖F x‖ ^ 2 ∂volume ≤ M * volume.real (dyadicCube k m)) :
    ⨍ x in dyadicCube k m, ‖F x‖ ∂volume ≤ √M := by
  have hQ_pos : 0 < volume.real (dyadicCube k m) :=
    ENNReal.toReal_pos (volume_dyadicCube_pos k m).ne' (volume_dyadicCube_ne_top k m)
  have hF2 : IntegrableOn (fun x => ‖F x‖ ^ 2) (dyadicCube k m) volume := by
    simpa only [IntegrableOn, ENNReal.toReal_ofNat, Real.rpow_two] using
      hF.integrable_norm_rpow (by norm_num) (by norm_num)
  have havg_sq : (⨍ x in dyadicCube k m, ‖F x‖ ∂volume) ^ 2 ≤ M := by
    calc
      (⨍ x in dyadicCube k m, ‖F x‖ ∂volume) ^ 2
          ≤ ⨍ x in dyadicCube k m, ‖F x‖ ^ 2 ∂volume :=
        sq_setAverage_norm_le_setAverage_norm_sq hF2
      _ ≤ M := by
        rw [setAverage_eq, smul_eq_mul, inv_mul_eq_div, div_le_iff₀ hQ_pos]
        exact hL2
  exact Real.le_sqrt_of_sq_le havg_sq

/-- Positivity of the `L²` average bound `M` follows from `Re ⟪w, ⨍_Q F⟫ ≥ β > 3/4` and
`‖w‖ ≤ 1`. -/
private theorem pos_of_setAverage_ge_of_setIntegral_sq_le {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [InnerProductSpace 𝕜 E]
    {k : ℤ} {m : ι → ℤ} {w : E} {F : (ι → ℝ) → E} {M β : ℝ} (hw : ‖w‖ ≤ 1)
    (hF : MemLp F 2 (volume.restrict (dyadicCube k m)))
    (hL2 : ∫ x in dyadicCube k m, ‖F x‖ ^ 2 ∂volume ≤ M * volume.real (dyadicCube k m))
    (hβ : (3 : ℝ) / 4 < β) (havg : β ≤ RCLike.re (inner 𝕜 w (⨍ x in dyadicCube k m, F x ∂volume))) :
    0 < M := by
  have hQ_pos : 0 < volume.real (dyadicCube k m) :=
    ENNReal.toReal_pos (volume_dyadicCube_pos k m).ne' (volume_dyadicCube_ne_top k m)
  have h1 : RCLike.re (inner 𝕜 w (⨍ x in dyadicCube k m, F x ∂volume)) ≤
      ‖⨍ x in dyadicCube k m, F x ∂volume‖ :=
    ((RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)).trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hw (norm_nonneg _))
  have h2 : ‖⨍ x in dyadicCube k m, F x ∂volume‖ ≤ ⨍ x in dyadicCube k m, ‖F x‖ ∂volume := by
    rw [setAverage_eq, setAverage_eq, norm_smul, Measure.real_def,
      Real.norm_of_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg), smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _)
      (inv_nonneg.2 ENNReal.toReal_nonneg)
  have hF2 : IntegrableOn (fun x => ‖F x‖ ^ 2) (dyadicCube k m) volume := by
    simpa only [IntegrableOn, ENNReal.toReal_ofNat, Real.rpow_two] using
      hF.integrable_norm_rpow (by norm_num) (by norm_num)
  have hpos : 0 < (⨍ x in dyadicCube k m, ‖F x‖ ∂volume) ^ 2 := sq_pos_of_pos (by linarith)
  have hle : (⨍ x in dyadicCube k m, ‖F x‖ ∂volume) ^ 2 ≤ M := by
    refine (sq_setAverage_norm_le_setAverage_norm_sq hF2).trans ?_
    rw [setAverage_eq, smul_eq_mul, inv_mul_eq_div, div_le_iff₀ hQ_pos]
    exact hL2
  exact hpos.trans_le hle

/-- Total measure of the stopping cubes where `⨍ ‖F‖ ≥ (4 η)⁻¹`. -/
private theorem stoppingCubes_largeNorm_measure {E : Type*} [NormedAddCommGroup E]
    {k : ℤ} {m : ι → ℤ} {F : (ι → ℝ) → E} {M η : ℝ} (hη : 0 < η)
    (hF : MemLp F 2 (volume.restrict (dyadicCube k m)))
    (hL2 : ∫ x in dyadicCube k m, ‖F x‖ ^ 2 ∂volume ≤ M * volume.real (dyadicCube k m))
    {T₁ : Set (ℤ × (ι → ℤ))}
    (hsub : ∀ p ∈ T₁, dyadicCube p.1 p.2 ⊆ dyadicCube k m)
    (hdisj : T₁.PairwiseDisjoint (fun p => dyadicCube p.1 p.2))
    (hnorm : ∀ p ∈ T₁, (4 * η)⁻¹ ≤ ⨍ x in dyadicCube p.1 p.2, ‖F x‖ ∂volume) :
    volume.real (⋃ p ∈ T₁, dyadicCube p.1 p.2) ≤ 4 * η * √M * volume.real (dyadicCube k m) := by
  set Q := dyadicCube k m
  set U₁ := ⋃ p ∈ T₁, dyadicCube p.1 p.2
  have hQ_pos : 0 < volume.real Q :=
    ENNReal.toReal_pos (volume_dyadicCube_pos k m).ne' (volume_dyadicCube_ne_top k m)
  have hQ_ne_top : volume Q ≠ ∞ := volume_dyadicCube_ne_top k m
  have : IsFiniteMeasure (volume.restrict Q) := ⟨by simp [hQ_ne_top.lt_top]⟩
  have hF_int : IntegrableOn F Q volume := hF.integrable one_le_two
  have hU₁_sub : U₁ ⊆ Q := iUnion₂_subset hsub
  have hU₁_eq : U₁ = ⋃ p : T₁, dyadicCube p.val.1 p.val.2 := biUnion_eq_iUnion _ _
  -- Sum `(4 η)⁻¹ |Q'| ≤ ∫_{Q'} ‖F‖` over the disjoint stopping cubes `Q' ∈ T₁`.
  have hhasSum : HasSum (fun p : T₁ => ∫ x in dyadicCube p.val.1 p.val.2, ‖F x‖ ∂volume)
      (∫ x in U₁, ‖F x‖ ∂volume) := by
    rw [hU₁_eq]
    exact hasSum_integral_iUnion (f := fun x => ‖F x‖) (μ := volume)
      (fun p : T₁ => measurableSet_dyadicCube p.val.1 p.val.2)
      (fun p q hpq => hdisj p.prop q.prop (Subtype.coe_ne_coe.2 hpq))
      (hU₁_eq ▸ IntegrableOn.mono_set hF_int.norm hU₁_sub)
  have hterm : ∀ p : T₁, (4 * η)⁻¹ * volume.real (dyadicCube p.val.1 p.val.2) ≤
      ∫ x in dyadicCube p.val.1 p.val.2, ‖F x‖ ∂volume := fun p => by
    have hp := hnorm p.val p.prop
    rw [setAverage_eq, smul_eq_mul, inv_mul_eq_div] at hp
    exact (le_div_iff₀ (ENNReal.toReal_pos (volume_dyadicCube_pos _ _).ne'
      (volume_dyadicCube_ne_top _ _))).1 hp
  have hsumm_lhs : Summable fun p : T₁ => (4 * η)⁻¹ * volume.real (dyadicCube p.val.1 p.val.2) := by
    refine Summable.mul_left _ (ENNReal.summable_toReal ?_)
    rw [← measure_biUnion (Set.to_countable T₁) hdisj (fun p _ => measurableSet_dyadicCube p.1 p.2)]
    exact ne_top_of_le_ne_top hQ_ne_top (measure_mono hU₁_sub)
  have h1 : (4 * η)⁻¹ * volume.real U₁ ≤ ∫ x in U₁, ‖F x‖ ∂volume := by
    rw [← tsum_volume_real_dyadicCube hdisj, ← tsum_mul_left, ← hhasSum.tsum_eq]
    exact Summable.tsum_le_tsum hterm hsumm_lhs hhasSum.summable
  -- Bound `∫_{U₁} ‖F‖ ≤ ∫_Q ‖F‖ ≤ √M |Q|` using the average bound `⨍_Q ‖F‖ ≤ √M`.
  have havg_le : ⨍ x in Q, ‖F x‖ ∂volume ≤ √M :=
    setAverage_norm_le_sqrt_of_setIntegral_sq_le hF hL2
  rw [setAverage_eq, smul_eq_mul, inv_mul_eq_div, div_le_iff₀ hQ_pos] at havg_le
  have h2 : ∫ x in U₁, ‖F x‖ ∂volume ≤ √M * volume.real Q :=
    (setIntegral_mono_set hF_int.norm (ae_of_all _ fun x => norm_nonneg (F x))
      (ae_of_all _ fun _ hx => hU₁_sub hx)).trans havg_le
  rw [← mul_le_mul_iff_right₀ (by positivity : 0 < 4 * η)] at h1
  have hmul : 4 * η * ((4 * η)⁻¹ * volume.real U₁) = volume.real U₁ := by field_simp
  nlinarith

/-- Integral bound on the stopping cubes where `Re ⟪w, ⨍ F⟫ ≤ 3/4`. -/
private theorem stoppingCubes_smallRe_integral {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [InnerProductSpace 𝕜 E] [IsScalarTower ℝ 𝕜 E] [CompleteSpace E]
    {k : ℤ} {m : ι → ℤ} {w : E} {F : (ι → ℝ) → E}
    (hF_int : IntegrableOn F (dyadicCube k m) volume) {T₂ : Set (ℤ × (ι → ℤ))}
    (hsub : ∀ p ∈ T₂, dyadicCube p.1 p.2 ⊆ dyadicCube k m)
    (hdisj : T₂.PairwiseDisjoint (fun p => dyadicCube p.1 p.2))
    (hre : ∀ p ∈ T₂, RCLike.re (inner 𝕜 w (⨍ x in dyadicCube p.1 p.2, F x ∂volume)) ≤ 3 / 4) :
    ∫ x in ⋃ p ∈ T₂, dyadicCube p.1 p.2, RCLike.re (inner 𝕜 w (F x)) ∂volume ≤
      3 / 4 * volume.real (dyadicCube k m) := by
  set Q := dyadicCube k m
  set U₂ := ⋃ p ∈ T₂, dyadicCube p.1 p.2
  let L : E →L[ℝ] ℝ := RCLike.reCLM.comp ((innerSL 𝕜 w).restrictScalars ℝ)
  have hU₂_sub : U₂ ⊆ Q := iUnion₂_subset hsub
  have hQ_ne_top : volume Q ≠ ∞ := volume_dyadicCube_ne_top k m
  have hLF_int : IntegrableOn (fun x => RCLike.re (inner 𝕜 w (F x))) Q volume :=
    L.integrable_comp hF_int
  have hU₂_eq : U₂ = ⋃ p : T₂, dyadicCube p.val.1 p.val.2 := biUnion_eq_iUnion _ _
  -- Sum `∫_{Q'} Re ⟪w, F⟫ ≤ (3/4) |Q'|` over the disjoint stopping cubes `Q' ∈ T₂`.
  have hhasSum :
      HasSum (fun p : T₂ => ∫ x in dyadicCube p.val.1 p.val.2, RCLike.re (inner 𝕜 w (F x)) ∂volume)
        (∫ x in U₂, RCLike.re (inner 𝕜 w (F x)) ∂volume) := by
    rw [hU₂_eq]
    exact hasSum_integral_iUnion (f := fun x => RCLike.re (inner 𝕜 w (F x))) (μ := volume)
      (fun p : T₂ => measurableSet_dyadicCube p.val.1 p.val.2)
      (fun p q hpq => hdisj p.prop q.prop (Subtype.coe_ne_coe.2 hpq))
      (hU₂_eq ▸ hLF_int.mono_set hU₂_sub)
  have hterm : ∀ p : T₂,
      ∫ x in dyadicCube p.val.1 p.val.2, RCLike.re (inner 𝕜 w (F x)) ∂volume ≤
        3 / 4 * volume.real (dyadicCube p.val.1 p.val.2) := fun p => by
    have hre_le := hre p.val p.prop
    have hcomm : RCLike.re (inner 𝕜 w (⨍ x in dyadicCube p.val.1 p.val.2, F x ∂volume)) =
        ⨍ x in dyadicCube p.val.1 p.val.2, RCLike.re (inner 𝕜 w (F x)) ∂volume := by
      rw [setAverage_eq, setAverage_eq]
      exact (L.map_smul _ _).trans (congrArg ((volume.real (dyadicCube p.val.1 p.val.2))⁻¹ • ·)
        (L.integral_comp_comm (hF_int.mono_set (hsub p.val p.prop))).symm)
    rw [hcomm, setAverage_eq, smul_eq_mul, inv_mul_eq_div] at hre_le
    exact (div_le_iff₀ (ENNReal.toReal_pos (volume_dyadicCube_pos _ _).ne'
      (volume_dyadicCube_ne_top _ _))).1 hre_le
  have hsumm_rhs : Summable fun p : T₂ => 3 / 4 * volume.real (dyadicCube p.val.1 p.val.2) := by
    refine Summable.mul_left _ (ENNReal.summable_toReal ?_)
    rw [← measure_biUnion (Set.to_countable T₂) hdisj (fun p _ => measurableSet_dyadicCube p.1 p.2)]
    exact ne_top_of_le_ne_top hQ_ne_top (measure_mono hU₂_sub)
  have hle : ∫ x in U₂, RCLike.re (inner 𝕜 w (F x)) ∂volume ≤ 3 / 4 * volume.real U₂ := by
    rw [← hhasSum.tsum_eq, ← tsum_volume_real_dyadicCube hdisj, ← tsum_mul_left]
    exact Summable.tsum_le_tsum hterm hhasSum.summable hsumm_rhs
  have hU₂_le : volume.real U₂ ≤ volume.real Q :=
    ENNReal.toReal_mono hQ_ne_top (measure_mono hU₂_sub)
  linarith

omit [Fintype ι] in
/-- Partition of `Q` into the good set `E = Q \ ⋃ T'`, the large-norm union `U₁`, and the
small-real-part union `U₂`, together with their pairwise disjointness. -/
private theorem stoppingCubes_partition {k : ℤ} {m : ι → ℤ} {T' T₁ : Set (ℤ × (ι → ℤ))}
    (hT₁ : T₁ ⊆ T') (hsub : ∀ p ∈ T', dyadicCube p.1 p.2 ⊆ dyadicCube k m)
    (hdisj : T'.PairwiseDisjoint (fun p => dyadicCube p.1 p.2)) :
    let E := dyadicCube k m \ (⋃ p ∈ T', dyadicCube p.1 p.2)
    let U₁ := ⋃ p ∈ T₁, dyadicCube p.1 p.2
    let U₂ := ⋃ p ∈ T' \ T₁, dyadicCube p.1 p.2
    dyadicCube k m = (E ∪ U₁) ∪ U₂ ∧ Disjoint (E ∪ U₁) U₂ ∧ Disjoint E U₁ := by
  intro E U₁ U₂
  refine ⟨?_, ?_, ?_⟩
  · ext x
    simp only [E, U₁, U₂, mem_union, mem_sdiff, mem_iUnion, exists_prop]
    constructor
    · intro hx
      by_cases hU : ∃ p ∈ T', x ∈ dyadicCube p.1 p.2
      · obtain ⟨p, hpT, hpx⟩ := hU
        by_cases hp₁ : p ∈ T₁
        · exact Or.inl (Or.inr ⟨p, hp₁, hpx⟩)
        · exact Or.inr ⟨p, ⟨hpT, hp₁⟩, hpx⟩
      · exact Or.inl (Or.inl ⟨hx, hU⟩)
    · rintro ((⟨hx, _⟩ | ⟨p, hp₁, hpx⟩) | ⟨p, hp₂, hpx⟩)
      · exact hx
      · exact hsub p (hT₁ hp₁) hpx
      · exact hsub p hp₂.1 hpx
  · refine disjoint_union_left.2 ⟨disjoint_left.2 fun x hxE hxU₂ => hxE.2 ?_,
      disjoint_left.2 fun x hxU₁ hxU₂ => ?_⟩
    · obtain ⟨p, hp₂, hpx⟩ := mem_iUnion₂.1 hxU₂
      exact mem_iUnion₂.2 ⟨p, hp₂.1, hpx⟩
    · obtain ⟨p₁, hp₁, hpx₁⟩ := mem_iUnion₂.1 hxU₁
      obtain ⟨p₂, hp₂, hpx₂⟩ := mem_iUnion₂.1 hxU₂
      exact disjoint_left.1 (hdisj (hT₁ hp₁) hp₂.1 fun h => hp₂.2 (h ▸ hp₁)) hpx₁ hpx₂
  · refine disjoint_left.2 fun x hxE hxU₁ => hxE.2 ?_
    obtain ⟨p, hp₁, hpx⟩ := mem_iUnion₂.1 hxU₁
    exact mem_iUnion₂.2 ⟨p, hT₁ hp₁, hpx⟩

/-- Pure algebraic step for the stopping-time good-set lower bound: given `|U₁| ≤ 4 η √M |Q|`
and `(β - 3/4) |Q| ≤ √(|E| + |U₁|) √(M |Q|)`, we obtain `η |Q| ≤ |E|`. -/
private theorem stoppingCubes_good_set_algebra {M β vQ vE vU₁ : ℝ}
    (hM : 0 < M) (hβ : (3 : ℝ) / 4 < β) (hvQ : 0 < vQ) (hvE : 0 ≤ vE) (hvU₁ : 0 ≤ vU₁)
    (hU₁ : vU₁ ≤ 4 * stoppingTimeDensity M β * √M * vQ)
    (hcs : (β - 3 / 4) * vQ ≤ √(vE + vU₁) * √(M * vQ)) :
    stoppingTimeDensity M β * vQ ≤ vE := by
  set η := stoppingTimeDensity M β
  have hsq := pow_le_pow_left₀ (by nlinarith) hcs 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (mul_nonneg hM.le hvQ.le)] at hsq
  have hsq_le : (β - 3 / 4) ^ 2 / M * vQ ≤ vE + vU₁ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hM]
    nlinarith
  have hη_alg : η * (1 + 4 * √M) ≤ (β - 3 / 4) ^ 2 / M := by
    have hpos : 0 < 1 + 4 * √M := by positivity
    calc
      η * (1 + 4 * √M) ≤ (β - 3 / 4) ^ 2 / (2 * M * (1 + 4 * √M)) * (1 + 4 * √M) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hpos.le
      _ = (β - 3 / 4) ^ 2 / (2 * M) := by field_simp
      _ ≤ (β - 3 / 4) ^ 2 / M := div_le_div_of_nonneg_left (sq_nonneg _) hM (by linarith)
  nlinarith

/-- Lower bound `(β - 3/4) |Q| ≤ √|E ∪ U₁| √(M |Q|)` from splitting `∫_Q Re ⟪w, F⟫` across
`(E ∪ U₁) ∪ U₂`. -/
private theorem stoppingCubes_integral_cs {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [InnerProductSpace 𝕜 E] [IsScalarTower ℝ 𝕜 E] [CompleteSpace E]
    {k : ℤ} {m : ι → ℤ} {w : E} {F : (ι → ℝ) → E} {M β : ℝ} (hw : ‖w‖ ≤ 1)
    (hF : MemLp F 2 (volume.restrict (dyadicCube k m)))
    (hL2 : ∫ x in dyadicCube k m, ‖F x‖ ^ 2 ∂volume ≤ M * volume.real (dyadicCube k m))
    (havg : β ≤ RCLike.re (inner 𝕜 w (⨍ x in dyadicCube k m, F x ∂volume)))
    {A B : Set (ι → ℝ)} (hA_meas : MeasurableSet A) (hB_meas : MeasurableSet B)
    (hpart : dyadicCube k m = A ∪ B) (hdisj : Disjoint A B)
    (hB_int : ∫ x in B, RCLike.re (inner 𝕜 w (F x)) ∂volume ≤
      3 / 4 * volume.real (dyadicCube k m)) :
    (β - 3 / 4) * volume.real (dyadicCube k m) ≤
      √(volume.real A) * √(M * volume.real (dyadicCube k m)) := by
  set Q := dyadicCube k m
  have hQ_pos : 0 < volume.real Q :=
    ENNReal.toReal_pos (volume_dyadicCube_pos k m).ne' (volume_dyadicCube_ne_top k m)
  have hQ_ne_top : volume Q ≠ ∞ := volume_dyadicCube_ne_top k m
  have : IsFiniteMeasure (volume.restrict Q) := ⟨by simp [hQ_ne_top.lt_top]⟩
  have hF_int : IntegrableOn F Q volume := hF.integrable one_le_two
  have hF2_int : IntegrableOn (fun x => ‖F x‖ ^ 2) Q volume := by
    simpa only [IntegrableOn, ENNReal.toReal_ofNat, Real.rpow_two] using
      hF.integrable_norm_rpow (by norm_num) (by norm_num)
  let L : E →L[ℝ] ℝ := RCLike.reCLM.comp ((innerSL 𝕜 w).restrictScalars ℝ)
  have hLF_int : IntegrableOn (fun x => RCLike.re (inner 𝕜 w (F x))) Q volume :=
    L.integrable_comp hF_int
  have hA_sub : A ⊆ Q := by rw [hpart]; exact subset_union_left
  have hB_sub : B ⊆ Q := by rw [hpart]; exact subset_union_right
  have hA_int :
      ∫ x in A, RCLike.re (inner 𝕜 w (F x)) ∂volume ≤ √(volume.real A) * √(M * volume.real Q) := by
    have hL_le : ∀ x, RCLike.re (inner 𝕜 w (F x)) ≤ ‖F x‖ := fun x =>
      ((RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)).trans
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hw (norm_nonneg (F x)))
    refine (setIntegral_mono_on (hLF_int.mono_set hA_sub)
      (IntegrableOn.mono_set hF_int.norm hA_sub) hA_meas fun x _ => hL_le x).trans ?_
    have hA_ne_top : volume A ≠ ∞ := ne_top_of_le_ne_top hQ_ne_top (measure_mono hA_sub)
    exact (setIntegral_norm_le_sqrt_mul_sqrt hA_ne_top hA_sub hF2_int).trans (by gcongr)
  have hQ_int_ge : β * volume.real Q ≤ ∫ x in Q, RCLike.re (inner 𝕜 w (F x)) ∂volume := by
    have hcomm : RCLike.re (inner 𝕜 w (⨍ x in Q, F x ∂volume)) =
        ⨍ x in Q, RCLike.re (inner 𝕜 w (F x)) ∂volume := by
      rw [setAverage_eq, setAverage_eq]
      exact (L.map_smul _ _).trans
        (congrArg ((volume.real Q)⁻¹ • ·) (L.integral_comp_comm hF_int).symm)
    rw [hcomm, setAverage_eq, smul_eq_mul, inv_mul_eq_div] at havg
    exact (le_div_iff₀ hQ_pos).1 havg
  have hQ_split : ∫ x in Q, RCLike.re (inner 𝕜 w (F x)) ∂volume =
      ∫ x in A, RCLike.re (inner 𝕜 w (F x)) ∂volume +
        ∫ x in B, RCLike.re (inner 𝕜 w (F x)) ∂volume := by
    conv_lhs => rw [hpart]
    exact setIntegral_union hdisj hB_meas (hLF_int.mono_set hA_sub) (hLF_int.mono_set hB_sub)
  linarith

/-- Measure lower bound on the complement of the maximal stopping cubes in `Q`. -/
private theorem stoppingCubes_good_set_measure {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [InnerProductSpace 𝕜 E] [IsScalarTower ℝ 𝕜 E] [CompleteSpace E]
    {k : ℤ} {m : ι → ℤ} {w : E} {F : (ι → ℝ) → E} {M β : ℝ} (hw : ‖w‖ ≤ 1)
    (hF : MemLp F 2 (volume.restrict (dyadicCube k m)))
    (hL2 : ∫ x in dyadicCube k m, ‖F x‖ ^ 2 ∂volume ≤ M * volume.real (dyadicCube k m))
    (hβ : (3 : ℝ) / 4 < β)
    (havg : β ≤ RCLike.re (inner 𝕜 w (⨍ x in dyadicCube k m, F x ∂volume)))
    {T' : Set (ℤ × (ι → ℤ))}
    (hsub : ∀ p ∈ T', dyadicCube p.1 p.2 ⊆ dyadicCube k m)
    (hdisj : T'.PairwiseDisjoint (fun p => dyadicCube p.1 p.2))
    (hstop : ∀ p ∈ T',
      RCLike.re (inner 𝕜 w (⨍ x in dyadicCube p.1 p.2, F x ∂volume)) ≤ 3 / 4 ∨
      (4 * stoppingTimeDensity M β)⁻¹ ≤ ⨍ x in dyadicCube p.1 p.2, ‖F x‖ ∂volume) :
    ENNReal.ofReal (stoppingTimeDensity M β) * volume (dyadicCube k m) ≤
      volume (dyadicCube k m \ (⋃ p ∈ T', dyadicCube p.1 p.2)) := by
  set Q := dyadicCube k m
  set η := stoppingTimeDensity M β
  have hM : 0 < M := pos_of_setAverage_ge_of_setIntegral_sq_le hw hF hL2 hβ havg
  have hη_pos : 0 < η := stoppingTimeDensity_pos hM hβ
  have hQ_pos : 0 < volume.real Q :=
    ENNReal.toReal_pos (volume_dyadicCube_pos k m).ne' (volume_dyadicCube_ne_top k m)
  have hQ_ne_top : volume Q ≠ ∞ := volume_dyadicCube_ne_top k m
  have : IsFiniteMeasure (volume.restrict Q) := ⟨by simp [hQ_ne_top.lt_top]⟩
  have hF_int : IntegrableOn F Q volume := hF.integrable one_le_two
  set T₁ : Set (ℤ × (ι → ℤ)) := {p ∈ T' | (4 * η)⁻¹ ≤ ⨍ x in dyadicCube p.1 p.2, ‖F x‖ ∂volume}
  set U₁ := ⋃ p ∈ T₁, dyadicCube p.1 p.2
  set U₂ := ⋃ p ∈ T' \ T₁, dyadicCube p.1 p.2
  set E_good := Q \ (⋃ p ∈ T', dyadicCube p.1 p.2)
  have hpart := stoppingCubes_partition (T₁ := T₁) (sep_subset _ _) hsub hdisj
  have hQ_part : Q = (E_good ∪ U₁) ∪ U₂ := hpart.1
  have hdisj_E_U₁ : Disjoint E_good U₁ := hpart.2.2
  have hU₁_meas : MeasurableSet U₁ :=
    MeasurableSet.biUnion (Set.to_countable T₁) fun p _ => measurableSet_dyadicCube p.1 p.2
  have hU₂_meas : MeasurableSet U₂ :=
    MeasurableSet.biUnion (Set.to_countable (T' \ T₁)) fun p _ => measurableSet_dyadicCube p.1 p.2
  have hE_meas : MeasurableSet E_good := (measurableSet_dyadicCube k m).diff
    (MeasurableSet.biUnion (Set.to_countable T') fun p _ => measurableSet_dyadicCube p.1 p.2)
  have hU₁_sub : U₁ ⊆ Q := iUnion₂_subset fun p hp => hsub p hp.1
  -- Combine the `U₁` measure bound, the `U₂` integral bound, and Cauchy–Schwarz on `E ∪ U₁`.
  have hU₁_bound : volume.real U₁ ≤ 4 * η * √M * volume.real Q :=
    stoppingCubes_largeNorm_measure hη_pos hF hL2
      (fun p hp => hsub p hp.1) (hdisj.subset (sep_subset _ _)) (fun _ hp => hp.2)
  have hU₂_int : ∫ x in U₂, RCLike.re (inner 𝕜 w (F x)) ∂volume ≤ 3 / 4 * volume.real Q :=
    stoppingCubes_smallRe_integral hF_int (fun p hp => hsub p hp.1) (hdisj.subset sdiff_subset)
      fun p hp => (hstop p hp.1).resolve_right fun h => hp.2 ⟨hp.1, h⟩
  have hcs := stoppingCubes_integral_cs hw hF hL2 havg (hE_meas.union hU₁_meas) hU₂_meas
    hQ_part hpart.2.1 hU₂_int
  have hEU₁_vol : volume.real (E_good ∪ U₁) = volume.real E_good + volume.real U₁ := by
    simp only [Measure.real_def, measure_union hdisj_E_U₁ hU₁_meas]
    exact ENNReal.toReal_add (ne_top_of_le_ne_top hQ_ne_top (measure_mono sdiff_subset))
      (ne_top_of_le_ne_top hQ_ne_top (measure_mono hU₁_sub))
  have hreal_bound : η * volume.real Q ≤ volume.real E_good :=
    stoppingCubes_good_set_algebra hM hβ hQ_pos ENNReal.toReal_nonneg ENNReal.toReal_nonneg
      hU₁_bound (by rw [← Measure.real_def, ← hEU₁_vol]; exact hcs)
  rw [← ENNReal.ofReal_toReal hQ_ne_top,
    ← ENNReal.ofReal_toReal (ne_top_of_le_ne_top hQ_ne_top (measure_mono sdiff_subset)),
    ← ENNReal.ofReal_mul hη_pos.le]
  exact ENNReal.ofReal_le_ofReal hreal_bound

/-- The top cube `Q` itself never satisfies the large-`L¹` stopping condition. -/
private theorem setAverage_norm_lt_inv_stoppingTimeDensity {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [InnerProductSpace 𝕜 E]
    {k : ℤ} {m : ι → ℤ} {w : E} {F : (ι → ℝ) → E} {M β : ℝ} (hw : ‖w‖ ≤ 1)
    (hF : MemLp F 2 (volume.restrict (dyadicCube k m)))
    (hL2 : ∫ x in dyadicCube k m, ‖F x‖ ^ 2 ∂volume ≤ M * volume.real (dyadicCube k m))
    (hβ : (3 : ℝ) / 4 < β)
    (havg : β ≤ RCLike.re (inner 𝕜 w (⨍ x in dyadicCube k m, F x ∂volume))) :
    ⨍ x in dyadicCube k m, ‖F x‖ ∂volume < (4 * stoppingTimeDensity M β)⁻¹ := by
  set Q := dyadicCube k m
  set η := stoppingTimeDensity M β
  have hM : 0 < M := pos_of_setAverage_ge_of_setIntegral_sq_le hw hF hL2 hβ havg
  have hη_pos : 0 < η := stoppingTimeDensity_pos hM hβ
  have havg_le : ⨍ x in Q, ‖F x‖ ∂volume ≤ √M :=
    setAverage_norm_le_sqrt_of_setIntegral_sq_le hF hL2
  have hβ_le : β ≤ √M := by
    have h2 : ‖⨍ x in Q, F x ∂volume‖ ≤ ⨍ x in Q, ‖F x‖ ∂volume := by
      rw [setAverage_eq, setAverage_eq, norm_smul, Measure.real_def,
        Real.norm_of_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg), smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _)
        (inv_nonneg.2 ENNReal.toReal_nonneg)
    have h1 : RCLike.re (inner 𝕜 w (⨍ x in Q, F x ∂volume)) ≤ ‖⨍ x in Q, F x ∂volume‖ :=
      ((RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)).trans
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hw (norm_nonneg _))
    linarith
  -- Deduce `4 η √M < 1`, so `√M < (4 η)⁻¹`.
  have hsq_lt : (β - 3 / 4) ^ 2 < M := by
    have h2 := pow_lt_pow_left₀ (by linarith : β - 3 / 4 < √M) (sub_pos.2 hβ).le two_ne_zero
    rwa [Real.sq_sqrt hM.le] at h2
  have h4ηM : 4 * η * √M < 1 := by
    have hden : 0 < 2 * M * (1 + 4 * √M) := by positivity
    have h1 : 4 * η * √M ≤ (β - 3 / 4) ^ 2 * (4 * √M) / (2 * M * (1 + 4 * √M)) := by
      have hη_le : η ≤ (β - 3 / 4) ^ 2 / (2 * M * (1 + 4 * √M)) := min_le_right _ _
      have hmul := mul_le_mul_of_nonneg_right hη_le (by positivity : 0 ≤ 4 * √M)
      have hring : (β - 3 / 4) ^ 2 / (2 * M * (1 + 4 * √M)) * (4 * √M) =
        (β - 3 / 4) ^ 2 * (4 * √M) / (2 * M * (1 + 4 * √M)) := by ring
      linarith
    have h3 := mul_le_mul_of_nonneg_right hsq_lt.le (by positivity : 0 ≤ 4 * √M)
    exact h1.trans_lt ((div_lt_one hden).2 (by nlinarith [Real.sqrt_pos.2 hM]))
  have hinv_gt : √M < (4 * η)⁻¹ := by
    rw [← mul_lt_mul_iff_right₀ (by positivity : 0 < 4 * η), mul_inv_cancel₀ (by positivity)]
    linarith
  exact havg_le.trans_lt hinv_gt

/-- **Stopping-time / sawtooth decomposition for dyadic cubes.** Let `Q = dyadicCube k m`, let
`w ∈ E` with `‖w‖ ≤ 1` in a real or complex inner product space `E`, and let `F ∈ L²(Q, E)`
satisfy `∫_Q ‖F‖² ≤ M |Q|` and `Re ⟪w, ⨍_Q F⟫ ≥ β > 3/4`. Then for `η = stoppingTimeDensity M β`
(which lies in `(0, 1)` and depends only on `M` and `β`), there is a pairwise disjoint family `T'`
of dyadic subcubes of `Q` such that:
1. `|Q \ ⋃_{Q' ∈ T'} Q'| ≥ η |Q|`;
2. on the sawtooth `R_Q \ ⋃_{Q' ∈ T'} R_{Q'}`, the dyadic average `S_t F(x)` satisfies
   `Re ⟪w, S_t F(x)⟫ > 3/4` and `‖S_t F(x)‖ < (4 η)⁻¹`;
3. every `γ ∈ E` in the `η`-cone around `w` satisfies `‖γ‖ ≤ 2 ‖⟪γ, S_t F(x)⟫‖`. -/
theorem exists_stoppingCubes_sawtooth {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [InnerProductSpace 𝕜 E] [IsScalarTower ℝ 𝕜 E] [CompleteSpace E]
    {k : ℤ} {m : ι → ℤ} {w : E} {F : (ι → ℝ) → E} {M β : ℝ} (hw : ‖w‖ ≤ 1)
    (hF : MemLp F 2 (volume.restrict (dyadicCube k m)))
    (hL2 : ∫ x in dyadicCube k m, ‖F x‖ ^ 2 ∂volume ≤ M * volume.real (dyadicCube k m))
    (hβ : (3 : ℝ) / 4 < β)
    (havg : β ≤ RCLike.re (inner 𝕜 w (⨍ x in dyadicCube k m, F x ∂volume))) :
    ∃ T' : Set (ℤ × (ι → ℤ)),
      (∀ p ∈ T', p.1 ≤ k ∧ dyadicCube p.1 p.2 ⊆ dyadicCube k m) ∧
      T'.PairwiseDisjoint (fun p => dyadicCube p.1 p.2) ∧
      ENNReal.ofReal (stoppingTimeDensity M β) * volume (dyadicCube k m) ≤
        volume (dyadicCube k m \ (⋃ p ∈ T', dyadicCube p.1 p.2)) ∧
      ∀ p ∈ dyadicCarlesonBox k m \ (⋃ q ∈ T', dyadicCarlesonBox q.1 q.2),
        (3 : ℝ) / 4 < RCLike.re (inner 𝕜 w (dyadicAverage F p.1 p.2)) ∧
        ‖dyadicAverage F p.1 p.2‖ < (4 * stoppingTimeDensity M β)⁻¹ ∧
        ∀ γ : E, (γ = 0 ∨ ‖‖γ‖⁻¹ • γ - w‖ ≤ stoppingTimeDensity M β) →
          ‖γ‖ ≤ 2 * ‖inner 𝕜 γ (dyadicAverage F p.1 p.2)‖ := by
  set η := stoppingTimeDensity M β
  -- Extract the maximal stopping cubes `T'` from the family `T` of stopping subcubes of `Q`.
  let T : Set (ℤ × (ι → ℤ)) :=
    {p | p.1 ≤ k ∧ dyadicCube p.1 p.2 ⊆ dyadicCube k m ∧
      (RCLike.re (inner 𝕜 w (⨍ x in dyadicCube p.1 p.2, F x ∂volume)) ≤ 3 / 4 ∨
        (4 * η)⁻¹ ≤ ⨍ x in dyadicCube p.1 p.2, ‖F x‖ ∂volume)}
  obtain ⟨T', hT'T, hdisj, hmax⟩ :=
    exists_subset_pairwiseDisjoint_forall_dyadicCube_subset (T := T) (N := k) fun p hp => hp.1
  refine ⟨T', fun p hp => ⟨(hT'T hp).1, (hT'T hp).2.1⟩, hdisj,
    stoppingCubes_good_set_measure hw hF hL2 hβ havg
      (fun p hp => (hT'T hp).2.1) hdisj (fun p hp => (hT'T hp).2.2), ?_⟩
  -- For any `(x, t)` in the sawtooth, the cube `Q_t(x)` lies in `Q` and in no stopping cube.
  intro p ⟨hpBox, hpNot⟩
  rw [mem_dyadicCarlesonBox] at hpBox
  set j := dyadicScale p.2
  set n := dyadicIndex j p.1
  have hj_le : j ≤ k := dyadicScale_le_of_le_zpow hpBox.2.1 hpBox.2.2
  have hQsub : dyadicCube j n ⊆ dyadicCube k m := by
    simpa only [mem_dyadicCube.1 hpBox.1] using
      dyadicCube_subset_dyadicCube hj_le (mem_dyadicCube_dyadicIndex j p.1)
  have hnotT : (j, n) ∉ T := fun hjnT => by
    by_cases hcard : Fintype.card ι = 0
    · have : IsEmpty ι := Fintype.card_eq_zero_iff.1 hcard
      have hQeq : dyadicCube j n = dyadicCube k m := by rw [dyadicCube_eq_univ, dyadicCube_eq_univ]
      rcases hjnT.2.2 with hre | hnorm <;> rw [hQeq] at *
      · linarith
      · linarith [setAverage_norm_lt_inv_stoppingTimeDensity hw hF hL2 hβ havg]
    obtain ⟨q, hqT', hsubq⟩ := hmax (j, n) hjnT
    have hj_le_q : j ≤ q.1 := by
      by_contra hlt; push Not at hlt
      exact not_lt_of_ge (measure_mono hsubq) (by
        rw [volume_dyadicCube, volume_dyadicCube]
        exact (ENNReal.ofReal_lt_ofReal_iff (pow_pos (zpow_pos two_pos j) _)).2
          (pow_lt_pow_left₀ (zpow_lt_zpow_right₀ one_lt_two hlt) (zpow_pos two_pos q.1).le hcard))
    exact hpNot (mem_iUnion₂.2 ⟨q, hqT', dyadicCarlesonBox_subset_dyadicCarlesonBox hj_le_q hsubq
      (mem_dyadicCarlesonBox_dyadicScale p.1 hpBox.2.1)⟩)
  have hnot_stop : (3 : ℝ) / 4 < RCLike.re (inner 𝕜 w (dyadicAverage F p.1 p.2)) ∧
      ⨍ x in dyadicCube j n, ‖F x‖ ∂volume < (4 * η)⁻¹ := by
    have h : ¬ (RCLike.re (inner 𝕜 w (dyadicAverage F p.1 p.2)) ≤ 3 / 4 ∨
        (4 * η)⁻¹ ≤ ⨍ x in dyadicCube j n, ‖F x‖ ∂volume) := fun h => hnotT ⟨hj_le, hQsub, h⟩
    push Not at h; exact h
  have hnorm_lt := (norm_dyadicAverage_le F p.1 p.2).trans_lt hnot_stop.2
  refine ⟨hnot_stop.1, hnorm_lt, fun γ hγ =>
    norm_le_two_mul_norm_inner_of_cone hnot_stop.1.le hnorm_lt.le (hγ.imp id fun h => ?_)⟩
  rwa [← RCLike.ofReal_inv, ← RCLike.real_smul_eq_coe_smul (K := 𝕜)]

end Fintype

end TauCeti
