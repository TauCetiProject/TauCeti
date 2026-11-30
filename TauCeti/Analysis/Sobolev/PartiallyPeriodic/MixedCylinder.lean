/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.Analysis.Sobolev.PartiallyPeriodic.Basic
public import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Mixed Sobolev membership and time continuity on a cylinder

A smooth compactly supported transverse bump times a periodic cosine has finite mixed
Sobolev norm at every order, including on a translated fundamental cell. Multiplying
this field by time gives a genuinely varying continuous Sobolev curve at every finite order.
-/

public section

namespace TauCeti.PartiallyPeriodicSobolev

open Filter Function _root_.MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Topology Pointwise

private abbrev E := EuclideanSpace ℝ (Fin 2)
private def C (i : Fin 2) : E →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) i
private noncomputable def τ : E := EuclideanSpace.single 1 1
private noncomputable def Λ : AddSubgroup E := AddSubgroup.zmultiples τ
private def F (q : ℝ) : Set E := {x | C 1 x ∈ Ico q (q + 1)}

private theorem hFm (q : ℝ) : MeasurableSet (F q) :=
  measurableSet_Ico.preimage (C 1).continuous.measurable

private theorem hshift (x : E) (m : ℤ) : C 1 (m • τ + x) = (m : ℝ) + C 1 x := by
  simp [C, τ]

private theorem hF (q : ℝ) : IsAddFundamentalDomain ↥Λ (F q) (volume : Measure E) := by
  apply IsAddFundamentalDomain.mk' (hFm q).nullMeasurableSet
  intro x
  let m : ℤ := -⌊C 1 x - q⌋
  refine ⟨⟨m • τ, AddSubgroup.mem_zmultiples_iff.mpr ⟨m, rfl⟩⟩, ?_, ?_⟩
  · change C 1 (m • τ + x) ∈ Ico q (q + 1)
    rw [hshift]
    constructor
    · simp only [m, Int.cast_neg]
      linarith [Int.floor_le (C 1 x - q)]
    · simp only [m, Int.cast_neg]
      linarith [Int.lt_floor_add_one (C 1 x - q)]
  · intro a ha
    obtain ⟨l, hl⟩ := AddSubgroup.mem_zmultiples_iff.mp a.property
    have hs : C 1 (l • τ + x) ∈ Ico q (q + 1) := by
      rw [hl]
      exact ha
    rw [hshift] at hs
    have h : ⌊C 1 x - q⌋ = -l := Int.floor_eq_iff.mpr (by
      push_cast
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    have he : l = m := by simp [m, h]
    apply Subtype.ext
    exact hl.symm.trans (congrArg (fun z : ℤ ↦ z • τ) he)

private noncomputable def bump (s : ℝ) := Real.smoothTransition (1 - s ^ 2)
private noncomputable def wave (s : ℝ) := Real.cos (2 * Real.pi * s)
private noncomputable def u (x : E) := bump (C 0 x) * wave (C 1 x)
private noncomputable def G (a : Fin 2 → ℕ) (x : E) :=
  (deriv^[a 0]) bump (C 0 x) * (deriv^[a 1]) wave (C 1 x)

private theorem hb : ContDiff ℝ ∞ bump := by
  unfold bump
  exact Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2))

private theorem hw : ContDiff ℝ ∞ wave :=
  Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)

private theorem hGcont (a : Fin 2 → ℕ) : Continuous (G a) :=
  ((hb.iterate_deriv (a 0)).continuous.comp (C 0).continuous).mul
    ((hw.iterate_deriv (a 1)).continuous.comp (C 1).continuous)

private theorem hfamily (k : ℕ) : IsWeakDerivFamily k u G := by
  refine ⟨funext fun x ↦ by simp [G, u], fun a i _ ↦ ?_⟩
  apply hasWeakLineDerivOn_of_hasLineDerivAt
    ((hGcont _).locallyIntegrable.locallyIntegrableOn _)
    ((hGcont _).locallyIntegrable.locallyIntegrableOn _)
  intro x _
  have h₀ := ((hb.iterate_deriv (a 0)).differentiable (by simp) (C 0 x)).hasDerivAt
  have h₁ := ((hw.iterate_deriv (a 1)).differentiable (by simp) (C 1 x)).hasDerivAt
  have hd₀ := h₀.hasFDerivAt.comp x (C 0).hasFDerivAt
  have hd₁ := h₁.hasFDerivAt.comp x (C 1).hasFDerivAt
  have hd := (hd₀.mul hd₁).hasLineDerivAt (EuclideanSpace.single i (1 : ℝ))
  have hfun : G a = ((deriv^[a 0]) bump ∘ C 0) * ((deriv^[a 1]) wave ∘ C 1) := by
    ext y
    simp [G]
  rw [hfun]
  fin_cases i <;> simpa [G, C, Function.iterate_succ_apply', mul_comm] using hd

private theorem hperiod : Periodic u τ := by
  intro x
  have h0 : C 0 τ = 0 := by simp [C, τ]
  have h1 : C 1 τ = 1 := by simp [C, τ]
  simp only [u, map_add, h0, h1, add_zero, wave]
  rw [mul_add, mul_one, Real.cos_add_two_pi]

private theorem hPeriod (a : Λ) : Periodic u (a : E) := by
  obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp a.property
  rw [← hm]
  exact hperiod.zsmul m

private theorem hbSupport (m : ℕ) : tsupport ((deriv^[m]) bump) ⊆ Icc (-1 : ℝ) 1 := by
  induction m with
  | zero =>
    apply closure_minimal _ isClosed_Icc
    intro s hs
    by_contra hn
    apply hs
    apply Real.smoothTransition.zero_of_nonpos
    have hs' : 1 < |s| := lt_of_not_ge fun h ↦ hn (abs_le.mp h)
    nlinarith [sq_abs s]
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact tsupport_deriv_subset.trans ih

private theorem hcompact (q : ℝ) :
    IsCompact {x : E | C 0 x ∈ Icc (-1) 1 ∧ C 1 x ∈ Icc q (q + 1)} := by
  let L : ℝ × ℝ → E := fun z ↦ WithLp.toLp 2 ![z.1, z.2]
  have hL : Continuous L :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
      fin_cases i
      · exact continuous_fst
      · exact continuous_snd)
  have hEq : L '' (Icc (-1 : ℝ) 1 ×ˢ Icc q (q + 1)) =
      {x : E | C 0 x ∈ Icc (-1) 1 ∧ C 1 x ∈ Icc q (q + 1)} := by
    ext x
    constructor
    · rintro ⟨⟨s, t⟩, hst, rfl⟩
      exact hst
    · intro hx
      refine ⟨(C 0 x, C 1 x), hx, ?_⟩
      ext i
      fin_cases i <;> rfl
  rw [← hEq]
  exact (isCompact_Icc.prod isCompact_Icc).image hL

private theorem hGfinite (q : ℝ) (a : Fin 2 → ℕ) :
    (∫⁻ x in F q, ‖G a x‖ₑ ^ 2) < ⊤ := by
  let K : Set E := {x : E | C 0 x ∈ Icc (-1) 1 ∧ C 1 x ∈ Icc q (q + 1)}
  rw [← lintegral_indicator (hFm q), ← setLIntegral_eq_of_support_subset (s := K) (by
    intro x hx
    have hFx : x ∈ F q := by
      by_contra h
      exact hx (indicator_of_notMem h _)
    have h0 : C 0 x ∈ Icc (-1) 1 := by
      by_contra h
      have hz : (deriv^[a 0]) bump (C 0 x) = 0 :=
        notMem_support.mp (fun hmem ↦ h (hbSupport _ (subset_tsupport _ hmem)))
      exact hx (by simp [hFx, G, hz])
    exact ⟨h0, hFx.1, hFx.2.le⟩)]
  refine lt_of_le_of_lt (lintegral_mono (g := fun x ↦ ‖G a x‖ₑ ^ 2) fun x ↦ ?_) ?_
  · exact indicator_le_self' (fun x _ ↦ bot_le) x
  · have h := ContinuousOn.integrableOn_compact (μ := volume) (hcompact q)
      ((hGcont a).pow 2).continuousOn
    simpa only [eNorm_pow, Pi.pow_apply, hasFiniteIntegral_iff_eNorm] using h.hasFiniteIntegral

private theorem hfinite (q : ℝ) (k : ℕ) : sobolevNormSq (F q) k u < ⊤ := by
  rw [(hfamily k).sobolevNormSq_eq, derivativeFamilyNormSq, ENNReal.sum_lt_top]
  exact fun _ _ ↦ ENNReal.sum_lt_top.mpr fun a _ ↦ hGfinite q a

private theorem huCont : Continuous u :=
  (hb.continuous.comp (C 0).continuous).mul (hw.continuous.comp (C 1).continuous)

/-- A nonzero mixed cylinder field belongs to each mixed Sobolev space on a translated
period cell. -/
theorem exists_nonzero_memSobolev_mixed_cylinder (q : ℝ) (k : ℕ) :
    ∃ (Γ : AddSubgroup (EuclideanSpace ℝ (Fin 2))) (S : Set (EuclideanSpace ℝ (Fin 2)))
      (f : EuclideanSpace ℝ (Fin 2) → ℝ),
      IsAddFundamentalDomain Γ S volume ∧ f 0 = 1 ∧ MemSobolev Γ (sobolevNormSq S k) f := by
  refine ⟨Λ, F q, u, hF q, by simp [u, C, bump, wave, Real.smoothTransition.one_of_one_le],
    fun a ha ↦ hPeriod ⟨a, ha⟩, ?_, hfinite q k⟩
  exact huCont.memLpLoc

private theorem energy_smul (q a : ℝ) (k : ℕ) :
    sobolevNormSq (F q) k (fun x : E ↦ a * u x) =
      ‖a‖ₑ ^ 2 * sobolevNormSq (F q) k u := by
  have hw : IsWeakDerivFamily k (fun x ↦ a * u x) (fun α x ↦ a * G α x) := by
    refine ⟨congrArg (fun f : E → ℝ ↦ fun x ↦ a * f x) (hfamily k).1, fun α i hi ↦ ?_⟩
    exact ((hfamily k).2 α i hi).const_smul a
  rw [hw.sobolevNormSq_eq, (hfamily k).sobolevNormSq_eq]
  simp only [derivativeFamilyNormSq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
  rw [← lintegral_const_mul' _ _ (by finiteness)]
  apply lintegral_congr
  intro x
  rw [eNorm_mul, mul_pow]

/-- The mixed-cylinder field scaled by time is continuous in the cell Sobolev norm and
takes different values at the endpoints of the time interval. -/
theorem exists_nonconstant_isContinuousIn_mixed_cylinder (q : ℝ) (k : ℕ) :
    ∃ (Γ : AddSubgroup (EuclideanSpace ℝ (Fin 2))) (S : Set (EuclideanSpace ℝ (Fin 2)))
      (U : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ),
      IsAddFundamentalDomain Γ S volume ∧ U (0, 0) ≠ U (1, 0) ∧
        IsContinuousIn (sobolevNormSq S k) (Icc 0 1) 0 U := by
  refine ⟨Λ, F q, fun p ↦ p.1 * u p.2, hF q, ?_, ?_, ?_⟩
  · simp [u, C, bump, wave, Real.smoothTransition.one_of_one_le]
  · intro t _
    simpa only [sub_zero, energy_smul] using
      (ENNReal.mul_lt_top (by finiteness) (hfinite q k) :
        ‖t‖ₑ ^ 2 * sobolevNormSq (F q) k u < ⊤)
  · intro t _
    have ht : Tendsto (fun t' : ℝ ↦ ‖t' - t‖ₑ ^ 2) (𝓝[Icc 0 1] t) (𝓝 0) := by
      have h : Continuous (fun t' : ℝ ↦ ENNReal.ofReal (‖t' - t‖ ^ 2)) :=
        ENNReal.continuous_ofReal.comp ((continuous_id.sub continuous_const).norm.pow 2)
      have ht' : Tendsto (fun t' : ℝ ↦ ENNReal.ofReal (‖t' - t‖ ^ 2))
          (𝓝[Icc 0 1] t) (𝓝 (ENNReal.ofReal (‖t - t‖ ^ 2))) :=
        (h.continuousAt (x := t)).continuousWithinAt
      simpa only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, sub_self,
        eNorm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using ht'
    have h := ENNReal.Tendsto.mul_const (b := sobolevNormSq (F q) k u) ht
      (.inr (hfinite q k).ne)
    rw [zero_mul] at h
    refine h.congr fun t' ↦ ?_
    rw [← energy_smul]
    congr 1
    funext x
    exact sub_mul t' t (u x)

end TauCeti.PartiallyPeriodicSobolev
