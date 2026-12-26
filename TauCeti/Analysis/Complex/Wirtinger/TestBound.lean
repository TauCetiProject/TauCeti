/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Wirtinger.Mollification
public import TauCeti.Analysis.Complex.Wirtinger.InteriorEstimate
public import TauCeti.Analysis.Sobolev.TestFunctionLp.Basic
import TauCeti.Data.ENNReal.Inv
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Basic
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Interior test bounds for a distributional Cauchy–Riemann equation

For `1 < p < ∞`, a solution of the normalized distributional equation `barpartial u = f` has
directional distributional derivatives bounded on smaller domains by the conjugate `Lᵠ` test norm,
with a constant times the sum of the `Lᵖ` seminorms of `f` and `u`; that `f` and `u` lie in `Lᵖ`
is not assumed, and the bound is trivial if one of them does not. The equation is imposed as an
integral identity, and no weak derivative of the solution is assumed. Coefficients may lie in any
complex Hilbert space. The solution remainder may instead be measured in any larger exponent,
including infinity, even on an unbounded outer domain.

The proof mollifies zero extensions inside the original domain, uses the classical interior
Cauchy–Riemann estimate and the normalized-bump contraction, and passes to the limit in the
test pairings. The resulting test bound is the input to `Lᵖ` weak-derivative representation.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Appendix B.
-/

public section

namespace TauCeti

open MeasureTheory TopologicalSpace ContinuousLinearMap Complex Set Metric Filter
open scoped ContDiff Convolution Distributions ENNReal NNReal Topology

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {p q : ℝ≥0∞} [p.HolderConjugate q]

omit [CompleteSpace F] in
private theorem eLpNorm_fderiv_indicator_convolution_le [Fact (1 ≤ p)]
    {U : Opens ℂ} {W K : Set ℂ} {C : ℝ≥0}
    (hC : ∀ v : ℂ → F, ContDiffOn ℝ ∞ v W →
      eLpNorm (fderiv ℝ v) p (volume.restrict K) ≤
        C * (eLpNorm (fun z => conjWirtingerDeriv v z 1) p (volume.restrict W) +
          eLpNorm v p (volume.restrict W)))
    {u f : ℂ → F} (hu : MemLp u p (volume.restrict U))
    (h : ∀ φ : 𝓓(U, ℝ),
      (∫ z, lineDeriv ℝ (φ : ℂ → ℝ) z 1 • u z) +
        I • (∫ z, lineDeriv ℝ (φ : ℂ → ℝ) z I • u z) =
          -(2 : ℝ) • (∫ z, (φ : ℂ → ℝ) z • f z))
    (ρ : ContDiffBump (0 : ℂ)) (hW : MeasurableSet W)
    (hshift : ∀ x ∈ W, ∀ y ∈ tsupport (ρ.normed volume), x - y ∈ U) :
    eLpNorm (fderiv ℝ (ρ.normed volume ⋆[lsmul ℝ ℝ] ((U : Set ℂ).indicator u))) p
      (volume.restrict K) ≤
        C * (eLpNorm f p (volume.restrict U) + eLpNorm u p (volume.restrict U)) := by
  let u₀ := (U : Set ℂ).indicator u
  let f₀ := (U : Set ℂ).indicator f
  have hu₀ : MemLp u₀ p volume :=
    (memLp_indicator_iff_restrict U.isOpen.measurableSet.nullMeasurableSet).2 hu
  have hzero : ∀ φ : 𝓓(U, ℝ),
      (∫ z, lineDeriv ℝ (φ : ℂ → ℝ) z 1 • u₀ z) +
        I • (∫ z, lineDeriv ℝ (φ : ℂ → ℝ) z I • u₀ z) =
          -(2 : ℝ) • (∫ z, (φ : ℂ → ℝ) z • f₀ z) := by
    intro φ
    have hder (v : ℂ) : ∫ z, lineDeriv ℝ (φ : ℂ → ℝ) z v • u₀ z =
        ∫ z, lineDeriv ℝ (φ : ℂ → ℝ) z v • u z := by
      simp only [u₀, ← indicator_smul_apply (U : Set ℂ)
        (fun z => lineDeriv ℝ (φ : ℂ → ℝ) z v) u]
      rw [integral_indicator U.isOpen.measurableSet,
        setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul φ v]
    have hfun : ∫ z, (φ : ℂ → ℝ) z • f₀ z = ∫ z, (φ : ℂ → ℝ) z • f z := by
      simp only [f₀, ← indicator_smul_apply]
      rw [integral_indicator U.isOpen.measurableSet, setIntegral_smul_eq_integral_smul φ]
    rw [hder, hder, hfun]
    exact h φ
  have heq (x : ℂ) (hx : x ∈ W) :
      conjWirtingerDeriv (ρ.normed volume ⋆[lsmul ℝ ℝ] u₀) x 1 =
        (ρ.normed volume ⋆[lsmul ℝ ℝ] f₀) x := by
    simpa only [convolution_flip (lsmul ℝ ℝ)] using
      conjWirtingerDeriv_convolution_right_of_integral_eq
        (hu₀.locallyIntegrable Fact.out) hzero (ρ.normed volume) ρ.contDiff_normed
        ρ.hasCompactSupport_normed x (hshift x hx)
  have hsmooth : ContDiff ℝ ∞ (ρ.normed volume ⋆[lsmul ℝ ℝ] u₀) :=
    ρ.contDiff_normed_convolution (hu₀.locallyIntegrable Fact.out)
  calc eLpNorm (fderiv ℝ (ρ.normed volume ⋆[lsmul ℝ ℝ] u₀)) p (volume.restrict K) ≤
      C * (eLpNorm (fun z => conjWirtingerDeriv
        (ρ.normed volume ⋆[lsmul ℝ ℝ] u₀) z 1) p (volume.restrict W) +
          eLpNorm (ρ.normed volume ⋆[lsmul ℝ ℝ] u₀) p (volume.restrict W)) :=
            hC _ hsmooth.contDiffOn
    _ = C * (eLpNorm (ρ.normed volume ⋆[lsmul ℝ ℝ] f₀) p (volume.restrict W) +
        eLpNorm (ρ.normed volume ⋆[lsmul ℝ ℝ] u₀) p (volume.restrict W)) := by
          congr 2
          exact eLpNorm_congr_ae (ae_restrict_of_forall_mem hW heq)
    _ ≤ C * (eLpNorm f₀ p volume + eLpNorm u₀ p volume) := by
      gcongr
      · exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
          (ρ.eLpNorm_normed_convolution_le f₀)
      · exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
          (ρ.eLpNorm_normed_convolution_le u₀)
    _ = _ := by
      rw [eLpNorm_indicator_eq_eLpNorm_restrict U.isOpen.measurableSet.nullMeasurableSet,
        eLpNorm_indicator_eq_eLpNorm_restrict U.isOpen.measurableSet.nullMeasurableSet]

omit [CompleteSpace F] in
/-- A test bound proved for `u ∈ Lᵖ(U)` holds for every `u`, with the constant `max 1 C`: if the
`Lᵖ` seminorm of `u` is infinite, then the right-hand side is infinite or the left-hand side
vanishes. -/
private theorem enorm_integral_lineDeriv_smul_le_of_memLp_imp (hp : p ≠ 0) {U V : Opens ℂ}
    {u : ℂ → F} {a : ℝ≥0∞} {C : ℝ≥0}
    (h : MemLp u p (volume.restrict U) → ∀ (φ : 𝓓(V, ℝ)) (v : ℂ),
      ‖∫ z, lineDeriv ℝ (φ : ℂ → ℝ) z v • u z‖ₑ ≤
        C * ‖v‖ₑ * (a + eLpNorm u p (volume.restrict U)) * eLpNorm (φ : ℂ → ℝ) q volume)
    (φ : 𝓓(V, ℝ)) (v : ℂ) :
    ‖∫ z, lineDeriv ℝ (φ : ℂ → ℝ) z v • u z‖ₑ ≤
      (max 1 C : ℝ≥0) * ‖v‖ₑ * (a + eLpNorm u p (volume.restrict U)) *
        eLpNorm (φ : ℂ → ℝ) q volume := by
  by_cases hu : MemLp u p (volume.restrict U)
  · refine (h hu φ v).trans ?_
    gcongr
    exact le_max_right _ _
  have htop : eLpNorm u p (volume.restrict U) = (∞ : ℝ≥0∞) := by
    simpa [memLp_iff_eLpNorm_of_ne_zero hp] using hu
  obtain rfl | hv := eq_or_ne v 0
  · simp [_root_.lineDeriv_zero]
  by_cases hφ : eLpNorm (φ : ℂ → ℝ) q volume = 0
  · have hφ0 : (φ : ℂ → ℝ) = 0 :=
      (φ.continuous.ae_eq_iff_eq volume continuous_zero).1
        ((eLpNorm_eq_zero_iff (ENNReal.HolderConjugate.ne_zero q p)).1 hφ)
    simp [hφ0, _root_.lineDeriv]
  · have hC : ((max 1 C : ℝ≥0) : ℝ≥0∞) ≠ 0 := by
      exact_mod_cast (zero_lt_one.trans_le (le_max_left 1 C)).ne'
    rw [htop, add_top, ENNReal.mul_top (mul_ne_zero hC (eNorm_ne_zero.2 hv)), ENNReal.top_mul hφ]
    exact le_top

/-- A distributional Cauchy–Riemann solution `u` with source `f` has directional weak-derivative
test bounds on a smaller neighborhood of every compact subset, in terms of the `Lᵖ` seminorms of `u`
and of `f`. The bound uses the conjugate test exponent and assumes no classical or weak
differentiability of the solution; it assumes neither `u ∈ Lᵖ` nor `f ∈ Lᵖ`. -/
theorem exists_enorm_integral_lineDeriv_smul_le_of_integral_conjWirtingerDeriv_eq
    (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) {U : Opens ℂ} {K : Set ℂ}
    (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ V : Opens ℂ, K ⊆ V ∧ IsCompact (closure (V : Set ℂ)) ∧
      closure (V : Set ℂ) ⊆ U ∧ ∃ C : ℝ≥0,
      ∀ (u f : ℂ → F),
      (∀ φ : 𝓓(U, ℝ),
        (∫ z, lineDeriv ℝ (φ : ℂ → ℝ) z 1 • u z) +
          I • (∫ z, lineDeriv ℝ (φ : ℂ → ℝ) z I • u z) =
            -(2 : ℝ) • (∫ z, (φ : ℂ → ℝ) z • f z)) →
      ∀ (φ : 𝓓(V, ℝ)) (v : ℂ),
        ‖∫ z, lineDeriv ℝ (φ : ℂ → ℝ) z v • u z‖ₑ ≤
          C * ‖v‖ₑ * (eLpNorm f p (volume.restrict U) + eLpNorm u p (volume.restrict U)) *
            eLpNorm (φ : ℂ → ℝ) q volume := by
  have : Fact (1 ≤ p) := ⟨hp.le⟩
  obtain ⟨W, hWo, hKW, hWU, hWc⟩ := exists_open_between_and_isCompact_closure hK U.isOpen hKU
  obtain ⟨V₀, hVo, hKV, hVW, hVc⟩ := exists_open_between_and_isCompact_closure hK hWo hKW
  let V : Opens ℂ := ⟨V₀, hVo⟩
  have hVU : closure V₀ ⊆ U := hVW.trans (subset_closure.trans hWU)
  obtain ⟨ρ, hρ, hshift⟩ :=
    ContDiffBump.exists_seq_sub_tsupport_subset (μ := volume) hWc (U.isOpen.mem_nhdsSet.2 hWU)
  obtain ⟨C, hC⟩ :=
    exists_eLpNorm_fderiv_le_eLpNorm_conjWirtingerDeriv_add_eLpNorm (F := F) hp hp_top
      (U := W) (K := closure V₀) hWo hVc hVW
  refine ⟨V, hKV, hVc, hVU, max 1 C, fun u f h =>
    enorm_integral_lineDeriv_smul_le_of_memLp_imp (zero_lt_one.trans hp).ne' fun hu φ v => ?_⟩
  let u₀ := (U : Set ℂ).indicator u
  have hu₀ : MemLp u₀ p volume :=
    (memLp_indicator_iff_restrict U.isOpen.measurableSet.nullMeasurableSet).2 hu
  let uε : ℕ → ℂ → F := fun n => (ρ n).normed volume ⋆[lsmul ℝ ℝ] u₀
  have hbound (n : ℕ) : eLpNorm (fderiv ℝ (uε n)) p (volume.restrict (closure V₀)) ≤
      C * (eLpNorm f p (volume.restrict U) + eLpNorm u p (volume.restrict U)) :=
    eLpNorm_fderiv_indicator_convolution_le hC hu h (ρ n)
      hWo.measurableSet (fun x hx ↦ hshift n x (subset_closure hx))
  have hsmooth (n : ℕ) : ContDiff ℝ ∞ (uε n) :=
    (ρ n).contDiff_normed_convolution (hu₀.locallyIntegrable Fact.out)
  have htest (n : ℕ) : ‖∫ z, lineDeriv ℝ (φ : ℂ → ℝ) z v • uε n z‖ₑ ≤
      C * ‖v‖ₑ * (eLpNorm f p (volume.restrict U) + eLpNorm u p (volume.restrict U)) *
        eLpNorm (φ : ℂ → ℝ) q volume := by
    calc ‖∫ z, lineDeriv ℝ (φ : ℂ → ℝ) z v • uε n z‖ₑ ≤
        eLpNorm (φ : ℂ → ℝ) q volume * ‖v‖ₑ *
          eLpNorm (fderiv ℝ (uε n)) p (volume.restrict V) :=
            ((hsmooth n).of_le (by simp)).contDiffOn.enorm_integral_lineDeriv_smul_le φ v
      _ ≤ eLpNorm (φ : ℂ → ℝ) q volume * ‖v‖ₑ *
          (C * (eLpNorm f p (volume.restrict U) + eLpNorm u p (volume.restrict U))) := by
            gcongr
            exact (eLpNorm_mono_measure _ (Measure.restrict_mono subset_closure le_rfl)).trans
              (hbound n)
      _ = _ := by ring
  have hψ : MemLp (fun z => lineDeriv ℝ (φ : ℂ → ℝ) z v) q volume := by
    let ψ : 𝓓(V, ℝ) := TestFunction.lineDerivCLM ℝ v φ
    have hψ := ψ.continuous.memLp_of_hasCompactSupport ψ.hasCompactSupport
      (p := q) (μ := (volume : Measure ℂ))
    simpa only [ψ, TestFunction.coe_lineDerivCLM _ le_top] using hψ
  have hlim := (tendsto_integral_smul_normed_convolution hρ hψ hu₀).eNorm
  have heq : (∫ z, lineDeriv ℝ (φ : ℂ → ℝ) z v • u₀ z) =
      ∫ z, lineDeriv ℝ (φ : ℂ → ℝ) z v • u z := by
    simp only [u₀, ← indicator_smul_apply (U : Set ℂ)
      (fun z => lineDeriv ℝ (φ : ℂ → ℝ) z v) u]
    rw [integral_indicator U.isOpen.measurableSet]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
      rw [lineDeriv_of_notMem_tsupport (fun hm => hz (hVU (subset_closure
        (φ.tsupport_subset hm)))) v, zero_smul]
  exact heq ▸ le_of_tendsto hlim (.of_forall htest)

omit [CompleteSpace F] in
/-- The distributional Cauchy–Riemann equation on `U` restricts to every smaller open set `W`. -/
private theorem integral_conjWirtingerDeriv_eq_of_le {U W : Opens ℂ} (hWU : W ≤ U) {u f : ℂ → F}
    (h : ∀ φ : 𝓓(U, ℝ),
      (∫ z, lineDeriv ℝ (φ : ℂ → ℝ) z 1 • u z) +
        I • (∫ z, lineDeriv ℝ (φ : ℂ → ℝ) z I • u z) =
          -(2 : ℝ) • (∫ z, (φ : ℂ → ℝ) z • f z)) (ψ : 𝓓(W, ℝ)) :
    (∫ z, lineDeriv ℝ (ψ : ℂ → ℝ) z 1 • u z) +
      I • (∫ z, lineDeriv ℝ (ψ : ℂ → ℝ) z I • u z) =
        -(2 : ℝ) • (∫ z, (ψ : ℂ → ℝ) z • f z) := by
  simpa only [TestFunction.coe_monoCLM_of_le le_rfl hWU] using h (TestFunction.monoCLM ℝ ψ)

/-- For `1 < p < ∞` and `p ≤ r ≤ ∞`, a distributional solution of `barpartial u = f` on an open set
`U` has weak directional derivative test bounds on a relatively compact neighbourhood `V` of a
compact `K ⊆ U`: the pairing of `u` with a directional derivative of a test function on `V` is
bounded by a constant times `‖f‖_{Lᵖ(U)} + ‖u‖_{Lʳ(U)}`, the norm of the direction and the
conjugate `Lᵠ` norm of the test function. `U` may be unbounded, and neither seminorm is assumed
finite. -/
theorem exists_enorm_integral_lineDeriv_smul_le_of_integral_conjWirtingerDeriv_eq_of_le
    (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) {r : ℝ≥0∞} (hpr : p ≤ r)
    {U : Opens ℂ} {K : Set ℂ}
    (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ V : Opens ℂ, K ⊆ V ∧ IsCompact (closure (V : Set ℂ)) ∧
      closure (V : Set ℂ) ⊆ U ∧ ∃ C : ℝ≥0,
      ∀ (u f : ℂ → F),
      (∀ φ : 𝓓(U, ℝ),
        (∫ z, lineDeriv ℝ (φ : ℂ → ℝ) z 1 • u z) +
          I • (∫ z, lineDeriv ℝ (φ : ℂ → ℝ) z I • u z) =
            -(2 : ℝ) • (∫ z, (φ : ℂ → ℝ) z • f z)) →
      ∀ (φ : 𝓓(V, ℝ)) (v : ℂ),
        ‖∫ z, lineDeriv ℝ (φ : ℂ → ℝ) z v • u z‖ₑ ≤
          C * ‖v‖ₑ * (eLpNorm f p (volume.restrict U) + eLpNorm u r (volume.restrict U)) *
            eLpNorm (φ : ℂ → ℝ) q volume := by
  have : Fact (1 ≤ p) := ⟨hp.le⟩
  obtain ⟨R, hR, hRU⟩ := hK.exists_cthickening_subset_open U.isOpen hKU
  let W : Opens ℂ := ⟨thickening R K, isOpen_thickening⟩
  have hKW : K ⊆ W := self_subset_thickening hR K
  have hWU : (W : Set ℂ) ⊆ U := (thickening_subset_cthickening R K).trans hRU
  have : IsFiniteMeasure (volume.restrict (W : Set ℂ)) :=
    isFiniteMeasure_restrict.mpr
      ((measure_mono (thickening_subset_cthickening R K)).trans_lt
        hK.cthickening.measure_lt_top).ne
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hexp : 0 ≤ 1 / p.toReal - 1 / r.toReal :=
    ENNReal.one_div_toReal_sub_one_div_toReal_nonneg hp0 hpr
  have hfinite : (volume.restrict (W : Set ℂ)) univ ^ (1 / p.toReal - 1 / r.toReal) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hexp (measure_ne_top _ _)
  let A := ((volume.restrict (W : Set ℂ)) univ ^ (1 / p.toReal - 1 / r.toReal)).toNNReal
  let B := max 1 A
  have hB1 : (1 : ℝ≥0∞) ≤ B := by exact_mod_cast (le_max_left (1 : ℝ≥0) A)
  have hBA : (A : ℝ≥0∞) ≤ B := by exact_mod_cast (le_max_right (1 : ℝ≥0) A)
  obtain ⟨V, hKV, hVc, hVW, C, hC⟩ :=
    exists_enorm_integral_lineDeriv_smul_le_of_integral_conjWirtingerDeriv_eq
      (F := F) (q := q) hp hp_top hK hKW
  refine ⟨V, hKV, hVc, hVW.trans hWU, C * B, fun u f h φ v => ?_⟩
  have hemb : eLpNorm u p (volume.restrict W) ≤ A * eLpNorm u r (volume.restrict U) := by
    calc eLpNorm u p (volume.restrict W) ≤ eLpNorm u r (volume.restrict W) *
        (volume.restrict (W : Set ℂ)) univ ^ (1 / p.toReal - 1 / r.toReal) :=
          eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos hpr hp0.pos
      _ ≤ eLpNorm u r (volume.restrict U) *
          (volume.restrict (W : Set ℂ)) univ ^ (1 / p.toReal - 1 / r.toReal) := by
        gcongr
      _ = A * eLpNorm u r (volume.restrict U) := by
        rw [ENNReal.coe_toNNReal hfinite]
        exact mul_comm _ _
  have hsum : eLpNorm f p (volume.restrict W) + eLpNorm u p (volume.restrict W) ≤
      B * (eLpNorm f p (volume.restrict U) + eLpNorm u r (volume.restrict U)) := by
    calc _ ≤ eLpNorm f p (volume.restrict U) + A * eLpNorm u r (volume.restrict U) :=
        add_le_add (eLpNorm_mono_measure _ (Measure.restrict_mono hWU le_rfl)) hemb
      _ ≤ B * eLpNorm f p (volume.restrict U) + B * eLpNorm u r (volume.restrict U) :=
        add_le_add (le_mul_of_one_le_left' hB1) (mul_le_mul' hBA le_rfl)
      _ = _ := (mul_add ..).symm
  calc ‖∫ z, lineDeriv ℝ (φ : ℂ → ℝ) z v • u z‖ₑ ≤
      C * ‖v‖ₑ * (eLpNorm f p (volume.restrict W) + eLpNorm u p (volume.restrict W)) *
        eLpNorm (φ : ℂ → ℝ) q volume :=
          hC u f (integral_conjWirtingerDeriv_eq_of_le hWU h) φ v
    _ ≤ C * ‖v‖ₑ *
        (B * (eLpNorm f p (volume.restrict U) + eLpNorm u r (volume.restrict U))) *
          eLpNorm (φ : ℂ → ℝ) q volume :=
            mul_le_mul' (mul_le_mul' le_rfl hsum) le_rfl
    _ = _ := by push_cast; ring

end TauCeti
