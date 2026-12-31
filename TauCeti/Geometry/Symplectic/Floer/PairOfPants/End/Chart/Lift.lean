/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.Translation
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Annulus
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Positive
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence.Congr

/-!
# The ends of the pair of pants as continuous maps from the plane

The positive end chart `φ'_q` of an end `q` of the pair of pants `S = ℂ ∖ {0, 1}` is defined on the
whole plane. It takes values in `S` for `s > 0`, but need not do so everywhere. So for a map `f` on
`S` the translated end `ζ ↦ f(φ'_q(ζ + (σ, 0)))` is defined on the half-plane `s > -σ`, and these
half-planes exhaust the plane as `σ → ∞`. The clamped end chart `TauCeti.Floer.endClampChart` agrees
with the end chart on the end and takes values in `S` everywhere. Read with the sign of the end, it
gives a continuous map `TauCeti.Floer.positiveEndLift` from the plane to `S` which is the positive
end chart for `s ≥ 0`. With it the translated ends of continuous maps on `S` are elements of the
space of continuous maps on the plane, to which the translation flow applies, and their convergence
for the compact-open topology is the locally uniform convergence of the translates read in the chart
(`TauCeti.Floer.tendsto_translationFlow_comp_positiveEndLift_iff`).
-/

public section

open Filter Set Function Topology TauCeti.ThricePuncturedSphere

namespace TauCeti.Floer

/-- The **positive end chart as a continuous map from the plane** to `S = ℂ ∖ {0, 1}`: the clamped
end chart `TauCeti.Floer.endClampChart` read with the sign of the end. It agrees with the positive
end chart `φ'_q` for `s ≥ 0`, and replaces it where `φ'_q` need not take values in `S`. -/
noncomputable def positiveEndLift (q : Puncture) : C(ℝ × ℝ, thricePuncturedSphereReal) where
  toFun ζ := ⟨endClampChart q (q.endSign • ζ), endClampChart_mem_thricePuncturedSphereReal q _⟩
  continuous_toFun := ((contDiff_endClampChart q (n := 0)).continuous.comp
    (continuous_const_smul q.endSign)).subtype_mk _

/-- The lift is the clamped end chart, read with the sign of the end, on the whole plane. -/
@[simp]
theorem coe_positiveEndLift_apply (q : Puncture) (ζ : ℝ × ℝ) :
    (positiveEndLift q ζ : ℝ × ℝ) = endClampChart q (q.endSign • ζ) := (rfl)

/-- On the end, the lift is the positive end chart. -/
theorem coe_positiveEndLift_apply_of_nonneg (q : Puncture) {ζ : ℝ × ℝ} (hζ : 0 ≤ ζ.1) :
    (positiveEndLift q ζ : ℝ × ℝ) = positiveEndChart q ζ := by
  have h : 0 ≤ q.endSign * (q.endSign • ζ).1 := by
    rwa [Prod.smul_fst, smul_eq_mul, Puncture.endSign_mul_endSign_mul]
  rw [coe_positiveEndLift_apply, endClampChart_of_nonneg h, positiveEndChart_apply]

variable {X : Type*} [UniformSpace X]

/-- **Convergence of translated ends.** Let `f_k` be continuous maps on `S`, let `w_k` be extensions
of them to the plane, and let `σ_k → ∞`. The ends of the `f_k` at `q`, translated by `σ_k`, converge
to `g` in the compact-open topology exactly when the maps `ζ ↦ w_k(φ'_q(ζ + (σ_k, 0)))` converge to
`g` locally uniformly. -/
theorem tendsto_translationFlow_comp_positiveEndLift_iff {q : Puncture} {ι : Type*} {l : Filter ι}
    {f : ι → C(thricePuncturedSphereReal, X)} {w : ι → ℝ × ℝ → X} (hfw : ∀ k z, f k z = w k z)
    {σ : ι → ℝ} (hσ : Tendsto σ l atTop) {g : C(ℝ × ℝ, X)} :
    Tendsto (fun k ↦ translationFlow ((1, 0) : ℝ × ℝ) (σ k) ((f k).comp (positiveEndLift q))) l
        (𝓝 g) ↔
      TendstoLocallyUniformly (fun k ζ ↦ (w k ∘ positiveEndChart q) (ζ + (σ k, 0))) g l := by
  rw [ContinuousMap.tendsto_iff_tendstoLocallyUniformly]
  -- The translates agree where the lift is the chart.
  have h (k : ι) (ζ : ℝ × ℝ) (hζ : -σ k < ζ.1) :
      translationFlow ((1, 0) : ℝ × ℝ) (σ k) ((f k).comp (positiveEndLift q)) ζ =
        (w k ∘ positiveEndChart q) (ζ + (σ k, 0)) := by
    have h₀ : 0 ≤ (ζ + (σ k, 0)).1 := by
      simp only [Prod.fst_add]
      linarith
    simp only [translationFlow_apply, Prod.smul_mk, smul_eq_mul, mul_one, mul_zero,
      ContinuousMap.comp_apply, hfw, coe_positiveEndLift_apply_of_nonneg q h₀, comp_apply]
  exact ⟨fun h' ↦ h'.congr_of_tendsto_atTop continuous_fst hσ h,
    fun h' ↦ h'.congr_of_tendsto_atTop continuous_fst hσ fun k ζ hζ ↦ (h k ζ hζ).symm⟩

end TauCeti.Floer
