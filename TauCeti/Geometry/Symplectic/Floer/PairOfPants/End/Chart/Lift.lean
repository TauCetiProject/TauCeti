/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.Translation
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Positive

/-!
# The ends of the pair of pants as continuous maps from the plane

The positive end chart `φ'_q` of an end `q` of the pair of pants `S = ℂ ∖ {0, 1}` is defined on the
whole plane, but takes values in `S` only for `s > 0`. So for a map `f` on `S` the translated end
`ζ ↦ f(φ'_q(ζ + (σ, 0)))` is defined only on a half-plane, which exhausts the plane as `σ → ∞`.
Replacing the height `s` by `max s 1` gives a continuous map
`TauCeti.Floer.positiveEndLift` from the plane to `S` which is the chart far out on the end. With it
the translated ends of continuous maps on `S` are elements of the space of continuous maps on the
plane, to which the translation flow applies, and their convergence for the compact-open topology is
the locally uniform convergence of the translates read in the chart
(`TauCeti.Floer.tendsto_translationFlow_comp_positiveEndLift_iff`).
-/

public section

open Filter Set Function Topology TauCeti.ThricePuncturedSphere

namespace TauCeti.Floer

/-- The **positive end chart as a continuous map from the plane** to `S = ℂ ∖ {0, 1}`: the chart
`φ'_q` at the point `(max s 1, t)`. It agrees with `φ'_q` for `s ≥ 1`, and replaces it where `φ'_q`
need not take values in `S`. -/
noncomputable def positiveEndLift (q : Puncture) : C(ℝ × ℝ, thricePuncturedSphereReal) where
  toFun ζ := ⟨positiveEndChart q (max ζ.1 1, ζ.2),
    positiveEndChart_mem_thricePuncturedSphereReal (lt_max_of_lt_right one_pos)⟩
  continuous_toFun := ((contDiff_positiveEndChart q 0).continuous.comp
    ((continuous_fst.max continuous_const).prodMk continuous_snd)).subtype_mk _

@[simp]
theorem coe_positiveEndLift_apply (q : Puncture) (ζ : ℝ × ℝ) :
    (positiveEndLift q ζ : ℝ × ℝ) = positiveEndChart q (max ζ.1 1, ζ.2) :=
  (rfl)

/-- Far out on the end, the lift is the positive end chart. -/
theorem coe_positiveEndLift_apply_of_le (q : Puncture) {ζ : ℝ × ℝ} (hζ : 1 ≤ ζ.1) :
    (positiveEndLift q ζ : ℝ × ℝ) = positiveEndChart q ζ := by
  rw [coe_positiveEndLift_apply, max_eq_left hζ]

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
  rw [ContinuousMap.tendsto_iff_tendstoLocallyUniformly,
    tendstoLocallyUniformly_iff_forall_isCompact, tendstoLocallyUniformly_iff_forall_isCompact]
  refine forall₂_congr fun D hD ↦ ?_
  -- On a compact set the translates eventually lie where the lift is the chart.
  obtain ⟨a, ha⟩ := hD.isBounded.exists_norm_le
  have h : ∀ᶠ k in l, EqOn
      (translationFlow ((1, 0) : ℝ × ℝ) (σ k) ((f k).comp (positiveEndLift q)))
      (fun ζ ↦ (w k ∘ positiveEndChart q) (ζ + (σ k, 0))) D := by
    filter_upwards [hσ.eventually_ge_atTop (a + 1)] with k hk ζ hζ
    have h₁ := (abs_le.1 ((norm_fst_le ζ).trans (ha ζ hζ))).1
    have h₂ : 1 ≤ (ζ + (σ k, 0)).1 := by
      simp only [Prod.fst_add]
      linarith
    simp only [translationFlow_apply, Prod.smul_mk, smul_eq_mul, mul_one, mul_zero,
      ContinuousMap.comp_apply, hfw, coe_positiveEndLift_apply_of_le q h₂, comp_apply]
  exact ⟨fun h' ↦ h'.congr h, fun h' ↦ h'.congr (h.mono fun _ hk ↦ hk.symm)⟩

end TauCeti.Floer
