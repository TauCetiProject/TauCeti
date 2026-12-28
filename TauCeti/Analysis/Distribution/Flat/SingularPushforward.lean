/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.Flat.Lipschitz.Pushforward
public import TauCeti.Topology.MetricSpace.Lipschitz.Truncation
import TauCeti.Analysis.Distribution.Flat.Lipschitz.Homotopy
import TauCeti.Analysis.Distribution.Flat.Lipschitz.Localization
import TauCeti.Analysis.Distribution.Mass.Compactness
import TauCeti.MeasureTheory.Integral.Lebesgue.Sublevel.Basic
import TauCeti.Topology.MetricSpace.Lipschitz.Compact

/-!
# Pushforward along maps which are Lipschitz off a closed set

Let `T` be a normal `k`-current with compact support, and let `f` be a map which is locally
Lipschitz off a closed set `{u ≤ 0}`, with local Lipschitz constants `σ(x)` that blow up along it.
The retraction of `ℝⁿ` onto the skeleton of a grid in the deformation theorem of Federer and Fleming
is of this kind. If `T` does not charge the bad set and `∫ σ ^ k d‖T‖ < ∞`, then `f_# T` still
makes sense as a current of finite mass.

We construct it from Lipschitz truncations of `f` (`TauCeti.IsLipschitzTruncation`): maps `fₘ`,
`m > 0`, which agree with `f` on `{m ≤ u}` and whose local Lipschitz constants are at most `σ`,
uniformly in `m`. The key point is that two Lipschitz maps which agree on the support of `T` off a
closed set `B` have pushforwards whose difference has mass at most the integral of the `k`-th powers
of their Lipschitz constants over `B`
(`Distribution.mass_lipschitzPushforward_sub_le_setLIntegral`). So the pushforwards `fₘ# T` form a
Cauchy family for the mass as `m → 0`, and their limit is `Distribution.singularPushforward T fs`.
Two families of truncations of `f` have the same limit, even if they come with different `u` and
`σ`, provided that both satisfy these conditions and one of the bounds `σ` is measurable
(`TauCeti.IsLipschitzTruncation.singularPushforward_eq`).

## Main results

* `TauCeti.IsLipschitzTruncation.mass_singularPushforward_sub_le`: the rate of convergence in
  mass, `M(f_# T - fₘ# T) ≤ 2 ∫_{u ≤ m} σ ^ k d‖T‖`.
* `TauCeti.IsLipschitzTruncation.mass_singularPushforward_le`: `M(f_# T) ≤ ∫ σ ^ k d‖T‖`.
* `TauCeti.IsLipschitzTruncation.mass_singularPushforward_comp_extDerivCLM_le`:
  `M(∂ (f_# T)) ≤ ∫ σ ^ (k - 1) d‖∂T‖`.
* `TauCeti.IsLipschitzTruncation.singularPushforward_comp_extDerivCLM`:
  `∂ (f_# T) = f_# (∂ T)`.
* `TauCeti.IsLipschitzTruncation.isNormal_singularPushforward`,
  `TauCeti.IsLipschitzTruncation.isNormal_singularPushforward_finZero`: `f_# T` is normal.
* `TauCeti.IsLipschitzTruncation.dsupport_singularPushforward_subset`: the support of `f_# T`
  lies in the closure of the image of the part of the support of `T` off the bad set.
* `Distribution.singularPushforward_const`: for a constant family of truncations it is the Lipschitz
  pushforward.
* `Distribution.singularPushforward_zero`, `Distribution.singularPushforward_smul`,
  `TauCeti.IsLipschitzTruncation.singularPushforward_add`: linearity in the current.
* `TauCeti.IsLipschitzTruncation.exists_singularPushforward_sub_eq_add_comp_extDerivCLM`: the
  homotopy decomposition `f_# T - g_# T = R + ∂ S` for a Lipschitz map `g`, with mass bounds.

## References

* H. Federer, *Geometric Measure Theory*, §4.1.14 (Lipschitz maps) and 4.2.6–4.2.9 (the deformation
  theorem).
* L. Simon, *Introduction to Geometric Measure Theory*, Chapter 6, §5 (the deformation theorem).
-/

public section

noncomputable section

open Set Filter MeasureTheory TopologicalSpace TestFunction
open scoped Distributions Topology NNReal ENNReal

namespace Distribution

variable {E E' F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Opens E} {Ω' : Opens E'} {k : ℕ}
  [CompleteSpace F]

open scoped Classical in
/-- The **pushforward along a singular map** given by Lipschitz truncations `fs m`, `m > 0`: the
limit in mass of the Lipschitz pushforwards `fs m # T` as `m → 0`. It exists if
`TauCeti.IsLipschitzTruncation u σ f fs` holds, the mass measure of `T` does not charge
`{u ≤ 0}` and `∫ σ ^ k d‖T‖ < ∞`. Families of truncations of `f` for which these conditions hold,
one of them with a measurable `σ`, give the same limit
(`TauCeti.IsLipschitzTruncation.singularPushforward_eq`). If there is no limit, it is `0`. -/
def singularPushforward (T : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ) (fs : ℝ → E → E') :
    𝓓(Ω', E' [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ :=
  if h : ∃ P : 𝓓(Ω', E' [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ, Tendsto (fun m ↦ mass
      (P - lipschitzPushforward T (fs m) : 𝓓(Ω', E' [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ)) (𝓝[>] 0) (𝓝 0)
    then Classical.choose h else 0

section Limit

variable {T : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ} {fs : ℝ → E → E'}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The singular pushforward is the only limit in mass of the pushforwards along the truncations. -/
theorem singularPushforward_eq_of_tendsto {P : 𝓓(Ω', E' [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ}
    (hP : Tendsto (fun m ↦ mass (P - lipschitzPushforward T (fs m) :
      𝓓(Ω', E' [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ)) (𝓝[>] 0) (𝓝 0)) : singularPushforward T fs = P := by
  have h : ∃ P : 𝓓(Ω', E' [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ, Tendsto (fun m ↦ mass
    (P - lipschitzPushforward T (fs m) : 𝓓(Ω', E' [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ)) (𝓝[>] 0) (𝓝 0) :=
      ⟨P, hP⟩
  rw [singularPushforward, dite_eq_left h]
  have hQ := Classical.choose_spec h
  set Q := Classical.choose h
  ext ω
  exact tendsto_nhds_unique (tendsto_apply_of_tendsto_mass_sub hQ ω)
    (tendsto_apply_of_tendsto_mass_sub hP ω)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The singular pushforward is zero, or the limit in mass of the pushforwards along the
truncations. -/
theorem singularPushforward_eq_zero_or_tendsto_mass_sub
    (T : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ) (fs : ℝ → E → E') :
    (singularPushforward T fs : 𝓓(Ω', E' [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ) = 0 ∨
      Tendsto (fun m ↦ mass (singularPushforward T fs - lipschitzPushforward T (fs m) :
        𝓓(Ω', E' [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ)) (𝓝[>] 0) (𝓝 0) := by
  by_cases h : ∃ P : 𝓓(Ω', E' [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ, Tendsto (fun m ↦ mass
    (P - lipschitzPushforward T (fs m) : 𝓓(Ω', E' [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ)) (𝓝[>] 0) (𝓝 0)
  · obtain ⟨P, hP⟩ := h
    exact .inr (by rwa [singularPushforward_eq_of_tendsto hP])
  · exact .inl (by rw [singularPushforward, dite_eq_right h])

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The singular pushforward extends the Lipschitz pushforward: for the constant family of
truncations `fs m = f` it is the pushforward along `f`. -/
@[simp]
theorem singularPushforward_const (T : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ) (f : E → E') :
    (singularPushforward T fun _ ↦ f : 𝓓(Ω', E' [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ) =
      lipschitzPushforward T f :=
  singularPushforward_eq_of_tendsto (by simp)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The singular pushforward of the zero current is zero. -/
@[simp]
theorem singularPushforward_zero :
    (singularPushforward (0 : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ) fs :
      𝓓(Ω', E' [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ) = 0 :=
  singularPushforward_eq_of_tendsto (by simp)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The singular pushforward commutes with scalar multiplication. -/
@[simp]
theorem singularPushforward_smul (c : ℝ) :
    (singularPushforward (c • T) fs : 𝓓(Ω', E' [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ) =
      c • singularPushforward T fs := by
  have key (c : ℝ) {T : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ} {P : 𝓓(Ω', E' [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ}
      (hP : Tendsto (fun m ↦ mass (P - lipschitzPushforward T (fs m) :
        𝓓(Ω', E' [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ)) (𝓝[>] 0) (𝓝 0)) :
      singularPushforward (c • T) fs = c • P := by
    refine singularPushforward_eq_of_tendsto ?_
    have h := ENNReal.Tendsto.const_mul hP (Or.inr (eNorm_ne_top (x := c)))
    rw [mul_zero] at h
    refine h.congr fun m ↦ ?_
    have heq : c • P - lipschitzPushforward (c • T) (fs m) =
        c • (P - lipschitzPushforward T (fs m)) := by
      ext ω
      simp [mul_sub]
    rw [heq, FunLike.coe_smul, mass_smul]
  obtain rfl | hc := eq_or_ne c 0
  · simp
  obtain hT | hT := singularPushforward_eq_zero_or_tendsto_mass_sub (Ω' := Ω') T fs
  · obtain hcT | hcT := singularPushforward_eq_zero_or_tendsto_mass_sub (Ω' := Ω') (c • T) fs
    · rw [hT, hcT, smul_zero]
    · -- A limit for `c • T` gives one for `T`, which is zero.
      have h := key c⁻¹ hcT
      rw [inv_smul_smul₀ hc, hT] at h
      rw [hT, smul_zero, ← smul_inv_smul₀ hc (singularPushforward (c • T) fs), ← h, smul_zero]
  · exact key c hT

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The singular pushforward is zero unless `T` is normal and `dsupport T` is a compact subset of
`Ω`. -/
theorem singularPushforward_of_not_isNormal_and_isCompact_and_subset
    (h : ¬(IsNormal T ∧ IsCompact (dsupport T) ∧ dsupport T ⊆ Ω)) :
    (singularPushforward T fs : 𝓓(Ω', E' [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ) = 0 :=
  singularPushforward_eq_of_tendsto
    (by simp [lipschitzPushforward_of_not_isNormal_and_isCompact_and_subset h])

end Limit

end Distribution

namespace TauCeti.IsLipschitzTruncation

open Distribution

variable {E E' F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Opens E} {Ω' : Opens E'}
  {k : ℕ} [CompleteSpace F] {f : E → E'} {fs : ℝ → E → E'} {u : E → ℝ} {σ : E → ℝ≥0∞}

section Limit

variable {T : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ} {fs' : ℝ → E → E'}

variable (h : IsLipschitzTruncation u σ f fs)
include h

/-- The difference of two pushforwards along maps which agree with `f` on `{m ≤ u}`. -/
private theorem mass_sub_le_two_mul (h' : IsLipschitzTruncation u σ f fs') {m₁ m₂ m : ℝ}
    (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₁m : m₁ ≤ m) (h₂m : m₂ ≤ m) :
    mass (lipschitzPushforward T (fs m₁) - lipschitzPushforward T (fs' m₂) :
        𝓓(Ω', E' [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ) ≤
      2 * ∫⁻ x in (↑) ⁻¹' {x : E | u x ≤ m}, σ x ^ k ∂massMeasure T := by
  choose ρ₁ hρ₁ hf₁ using h.exists_lipschitzOnWith m₁ h₁
  choose ρ₂ hρ₂ hf₂ using h'.exists_lipschitzOnWith m₂ h₂
  refine (mass_lipschitzPushforward_sub_le_setLIntegral (B := {x : E | u x ≤ m})
    (fun x _ ↦ hf₁ x) (fun x _ ↦ hf₂ x) (isClosed_le h.continuous_u continuous_const)
      fun x hx ↦ ?_).trans ?_
  · have hx' : m ≤ u x := (not_le.1 hx.2).le
    rw [h.eqOn m₁ h₁ (h₁m.trans hx'), h'.eqOn m₂ h₂ (h₂m.trans hx')]
  · rw [← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
    gcongr with x
    rw [two_mul]
    gcongr
    exacts [hρ₁ x, hρ₂ x]

/-- `M(fₘ# T) ≤ ∫ σ ^ k d‖T‖`, uniformly in the truncation. -/
theorem mass_lipschitzPushforward_le {m : ℝ} (hm : 0 < m) :
    mass (lipschitzPushforward T (fs m) : 𝓓(Ω', E' [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ) ≤
      ∫⁻ x, σ x ^ k ∂massMeasure T := by
  choose ρ hρ hf using h.exists_lipschitzOnWith m hm
  refine (mass_lipschitzPushforward_le_lintegral fun x _ ↦ hf x).trans ?_
  gcongr with x
  exact hρ x

/-- **The mass of the pushforward along a singular map**: `M(f_# T) ≤ ∫ σ ^ k d‖T‖`. If the limit
defining the pushforward does not exist, the left-hand side is zero. -/
theorem mass_singularPushforward_le :
    mass (singularPushforward T fs : 𝓓(Ω', E' [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ) ≤
      ∫⁻ x, σ x ^ k ∂massMeasure T := by
  obtain h0 | hlim := singularPushforward_eq_zero_or_tendsto_mass_sub (Ω' := Ω') T fs
  · simp [h0]
  · exact (mass_le_liminf (fs := fun m ↦ ⇑(lipschitzPushforward T (fs m) :
      𝓓(Ω', E' [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ)) (tendsto_apply_of_tendsto_mass_sub hlim)).trans
        (liminf_le_of_frequently_le' (eventually_nhdsWithin_of_forall fun _ hm ↦
          h.mass_lipschitzPushforward_le hm).frequently)

variable (h0 : ∀ᵐ x : Ω ∂massMeasure T, 0 < u x) (hσ : ∫⁻ x, σ x ^ k ∂massMeasure T ≠ ⊤)
include h0 hσ

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [CompleteSpace F] in
/-- The integrals of `σ ^ k` over the sets `{u ≤ m}` tend to zero as `m → 0`. -/
private theorem tendsto_setLIntegral :
    Tendsto (fun m : ℝ ↦ ∫⁻ x in (↑) ⁻¹' {x : E | u x ≤ m}, σ x ^ k ∂massMeasure T)
      (𝓝[>] 0) (𝓝 0) :=
  TauCeti.tendsto_setLIntegral_sublevel_nhdsGT_of_ae_lt
    ⟨1, one_pos, ne_top_of_le_ne_top hσ (setLIntegral_le_lintegral _ _)⟩
    (h.continuous_u.comp continuous_subtypeVal).measurable.aemeasurable h0

/-- There is a limit in mass, with a rate. -/
private theorem exists_forall_mass_sub_le : ∃ P : 𝓓(Ω', E' [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ,
    (∀ m > 0, mass (P - lipschitzPushforward T (fs m) : 𝓓(Ω', E' [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ) ≤
      2 * ∫⁻ x in (↑) ⁻¹' {x : E | u x ≤ m}, σ x ^ k ∂massMeasure T) ∧
    Tendsto (fun m ↦ mass (P - lipschitzPushforward T (fs m) :
      𝓓(Ω', E' [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ)) (𝓝[>] 0) (𝓝 0) := by
  -- A weak limit along an ultrafilter is a limit in mass, by lower semicontinuity.
  let l : Ultrafilter ℝ := Ultrafilter.of (𝓝[>] 0)
  have hl : (l : Filter ℝ) ≤ 𝓝[>] 0 := Ultrafilter.of_le _
  obtain ⟨P, hP⟩ := exists_tendsto_ultrafilter_of_mass_le
    (S := fun m ↦ (lipschitzPushforward T (fs m) : 𝓓(Ω', E' [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ)) l hσ
      (hl (eventually_nhdsWithin_of_forall fun m hm ↦ h.mass_lipschitzPushforward_le hm))
  have hrate (m : ℝ) (hm : 0 < m) : mass (P - lipschitzPushforward T (fs m) :
      𝓓(Ω', E' [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ) ≤
        2 * ∫⁻ x in (↑) ⁻¹' {x : E | u x ≤ m}, σ x ^ k ∂massMeasure T := by
    refine (mass_le_liminf (l := (l : Filter ℝ)) (fs := fun m' ↦ ⇑(lipschitzPushforward T (fs m') -
      lipschitzPushforward T (fs m) : 𝓓(Ω', E' [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ)) fun ω ↦ ?_).trans ?_
    · simpa using (hP ω).sub_const (lipschitzPushforward T (fs m) ω)
    · refine liminf_le_of_frequently_le' (Eventually.frequently (hl ?_))
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iic_mem_nhds hm)] with m' hm' hle
      exact h.mass_sub_le_two_mul h hm' hm hle le_rfl
  refine ⟨P, hrate, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
    (Eventually.of_forall fun _ ↦ zero_le) (eventually_nhdsWithin_of_forall hrate)
  have hlim := ENNReal.Tendsto.const_mul (h.tendsto_setLIntegral h0 hσ)
    (Or.inr (ENNReal.ofNat_ne_top (n := 2)))
  rwa [mul_zero] at hlim

/-- **The rate of convergence in mass** of the pushforwards along the truncations:
`M(f_# T - fₘ# T) ≤ 2 ∫_{u ≤ m} σ ^ k d‖T‖`. -/
theorem mass_singularPushforward_sub_le {m : ℝ} (hm : 0 < m) :
    mass (singularPushforward T fs - lipschitzPushforward T (fs m) :
        𝓓(Ω', E' [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ) ≤
      2 * ∫⁻ x in (↑) ⁻¹' {x : E | u x ≤ m}, σ x ^ k ∂massMeasure T := by
  obtain ⟨P, hP, hlim⟩ := h.exists_forall_mass_sub_le (Ω' := Ω') h0 hσ
  rw [singularPushforward_eq_of_tendsto hlim]
  exact hP m hm

/-- **Convergence in mass** of the pushforwards along the truncations. -/
theorem tendsto_mass_singularPushforward_sub :
    Tendsto (fun m ↦ mass (singularPushforward T fs - lipschitzPushforward T (fs m) :
      𝓓(Ω', E' [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨P, -, hlim⟩ := h.exists_forall_mass_sub_le (Ω' := Ω') h0 hσ
  rwa [singularPushforward_eq_of_tendsto hlim]

/-- Weak convergence of the pushforwards along the truncations. -/
theorem tendsto_lipschitzPushforward_apply (ω : 𝓓(Ω', E' [⋀^Fin k]→L[ℝ] F)) :
    Tendsto (fun m ↦ lipschitzPushforward T (fs m) ω) (𝓝[>] 0)
      (𝓝 (singularPushforward T fs ω)) :=
  tendsto_apply_of_tendsto_mass_sub (h.tendsto_mass_singularPushforward_sub h0 hσ) ω

/-- Two families of truncations of `f` with the same `u` and `σ` give the same pushforward. -/
private theorem singularPushforward_eq_of_same_bounds (h' : IsLipschitzTruncation u σ f fs') :
    (singularPushforward T fs : 𝓓(Ω', E' [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ) =
      singularPushforward T fs' := by
  -- The pushforwards along the truncations `fs m` also converge to the limit for `fs'`.
  have hlim : Tendsto (fun m ↦ mass (singularPushforward T fs' - lipschitzPushforward T (fs' m) :
      𝓓(Ω', E' [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ) +
        2 * ∫⁻ x in (↑) ⁻¹' {x : E | u x ≤ m}, σ x ^ k ∂massMeasure T) (𝓝[>] 0) (𝓝 0) := by
    have := (h'.tendsto_mass_singularPushforward_sub (Ω' := Ω') h0 hσ).add
      (ENNReal.Tendsto.const_mul (h.tendsto_setLIntegral h0 hσ)
        (Or.inr (ENNReal.ofNat_ne_top (n := 2))))
    rwa [mul_zero, add_zero] at this
  refine singularPushforward_eq_of_tendsto (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hlim (Eventually.of_forall fun _ ↦ zero_le)
      (eventually_nhdsWithin_of_forall fun m hm ↦ ?_))
  rw [← sub_add_sub_cancel _ (lipschitzPushforward T (fs' m))]
  exact mass_add_le.trans (add_le_add_right (h'.mass_sub_le_two_mul h hm hm le_rfl le_rfl) _)

omit h0 hσ in
/-- **The pushforward along a singular map does not depend on the truncations**: two families of
truncations of `f`, with their own functions `u`, `u'` and bounds `σ`, `σ'`, give the same
pushforward, if the mass measure of `T` does not charge `{u ≤ 0}` and `{u' ≤ 0}`, the integrals of
`σ ^ k` and `σ' ^ k` are finite, and `σ` is measurable for the mass measure. -/
theorem singularPushforward_eq {u' : E → ℝ} {σ' : E → ℝ≥0∞}
    (h' : IsLipschitzTruncation u' σ' f fs') (hσm : AEMeasurable (fun x : Ω ↦ σ x) (massMeasure T))
    (h0 : ∀ᵐ x : Ω ∂massMeasure T, 0 < u x) (hσ : ∫⁻ x, σ x ^ k ∂massMeasure T ≠ ⊤)
    (h0' : ∀ᵐ x : Ω ∂massMeasure T, 0 < u' x) (hσ' : ∫⁻ x, σ' x ^ k ∂massMeasure T ≠ ⊤) :
    (singularPushforward T fs : 𝓓(Ω', E' [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ) =
      singularPushforward T fs' := by
  have hu := h.continuous_u.min h'.continuous_u
  refine (h.mono hu (fun _ ↦ min_le_left _ _) le_sup_left).singularPushforward_eq_of_same_bounds
    ?_ ?_ (h'.mono hu (fun _ ↦ min_le_right _ _) le_sup_right)
  · filter_upwards [h0, h0'] with x hx hx' using lt_min hx hx'
  · refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hσ, hσ'⟩) ?_
    rw [← lintegral_add_left' (hσm.pow_const k)]
    refine lintegral_mono fun x ↦ ?_
    rcases le_total (σ x) (σ' x) with hx | hx
    · simp [hx]
    · simp [hx]

/-- **The support of the pushforward along a singular map** lies in the closure of the image of the
part of the support off the singular set. -/
theorem dsupport_singularPushforward_subset :
    dsupport (singularPushforward T fs : 𝓓(Ω', E' [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ) ⊆
      closure (f '' {x ∈ dsupport T | 0 < u x}) := by
  have hvan : IsVanishingOn (singularPushforward T fs : 𝓓(Ω', E' [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ)
      (closure (f '' {x ∈ dsupport T | 0 < u x}))ᶜ := by
    intro ω hω
    have hbound (m : ℝ) (hm : 0 < m) : ‖lipschitzPushforward T (fs m) ω‖ₑ ≤
        (∫⁻ x in (↑) ⁻¹' {x : E | u x ≤ m}, σ x ^ k ∂massMeasure T) *
          ‖ω.toBoundedContinuousFunction‖ₑ := by
      choose ρ hρ hf using h.exists_lipschitzOnWith m hm
      refine (enorm_lipschitzPushforward_apply_le_setLIntegral (fun x _ ↦ hf x)
        (isClosed_le h.continuous_u continuous_const) (B := {x : E | u x ≤ m})
          fun x hx hxω ↦ ?_).trans ?_
      · have hx' : m < u x := not_le.1 hx.2
        rw [h.eqOn m hm hx'.le] at hxω
        exact hω hxω (subset_closure ⟨x, ⟨hx.1, hm.trans hx'⟩, rfl⟩)
      · gcongr with x
        exact hρ x
    refine tendsto_nhds_unique (h.tendsto_lipschitzPushforward_apply h0 hσ ω)
      (tendsto_zero_iff_eNorm_tendsto_zero.2 ?_)
    have hlim := ENNReal.Tendsto.mul_const (h.tendsto_setLIntegral h0 hσ)
      (Or.inr (eNorm_ne_top (x := ω.toBoundedContinuousFunction)))
    rw [zero_mul] at hlim
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ ↦ zero_le) (eventually_nhdsWithin_of_forall hbound)
  exact hvan.dsupport_subset isClosed_closure

omit h0 hσ in
/-- The singular pushforward is additive, for normal currents with compact supports in `Ω` whose
mass measures do not charge `{u ≤ 0}` and have finite integrals of `σ ^ k`. -/
theorem singularPushforward_add {S : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ} (hT : IsNormal T)
    (hS : IsNormal S) (hTc : IsCompact (dsupport T)) (hSc : IsCompact (dsupport S))
    (hTΩ : dsupport T ⊆ Ω) (hSΩ : dsupport S ⊆ Ω)
    (hT0 : ∀ᵐ x : Ω ∂massMeasure T, 0 < u x) (hTσ : ∫⁻ x, σ x ^ k ∂massMeasure T ≠ ⊤)
    (hS0 : ∀ᵐ x : Ω ∂massMeasure S, 0 < u x) (hSσ : ∫⁻ x, σ x ^ k ∂massMeasure S ≠ ⊤) :
    (singularPushforward (T + S) fs : 𝓓(Ω', E' [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ) =
      singularPushforward T fs + singularPushforward S fs := by
  have hlim := (h.tendsto_mass_singularPushforward_sub (Ω' := Ω') hT0 hTσ).add
    (h.tendsto_mass_singularPushforward_sub (Ω' := Ω') hS0 hSσ)
  rw [add_zero] at hlim
  refine singularPushforward_eq_of_tendsto (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hlim (Eventually.of_forall fun _ ↦ zero_le)
      (eventually_nhdsWithin_of_forall fun m hm ↦ ?_))
  obtain ⟨L, U, hU, hL⟩ := h.exists_mem_nhdsSet_lipschitzOnWith hm (hTc.union hSc)
  rw [lipschitzPushforward_add hT hS hTc hSc hTΩ hSΩ hL (nhdsSet_mono subset_union_left hU)
    (nhdsSet_mono subset_union_right hU), add_sub_add_comm]
  exact mass_add_le

end Limit

section Homotopy

variable {f₀ : E → E'} {A : ℝ≥0} {Z : Set E'}

/-- **The pushforward along a singular map commutes with the boundary**: `∂ (f_# T) = f_# (∂ T)` for
a normal `(k + 1)`-current `T` with compact support in `Ω`, if the mass measures of `T` and `∂T` do
not charge the singular set `{u ≤ 0}`, and `∫ σ ^ (k + 1) d‖T‖` and `∫ σ ^ k d‖∂T‖` are finite. -/
theorem singularPushforward_comp_extDerivCLM (h : IsLipschitzTruncation u σ f fs)
    {T : 𝓓(Ω, E [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] ℝ} (hT : IsNormal T)
    (hKc : IsCompact (dsupport T)) (hKΩ : dsupport T ⊆ Ω)
    (h0 : ∀ᵐ x : Ω ∂massMeasure T, 0 < u x) (hσ : ∫⁻ x, σ x ^ (k + 1) ∂massMeasure T ≠ ⊤)
    (h0' : ∀ᵐ x : Ω ∂massMeasure (T ∘L extDerivCLM), 0 < u x)
    (hσ' : ∫⁻ x, σ x ^ k ∂massMeasure (T ∘L extDerivCLM) ≠ ⊤) :
    (singularPushforward T fs : 𝓓(Ω', E' [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] ℝ) ∘L extDerivCLM =
      singularPushforward (T ∘L extDerivCLM) fs := by
  ext ω
  refine tendsto_nhds_unique ((h.tendsto_lipschitzPushforward_apply h0 hσ (extDerivCLM ω)).congr'
    (eventually_nhdsWithin_of_forall fun m hm ↦ ?_))
      (h.tendsto_lipschitzPushforward_apply h0' hσ' ω)
  obtain ⟨L, U, hU, hL⟩ := h.exists_mem_nhdsSet_lipschitzOnWith hm hKc
  exact congr($(lipschitzPushforward_comp_extDerivCLM hT hKc hKΩ hL hU) ω)

/-- The boundaries of the pushforwards along the truncations have mass at most `∫ σ ^ k d‖∂T‖`. -/
private theorem mass_lipschitzPushforward_comp_extDerivCLM_le (h : IsLipschitzTruncation u σ f fs)
    {T : 𝓓(Ω, E [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] ℝ} {m : ℝ} (hm : 0 < m) :
    mass ((lipschitzPushforward T (fs m) :
        𝓓(Ω', E' [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] ℝ) ∘L extDerivCLM) ≤
      ∫⁻ x, σ x ^ k ∂massMeasure (T ∘L extDerivCLM) := by
  by_cases hTK : IsNormal T ∧ IsCompact (dsupport T) ∧ dsupport T ⊆ Ω
  · obtain ⟨L, U, hU, hL⟩ := h.exists_mem_nhdsSet_lipschitzOnWith hm hTK.2.1
    rw [lipschitzPushforward_comp_extDerivCLM hTK.1 hTK.2.1 hTK.2.2 hL hU]
    exact h.mass_lipschitzPushforward_le hm
  · simp [lipschitzPushforward_of_not_isNormal_and_isCompact_and_subset hTK]

/-- **The mass of the boundary of the pushforward along a singular map**:
`M(∂ (f_# T)) ≤ ∫ σ ^ k d‖∂T‖` for a `(k + 1)`-current `T`. -/
theorem mass_singularPushforward_comp_extDerivCLM_le (h : IsLipschitzTruncation u σ f fs)
    {T : 𝓓(Ω, E [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] ℝ} :
    mass ((singularPushforward T fs :
        𝓓(Ω', E' [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] ℝ) ∘L extDerivCLM) ≤
      ∫⁻ x, σ x ^ k ∂massMeasure (T ∘L extDerivCLM) := by
  obtain h0 | hlim := singularPushforward_eq_zero_or_tendsto_mass_sub (Ω' := Ω') T fs
  · simp [h0]
  · exact (mass_le_liminf (fs := fun m ↦ ⇑((lipschitzPushforward T (fs m) :
      𝓓(Ω', E' [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] ℝ) ∘L extDerivCLM)) fun ω ↦
        tendsto_apply_of_tendsto_mass_sub hlim (extDerivCLM ω)).trans
          (liminf_le_of_frequently_le' (eventually_nhdsWithin_of_forall fun _ hm ↦
            h.mass_lipschitzPushforward_comp_extDerivCLM_le hm).frequently)

/-- The pushforward of a `(k + 1)`-current along a singular map is normal if `∫ σ ^ k d‖∂T‖ < ∞`.
-/
theorem isNormal_singularPushforward (h : IsLipschitzTruncation u σ f fs)
    {T : 𝓓(Ω, E [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] ℝ}
    (hσ' : ∫⁻ x, σ x ^ k ∂massMeasure (T ∘L extDerivCLM) ≠ ⊤) :
    IsNormal (singularPushforward T fs : 𝓓(Ω', E' [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] ℝ) := by
  refine isNormal_succ_iff.2
    ⟨?_, ne_top_of_le_ne_top hσ' h.mass_singularPushforward_comp_extDerivCLM_le⟩
  obtain h0 | hlim := singularPushforward_eq_zero_or_tendsto_mass_sub (Ω' := Ω') T fs
  · simp [h0]
  by_cases hTK : IsNormal T ∧ IsCompact (dsupport T) ∧ dsupport T ⊆ Ω
  swap
  · simp [singularPushforward_of_not_isNormal_and_isCompact_and_subset hTK]
  -- Some truncation has a pushforward at finite mass from the limit.
  obtain ⟨m, hm1, hm⟩ := ((hlim.eventually_lt_const one_pos).and self_mem_nhdsWithin).exists
  obtain ⟨L, U, hU, hL⟩ := h.exists_mem_nhdsSet_lipschitzOnWith hm hTK.2.1
  rw [← sub_add_cancel (singularPushforward T fs) (lipschitzPushforward T (fs m))]
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hm1.ne_top,
    (isNormal_lipschitzPushforward hTK.1 hTK.2.1 hTK.2.2 hL hU).mass_ne_top⟩) mass_add_le

/-- The pushforward of a `0`-current of finite mass along a singular map is normal. -/
theorem isNormal_singularPushforward_finZero (h : IsLipschitzTruncation u σ f fs)
    {T : 𝓓(Ω, E [⋀^Fin 0]→L[ℝ] F) →L[ℝ] ℝ} (hT : mass T ≠ ⊤) :
    IsNormal (singularPushforward T fs : 𝓓(Ω', E' [⋀^Fin 0]→L[ℝ] F) →L[ℝ] ℝ) := by
  refine isNormal_finZero_iff.2 (ne_top_of_le_ne_top hT (h.mass_singularPushforward_le.trans ?_))
  simpa using massMeasure_le_mass (T := T) univ

/-- The homotopy decomposition for one of the truncations. -/
private theorem exists_lipschitzPushforward_sub_eq_add (h : IsLipschitzTruncation u σ f fs)
    {T : 𝓓(Ω, E [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] ℝ} (hT : IsNormal T)
    (hf₀ : ∀ x ∈ dsupport T, ∃ r : ℝ≥0, (r : ℝ≥0∞) ≤ σ x ∧
      ∀ L : ℝ≥0, r < L → ∃ V ∈ 𝓝 x, LipschitzOnWith L f₀ V) {m : ℝ} (hm : 0 < m)
    (hA : ∀ x ∈ dsupport T, ‖fs m x - f₀ x‖ₑ ≤ A)
    (hfZ : ∀ x ∈ dsupport T, segment ℝ (f₀ x) (fs m x) ⊆ Z) :
    ∃ (R : 𝓓(Ω', E' [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] ℝ)
      (S : 𝓓(Ω', E' [⋀^Fin (k + 2)]→L[ℝ] F) →L[ℝ] ℝ), dsupport R ⊆ Z ∧ dsupport S ⊆ Z ∧
        lipschitzPushforward T (fs m) - lipschitzPushforward T f₀ = R + S ∘L extDerivCLM ∧
        mass R ≤ A * ∫⁻ x, σ x ^ k ∂massMeasure (T ∘L extDerivCLM) ∧
        mass S ≤ A * ∫⁻ x, σ x ^ (k + 1) ∂massMeasure T := by
  choose ρ hρ hf using h.exists_lipschitzOnWith m hm
  choose! ρ₀ hρ₀ hf₀ using hf₀
  obtain ⟨R, S, -, -, hRs, hSs, heq, hR, hS⟩ :=
    exists_lipschitzPushforward_sub_eq_add_comp_extDerivCLM (Ω' := Ω') (T := T)
      (ρ := fun x ↦ max (ρ₀ x) (ρ x)) (f := f₀) (g := fs m)
      (fun x hx L hL ↦ hf₀ x hx L ((le_max_left _ _).trans_lt hL))
      (fun x _ L hL ↦ hf x L ((le_max_right _ _).trans_lt hL))
  have hsub : (⋃ x ∈ dsupport T, segment ℝ (f₀ x) (fs m x)) ⊆ Z := iUnion₂_subset hfZ
  have hbound {i j : ℕ} {T' : 𝓓(Ω, E [⋀^Fin i]→L[ℝ] F) →L[ℝ] ℝ} (hT' : IsNormal T')
      (hTT' : dsupport T' ⊆ dsupport T) :
      ∫⁻ x, ‖fs m x - f₀ x‖ₑ * ((max (ρ₀ x) (ρ x) : ℝ≥0) : ℝ≥0∞) ^ j ∂massMeasure T' ≤
        A * ∫⁻ x, σ x ^ j ∂massMeasure T' := by
    rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_mem_dsupport_massMeasure hT'.isLocallyNormal.hasLocallyFiniteMass]
      with x hx
    gcongr
    · exact hA x (hTT' hx)
    · rw [ENNReal.coe_max]
      exact max_le (hρ₀ x (hTT' hx)) (hρ x)
  exact ⟨R, S, hRs.trans hsub, hSs.trans hsub, heq,
    hR.trans (hbound hT.comp_extDerivCLM (dsupport_comp_extDerivCLM_subset T)),
    hS.trans (hbound hT subset_rfl)⟩

/-- **The homotopy decomposition for the pushforward along a singular map**: let `T` be a
`(k + 1)`-current whose mass measure does not charge the singular set, with
`∫ σ ^ (k + 1) d‖T‖` and `∫ σ ^ k d‖∂T‖` finite, and let `f₀` be a map with local Lipschitz
constants at most `σ` on the support, at distance at most `A` from all the truncations `fs m`. Then
`f_# T - f₀_# T = R + ∂ S` for normal currents `R` and `S` with `M(R) ≤ A ∫ σ ^ k d‖∂ T‖` and
`M(S) ≤ A ∫ σ ^ (k + 1) d‖T‖`, supported in any closed set which contains the segments from `f₀ x`
to `fs m x` for all `m` and all `x` in the support. The pushforwards are zero unless `T` is normal
with compact support in `Ω`. -/
theorem exists_singularPushforward_sub_eq_add_comp_extDerivCLM
    (h : IsLipschitzTruncation u σ f fs) {T : 𝓓(Ω, E [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] ℝ}
    (h0 : ∀ᵐ x : Ω ∂massMeasure T, 0 < u x) (hσ : ∫⁻ x, σ x ^ (k + 1) ∂massMeasure T ≠ ⊤)
    (hσ' : ∫⁻ x, σ x ^ k ∂massMeasure (T ∘L extDerivCLM) ≠ ⊤)
    (hf₀ : ∀ x ∈ dsupport T, ∃ r : ℝ≥0, (r : ℝ≥0∞) ≤ σ x ∧
      ∀ L : ℝ≥0, r < L → ∃ V ∈ 𝓝 x, LipschitzOnWith L f₀ V)
    (hA : ∀ m > 0, ∀ x ∈ dsupport T, ‖fs m x - f₀ x‖ₑ ≤ A) (hZ : IsClosed Z)
    (hfZ : ∀ m > 0, ∀ x ∈ dsupport T, segment ℝ (f₀ x) (fs m x) ⊆ Z) :
    ∃ (R : 𝓓(Ω', E' [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] ℝ)
      (S : 𝓓(Ω', E' [⋀^Fin (k + 2)]→L[ℝ] F) →L[ℝ] ℝ),
      IsNormal R ∧ IsNormal S ∧ dsupport R ⊆ Z ∧ dsupport S ⊆ Z ∧
        singularPushforward T fs - lipschitzPushforward T f₀ = R + S ∘L extDerivCLM ∧
        mass R ≤ A * ∫⁻ x, σ x ^ k ∂massMeasure (T ∘L extDerivCLM) ∧
        mass S ≤ A * ∫⁻ x, σ x ^ (k + 1) ∂massMeasure T := by
  by_cases hTK : IsNormal T ∧ IsCompact (dsupport T) ∧ dsupport T ⊆ Ω
  swap
  · exact ⟨0, 0, isNormal_zero, isNormal_zero, by simp [dsupport_zero], by simp [dsupport_zero],
      by simp [singularPushforward_of_not_isNormal_and_isCompact_and_subset hTK,
        lipschitzPushforward_of_not_isNormal_and_isCompact_and_subset hTK],
      by simp, by simp⟩
  obtain ⟨hT, hKc, hKΩ⟩ := hTK
  choose! R S hRs hSs heq hR hS using fun m (hm : 0 < m) ↦
    h.exists_lipschitzPushforward_sub_eq_add (Ω' := Ω') hT hf₀ hm (hA m hm) (hfZ m hm)
  have hpos : ∀ᶠ m in 𝓝[>] (0 : ℝ), 0 < m := self_mem_nhdsWithin
  have hRlim := limsup_le_of_le (h := hpos.mono hR)
  have hSlim := limsup_le_of_le (h := hpos.mono hS)
  obtain ⟨L, U, hU, hL⟩ := hKc.exists_mem_nhdsSet_lipschitzOnWith (f := f₀) fun x hx ↦
    let ⟨r, _, hr⟩ := hf₀ x hx
    ⟨r + 1, hr _ (lt_add_one r)⟩
  obtain ⟨R', S', hRn, hSn, hR'Z, hS'Z, heq', hmR, hmS⟩ :=
    ((h.isNormal_singularPushforward (Ω' := Ω') hσ').sub
      (isNormal_lipschitzPushforward hT hKc hKΩ hL hU)).exists_eq_add_comp_extDerivCLM_of_tendsto
        (P := fun m ↦ lipschitzPushforward T (fs m) - lipschitzPushforward T f₀)
        (fun ω ↦ by simpa using (h.tendsto_lipschitzPushforward_apply h0 hσ ω).sub_const _)
        (hpos.mono heq)
        (ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.coe_ne_top (r := A)) hσ') hRlim)
        (ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.coe_ne_top (r := A)) hσ) hSlim) hZ
        (fun δ hδ ↦ hpos.mono fun m hm ↦ (hRs m hm).trans (Metric.self_subset_thickening hδ _))
        fun δ hδ ↦ hpos.mono fun m hm ↦ (hSs m hm).trans (Metric.self_subset_thickening hδ _)
  exact ⟨R', S', hRn, hSn, hR'Z, hS'Z, heq', hmR.trans hRlim, hmS.trans hSlim⟩

/-- **The homotopy decomposition for the pushforward of a `0`-current along a singular map**: let
`T` be a `0`-current whose mass measure does not charge the singular set, and let `f₀` be a map
which is Lipschitz near every point of the support, at distance at most `A` from all the truncations
`fs m`. Then `f_# T - f₀_# T = ∂ S` for a normal current `S` with `M(S) ≤ A M(T)`, supported in any
closed set which contains the segments from `f₀ x` to `fs m x` for all `m` and all `x` in the
support. The pushforwards are zero unless `T` is normal with compact support in `Ω`. -/
theorem exists_singularPushforward_sub_finZero_eq_comp_extDerivCLM
    (h : IsLipschitzTruncation u σ f fs) {T : 𝓓(Ω, E [⋀^Fin 0]→L[ℝ] F) →L[ℝ] ℝ}
    (h0 : ∀ᵐ x : Ω ∂massMeasure T, 0 < u x)
    (hf₀ : ∀ x ∈ dsupport T, ∃ L : ℝ≥0, ∃ V ∈ 𝓝 x, LipschitzOnWith L f₀ V)
    (hA : ∀ m > 0, ∀ x ∈ dsupport T, ‖fs m x - f₀ x‖ₑ ≤ A) (hZ : IsClosed Z)
    (hfZ : ∀ m > 0, ∀ x ∈ dsupport T, segment ℝ (f₀ x) (fs m x) ⊆ Z) :
    ∃ S : 𝓓(Ω', E' [⋀^Fin 1]→L[ℝ] F) →L[ℝ] ℝ, IsNormal S ∧ dsupport S ⊆ Z ∧
      singularPushforward T fs - lipschitzPushforward T f₀ = S ∘L extDerivCLM ∧
      mass S ≤ A * mass T := by
  by_cases hTK : IsNormal T ∧ IsCompact (dsupport T) ∧ dsupport T ⊆ Ω
  swap
  · exact ⟨0, isNormal_zero, by simp [dsupport_zero],
      by simp [singularPushforward_of_not_isNormal_and_isCompact_and_subset hTK,
        lipschitzPushforward_of_not_isNormal_and_isCompact_and_subset hTK],
      by simp⟩
  obtain ⟨hT, hKc, hKΩ⟩ := hTK
  have hTf := hT.isLocallyNormal.hasLocallyFiniteMass
  have hσ : ∫⁻ x, σ x ^ 0 ∂massMeasure T ≠ ⊤ := by
    simpa [massMeasure_univ hTf] using hT.mass_ne_top
  have key (m : ℝ) (hm : 0 < m) : ∃ S : 𝓓(Ω', E' [⋀^Fin 1]→L[ℝ] F) →L[ℝ] ℝ, dsupport S ⊆ Z ∧
      lipschitzPushforward T (fs m) - lipschitzPushforward T f₀ = S ∘L extDerivCLM ∧
        mass S ≤ A * mass T := by
    obtain ⟨S, -, hSs, heq, hS⟩ := exists_lipschitzPushforward_sub_finZero_eq_comp_extDerivCLM
      (Ω' := Ω') (T := T) hf₀ fun x _ ↦
        let ⟨r, _, hr⟩ := h.exists_lipschitzOnWith m hm x
        ⟨r + 1, hr _ (lt_add_one r)⟩
    refine ⟨S, hSs.trans (iUnion₂_subset (hfZ m hm)), heq, hS.trans ?_⟩
    rw [← massMeasure_univ hTf, ← lintegral_const]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_mem_dsupport_massMeasure hTf] with x hx using hA m hm x hx
  choose! S hSs heq hS using key
  have hpos : ∀ᶠ m in 𝓝[>] (0 : ℝ), 0 < m := self_mem_nhdsWithin
  have hSlim := limsup_le_of_le (h := hpos.mono hS)
  obtain ⟨L, U, hU, hL⟩ := hKc.exists_mem_nhdsSet_lipschitzOnWith hf₀
  obtain ⟨S', hSn, hS'Z, heq', hmS⟩ :=
    ((h.isNormal_singularPushforward_finZero (Ω' := Ω') hT.mass_ne_top).sub
      (isNormal_lipschitzPushforward hT hKc hKΩ hL hU)).exists_eq_comp_extDerivCLM_of_tendsto
      (P := fun m ↦ lipschitzPushforward T (fs m) - lipschitzPushforward T f₀)
      (fun ω ↦ by simpa using (h.tendsto_lipschitzPushforward_apply h0 hσ ω).sub_const _)
      (hpos.mono heq)
      (ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.coe_ne_top (r := A)) hT.mass_ne_top) hSlim)
      hZ fun δ hδ ↦ hpos.mono fun m hm ↦ (hSs m hm).trans (Metric.self_subset_thickening hδ _)
  exact ⟨S', hSn, hS'Z, heq', hmS.trans hSlim⟩

end Homotopy

end TauCeti.IsLipschitzTruncation
