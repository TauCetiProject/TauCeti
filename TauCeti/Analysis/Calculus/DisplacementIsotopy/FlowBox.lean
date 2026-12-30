/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.DisplacementIsotopy.Suspension
public import TauCeti.Dynamics.Flow.TimeDependent.FlowBox
import TauCeti.Analysis.Calculus.DisplacementIsotopy.Bounds

/-!
# Steering a time-dependent flow across a slab

Let `v` be a jointly `C¹` time-dependent vector field on a Banach space `E` whose suspension
`(τ, y) ↦ (1, v τ y)` is globally Lipschitz, with time-dependent flow `φ`, and let
`Ψ (τ, z) = (τ, φ(τ₀, τ) z)` be its flow box based at `τ₀` (`TauCeti.timeDependentFlowBox`). In
the coordinates of `Ψ` the suspension of `v` is the constant field `(1, 0)`. Steering that constant
field by the displacement isotopy `h_τ z = z + ρ(τ) • (h z - z)` of a map `h` close to the
identity, as in `TauCeti.Analysis.Calculus.DisplacementIsotopy.Suspension`, and carrying the result
back through `Ψ` gives the **steered field**

`v' = Ψ_* Z`, `v' τ y = v τ y + Dφ(τ₀, τ)(z) (Z_τ z)` with `z = φ(τ, τ₀) y`

(`TauCeti.timeDependentFlowBoxPushforward` of the generator `TauCeti.displacementIsotopyGenerator`).
Its suspension still advances the time coordinate at unit speed. It agrees with `v` outside the open
slab `τ₀ < τ < τ₁` when `ρ` is constant on each side of it
(`TauCeti.timeDependentFlowBoxPushforward_displacementIsotopyGenerator_of_notMem_Ioo`). Its integral
curves include the images `t ↦ (t, φ(τ₀, t) (h_t w))` of the tracks of the isotopy
(`TauCeti.isIntegralCurve_timeDependentFlowBoxPushforward_displacementIsotopyGenerator`), and for a
cutoff with `ρ τ₀ = 0` and `ρ τ₁ = 1` its transit map from the level `τ₀` to the level `τ₁` is
`φ(τ₀, τ₁) ∘ h`, where that of `v` is `φ(τ₀, τ₁)`
(`IsIntegralCurveOn.apply_add_sub_eq_timeDependentFlow_of_displacementIsotopyGenerator`).

So a prescribed endpoint map `h` close to the identity, inserted before the flow of `v` across a
slab of regular levels, is realized by a modification of `v` supported in that slab. The steered
field is as regular as its ingredients: `TauCeti.contDiff_timeDependentFlowBoxPushforward` with
`TauCeti.contDiff_displacementIsotopyGenerator` makes it `C^n` for a `C^(n+1)` field `v`, a `C^n`
map `h` and a `C^(n+1)` cutoff `ρ`.

The modification is also small. At a time `τ` it is `v' τ - v τ = G ∘ φ(τ, τ₀)` with
`G z = Dφ(τ₀, τ)(z) (Z_τ z)`, and the generator `Z_τ` is bounded by `|ρ'(τ)| ε` and
`|ρ'(τ)| c / (1 - c)`-Lipschitz when the displacement `h - id` is bounded by `ε` and
`c`-Lipschitz. The derivatives of the time maps are bounded by `exp (K |τ - τ₀|)`
(`TauCeti.norm_fderiv_timeDependentFlow_le`), and the second derivative of `φ(τ₀, τ)` is bounded
on a compact set containing the support of `h - id`. So, uniformly over all such `h` with support
in a fixed compact set and over the times of a compact set, `v'` is `C¹`-close to `v`: its
difference from `v` is at most `C ε`, and the derivative of that difference is at most
`C (ε + c / (1 - c))`, for a constant `C` depending only on `v`, `ρ` and the two compact sets
(`TauCeti.exists_forall_norm_timeDependentFlowBoxPushforward_displacementIsotopyGenerator_sub_le`).

The same holds in `C^n` for a jointly `C^(n+1)` field `v`, with derivatives taken jointly in the
time and the point, as the `C^n` size of a modification of a field on the slab requires. Fix
`c < 1`, a `C^(n+1)` cutoff `ρ` whose derivatives of orders `0` to `n + 1` are bounded, and a
bound `M`. If the derivatives of `h - id` of orders `0` to `n` are bounded by `ε ≤ M`, those of
`(τ, y) ↦ v' τ y - v τ y` of orders `0` to `n` are at most `C ε` at the times of a compact set.
Here `C` depends only on `v`, `ρ`, `n`, `c`, `M` and the two compact sets
(`exists_norm_iteratedFDeriv_timeDependentFlowBoxPushforward_displacementIsotopyGenerator_sub_le`).
This combines the joint bound `‖D^j Z‖ ≤ K ε` for `j ≤ n` on `ℝ × E`
(`TauCeti.exists_norm_iteratedFDeriv_displacementIsotopyGenerator_uncurry_le`) with the joint
`C^n` continuity of the pushforward at the zero field: for any jointly `C^n` field `w` whose
slices are supported in `B`, the derivatives of `(τ, y) ↦ (Ψ_* w) τ y - v τ y` up to order `n`
are at most a constant times those of `(τ, z) ↦ w τ z`
(`TauCeti.exists_norm_iteratedFDeriv_timeDependentFlowBoxPushforward_sub_le`).

## Main results

* `TauCeti.timeDependentFlowBoxPushforward_displacementIsotopyGenerator_of_notMem_Ioo`: the
  steered field is `v` outside the open slab.
* `TauCeti.isIntegralCurve_timeDependentFlowBoxPushforward_displacementIsotopyGenerator`: the curves
  `t ↦ (t, φ(τ₀, t) (h_t w))` are integral curves of the steered field.
* `IsIntegralCurveOn.apply_add_sub_eq_timeDependentFlow_of_displacementIsotopyGenerator`: the
  transit map of the steered field across the slab is `φ(τ₀, τ₁) ∘ h`.
* `TauCeti.timeDependentFlow_timeDependentFlowBoxPushforward_displacementIsotopyGenerator`: when the
  steered field has a Lipschitz suspension, its flow from the time `τ₀` is `φ(τ₀, t) ∘ h_t`.
* `TauCeti.tsupport_timeDependentFlowBoxPushforward_displacementIsotopyGenerator_sub_subset`: the
  steering is supported in the tube of orbits of the points moved by `h`.
* `TauCeti.exists_forall_norm_timeDependentFlowBoxPushforward_displacementIsotopyGenerator_sub_le`:
  the steered field is a
  `C¹`-small change of `v` when the displacement `h - id` is small, with Lipschitz constant small,
  and supported in a fixed compact set.
* `exists_norm_iteratedFDeriv_timeDependentFlowBoxPushforward_displacementIsotopyGenerator_sub_le`:
  the steered field is a `C^n`-small change of `v`, jointly in the time and the point, linearly
  in the `C^n` size of the displacement.

## References

* S. Smale, *On gradient dynamical systems*, Ann. of Math. **74** (1961), 199–206 (modifying a
  gradient-like field in a slab of regular levels to achieve transversality).
* M. Audin and M. Damian, *Théorie de Morse et homologie de Floer*, EDP Sciences, 2010,
  Lemme 2.2.8 (perturbing a pseudo-gradient field in a slab of regular levels).
-/

public section

open Set Function TauCeti
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {K : ℝ≥0}
  {v : ℝ → E → E} {hv : LipschitzWith K (timeDependentSuspension v)} {τ₀ : ℝ}
  {h : E → E} {ρ : ℝ → ℝ} {c : ℝ≥0}

/-- **The steered field is `v` outside the slab**: if `ρ` is constant up to `τ₀` and from `τ₁` on,
the pushforward of the generator of the displacement isotopy by the flow box of `v` is `v` at every
time outside the open slab `(τ₀, τ₁)`. -/
theorem TauCeti.timeDependentFlowBoxPushforward_displacementIsotopyGenerator_of_notMem_Ioo
    (hu : LipschitzWith c fun z ↦ h z - z) (hc : c < 1) (hρ : ∀ τ, |ρ τ| ≤ 1) {τ₁ τ : ℝ}
    (hρ₀ : ∀ τ ≤ τ₀, ρ τ = ρ τ₀) (hρ₁ : ∀ τ, τ₁ ≤ τ → ρ τ = ρ τ₁) (hτ : τ ∉ Ioo τ₀ τ₁) :
    timeDependentFlowBoxPushforward hv τ₀ (displacementIsotopyGenerator hu hc hρ) τ = v τ :=
  timeDependentFlowBoxPushforward_of_eq_zero hv τ₀ <|
    displacementIsotopyGenerator_of_notMem_Ioo hu hc hρ hρ₀ hρ₁ hτ

/-- **The tracks of the steered field**: for a jointly `C¹` field `v` and a differentiable `ρ`, the
curve `t ↦ (t, φ(τ₀, t) (h_t w))` is an integral curve of the suspension of the steered field. -/
theorem TauCeti.isIntegralCurve_timeDependentFlowBoxPushforward_displacementIsotopyGenerator
    (hvs : ContDiff ℝ 1 fun p : ℝ × E ↦ v p.1 p.2) (hu : LipschitzWith c fun z ↦ h z - z)
    (hc : c < 1) (hρ : ∀ τ, |ρ τ| ≤ 1) (hρd : Differentiable ℝ ρ) (w : E) :
    IsIntegralCurve (fun t ↦ (t, timeDependentFlow v hv τ₀ t (displacementIsotopy h ρ t w)))
      (fun _ ↦ timeDependentSuspension
        (timeDependentFlowBoxPushforward hv τ₀ (displacementIsotopyGenerator hu hc hρ))) := by
  rw [← isIntegralCurveOn_univ]
  have hΨ := (isIntegralCurveOn_univ.2
    (isIntegralCurve_timeDependentSuspension_displacementIsotopyGenerator hu hc hρ hρd w)
    ).timeDependentFlowBox_comp (hv := hv) (τ₀ := τ₀) hvs
  simpa [Function.comp_def] using hΨ

/-- **The transit map of the steered field across the slab is `φ(τ₀, τ₁) ∘ h`**: for a jointly
`C¹` field `v` and a `C¹` cutoff `ρ` with `ρ τ₀ = 0` and `ρ τ₁ = 1`, `τ₀ ≤ τ₁`, an integral curve
of the suspension of the steered field that is at `(τ₀, y)` at time `a` is at
`(τ₁, φ(τ₀, τ₁) (h y))` at time `a + (τ₁ - τ₀)`. -/
theorem IsIntegralCurveOn.apply_add_sub_eq_timeDependentFlow_of_displacementIsotopyGenerator
    (hvs : ContDiff ℝ 1 fun p : ℝ × E ↦ v p.1 p.2) {hu : LipschitzWith c fun z ↦ h z - z}
    {hc : c < 1} {hρ : ∀ τ, |ρ τ| ≤ 1} (hρc : ContDiff ℝ 1 ρ) {τ₁ : ℝ} (hρ₀ : ρ τ₀ = 0)
    (hρ₁ : ρ τ₁ = 1) (hτ : τ₀ ≤ τ₁) {η : ℝ → ℝ × E} {a : ℝ} {y : E}
    (hη : IsIntegralCurveOn η (fun _ ↦ timeDependentSuspension
      (timeDependentFlowBoxPushforward hv τ₀ (displacementIsotopyGenerator hu hc hρ)))
      (Icc a (a + (τ₁ - τ₀))))
    (ha : η a = (τ₀, y)) :
    η (a + (τ₁ - τ₀)) = (τ₁, timeDependentFlow v hv τ₀ τ₁ (h y)) := by
  -- In flow-box coordinates the curve is an integral curve of the steered constant field.
  have hγ := hη.timeDependentFlowBox_symm_comp hvs
  have hγa : ((timeDependentFlowBox hv τ₀).symm ∘ η) a = (τ₀, y) := by simp [ha]
  have hend := hγ.apply_add_sub_eq_of_displacementIsotopyGenerator hρc hρ₀ hρ₁ hτ hγa
  rw [comp_apply, Homeomorph.symm_apply_eq] at hend
  simpa using hend

namespace TauCeti

/-- **The flow of the steered field** from the base time `τ₀` is `φ(τ₀, t) ∘ h_t`, for a jointly
`C¹` field `v` and a differentiable cutoff `ρ` with `ρ τ₀ = 0`. At a time where `ρ` is one, it is
`φ(τ₀, t) ∘ h`. -/
theorem timeDependentFlow_timeDependentFlowBoxPushforward_displacementIsotopyGenerator
    (hvs : ContDiff ℝ 1 fun p : ℝ × E ↦ v p.1 p.2) (hu : LipschitzWith c fun z ↦ h z - z)
    (hc : c < 1) (hρ : ∀ τ, |ρ τ| ≤ 1) (hρd : Differentiable ℝ ρ) (hρ₀ : ρ τ₀ = 0) {K' : ℝ≥0}
    (hv' : LipschitzWith K' (timeDependentSuspension
      (timeDependentFlowBoxPushforward hv τ₀ (displacementIsotopyGenerator hu hc hρ))))
    (t : ℝ) (z : E) :
    timeDependentFlow _ hv' τ₀ t z = timeDependentFlow v hv τ₀ t (displacementIsotopy h ρ t z) := by
  have hγ := isIntegralCurve_timeDependentFlowBoxPushforward_displacementIsotopyGenerator (hv := hv)
    (τ₀ := τ₀) hvs hu hc hρ hρd z
  have hflow := eq_timeDependentFlow _ hv'
    (y := fun t ↦ timeDependentFlow v hv τ₀ t (displacementIsotopy h ρ t z))
    (fun t ↦ by
      simpa [Function.comp_def] using (hasFDerivAt_snd (𝕜 := ℝ)).comp_hasDerivAt t (hγ t)) τ₀ t
  rw [hflow]
  simp [displacementIsotopy_of_eq_zero hρ₀]

/-- **The support of the steering.** If `ρ` is constant up to `τ₀` and from `τ₁` on, the steered
field differs from `v` only in the tube swept out by the orbits, between the times `τ₀` and `τ₁`, of
the points of the closed support of the displacement `h - id`, when this support is compact. -/
theorem tsupport_timeDependentFlowBoxPushforward_displacementIsotopyGenerator_sub_subset
    (hu : LipschitzWith c fun z ↦ h z - z) (hc : c < 1) (hρ : ∀ τ, |ρ τ| ≤ 1) {τ₁ : ℝ}
    (hρ₀ : ∀ τ ≤ τ₀, ρ τ = ρ τ₀) (hρ₁ : ∀ τ, τ₁ ≤ τ → ρ τ = ρ τ₁)
    (hh : HasCompactSupport fun z ↦ h z - z) :
    (tsupport fun p : ℝ × E ↦ timeDependentFlowBoxPushforward hv τ₀
        (displacementIsotopyGenerator hu hc hρ) p.1 p.2 - v p.1 p.2) ⊆
      timeDependentFlowBox hv τ₀ '' (Icc τ₀ τ₁ ×ˢ tsupport fun z ↦ h z - z) := by
  refine closure_minimal ?_
    ((isCompact_Icc.prod hh).image (timeDependentFlowBox hv τ₀).continuous).isClosed
  rintro ⟨t, y⟩ hy
  rw [mem_support, sub_ne_zero] at hy
  refine ⟨(t, timeDependentFlow v hv t τ₀ y), ⟨?_, ?_⟩, by simp⟩
  · by_contra ht
    exact hy (congrFun (timeDependentFlowBoxPushforward_displacementIsotopyGenerator_of_notMem_Ioo
      hu hc hρ hρ₀ hρ₁ fun h ↦ ht (Ioo_subset_Icc_self h)) y)
  · by_contra hy'
    exact hy (timeDependentFlowBoxPushforward_apply_of_eq_zero hv τ₀
      (displacementIsotopyGenerator_apply_of_apply_eq hu hc hρ t
        (sub_eq_zero.1 (image_eq_zero_of_notMem_tsupport (f := fun z ↦ h z - z) hy'))))

/-- **The steered field is a `C¹`-small change of the field.** Let `v` be jointly `C²`, let `T` be
a compact set of times, `B` a compact subset of `E` and `ρ` a `C¹` function with `|ρ| ≤ 1`. There
is a constant `C` such that, for every differentiable map `h` whose displacement `h - id` is
`c`-Lipschitz with `c < 1`, bounded by `ε` and supported in `B`, the steered field `v'` differs
from `v` at every time `τ ∈ T` by at most `C ε`, and the derivative of `v' τ - v τ` has norm at
most `C (ε + c / (1 - c))`. -/
theorem exists_forall_norm_timeDependentFlowBoxPushforward_displacementIsotopyGenerator_sub_le
    (hvs : ContDiff ℝ 2 fun p : ℝ × E ↦ v p.1 p.2) {T : Set ℝ} (hT : IsCompact T) {B : Set E}
    (hB : IsCompact B) (hρ : ∀ τ, |ρ τ| ≤ 1) (hρc : ContDiff ℝ 1 ρ) :
    ∃ C, 0 ≤ C ∧ ∀ {h : E → E} {c : ℝ≥0} (hu : LipschitzWith c fun z ↦ h z - z) (hc : c < 1)
      {ε : ℝ}, Differentiable ℝ h → (support fun z ↦ h z - z) ⊆ B → (∀ z, ‖h z - z‖ ≤ ε) →
      ∀ τ ∈ T, ∀ y,
        ‖timeDependentFlowBoxPushforward hv τ₀ (displacementIsotopyGenerator hu hc hρ) τ y -
            v τ y‖ ≤ C * ε ∧
        ‖fderiv ℝ (fun y ↦ timeDependentFlowBoxPushforward hv τ₀
            (displacementIsotopyGenerator hu hc hρ) τ y - v τ y) y‖ ≤ C * (ε + c / (1 - c)) := by
  -- Bounds, uniform on the compact sets, for `D²φ`, for `ρ'` and for `exp (K |τ - τ₀|)`.
  obtain ⟨M₂, hM₂⟩ := exists_forall_norm_fderiv_fderiv_timeDependentFlow_le hv hvs τ₀ hT hB
  obtain ⟨Mρ, hMρ⟩ := hT.exists_bound_of_continuousOn (hρc.continuous_deriv le_rfl).continuousOn
  obtain ⟨Mφ, hMφ⟩ := hT.exists_bound_of_continuousOn
    (f := fun τ ↦ Real.exp (K * |τ - τ₀|)) (by fun_prop)
  refine ⟨|Mρ| * (|Mφ| + |M₂|) * (|Mφ| + 1), by positivity, ?_⟩
  intro h c hu hc ε hh hsupp hε τ hτ y
  set Z := displacementIsotopyGenerator hu hc hρ
  set z := timeDependentFlow v hv τ τ₀ y
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans (hε y)
  have hac : 0 ≤ (c : ℝ) / (1 - c) := div_nonneg c.coe_nonneg (sub_pos.2 (by exact_mod_cast hc)).le
  have hρτ : |deriv ρ τ| ≤ |Mρ| := (hMρ τ hτ).trans (le_abs_self _)
  have hexp : Real.exp (K * |τ - τ₀|) ≤ |Mφ| :=
    (le_abs_self _).trans ((hMφ τ hτ).trans (le_abs_self _))
  -- The generator is bounded by `|ρ'| ε` and `|ρ'| c / (1 - c)`-Lipschitz, and vanishes off `B`.
  have hZ : ‖Z τ z‖ ≤ |Mρ| * ε := (norm_displacementIsotopyGenerator_le hu hc hρ hε τ z).trans
    (mul_le_mul_of_nonneg_right hρτ hε0)
  have hDZ : ‖fderiv ℝ (Z τ) z‖ ≤ |Mρ| * (c / (1 - c)) := by
    refine (norm_fderiv_le_of_lipschitz ℝ (lipschitzWith_displacementIsotopyGenerator hu hc hρ τ)
      (x₀ := z)).trans ?_
    push_cast [NNReal.coe_sub hc.le, Real.norm_eq_abs]
    rw [mul_assoc, ← div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hρτ hac
  have hDAZ : ‖fderiv ℝ (fderiv ℝ (timeDependentFlow v hv τ₀ τ)) z‖ * ‖Z τ z‖ ≤
      |M₂| * (|Mρ| * ε) := by
    by_cases hz : z ∈ B
    · exact mul_le_mul ((hM₂ τ hτ z hz).trans (le_abs_self _)) hZ (norm_nonneg _)
        (abs_nonneg _)
    · have hZ0 : Z τ z = 0 := notMem_support.1 fun hz' ↦
        hz (hsupp (support_displacementIsotopyGenerator_subset hu hc hρ τ hz'))
      rw [hZ0, norm_zero, mul_zero]
      positivity
  constructor
  · refine (norm_timeDependentFlowBoxPushforward_sub_le Z τ y).trans
      ((mul_le_mul hexp hZ (norm_nonneg _) (abs_nonneg _)).trans ?_)
    nlinarith [abs_nonneg Mρ, abs_nonneg Mφ, abs_nonneg M₂, mul_nonneg (abs_nonneg Mρ) hε0,
      mul_nonneg (mul_nonneg (abs_nonneg Mρ) (abs_nonneg Mφ)) hε0]
  · refine (norm_fderiv_timeDependentFlowBoxPushforward_sub_le hvs (fun z ↦
      (hasFDerivAt_displacementIsotopyGenerator hu hc hρ τ (hh _)).differentiableAt) y).trans
      ((mul_le_mul hexp (add_le_add (mul_le_mul hexp hDZ (norm_nonneg _) (abs_nonneg _)) hDAZ)
        (by positivity) (abs_nonneg _)).trans ?_)
    have hkey : |Mφ| * (c / (1 - c)) + |M₂| * ε ≤ (|Mφ| + |M₂|) * (ε + c / (1 - c)) := by
      nlinarith [mul_nonneg (abs_nonneg Mφ) hε0, mul_nonneg (abs_nonneg M₂) hac]
    calc |Mφ| * (|Mφ| * (|Mρ| * (c / (1 - c))) + |M₂| * (|Mρ| * ε))
        = |Mρ| * (|Mφ| * (c / (1 - c)) + |M₂| * ε) * |Mφ| := by ring
      _ ≤ |Mρ| * ((|Mφ| + |M₂|) * (ε + c / (1 - c))) * (|Mφ| + 1) := by
        gcongr
        linarith
      _ = _ := by ring

/-- **The steered field is a `C^n`-small change of the field, jointly in the time and the point.**
Let `v` be jointly `C^(n+1)`, let `T` be a compact set of times, `B` a compact subset of `E`,
`ρ` a `C^(n+1)` function with `|ρ| ≤ 1` whose derivatives of orders `0` to `n + 1` are bounded by
`R`, `c < 1` and `M` real. There is a constant `C` such that the following holds for every `C^n`
map `h` whose displacement `h - id` is `c`-Lipschitz, supported in `B`, and has derivatives of
orders `0` to `n` bounded by `ε ≤ M`. At every time `τ ∈ T` and every point, the derivatives of
orders `0` to `n` in `(τ, y)` of the difference `v' τ y - v τ y` between the steered field and `v`
are bounded by `C ε`. -/
theorem
    exists_norm_iteratedFDeriv_timeDependentFlowBoxPushforward_displacementIsotopyGenerator_sub_le
    {n : ℕ} (hvs : ContDiff ℝ (n + 1) fun p : ℝ × E ↦ v p.1 p.2) {T : Set ℝ} (hT : IsCompact T)
    {B : Set E} (hB : IsCompact B) (hρ : ∀ τ, |ρ τ| ≤ 1) (hρc : ContDiff ℝ (n + 1) ρ) {R : ℝ}
    (hR : ∀ i ≤ n + 1, ∀ τ, ‖iteratedDeriv i ρ τ‖ ≤ R) (hc : c < 1) (M : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ {h : E → E} (hu : LipschitzWith c fun z ↦ h z - z) {ε : ℝ},
      ContDiff ℝ n h → (support fun z ↦ h z - z) ⊆ B → ε ≤ M →
      (∀ i ≤ n, ∀ z, ‖iteratedFDeriv ℝ i (fun z ↦ h z - z) z‖ ≤ ε) →
      ∀ τ ∈ T, ∀ y, ∀ j ≤ n, ‖iteratedFDeriv ℝ j (fun p : ℝ × E ↦ timeDependentFlowBoxPushforward
        hv τ₀ (displacementIsotopyGenerator hu hc hρ) p.1 p.2 - v p.1 p.2) (τ, y)‖ ≤ C * ε := by
  obtain ⟨C, hC0, hC⟩ :=
    exists_norm_iteratedFDeriv_timeDependentFlowBoxPushforward_sub_le (hv := hv) (τ₀ := τ₀) hvs
      hT hB
  obtain ⟨K, hK⟩ := exists_norm_iteratedFDeriv_displacementIsotopyGenerator_uncurry_le (E := E) n
    hc M R
  refine ⟨C * |K|, by positivity, ?_⟩
  intro h hu ε hh hsupp hεM hε τ hτ y j hj
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans (hε 0 (Nat.zero_le n) 0)
  -- The generator `(τ, y) ↦ Z_τ y` is jointly `C^n`, with slices supported in `B`.
  have hZ : ContDiff ℝ n fun p : ℝ × E ↦ displacementIsotopyGenerator hu hc hρ p.1 p.2 :=
    contDiff_displacementIsotopyGenerator hu hc hρ hh hρc
  refine (hC (ε := |K| * ε) hZ
    (fun τ ↦ (support_displacementIsotopyGenerator_subset hu hc hρ τ).trans hsupp)
    (fun τ' _ z i hi ↦ (hK hu hρ hh hρc hR hεM hε (τ', z) i hi).trans ?_) τ hτ y j hj).trans_eq
      (by ring)
  exact mul_le_mul_of_nonneg_right (le_abs_self K) hε0

end TauCeti
