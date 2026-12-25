/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TestFunction.Cone
public import TauCeti.Analysis.Distribution.Mass.Augmentation
public import TauCeti.Analysis.Distribution.Mass.Normal

/-!
# Mass bounds and normality for the Euclidean cone over a current

Let `Ω` be an open subset of a real normed space `E` and let `x₀ : E` be a cone apex. Pairing the
Euclidean cone `Distribution.cone x₀ T` with a test `(k + 1)`-form `ω` of supremum norm at most `1`
evaluates `T` on `TestFunction.coneCLM x₀ χ ω` (`χ • poincareHomotopy x₀ ω`), where
`χ : 𝓓(Ω, ℝ)` is a cutoff equal to `1` near `dsupport T` with values in `[0, 1]`. By the sharp
radial estimate `‖poincareHomotopy x₀ ω x‖ ≤ ‖x - x₀‖ / (k + 1)`, localizing `χ` to open
neighbourhoods of a closed ball around `x₀` yields the sharp Euclidean radius mass bound

`mass (cone x₀ T) ≤ ENNReal.ofReal (r / (k + 1)) * mass T`

whenever `dsupport T ⊆ Metric.closedBall x₀ r` and either `0 < r` or `mass T ≠ ⊤`
(`Distribution.mass_cone_le_of_subset_closedBall`). In particular it holds whenever
`dsupport T ⊆ Metric.ball x₀ r`, with no finiteness hypothesis on `mass T` and no sign assumption
on `r` (`Distribution.mass_cone_le_of_subset_ball`), and unconditionally for every current of
locally finite mass (`Distribution.HasLocallyFiniteMass.mass_cone_le`). Note that at `r = 0` a
first-order distribution supported at `{x₀}` has infinite mass while its cone can have nonzero
finite mass, whereas `0 * ⊤ = 0` in `ℝ≥0∞`; the hypothesis `0 < r ∨ mass T ≠ ⊤` precisely rules out
this degenerate case, and for locally finite-mass currents supported in `{x₀}` the cone vanishes
(`Distribution.HasLocallyFiniteMass.cone_eq_zero_of_dsupport_subset_singleton`).

Combining the mass bound with the positive-degree and degree-zero homotopy boundary formulas shows
that `cone x₀ T` is always a normal current whenever `T` is locally normal or normal
(`Distribution.IsLocallyNormal.isNormal_cone`, `Distribution.IsNormal.cone`), without any geometric
assumption on `Ω`. When `Metric.ball x₀ r ⊆ Ω`, this yields compactly supported normal fillings in
`Metric.ball x₀ r` with radius-controlled mass both for positive-degree cycles and for
augmented-zero `0`-currents. In degree zero, an augmented-zero two-point difference `δ_q - δ_p` in
a ball is filled by a normal `1`-current supported in `segment ℝ p q` of mass at most
`dist q p * ‖ℓ‖ ≤ 2 r * ‖ℓ‖`, whereas a single current with nonzero augmentation admits no
compactly supported filling on `Ω` even though its ordinary `0`-current boundary is zero.

On an infinite-dimensional space every test form is zero
(`TestFunction.eq_zero_of_not_finiteDimensional`), so every cone is zero and the statements hold
trivially.

## Main declarations

* `Distribution.mass_cone_le_of_subset_ball`,
  `Distribution.mass_cone_le_of_subset_closedBall`,
  `Distribution.HasLocallyFiniteMass.mass_cone_le`,
  `Distribution.HasLocallyFiniteMass.mass_cone_le_nnreal`: the sharp radius mass bound
  `M(cone x₀ T) ≤ r / (k + 1) * M(T)`.
* `Distribution.HasLocallyFiniteMass.cone_eq_zero_of_dsupport_subset_singleton`: a locally
  finite-mass current supported in `{x₀}` has zero cone at `x₀`.
* `Distribution.mass_cone_ne_top`, `Distribution.HasLocallyFiniteMass.mass_cone_ne_top`: finiteness
  of the mass of `cone x₀ T`.
* `Distribution.mass_cone_finZero_comp_extDerivCLM_le`,
  `Distribution.mass_cone_comp_extDerivCLM_le_of_subset_ball`: mass bounds on `∂ (cone x₀ T)`.
* `Distribution.IsLocallyNormal.isNormal_cone`, `Distribution.IsNormal.cone`: `cone x₀` sends
  locally normal and normal currents to normal currents.
* `Distribution.exists_isNormal_comp_extDerivCLM_eq_of_subset_ball`,
  `Distribution.exists_isNormal_comp_extDerivCLM_finZero_eq_of_subset_ball`: normal fillings with
  compact support in a ball and radius-controlled mass for positive-degree cycles and
  augmented-zero `0`-currents.
* `Distribution.mass_cone_comp_evalCLM_le`,
  `Distribution.exists_isNormal_comp_extDerivCLM_eq_sub_comp_evalCLM_finZero`,
  `Distribution.exists_isNormal_comp_extDerivCLM_eq_sub_comp_evalCLM_finZero_of_mem_ball`:
  cone mass bound on point currents and normal segment-supported filling of two-point differences
  on `Ω` and in a ball with radius-controlled mass (contrasting with
  `Distribution.not_exists_comp_extDerivCLM_eq_comp_evalCLM` for a single nonzero point current).

## References

* H. Federer, *Geometric Measure Theory*, §4.1.11 (cones over currents and cone mass estimates).
* L. Simon, *Introduction to Geometric Measure Theory*, Chapter 6, §2.
-/

public section

noncomputable section

open ContinuousLinearMap Filter Set TopologicalSpace TauCeti
open scoped BoundedContinuousFunction Distributions ENNReal NNReal Topology

namespace Distribution

variable {E F V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {Ω : Opens E} {k : ℕ}

section MassBounds

/-- **Sharp Euclidean closed-ball mass bound for the cone.** If
`dsupport T ⊆ Metric.closedBall x₀ r` and either `0 < r` or `mass T ≠ ⊤`, then
`mass (cone x₀ T) ≤ ENNReal.ofReal (r / (k + 1)) * mass T`. At `r = 0`, `mass T ≠ ⊤` cannot be
dropped because `0 * ⊤ = 0` in `ℝ≥0∞` while higher-order point distributions at `x₀` can have
nonzero finite-mass cones. -/
theorem mass_cone_le_of_subset_closedBall (x₀ : E) {r : ℝ}
    {T : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] F) →L[ℝ] V}
    (hT : dsupport T ⊆ Metric.closedBall x₀ r) (hrT : 0 < r ∨ mass T ≠ ⊤) :
    mass (cone x₀ T) ≤ ENNReal.ofReal (r / (k + 1)) * mass T := by
  rcases eq_or_ne (mass T) ⊤ with htop | hM
  · rcases hrT with hrpos | hne
    · have hne0 : ENNReal.ofReal (r / (k + 1)) ≠ 0 :=
        (ENNReal.ofReal_pos.2 (by positivity)).ne'
      rw [htop, ENNReal.mul_top hne0]
      exact le_top
    · exact absurd htop hne
  rcases lt_or_ge r 0 with hr | hr
  · rw [Metric.closedBall_eq_empty.2 hr] at hT
    simp [eq_zero_of_dsupport_subset_empty hT]
  · refine (mass_cone_le T (r := ⟨r, hr⟩) hT hM).trans_eq ?_
    congr 1
    rw [← ENNReal.ofReal_coe_nnreal]
    congr 1

/-- **Sharp Euclidean open-ball mass bound for the cone.** If `dsupport T ⊆ Metric.ball x₀ r`,
then `mass (cone x₀ T) ≤ ENNReal.ofReal (r / (k + 1)) * mass T`. Neither finiteness of `mass T`,
compactness of `dsupport T`, nor nonnegativity of `r` is assumed. -/
theorem mass_cone_le_of_subset_ball (x₀ : E) {r : ℝ}
    {T : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] F) →L[ℝ] V}
    (hT : dsupport T ⊆ Metric.ball x₀ r) :
    mass (cone x₀ T) ≤ ENNReal.ofReal (r / (k + 1)) * mass T := by
  rcases le_or_gt r 0 with hr | hr
  · rw [Metric.ball_eq_empty.2 hr] at hT
    simp [eq_zero_of_dsupport_subset_empty hT]
  · exact mass_cone_le_of_subset_closedBall x₀ (hT.trans Metric.ball_subset_closedBall) (Or.inl hr)

/-- The mass of a compactly supported positive-degree current whose degree is at least the
ambient dimension is bounded by the mass of its boundary times the radius of a ball containing
that boundary, divided by the degree. -/
theorem mass_le_of_dsupport_comp_extDerivCLM_subset_ball
    [FiniteDimensional ℝ E] [CompleteSpace F] (hdim : Module.finrank ℝ E ≤ k + 1)
    {Q : 𝓓(Ω, E [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] V} (hQ : IsCompact (dsupport Q))
    (hQΩ : dsupport Q ⊆ Ω) {p : E} {r : ℝ}
    (hr : dsupport (Q ∘L TestFunction.extDerivCLM) ⊆ Metric.ball p r) :
    mass Q ≤ ENNReal.ofReal (r / (k + 1)) * mass (Q ∘L TestFunction.extDerivCLM) := by
  have h := mass_cone_le_of_subset_ball p hr
  rw [cone_comp_extDerivCLM_eq_self_of_isCompact_dsupport hdim p hQ hQΩ] at h
  simpa only [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using h

/-- **Closed-ball cone mass bound for currents of locally finite mass.** Whenever `T` has locally
finite mass and `dsupport T ⊆ Metric.closedBall x₀ r`,
`mass (cone x₀ T) ≤ ENNReal.ofReal (r / (k + 1)) * mass T` (including at `r = 0`). -/
theorem HasLocallyFiniteMass.mass_cone_le (x₀ : E) {r : ℝ}
    {T : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] F) →L[ℝ] V}
    (hT : HasLocallyFiniteMass T) (hsub : dsupport T ⊆ Metric.closedBall x₀ r) :
    mass (cone x₀ T) ≤ ENNReal.ofReal (r / (k + 1)) * mass T := by
  by_cases hc : IsCompact (dsupport T) ∧ dsupport T ⊆ Ω
  · exact mass_cone_le_of_subset_closedBall x₀ hsub (Or.inr (hT.mass_ne_top hc.1 hc.2))
  · simp [cone_of_not_isCompact_and_subset hc]

/-- `ℝ≥0`-radius form of `Distribution.HasLocallyFiniteMass.mass_cone_le`. -/
theorem HasLocallyFiniteMass.mass_cone_le_nnreal (x₀ : E) {r : ℝ≥0}
    {T : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] F) →L[ℝ] V}
    (hT : HasLocallyFiniteMass T) (hsub : dsupport T ⊆ Metric.closedBall x₀ r) :
    mass (cone x₀ T) ≤ (r : ℝ≥0∞) / (k + 1) * mass T := by
  refine (hT.mass_cone_le x₀ hsub).trans_eq ?_
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_coe_nnreal]
  have hk : ENNReal.ofReal ((k : ℝ) + 1) = (k : ℝ≥0∞) + 1 := by
    simpa using ENNReal.ofReal_natCast (k + 1)
  rw [hk]

/-- If `T` has locally finite mass and is supported in `{x₀}`, then `cone x₀ T = 0`. -/
theorem HasLocallyFiniteMass.cone_eq_zero_of_dsupport_subset_singleton {x₀ : E}
    {T : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] F) →L[ℝ] V}
    (hT : HasLocallyFiniteMass T) (hsub : dsupport T ⊆ {x₀}) :
    cone x₀ T = 0 := by
  have hball : dsupport T ⊆ Metric.closedBall x₀ 0 := by
    rwa [Metric.closedBall_zero]
  have h0 : mass (cone x₀ T) ≤ 0 := by
    simpa using hT.mass_cone_le x₀ hball
  exact DFunLike.coe_injective ((mass_eq_zero_iff (cone x₀ T)).1 (nonpos_iff_eq_zero.1 h0))

/-- If `T` has finite mass, then `cone x₀ T` has finite mass. -/
theorem mass_cone_ne_top (x₀ : E) {T : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] F) →L[ℝ] V}
    (hT : mass T ≠ ⊤) : mass (cone x₀ T) ≠ ⊤ := by
  by_cases hc : IsCompact (dsupport T)
  · obtain ⟨r, hr⟩ := hc.isBounded.subset_ball x₀
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hT)
      (mass_cone_le_of_subset_ball x₀ hr)
  · simp [cone_of_not_isCompact hc]

/-- If `T` has locally finite mass, then `cone x₀ T` has finite total mass. -/
theorem HasLocallyFiniteMass.mass_cone_ne_top (x₀ : E)
    {T : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] F) →L[ℝ] V}
    (hT : HasLocallyFiniteMass T) : mass (cone x₀ T) ≠ ⊤ := by
  by_cases hc : IsCompact (dsupport T) ∧ dsupport T ⊆ Ω
  · exact Distribution.mass_cone_ne_top x₀ (hT.mass_ne_top hc.1 hc.2)
  · simp [cone_of_not_isCompact_and_subset hc]

variable [CompleteSpace F]

/-- **Degree-zero cone boundary mass bound.** For a `0`-current `T` with compact support in `Ω`,
`∂ (cone x₀ T) = T - (ev_{x₀})^* (augmentation T)` has mass at most `2 * mass T`. Otherwise
`cone x₀ T` is `0` by convention. -/
theorem mass_cone_finZero_comp_extDerivCLM_le (x₀ : E)
    {T : 𝓓(Ω, E [⋀^Fin 0]→L[ℝ] F) →L[ℝ] V} :
    mass ((cone x₀ T) ∘L TestFunction.extDerivCLM) ≤ 2 * mass T := by
  by_cases hc : IsCompact (dsupport T) ∧ dsupport T ⊆ Ω
  swap
  · simp [cone_of_not_isCompact_and_subset hc]
  obtain ⟨hT, hTΩ⟩ := hc
  rw [two_mul]
  refine mass_le_iff.2 fun ω hω ↦ ?_
  rw [comp_apply, cone_extDerivCLM_finZero T hT hTΩ ω]
  refine (eNorm_sub_le).trans (add_le_add (enorm_le_mass hω) ?_)
  have haug := enorm_augmentation_le_mass_mul T hT hTΩ (ω x₀)
  have hωx₀ : ‖ω x₀‖ₑ ≤ 1 := by simpa [← ofReal_norm] using hω x₀
  exact haug.trans (mul_le_of_le_one_right zero_le hωx₀)

/-- **Positive-degree cone boundary mass bound.** For a `(k + 1)`-current `T` with
`dsupport T ⊆ Metric.ball x₀ r`,
`mass (∂ (cone x₀ T)) ≤ mass T + ENNReal.ofReal (r / (k + 1)) * mass (∂ T)`. -/
theorem mass_cone_comp_extDerivCLM_le_of_subset_ball (x₀ : E) {r : ℝ}
    {T : 𝓓(Ω, E [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] V}
    (hball : dsupport T ⊆ Metric.ball x₀ r) :
    mass ((cone x₀ T) ∘L TestFunction.extDerivCLM) ≤
      mass T + ENNReal.ofReal (r / (k + 1)) * mass (T ∘L TestFunction.extDerivCLM) := by
  by_cases hc : IsCompact (dsupport T) ∧ dsupport T ⊆ Ω
  swap
  · simp [cone_of_not_isCompact_and_subset hc]
  rw [cone_comp_extDerivCLM T hc.1 hc.2, FunLike.coe_sub]
  refine mass_sub_le.trans (add_le_add le_rfl ?_)
  have hsub : dsupport (T ∘L TestFunction.extDerivCLM) ⊆ Metric.ball x₀ r := by
    rw [coe_comp]
    exact (dsupport_comp_extDerivCLM_subset T).trans hball
  exact mass_cone_le_of_subset_ball x₀ hsub

/-- **The Euclidean cone over a locally normal current is normal**, with no geometric assumption on
`Ω` or compactness hypothesis on `dsupport T`. -/
theorem IsLocallyNormal.isNormal_cone (x₀ : E) {T : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] F) →L[ℝ] V}
    (hT : IsLocallyNormal T) : IsNormal (cone x₀ T) := by
  by_cases hc : IsCompact (dsupport T) ∧ dsupport T ⊆ Ω
  · have hTN : IsNormal T := hT.isNormal hc.1 hc.2
    rw [isNormal_succ_iff]
    refine ⟨Distribution.mass_cone_ne_top x₀ hTN.mass_ne_top, ?_⟩
    cases k with
    | zero =>
      exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) hTN.mass_ne_top)
        (mass_cone_finZero_comp_extDerivCLM_le x₀)
    | succ j =>
      obtain ⟨hM1, hM2⟩ := isNormal_succ_iff.1 hTN
      rw [cone_comp_extDerivCLM T hc.1 hc.2, FunLike.coe_sub]
      exact ne_top_of_le_ne_top
        (ENNReal.add_ne_top.2 ⟨hM1, Distribution.mass_cone_ne_top x₀ hM2⟩) mass_sub_le
  · rw [cone_of_not_isCompact_and_subset hc]
    exact isNormal_zero

/-- **The Euclidean cone over a normal current is normal.** -/
theorem IsNormal.cone (x₀ : E) {T : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] F) →L[ℝ] V}
    (hT : IsNormal T) : IsNormal (cone x₀ T) :=
  hT.isLocallyNormal.isNormal_cone x₀

end MassBounds

section Filling

/-- **Small-ball cycle filling in positive degree.** Every closed `(k + 1)`-current `T` (`∂ T = 0`)
of locally finite mass whose support is a compact subset of `Ω` contained in `Metric.ball x₀ r`
bounds a normal `(k + 2)`-current `Q` (namely `cone x₀ T`) with compact support in
`Metric.ball x₀ r` and `mass Q ≤ ENNReal.ofReal (r / (k + 2)) * mass T` (so `dsupport Q ⊆ Ω`
whenever `Metric.ball x₀ r ⊆ Ω`). -/
theorem exists_isNormal_comp_extDerivCLM_eq_of_subset_ball [CompleteSpace F] {x₀ : E} {r : ℝ}
    {T : 𝓓(Ω, E [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] V}
    (hT : HasLocallyFiniteMass T) (hc : IsCompact (dsupport T)) (hTΩ : dsupport T ⊆ Ω)
    (hsub : dsupport T ⊆ Metric.ball x₀ r) (hcycle : T ∘L TestFunction.extDerivCLM = 0) :
    ∃ Q : 𝓓(Ω, E [⋀^Fin (k + 2)]→L[ℝ] F) →L[ℝ] V,
      IsNormal Q ∧ IsCompact (dsupport Q) ∧ dsupport Q ⊆ Metric.ball x₀ r ∧
        Q ∘L TestFunction.extDerivCLM = T ∧
        mass Q ≤ ENNReal.ofReal (r / (k + 2)) * mass T := by
  have hln : IsLocallyNormal T := by
    rw [isLocallyNormal_succ_iff, hcycle]
    exact ⟨hT, by simpa using hasLocallyFiniteMass_zero⟩
  refine ⟨cone x₀ T, hln.isNormal_cone x₀, isCompact_dsupport_cone x₀ T,
    dsupport_cone_subset_ball hsub,
    cone_comp_extDerivCLM_of_comp_extDerivCLM_eq_zero T hc hTΩ hcycle, ?_⟩
  simpa [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using
    mass_cone_le_of_subset_ball x₀ hsub

/-- **Small-ball filling of augmented-zero `0`-currents.** Every `0`-current `T` of locally finite
mass whose support is a compact subset of `Ω` contained in `Metric.ball x₀ r` and whose
augmentation vanishes at every constant `0`-form bounds a normal `1`-current `Q` (namely
`cone x₀ T`) with compact support in `Metric.ball x₀ r` and
`mass Q ≤ ENNReal.ofReal r * mass T`. -/
theorem exists_isNormal_comp_extDerivCLM_finZero_eq_of_subset_ball [CompleteSpace F]
    {x₀ : E} {r : ℝ} {T : 𝓓(Ω, E [⋀^Fin 0]→L[ℝ] F) →L[ℝ] V}
    (hT : HasLocallyFiniteMass T) (hc : IsCompact (dsupport T)) (hTΩ : dsupport T ⊆ Ω)
    (hsub : dsupport T ⊆ Metric.ball x₀ r) (haug : ∀ c, augmentation T c = 0) :
    ∃ Q : 𝓓(Ω, E [⋀^Fin 1]→L[ℝ] F) →L[ℝ] V,
      IsNormal Q ∧ IsCompact (dsupport Q) ∧ dsupport Q ⊆ Metric.ball x₀ r ∧
        Q ∘L TestFunction.extDerivCLM = T ∧ mass Q ≤ ENNReal.ofReal r * mass T := by
  refine ⟨cone x₀ T, (isLocallyNormal_finZero_iff.2 hT).isNormal_cone x₀,
    isCompact_dsupport_cone x₀ T, dsupport_cone_subset_ball hsub,
    cone_comp_extDerivCLM_finZero_of_augmentation_eq_zero T hc hTΩ haug, ?_⟩
  simpa using mass_cone_le_of_subset_ball x₀ hsub

/-- **Mass of the cone over a point current.** For any `x₀, p : E` and `ℓ` on `k`-forms,
`mass (cone x₀ δ_p) ≤ ENNReal.ofReal (dist p x₀ / (k + 1)) * ‖ℓ‖ₑ`. -/
theorem mass_cone_comp_evalCLM_le (x₀ p : E) (ℓ : (E [⋀^Fin k]→L[ℝ] F) →L[ℝ] V) :
    mass (cone x₀ (ℓ ∘L BoundedContinuousFunction.evalCLM ℝ p ∘L
      (TestFunction.toBoundedContinuousFunctionCLM ℝ : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] F) →L[ℝ] _))) ≤
      ENNReal.ofReal (dist p x₀ / (k + 1)) * ‖ℓ‖ₑ := by
  set δp := ℓ ∘L BoundedContinuousFunction.evalCLM ℝ p ∘L
    (TestFunction.toBoundedContinuousFunctionCLM ℝ : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] F) →L[ℝ] _)
  by_cases hp : p ∈ Ω
  · refine mass_le_iff.2 fun ω hω ↦ ?_
    rw [cone_comp_evalCLM_apply x₀ hp ℓ ω, ← ofReal_norm, ← ofReal_norm,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ‖ℓ (poincareHomotopy x₀ ω p)‖
        ≤ ‖ℓ‖ * ‖poincareHomotopy x₀ ω p‖ := ℓ.le_opNorm _
      _ ≤ ‖ℓ‖ * (1 * ‖p - x₀‖ / (k + 1)) :=
          mul_le_mul_of_nonneg_left (norm_poincareHomotopy_le fun y _ ↦ hω y) (norm_nonneg ℓ)
      _ = dist p x₀ / (k + 1) * ‖ℓ‖ := by rw [dist_eq_norm]; ring
  · have hzero : δp = 0 := by
      ext φ
      simp [δp, φ.zero_on_compl hp, TestFunction.coe_toBoundedContinuousFunction]
    simp [hzero]

/-- **Two-point difference filling on an open set.** In contrast to a single nonzero point
`0`-current (`Distribution.not_exists_comp_extDerivCLM_eq_comp_evalCLM`), for any two points
`p, q ∈ Ω`, the augmented-zero difference `δ_q - δ_p` is filled by a normal `1`-current `Q`
(namely `cone p (δ_q - δ_p)`) with compact support contained in `segment ℝ p q` and
`mass Q ≤ ENNReal.ofReal (dist q p) * ‖ℓ‖ₑ`. Note that `dsupport Q ⊆ Ω` requires `segment ℝ p q`
(or at least `dsupport Q`) to lie in `Ω`, as in
`Distribution.exists_isNormal_comp_extDerivCLM_eq_sub_comp_evalCLM_finZero_of_mem_ball`. -/
theorem exists_isNormal_comp_extDerivCLM_eq_sub_comp_evalCLM_finZero [CompleteSpace F]
    {p q : E} (hp : p ∈ Ω) (hq : q ∈ Ω)
    (ℓ : (E [⋀^Fin 0]→L[ℝ] F) →L[ℝ] V) :
    ∃ Q : 𝓓(Ω, E [⋀^Fin 1]→L[ℝ] F) →L[ℝ] V,
      IsNormal Q ∧ IsCompact (dsupport Q) ∧ dsupport Q ⊆ segment ℝ p q ∧
        Q ∘L TestFunction.extDerivCLM =
          (ℓ ∘L BoundedContinuousFunction.evalCLM ℝ q ∘L
              TestFunction.toBoundedContinuousFunctionCLM ℝ) -
            (ℓ ∘L BoundedContinuousFunction.evalCLM ℝ p ∘L
              TestFunction.toBoundedContinuousFunctionCLM ℝ) ∧
        mass Q ≤ ENNReal.ofReal (dist q p) * ‖ℓ‖ₑ := by
  set δ : E → 𝓓(Ω, E [⋀^Fin 0]→L[ℝ] F) →L[ℝ] V := fun z ↦
    ℓ ∘L BoundedContinuousFunction.evalCLM ℝ z ∘L TestFunction.toBoundedContinuousFunctionCLM ℝ
  have hsub (z : E) : dsupport (δ z) ⊆ {z} :=
    dsupport_comp_evalCLM_comp_toBoundedContinuousFunctionCLM_subset z ℓ
  have hc (z : E) : IsCompact (dsupport (δ z)) :=
    isCompact_dsupport_comp_evalCLM_comp_toBoundedContinuousFunctionCLM z ℓ
  have hcone_eq : cone p (δ q - δ p) = cone p (δ q) := by
    rw [cone_sub (δ q) (δ p) (hc q) ((hsub q).trans (singleton_subset_iff.2 hq))
      (hc p) ((hsub p).trans (singleton_subset_iff.2 hp)),
      cone_comp_evalCLM_self hp ℓ, sub_zero]
  have hseg : dsupport (cone p (δ q)) ⊆ segment ℝ p q :=
    (dsupport_cone_subset p (δ q)).trans <| iUnion₂_subset fun z hz ↦ by
      rw [mem_singleton_iff.1 (hsub q hz)]
  have hmass : mass (cone p (δ q)) ≤ ENNReal.ofReal (dist q p) * ‖ℓ‖ₑ := by
    simpa using mass_cone_comp_evalCLM_le (Ω := Ω) p q ℓ
  refine ⟨cone p (δ q - δ p), ?_, isCompact_dsupport_cone p _, hcone_eq ▸ hseg,
    cone_sub_comp_evalCLM_finZero_comp_extDerivCLM p hp hq ℓ, hcone_eq ▸ hmass⟩
  exact ((isNormal_comp_evalCLM_comp_toBoundedContinuousFunctionCLM ℓ q).sub
    (isNormal_comp_evalCLM_comp_toBoundedContinuousFunctionCLM ℓ p)).cone p

/-- **Two-point difference filling in a ball.** In contrast to a single nonzero point `0`-current
(`Distribution.not_exists_comp_extDerivCLM_eq_comp_evalCLM`), for any two points
`p, q ∈ Metric.ball x₀ r` in a ball `Metric.ball x₀ r ⊆ Ω`, the augmented-zero difference
`δ_q - δ_p` is filled by a normal `1`-current `Q` (namely `cone p (δ_q - δ_p)`) supported in
`segment ℝ p q ⊆ Metric.ball x₀ r ⊆ Ω` with `mass Q ≤ ENNReal.ofReal (dist q p) * ‖ℓ‖ₑ` and
`mass Q ≤ 2 * ENNReal.ofReal r * ‖ℓ‖ₑ`. -/
theorem exists_isNormal_comp_extDerivCLM_eq_sub_comp_evalCLM_finZero_of_mem_ball [CompleteSpace F]
    {x₀ p q : E} {r : ℝ} (hballΩ : Metric.ball x₀ r ⊆ Ω)
    (hp : p ∈ Metric.ball x₀ r) (hq : q ∈ Metric.ball x₀ r)
    (ℓ : (E [⋀^Fin 0]→L[ℝ] F) →L[ℝ] V) :
    ∃ Q : 𝓓(Ω, E [⋀^Fin 1]→L[ℝ] F) →L[ℝ] V,
      IsNormal Q ∧ IsCompact (dsupport Q) ∧ dsupport Q ⊆ segment ℝ p q ∧
        dsupport Q ⊆ Metric.ball x₀ r ∧ dsupport Q ⊆ Ω ∧
        Q ∘L TestFunction.extDerivCLM =
          (ℓ ∘L BoundedContinuousFunction.evalCLM ℝ q ∘L
              TestFunction.toBoundedContinuousFunctionCLM ℝ) -
            (ℓ ∘L BoundedContinuousFunction.evalCLM ℝ p ∘L
              TestFunction.toBoundedContinuousFunctionCLM ℝ) ∧
        mass Q ≤ ENNReal.ofReal (dist q p) * ‖ℓ‖ₑ ∧
        mass Q ≤ 2 * ENNReal.ofReal r * ‖ℓ‖ₑ := by
  obtain ⟨Q, hQN, hQc, hQseg, hQbd, hQmass⟩ :=
    exists_isNormal_comp_extDerivCLM_eq_sub_comp_evalCLM_finZero (hballΩ hp) (hballΩ hq) ℓ
  have hQball : dsupport Q ⊆ Metric.ball x₀ r :=
    hQseg.trans ((convex_ball x₀ r).segment_subset hp hq)
  have hdist2r : dist q p ≤ 2 * r := by
    calc dist q p ≤ dist q x₀ + dist x₀ p := dist_triangle q x₀ p
      _ = dist q x₀ + dist p x₀ := by rw [dist_comm x₀ p]
      _ ≤ r + r := add_le_add (Metric.mem_ball.1 hq).le (Metric.mem_ball.1 hp).le
      _ = 2 * r := (two_mul r).symm
  have h2 : ENNReal.ofReal (2 * r) = 2 * ENNReal.ofReal r := by
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  refine ⟨Q, hQN, hQc, hQseg, hQball, hQball.trans hballΩ, hQbd, hQmass, hQmass.trans ?_⟩
  rw [← h2]
  exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hdist2r) zero_le

end Filling

end Distribution
