/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.PDE.CompressibleEuler.DomainOfDependence.Basic
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# Families of centered rarefaction waves

Write points of `ℝⁿ`, `n = m + 1`, as `(x¹, ϑ)` with `ϑ ∈ ℝᵐ` (`EuclideanSpace.consEquivL`), and let
`Λ = {0} × (2πℤ)ᵐ`, so that `ℝⁿ/Λ` is the cylinder `ℝ × (ℝ/2πℤ)ᵐ`. Let `U_r` be a smooth
`Λ`-periodic solution of the compressible Euler system on the slab `O = [0, t*) × ℝⁿ`. Its values
on the domain of dependence `𝒟₀ = D⁺_O({0} × {x¹ > 0})` depend only on the data on `{x¹ > 0}`, and
`C₀` is the characteristic boundary of `𝒟₀` in `{0 < t < t*}`.

A *family of centered rarefaction waves connected to* `U_r` is a `Λ`-periodic classical solution
`U′` on a set `W ⊆ (0, t*) × ℝⁿ ∖ 𝒟₀` with a chart
`X : [0, t*) × [0, u*] × (ℝ/2πℤ)ᵐ → [0, t*) × ℝⁿ/Λ`, such that

1. on `t > 0` the chart is a `Cᴺ` diffeomorphism onto `W/Λ` preserving `t`, `u′ = u ∘ X⁻¹` is an
   acoustical function of the acoustical field of `U′`, `{u′ = 0} = C₀`, and the null generator
   `L` of the fronts `{u′ = const}`, normalised by `L t = 1`, is `∂ₜ` in the coordinates
   `(t, u, ϑ)`;
2. the chart is continuous up to `t = 0`, where `X(0, u, ϑ) = (0, 0, ϑ)` for every `u`: all the
   fronts emanate from the surface `{t = 0, x¹ = 0}`;
3. `U′ ∘ X` extends to a `Cᴺ` map up to `t = 0`, and `U′ = U_r` on `C₀`;
4. the spacing `κ′ = 1 / |∇u′|` of the fronts satisfies `κ′ / t → 1` as `t → 0`.

Everything is stated for the lift of the chart to `ℝ × ℝ × ℝᵐ`, which is equivariant under the
translations by `Λ`. The lift is a bijection onto `W` exactly when the chart is a bijection onto
`W/Λ`, since the chart is equivariant for the identity of `Λ`. The equation of state is a general
one; the barotropic case is `BarotropicEquationOfState.toEquationOfState`.

The spacing `κ′` is `TauCeti.CompressibleEuler.frontSpacing` and the null generator `L` is
`TauCeti.CompressibleEuler.nullGenerator`.

The main declarations are:

* `TauCeti.CompressibleEuler.IsRarefactionFoliation`: conditions 1–3;
* `TauCeti.CompressibleEuler.IsCenteredRarefaction`: conditions 1–4;
* `TauCeti.CompressibleEuler.IsRarefactionFoliation.le_of_isCausalCurve` and
  `TauCeti.CompressibleEuler.IsRarefactionFoliation.lt_of_isCausalCurve`: along a causal curve in
  `W` the function `u′` is nondecreasing, so for `u₁ > u₂` the front `{u′ = u₁}` lies to the
  future of the front `{u′ = u₂}`;
* `TauCeti.CompressibleEuler.rightDomain_const` and `TauCeti.CompressibleEuler.rightFront_const`:
  for a constant right state of velocity `w` and sound speed `c > 0`, `𝒟₀ = {x¹ > (w¹ + c) t}`
  and `C₀ = {x¹ = (w¹ + c) t}`;
* `TauCeti.CompressibleEuler.tendsto_frontSpacing_const_div_atTop`: the spacing `κ` of the plane
  fronts of `σ t - x¹` satisfies `κ / t → ∞` as `t → 0`, so this parametrisation is not centered.

See Tian-Wen Luo and Pin Yu, *On the stability of multi-dimensional rarefaction waves II:
existence of solutions and applications to the Riemann problem* (arXiv:2305.06308),
Definition 2.13 and Remark 2.14.
-/

public section

open Set Filter Topology EuclideanSpace
open scoped ContDiff

namespace TauCeti.CompressibleEuler

/-! ### Families of centered rarefaction waves -/

section Family

variable {m : ℕ}

/-- The translation `2π j`, `j ∈ ℤᵐ`, of the angular variables of the cylinder. -/
noncomputable def angularPeriod (j : Fin m → ℤ) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i ↦ 2 * Real.pi * j i

/-- The coordinates of an angular period. -/
@[simp]
theorem angularPeriod_apply (j : Fin m → ℤ) (i : Fin m) :
    angularPeriod j i = 2 * Real.pi * j i := (rfl)

/-- Integer multiples of angular periods are angular periods. -/
theorem natCast_smul_angularPeriod (k : ℕ) (j : Fin m → ℤ) :
    (k : ℝ) • angularPeriod j = angularPeriod (k • j) := by
  ext i
  simp
  ring

/-- The domain `𝒟₀ = D⁺_O({0} × {x¹ > 0})` on which the solution `U_r` on the slab
`O = [0, t*) × ℝⁿ` is determined by its data on the half-space `{x¹ > 0}`. -/
noncomputable def rightDomain (e : EquationOfState) (tstar : ℝ)
    (Ur : ℝ × EuclideanSpace ℝ (Fin (m + 1)) → ℝ × EuclideanSpace ℝ (Fin (m + 1)) × ℝ) :
    Set (ℝ × EuclideanSpace ℝ (Fin (m + 1))) :=
  futureDomainOfDependence (e.acousticalCone Ur) (Ico 0 tstar ×ˢ univ) ({0} ×ˢ {x | 0 < x 0})

/-- The domain `𝒟₀` as a future domain of dependence. -/
theorem rightDomain_def (e : EquationOfState) (tstar : ℝ)
    (Ur : ℝ × EuclideanSpace ℝ (Fin (m + 1)) → ℝ × EuclideanSpace ℝ (Fin (m + 1)) × ℝ) :
    rightDomain e tstar Ur = futureDomainOfDependence (e.acousticalCone Ur)
      (Ico 0 tstar ×ˢ univ) ({0} ×ˢ {x | 0 < x 0}) := (rfl)

/-- The front `C₀`: the characteristic boundary of `𝒟₀` within `{t < t*}`. -/
noncomputable def rightFront (e : EquationOfState) (tstar : ℝ)
    (Ur : ℝ × EuclideanSpace ℝ (Fin (m + 1)) → ℝ × EuclideanSpace ℝ (Fin (m + 1)) × ℝ) :
    Set (ℝ × EuclideanSpace ℝ (Fin (m + 1))) :=
  characteristicBoundary 0 (rightDomain e tstar Ur) ∩ {p | p.1 < tstar}

/-- The front `C₀` as a characteristic boundary. -/
theorem rightFront_def (e : EquationOfState) (tstar : ℝ)
    (Ur : ℝ × EuclideanSpace ℝ (Fin (m + 1)) → ℝ × EuclideanSpace ℝ (Fin (m + 1)) × ℝ) :
    rightFront e tstar Ur =
      characteristicBoundary 0 (rightDomain e tstar Ur) ∩ {p | p.1 < tstar} := (rfl)

/-- The hypotheses on the right state `U_r`: a smooth classical solution on the slab
`[0, t*) × ℝⁿ`, periodic under `Λ = {0} × (2πℤ)ᵐ`. -/
structure IsRightState (e : EquationOfState) (tstar : ℝ)
    (Ur : ℝ × EuclideanSpace ℝ (Fin (m + 1)) → ℝ × EuclideanSpace ℝ (Fin (m + 1)) × ℝ) :
    Prop where
  /-- The right state is a classical solution on the slab. -/
  isSolution : e.IsSolution (Ico 0 tstar ×ˢ univ) Ur
  /-- The right state is smooth up to `t = 0`. -/
  contDiffOn : ContDiffOn ℝ ∞ Ur (Ico 0 tstar ×ˢ univ)
  /-- The right state is periodic in the angular variables. -/
  periodic : ∀ p ∈ Ico 0 tstar ×ˢ (univ : Set (EuclideanSpace ℝ (Fin (m + 1)))),
    ∀ j, Ur (p + (0, consEquivL ℝ m (0, angularPeriod j))) = Ur p

/-- A constant admissible state is a right state. -/
theorem IsRightState.const {e : EquationOfState} {tstar : ℝ} {z : ℝ × ℝ} (hz : z ∈ e.domain)
    (v : EuclideanSpace ℝ (Fin (m + 1))) : IsRightState e tstar fun _ ↦ (z.1, v, z.2) :=
  ⟨EquationOfState.isSolution_const ((uniqueDiffOn_Ico 0 tstar).prod uniqueDiffOn_univ) v hz,
    contDiffOn_const, fun _ _ _ ↦ rfl⟩

/-! ### Constant right states -/

section Const

variable {e : EquationOfState} {ρ s tstar : ℝ} {w : EuclideanSpace ℝ (Fin (m + 1))}

private theorem acousticalCone_const (e : EquationOfState) (ρ s : ℝ)
    (w : EuclideanSpace ℝ (Fin (m + 1))) :
    e.acousticalCone (fun _ ↦ (ρ, w, s)) = fun _ ↦ (e.soundSpeed (ρ, s), w) :=
  funext fun _ ↦ e.acousticalCone_apply _ _

/-- The acoustical function `(w¹ + c) t - x¹` of a constant state of velocity `w`. -/
private theorem isAcousticalFunction_const_single (W : Set (ℝ × EuclideanSpace ℝ (Fin (m + 1))))
    (hW : UniqueDiffOn ℝ W) (e : EquationOfState) (ρ : ℝ) (w : EuclideanSpace ℝ (Fin (m + 1)))
    (s : ℝ) :
    IsAcousticalFunction (e.acousticalCone fun _ ↦ (ρ, w, s)) W
      (fun q ↦ (w 0 + e.soundSpeed (ρ, s)) * q.1 - q.2 0) := by
  have h := isAcousticalFunction_const hW (e.soundSpeed (ρ, s)) w
    (by simp : ‖single (0 : Fin (m + 1)) (1 : ℝ)‖ = 1) 0
  simpa [real_inner_comm w, acousticalCone_const] using h

/-- For a constant right state of velocity `w` and sound speed `c > 0` the domain `𝒟₀` is
`{x¹ > (w¹ + c) t}`. -/
theorem rightDomain_const (hc : 0 < e.soundSpeed (ρ, s)) :
    rightDomain e tstar (fun _ ↦ (ρ, w, s)) =
      {p : ℝ × EuclideanSpace ℝ (Fin (m + 1)) | p ∈ Ico 0 tstar ×ˢ univ ∧
        (w 0 + e.soundSpeed (ρ, s)) * p.1 < p.2 0} := by
  have hu := isAcousticalFunction_const_single (m := m) _
    ((uniqueDiffOn_Ico 0 tstar).prod uniqueDiffOn_univ) e ρ w s
  rw [acousticalCone_const] at hu
  have h := futureDomainOfDependence_eq_setOf_neg hu
    ((contDiff_const.mul contDiff_fst).sub ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (m + 1))).comp
      (ContinuousLinearMap.snd ℝ ℝ _)).contDiff).contDiffOn contDiffOn_const
    contDiffOn_const (fun _ _ ↦ hc) fun _ _ ↦
      ⟨max (e.soundSpeed (ρ, s)) ‖w‖, fun _ _ ↦ ⟨le_max_left _ _, le_max_right _ _⟩⟩
  rw [rightDomain_def, acousticalCone_const]
  convert h using 2
  · ext y
    simp only [mul_zero, zero_sub, neg_neg_iff_pos]
  · ext p
    simp only [sub_neg]

/-- For a constant right state of velocity `w` and sound speed `c > 0` the front `C₀` is
`{x¹ = (w¹ + c) t, 0 < t < t*}`. -/
theorem rightFront_const (hc : 0 < e.soundSpeed (ρ, s)) :
    rightFront e tstar (fun _ ↦ (ρ, w, s)) =
      {p : ℝ × EuclideanSpace ℝ (Fin (m + 1)) | p ∈ Ioo 0 tstar ×ˢ univ ∧
        (w 0 + e.soundSpeed (ρ, s)) * p.1 = p.2 0} := by
  have hu := isAcousticalFunction_const_single (m := m) _
    ((uniqueDiffOn_Ico 0 tstar).prod uniqueDiffOn_univ) e ρ w s
  have h := characteristicBoundary_setOf_neg hu
  simp only [sub_neg, sub_eq_zero] at h
  rw [rightFront_def, rightDomain_const hc, h]

/-- **The spacing of parallel plane fronts.** The function `u = σ t - x¹` has spacing `κ = 1` within
any set `W` of unique differentiability, so `κ / t → ∞` as `t → 0` along every curve `x` with
`(t, x(t)) ∈ W`. For `σ = w¹ + c` it is an acoustical function of the constant state with velocity
`w` and sound speed `c`, and its level sets are plane fronts; this parametrisation of them does not
satisfy the condition `κ / t → 1` of `TauCeti.CompressibleEuler.IsCenteredRarefaction`. -/
theorem tendsto_frontSpacing_const_div_atTop {W : Set (ℝ × EuclideanSpace ℝ (Fin (m + 1)))}
    (hW : UniqueDiffOn ℝ W) (σ : ℝ) {x : ℝ → EuclideanSpace ℝ (Fin (m + 1))}
    (hx : ∀ᶠ t in 𝓝[>] 0, (t, x t) ∈ W) :
    Tendsto (fun t ↦ frontSpacing W (fun q ↦ σ * q.1 - q.2 0) (t, x t) / t) (𝓝[>] 0) atTop := by
  refine tendsto_inv_nhdsGT_zero.congr' ?_
  filter_upwards [hx] with t ht
  set φ : ℝ × EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ :=
    σ • ContinuousLinearMap.fst ℝ ℝ _ - (EuclideanSpace.proj 0).comp (ContinuousLinearMap.snd ℝ ℝ _)
  have hd : fderivWithin ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin (m + 1)) ↦ σ * q.1 - q.2 0) W
      (t, x t) = φ := φ.hasFDerivWithinAt.fderivWithin (hW _ ht)
  rw [frontSpacing_eq_inv_norm (g := -single (0 : Fin (m + 1)) (1 : ℝ)) fun w ↦ ?_, norm_neg,
    PiLp.norm_single, norm_one, inv_one, one_div]
  rw [hd, inner_neg_left]
  simp [φ]

end Const

/-- A family of rarefaction fronts emanating from the surface `{t = 0, x¹ = 0}` and connected to
the right state `U_r`: conditions 1–3 of the definition of a family of centered rarefaction waves.
The data are the solution `U′` on `W`, the lift `X` of the chart from the coordinates `(t, u, ϑ)`,
and its inverse `Y`, whose second component is the acoustical function `u′`. -/
structure IsRarefactionFoliation (e : EquationOfState) (N : ℕ∞) (tstar ustar : ℝ)
    (Ur : ℝ × EuclideanSpace ℝ (Fin (m + 1)) → ℝ × EuclideanSpace ℝ (Fin (m + 1)) × ℝ)
    (W : Set (ℝ × EuclideanSpace ℝ (Fin (m + 1))))
    (U' : ℝ × EuclideanSpace ℝ (Fin (m + 1)) → ℝ × EuclideanSpace ℝ (Fin (m + 1)) × ℝ)
    (X : ℝ × ℝ × EuclideanSpace ℝ (Fin m) → ℝ × EuclideanSpace ℝ (Fin (m + 1)))
    (Y : ℝ × EuclideanSpace ℝ (Fin (m + 1)) → ℝ × ℝ × EuclideanSpace ℝ (Fin m)) : Prop where
  /-- The right state is a smooth periodic solution on `[0, t*) × ℝⁿ`. -/
  isRightState : IsRightState e tstar Ur
  /-- The time interval is not empty. -/
  tstar_pos : 0 < tstar
  /-- The range `[0, u*]` of the acoustical function is not trivial. -/
  ustar_pos : 0 < ustar
  /-- The wave is a classical solution on `W`. -/
  isSolution : e.IsSolution W U'
  /-- The wave lies in `{0 < t < t*}`, outside the domain `𝒟₀` of the right state. -/
  subset : W ⊆ (Ioo 0 tstar ×ˢ univ) \ rightDomain e tstar Ur
  /-- The wave is periodic in the angular variables. -/
  periodic : ∀ p ∈ W, ∀ j, U' (p + (0, consEquivL ℝ m (0, angularPeriod j))) = U' p
  /-- The chart commutes with the angular periods. -/
  chart_periodic : ∀ t ∈ Ico 0 tstar, ∀ u ∈ Icc 0 ustar, ∀ ϑ j,
    X (t, u, ϑ + angularPeriod j) = X (t, u, ϑ) + (0, consEquivL ℝ m (0, angularPeriod j))
  /-- The chart preserves the time. -/
  chart_fst : ∀ t ∈ Ico 0 tstar, ∀ u ∈ Icc 0 ustar, ∀ ϑ, (X (t, u, ϑ)).1 = t
  /-- The chart is of class `Cᴺ` for `t > 0`. -/
  contDiffOn_chart : ContDiffOn ℝ N X (Ioo 0 tstar ×ˢ Icc 0 ustar ×ˢ univ)
  /-- The chart is a bijection from `{t > 0}` onto `W`. -/
  bijOn_chart : BijOn X (Ioo 0 tstar ×ˢ Icc 0 ustar ×ˢ univ) W
  /-- `Y` is the inverse of the chart. -/
  leftInvOn : LeftInvOn Y X (Ioo 0 tstar ×ˢ Icc 0 ustar ×ˢ univ)
  /-- The inverse of the chart is of class `Cᴺ`. -/
  contDiffOn_symm : ContDiffOn ℝ N Y W
  /-- `u′ = u ∘ X⁻¹` is an acoustical function of the acoustical field of the wave. -/
  isAcousticalFunction : IsAcousticalFunction (e.acousticalCone U') W fun p ↦ (Y p).2.1
  /-- The front `{u′ = 0}` is the characteristic boundary `C₀` of the domain of the right state. -/
  setOf_eq_zero : {p ∈ W | (Y p).2.1 = 0} = rightFront e tstar Ur
  /-- In the coordinates `(t, u, ϑ)` the null generator `L` of the fronts is `∂ₜ`. -/
  hasDerivAt_chart : ∀ t ∈ Ioo 0 tstar, ∀ u ∈ Icc 0 ustar, ∀ ϑ,
    HasDerivAt (fun s ↦ X (s, u, ϑ))
      (nullGenerator (e.acousticalCone U') W (fun p ↦ (Y p).2.1) (X (t, u, ϑ))) t
  /-- The chart is continuous up to `t = 0`. -/
  continuousOn_chart : ContinuousOn X (Ico 0 tstar ×ˢ Icc 0 ustar ×ˢ univ)
  /-- All the fronts emanate from the surface `{t = 0, x¹ = 0}`. -/
  chart_zero : ∀ u ∈ Icc 0 ustar, ∀ ϑ, X (0, u, ϑ) = (0, consEquivL ℝ m (0, ϑ))
  /-- In the coordinates `(t, u, ϑ)` the wave extends to a `Cᴺ` map up to `t = 0`. -/
  exists_extension : ∃ V, ContDiffOn ℝ N V (Ico 0 tstar ×ˢ Icc 0 ustar ×ˢ univ) ∧
    EqOn V (U' ∘ X) (Ioo 0 tstar ×ˢ Icc 0 ustar ×ˢ univ)
  /-- The wave agrees with the right state on `C₀`. -/
  eqOn_rightFront : EqOn U' Ur (rightFront e tstar Ur)

/-- A family of centered rarefaction waves connected to the right state `U_r`: a family of
rarefaction fronts emanating from `{t = 0, x¹ = 0}` whose spacing satisfies `κ′ / t → 1` as
`t → 0` along each generator. -/
structure IsCenteredRarefaction (e : EquationOfState) (N : ℕ∞) (tstar ustar : ℝ)
    (Ur : ℝ × EuclideanSpace ℝ (Fin (m + 1)) → ℝ × EuclideanSpace ℝ (Fin (m + 1)) × ℝ)
    (W : Set (ℝ × EuclideanSpace ℝ (Fin (m + 1))))
    (U' : ℝ × EuclideanSpace ℝ (Fin (m + 1)) → ℝ × EuclideanSpace ℝ (Fin (m + 1)) × ℝ)
    (X : ℝ × ℝ × EuclideanSpace ℝ (Fin m) → ℝ × EuclideanSpace ℝ (Fin (m + 1)))
    (Y : ℝ × EuclideanSpace ℝ (Fin (m + 1)) → ℝ × ℝ × EuclideanSpace ℝ (Fin m)) : Prop
    extends IsRarefactionFoliation e N tstar ustar Ur W U' X Y where
  /-- The family is centered: `κ′ / t → 1` as `t → 0`. -/
  tendsto_frontSpacing : ∀ u ∈ Icc 0 ustar, ∀ ϑ, Tendsto
    (fun t ↦ frontSpacing W (fun p ↦ (Y p).2.1) (X (t, u, ϑ)) / t) (𝓝[>] 0) (𝓝 1)

variable {e : EquationOfState} {N : ℕ∞} {tstar ustar : ℝ}
  {Ur : ℝ × EuclideanSpace ℝ (Fin (m + 1)) → ℝ × EuclideanSpace ℝ (Fin (m + 1)) × ℝ}
  {W : Set (ℝ × EuclideanSpace ℝ (Fin (m + 1)))}
  {U' : ℝ × EuclideanSpace ℝ (Fin (m + 1)) → ℝ × EuclideanSpace ℝ (Fin (m + 1)) × ℝ}
  {X : ℝ × ℝ × EuclideanSpace ℝ (Fin m) → ℝ × EuclideanSpace ℝ (Fin (m + 1))}
  {Y : ℝ × EuclideanSpace ℝ (Fin (m + 1)) → ℝ × ℝ × EuclideanSpace ℝ (Fin m)}

namespace IsRarefactionFoliation

/-- The front `C₀` is contained in `W`. -/
theorem rightFront_subset (h : IsRarefactionFoliation e N tstar ustar Ur W U' X Y) :
    rightFront e tstar Ur ⊆ W := h.setOf_eq_zero ▸ sep_subset _ _

/-- The inverse of the chart maps `W` to the domain of the chart. -/
theorem mapsTo_symm (h : IsRarefactionFoliation e N tstar ustar Ur W U' X Y) :
    MapsTo Y W (Ioo 0 tstar ×ˢ Icc 0 ustar ×ˢ univ) :=
  h.leftInvOn.mapsTo h.bijOn_chart.surjOn

/-- `Y` is a right inverse of the chart on `W`. -/
theorem rightInvOn (h : IsRarefactionFoliation e N tstar ustar Ur W U' X Y) :
    RightInvOn Y X W :=
  h.bijOn_chart.surjOn.leftInvOn_of_rightInvOn h.leftInvOn

/-- The set `W` is invariant under the angular periods. -/
theorem add_angularPeriod_mem (h : IsRarefactionFoliation e N tstar ustar Ur W U' X Y)
    {p : ℝ × EuclideanSpace ℝ (Fin (m + 1))} (hp : p ∈ W) (j : Fin m → ℤ) :
    p + (0, consEquivL ℝ m (0, angularPeriod j)) ∈ W := by
  obtain ⟨⟨t, u, ϑ⟩, hq, rfl⟩ := h.bijOn_chart.surjOn hp
  rw [← h.chart_periodic t (Ioo_subset_Ico_self hq.1) u hq.2.1]
  exact h.bijOn_chart.mapsTo ⟨hq.1, hq.2.1, mem_univ _⟩

/-- **The function `u′` is nondecreasing along future causal curves** of the acoustical field of
the wave in `W`. -/
theorem le_of_isCausalCurve (h : IsRarefactionFoliation e N tstar ustar Ur W U' X Y) {J : Set ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin (m + 1))} (hx : IsCausalCurve (e.acousticalCone U') W J x)
    {t₁ t₂ : ℝ} (h₁ : t₁ ∈ J) (h₂ : t₂ ∈ J) (h₁₂ : t₁ ≤ t₂) :
    (Y (t₁, x t₁)).2.1 ≤ (Y (t₂, x t₂)).2.1 :=
  hx.monotoneOn h.isAcousticalFunction h.isSolution.uniqueDiffOn h₁ h₂ h₁₂

/-- **For `u₁ > u₂` the front `{u′ = u₁}` lies to the future of the front `{u′ = u₂}`.** A causal
curve in `W` that meets both fronts meets `{u′ = u₂}` strictly before `{u′ = u₁}`. -/
theorem lt_of_isCausalCurve (h : IsRarefactionFoliation e N tstar ustar Ur W U' X Y) {J : Set ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin (m + 1))} (hx : IsCausalCurve (e.acousticalCone U') W J x)
    {t₁ t₂ : ℝ} (h₁ : t₁ ∈ J) (h₂ : t₂ ∈ J)
    (h₁₂ : (Y (t₂, x t₂)).2.1 < (Y (t₁, x t₁)).2.1) : t₂ < t₁ :=
  lt_of_not_ge fun hle ↦ (h.le_of_isCausalCurve hx h₁ h₂ hle).not_gt h₁₂

end IsRarefactionFoliation

end Family

end TauCeti.CompressibleEuler
