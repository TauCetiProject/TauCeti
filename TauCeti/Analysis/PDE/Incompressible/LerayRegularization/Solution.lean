/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.LerayRegularization.Basic
public import TauCeti.Analysis.PDE.Incompressible.LinearStokes
import TauCeti.Analysis.PDE.Parabolic.Semilinear
import TauCeti.Analysis.Sobolev.WeakDeriv.Coordinates
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Solutions of Leray's regularized Navier–Stokes equations

Let `E` be a finite-dimensional real inner product space with an additive Haar measure `μ`, for
example Lebesgue measure, and let `ν > 0`. Leray constructs weak solutions of the Navier–Stokes
equations as limits of solutions of the regularized equations

`∂ₜu + ℙ ((ρ ⋆ u) · ∇) u = ν Δu + ℙf`, `div u = 0`, `u(a) = u₀`,

on `(a, b) × E`, in which the velocity that transports `u` is the mollification `ρ ⋆ u` of `u` by a
scalar kernel `ρ ∈ L²(E; ℝ)`, for a force `f ∈ L²(a, b; L²(E; E))` and an initial value
`u₀ ∈ L²_σ(E)`. This file proves that the regularized equations are globally well posed in the
energy class: for every `u₀` there is exactly one weak solution with a representative continuous in
time with values in `L²_σ(E)`, it exists on `[a, ∞)` when `f` is square integrable on every bounded
interval, and it satisfies the energy equality

`‖u(t)‖² + 2ν ∫ₛᵗ ‖∇u‖² = ‖u(s)‖² + 2 ∫ₛᵗ ⟪f, u⟫`.

The convective term drops out of the energy equality, so the energy of the regularized solutions is
bounded independently of `ρ`. These are the approximate solutions whose limit, as `ρ` runs through
a mollifying sequence, is a Leray–Hopf solution.

A weak solution (`TauCeti.IsLerayRegularizedSolution`) is a `u ∈ L²(a, b; H¹_σ(E))` such that, for
every `v ∈ H¹_σ(E)`,

`d/dt ∫ ⟪u, v⟫ = ∫ ⟪f, v⟫ - ν ∫ ⟪∇u, ∇v⟫ + ∫ ⟪u, ((ρ ⋆ u) · ∇) v⟫`

holds weakly on `(a, b)`, where matrices are paired by the Hilbert–Schmidt inner product. The last
term is `-⟪ℙ ((ρ ⋆ u) · ∇) u, v⟫` after an integration by parts, written with Leray's regularized
convective term `TauCeti.SolenoidalW1p.lerayConvectiveL`. It is defined for every `u ∈ L²_σ(E)`,
because `ρ ⋆ u` is bounded. For `ρ = 0` the equations are the linear Stokes system
(`TauCeti.isLerayRegularizedSolution_zero_iff`).

## Main declarations

* `TauCeti.IsLerayRegularizedSolution`: weak solutions of the regularized equations.
* `TauCeti.exists_isLerayRegularizedSolution`: **existence** on a bounded interval `[a, b]`, for
  every initial value `u₀ ∈ L²_σ(E)`, with a representative `w` continuous on `[a, b]` with values
  in `L²_σ(E)` and `w a = u₀`.
* `TauCeti.IsLerayRegularizedSolution.hasWeakLineDerivOn_gelfandDual`: the time derivative
  `ℙf - ℙ ((ρ ⋆ u) · ∇) u - ν A u` in the dual of `H¹_σ(E)`.
* `TauCeti.IsLerayRegularizedSolution.eqOn_and_ae_eq`: **uniqueness** among weak solutions with a
  continuous representative.
* `TauCeti.IsLerayRegularizedSolution.norm_sq_add_two_mul_integral_eq`: the **energy equality**.
* `TauCeti.exists_forall_isLerayRegularizedSolution`: **global existence** on `[a, ∞)`.

## The argument

In the Gelfand triple `H¹_σ(E) ↪ L²_σ(E) ↪ (H¹_σ(E))*` the equations are the abstract semilinear
parabolic equation `u' + ν A u = ℙf + N(u)`, where `A` is the gradient form and
`N(u) = -ℙ ((ρ ⋆ u) · ∇) u`. The nonlinearity is quadratic and bounded on `L²_σ(E)`, so it is
Lipschitz on bounded sets, and it is dissipative: `N(v) v = 0` for `v ∈ H¹_σ(E)`, because `ρ ⋆ v`
is solenoidal. So the semilinear theory of `TauCeti.Analysis.PDE.Parabolic.Semilinear` gives
existence on every bounded interval and uniqueness. The solutions on `[a, a + n]` agree on their
common intervals, and together they give the solution on `[a, ∞)`.

## References

* J. Leray, *Sur le mouvement d'un liquide visqueux emplissant l'espace*, Acta Math. **63**
  (1934), 193–248.
* W. S. Ozanski, B. C. Pooley, *Leray's fundamental work on the Navier–Stokes equations: a modern
  review of Sur le mouvement d'un liquide visqueux emplissant l'espace*, arXiv:1708.09787,
  Theorem 4.2 (global existence and the energy equality for the regularized equations).
* R. Temam, *Navier–Stokes Equations: Theory and Numerical Analysis*, AMS Chelsea, 2001,
  Chapter III, §1 (evolution equations in a Gelfand triple).
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Set Filter Topology TopologicalSpace ContinuousLinearMap SolenoidalW1p
open scoped ENNReal NNReal InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- **Weak solutions of Leray's regularized Navier–Stokes equations**
`∂ₜu + ℙ ((ρ ⋆ u) · ∇) u = ν Δu + ℙf`, `div u = 0` on `(a, b) × E`, for a scalar kernel
`ρ ∈ L²(E; ℝ)`: functions `u ∈ L²(a, b; H¹_σ(E))` that satisfy the equation weakly in time when
tested against any `v ∈ H¹_σ(E)`. The convective term `ℙ ((ρ ⋆ u) · ∇) u` acts on `v` by
`TauCeti.SolenoidalW1p.lerayConvectiveL`, as `-∫ ⟪u, ((ρ ⋆ u) · ∇) v⟫`
(`TauCeti.SolenoidalW1p.lerayConvectiveL_apply_apply_apply`). The pressure does not appear, because
`v` is solenoidal. The measure `μ` on `E` must be an additive Haar measure.

The initial value is not part of the definition. It is the value at `a` of a continuous
representative, which exists for the solutions of `TauCeti.exists_isLerayRegularizedSolution`. -/
structure IsLerayRegularizedSolution (ν : ℝ) (ρ : Lp ℝ 2 μ) (f : ℝ → Lp E 2 μ) (a b : ℝ)
    (u : ℝ → SolenoidalW1p E 2 μ) : Prop where
  /-- A weak solution lies in `L²(a, b; H¹_σ(E))`. -/
  memLp : MemLp u 2 (volume.restrict (Ioo a b))
  /-- For every `v ∈ H¹_σ(E)`, the function `∫ ⟪u, v⟫` of time has weak derivative
  `∫ ⟪f, v⟫ - ν ∫ ⟪∇u, ∇v⟫ - ⟪ℙ ((ρ ⋆ u) · ∇) u, v⟫` on `(a, b)`. -/
  hasWeakLineDerivOn (v : SolenoidalW1p E 2 μ) :
    HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun t ↦ ⟪(toLpL E 2 μ (u t) : Lp E 2 μ), toLpL E 2 μ v⟫_ℝ)
      (fun t ↦ ⟪f t, toLpL E 2 μ v⟫_ℝ - ν * gradientForm μ (u t) v -
        lerayConvectiveL ρ (toLpL E 2 μ (u t)) (toLpL E 2 μ (u t)) v) 1

variable {ν a b : ℝ} {ρ : Lp ℝ 2 μ} {f : ℝ → Lp E 2 μ} {u u₁ u₂ : ℝ → SolenoidalW1p E 2 μ}
  {w w₁ w₂ : ℝ → (solenoidalLp E 2 μ).toSubmodule}

/-- **Without the convective term, the regularized equations are the linear Stokes system.** For
the kernel `ρ = 0`, the weak solutions are those of the linear Stokes system with the force `f` and
no matrix force. -/
theorem isLerayRegularizedSolution_zero_iff :
    IsLerayRegularizedSolution ν (0 : Lp ℝ 2 μ) f a b u ↔ IsLinearStokesSolution ν f 0 a b u := by
  refine ⟨fun h ↦ ⟨h.memLp, fun v ↦ ?_⟩, fun h ↦ ⟨h.memLp, fun v ↦ ?_⟩⟩ <;>
    exact (h.hasWeakLineDerivOn v).congr_ae_deriv (.of_forall fun t ↦ by simp [sub_eq_add_neg])

namespace IsLerayRegularizedSolution

/-- **Restriction in time.** A weak solution on `(a, b)` is a weak solution on every subinterval
`(a', b')`. -/
theorem mono (h : IsLerayRegularizedSolution ν ρ f a b u) {a' b' : ℝ} (ha : a ≤ a')
    (hb : b' ≤ b) : IsLerayRegularizedSolution ν ρ f a' b' u where
  memLp := h.memLp.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo ha hb) le_rfl)
  hasWeakLineDerivOn v :=
    (h.hasWeakLineDerivOn v).mono (Ω' := ⟨Ioo a' b', isOpen_Ioo⟩) (Ioo_subset_Ioo ha hb)

/-- Being a weak solution depends only on the class of `u` up to equality almost everywhere on
`(a, b)`. -/
theorem congr_ae (h : IsLerayRegularizedSolution ν ρ f a b u₁)
    (hu : u₁ =ᵐ[volume.restrict (Ioo a b)] u₂) : IsLerayRegularizedSolution ν ρ f a b u₂ where
  memLp := h.memLp.ae_eq hu
  hasWeakLineDerivOn v := by
    refine ((h.hasWeakLineDerivOn v).congr_ae ?_).congr_ae_deriv ?_ <;>
      filter_upwards [hu] with t ht <;> rw [ht]

/-- **The time derivative of a regularized solution.** If `f ∈ L²(a, b; L²)`, then a weak solution
`u`, as a function with values in the dual of `H¹_σ(E)` through the Gelfand triple, has the weak
time derivative `ℙf - ℙ ((ρ ⋆ u) · ∇) u - ν A u` on `(a, b)`, where `A` is the gradient form
`TauCeti.SolenoidalW1p.gradientForm`. -/
theorem hasWeakLineDerivOn_gelfandDual (h : IsLerayRegularizedSolution ν ρ f a b u)
    (hf : MemLp f 2 (volume.restrict (Ioo a b))) :
    HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun t ↦ (toLpL E 2 μ).gelfandDual (toLpL E 2 μ (u t)))
      (fun t ↦ (toLpL E 2 μ).gelfandDual (solenoidalProjection μ (f t)) +
        -lerayConvectiveL ρ (toLpL E 2 μ (u t)) (toLpL E 2 μ (u t)) -
        (ν • gradientForm μ) (u t)) 1 := by
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  have hι := (toLpL E 2 μ).comp_memLp' h.memLp
  refine hasWeakLineDerivOn_of_forall_clm_comp ?_ ?_
    (fun v : SolenoidalW1p E 2 μ ↦ apply ℝ ℝ v) (fun _ _ hyz ↦ ContinuousLinearMap.ext hyz)
    fun v ↦ ((h.hasWeakLineDerivOn v).congr_ae (.of_forall fun t ↦ ?_)).congr_ae_deriv
      (.of_forall fun t ↦ ?_)
  · exact IntegrableOn.locallyIntegrableOn
      ((((toLpL E 2 μ).gelfandDual.comp (toLpL E 2 μ)).comp_memLp' h.memLp).integrable one_le_two)
  · refine IntegrableOn.locallyIntegrableOn ?_
    refine ((((toLpL E 2 μ).gelfandDual.comp (solenoidalProjection μ)).comp_memLp' hf).integrable
      one_le_two |>.add ?_).sub (((ν • gradientForm μ).comp_memLp' h.memLp).integrable one_le_two)
    exact memLp_one_iff_integrable.1 ((lerayConvectiveL ρ).memLp_of_bilin 1 hι hι) |>.neg
  · simp
  · simp only [apply_apply, add_apply, sub_apply, neg_apply, smul_apply, smul_eq_mul,
      gelfandDual_toLpL_solenoidalProjection_apply]
    ring

/-- The time derivative of a weak solution with a continuous representative lies in
`L²(a, b; (H¹_σ)*)`. -/
private theorem memLp_deriv (h : IsLerayRegularizedSolution ν ρ f a b u)
    (hf : MemLp f 2 (volume.restrict (Ioo a b))) (hw : ContinuousOn w (Icc a b))
    (hae : (fun t ↦ toLpL E 2 μ (u t)) =ᵐ[volume.restrict (Ioo a b)] w) :
    MemLp (fun t ↦ (toLpL E 2 μ).gelfandDual (solenoidalProjection μ (f t)) +
        -lerayConvectiveL ρ (toLpL E 2 μ (u t)) (toLpL E 2 μ (u t)) -
        (ν • gradientForm μ) (u t)) 2 (volume.restrict (Ioo a b)) := by
  -- Along the continuous representative, the convective term is continuous on `[a, b]`.
  have hN : ContinuousOn (fun t ↦ -lerayConvectiveL ρ (w t) (w t)) (Icc a b) :=
    ((lerayConvectiveL ρ).continuous₂.comp_continuousOn (hw.prodMk hw)).neg
  refine ((((toLpL E 2 μ).gelfandDual.comp (solenoidalProjection μ)).comp_memLp' hf).add
    ((hN.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self 2).ae_eq ?_)).sub ((ν • gradientForm μ).comp_memLp' h.memLp)
  filter_upwards [hae] with t ht
  rw [ht]

/-- **Uniqueness for Leray's regularized equations.** For `ν > 0` and `f ∈ L²(a, b; L²)`, if the
continuous representatives of two weak solutions agree at `a`, then they agree on `[a, b]`, and the
solutions agree almost everywhere on `(a, b)`. -/
theorem eqOn_and_ae_eq (hν : 0 < ν) (h₁ : IsLerayRegularizedSolution ν ρ f a b u₁)
    (h₂ : IsLerayRegularizedSolution ν ρ f a b u₂) (hf : MemLp f 2 (volume.restrict (Ioo a b)))
    (hw₁ : ContinuousOn w₁ (Icc a b))
    (hae₁ : (fun t ↦ toLpL E 2 μ (u₁ t)) =ᵐ[volume.restrict (Ioo a b)] w₁)
    (hw₂ : ContinuousOn w₂ (Icc a b))
    (hae₂ : (fun t ↦ toLpL E 2 μ (u₂ t)) =ᵐ[volume.restrict (Ioo a b)] w₂)
    (h₀ : w₁ a = w₂ a) :
    EqOn w₁ w₂ (Icc a b) ∧ u₁ =ᵐ[volume.restrict (Ioo a b)] u₂ := by
  -- The nonlinearity is Lipschitz on balls about the origin, hence locally Lipschitz.
  have hN : LocallyLipschitz fun x : (solenoidalLp E 2 μ).toSubmodule ↦ -lerayConvectiveL ρ x x :=
    fun x ↦ ⟨_, _, Metric.closedBall_mem_nhds_of_mem (mem_ball_zero_iff.2 (by
      simp only [NNReal.coe_add, coe_nnNorm, NNReal.coe_one, lt_add_one])),
      (lipschitzOnWith_lerayConvectiveL_apply_self ρ (‖x‖₊ + 1)).neg⟩
  refine HasWeakLineDerivOn.eqOn_and_ae_eq_of_gelfandDual_of_locallyLipschitz
    (A := fun _ ↦ ν • gradientForm μ)
    (f := fun t ↦ (toLpL E 2 μ).gelfandDual (solenoidalProjection μ (f t))) hN
    (h₁.hasWeakLineDerivOn_gelfandDual hf) (h₂.hasWeakLineDerivOn_gelfandDual hf) h₁.memLp
    (h₁.memLp_deriv hf hw₁ hae₁) h₂.memLp (h₂.memLp_deriv hf hw₂ hae₂) hν hν.le
    (.of_forall fun _ ↦ mul_norm_sq_sub_le_smul_gradientForm hν.le) ?_ ?_ hw₁ hae₁ hw₂ hae₂ h₀
  · filter_upwards [hae₁] with t ht
    rw [sub_add_cancel, ht]
  · filter_upwards [hae₂] with t ht
    rw [sub_add_cancel, ht]

/-- The force term `⟪f, u⟫` of a weak solution of Leray's regularized equations is integrable on
`(a, b)` for `f ∈ L²(a, b; L²)`. -/
theorem integrableOn_inner (h : IsLerayRegularizedSolution ν ρ f a b u)
    (hf : MemLp f 2 (volume.restrict (Ioo a b))) :
    IntegrableOn (fun r ↦ ⟪f r, (toLpL E 2 μ (u r) : Lp E 2 μ)⟫_ℝ) (Ioo a b) :=
  memLp_one_iff_integrable.1 ((innerSL ℝ).memLp_of_bilin 1 hf
    ((Submodule.subtypeL _ ∘L toLpL E 2 μ).comp_memLp' h.memLp))

/-- **The energy equality for Leray's regularized equations.** For `f ∈ L²(a, b; L²)`, the
continuous representative `w` of a weak solution `u` satisfies, for all `s, t ∈ [a, b]`,
`‖w t‖² + 2ν ∫ₛᵗ ‖∇u‖² = ‖w s‖² + 2 ∫ₛᵗ ⟪f, u⟫`, with `L²` norms and inner products in space. Here
`‖∇u‖²` is `TauCeti.SolenoidalW1p.gradientForm` on the diagonal. The convective term does not
contribute, so the identity does not depend on the kernel `ρ`. -/
theorem norm_sq_add_two_mul_integral_eq (h : IsLerayRegularizedSolution ν ρ f a b u)
    (hf : MemLp f 2 (volume.restrict (Ioo a b))) (hw : ContinuousOn w (Icc a b))
    (hae : (fun t ↦ toLpL E 2 μ (u t)) =ᵐ[volume.restrict (Ioo a b)] w) {s t : ℝ}
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    ‖w t‖ ^ 2 + 2 * ν * ∫ r in s..t, gradientForm μ (u r) (u r) =
      ‖w s‖ ^ 2 + 2 * ∫ r in s..t, ⟪f r, (toLpL E 2 μ (u r) : Lp E 2 μ)⟫_ℝ := by
  have hid := (h.hasWeakLineDerivOn_gelfandDual hf).norm_sq_sub_norm_sq_eq_of_gelfandDual h.memLp
    (h.memLp_deriv hf hw hae) hw hae hs ht
  -- Tested with the solution itself, the convective term vanishes.
  simp only [add_apply, sub_apply, neg_apply, smul_apply, smul_eq_mul,
    gelfandDual_toLpL_solenoidalProjection_apply, lerayConvectiveL_apply_toLpL_apply_self, neg_zero,
    add_zero] at hid
  have hD : IntegrableOn (fun r ↦ ν * gradientForm μ (u r) (u r)) (Ioo a b) :=
    (((gradientForm μ).comp_memLp' h.memLp).integrable_apply h.memLp).const_mul ν
  rw [intervalIntegral.integral_sub
    ((h.integrableOn_inner hf).intervalIntegrable_of_mem_Icc hs ht)
    (hD.intervalIntegrable_of_mem_Icc hs ht), intervalIntegral.integral_const_mul] at hid
  linarith

end IsLerayRegularizedSolution

/-- **Existence for Leray's regularized equations.** For `ν > 0`, a scalar kernel `ρ ∈ L²(E; ℝ)`,
`f ∈ L²(a, b; L²(E; E))` and `u₀ ∈ L²_σ(E)` there is a weak solution on `(a, b)` whose continuous
representative `w` starts at `w a = u₀`. Neither the data nor the interval has to be small. The
solution is unique among weak solutions with a continuous representative, by
`TauCeti.IsLerayRegularizedSolution.eqOn_and_ae_eq`. -/
theorem exists_isLerayRegularizedSolution (hν : 0 < ν) (hab : a ≤ b) (ρ : Lp ℝ 2 μ)
    (hf : MemLp f 2 (volume.restrict (Ioo a b))) (u₀ : (solenoidalLp E 2 μ).toSubmodule) :
    ∃ (u : ℝ → SolenoidalW1p E 2 μ) (w : ℝ → (solenoidalLp E 2 μ).toSubmodule),
      IsLerayRegularizedSolution ν ρ f a b u ∧ ContinuousOn w (Icc a b) ∧
        (fun t ↦ toLpL E 2 μ (u t)) =ᵐ[volume.restrict (Ioo a b)] w ∧ w a = u₀ := by
  obtain ⟨u, w, hu, -, hd, hw, hae, hw₀⟩ := exists_hasWeakLineDerivOn_gelfandDual_of_apply_nonpos
    (A := fun _ ↦ ν • gradientForm μ) (N := fun x ↦ -lerayConvectiveL ρ x x)
    (f := fun t ↦ (toLpL E 2 μ).gelfandDual (solenoidalProjection μ (f t)))
    (denseRange_toLpL (p := 2) ENNReal.ofNat_ne_top) hab
    (fun _ _ ↦ aestronglyMeasurable_const) (.of_forall fun _ ↦ le_rfl) hν
    (.of_forall fun _ ↦ mul_norm_sq_sub_le_smul_gradientForm hν.le)
    (((toLpL E 2 μ).gelfandDual.comp (solenoidalProjection μ)).comp_memLp' hf)
    (fun r ↦ ⟨_, (lipschitzOnWith_lerayConvectiveL_apply_self ρ r.toNNReal).neg.mono
      (Metric.closedBall_subset_closedBall (Real.le_coe_toNNReal r))⟩)
    (fun v ↦ by rw [neg_apply, lerayConvectiveL_apply_toLpL_apply_self, neg_zero]) u₀
  refine ⟨u, w, ⟨hu, fun v ↦ ?_⟩, hw, hae, hw₀⟩
  refine ((hd.clm_comp (apply ℝ ℝ v)).congr_ae (.of_forall fun t ↦ ?_)).congr_ae_deriv ?_
  · simp
  · filter_upwards [hae] with t ht
    simp only [apply_apply, add_apply, sub_apply, neg_apply, smul_apply, smul_eq_mul,
      gelfandDual_toLpL_solenoidalProjection_apply, ht]
    ring

/-- The solutions on `[a, a + m]` and `[a, a + n]` agree on the shorter interval. -/
private theorem eqOn_and_ae_eq_of_le (hν : 0 < ν)
    (hf : ∀ b, MemLp f 2 (volume.restrict (Ioo a b)))
    {U : ℕ → ℝ → SolenoidalW1p E 2 μ} {W : ℕ → ℝ → (solenoidalLp E 2 μ).toSubmodule}
    (hU : ∀ n : ℕ, IsLerayRegularizedSolution ν ρ f a (a + n) (U n))
    (hW : ∀ n : ℕ, ContinuousOn (W n) (Icc a (a + n)))
    (hae : ∀ n : ℕ, (fun t ↦ toLpL E 2 μ (U n t)) =ᵐ[volume.restrict (Ioo a (a + n))] W n)
    (hW₀ : ∀ m n : ℕ, W m a = W n a) {m n : ℕ} (hmn : m ≤ n) :
    EqOn (W m) (W n) (Icc a (a + m)) ∧ U m =ᵐ[volume.restrict (Ioo a (a + m))] U n := by
  have hle : a + m ≤ a + n := by gcongr
  exact (hU m).eqOn_and_ae_eq hν ((hU n).mono le_rfl hle) (hf _) (hW m) (hae m)
    ((hW n).mono (Icc_subset_Icc_right hle))
    (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hle) (hae n)) (hW₀ m n)

/-- **Global existence for Leray's regularized equations.** For `ν > 0`, a scalar kernel
`ρ ∈ L²(E; ℝ)`, a force `f` square integrable on every bounded interval and `u₀ ∈ L²_σ(E)` there is
a function `u` that is a weak solution on `(a, b)` for every `b`, with a representative `w`
continuous on `[a, ∞)` with values in `L²_σ(E)` and `w a = u₀`. On each `[a, b]` it is unique
among weak solutions with a continuous representative, by
`TauCeti.IsLerayRegularizedSolution.eqOn_and_ae_eq`, and it satisfies the energy equality
`TauCeti.IsLerayRegularizedSolution.norm_sq_add_two_mul_integral_eq`. -/
theorem exists_forall_isLerayRegularizedSolution (hν : 0 < ν) (ρ : Lp ℝ 2 μ)
    (hf : ∀ b, MemLp f 2 (volume.restrict (Ioo a b))) (u₀ : (solenoidalLp E 2 μ).toSubmodule) :
    ∃ (u : ℝ → SolenoidalW1p E 2 μ) (w : ℝ → (solenoidalLp E 2 μ).toSubmodule),
      (∀ b, IsLerayRegularizedSolution ν ρ f a b u) ∧ ContinuousOn w (Ici a) ∧
        (∀ b, (fun t ↦ toLpL E 2 μ (u t)) =ᵐ[volume.restrict (Ioo a b)] w) ∧ w a = u₀ := by
  choose U W hU hW hae hW₀ using fun n : ℕ ↦ exists_isLerayRegularizedSolution hν
    (le_add_of_nonneg_right n.cast_nonneg) ρ (hf (a + n)) u₀
  have hcompat {m n : ℕ} (hmn : m ≤ n) :=
    eqOn_and_ae_eq_of_le hν hf hU hW hae (fun m n ↦ (hW₀ m).trans (hW₀ n).symm) hmn
  -- At time `t`, use the solution on `[a, a + k t]`, where `t < a + k t`.
  set k : ℝ → ℕ := fun t ↦ ⌊t - a⌋₊ + 1
  have hk (t : ℝ) : t < a + k t := by
    have := Nat.lt_floor_add_one (t - a)
    push_cast [k]
    linarith
  -- On `[a, a + n]`, the glued representative is the one on `[a, a + n]`.
  have hWn (n : ℕ) : EqOn (fun t ↦ W (k t) t) (W n) (Icc a (a + n)) := fun t ht ↦ by
    rcases le_total (k t) n with h | h
    · exact (hcompat h).1 ⟨ht.1, (hk t).le⟩
    · exact ((hcompat h).1 ht).symm
  -- On `(a, a + n)`, the glued solution is almost everywhere the one on `(a, a + n)`.
  have hUn (n : ℕ) : (fun t ↦ U (k t) t) =ᵐ[volume.restrict (Ioo a (a + n))] U n := by
    have hall : ∀ᵐ t ∂volume, ∀ m : ℕ, t ∈ Ioo a (a + m) → t ∈ Ioo a (a + n) → U m t = U n t := by
      refine ae_all_iff.2 fun m ↦ ?_
      rcases le_total m n with h | h
      · filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 (hcompat h).2] with t ht hm _
        exact ht hm
      · filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 (hcompat h).2] with t ht _ hn
        exact (ht hn).symm
    filter_upwards [ae_restrict_of_ae hall, ae_restrict_mem measurableSet_Ioo] with t ht htn
    exact ht (k t) ⟨htn.1, hk t⟩ htn
  refine ⟨fun t ↦ U (k t) t, fun t ↦ W (k t) t, fun b ↦ ?_, fun t ht ↦ ?_, fun b ↦ ?_, hW₀ _⟩
  · obtain ⟨n, hn⟩ := exists_nat_ge (b - a)
    have hbn : b ≤ a + n := by linarith
    exact ((hU n).mono le_rfl hbn).congr_ae
      (EventuallyEq.symm (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hbn) (hUn n)))
  · obtain ⟨n, hn⟩ := exists_nat_gt (t - a)
    have hnhds : Icc a (a + n) ∈ 𝓝[Ici a] t :=
      mem_nhdsWithin.2 ⟨Iio (a + n), isOpen_Iio, by simp only [mem_Iio]; linarith,
        fun s hs ↦ ⟨hs.2, hs.1.le⟩⟩
    exact (((hW n).congr (hWn n)) t ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin hnhds
  · obtain ⟨n, hn⟩ := exists_nat_ge (b - a)
    have hsub : Ioo a b ⊆ Ioo a (a + n) := Ioo_subset_Ioo_right (by linarith)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (hUn n),
      ae_restrict_of_ae_restrict_of_subset hsub (hae n), ae_restrict_mem measurableSet_Ioo]
      with t hu hw htb
    rw [hu, hw]
    exact (hWn n ⟨htb.1.le, (htb.2.trans_le (by linarith)).le⟩).symm

end TauCeti
