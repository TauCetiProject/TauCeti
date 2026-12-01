/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Inner
public import TauCeti.Analysis.PDE.Incompressible.LerayProjection
public import TauCeti.Analysis.PDE.Incompressible.Sobolev
import TauCeti.Analysis.ODE.Gronwall.Quadratic
import TauCeti.Analysis.PDE.Parabolic.IntegrableForcing
import TauCeti.Analysis.Sobolev.WeakDeriv.Coordinates
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn
import TauCeti.MeasureTheory.Function.LpSeminorm.HilbertSchmidt
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# The linear Stokes system

Let `E` be a finite-dimensional real inner product space and let `ν > 0`. The linear Stokes system

`∂ₜu - ν Δu + ∇p = f + div F`, `div u = 0`, `u(a) = u₀`

on `(a, b) × E` has a force `f ∈ L¹(a, b; L²(E; E))`, the divergence `(div F)ⱼ = ∂ₖFⱼₖ` of a matrix
field `F ∈ L²(a, b; L²)` and an initial value `u₀ ∈ L²_σ(E)`. This file proves that it has exactly
one weak solution, that the solution is continuous with values in `L²_σ(E)`, and that it satisfies
the energy equality. These are the linear estimates on which the existence theory of weak solutions
of the Navier–Stokes equations rests.

A weak solution (`TauCeti.IsLinearStokesSolution`) is a `u ∈ L²(a, b; H¹_σ(E))` such that, for every
`v ∈ H¹_σ(E)`,

`d/dt ∫ ⟪u, v⟫ = ∫ ⟪f, v⟫ - ∫ ⟪F, ∇v⟫ - ν ∫ ⟪∇u, ∇v⟫`

holds weakly on `(a, b)`, where matrices are paired by the Hilbert–Schmidt inner product. Since `v`
is solenoidal, the pressure does not appear. A gradient in `f` changes only the pressure, so the
solutions depend on `f` only through its Leray projection `ℙf`
(`TauCeti.IsLinearStokesSolution.congr_lerayProjection`). For instance, if `f` is the gradient of a
test function at every time, then the solutions are those for `f = 0`.

## Main declarations

* `TauCeti.SolenoidalW1p.gradientForm`: the form `(u, v) ↦ ∫ ⟪∇u, ∇v⟫` on `H¹_σ(E)`. On the diagonal
  it is `‖∇u‖²_{L²}`, with pointwise Hilbert–Schmidt norms
  (`TauCeti.SolenoidalW1p.gradientForm_apply_self`).
* `TauCeti.SolenoidalW1p.divergenceL`: the functional `v ↦ -∫ ⟪F, ∇v⟫` of `div F` on `H¹_σ(E)`.
* `TauCeti.IsLinearStokesSolution`: weak solutions of the linear Stokes system.
* `TauCeti.exists_isLinearStokesSolution`: **existence** for every initial value `u₀ ∈ L²_σ(E)`.
* `TauCeti.IsLinearStokesSolution.exists_continuousOn_ae_eq`: every weak solution has a
  representative `w` continuous on `[a, b]` with values in `L²_σ(E)`.
* `TauCeti.IsLinearStokesSolution.eqOn_and_ae_eq`: **uniqueness**. Two weak solutions with the same
  initial value agree.
* `TauCeti.IsLinearStokesSolution.norm_sq_add_two_mul_integral_eq`: the **energy equality**
  `‖w t‖² + 2ν ∫ₛᵗ ‖∇u‖² = ‖w s‖² + 2 ∫ₛᵗ ⟪f, w⟫ - 2 ∫ₛᵗ ⟪F, ∇u⟫`. For `f = 0` and `F = 0` it says
  that the energy lost between two times is `2ν ∫ₛᵗ ‖∇u‖²`.
* `TauCeti.IsLinearStokesSolution.norm_add_sqrt_le`: the estimate
  `‖w t‖ + √ν ‖∇u‖_{L²(a, t; L²)} ≤ 3 (‖w a‖ + ‖f‖_{L¹(a, t; L²)} + ν^{-1/2} ‖F‖_{L²(a, t; L²)})`,
  in which the constant depends neither on `ν` nor on the dimension or the length of the interval.

## The argument

In the Gelfand triple `H¹_σ(E) ↪ L²_σ(E) ↪ (H¹_σ(E))*`, the system is the abstract parabolic
equation `u' + ν A u = div F + ℙf`, where `A` is the gradient form. It satisfies Gårding's
inequality with the constants `ν` and `ν`. The forcing is the sum of `div F ∈ L²(a, b; (H¹_σ)*)` and
`ℙf ∈ L¹(a, b; L²_σ)`, so the theory of `TauCeti.Analysis.PDE.Parabolic.IntegrableForcing` applies.
The general estimate there grows exponentially with the length of the interval. The estimate here
follows from the energy equality, Young's inequality for `div F` and a quadratic Grönwall
inequality.

## References

* R. Temam, *Navier–Stokes Equations: Theory and Numerical Analysis*, AMS Chelsea, 2001,
  Chapter III, §1 (the linear evolution equations, by the Gelfand triple).
* W. S. Ozanski, B. C. Pooley, *Leray's fundamental work on the Navier–Stokes equations: a modern
  review of Sur le mouvement d'un liquide visqueux emplissant l'espace*, arXiv:1708.09787,
  Lemma 2.1 and Theorem 2.5 (the energy equality and uniqueness in dimension three, for `f`
  continuous in time and `F = 0`).
* T. Tao, *254A, Notes 1: Local well-posedness of the Navier–Stokes equations*, Exercise 27 (the
  estimate with both kinds of force, for the heat equation).
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Set TopologicalSpace ContinuousLinearMap Filter Real
open scoped ENNReal InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsFiniteMeasureOnCompacts μ]

namespace SolenoidalW1p

variable (μ) in
/-- The functional of `div F` on `H¹_σ(E)`, for a matrix field `F ∈ L²`: it sends `v` to
`-∫ ⟪F, ∇v⟫`, where matrices are paired by the Hilbert–Schmidt inner product. -/
def divergenceL : Lp (E →L[ℝ] E) 2 μ →L[ℝ] StrongDual ℝ (SolenoidalW1p E 2 μ) :=
  -((precomp ℝ (weakFDerivL E 2 μ)).comp ((hilbertSchmidtInnerSL E E).lpPairing μ 2 2))

/-- The functional of `div F` sends `v` to `-∫ ⟪F, ∇v⟫`. -/
@[simp]
theorem divergenceL_apply_apply (F : Lp (E →L[ℝ] E) 2 μ) (v : SolenoidalW1p E 2 μ) :
    divergenceL μ F v = -∫ x, (F x).hilbertSchmidtInner (weakFDerivL E 2 μ v x) ∂μ := by
  simp only [divergenceL, neg_apply, comp_apply, precomp_apply, lpPairing_eq_integral,
    hilbertSchmidtInnerSL_apply_apply]

variable (μ) in
/-- The **gradient form** `(u, v) ↦ ∫ ⟪∇u, ∇v⟫` on `H¹_σ(E)`, where matrices are paired by the
Hilbert–Schmidt inner product. As a map `H¹_σ(E) → (H¹_σ(E))*` it is the Stokes operator. -/
def gradientForm : SolenoidalW1p E 2 μ →L[ℝ] StrongDual ℝ (SolenoidalW1p E 2 μ) :=
  -(divergenceL μ).comp (weakFDerivL E 2 μ)

/-- The gradient form is `∫ ⟪∇u, ∇v⟫`. -/
@[simp]
theorem gradientForm_apply_apply (u v : SolenoidalW1p E 2 μ) :
    gradientForm μ u v = ∫ x, (weakFDerivL E 2 μ u x).hilbertSchmidtInner
      (weakFDerivL E 2 μ v x) ∂μ := by
  rw [gradientForm, neg_apply, neg_apply, comp_apply, divergenceL_apply_apply, neg_neg]

/-- On the diagonal, the gradient form is `‖∇u‖²_{L²}`, with pointwise Hilbert–Schmidt norms. -/
theorem gradientForm_apply_self (u : SolenoidalW1p E 2 μ) :
    gradientForm μ u u = ∫ x, (weakFDerivL E 2 μ u x).hilbertSchmidtNorm ^ 2 ∂μ := by
  simp only [gradientForm_apply_apply, hilbertSchmidtInner_self_eq_sq_hilbertSchmidtNorm]

/-- The gradient form is symmetric. -/
theorem gradientForm_comm (u v : SolenoidalW1p E 2 μ) :
    gradientForm μ u v = gradientForm μ v u := by
  simp only [gradientForm_apply_apply, hilbertSchmidtInner_comm]

/-- The gradient form is nonnegative on the diagonal. -/
theorem gradientForm_self_nonneg (u : SolenoidalW1p E 2 μ) : 0 ≤ gradientForm μ u u := by
  rw [gradientForm_apply_self]
  positivity

/-- **Gårding's inequality** for the gradient form: `ν ‖v‖²_{H¹} - ν ‖v‖²_{L²} ≤ ν ‖∇v‖²_{L²}`. The
norm of `H¹_σ(E)` measures `∇v` in operator norm, which is at most the Hilbert–Schmidt norm. -/
theorem mul_norm_sq_sub_le_smul_gradientForm {ν : ℝ} (hν : 0 ≤ ν) (v : SolenoidalW1p E 2 μ) :
    ν * ‖v‖ ^ 2 - ν * ‖toLpL E 2 μ v‖ ^ 2 ≤ (ν • gradientForm μ) v v := by
  have hle : ‖weakFDerivL E 2 μ v‖ ^ 2 ≤ gradientForm μ v v := by
    rw [gradientForm_apply_self, ← Lp.integral_norm_sq_eq_norm_sq]
    refine integral_mono_of_nonneg (.of_forall fun _ ↦ by positivity)
      (Lp.memLp _).hilbertSchmidtNorm.integrable_sq (.of_forall fun x ↦ ?_)
    obtain ⟨_, b, -⟩ := exists_hilbertBasis ℝ E
    exact pow_le_pow_left₀ (norm_nonneg _)
      (norm_le_hilbertSchmidtNorm _ b (hilbertSchmidtEnergy_ne_top _ b)) 2
  rw [smul_apply, smul_apply, smul_eq_mul, norm_sq_eq_norm_toLpL_sq_add_norm_weakFDerivL_sq]
  nlinarith

/-- **Young's inequality** for the functional of `div F`:
`2 ⟨div F, u⟩ ≤ ν ‖∇u‖²_{L²} + ν⁻¹ ‖F‖²_{L²}`, with pointwise Hilbert–Schmidt norms. -/
theorem two_mul_divergenceL_le {ν : ℝ} (hν : 0 < ν) (F : Lp (E →L[ℝ] E) 2 μ)
    (u : SolenoidalW1p E 2 μ) :
    2 * divergenceL μ F u ≤
      ν * gradientForm μ u u + ν⁻¹ * ∫ x, (F x).hilbertSchmidtNorm ^ 2 ∂μ := by
  set Q := (hilbertSchmidtInnerSL E E).lpPairing μ 2 2 with hQ
  have hQa (A B : Lp (E →L[ℝ] E) 2 μ) : Q A B = ∫ x, (A x).hilbertSchmidtInner (B x) ∂μ := by
    simp only [hQ, lpPairing_eq_integral, hilbertSchmidtInnerSL_apply_apply]
  set G := weakFDerivL E 2 μ u
  -- Expand the square `0 ≤ ‖F + ν ∇u‖²`.
  have hsq : 0 ≤ Q (F + ν • G) (F + ν • G) := by
    rw [hQa]
    exact integral_nonneg fun x ↦ hilbertSchmidtInner_self_nonneg _
  have hsymm : Q G F = Q F G := by simp only [hQa, hilbertSchmidtInner_comm]
  have hF : ∫ x, (F x).hilbertSchmidtNorm ^ 2 ∂μ = Q F F := by
    simp only [hQa, hilbertSchmidtInner_self_eq_sq_hilbertSchmidtNorm]
  rw [divergenceL_apply_apply, gradientForm_apply_apply, hF, ← hQa, ← hQa]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hsymm] at hsq
  have h := mul_nonneg (inv_nonneg.2 hν.le) hsq
  field_simp at h ⊢
  linarith

/-- The gradient form plus the `L²` inner product is coercive on `H¹_σ(E)`. -/
theorem isCoercive_gradientForm_add_gelfandDual_comp :
    IsCoercive (gradientForm μ + (toLpL E 2 μ).gelfandDual.comp (toLpL E 2 μ)) := by
  simpa using (toLpL E 2 μ).isCoercive_add_smul_gelfandDual_comp one_pos
    (mul_norm_sq_sub_le_smul_gradientForm (μ := μ) zero_le_one)

end SolenoidalW1p

open SolenoidalW1p

variable (μ) in
/-- The orthogonal projection of `L²` onto `L²_σ`, with values in the subspace. -/
private def solenoidalProjection : Lp E 2 μ →L[ℝ] (solenoidalLp E 2 μ).toSubmodule :=
  (solenoidalLp E 2 μ).toSubmodule.orthogonalProjectionOnto

/-- Testing with a solenoidal field does not see the projection. -/
private theorem inner_solenoidalProjection (x : Lp E 2 μ)
    (y : (solenoidalLp E 2 μ).toSubmodule) : ⟪solenoidalProjection μ x, y⟫_ℝ = ⟪x, y⟫_ℝ := by
  rw [Submodule.coe_inner, solenoidalProjection]
  exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right y x

/-- **Weak solutions of the linear Stokes system** `∂ₜu - ν Δu + ∇p = f + div F`, `div u = 0` on
`(a, b) × E`: functions `u ∈ L²(a, b; H¹_σ(E))` that satisfy the equation weakly in time when tested
against any `v ∈ H¹_σ(E)`. The pressure does not appear, because `v` is solenoidal.

The initial value is not part of the definition. It is the value at `a` of the continuous
representative of `TauCeti.IsLinearStokesSolution.exists_continuousOn_ae_eq`. -/
structure IsLinearStokesSolution (ν : ℝ) (f : ℝ → Lp E 2 μ) (F : ℝ → Lp (E →L[ℝ] E) 2 μ)
    (a b : ℝ) (u : ℝ → SolenoidalW1p E 2 μ) : Prop where
  /-- A weak solution lies in `L²(a, b; H¹_σ(E))`. -/
  memLp : MemLp u 2 (volume.restrict (Ioo a b))
  /-- For every `v ∈ H¹_σ(E)`, the function `∫ ⟪u, v⟫` of time has weak derivative
  `∫ ⟪f, v⟫ - ∫ ⟪F, ∇v⟫ - ν ∫ ⟪∇u, ∇v⟫` on `(a, b)`. -/
  hasWeakLineDerivOn (v : SolenoidalW1p E 2 μ) :
    HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun t ↦ ⟪(toLpL E 2 μ (u t) : Lp E 2 μ), toLpL E 2 μ v⟫_ℝ)
      (fun t ↦ ⟪f t, toLpL E 2 μ v⟫_ℝ + divergenceL μ (F t) v - ν * gradientForm μ (u t) v) 1

variable {ν a b : ℝ} {f g : ℝ → Lp E 2 μ} {F : ℝ → Lp (E →L[ℝ] E) 2 μ}
  {u u₁ u₂ : ℝ → SolenoidalW1p E 2 μ} {w w₁ w₂ : ℝ → (solenoidalLp E 2 μ).toSubmodule}

namespace IsLinearStokesSolution

/-- **Gradient forces change only the pressure.** A weak solution for the force `f` is also one for
every force `g` with the same Leray projection. This means that, at almost every time, `f - g` is
an `L²` limit of gradients of test functions. -/
theorem congr_lerayProjection (h : IsLinearStokesSolution ν f F a b u)
    (hfg : ∀ᵐ t ∂volume.restrict (Ioo a b), lerayProjection μ (f t) = lerayProjection μ (g t)) :
    IsLinearStokesSolution ν g F a b u where
  memLp := h.memLp
  hasWeakLineDerivOn v := by
    refine (h.hasWeakLineDerivOn v).congr_ae_deriv ?_
    have hv : lerayProjection μ (toLpL E 2 μ v : Lp E 2 μ) = toLpL E 2 μ v :=
      lerayProjection_eq_self_iff.2 (toLpL E 2 μ v).property
    filter_upwards [hfg] with t ht
    rw [← hv, ← inner_lerayProjection_left_eq_right, ht, inner_lerayProjection_left_eq_right]

/-- The part `div F - ν A u` of the time derivative of a weak solution is square integrable. -/
private theorem memLp_dual (h : IsLinearStokesSolution ν f F a b u)
    (hF : MemLp F 2 (volume.restrict (Ioo a b))) :
    MemLp (fun t ↦ divergenceL μ (F t) - (ν • gradientForm μ) (u t)) 2
      (volume.restrict (Ioo a b)) :=
  ((divergenceL μ).comp_memLp' hF).sub ((ν • gradientForm μ).comp_memLp' h.memLp)

/-- In the Gelfand triple, a weak solution has the time derivative `div F - ν A u + ℙf`. -/
private theorem hasWeakLineDerivOn_gelfandDual (h : IsLinearStokesSolution ν f F a b u)
    (hf : IntegrableOn f (Ioo a b)) (hF : MemLp F 2 (volume.restrict (Ioo a b))) :
    HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun t ↦ (toLpL E 2 μ).gelfandDual (toLpL E 2 μ (u t)))
      (fun t ↦ divergenceL μ (F t) - (ν • gradientForm μ) (u t) +
        (toLpL E 2 μ).gelfandDual (solenoidalProjection μ (f t))) 1 := by
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  refine hasWeakLineDerivOn_of_forall_clm_comp ?_ ?_
    (fun v : SolenoidalW1p E 2 μ ↦ apply ℝ ℝ v) (fun _ _ hyz ↦ ContinuousLinearMap.ext hyz)
    fun v ↦ ((h.hasWeakLineDerivOn v).congr_ae (.of_forall fun t ↦ ?_)).congr_ae_deriv
      (.of_forall fun t ↦ ?_)
  · exact IntegrableOn.locallyIntegrableOn
      ((((toLpL E 2 μ).gelfandDual.comp (toLpL E 2 μ)).comp_memLp' h.memLp).integrable one_le_two)
  · exact IntegrableOn.locallyIntegrableOn
      ((h.memLp_dual hF).integrable one_le_two |>.add
        (((toLpL E 2 μ).gelfandDual.comp (solenoidalProjection μ)).integrable_comp hf))
  · simp
  · simp only [apply_apply, add_apply, sub_apply, smul_apply, smul_eq_mul, gelfandDual_apply,
      inner_solenoidalProjection]
    ring

end IsLinearStokesSolution

/-- The pairing of the force with a continuous function of time is integrable. -/
private theorem integrableOn_inner (hf : IntegrableOn f (Ioo a b)) (hw : ContinuousOn w (Icc a b)) :
    IntegrableOn (fun r ↦ ⟪f r, w r⟫_ℝ) (Ioo a b) :=
  memLp_one_iff_integrable.1 ((innerSL ℝ (E := Lp E 2 μ)).memLp_of_bilin 1
    (memLp_one_iff_integrable.2 hf)
    ((continuous_subtypeVal.comp_continuousOn hw).memLp_top_restrict_of_subset_isCompact
      isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self))

omit [BorelSpace E] [IsFiniteMeasureOnCompacts μ] in
/-- The squared Hilbert–Schmidt norm of `F ∈ L²(a, b; L²)` is integrable in time. -/
private theorem integrableOn_integral_sq_hilbertSchmidtNorm
    (hF : MemLp F 2 (volume.restrict (Ioo a b))) :
    IntegrableOn (fun r ↦ ∫ x, (F r x).hilbertSchmidtNorm ^ 2 ∂μ) (Ioo a b) := by
  set Q := (hilbertSchmidtInnerSL E E).lpPairing μ 2 2
  refine Integrable.congr (memLp_one_iff_integrable.1 (Q.memLp_of_bilin 1 hF hF))
    (.of_forall fun r ↦ ?_)
  simp only [Q, lpPairing_eq_integral, hilbertSchmidtInnerSL_apply_apply,
    hilbertSchmidtInner_self_eq_sq_hilbertSchmidtNorm]

section Haar

variable {μ : Measure E} [μ.IsAddHaarMeasure] {ν a b : ℝ} {f g : ℝ → Lp E 2 μ}
  {F : ℝ → Lp (E →L[ℝ] E) 2 μ} {u u₁ u₂ : ℝ → SolenoidalW1p E 2 μ}
  {w w₁ w₂ : ℝ → (solenoidalLp E 2 μ).toSubmodule}

namespace IsLinearStokesSolution

/-- **A weak solution of the linear Stokes system is continuous in time.** If
`f ∈ L¹(a, b; L²)` and `F ∈ L²(a, b; L²)`, then a weak solution agrees almost everywhere on
`(a, b)` with a function continuous on `[a, b]` with values in `L²_σ(E)`. -/
theorem exists_continuousOn_ae_eq (h : IsLinearStokesSolution ν f F a b u)
    (hf : IntegrableOn f (Ioo a b)) (hF : MemLp F 2 (volume.restrict (Ioo a b))) :
    ∃ w : ℝ → (solenoidalLp E 2 μ).toSubmodule, ContinuousOn w (Icc a b) ∧
      (fun t ↦ toLpL E 2 μ (u t)) =ᵐ[volume.restrict (Ioo a b)] w := by
  have hB := isCoercive_gradientForm_add_gelfandDual_comp (μ := μ)
  have hι : DenseRange (toLpL E 2 μ) := denseRange_toLpL ENNReal.ofNat_ne_top
  have hPf : IntegrableOn (fun t ↦ solenoidalProjection μ (f t)) (Ioo a b) :=
    (solenoidalProjection μ).integrable_comp hf
  have hd := h.memLp_dual hF
  exact HasWeakLineDerivOn.exists_continuousOn_ae_eq_of_gelfandDual_add hB hι
    (h.hasWeakLineDerivOn_gelfandDual hf hF) h.memLp hd hPf

/-- **The energy equality for the linear Stokes system.** The continuous representative `w` of a
weak solution `u` satisfies, for all `s, t ∈ [a, b]`,
`‖w t‖² + 2ν ∫ₛᵗ ‖∇u‖² = ‖w s‖² + 2 ∫ₛᵗ ⟪f, w⟫ - 2 ∫ₛᵗ ⟪F, ∇u⟫`, with `L²` norms and inner products
in space. Here `‖∇u‖²` is `TauCeti.SolenoidalW1p.gradientForm` on the diagonal, and `-⟪F, ∇u⟫` is
`TauCeti.SolenoidalW1p.divergenceL`. -/
theorem norm_sq_add_two_mul_integral_eq (h : IsLinearStokesSolution ν f F a b u)
    (hf : IntegrableOn f (Ioo a b)) (hF : MemLp F 2 (volume.restrict (Ioo a b)))
    (hw : ContinuousOn w (Icc a b))
    (hae : (fun t ↦ toLpL E 2 μ (u t)) =ᵐ[volume.restrict (Ioo a b)] w) {s t : ℝ}
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    ‖w t‖ ^ 2 + 2 * ν * ∫ r in s..t, gradientForm μ (u r) (u r) =
      ‖w s‖ ^ 2 + 2 * (∫ r in s..t, ⟪f r, w r⟫_ℝ) + 2 * ∫ r in s..t, divergenceL μ (F r) (u r) := by
  have hB := isCoercive_gradientForm_add_gelfandDual_comp (μ := μ)
  have hι : DenseRange (toLpL E 2 μ) := denseRange_toLpL ENNReal.ofNat_ne_top
  have hPf : IntegrableOn (fun t ↦ solenoidalProjection μ (f t)) (Ioo a b) :=
    (solenoidalProjection μ).integrable_comp hf
  have hd := h.memLp_dual hF
  have hid := HasWeakLineDerivOn.norm_sq_sub_norm_sq_eq_of_gelfandDual_add hB hι
    (h.hasWeakLineDerivOn_gelfandDual hf hF) h.memLp hd hPf hw hae hs ht
  have hD : IntegrableOn (fun r ↦ ν * gradientForm μ (u r) (u r)) (Ioo a b) :=
    (((gradientForm μ).comp_memLp' h.memLp).integrable_apply h.memLp).const_mul ν
  have hFu : IntegrableOn (fun r ↦ divergenceL μ (F r) (u r)) (Ioo a b) :=
    ((divergenceL μ).comp_memLp' hF).integrable_apply h.memLp
  have hfw : IntegrableOn (fun r ↦ ⟪f r, w r⟫_ℝ) (Ioo a b) := integrableOn_inner hf hw
  have hFD : IntegrableOn (fun r ↦ divergenceL μ (F r) (u r) - ν * gradientForm μ (u r) (u r))
      (Ioo a b) := hFu.sub hD
  simp only [sub_apply, smul_apply, smul_eq_mul, inner_solenoidalProjection] at hid
  rw [intervalIntegral.integral_add (hFD.intervalIntegrable_of_mem_Icc hs ht)
    (hfw.intervalIntegrable_of_mem_Icc hs ht), intervalIntegral.integral_sub
    (hFu.intervalIntegrable_of_mem_Icc hs ht) (hD.intervalIntegrable_of_mem_Icc hs ht),
    intervalIntegral.integral_const_mul] at hid
  linarith

/-- The squared form of `TauCeti.IsLinearStokesSolution.norm_add_sqrt_le`. -/
private theorem norm_sq_add_mul_integral_le (hν : 0 < ν) (h : IsLinearStokesSolution ν f F a b u)
    (hf : IntegrableOn f (Ioo a b)) (hF : MemLp F 2 (volume.restrict (Ioo a b)))
    (hw : ContinuousOn w (Icc a b))
    (hae : (fun t ↦ toLpL E 2 μ (u t)) =ᵐ[volume.restrict (Ioo a b)] w) {t : ℝ}
    (ht : t ∈ Icc a b) :
    ‖w t‖ ^ 2 + ν * ∫ r in a..t, gradientForm μ (u r) (u r) ≤
      2 * (‖w a‖ ^ 2 + ν⁻¹ * ∫ r in a..t, ∫ x, (F r x).hilbertSchmidtNorm ^ 2 ∂μ) +
        4 * (∫ r in a..t, ‖f r‖) ^ 2 := by
  have ha : a ∈ Icc a b := ⟨le_rfl, ht.1.trans ht.2⟩
  have htb : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  have hD : IntegrableOn (fun r ↦ gradientForm μ (u r) (u r)) (Ioo a b) :=
    ((gradientForm μ).comp_memLp' h.memLp).integrable_apply h.memLp
  have hdiv : IntegrableOn (fun r ↦ divergenceL μ (F r) (u r)) (Ioo a b) :=
    ((divergenceL μ).comp_memLp' hF).integrable_apply h.memLp
  have hK := integrableOn_integral_sq_hilbertSchmidtNorm hF
  have hfw : IntegrableOn (fun r ↦ ⟪f r, w r⟫_ℝ) (Ioo a b) := integrableOn_inner hf hw
  have hfn : IntegrableOn (fun r ↦ ‖f r‖) (Ioo a b) := hf.norm
  have key := sq_add_le_of_sq_add_le_add_integral (φ := fun s ↦ ‖w s‖) (G := fun r ↦ ‖f r‖)
    (ψ := fun s ↦ ν * ∫ r in a..s, gradientForm μ (u r) (u r)) (K := 0)
    (X := ‖w a‖ ^ 2 + ν⁻¹ * ∫ r in a..t, ∫ x, (F r x).hilbertSchmidtNorm ^ 2 ∂μ) ht.1
    (hw.norm.mono htb)
    (((TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo hD
      ha).const_smul ν).mono htb) (fun _ _ ↦ norm_nonneg _) (fun s hs ↦ mul_nonneg hν.le
      (intervalIntegral.integral_nonneg hs.1 fun r _ ↦ gradientForm_self_nonneg (u r)))
    (hfn.intervalIntegrable_of_mem_Icc ha ht) (fun _ _ ↦ norm_nonneg _) le_rfl fun s hs ↦ ?_
  · simpa using key
  have hs' := htb hs
  have henergy := h.norm_sq_add_two_mul_integral_eq hf hF hw hae ha hs'
  -- Young's inequality for the forcing `div F`, and Cauchy–Schwarz for `f`.
  have h₁ : 2 * ∫ r in a..s, divergenceL μ (F r) (u r) ≤
      ν * (∫ r in a..s, gradientForm μ (u r) (u r)) +
        ν⁻¹ * ∫ r in a..s, ∫ x, (F r x).hilbertSchmidtNorm ^ 2 ∂μ := by
    have hD' := (hD.intervalIntegrable_of_mem_Icc ha hs').const_mul ν
    have hK' := (hK.intervalIntegrable_of_mem_Icc ha hs').const_mul ν⁻¹
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hD' hK']
    exact intervalIntegral.integral_mono_on hs.1
      ((hdiv.intervalIntegrable_of_mem_Icc ha hs').const_mul 2) (hD'.add hK')
      fun r _ ↦ two_mul_divergenceL_le hν (F r) (u r)
  have h₂ : 2 * ∫ r in a..s, ⟪f r, w r⟫_ℝ ≤ ∫ r in a..s, 2 * (‖f r‖ * ‖w r‖) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hs.1
      ((hfw.intervalIntegrable_of_mem_Icc ha hs').const_mul 2)
      (((hfn.intervalIntegrable_of_mem_Icc ha hs').mul_continuousOn ?_).const_mul 2) fun r _ ↦ ?_
    · rw [uIcc_of_le hs.1]
      exact hw.norm.mono (Icc_subset_Icc_right hs'.2)
    · rw [← Submodule.norm_coe]
      exact mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) zero_le_two
  have h₃ : ∫ r in a..s, ∫ x, (F r x).hilbertSchmidtNorm ^ 2 ∂μ ≤
      ∫ r in a..t, ∫ x, (F r x).hilbertSchmidtNorm ^ 2 ∂μ :=
    intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2
      (.of_forall fun r ↦ integral_nonneg fun x ↦ by positivity)
      (hK.intervalIntegrable_of_mem_Icc ha ht)
  have h₄ := mul_le_mul_of_nonneg_left h₃ (inv_nonneg.2 hν.le)
  simp only [zero_mul, zero_add]
  linarith

/-- **The energy estimate for the linear Stokes system.** The continuous representative `w` of a
weak solution `u` satisfies, for every `t ∈ [a, b]`,
`‖w t‖ + √ν ‖∇u‖_{L²(a, t; L²)} ≤ 3 (‖w a‖ + ‖f‖_{L¹(a, t; L²)} + ν^{-1/2} ‖F‖_{L²(a, t; L²)})`.
The factors `√ν` and `ν^{-1/2}` are written inside the square roots. -/
theorem norm_add_sqrt_le (hν : 0 < ν) (h : IsLinearStokesSolution ν f F a b u)
    (hf : IntegrableOn f (Ioo a b)) (hF : MemLp F 2 (volume.restrict (Ioo a b)))
    (hw : ContinuousOn w (Icc a b))
    (hae : (fun t ↦ toLpL E 2 μ (u t)) =ᵐ[volume.restrict (Ioo a b)] w) {t : ℝ}
    (ht : t ∈ Icc a b) :
    ‖w t‖ + √(ν * ∫ r in a..t, gradientForm μ (u r) (u r)) ≤
      3 * (‖w a‖ + (∫ r in a..t, ‖f r‖) +
        √(ν⁻¹ * ∫ r in a..t, ∫ x, (F r x).hilbertSchmidtNorm ^ 2 ∂μ)) := by
  have hsq := h.norm_sq_add_mul_integral_le hν hf hF hw hae ht
  have hD : 0 ≤ ν * ∫ r in a..t, gradientForm μ (u r) (u r) :=
    mul_nonneg hν.le
      (intervalIntegral.integral_nonneg ht.1 fun r _ ↦ gradientForm_self_nonneg (u r))
  have hK : 0 ≤ ν⁻¹ * ∫ r in a..t, ∫ x, (F r x).hilbertSchmidtNorm ^ 2 ∂μ :=
    mul_nonneg (inv_nonneg.2 hν.le) (intervalIntegral.integral_nonneg ht.1 fun r _ ↦
      integral_nonneg fun x ↦ by positivity)
  have hf₀ : 0 ≤ ∫ r in a..t, ‖f r‖ :=
    intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ norm_nonneg _
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  nlinarith [sq_sqrt hD, sq_sqrt hK, sq_nonneg (‖w t‖ - √(ν * ∫ r in a..t,
    gradientForm μ (u r) (u r))), norm_nonneg (w a), sqrt_nonneg (ν⁻¹ * ∫ r in a..t,
    ∫ x, (F r x).hilbertSchmidtNorm ^ 2 ∂μ), mul_nonneg (norm_nonneg (w a)) hf₀,
    mul_nonneg (norm_nonneg (w a)) (sqrt_nonneg (ν⁻¹ * ∫ r in a..t,
    ∫ x, (F r x).hilbertSchmidtNorm ^ 2 ∂μ)), mul_nonneg hf₀ (sqrt_nonneg (ν⁻¹ * ∫ r in a..t,
    ∫ x, (F r x).hilbertSchmidtNorm ^ 2 ∂μ))]

/-- **Uniqueness for the linear Stokes system.** If the continuous representatives of two weak
solutions agree at `a`, then they agree on `[a, b]`, and the solutions agree almost everywhere on
`(a, b)`. -/
theorem eqOn_and_ae_eq (hν : 0 < ν) (h₁ : IsLinearStokesSolution ν f F a b u₁)
    (h₂ : IsLinearStokesSolution ν f F a b u₂)
    (hf : IntegrableOn f (Ioo a b)) (hF : MemLp F 2 (volume.restrict (Ioo a b)))
    (hw₁ : ContinuousOn w₁ (Icc a b))
    (hae₁ : (fun t ↦ toLpL E 2 μ (u₁ t)) =ᵐ[volume.restrict (Ioo a b)] w₁)
    (hw₂ : ContinuousOn w₂ (Icc a b))
    (hae₂ : (fun t ↦ toLpL E 2 μ (u₂ t)) =ᵐ[volume.restrict (Ioo a b)] w₂)
    (h₀ : w₁ a = w₂ a) :
    EqOn w₁ w₂ (Icc a b) ∧ u₁ =ᵐ[volume.restrict (Ioo a b)] u₂ :=
  HasWeakLineDerivOn.eqOn_and_ae_eq_of_gelfandDual_add (A := fun _ ↦ ν • gradientForm μ)
    (f := fun t ↦ divergenceL μ (F t)) (g := fun t ↦ solenoidalProjection μ (f t))
    (d₁ := fun t ↦ divergenceL μ (F t) - (ν • gradientForm μ) (u₁ t))
    (d₂ := fun t ↦ divergenceL μ (F t) - (ν • gradientForm μ) (u₂ t))
    (h₁.hasWeakLineDerivOn_gelfandDual hf hF)
    (h₂.hasWeakLineDerivOn_gelfandDual hf hF) h₁.memLp (h₁.memLp_dual hF) h₂.memLp
    (h₂.memLp_dual hF) hν hν.le (.of_forall fun _ ↦ mul_norm_sq_sub_le_smul_gradientForm hν.le)
    (.of_forall fun _ ↦ sub_add_cancel _ _) (.of_forall fun _ ↦ sub_add_cancel _ _) hw₁ hae₁ hw₂
    hae₂ h₀

end IsLinearStokesSolution

/-- **Existence for the linear Stokes system.** For `ν > 0`, `f ∈ L¹(a, b; L²(E; E))`,
`F ∈ L²(a, b; L²)` and `u₀ ∈ L²_σ(E)` there is a weak solution on `(a, b)` whose continuous
representative `w` starts at `w a = u₀`. It is unique by
`TauCeti.IsLinearStokesSolution.eqOn_and_ae_eq`. -/
theorem exists_isLinearStokesSolution (hν : 0 < ν) (hab : a ≤ b)
    (hf : IntegrableOn f (Ioo a b)) (hF : MemLp F 2 (volume.restrict (Ioo a b)))
    (u₀ : (solenoidalLp E 2 μ).toSubmodule) :
    ∃ (u : ℝ → SolenoidalW1p E 2 μ) (w : ℝ → (solenoidalLp E 2 μ).toSubmodule),
      IsLinearStokesSolution ν f F a b u ∧ ContinuousOn w (Icc a b) ∧
        (fun t ↦ toLpL E 2 μ (u t)) =ᵐ[volume.restrict (Ioo a b)] w ∧ w a = u₀ := by
  obtain ⟨u, w, hu, -, hd, hw, hae, hw₀⟩ := exists_hasWeakLineDerivOn_gelfandDual_add
    (A := fun _ ↦ ν • gradientForm μ) (denseRange_toLpL (p := 2) ENNReal.ofNat_ne_top) hab
    (fun _ _ ↦ aestronglyMeasurable_const) (.of_forall fun _ ↦ le_rfl) hν
    (.of_forall fun _ ↦ mul_norm_sq_sub_le_smul_gradientForm hν.le)
    (f := fun t ↦ divergenceL μ (F t)) (g := fun t ↦ solenoidalProjection μ (f t))
    ((divergenceL μ).comp_memLp' hF) ((solenoidalProjection μ).integrable_comp hf) u₀
  refine ⟨u, w, ⟨hu, fun v ↦ ?_⟩, hw, hae, hw₀⟩
  refine ((hd.clm_comp (apply ℝ ℝ v)).congr_ae (.of_forall fun t ↦ ?_)).congr_ae_deriv
    (.of_forall fun t ↦ ?_)
  · simp
  · simp only [apply_apply, add_apply, sub_apply, smul_apply, smul_eq_mul, gelfandDual_apply,
      inner_solenoidalProjection]
    ring

end Haar

end TauCeti
