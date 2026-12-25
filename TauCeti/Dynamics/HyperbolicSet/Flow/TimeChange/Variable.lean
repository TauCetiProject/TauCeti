/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HyperbolicSet.Flow.TimeChange
public import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.MeasureTheory.Integral.ExpDecay
import TauCeti.Analysis.Calculus.IntervalIntegral.Inverse
import TauCeti.Dynamics.Flow.Generator.GlobalFlow
import TauCeti.Dynamics.Flow.Generator.TimeChange
import TauCeti.Dynamics.Flow.MFDeriv
import TauCeti.Dynamics.HyperbolicSet.Flow.Projection
import TauCeti.Dynamics.HyperbolicSet.Flow.Uniqueness
import TauCeti.Geometry.Manifold.Flow.Complete
import TauCeti.Geometry.Manifold.MFDeriv.Norm
import TauCeti.Geometry.Manifold.MFDeriv.Parametric.Integral
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.MeasureTheory.Integral.IntegralEqImproper

/-!
# Variable time changes of hyperbolic sets of flows

Let `Λ` be a hyperbolic set of a flow `g` with generator `X` and splitting
`T_xM = E^s_x ⊕ ℝX(x) ⊕ E^u_x`, and let `h` be a positive `C¹` function. A `C¹` flow `ψ` with
generator `h X` has the same orbits as `g`, and `Λ` is a hyperbolic set of `ψ`. In particular a
time change of an Anosov flow is an Anosov flow. The case of a constant `h` is
`TauCeti.IsAnosovFlow.timeChange`, where the splitting does not change.

For variable `h` the stable subspaces move along the flow direction. The stable subspace of `ψ` at
`x` is the graph `{v + a_x(v) X(x) : v ∈ E^s_x}` of the continuous linear functional
`a_x(v) = h(x) ∫₀^∞ d(1/h)(Dg^t v) dt`, whose integral converges by exponential contraction. The
unstable subspace is the corresponding graph for the reversed flow.

## Proof

Let `σ(t, x) = ∫₀ᵗ ds / h(g^s x)`, so that `ψ^(σ(t, x)) x = g^t x`. Differentiating this in `x`
gives `Dψ^σ v = Dg^t v - (∫₀ᵗ d(1/h ∘ g^s)(v) ds) h X`. The functionals satisfy the cocycle identity
`∫₀ᵗ d(1/h ∘ g^s)(v) ds + a_(g^t x)(Dg^t v) / h(g^t x) = a_x(v) / h(x)`, so `Dψ^σ` sends
`v + a_x(v) X(x)` to `w + a_(g^t x)(w) X(g^t x)` with `w = Dg^t v`. This gives the invariance of the
graphs. The functionals are uniformly bounded and `σ(t, x) ≤ Q t` for `t ≥ 0`, so the graphs are
contracted at the rate `κ / Q`, where `κ` is the rate of `g`.

## Main definitions

* `TauCeti.FlowHyperbolicSplitting.timeChangeFunctional`: the functional `a_x`.
* `TauCeti.FlowHyperbolicSplitting.timeChangeStable`: its graph.

## Main results

* `TauCeti.FlowHyperbolicSplitting.exists_flowHyperbolicSplitting_of_generator_eq_smul`: the
  hyperbolic splitting of a time change.
* `TauCeti.FlowHyperbolicSplitting.mem_stable_iff_exists_add_smul`,
  `TauCeti.FlowHyperbolicSplitting.mem_unstable_iff_exists_sub_smul`: the stable and unstable
  subspaces of every hyperbolic splitting of a time change.
* `TauCeti.IsFlowHyperbolicSet.of_generator_eq_smul`, `TauCeti.IsAnosovFlow.of_generator_eq_smul`:
  hyperbolicity passes to time changes.
* `TauCeti.IsAnosovFlow.globalFlow_smul_generator`: the flow of `h X` is Anosov.
* `TauCeti.IsAnosovFlow.exists_isAnosovFlow_generator_eq_smul`: for `C^n` data, `1 ≤ n ≤ ∞`, there
  is an Anosov flow with generator `h X`, and the field and the flow are `C^n`.

## References

* A. Katok, B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems* (1995),
  Chapter 17.
-/

public section

noncomputable section

open Bundle Filter Function MeasureTheory Set
open scoped Manifold ContDiff Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsManifold I 1 M] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  {g ψ : Flow ℝ M} {Λ : Set M} {h : M → ℝ}

/-! ### The variation of the time change along stable vectors -/

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I 1 M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- For a jointly `C¹` flow `g` and a nowhere vanishing `C¹` function `h`, the function
`(t, x) ↦ 1 / h(g^t x)` is `C¹`. -/
private theorem contMDiff_inv_comp_flow (hg : ContMDiff (𝓘(ℝ).prod I) I 1 (uncurry g.toFun))
    (hh : ContMDiff I 𝓘(ℝ) 1 h) (h0 : ∀ x, h x ≠ 0) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry fun t x ↦ (h (g t x))⁻¹) :=
  (hh.comp hg).inv₀ fun _ ↦ h0 _

/-- On a compact invariant set, `|d(1/h ∘ g^t)(v)| ≤ A |Dg^t v|` with `A` independent of the
time. -/
private theorem exists_abs_mvfderiv_inv_comp_flow_le (hΛ : IsFlowHyperbolicSet I g Λ)
    (hh : ContMDiff I 𝓘(ℝ) 1 h) (h0 : ∀ x, h x ≠ 0) :
    ∃ A, 0 ≤ A ∧ ∀ x ∈ Λ, ∀ (t : ℝ) (v : TangentSpace I x),
      |mvfderiv I (fun y ↦ (h (g t y))⁻¹) x v| ≤ A * ‖mfderiv I I (g t) x v‖ := by
  have hq : ContMDiff I 𝓘(ℝ) 1 fun y ↦ (h y)⁻¹ := hh.inv₀ h0
  have : IsContinuousRiemannianBundle ℝ (fun x : ℝ ↦ TangentSpace 𝓘(ℝ) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ)) (n := ∞)
  obtain ⟨A, hA⟩ := hΛ.isCompact.bddAbove_image hq.continuous_norm_mfderiv.continuousOn
  have hA' (y : M) (hy : y ∈ Λ) : ‖mfderiv I 𝓘(ℝ) (fun y ↦ (h y)⁻¹) y‖ ≤ A :=
    hA (mem_image_of_mem _ hy)
  refine ⟨max A 0, le_max_right _ _, fun x hx t v ↦ ?_⟩
  have hd := mvfderiv_comp_apply x (hq.mdifferentiableAt one_ne_zero (x := g t x))
    (Flow.mdifferentiable_toFun (hΛ.contMDiff.mdifferentiable one_ne_zero) t x) v
  calc |mvfderiv I (fun y ↦ (h (g t y))⁻¹) x v|
      = ‖mfderiv I 𝓘(ℝ) (fun y ↦ (h y)⁻¹) (g t x) (mfderiv I I (g t) x v)‖ := by
        rw [norm_tangentSpace_vectorSpace, ← Real.norm_eq_abs]
        exact congrArg norm hd
    _ ≤ ‖mfderiv I 𝓘(ℝ) (fun y ↦ (h y)⁻¹) (g t x)‖ * ‖mfderiv I I (g t) x v‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ max A 0 * ‖mfderiv I I (g t) x v‖ := by
        gcongr
        exact (hA' _ (hΛ.isInvariant t hx)).trans (le_max_left _ _)

namespace FlowHyperbolicSplitting

variable (S : FlowHyperbolicSplitting I g Λ)

omit [IsManifold I 1 M] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- `t ↦ e^(-κt)` is integrable on `(0, ∞)`. -/
private theorem integrableOn_exp_rate {κ : ℝ} (hκ : 0 < κ) :
    IntegrableOn (fun t ↦ Real.exp (-(κ * t))) (Ioi 0) := by
  simpa only [neg_mul] using exp_neg_integrableOn_Ioi 0 hκ

section Convergence

variable [BoundarylessManifold I M]

omit [BoundarylessManifold I M] in
/-- The derivatives `d(1/h ∘ g^t)(v)` of a stable vector `v` decay exponentially, with constants
independent of the vector. -/
private theorem exists_abs_mvfderiv_inv_comp_flow_le_exp (hΛ : IsFlowHyperbolicSet I g Λ)
    (hh : ContMDiff I 𝓘(ℝ) 1 h) (h0 : ∀ x, h x ≠ 0) :
    ∃ B, 0 ≤ B ∧ ∀ x ∈ Λ, ∀ v ∈ S.stable x, ∀ t, 0 ≤ t →
      |mvfderiv I (fun y ↦ (h (g t y))⁻¹) x v| ≤ B * Real.exp (-(S.rate * t)) * ‖v‖ := by
  obtain ⟨A, hA, hAv⟩ := exists_abs_mvfderiv_inv_comp_flow_le hΛ hh h0
  refine ⟨A * S.C, mul_nonneg hA S.C_pos.le, fun x hx v hv t ht ↦ (hAv x hx t v).trans ?_⟩
  calc A * ‖mfderiv I I (g t) x v‖ ≤ A * (S.C * Real.exp (-(S.rate * t)) * ‖v‖) := by
        gcongr
        exact S.norm_stable_le x hx t ht v hv
    _ = _ := by ring

/-- **Convergence of the time-change integral.** For a stable vector `v` at `x`, the function
`t ↦ d(1/h ∘ g^t)(v) = d(1/h)(Dg^t v)` is integrable on `(0, ∞)`, by exponential contraction. -/
theorem integrableOn_mvfderiv_inv_comp_flow (hΛ : IsFlowHyperbolicSet I g Λ)
    (hh : ContMDiff I 𝓘(ℝ) 1 h) (h0 : ∀ x, h x ≠ 0) {x : M} {v : TangentSpace I x}
    (hv : v ∈ S.stable x) :
    IntegrableOn (fun t ↦ mvfderiv I (fun y ↦ (h (g t y))⁻¹) x v) (Ioi 0) := by
  by_cases hx : x ∈ Λ
  · obtain ⟨B, -, hB⟩ := S.exists_abs_mvfderiv_inv_comp_flow_le_exp hΛ hh h0
    refine Integrable.mono' (((integrableOn_exp_rate S.rate_pos).const_mul B).mul_const ‖v‖)
      (Manifold.continuous_mvfderiv_apply
        (contMDiff_inv_comp_flow hΛ.contMDiff hh h0) x v).aestronglyMeasurable ?_
    exact (ae_restrict_iff' measurableSet_Ioi).2
      (.of_forall fun t ht ↦ hB x hx v hv t (le_of_lt ht))
  · have hv0 : v = 0 := by simpa only [S.stable_eq_bot x hx, Submodule.mem_bot] using hv
    simp only [hv0, map_zero]
    exact integrableOn_zero

omit [BoundarylessManifold I M] in
/-- The integrals `h(x) ∫₀^∞ d(1/h ∘ g^t)(v) dt` are bounded by a multiple of `|v|`, uniformly over
the stable vectors of the hyperbolic set. -/
theorem exists_abs_mul_integral_mvfderiv_inv_comp_flow_le (hΛ : IsFlowHyperbolicSet I g Λ)
    (hh : ContMDiff I 𝓘(ℝ) 1 h) (h0 : ∀ x, h x ≠ 0) :
    ∃ B, 0 ≤ B ∧ ∀ (x : M), ∀ v ∈ S.stable x,
      |h x * ∫ t in Ioi (0 : ℝ), mvfderiv I (fun y ↦ (h (g t y))⁻¹) x v| ≤ B * ‖v‖ := by
  obtain ⟨B, hB0, hB⟩ := S.exists_abs_mvfderiv_inv_comp_flow_le_exp hΛ hh h0
  obtain ⟨b, hb⟩ := hΛ.isCompact.bddAbove_image hh.continuous.abs.continuousOn
  set J := ∫ t in Ioi (0 : ℝ), Real.exp (-(S.rate * t))
  have hJ : 0 ≤ J := integral_nonneg fun _ ↦ (Real.exp_pos _).le
  refine ⟨max b 0 * (B * J), by positivity, fun x v hv ↦ ?_⟩
  by_cases hx : x ∈ Λ
  · rw [abs_mul, mul_assoc]
    gcongr
    · exact (hb (mem_image_of_mem _ hx)).trans (le_max_left _ _)
    · calc |∫ t in Ioi (0 : ℝ), mvfderiv I (fun y ↦ (h (g t y))⁻¹) x v|
          ≤ ∫ t in Ioi (0 : ℝ), B * Real.exp (-(S.rate * t)) * ‖v‖ :=
            (Real.norm_eq_abs _).symm.trans_le <| norm_integral_le_of_norm_le
              (((integrableOn_exp_rate S.rate_pos).const_mul B).mul_const ‖v‖)
              ((ae_restrict_iff' measurableSet_Ioi).2
                (.of_forall fun t ht ↦ hB x hx v hv t (le_of_lt ht)))
        _ = B * J * ‖v‖ := by rw [integral_mul_const, integral_const_mul]
  · have hv0 : v = 0 := by simpa only [S.stable_eq_bot x hx, Submodule.mem_bot] using hv
    simp [hv0]

/-! ### The stable subspaces of the time change -/

/-- **The time-change functional.** For a hyperbolic splitting of the flow `g` and a nowhere
vanishing `C¹` function `h`, this is the continuous linear functional
`a_x(v) = h(x) ∫₀^∞ d(1/h)(Dg^t v) dt` on the stable subspace `E^s_x`. The integral converges by
exponential contraction. The stable subspace at `x` of the flow with generator `h X` is the graph
`{v + a_x(v) X(x) : v ∈ E^s_x}`; its unstable subspace is obtained in the same way from the reversed
splitting. -/
def timeChangeFunctional (hΛ : IsFlowHyperbolicSet I g Λ) (hh : ContMDiff I 𝓘(ℝ) 1 h)
    (h0 : ∀ x, h x ≠ 0) (x : M) : S.stable x →L[ℝ] ℝ :=
  LinearMap.mkContinuousOfExistsBound
    { toFun := fun v ↦ h x * ∫ t in Ioi (0 : ℝ), mvfderiv I (fun y ↦ (h (g t y))⁻¹) x (v : _)
      map_add' := fun v w ↦ by
        simp only [Submodule.coe_add, map_add]
        rw [integral_add (S.integrableOn_mvfderiv_inv_comp_flow hΛ hh h0 v.2)
          (S.integrableOn_mvfderiv_inv_comp_flow hΛ hh h0 w.2), mul_add]
      map_smul' := fun c v ↦ by
        simp only [Submodule.coe_smul, map_smul, smul_eq_mul, integral_const_mul,
          RingHom.id_apply]
        ring }
    (by
      obtain ⟨B, -, hB⟩ := S.exists_abs_mul_integral_mvfderiv_inv_comp_flow_le hΛ hh h0
      exact ⟨B, fun v ↦ hB x v v.2⟩)

variable (hΛ : IsFlowHyperbolicSet I g Λ) (hh : ContMDiff I 𝓘(ℝ) 1 h) (h0 : ∀ x, h x ≠ 0)

/-- The formula for the time-change functional, with the integrand written as the differential of
`1/h ∘ g^t`. -/
theorem timeChangeFunctional_apply (x : M) (v : S.stable x) :
    S.timeChangeFunctional hΛ hh h0 x v =
      h x * ∫ t in Ioi (0 : ℝ), mvfderiv I (fun y ↦ (h (g t y))⁻¹) x (v : TangentSpace I x) :=
  (rfl)

/-- The formula `a_x(v) = h(x) ∫₀^∞ d(1/h)(Dg^t v) dt` for the time-change functional. -/
theorem timeChangeFunctional_eq_integral_mfderiv (x : M) (v : S.stable x) :
    S.timeChangeFunctional hΛ hh h0 x v = h x * ∫ t in Ioi (0 : ℝ),
      mvfderiv I (fun y ↦ (h y)⁻¹) (g t x) (mfderiv I I (g t) x (v : TangentSpace I x)) := by
  rw [timeChangeFunctional_apply]
  refine congrArg (h x * ·) (integral_congr_ae (.of_forall fun t ↦ ?_))
  exact mvfderiv_comp_apply x ((hh.inv₀ h0).mdifferentiableAt one_ne_zero (x := g t x))
    (Flow.mdifferentiable_toFun (hΛ.contMDiff.mdifferentiable one_ne_zero) t x) v

/-- The time-change functionals are bounded uniformly over the hyperbolic set. -/
theorem exists_abs_timeChangeFunctional_le :
    ∃ B, 0 ≤ B ∧ ∀ (x : M) (v : S.stable x), |S.timeChangeFunctional hΛ hh h0 x v| ≤ B * ‖v‖ := by
  obtain ⟨B, hB0, hB⟩ := S.exists_abs_mul_integral_mvfderiv_inv_comp_flow_le hΛ hh h0
  exact ⟨B, hB0, fun x v ↦ hB x v v.2⟩

/-- The time-change functional of a constant factor vanishes: a constant change of time does not
move the stable subspaces. -/
@[simp]
theorem timeChangeFunctional_const {c : ℝ} (hc : c ≠ 0) (x : M) :
    S.timeChangeFunctional (h := fun _ ↦ c) hΛ contMDiff_const (fun _ ↦ hc) x = 0 := by
  ext v
  simp [timeChangeFunctional_apply, mvfderiv_const]

omit [BoundarylessManifold I M] in
/-- The derivative `Dg^t` maps the stable subspace at `x ∈ Λ` into the stable subspace at
`g^t x`. -/
theorem mfderiv_mem_stable {x : M} (hx : x ∈ Λ) (t : ℝ) {v : TangentSpace I x}
    (hv : v ∈ S.stable x) : mfderiv I I (g t) x v ∈ S.stable (g t x) :=
  S.map_stable x hx t ▸ Submodule.mem_map_of_mem hv

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I 1 M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] [BoundarylessManifold I M] in
/-- The group law of the flow for the integrand of the time-change functional. -/
private theorem mvfderiv_inv_comp_flow_add
    (hg : ContMDiff (𝓘(ℝ).prod I) I 1 (uncurry g.toFun)) (hh : ContMDiff I 𝓘(ℝ) 1 h)
    (h0 : ∀ x, h x ≠ 0) (s t : ℝ) (x : M) (v : TangentSpace I x) :
    mvfderiv I (fun y ↦ (h (g (s + t) y))⁻¹) x v =
      mvfderiv I (fun y ↦ (h (g s y))⁻¹) (g t x) (mfderiv I I (g t) x v) := by
  have hq : ContMDiff I 𝓘(ℝ) 1 fun y ↦ (h (g s y))⁻¹ :=
    (contMDiff_inv_comp_flow hg hh h0).comp (contMDiff_const.prodMk contMDiff_id)
  simp only [g.map_add]
  exact mvfderiv_comp_apply x (hq.mdifferentiableAt one_ne_zero (x := g t x))
    (Flow.mdifferentiable_toFun (hg.mdifferentiable one_ne_zero) t x) v

/-- **The cocycle identity** `∫₀ᵗ d(1/h ∘ g^s)(v) ds + a_(g^t x)(Dg^t v)/h(g^t x) = a_x(v)/h(x)` of
the time-change functionals. -/
theorem intervalIntegral_add_timeChangeFunctional {x : M} (hx : x ∈ Λ) (t : ℝ) (v : S.stable x) :
    (∫ s in 0..t, mvfderiv I (fun y ↦ (h (g s y))⁻¹) x (v : TangentSpace I x)) +
      (h (g t x))⁻¹ * S.timeChangeFunctional hΛ hh h0 (g t x)
        ⟨mfderiv I I (g t) x v, S.mfderiv_mem_stable hx t v.2⟩ =
      (h x)⁻¹ * S.timeChangeFunctional hΛ hh h0 x v := by
  set f := fun s ↦ mvfderiv I (fun y ↦ (h (g s y))⁻¹) x (v : TangentSpace I x)
  have hshift (s : ℝ) : f (s + t) =
      mvfderiv I (fun y ↦ (h (g s y))⁻¹) (g t x) (mfderiv I I (g t) x v) :=
    mvfderiv_inv_comp_flow_add hΛ.contMDiff hh h0 s t x v
  have hf : IntegrableOn f (Ioi 0) := S.integrableOn_mvfderiv_inv_comp_flow hΛ hh h0 v.2
  have hft : IntegrableOn f (Ioi t) := by
    rw [← zero_add t, ← integrableOn_Ioi_comp_add_right_iff]
    simp only [hshift]
    exact S.integrableOn_mvfderiv_inv_comp_flow hΛ hh h0 (S.mfderiv_mem_stable hx t v.2)
  rw [timeChangeFunctional_apply, timeChangeFunctional_apply, inv_mul_cancel_left₀ (h0 _),
    inv_mul_cancel_left₀ (h0 _), ← intervalIntegral.integral_interval_add_Ioi hf hft]
  congr 1
  rw [← zero_add t, ← integral_comp_add_right_Ioi, zero_add]
  simp only [hshift]

/-- **The linearized time change on the graphs.** Let `ψ` be the flow with generator `h X`, and let
`σ = ∫₀ᵗ ds / h(g^s x)`, so that `ψ^σ x = g^t x`. For a stable vector `v` of `g` at `x`, with
`w = Dg^t v`, the derivative `Dψ^σ` sends `v + a_x(v) X(x)` to `w + a_(g^t x)(w) X(g^t x)`. -/
private theorem tangentMap_timeChange
    (hψ : ContMDiff (𝓘(ℝ).prod I) I 1 (uncurry ψ.toFun))
    (hgen : ∀ x, ψ.generator I x = h x • g.generator I x) {x : M} (hx : x ∈ Λ) (t : ℝ)
    (v : S.stable x) :
    tangentMap I I (ψ (∫ s in 0..t, (h (g s x))⁻¹))
        ⟨x, (v : TangentSpace I x) + S.timeChangeFunctional hΛ hh h0 x v • g.generator I x⟩ =
      ⟨g t x, mfderiv I I (g t) x v + S.timeChangeFunctional hΛ hh h0 (g t x)
        ⟨mfderiv I I (g t) x v, S.mfderiv_mem_stable hx t v.2⟩ • g.generator I (g t x)⟩ := by
  have hψd := hψ.mdifferentiable one_ne_zero
  have hgd := hΛ.contMDiff.mdifferentiable one_ne_zero
  have hco := S.intervalIntegral_add_timeChangeFunctional hΛ hh h0 hx t v
  have horb := Flow.apply_intervalIntegral_inv hgd hψd hh.continuous h0 hgen t x
  set σ := ∫ s in 0..t, (h (g s x))⁻¹
  set c := ∫ s in 0..t, mvfderiv I (fun y ↦ (h (g s y))⁻¹) x (v : TangentSpace I x)
  set a := S.timeChangeFunctional hΛ hh h0 x v
  set a' := S.timeChangeFunctional hΛ hh h0 (g t x)
    ⟨mfderiv I I (g t) x v, S.mfderiv_mem_stable hx t v.2⟩
  have hv : tangentMap I I (ψ σ) ⟨x, (v : TangentSpace I x)⟩ =
      ⟨g t x, mfderiv I I (g t) x v - c • ψ.generator I (g t x)⟩ :=
    Flow.tangentMap_intervalIntegral_inv hΛ.contMDiff hψd hh h0 hgen t x v
  have hX : mfderiv I I (ψ σ) x (g.generator I x) = (h x)⁻¹ • ψ.generator I (ψ σ x) := by
    rw [← Flow.mfderiv_time_generator hψd, ← map_smul, hgen, inv_smul_smul₀ (h0 _)]
  -- Add `a / h(x)` times the generator of `ψ` in the fibres.
  have hadd := congrArg (fun p : TangentBundle I M ↦
    (⟨p.1, p.2 + (a * (h x)⁻¹) • ψ.generator I p.1⟩ : TangentBundle I M)) hv
  simp only [tangentMap] at hadd ⊢
  rw [map_add, map_smul, hX, smul_smul]
  refine hadd.trans (congrArg (TotalSpace.mk _) ?_)
  have hcoef : (a * (h x)⁻¹ - c) * h (g t x) = a' := by
    rw [mul_comm a, ← hco, add_sub_cancel_left, mul_comm, mul_inv_cancel_left₀ (h0 _)]
  rw [sub_add_eq_add_sub, add_sub_assoc, ← sub_smul, hgen, smul_smul, hcoef]

/-- The graph `{v + a_x(v) X(x) : v ∈ E^s_x}` of the time-change functional: the stable subspace at
`x` of the flow with generator `h X`. -/
def timeChangeStable (x : M) : Submodule ℝ (TangentSpace I x) :=
  LinearMap.range ((S.stable x).subtype +
    (S.timeChangeFunctional hΛ hh h0 x).toLinearMap.smulRight (g.generator I x))

/-- Membership in the graph of the time-change functional. -/
@[simp]
theorem mem_timeChangeStable {x : M} {w : TangentSpace I x} :
    w ∈ S.timeChangeStable hΛ hh h0 x ↔ ∃ v : S.stable x,
      (v : TangentSpace I x) + S.timeChangeFunctional hΛ hh h0 x v • g.generator I x = w :=
  Iff.rfl

/-- Off the hyperbolic set the graph of the time-change functional is zero. -/
private theorem timeChangeStable_eq_bot {x : M} (hx : x ∉ Λ) :
    S.timeChangeStable hΛ hh h0 x = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun w hw ↦ ?_
  obtain ⟨v, rfl⟩ := (S.mem_timeChangeStable hΛ hh h0).1 hw
  have hv : v = 0 := Subtype.ext ((Submodule.mem_bot ℝ).1 (S.stable_eq_bot x hx ▸ v.2))
  simp [hv]

/-! ### Invariance and contraction -/

omit [BoundarylessManifold I M] in
/-- On the hyperbolic set, the time change `t ↦ ∫₀ᵗ ds / h(g^s x)` by a positive function `h` takes
every value, and takes nonnegative values `τ` at times `t ≥ 0` with `τ ≤ Q t`, for a uniform
constant `Q`. -/
private theorem _root_.TauCeti.IsFlowHyperbolicSet.exists_intervalIntegral_inv_eq
    (hΛ : IsFlowHyperbolicSet I g Λ) (hh : Continuous h) (hpos : ∀ x, 0 < h x) :
    ∃ Q, 0 < Q ∧ ∀ x ∈ Λ, ∀ τ : ℝ, ∃ t : ℝ,
      (∫ s in 0..t, (h (g s x))⁻¹) = τ ∧ (0 ≤ τ → 0 ≤ t ∧ τ ≤ Q * t) := by
  obtain ⟨b, hb⟩ := hΛ.isCompact.bddAbove_image hh.continuousOn
  obtain ⟨Q, hQ⟩ := hΛ.isCompact.bddAbove_image (hh.inv₀ fun x ↦ (hpos x).ne').continuousOn
  refine ⟨max Q 1, by positivity, fun x hx τ ↦ ?_⟩
  have hw : Continuous fun s ↦ (h (g s x))⁻¹ :=
    (hh.comp (g.continuous continuous_id continuous_const)).inv₀ fun _ ↦ (hpos _).ne'
  obtain ⟨e, -, -, he, he', -⟩ := exists_orderIso_contDiff_inverse_intervalIntegral hw
    (inv_pos.2 (lt_max_of_lt_right one_pos : 0 < max b 1))
    (fun s ↦ inv_anti₀ (hpos _)
      ((hb (mem_image_of_mem _ (hΛ.isInvariant s hx))).trans (le_max_left _ _))) 0
  refine ⟨e τ, he' τ, fun hτ ↦ ?_⟩
  have he0 : e 0 = 0 := by simpa only [intervalIntegral.integral_same] using he 0
  have ht : 0 ≤ e τ := he0 ▸ e.monotone hτ
  refine ⟨ht, ?_⟩
  calc τ = ∫ s in 0..e τ, (h (g s x))⁻¹ := (he' τ).symm
    _ ≤ ∫ _ in 0..e τ, max Q 1 :=
        intervalIntegral.integral_mono_on ht (hw.intervalIntegrable _ _)
          intervalIntegrable_const fun s _ ↦
            (hQ (mem_image_of_mem _ (hΛ.isInvariant s hx))).trans (le_max_left _ _)
    _ = max Q 1 * e τ := by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]

/-- The derivatives of the flow `ψ` with generator `h X` permute the graphs of the time-change
functionals. -/
private theorem map_timeChangeStable (hpos : ∀ x, 0 < h x)
    (hψ : ContMDiff (𝓘(ℝ).prod I) I 1 (uncurry ψ.toFun))
    (hgen : ∀ x, ψ.generator I x = h x • g.generator I x) {x : M} (hx : x ∈ Λ) (τ : ℝ) :
    (S.timeChangeStable hΛ hh h0 x).map (mfderiv I I (ψ τ) x).toLinearMap =
      S.timeChangeStable hΛ hh h0 (ψ τ x) := by
  obtain ⟨Q, -, hQ⟩ := hΛ.exists_intervalIntegral_inv_eq hh.continuous hpos
  obtain ⟨t, rfl, -⟩ := hQ x hx τ
  have horb := Flow.apply_intervalIntegral_inv (hΛ.contMDiff.mdifferentiable one_ne_zero)
    (hψ.mdifferentiable one_ne_zero) hh.continuous h0 hgen t x
  have key := S.tangentMap_timeChange hΛ hh h0 hψ hgen hx t
  set σ := ∫ s in 0..t, (h (g s x))⁻¹
  ext y
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨v, rfl⟩ := (S.mem_timeChangeStable hΛ hh h0).1 hw
    -- Membership in the graph is a property of points of the tangent bundle.
    have hmem : tangentMap I I (ψ σ) ⟨x, (v : TangentSpace I x) +
          S.timeChangeFunctional hΛ hh h0 x v • g.generator I x⟩ ∈
        {p : TangentBundle I M | p.2 ∈ S.timeChangeStable hΛ hh h0 p.1} := by
      rw [key v]
      exact (S.mem_timeChangeStable hΛ hh h0).2 ⟨⟨_, S.mfderiv_mem_stable hx t v.2⟩, rfl⟩
    exact hmem
  · intro hy
    have hsurj : ∀ (z : M) (y : TangentSpace I z), z = g t x →
        y ∈ S.timeChangeStable hΛ hh h0 z → ∃ w ∈ S.timeChangeStable hΛ hh h0 x,
          tangentMap I I (ψ σ) ⟨x, w⟩ = ⟨z, y⟩ := by
      rintro _ y rfl hy
      obtain ⟨⟨u, hu⟩, rfl⟩ := (S.mem_timeChangeStable hΛ hh h0).1 hy
      obtain ⟨v, hv, rfl⟩ := (S.map_stable x hx t).symm ▸ hu
      exact ⟨_, (S.mem_timeChangeStable hΛ hh h0).2 ⟨⟨v, hv⟩, rfl⟩, key ⟨v, hv⟩⟩
    obtain ⟨w, hw, hwy⟩ := hsurj _ y horb hy
    exact ⟨w, hw, TotalSpace.mk_injective _ hwy⟩

/-- The flow `ψ` with generator `h X` contracts the graphs of the time-change functionals
uniformly. -/
private theorem exists_norm_timeChangeStable_le [FiniteDimensional ℝ E] (hpos : ∀ x, 0 < h x)
    (hψ : ContMDiff (𝓘(ℝ).prod I) I 1 (uncurry ψ.toFun))
    (hgen : ∀ x, ψ.generator I x = h x • g.generator I x) :
    ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ ∀ x ∈ Λ, ∀ τ : ℝ, 0 ≤ τ →
      ∀ w ∈ S.timeChangeStable hΛ hh h0 x,
        ‖mfderiv I I (ψ τ) x w‖ ≤ C * Real.exp (-(r * τ)) * ‖w‖ := by
  obtain ⟨Q, hQ, hQt⟩ := hΛ.exists_intervalIntegral_inv_eq hh.continuous hpos
  obtain ⟨a, b, -, hb⟩ := hΛ.exists_pos_le_norm_generator_le
  obtain ⟨B, hB0, hB⟩ := S.exists_abs_timeChangeFunctional_le hΛ hh h0
  obtain ⟨K, hK, hKv⟩ := S.exists_norm_le_mul_norm_add_add hΛ
  have hCpos := S.C_pos
  refine ⟨(1 + B * max b 0) * S.C * K, S.rate / Q, by positivity, div_pos S.rate_pos hQ,
    fun x hx τ hτ w hw ↦ ?_⟩
  obtain ⟨t, rfl, ht⟩ := hQt x hx τ
  obtain ⟨ht0, htQ⟩ := ht hτ
  obtain ⟨v, rfl⟩ := (S.mem_timeChangeStable hΛ hh h0).1 hw
  -- The stable component of `w` is bounded by a multiple of `w`.
  have hv : ‖(v : TangentSpace I x)‖ ≤ K * ‖(v : TangentSpace I x) +
      S.timeChangeFunctional hΛ hh h0 x v • g.generator I x‖ := by
    simpa only [add_zero] using (hKv x hx v v.2 _
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)) 0 (zero_mem _)).1
  have hnorm := congrArg (fun p : TangentBundle I M ↦ ‖p.2‖)
    (S.tangentMap_timeChange hΛ hh h0 hψ hgen hx t v)
  simp only [tangentMap] at hnorm
  set w := (v : TangentSpace I x) + S.timeChangeFunctional hΛ hh h0 x v • g.generator I x
  set σ := ∫ s in 0..t, (h (g s x))⁻¹
  have hexp : Real.exp (-(S.rate * t)) ≤ Real.exp (-(S.rate / Q * σ)) := by
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    calc S.rate / Q * σ ≤ S.rate / Q * (Q * t) := by
          gcongr
          exact (div_pos S.rate_pos hQ).le
      _ = S.rate * t := by rw [← mul_assoc, div_mul_cancel₀ _ hQ.ne']
  refine hnorm.trans_le ?_
  calc _ ≤ ‖mfderiv I I (g t) x v‖ + B * ‖mfderiv I I (g t) x v‖ * max b 0 := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, Real.norm_eq_abs]
        gcongr
        · exact hB _ _
        · exact (hb _ (hΛ.isInvariant t hx)).2.trans (le_max_left _ _)
    _ = (1 + B * max b 0) * ‖mfderiv I I (g t) x v‖ := by ring
    _ ≤ (1 + B * max b 0) * (S.C * Real.exp (-(S.rate / Q * σ)) * (K * ‖w‖)) := by
        gcongr
        refine (S.norm_stable_le x hx t ht0 v v.2).trans ?_
        gcongr
    _ = _ := by ring

end Convergence

/-! ### The splitting of the time change -/

/-- Moving two of the summands of `V = P ⊕ L ⊕ Q` along the third one, `L`, gives summands again:
`P'` and `Q'` consist of vectors of `P` and `Q` changed by elements of `L`. -/
private theorem disjoint_and_isCompl_of_sub_mem {V : Type*} [AddCommGroup V] [Module ℝ V]
    {P Q L P' Q' : Submodule ℝ V} (hd : Disjoint P L) (hc : IsCompl (P ⊔ L) Q)
    (hP : ∀ w ∈ P', ∃ v ∈ P, w - v ∈ L ∧ (v = 0 → w = 0)) (hP' : ∀ v ∈ P, ∃ w ∈ P', v - w ∈ L)
    (hQ : ∀ w ∈ Q', ∃ v ∈ Q, w - v ∈ L ∧ (v = 0 → w = 0)) (hQ' : ∀ v ∈ Q, ∃ w ∈ Q', v - w ∈ L) :
    Disjoint P' L ∧ IsCompl (P' ⊔ L) Q' := by
  have hle {A B : Submodule ℝ V} (hAB : ∀ w ∈ A, ∃ v ∈ B, w - v ∈ L) : A ⊔ L ≤ B ⊔ L :=
    sup_le (fun w hw ↦ by
      obtain ⟨v, hv, hwv⟩ := hAB w hw
      rw [← add_sub_cancel v w]
      exact Submodule.add_mem_sup hv hwv) le_sup_right
  have hPL : P' ⊔ L = P ⊔ L :=
    le_antisymm (hle fun w hw ↦ (hP w hw).imp fun _ h ↦ ⟨h.1, h.2.1⟩) (hle hP')
  have hQL : Q' ⊔ L = Q ⊔ L :=
    le_antisymm (hle fun w hw ↦ (hQ w hw).imp fun _ h ↦ ⟨h.1, h.2.1⟩) (hle hQ')
  refine ⟨Submodule.disjoint_def.2 fun w hw hwL ↦ ?_, Submodule.disjoint_def.2 fun w hw hwQ ↦ ?_,
    codisjoint_iff.2 ?_⟩
  · obtain ⟨v, hv, hwv, h0⟩ := hP w hw
    exact h0 (Submodule.disjoint_def.1 hd v hv (by simpa using L.sub_mem hwL hwv))
  · rw [hPL] at hw
    obtain ⟨v, hv, hwv, h0⟩ := hQ w hwQ
    exact h0 (Submodule.disjoint_def.1 hc.disjoint v
      (by simpa using Submodule.sub_mem _ hw (Submodule.mem_sup_right hwv)) hv)
  · rw [sup_assoc, sup_comm L, hQL, sup_comm Q, ← sup_assoc, hPL, hc.sup_eq_top]

variable [BoundarylessManifold I M] [FiniteDimensional ℝ E]

/-- **The splitting of a variable time change.** Let `S` be a hyperbolic splitting of the flow `g`
with generator `X` over a hyperbolic set `Λ`, let `h` be a positive `C¹` function, and let `ψ` be a
`C¹` flow with generator `h X`. Then `ψ` has a hyperbolic splitting over `Λ`: its stable subspaces
are the graphs of the time-change functionals of `S`, and its unstable subspaces are those of the
time-change functionals of the splitting `S.reverse` of the reversed flow. -/
theorem exists_flowHyperbolicSplitting_of_generator_eq_smul (hΛ : IsFlowHyperbolicSet I g Λ)
    (hh : ContMDiff I 𝓘(ℝ) 1 h) (hpos : ∀ x, 0 < h x)
    (hψ : ContMDiff (𝓘(ℝ).prod I) I 1 (uncurry ψ.toFun))
    (hgen : ∀ x, ψ.generator I x = h x • g.generator I x) :
    ∃ T : FlowHyperbolicSplitting I ψ Λ,
      (∀ x, T.stable x = S.timeChangeStable hΛ hh (fun x ↦ (hpos x).ne') x) ∧
      ∀ x, T.unstable x = S.reverse.timeChangeStable hΛ.reverse hh (fun x ↦ (hpos x).ne') x := by
  have h0 (x : M) : h x ≠ 0 := (hpos x).ne'
  have hψr := Flow.contMDiff_reverse hψ
  have hgenr (x : M) : ψ.reverse.generator I x = h x • g.reverse.generator I x := by
    rw [Flow.generator_reverse, Flow.generator_reverse, hgen, smul_neg]
  obtain ⟨C₁, r₁, hC₁, hr₁, h₁⟩ := S.exists_norm_timeChangeStable_le hΛ hh h0 hpos hψ hgen
  obtain ⟨C₂, r₂, hC₂, hr₂, h₂⟩ :=
    S.reverse.exists_norm_timeChangeStable_le hΛ.reverse hh h0 hpos hψr hgenr
  -- The two estimates hold with the larger constant and the smaller rate.
  have hweak {C r τ a b : ℝ} (hC : C ≤ max C₁ C₂) (hr : min r₁ r₂ ≤ r) (hτ : 0 ≤ τ) (hb : 0 ≤ b)
      (hab : a ≤ C * Real.exp (-(r * τ)) * b) :
      a ≤ max C₁ C₂ * Real.exp (-(min r₁ r₂ * τ)) * b := by
    refine hab.trans ?_
    gcongr
  have hspan (x : M) : Submodule.span ℝ {ψ.generator I x} = Submodule.span ℝ {g.generator I x} := by
    rw [hgen, Submodule.span_singleton_smul_eq (h0 x).isUnit]
  have hsplit (x : M) (hx : x ∈ Λ) := disjoint_and_isCompl_of_sub_mem
    (P' := S.timeChangeStable hΛ hh h0 x) (Q' := S.reverse.timeChangeStable hΛ.reverse hh h0 x)
    (S.disjoint_span_generator x hx) (S.isCompl x hx)
    (fun w hw ↦ by
      obtain ⟨v, rfl⟩ := (S.mem_timeChangeStable hΛ hh h0).1 hw
      refine ⟨v, v.2, ?_, fun hv ↦ ?_⟩
      · rw [add_sub_cancel_left]
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
      · rw [show v = 0 from Subtype.ext hv]
        simp)
    (fun v hv ↦ ⟨_, (S.mem_timeChangeStable hΛ hh h0).2 ⟨⟨v, hv⟩, rfl⟩, by
      rw [sub_add_cancel_left]
      exact neg_mem (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))⟩)
    (fun w hw ↦ by
      obtain ⟨v, rfl⟩ := (S.reverse.mem_timeChangeStable hΛ.reverse hh h0).1 hw
      refine ⟨v, v.2, ?_, fun hv ↦ ?_⟩
      · rw [add_sub_cancel_left, ← Flow.span_generator_reverse]
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
      · rw [show v = 0 from Subtype.ext hv]
        simp)
    (fun v hv ↦ ⟨_, (S.reverse.mem_timeChangeStable hΛ.reverse hh h0).2 ⟨⟨v, hv⟩, rfl⟩, by
      rw [sub_add_cancel_left, ← Flow.span_generator_reverse]
      exact neg_mem (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))⟩)
  exact ⟨{
    C := max C₁ C₂
    rate := min r₁ r₂
    stable := S.timeChangeStable hΛ hh h0
    unstable := S.reverse.timeChangeStable hΛ.reverse hh h0
    C_pos := lt_max_of_lt_left hC₁
    rate_pos := lt_min hr₁ hr₂
    stable_eq_bot := fun _ hx ↦ S.timeChangeStable_eq_bot hΛ hh h0 hx
    unstable_eq_bot := fun _ hx ↦ S.reverse.timeChangeStable_eq_bot hΛ.reverse hh h0 hx
    disjoint_span_generator := fun x hx ↦ hspan x ▸ (hsplit x hx).1
    isCompl := fun x hx ↦ hspan x ▸ (hsplit x hx).2
    map_stable := fun _ hx τ ↦ S.map_timeChangeStable hΛ hh h0 hpos hψ hgen hx τ
    map_unstable := fun _ hx τ ↦ by
      have hm := S.reverse.map_timeChangeStable hΛ.reverse hh h0 hpos hψr hgenr hx (-τ)
      rwa [Flow.coe_reverse_apply, neg_neg] at hm
    norm_stable_le := fun x hx τ hτ v hv ↦
      hweak (le_max_left _ _) (min_le_left _ _) hτ (norm_nonneg _) (h₁ x hx τ hτ v hv)
    norm_unstable_le := fun x hx τ hτ v hv ↦
      hweak (le_max_right _ _) (min_le_right _ _) hτ (norm_nonneg _) (h₂ x hx τ hτ v hv) },
    fun _ ↦ rfl, fun _ ↦ rfl⟩

end FlowHyperbolicSplitting

/-! ### Hyperbolic sets and Anosov flows -/

variable [BoundarylessManifold I M] [FiniteDimensional ℝ E]

/-- **Hyperbolicity passes to variable time changes.** Let `Λ` be a hyperbolic set of the flow `g`
with generator `X`, and let `h` be a positive `C¹` function. Then `Λ` is a hyperbolic set of every
`C¹` flow `ψ` with generator `h X`. -/
theorem IsFlowHyperbolicSet.of_generator_eq_smul (hΛ : IsFlowHyperbolicSet I g Λ)
    (hh : ContMDiff I 𝓘(ℝ) 1 h) (hpos : ∀ x, 0 < h x)
    (hψ : ContMDiff (𝓘(ℝ).prod I) I 1 (uncurry ψ.toFun))
    (hgen : ∀ x, ψ.generator I x = h x • g.generator I x) : IsFlowHyperbolicSet I ψ Λ := by
  obtain ⟨S⟩ := hΛ.nonempty_flowHyperbolicSplitting
  obtain ⟨T, -⟩ := S.exists_flowHyperbolicSplitting_of_generator_eq_smul hΛ hh hpos hψ hgen
  refine T.isFlowHyperbolicSet hψ hΛ.isCompact (fun τ x hx ↦ ?_) fun x hx ↦ ?_
  · -- A point of the `ψ`-orbit of `x` is on the `g`-orbit of `x`.
    obtain ⟨Q, -, hQ⟩ := hΛ.exists_intervalIntegral_inv_eq hh.continuous hpos
    obtain ⟨t, rfl, -⟩ := hQ x hx τ
    rw [Flow.apply_intervalIntegral_inv (hΛ.contMDiff.mdifferentiable one_ne_zero)
      (hψ.mdifferentiable one_ne_zero) hh.continuous (fun x ↦ (hpos x).ne') hgen]
    exact hΛ.isInvariant t hx
  · rw [hgen]
    exact smul_ne_zero (hpos x).ne' (hΛ.generator_ne_zero hx)

namespace FlowHyperbolicSplitting

variable (S : FlowHyperbolicSplitting I g Λ) (T : FlowHyperbolicSplitting I ψ Λ)
  (hΛ : IsFlowHyperbolicSet I g Λ) (hh : ContMDiff I 𝓘(ℝ) 1 h) (hpos : ∀ x, 0 < h x)
  (hψ : ContMDiff (𝓘(ℝ).prod I) I 1 (uncurry ψ.toFun))
  (hgen : ∀ x, ψ.generator I x = h x • g.generator I x)
include hψ hgen

/-- **The stable subspaces of a time change.** For every hyperbolic splitting `S` of the flow `g`
and `T` of the flow with generator `h X`, the stable subspace of `T` at `x` is the graph
`{v + a_x(v) X(x) : v ∈ E^s_x}` with `a_x(v) = h(x) ∫₀^∞ d(1/h)(Dg^t v) dt`. -/
theorem mem_stable_iff_exists_add_smul {x : M} (hx : x ∈ Λ) {w : TangentSpace I x} :
    w ∈ T.stable x ↔ ∃ v : S.stable x, (v : TangentSpace I x) +
      S.timeChangeFunctional hΛ hh (fun x ↦ (hpos x).ne') x v • g.generator I x = w := by
  obtain ⟨T', hT', -⟩ :=
    S.exists_flowHyperbolicSplitting_of_generator_eq_smul hΛ hh hpos hψ hgen
  have hΛψ := hΛ.of_generator_eq_smul hh hpos hψ hgen
  rw [T.stable_eq_at T' hΛψ hΛψ hx hx, hT', mem_timeChangeStable]

/-- **The unstable subspaces of a time change.** For every hyperbolic splitting `S` of the flow `g`
and `T` of the flow with generator `h X`, the unstable subspace of `T` at `x` is the graph
`{v - a_x(v) X(x) : v ∈ E^u_x}` with `a_x(v) = h(x) ∫₀^∞ d(1/h)(Dg^(-t) v) dt`, the time-change
functional of the reversed flow, whose generator is `-X`. -/
theorem mem_unstable_iff_exists_sub_smul {x : M} (hx : x ∈ Λ) {w : TangentSpace I x} :
    w ∈ T.unstable x ↔ ∃ v : S.reverse.stable x, (v : TangentSpace I x) -
      S.reverse.timeChangeFunctional hΛ.reverse hh (fun x ↦ (hpos x).ne') x v •
        g.generator I x = w := by
  obtain ⟨T', -, hT'⟩ :=
    S.exists_flowHyperbolicSplitting_of_generator_eq_smul hΛ hh hpos hψ hgen
  have hΛψ := hΛ.of_generator_eq_smul hh hpos hψ hgen
  rw [T.unstable_eq_at T' hΛψ hΛψ hx hx, hT', mem_timeChangeStable]
  simp only [Flow.generator_reverse, smul_neg, ← sub_eq_add_neg]

end FlowHyperbolicSplitting

/-- Let `g` be an Anosov flow with generator `X`, and let `h` be a positive `C¹` function. Then
every `C¹` flow with generator `h X` is Anosov. -/
theorem IsAnosovFlow.of_generator_eq_smul (hA : IsAnosovFlow I g) (hh : ContMDiff I 𝓘(ℝ) 1 h)
    (hpos : ∀ x, 0 < h x) (hψ : ContMDiff (𝓘(ℝ).prod I) I 1 (uncurry ψ.toFun))
    (hgen : ∀ x, ψ.generator I x = h x • g.generator I x) : IsAnosovFlow I ψ :=
  isAnosovFlow_iff.2
    ⟨hA.compactSpace, hA.isFlowHyperbolicSet.of_generator_eq_smul hh hpos hψ hgen⟩

variable [T2Space M]

/-- **Time changes of Anosov flows are Anosov.** Let `g` be an Anosov flow with generator `X`, and
let `h` be a positive `C¹` function such that the field `h X` is `C¹`. Then the flow of `h X` is
Anosov. The completeness hypothesis holds by `isCompleteVectorField_of_compactSpace`, as `M` is
compact. -/
theorem IsAnosovFlow.globalFlow_smul_generator (hA : IsAnosovFlow I g)
    (hh : ContMDiff I 𝓘(ℝ) 1 h) (hpos : ∀ x, 0 < h x)
    (hv : ContMDiff I I.tangent 1
      (fun x ↦ (⟨x, h x • g.generator I x⟩ : TangentBundle I M)))
    (hc : IsCompleteVectorField fun x ↦ h x • g.generator I x) :
    IsAnosovFlow I (globalFlow (fun x ↦ h x • g.generator I x) hv hc) :=
  hA.of_generator_eq_smul hh hpos (contMDiff_globalFlow_uncurry (n := 1) hc le_rfl hv)
    fun x ↦ congrFun (generator_globalFlow hv hc) x

/-- **Time changes of Anosov flows, with their regularity.** Let `g` be an Anosov flow whose
generator `X` is `C^n`, `1 ≤ n`, and let `h` be a positive `C^n` function. Then there is an Anosov
flow with generator `h X`; the field `h X` and the flow are `C^n`. -/
theorem IsAnosovFlow.exists_isAnosovFlow_generator_eq_smul {n : ℕ∞} (hn : 1 ≤ n)
    [IsManifold I n M] (hA : IsAnosovFlow I g)
    (hX : ContMDiff I I.tangent n (fun x ↦ (⟨x, g.generator I x⟩ : TangentBundle I M)))
    (hh : ContMDiff I 𝓘(ℝ) n h) (hpos : ∀ x, 0 < h x) :
    ∃ ψ : Flow ℝ M, IsAnosovFlow I ψ ∧ (∀ x, ψ.generator I x = h x • g.generator I x) ∧
      ContMDiff I I.tangent n (fun x ↦ (⟨x, ψ.generator I x⟩ : TangentBundle I M)) ∧
      ContMDiff (𝓘(ℝ).prod I) I n (uncurry ψ.toFun) := by
  have hn' : (1 : ℕ∞ω) ≤ n := by exact_mod_cast hn
  have hv : ContMDiff I I.tangent n
      (fun x ↦ (⟨x, h x • g.generator I x⟩ : TangentBundle I M)) := hh.smul_section hX
  have := hA.compactSpace
  have hc := isCompleteVectorField_of_compactSpace (hv.of_le hn')
  have hgen := generator_globalFlow (hv.of_le hn') hc
  exact ⟨globalFlow _ (hv.of_le hn') hc,
    hA.globalFlow_smul_generator (hh.of_le hn') hpos (hv.of_le hn') hc,
    fun x ↦ congrFun hgen x, by rwa [hgen], contMDiff_globalFlow_uncurry hc hn hv⟩

end TauCeti
