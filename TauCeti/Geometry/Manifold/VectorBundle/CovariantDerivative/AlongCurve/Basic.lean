/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.MFDeriv.Curve
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LocalFrame
public import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongCurve.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# A moving-chart formula for covariant differentiation along a curve

This file constructs a moving-chart candidate for the covariant derivative of a tangent field
along a curve.  At a parameter `t`, both the curve and the field are read in the tangent-bundle
trivialization coming from the chart centred at the current point `γ t`.  If `u` and `v` are those
coordinate readings and `Γ` is the Christoffel map of the connection in that frame, the defining
formula is

`D V / dt = v' + Γ(v, u')`.

The result is transported back to `TangentSpace I (γ t)`.  Thus the definition uses the chart at
the current point rather than a single global chart.  Derivatives are taken within a parameter
set `s`, so that the construction applies on a closed interval as well as on all of `𝕜`; the
unrestricted operator is the `s = Set.univ` case, exactly as Mathlib's `fderiv` is the
`Set.univ` case of `fderivWithin`.  This first part of the along-curve API proves the
characteristic additive and scalar Leibniz laws, locality in the field and parameter set, and
naturality under differentiable reparametrization.  For a field pulled back from an ambient vector
field, `AlongCurve/Pullback.lean` identifies the formula in an arbitrary fixed chart and with the
ambient covariant derivative.

## Main definitions and results

* `TauCeti.Manifold.sectionCoord`: the coordinate reading of a vector-bundle section along a map,
  specialized here to tangent fields along curves; see `VectorBundle/SectionAlongMap/Basic.lean`.
* `CovariantDerivative.alongCurveInChartWithin`: the model-space formula `v' + Γ(v, u')` within
  a parameter set, computed by `CovariantDerivative.alongCurveInChartWithin_apply`.
* `CovariantDerivative.alongCurveWithin`: the resulting tangent field along the curve, computed
  by `CovariantDerivative.alongCurveWithin_apply`, and its unrestricted case
  `CovariantDerivative.alongCurve`; `CovariantDerivative.alongCurveWithin_univ` relates them.
* `CovariantDerivative.alongCurveWithin_add`, `CovariantDerivative.alongCurveWithin_smul` and
  `CovariantDerivative.alongCurveWithin_const_smul`: additivity, the scalar Leibniz rule, and
  scalar homogeneity; each has an unrestricted counterpart.
* `CovariantDerivative.alongCurveWithin_zero`: the zero-field law, with
  `CovariantDerivative.alongCurve_zero` its unrestricted case.
* `CovariantDerivative.alongCurveWithin_sum` and `CovariantDerivative.alongCurve_sum`: additivity
  over finite sums of fields with differentiable coordinate readings.
* `CovariantDerivative.alongCurve_apply_apply`: the product rule for linear maps `Φ r`, such as a
  frame along the curve, applied to a moving vector `c r`: the covariant derivative of
  `r ↦ Φ r (c r)` is that of `r ↦ Φ r (c t)` plus `Φ t (c' t)`.
* `CovariantDerivative.alongCurveWithin_const`: along a constant curve the candidate is the
  ordinary derivative of the field, with `CovariantDerivative.alongCurve_const` its unrestricted
  case; `CovariantDerivative.alongCurveWithin_const_of_hasDerivWithinAt` and
  `CovariantDerivative.alongCurve_const_of_hasDerivAt` read off a known derivative, and
  `CovariantDerivative.alongCurve_const_const` is the case of a constant field.
* `CovariantDerivative.alongCurveWithin_inter`, `CovariantDerivative.alongCurveWithin_of_mem_nhds`,
  `CovariantDerivative.alongCurveWithin_subset`, `CovariantDerivative.alongCurveWithin_congr`, and
  `CovariantDerivative.alongCurveWithin_comp`: parameter-set and field locality and
  reparametrization, with
  `CovariantDerivative.alongCurve_congr` and `CovariantDerivative.alongCurve_comp` their
  unrestricted cases, `CovariantDerivative.alongCurve_comp_const_sub` and
  `CovariantDerivative.alongCurve_comp_add_const` the reflections and translations of the
  parameter, for which no regularity is needed, and
  `CovariantDerivative.alongCurveWithin_congr_covariantDerivative` and
  `CovariantDerivative.alongCurve_congr_covariantDerivative` for congruence in the connection.

## References

* M. P. do Carmo, *Riemannian Geometry*, Birkhauser, 1992, Ch. 2, Proposition 2.2.
* The moving-chart construction was informed by
  `formalized-sources/DoCarmo/DoCarmoLib/Riemannian/Connection/CovariantDerivativeAlong.lean` and
  `formalized-sources/DoCarmo/DoCarmoLib/Riemannian/Connection/AffineCovariantDerivativeAlong.lean`
  in the Apache-2.0
  [`frenzymath/Poincare-Conjecture`](https://github.com/frenzymath/Poincare-Conjecture) repository
  at revision `24f32e4d600878bfaac6bc2f2f9324175571c321`; this implementation instead uses Mathlib's
  `CovariantDerivative` and Tau Ceti's `christoffelMap` directly.
-/

public section

open Bundle Filter
open scoped Manifold Topology

noncomputable section

namespace CovariantDerivative

open TauCeti.Manifold

variable
  {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I]

variable (cov : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
  (γ : 𝕜 → M) (V : ∀ t, TangentSpace I (γ t))

/-- The moving-chart coordinate formula for `V` along `γ` in the chart centred at `x`, taken
within the parameter set `s`: `v' + Γ(v, u')`, where `u = extChartAt I x ∘ γ` and
`v = sectionCoord 𝕜 γ V x` are the coordinate readings of the curve and the field, their
derivatives are taken within `s`, and `Γ` is the Christoffel map of `cov` in the local frame of
the fixed basis `Module.finBasis 𝕜 E`.  Its chart independence and agreement with an ambient
derivative are established for fields pulled back from ambient vector fields by
`CovariantDerivative.symmL_alongCurveInChartWithin_pullback`; they remain open here for a general
section along the curve.  When the coordinate readings are not differentiable within `s` at `t`,
`UniqueDiffWithinAt 𝕜 s t` fails,
or `γ` does not stay in `(trivializationAt E (TangentSpace I) x).baseSet` near `t` within `s`, its
components may carry their junk value `0`. -/
def alongCurveInChartWithin (s : Set 𝕜) (x : M) (t : 𝕜) : E :=
  derivWithin (sectionCoord 𝕜 (F := E) γ V x) s t +
    christoffelMap (Module.finBasis 𝕜 E)
      (cov.isCovariantDerivativeOn (s := (trivializationAt E (TangentSpace I) x).baseSet)) (γ t)
        (sectionCoord 𝕜 (F := E) γ V x t) (derivWithin (extChartAt I x ∘ γ) s t)

/-- The defining formula for the coordinate covariant derivative within a parameter set. -/
theorem alongCurveInChartWithin_apply (s : Set 𝕜) (x : M) (t : 𝕜) :
    alongCurveInChartWithin cov γ V s x t =
      derivWithin (sectionCoord 𝕜 (F := E) γ V x) s t +
        christoffelMap (Module.finBasis 𝕜 E)
          (cov.isCovariantDerivativeOn (s := (trivializationAt E (TangentSpace I) x).baseSet))
            (γ t) (sectionCoord 𝕜 (F := E) γ V x t) (derivWithin (extChartAt I x ∘ γ) s t) :=
  (rfl)

/-- The moving-chart candidate for the covariant derivative of `V` along `γ` within the parameter
set `s`, transported from the model space to `TangentSpace I (γ t)`.  Its identification with the
ambient covariant derivative is established for pulled-back fields by
`CovariantDerivative.alongCurveWithin_pullback`; it remains open here for a general section along
the curve.  It inherits the junk values of `alongCurveInChartWithin`.  The Christoffel map is read
in the local frame of the fixed basis `Module.finBasis 𝕜 E`. -/
def alongCurveWithin (s : Set 𝕜) (t : 𝕜) : TangentSpace I (γ t) :=
  (trivializationAt E (TangentSpace I) (γ t)).symmL 𝕜 (γ t)
    (alongCurveInChartWithin cov γ V s (γ t) t)

/-- The defining formula for the along-curve candidate within a parameter set: the coordinate
formula in the chart at the current point, transported back to the tangent space there. -/
theorem alongCurveWithin_apply (s : Set 𝕜) (t : 𝕜) :
    alongCurveWithin cov γ V s t =
      (trivializationAt E (TangentSpace I) (γ t)).symmL 𝕜 (γ t)
        (alongCurveInChartWithin cov γ V s (γ t) t) :=
  (rfl)

variable {γ} in
/-- In the trivialization `C` at `γ t`, the covariant derivative along `γ` of `Q` is the ordinary
derivative of its coordinate reading plus the Christoffel term. -/
theorem continuousLinearMapAt_alongCurveWithin
    {s : Set 𝕜} {t : 𝕜} {C : TangentSpace I (γ t) →L[𝕜] E}
    (hC : C = (trivializationAt E (TangentSpace I) (γ t)).continuousLinearMapAt 𝕜 (γ t))
    (Q : ∀ r, TangentSpace I (γ r)) :
    C (alongCurveWithin cov γ Q s t) =
      derivWithin (sectionCoord 𝕜 (F := E) γ Q (γ t)) s t +
        christoffelMap (Module.finBasis 𝕜 E)
          (cov.isCovariantDerivativeOn
            (s := (trivializationAt E (TangentSpace I) (γ t)).baseSet)) (γ t)
          (C (Q t)) (derivWithin (extChartAt I (γ t) ∘ γ) s t) := by
  subst hC
  rw [alongCurveWithin_apply, Trivialization.continuousLinearMapAt_symmL
      _ (mem_baseSet_trivializationAt E (TangentSpace I) (γ t)),
    alongCurveInChartWithin_apply, sectionCoord_apply]

/-- The junk value of the along-curve candidate: it vanishes where the parameter set does not have
unique derivatives, because `derivWithin` is then `0`. -/
theorem alongCurveWithin_of_not_uniqueDiffWithinAt {s : Set 𝕜} {t : 𝕜}
    (hu : ¬UniqueDiffWithinAt 𝕜 s t) : alongCurveWithin cov γ V s t = 0 := by
  simp [alongCurveWithin_apply, alongCurveInChartWithin_apply,
    derivWithin_zero_of_not_uniqueDiffWithinAt hu]
  rfl

/-- At a zero of a field, its covariant derivative is its ordinary coordinate derivative
in the canonical tangent trivialization at that point. -/
theorem alongCurveWithin_eq_derivWithin_sectionCoord_of_eq_zero {s : Set 𝕜} {t : 𝕜}
    (hV : V t = 0) :
    alongCurveWithin cov γ V s t = derivWithin (sectionCoord 𝕜 (F := E) γ V (γ t)) s t := by
  simp [alongCurveWithin_apply, alongCurveInChartWithin_apply, sectionCoord_apply, hV, map_zero]
  rfl

/-- The moving-chart candidate for the covariant derivative of `V` along `γ`, with unrestricted
derivatives.  This is the `s = Set.univ` case of `alongCurveWithin`, and carries the same junk
values and the same fixed local frame. -/
def alongCurve (t : 𝕜) : TangentSpace I (γ t) :=
  alongCurveWithin cov γ V Set.univ t

/-- Restricting the moving-chart candidate to the whole parameter space gives its unrestricted
version. -/
@[simp]
theorem alongCurveWithin_univ (t : 𝕜) :
    alongCurveWithin cov γ V Set.univ t = alongCurve cov γ V t :=
  (rfl)

/-- The defining formula for the unrestricted along-curve candidate: the coordinate formula in
the chart at the current point, transported back to the tangent space there. -/
theorem alongCurve_apply (t : 𝕜) :
    alongCurve cov γ V t =
      (trivializationAt E (TangentSpace I) (γ t)).symmL 𝕜 (γ t)
        (alongCurveInChartWithin cov γ V Set.univ (γ t) t) :=
  (rfl)

/-! ### Algebra laws -/

/-- The coordinate formula within a parameter set is additive in the field. -/
private theorem alongCurveInChartWithin_add (W : ∀ t, TangentSpace I (γ t)) (s : Set 𝕜)
    (x : M) {t : 𝕜}
    (hV : DifferentiableWithinAt 𝕜 (sectionCoord 𝕜 (F := E) γ V x) s t)
    (hW : DifferentiableWithinAt 𝕜 (sectionCoord 𝕜 (F := E) γ W x) s t) :
    alongCurveInChartWithin cov γ (fun r ↦ V r + W r) s x t =
      alongCurveInChartWithin cov γ V s x t + alongCurveInChartWithin cov γ W s x t := by
  rw [alongCurveInChartWithin_apply, alongCurveInChartWithin_apply,
    alongCurveInChartWithin_apply, sectionCoord_fun_add, derivWithin_add hV hW]
  simp only [Pi.add_apply, map_add, add_apply]
  abel

/-- The moving-chart candidate within a parameter set is additive in the field. -/
theorem alongCurveWithin_add (W : ∀ t, TangentSpace I (γ t)) (s : Set 𝕜) {t : 𝕜}
    (hV : DifferentiableWithinAt 𝕜 (sectionCoord 𝕜 (F := E) γ V (γ t)) s t)
    (hW : DifferentiableWithinAt 𝕜 (sectionCoord 𝕜 (F := E) γ W (γ t)) s t) :
    alongCurveWithin cov γ (fun r ↦ V r + W r) s t =
      alongCurveWithin cov γ V s t + alongCurveWithin cov γ W s t := by
  rw [alongCurveWithin_apply, alongCurveWithin_apply, alongCurveWithin_apply,
    alongCurveInChartWithin_add cov γ V W s (γ t) hV hW, map_add]

/-- The unrestricted moving-chart candidate is additive in the field. -/
theorem alongCurve_add (W : ∀ t, TangentSpace I (γ t)) {t : 𝕜}
    (hV : DifferentiableAt 𝕜 (sectionCoord 𝕜 (F := E) γ V (γ t)) t)
    (hW : DifferentiableAt 𝕜 (sectionCoord 𝕜 (F := E) γ W (γ t)) t) :
    alongCurve cov γ (fun r ↦ V r + W r) t =
      alongCurve cov γ V t + alongCurve cov γ W t := by
  rw [← alongCurveWithin_univ, ← alongCurveWithin_univ, ← alongCurveWithin_univ]
  exact alongCurveWithin_add cov γ V W Set.univ hV.differentiableWithinAt
    hW.differentiableWithinAt

/-- The coordinate formula within a parameter set respects subtraction of fields. -/
private theorem alongCurveInChartWithin_sub (W : ∀ t, TangentSpace I (γ t)) (s : Set 𝕜)
    (x : M) {t : 𝕜}
    (hV : DifferentiableWithinAt 𝕜 (sectionCoord 𝕜 (F := E) γ V x) s t)
    (hW : DifferentiableWithinAt 𝕜 (sectionCoord 𝕜 (F := E) γ W x) s t) :
    alongCurveInChartWithin cov γ (fun r ↦ V r - W r) s x t =
      alongCurveInChartWithin cov γ V s x t - alongCurveInChartWithin cov γ W s x t := by
  rw [alongCurveInChartWithin_apply, alongCurveInChartWithin_apply,
    alongCurveInChartWithin_apply, sectionCoord_fun_sub, derivWithin_sub hV hW]
  simp only [Pi.sub_apply, map_sub, sub_apply]
  abel

/-- Covariant differentiation within a parameter set respects subtraction of differentiable
fields. -/
theorem alongCurveWithin_sub (W : ∀ t, TangentSpace I (γ t)) (s : Set 𝕜) {t : 𝕜}
    (hV : DifferentiableWithinAt 𝕜 (sectionCoord 𝕜 (F := E) γ V (γ t)) s t)
    (hW : DifferentiableWithinAt 𝕜 (sectionCoord 𝕜 (F := E) γ W (γ t)) s t) :
    alongCurveWithin cov γ (fun r ↦ V r - W r) s t =
      alongCurveWithin cov γ V s t - alongCurveWithin cov γ W s t := by
  rw [alongCurveWithin_apply, alongCurveWithin_apply, alongCurveWithin_apply,
    alongCurveInChartWithin_sub cov γ V W s (γ t) hV hW, map_sub]

/-- Covariant differentiation along a curve respects subtraction of differentiable fields. -/
theorem alongCurve_sub (W : ∀ t, TangentSpace I (γ t)) {t : 𝕜}
    (hV : DifferentiableAt 𝕜 (sectionCoord 𝕜 (F := E) γ V (γ t)) t)
    (hW : DifferentiableAt 𝕜 (sectionCoord 𝕜 (F := E) γ W (γ t)) t) :
    alongCurve cov γ (fun r ↦ V r - W r) t =
      alongCurve cov γ V t - alongCurve cov γ W t := by
  rw [← alongCurveWithin_univ, ← alongCurveWithin_univ, ← alongCurveWithin_univ]
  exact alongCurveWithin_sub cov γ V W Set.univ hV.differentiableWithinAt
    hW.differentiableWithinAt

/-- The coordinate formula within a parameter set obeys the scalar Leibniz rule. -/
private theorem alongCurveInChartWithin_smul (f : 𝕜 → 𝕜) (s : Set 𝕜) (x : M) {t : 𝕜}
    (hf : DifferentiableWithinAt 𝕜 f s t)
    (hV : DifferentiableWithinAt 𝕜 (sectionCoord 𝕜 (F := E) γ V x) s t) :
    alongCurveInChartWithin cov γ (fun r ↦ f r • V r) s x t =
      derivWithin f s t • sectionCoord 𝕜 (F := E) γ V x t +
        f t • alongCurveInChartWithin cov γ V s x t := by
  rw [alongCurveInChartWithin_apply, alongCurveInChartWithin_apply, sectionCoord_fun_smul,
    derivWithin_smul hf hV]
  simp only [Pi.smul_apply', map_smul, smul_add]
  abel

/-- The moving-chart candidate within a parameter set obeys the scalar Leibniz rule. -/
theorem alongCurveWithin_smul (f : 𝕜 → 𝕜) (s : Set 𝕜) {t : 𝕜}
    (hf : DifferentiableWithinAt 𝕜 f s t)
    (hV : DifferentiableWithinAt 𝕜 (sectionCoord 𝕜 (F := E) γ V (γ t)) s t) :
    alongCurveWithin cov γ (fun r ↦ f r • V r) s t =
      derivWithin f s t • V t + f t • alongCurveWithin cov γ V s t := by
  rw [alongCurveWithin_apply, alongCurveWithin_apply,
    alongCurveInChartWithin_smul cov γ V f s (γ t) hf hV, map_add, map_smul, map_smul,
    sectionCoord_apply,
    (trivializationAt E (TangentSpace I) (γ t)).symmL_continuousLinearMapAt (R := 𝕜)
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t)) (V t)]

/-- The unrestricted moving-chart candidate obeys the scalar Leibniz rule. -/
theorem alongCurve_smul (f : 𝕜 → 𝕜) {t : 𝕜} (hf : DifferentiableAt 𝕜 f t)
    (hV : DifferentiableAt 𝕜 (sectionCoord 𝕜 (F := E) γ V (γ t)) t) :
    alongCurve cov γ (fun r ↦ f r • V r) t =
      deriv f t • V t + f t • alongCurve cov γ V t := by
  rw [← alongCurveWithin_univ, ← alongCurveWithin_univ, ← derivWithin_univ]
  exact alongCurveWithin_smul cov γ V f Set.univ hf.differentiableWithinAt
    hV.differentiableWithinAt

/-- The coordinate formula within a parameter set commutes with multiplication by a constant
scalar, without a differentiability hypothesis on the field. -/
private theorem alongCurveInChartWithin_const_smul (c : 𝕜) (s : Set 𝕜) (x : M) (t : 𝕜) :
    alongCurveInChartWithin cov γ (fun r ↦ c • V r) s x t =
      c • alongCurveInChartWithin cov γ V s x t := by
  have hcoord : sectionCoord 𝕜 (F := E) γ (fun r ↦ c • V r) x =
      c • sectionCoord 𝕜 (F := E) γ V x := by
    rw [sectionCoord_fun_smul (F := E) γ V (fun _ ↦ c) x]
    rfl
  rw [alongCurveInChartWithin_apply, alongCurveInChartWithin_apply, hcoord,
    derivWithin_const_smul_field]
  simp only [Pi.smul_apply, map_smul, smul_apply, smul_add]

/-- The moving-chart candidate within a parameter set commutes with multiplication by a constant
scalar, without a differentiability hypothesis on the field. -/
@[simp]
theorem alongCurveWithin_const_smul (c : 𝕜) (s : Set 𝕜) (t : 𝕜) :
    alongCurveWithin cov γ (fun r ↦ c • V r) s t = c • alongCurveWithin cov γ V s t := by
  rw [alongCurveWithin_apply, alongCurveWithin_apply,
    alongCurveInChartWithin_const_smul cov γ V c s (γ t) t, map_smul]

/-- The unrestricted moving-chart candidate commutes with multiplication by a constant scalar,
without a differentiability hypothesis on the field. -/
@[simp]
theorem alongCurve_const_smul (c : 𝕜) (t : 𝕜) :
    alongCurve cov γ (fun r ↦ c • V r) t = c • alongCurve cov γ V t := by
  rw [← alongCurveWithin_univ, ← alongCurveWithin_univ]
  exact alongCurveWithin_const_smul cov γ V c Set.univ t

/-- The moving-chart candidate of the zero field within a parameter set is zero. -/
@[simp]
theorem alongCurveWithin_zero (s : Set 𝕜) (t : 𝕜) :
    alongCurveWithin cov γ (fun r : 𝕜 ↦ (0 : TangentSpace I (γ r))) s t = 0 := by
  rw [alongCurveWithin_apply, alongCurveInChartWithin_apply, sectionCoord_fun_zero (γ := γ)]
  simp only [derivWithin_zero, Pi.zero_apply, map_zero, zero_apply, add_zero]

/-- The unrestricted moving-chart candidate of the zero field is zero. -/
@[simp]
theorem alongCurve_zero (t : 𝕜) :
    alongCurve cov γ (fun r : 𝕜 ↦ (0 : TangentSpace I (γ r))) t = 0 := by
  rw [← alongCurveWithin_univ]
  exact alongCurveWithin_zero cov γ Set.univ t

/-! ### Constant curves -/

/-- Along a constant curve at `x`, the moving-chart candidate within a parameter set is the
ordinary derivative within that set of the field, read in the model space `E = T_x M`.  No
differentiability of the field is needed; where the set does not have unique derivatives at `t`,
both sides are `0`. -/
@[simp]
theorem alongCurveWithin_const (x : M) (W : 𝕜 → E) {s : Set 𝕜} {t : 𝕜} :
    alongCurveWithin cov (fun _ : 𝕜 ↦ x) W s t = derivWithin W s t := by
  have hcoord : sectionCoord 𝕜 (F := E) (V := TangentSpace I) (fun _ : 𝕜 ↦ x) W x = W :=
    funext fun r ↦ (sectionCoord_apply (F := E) (V := TangentSpace I) _ W x r).trans
      (continuousLinearMapAt_trivializationAt_self (I := I) x (W r))
  -- Unfold the candidate by `change`: `W` is `E`-valued, so rewriting with the defining lemmas
  -- would have to see through the identification `TangentSpace I x = E`.
  change (trivializationAt E (TangentSpace I) x).symmL 𝕜 x
      (derivWithin (sectionCoord 𝕜 (F := E) (V := TangentSpace I) (fun _ : 𝕜 ↦ x) W x) s t +
        christoffelMap (Module.finBasis 𝕜 E)
          (cov.isCovariantDerivativeOn (s := (trivializationAt E (TangentSpace I) x).baseSet)) x
            (sectionCoord 𝕜 (F := E) (V := TangentSpace I) (fun _ : 𝕜 ↦ x) W x t)
            (derivWithin (extChartAt I x ∘ fun _ : 𝕜 ↦ x) s t)) = _
  have hchart : derivWithin (extChartAt I x ∘ fun _ : 𝕜 ↦ x) s t = 0 := by
    rw [Function.comp_def, derivWithin_fun_const]
  rw [hcoord, hchart, map_zero, add_zero]
  exact symmL_trivializationAt_self (I := I) x (derivWithin W s t)

/-- Along a constant curve at `x`, the unrestricted moving-chart candidate is the ordinary
derivative of the field, read in the model space `E = T_x M`. -/
@[simp]
theorem alongCurve_const (x : M) (W : 𝕜 → E) (t : 𝕜) :
    alongCurve cov (fun _ : 𝕜 ↦ x) W t = deriv W t :=
  (alongCurveWithin_univ cov _ W t).symm.trans
    ((alongCurveWithin_const cov x W).trans
      (congrFun (derivWithin_univ (f := W)) t))

/-- Along a constant curve at `x`, the moving-chart candidate within a parameter set is the
ordinary derivative of the field in the fixed tangent space `TangentSpace I x`. -/
theorem alongCurveWithin_const_of_hasDerivWithinAt (x : M) {W : 𝕜 → TangentSpace I x}
    {W' : TangentSpace I x} {s : Set 𝕜} {t : 𝕜} (hW : HasDerivWithinAt W W' s t)
    (hs : UniqueDiffWithinAt 𝕜 s t) :
    alongCurveWithin cov (fun _ ↦ x) W s t = W' := by
  -- The fibre carries only its topology here; borrow the norm of the model space `E`, which
  -- induces that topology, to read off the derivative.
  let _ : NormedAddCommGroup (TangentSpace I x) := inferInstanceAs (NormedAddCommGroup E)
  let _ : NormedSpace 𝕜 (TangentSpace I x) := inferInstanceAs (NormedSpace 𝕜 E)
  exact (alongCurveWithin_const cov x W).trans (hW.derivWithin hs)

/-- Along a constant curve at `x`, the unrestricted moving-chart candidate is the ordinary
derivative of the field in the fixed tangent space `TangentSpace I x`. -/
theorem alongCurve_const_of_hasDerivAt (x : M) {W : 𝕜 → TangentSpace I x} {W' : TangentSpace I x}
    {t : 𝕜} (hW : HasDerivAt W W' t) :
    alongCurve cov (fun _ ↦ x) W t = W' := by
  rw [← alongCurveWithin_univ]
  refine alongCurveWithin_const_of_hasDerivWithinAt cov x ?_ uniqueDiffWithinAt_univ
  -- `HasDerivAt.hasDerivWithinAt` needs a normed target, which the fibre lacks. Both predicates
  -- are `HasDerivAtFilter` at a filter, so rewriting `𝓝[univ] t` to `𝓝 t` turns the goal into
  -- `HasDerivAtFilter W W' t (𝓝 t)`, the definition of `HasDerivAt W W' t`.
  rwa [HasDerivWithinAt, nhdsWithin_univ]

/-- Along a constant curve at `x`, a constant field has vanishing covariant derivative. -/
@[simp]
theorem alongCurve_const_const (x : M) (w : TangentSpace I x) (t : 𝕜) :
    alongCurve cov (fun _ ↦ x) (fun _ ↦ w) t = 0 :=
  -- Read the constant field in the model space `E = T_x M`, where its derivative vanishes.
  (alongCurve_const cov x (fun _ ↦ w) t).trans (deriv_const (F := E) t w)

/-! ### Locality and reparametrization -/

/-- Intersecting the parameter set with a neighbourhood of `t` does not change the moving-chart
candidate there. -/
theorem alongCurveWithin_inter {s u : Set 𝕜} {t : 𝕜} (hu : u ∈ 𝓝 t) :
    alongCurveWithin cov γ V (s ∩ u) t = alongCurveWithin cov γ V s t := by
  rw [alongCurveWithin_apply, alongCurveWithin_apply, alongCurveInChartWithin_apply,
    alongCurveInChartWithin_apply, derivWithin_inter hu, derivWithin_inter hu]

/-- On a parameter set which is a neighbourhood of `t`, the restricted moving-chart candidate
equals the unrestricted one. -/
theorem alongCurveWithin_of_mem_nhds {s : Set 𝕜} {t : 𝕜} (hs : s ∈ 𝓝 t) :
    alongCurveWithin cov γ V s t = alongCurve cov γ V t := by
  rw [alongCurveWithin_apply, alongCurve_apply, alongCurveInChartWithin_apply,
    alongCurveInChartWithin_apply, derivWithin_of_mem_nhds hs, derivWithin_of_mem_nhds hs,
    derivWithin_univ, derivWithin_univ]

/-- Restricting the parameter set preserves the moving-chart candidate when derivatives on the
larger set are defined and the smaller set has a unique derivative at `t`. -/
theorem alongCurveWithin_subset {s u : Set 𝕜} {t : 𝕜} (hsu : s ⊆ u)
    (hs : UniqueDiffWithinAt 𝕜 s t)
    (hV : DifferentiableWithinAt 𝕜 (sectionCoord 𝕜 (F := E) γ V (γ t)) u t)
    (hγ : DifferentiableWithinAt 𝕜 (extChartAt I (γ t) ∘ γ) u t) :
    alongCurveWithin cov γ V s t = alongCurveWithin cov γ V u t := by
  rw [alongCurveWithin_apply, alongCurveWithin_apply, alongCurveInChartWithin_apply,
    alongCurveInChartWithin_apply, derivWithin_subset hsu hs hV,
    derivWithin_subset hsu hs hγ]

/-- On a set with unique derivatives, restricting differentiable curve and field data to the
set preserves their unrestricted covariant derivative. -/
theorem alongCurveWithin_eq_alongCurve {s : Set 𝕜} {t : 𝕜}
    (hs : UniqueDiffWithinAt 𝕜 s t) (hγ : MDifferentiableAt 𝓘(𝕜, 𝕜) I γ t)
    (hV : DifferentiableAt 𝕜 (sectionCoord 𝕜 (F := E) γ V (γ t)) t) :
    alongCurveWithin cov γ V s t = alongCurve cov γ V t := by
  rw [alongCurveWithin_subset cov γ V (Set.subset_univ s) hs hV.differentiableWithinAt
    ((mdifferentiableAt_extChartAt (I := I) (mem_chart_source H (γ t))).comp t
      hγ).differentiableAt.differentiableWithinAt, alongCurveWithin_univ]

variable {γ} in
/-- Covariant derivatives of sections along locally equal curves agree after identifying
their fibres. Values at the tested parameter are required as well as within-set germs. -/
theorem alongCurveWithin_congr_heq {δ : 𝕜 → M} {W : ∀ r, TangentSpace I (δ r)}
    {s : Set 𝕜} {t : 𝕜} (hγ : γ =ᶠ[𝓝[s] t] δ) (hγt : γ t = δ t)
    (hV : ∀ᶠ r in 𝓝[s] t, HEq (V r) (W r)) (hVt : HEq (V t) (W t)) :
    HEq (alongCurveWithin cov γ V s t) (alongCurveWithin cov δ W s t) := by
  have hread {x y : M} {v : TangentSpace I x} {w : TangentSpace I y}
      (hxy : x = y) (hvw : HEq v w) (z : M) :
      (trivializationAt E (TangentSpace I) z).continuousLinearMapAt 𝕜 x v =
        (trivializationAt E (TangentSpace I) z).continuousLinearMapAt 𝕜 y w := by
    subst y
    rw [eq_of_heq hvw]
  have hcoord (x : M) : sectionCoord 𝕜 (F := E) γ V x =ᶠ[𝓝[s] t]
      sectionCoord 𝕜 (F := E) δ W x := by
    filter_upwards [hγ, hV] with r hr hv
    simpa only [sectionCoord_apply] using hread hr hv x
  have hcoordt (x : M) : sectionCoord 𝕜 (F := E) γ V x t =
      sectionCoord 𝕜 (F := E) δ W x t := by
    simpa only [sectionCoord_apply] using hread hγt hVt x
  have hderiv (x : M) := (hcoord x).derivWithin_eq (hcoordt x)
  have hchart (x : M) := (hγ.fun_comp (extChartAt I x)).derivWithin_eq
    (congrArg (extChartAt I x) hγt)
  rw [alongCurveWithin_apply, alongCurveWithin_apply,
    alongCurveInChartWithin_apply, alongCurveInChartWithin_apply,
    hderiv, hcoordt, hchart]
  generalize γ t = x at *
  generalize δ t = y at *
  subst y
  rfl

/-- The moving-chart candidate within a parameter set depends only on the germ of the field along
that set, together with its value at the parameter under consideration. -/
theorem alongCurveWithin_congr {W : ∀ t, TangentSpace I (γ t)} {s : Set 𝕜} {t : 𝕜}
    (h : ∀ᶠ r in 𝓝[s] t, V r = W r) (ht : V t = W t) :
    alongCurveWithin cov γ V s t = alongCurveWithin cov γ W s t := by
  exact eq_of_heq (alongCurveWithin_congr_heq cov V Filter.EventuallyEq.rfl rfl
    (h.mono fun _ ↦ heq_of_eq) (heq_of_eq ht))

/-- The unrestricted moving-chart candidate depends only on the germ of the field at the parameter
under consideration. -/
theorem alongCurve_congr {W : ∀ t, TangentSpace I (γ t)} {t : 𝕜}
    (h : ∀ᶠ r in 𝓝 t, V r = W r) : alongCurve cov γ V t = alongCurve cov γ W t := by
  rw [← alongCurveWithin_univ, ← alongCurveWithin_univ]
  exact alongCurveWithin_congr cov γ V (by rwa [nhdsWithin_univ]) h.self_of_nhds

variable {γ} in
/-- Covariant derivatives along locally equal curves agree after identifying their fibres. -/
theorem alongCurve_congr_heq {δ : 𝕜 → M} {W : ∀ r, TangentSpace I (δ r)} {t : 𝕜}
    (hγ : γ =ᶠ[𝓝 t] δ) (hV : ∀ᶠ r in 𝓝 t, HEq (V r) (W r)) :
    HEq (alongCurve cov γ V t) (alongCurve cov δ W t) := by
  rw [← alongCurveWithin_univ, ← alongCurveWithin_univ]
  exact alongCurveWithin_congr_heq cov V (by rwa [nhdsWithin_univ]) hγ.eq_of_nhds
    (by rwa [nhdsWithin_univ]) hV.self_of_nhds

/-- The moving-chart candidate within a parameter set is natural under differentiable
reparametrization mapping that set into the parameter set of the original curve. The curve and the
field must both read differentiably at `φ t` in the chart centred at `γ (φ t)`. -/
theorem alongCurveWithin_comp (φ : 𝕜 → 𝕜) {s s' : Set 𝕜} {t : 𝕜}
    (hφ : DifferentiableWithinAt 𝕜 φ s' t) (hmaps : Set.MapsTo φ s' s)
    (hγ : DifferentiableWithinAt 𝕜 (extChartAt I (γ (φ t)) ∘ γ) s (φ t))
    (hV : DifferentiableWithinAt 𝕜 (sectionCoord 𝕜 (F := E) γ V (γ (φ t))) s (φ t)) :
    alongCurveWithin cov (γ ∘ φ) (fun r ↦ V (φ r)) s' t =
      derivWithin φ s' t • alongCurveWithin cov γ V s (φ t) := by
  have hVcomp : derivWithin (sectionCoord 𝕜 (F := E) γ V (γ (φ t)) ∘ φ) s' t =
      derivWithin φ s' t • derivWithin (sectionCoord 𝕜 (F := E) γ V (γ (φ t))) s (φ t) :=
    derivWithin.scomp t hV hφ hmaps
  have hγcomp : derivWithin ((extChartAt I (γ (φ t)) ∘ γ) ∘ φ) s' t =
      derivWithin φ s' t • derivWithin (extChartAt I (γ (φ t)) ∘ γ) s (φ t) :=
    derivWithin.scomp t hγ hφ hmaps
  rw [alongCurveWithin_apply, alongCurveWithin_apply, alongCurveInChartWithin_apply,
    alongCurveInChartWithin_apply, sectionCoord_comp, ← Function.comp_assoc]
  simp only [Function.comp_apply]
  rw [hVcomp, hγcomp, map_smul, ← smul_add, map_smul]

/-- The unrestricted moving-chart candidate is natural under differentiable reparametrization.
The curve and the field must both read differentiably at `φ t` in the chart centred at
`γ (φ t)`. -/
theorem alongCurve_comp (φ : 𝕜 → 𝕜) {t : 𝕜} (hφ : DifferentiableAt 𝕜 φ t)
    (hγ : DifferentiableAt 𝕜 (extChartAt I (γ (φ t)) ∘ γ) (φ t))
    (hV : DifferentiableAt 𝕜 (sectionCoord 𝕜 (F := E) γ V (γ (φ t))) (φ t)) :
    alongCurve cov (γ ∘ φ) (fun r ↦ V (φ r)) t =
      deriv φ t • alongCurve cov γ V (φ t) := by
  rw [← alongCurveWithin_univ, ← alongCurveWithin_univ, ← derivWithin_univ]
  exact alongCurveWithin_comp cov γ V φ hφ.differentiableWithinAt (Set.mapsTo_univ φ Set.univ)
    hγ.differentiableWithinAt hV.differentiableWithinAt

/-- Reflecting the parameter negates the covariant derivative of a transported field, without
regularity assumptions on the curve or field. -/
theorem alongCurve_comp_const_sub (d t : 𝕜) :
    alongCurve cov (fun r ↦ γ (d - r)) (fun r ↦ V (d - r)) t =
      -alongCurve cov γ V (d - t) := by
  have hcoord : sectionCoord 𝕜 (F := E) (fun r ↦ γ (d - r)) (fun r ↦ V (d - r)) (γ (d - t)) =
      fun r ↦ sectionCoord 𝕜 (F := E) γ V (γ (d - t)) (d - r) := by
    simpa only [Function.comp_def] using sectionCoord_comp (F := E) γ V
      (fun r ↦ d - r) (γ (d - t))
  have hchart : deriv (extChartAt I (γ (d - t)) ∘ fun r ↦ γ (d - r)) t =
      -deriv (extChartAt I (γ (d - t)) ∘ γ) (d - t) := by
    simpa only [Function.comp_def] using
      deriv_comp_const_sub (extChartAt I (γ (d - t)) ∘ γ) d t
  rw [alongCurve_apply, alongCurve_apply, alongCurveInChartWithin_apply,
    alongCurveInChartWithin_apply, hcoord]
  simp only [derivWithin_univ, hchart, deriv_comp_const_sub, map_neg, ← neg_add]

/-- Translating the parameter translates the covariant derivative of a transported field, without
regularity assumptions on the curve or field. -/
theorem alongCurve_comp_add_const (c t : 𝕜) :
    alongCurve cov (fun r ↦ γ (r + c)) (fun r ↦ V (r + c)) t = alongCurve cov γ V (t + c) := by
  have hcoord : sectionCoord 𝕜 (F := E) (fun r ↦ γ (r + c)) (fun r ↦ V (r + c)) (γ (t + c)) =
      fun r ↦ sectionCoord 𝕜 (F := E) γ V (γ (t + c)) (r + c) := by
    simpa only [Function.comp_def] using sectionCoord_comp (F := E) γ V
      (fun r ↦ r + c) (γ (t + c))
  have hchart : deriv (extChartAt I (γ (t + c)) ∘ fun r ↦ γ (r + c)) t =
      deriv (extChartAt I (γ (t + c)) ∘ γ) (t + c) := by
    simpa only [Function.comp_def] using
      deriv_comp_add_const (extChartAt I (γ (t + c)) ∘ γ) c t
  rw [alongCurve_apply, alongCurve_apply, alongCurveInChartWithin_apply,
    alongCurveInChartWithin_apply, hcoord]
  simp only [derivWithin_univ, hchart, deriv_comp_add_const]

/-! ### Finite sums -/

/-- Covariant differentiation within a parameter set commutes with finite sums of fields having
differentiable coordinate readings. -/
theorem alongCurveWithin_sum {ι : Type*} (A : Finset ι) (W : ι → ∀ r, TangentSpace I (γ r))
    {s : Set 𝕜} {t : 𝕜}
    (hW : ∀ i ∈ A, DifferentiableWithinAt 𝕜 (sectionCoord 𝕜 (F := E) γ (W i) (γ t)) s t) :
    alongCurveWithin cov γ (fun r ↦ ∑ i ∈ A, W i r) s t =
      ∑ i ∈ A, alongCurveWithin cov γ (W i) s t := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert i A hi ih =>
    have hWA : ∀ j ∈ A, DifferentiableWithinAt 𝕜 (sectionCoord 𝕜 (F := E) γ (W j) (γ t)) s t :=
      fun j hj ↦ hW j (Finset.mem_insert_of_mem hj)
    simp only [Finset.sum_insert hi]
    rw [alongCurveWithin_add cov γ (W i) _ s (hW i (Finset.mem_insert_self i A))
      (differentiableWithinAt_sectionCoord_sum γ hWA), ih hWA]

/-- Covariant differentiation along a curve commutes with finite sums of fields having
differentiable coordinate readings. -/
theorem alongCurve_sum {ι : Type*} (A : Finset ι) (W : ι → ∀ r, TangentSpace I (γ r)) {t : 𝕜}
    (hW : ∀ i ∈ A, DifferentiableAt 𝕜 (sectionCoord 𝕜 (F := E) γ (W i) (γ t)) t) :
    alongCurve cov γ (fun r ↦ ∑ i ∈ A, W i r) t = ∑ i ∈ A, alongCurve cov γ (W i) t := by
  simpa only [alongCurveWithin_univ] using
    alongCurveWithin_sum cov γ A W (s := Set.univ) fun i hi ↦ (hW i hi).differentiableWithinAt

/-! ### Frames along a curve -/

/-- **Covariant product rule for linear maps applied to a moving vector.** Let `Φ r` be linear
maps from a finite-dimensional space `G` to the tangent spaces along `γ`, such as a frame of the
tangent bundle along the curve, whose fields `r ↦ Φ r v` have differentiable coordinate readings,
and let `c` be a curve in `G` differentiable at `t`. The covariant derivative of the field
`r ↦ Φ r (c r)` at `t` is that of the field `r ↦ Φ r (c t)`, whose coefficient is frozen at its
value at `t`, plus `Φ t` applied to the ordinary derivative of `c`. This is the covariant form of
`deriv_clm_apply`. -/
theorem alongCurve_apply_apply {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    [FiniteDimensional 𝕜 G] (Φ : ∀ r, G →L[𝕜] TangentSpace I (γ r)) (c : 𝕜 → G) {t : 𝕜}
    (hΦ : ∀ v, DifferentiableAt 𝕜 (sectionCoord 𝕜 (F := E) γ (fun r ↦ Φ r v) (γ t)) t)
    (hc : DifferentiableAt 𝕜 c t) :
    alongCurve cov γ (fun r ↦ Φ r (c r)) t =
      alongCurve cov γ (fun r ↦ Φ r (c t)) t + Φ t (deriv c t) := by
  classical
  set b := Module.finBasis 𝕜 G
  -- Expand vectors of `G` in the basis `b`, with coefficients read by `b.equivFunL`.
  have hexp (r : 𝕜) (v : G) : Φ r v = ∑ i, b.equivFunL v i • Φ r (b i) := by
    conv_lhs => rw [← b.sum_equivFun v]
    simp only [map_sum, map_smul, Module.Basis.equivFunL_apply, Module.Basis.equivFun_apply]
  have hf (i : Fin (Module.finrank 𝕜 G)) :
      HasDerivAt (fun r ↦ b.equivFunL (c r) i) (b.equivFunL (deriv c t) i) t :=
    ((ContinuousLinearMap.proj i).comp b.equivFunL.toContinuousLinearMap).hasFDerivAt
      |>.comp_hasDerivAt t hc.hasDerivAt
  -- Frozen coefficients: the covariant derivative is linear over constant scalars.
  have hfrozen : alongCurve cov γ (fun r ↦ Φ r (c t)) t =
      ∑ i, b.equivFunL (c t) i • alongCurve cov γ (fun r ↦ Φ r (b i)) t := by
    simp_rw [hexp _ (c t)]
    rw [alongCurve_sum cov γ _ _ fun i _ ↦ by
      simpa only [sectionCoord_fun_smul] using
        (differentiableAt_const (b.equivFunL (c t) i)).smul (hΦ (b i))]
    simp only [alongCurve_const_smul]
  -- Moving coefficients: the scalar Leibniz rule on each basis field.
  rw [hfrozen, show (fun r ↦ Φ r (c r)) = fun r ↦ ∑ i, b.equivFunL (c r) i • Φ r (b i) from
      funext fun r ↦ hexp r (c r), alongCurve_sum cov γ _ _ fun i _ ↦ by
      simpa only [sectionCoord_fun_smul] using (hf i).differentiableAt.smul (hΦ (b i)),
    hexp t (deriv c t), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [alongCurve_smul cov γ (fun r ↦ Φ r (b i)) _ (hf i).differentiableAt (hΦ (b i)),
    (hf i).deriv, add_comm]

end CovariantDerivative

section ConnectionCongr

open TauCeti.Manifold

variable
  {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I]

namespace CovariantDerivative

/-- Along-curve covariant differentiation at `t` depends on the connection only through its action
on vector fields differentiable at `γ t`. -/
theorem alongCurveWithin_congr_covariantDerivative
    {cov₁ cov₂ : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    {γ : 𝕜 → M} {V : ∀ r, TangentSpace I (γ r)} {s : Set 𝕜} {t : 𝕜}
    (h : ∀ ⦃Y : Π y : M, TangentSpace I y⦄, MDiffAt (T% Y) (γ t) → cov₁ Y (γ t) = cov₂ Y (γ t)) :
    alongCurveWithin cov₁ γ V s t = alongCurveWithin cov₂ γ V s t := by
  rw [alongCurveWithin_apply, alongCurveInChartWithin_apply,
    alongCurveWithin_apply, alongCurveInChartWithin_apply,
    christoffelMap_congr (Module.finBasis 𝕜 E) _ _ fun _ _ hY ↦ h hY]

/-- Unrestricted along-curve covariant differentiation at `t` depends on the connection only
through its action on vector fields differentiable at `γ t`. -/
theorem alongCurve_congr_covariantDerivative
    {cov₁ cov₂ : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    {γ : 𝕜 → M} {V : ∀ r, TangentSpace I (γ r)} {t : 𝕜}
    (h : ∀ ⦃Y : Π y : M, TangentSpace I y⦄, MDiffAt (T% Y) (γ t) → cov₁ Y (γ t) = cov₂ Y (γ t)) :
    alongCurve cov₁ γ V t = alongCurve cov₂ γ V t := by
  simpa only [← alongCurveWithin_univ] using alongCurveWithin_congr_covariantDerivative h

end CovariantDerivative

end ConnectionCongr
