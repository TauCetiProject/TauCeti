/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.DysonSeries
public import TauCeti.Analysis.ODE.Periodic.Monodromy
public import TauCeti.Topology.Instances.AddCircle.Cover
import TauCeti.MeasureTheory.Integral.IntervalIntegral.CauchySchwarz
import TauCeti.Topology.Instances.AddCircle.Coe

/-!
# Twisted periodic solutions of linear equations and the return map

Let `M : ℝ → (X →L[ℝ] X)` be a continuous path of bounded operators on a Banach space `X`, periodic
of period `d`, and let `Ψ = TauCeti.dysonSeriesLeft M` be the propagator of `w' = M w`, so that
`P = Ψ(d)` is the return map. For a real twist `ε` consider maps twisted by `ε` along `d`, that is,
with `w (t + d) = ε • w t`: for `ε = 1` these are the `d`-periodic maps, for `ε = -1` the
`d`-antiperiodic ones. On them the first-order operator

`L w = w' - M w`

(`TauCeti.twistedLinearOperator`) maps the `C¹` twisted maps (`TauCeti.twistedContDiff`) to the
continuous twisted maps (`TauCeti.twistedContinuous`). This file computes its kernel and cokernel
in terms of the finite complex `ε - P : X → X`. The twisted maps are the sections of the flat
bundle with monodromy `ε • 1`, and the operator theory below is the specialization to this
monodromy of `TauCeti.Analysis.ODE.Periodic.Monodromy`. The results about the operator are the
monodromy results for `Q = ε • 1`, applied with `TauCeti.apply_add_smul_one_apply` (a `d`-periodic
`M` is compatible with `ε • 1`) and Mathlib's `IsUnit.smul_bijective` (`ε • 1` is by definition
the action of `ε` on `X`, so it is bijective for `ε ≠ 0`); this file restates only those used in
the scalar form. The scalar definitions are exposed and unfold to their monodromy counterparts, so
the remaining monodromy results apply to them directly.

By variation of constants (`TauCeti.eq_dysonSeriesLeft_apply_add_integral`), a solution of
`w' = M w + f` satisfies `w d = P (w 0) + E f`, where

`E f = Ψ(d) (∫₀ᵈ Ψ(s)⁻¹ (f s) ds)`

(`TauCeti.twistedEndpoint`) is the value at time `d` of the solution with zero initial value.
Such a solution is twisted exactly when `w d = ε • w 0`
(`TauCeti.forall_add_eq_apply_iff_apply_eq_apply`), that is, when `(ε - P) (w 0) = E f`. Hence:

* evaluation at `0` is a linear equivalence from the kernel of `L` onto the kernel of `ε - P`
  (`TauCeti.kerTwistedLinearOperatorEquiv`), with inverse `x ↦ (t ↦ Ψ t x)`;
* `f` lies in the range of `L` exactly when `E f` lies in the range of `ε - P`
  (`TauCeti.mem_range_monodromyLinearOperator_iff`);
* for `d > 0` and `ε ≠ 0` the endpoint map `E` is surjective
  (`TauCeti.twistedEndpoint_surjective`), since a forcing on `[0, d]` vanishing at both ends
  extends to a map twisted by `ε` (`TauCeti.exists_continuous_add_eq_apply_eqOn`), so it
  induces a linear equivalence from the cokernel of `L` onto the cokernel of `ε - P`
  (`TauCeti.quotientRangeTwistedLinearOperatorEquiv`).

When `ε - P` is invertible the same formula gives an a priori estimate: every solution of
`w' = M w + f` with `w d = ε • w 0` satisfies `‖w t‖ ≤ C ∫₀ᵈ ‖f‖` on `[0, d]`, with `C` depending
only on `M`, `d` and `ε` (`TauCeti.exists_forall_norm_le_mul_integral_norm`). For `ε = 1` and the
linearization of a Hamiltonian vector field along a nondegenerate periodic orbit, this is the
estimate which shows that loops near the orbit are controlled by their defect from Hamilton's
equation.

So for `d > 0` and `ε ≠ 0` the kernel and cokernel of `d/dt - M` on twisted loops are those of the
finite complex `ε - P : X → X`, for an arbitrary continuous periodic coefficient `M`. When moreover
`X` is finite-dimensional, the kernel and cokernel of `L` have the same dimension
(`TauCeti.finrank_ker_twistedLinearOperator_eq_finrank_quotient_range`), and `L` is surjective
exactly when it is injective, exactly when `det (ε - P) ≠ 0`
(`TauCeti.range_monodromyLinearOperator_eq_top_iff_det_ne_zero`): the Fredholm alternative for
periodic linear equations. For the normal operator `∂s + J₀ ∂t + S(t)` of an orbit torus, the
operators `∂t - J₀ S(t)` on loops twisted by the sign characters of the orbit are of this form, with
`P` the linearized return map; their kernels and cokernels are those of `1 - P` and `-1 - P`.

When `ε - P` is invertible, the a priori estimate integrates to an `L²` estimate, in finite
dimension a quantitative form of injectivity: every solution of `w' = M w + f` with
`w d = ε • w 0` satisfies `∫₀ᵈ ‖w‖² ≤ C ∫₀ᵈ ‖f‖²` for a constant `C` depending only on `M`, `d`
and `ε` (`TauCeti.exists_forall_integral_norm_sq_le_mul_integral_norm_sq`). For `ε = 1` and the
linearized Hamiltonian equation along a nondegenerate orbit, this is the `L²` lower bound of the
asymptotic operator of Floer theory.

For `d > 0` and `ε ≠ 0` the two identifications together identify the determinant line
`det L = det (ker L) ⊗ (det (coker L))^*` with the determinant line of `ε - P`
(`TauCeti.detLineTwistedLinearOperatorEquiv`), with no assumption on the kernel: when `ε - P` is
not invertible the whole determinant line of its kernel and cokernel is retained. In finite
dimension the determinant line of the endomorphism `ε - P` has a canonical trivialization
(`LinearMap.detLineEndEquiv`), so `det L` is canonically trivialized as well. When `L` is
bijective, this trivialization is `(det (ε - P))⁻¹` times the one given by bijectivity
(`TauCeti.detLineEndEquiv_detLineMonodromyLinearOperatorEquiv`), so the two orientations of `det L`
differ by the sign of `det (ε - P)`
(`TauCeti.sign_detLineEndEquiv_detLineMonodromyLinearOperatorEquiv`). For the orbit-torus operators
this is the sign of `det (1 - P)` or `det (-1 - P)`.

A loop `S` on `AddCircle d` traversed `n` times is the loop `AddCircle.coverPullback n S` of period
`n d`, and its propagator over that period is `Ψ(d) ^ n`
(`TauCeti.dysonSeriesLeft_coverPullback`): the return map of the `n`-fold iterate of a periodic
orbit is the `n`-th power of its return map.

## Main definitions

* `TauCeti.twistedContinuous X d ε`, `TauCeti.twistedContDiff X d ε`: the continuous and the `C¹`
  maps `ℝ → X` twisted by `ε` along `d`.
* `TauCeti.twistedContinuousOneEquiv X d`: the continuous `d`-periodic maps `ℝ → X`, that is, the
  continuous maps twisted by `1` along `d`, are the continuous loops on `AddCircle d`.
* `TauCeti.twistedLinearOperator hM hper ε`: the operator `w ↦ w' - M w` between them.
* `TauCeti.twistedEndpoint hM d ε`: the endpoint map `f ↦ Ψ(d) (∫₀ᵈ Ψ(s)⁻¹ (f s) ds)`.
* `TauCeti.detLineTwistedLinearOperatorEquiv`: `det L ≃ det (ε - Ψ(d))` for `d > 0` and
  `ε ≠ 0`, computed on pure tensors by `TauCeti.detLineMonodromyLinearOperatorEquiv_tmul`.

## Main results

* `TauCeti.exists_forall_norm_le_mul_integral_norm`: the a priori estimate
  `‖w t‖ ≤ C ∫₀ᵈ ‖f‖` for twisted solutions when `ε - Ψ(d)` is invertible.
* `TauCeti.kerTwistedLinearOperatorEquiv`: `ker L ≃ ker (ε - Ψ(d))`.
* `TauCeti.quotientRangeTwistedLinearOperatorEquiv`: `coker L ≃ coker (ε - Ψ(d))` for `d > 0`
  and `ε ≠ 0`.
* `TauCeti.finrank_ker_twistedLinearOperator_eq_finrank_quotient_range`: in finite dimension, for
  `d > 0` and `ε ≠ 0`, `L` has index zero.
* `TauCeti.exists_forall_integral_norm_sq_le_mul_integral_norm_sq`: the `L²` estimate for twisted
  solutions when `ε - Ψ(d)` is invertible.
* `TauCeti.dysonSeriesLeft_coverPullback`: the return map of a loop traversed `n` times is
  `Ψ(d) ^ n`.

The solvability criterion, the Fredholm alternative and the orientation comparison for `L` are
the monodromy results `TauCeti.exists_monodromy_solution_iff`,
`TauCeti.range_monodromyLinearOperator_eq_top_iff_det_ne_zero` and
`TauCeti.sign_detLineEndEquiv_detLineMonodromyLinearOperatorEquiv` for `Q = ε • 1`.

## References

* E. A. Coddington and N. Levinson, *Theory of Ordinary Differential Equations*, McGraw–Hill
  (1955), Chapter 3, for linear systems with periodic coefficients and their monodromy.
-/

public section

noncomputable section

open Set intervalIntegral

namespace TauCeti

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

section Spaces

variable (X) in
/-- The continuous maps `f : ℝ → X` twisted by `ε` along `d`, that is, with
`f (t + d) = ε • f t`: the continuous sections with monodromy `ε • 1`
(`TauCeti.monodromyContinuous`). For `ε = 1` these are the continuous `d`-periodic maps, for
`ε = -1` the continuous `d`-antiperiodic maps. -/
@[expose] def twistedContinuous (d ε : ℝ) : Submodule ℝ (ℝ → X) :=
  monodromyContinuous X d (ε • 1)

variable (X) in
/-- The `C¹` maps `w : ℝ → X` twisted by `ε` along `d`, that is, with `w (t + d) = ε • w t`: the
`C¹` sections with monodromy `ε • 1` (`TauCeti.monodromyContDiff`). -/
@[expose] def twistedContDiff (d ε : ℝ) : Submodule ℝ (ℝ → X) :=
  monodromyContDiff X d (ε • 1)

variable {d ε : ℝ}

@[simp]
theorem mem_twistedContinuous {f : ℝ → X} :
    f ∈ twistedContinuous X d ε ↔ Continuous f ∧ ∀ t, f (t + d) = ε • f t := by
  simp [twistedContinuous]

@[simp]
theorem mem_twistedContDiff {w : ℝ → X} :
    w ∈ twistedContDiff X d ε ↔ ContDiff ℝ 1 w ∧ ∀ t, w (t + d) = ε • w t := by
  simp [twistedContDiff]

/-- The `C¹` twisted maps are continuous twisted maps. -/
theorem twistedContDiff_le_twistedContinuous : twistedContDiff X d ε ≤ twistedContinuous X d ε :=
  monodromyContDiff_le_monodromyContinuous

/-- The derivative of a `C¹` map twisted by `ε` along `d` is a continuous map twisted by `ε`
along `d`. -/
theorem deriv_mem_twistedContinuous (w : twistedContDiff X d ε) :
    deriv (w : ℝ → X) ∈ twistedContinuous X d ε :=
  deriv_mem_monodromyContinuous w

/-- Pointwise application of a bounded operator `J : X →L[ℝ] Y`, `f ↦ J ∘ f`, from the continuous
maps `ℝ → X` twisted by `ε` along `d` to the continuous maps `ℝ → Y` twisted by `ε` along `d`. -/
def twistedContinuousCompLeft {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (J : X →L[ℝ] Y) : twistedContinuous X d ε →ₗ[ℝ] twistedContinuous Y d ε where
  toFun f := ⟨fun t => J ((f : ℝ → X) t), mem_twistedContinuous.2
    ⟨J.continuous.comp (mem_twistedContinuous.1 f.property).1, fun t => by
      simp [(mem_twistedContinuous.1 f.property).2 t]⟩⟩
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

@[simp]
theorem twistedContinuousCompLeft_apply {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (J : X →L[ℝ] Y) (f : twistedContinuous X d ε) (t : ℝ) :
    (twistedContinuousCompLeft J f : ℝ → Y) t = J ((f : ℝ → X) t) :=
  (rfl)

/-- A map twisted by `1` along `d` is `d`-periodic. -/
theorem periodic_of_mem_twistedContinuous {f : ℝ → X} (hf : f ∈ twistedContinuous X d 1) :
    Function.Periodic f d := fun t => ((mem_twistedContinuous.1 hf).2 t).trans (one_smul ℝ _)

/-- A continuous loop on `AddCircle d`, regarded as a map on `ℝ`, is a continuous `d`-periodic map,
that is, a continuous map twisted by `1` along `d`. -/
theorem coe_continuousMap_mem_twistedContinuous (g : C(AddCircle d, X)) :
    (fun t : ℝ => g t) ∈ twistedContinuous X d 1 :=
  mem_twistedContinuous.2
    ⟨AddCircle.continuous_comp_coe g, fun t => by
      rw [one_smul]
      exact AddCircle.periodic_comp_coe g t⟩

variable (X d) in
/-- The continuous `d`-periodic maps `ℝ → X`, that is, the continuous maps twisted by `1` along
`d`, are the continuous loops on `AddCircle d`. -/
def twistedContinuousOneEquiv : twistedContinuous X d 1 ≃ₗ[ℝ] C(AddCircle d, X) where
  toFun f := ⟨(periodic_of_mem_twistedContinuous f.property).lift,
      continuous_coinduced_dom.2 (mem_twistedContinuous.1 f.property).1⟩
  map_add' f g := AddCircle.continuousMap_ext_coe fun t => by
    simp only [ContinuousMap.coe_mk, add_apply, Function.Periodic.lift_coe,
      Submodule.coe_add, Pi.add_apply]
  map_smul' c f := AddCircle.continuousMap_ext_coe fun t => by
    simp only [ContinuousMap.coe_mk, smul_apply, Function.Periodic.lift_coe,
      Submodule.coe_smul, Pi.smul_apply, RingHom.id_apply]
  invFun g := ⟨fun t => g t, coe_continuousMap_mem_twistedContinuous g⟩
  left_inv _ := rfl
  right_inv g := AddCircle.continuousMap_ext_coe fun t => by
    simp only [ContinuousMap.coe_mk, Function.Periodic.lift_coe]

@[simp]
theorem twistedContinuousOneEquiv_apply (f : twistedContinuous X d 1) (t : ℝ) :
    twistedContinuousOneEquiv X d f t = (f : ℝ → X) t :=
  (rfl)

@[simp]
theorem twistedContinuousOneEquiv_symm_apply (g : C(AddCircle d, X)) (t : ℝ) :
    ((twistedContinuousOneEquiv X d).symm g : ℝ → X) t = g t :=
  (rfl)

end Spaces

variable {M : ℝ → X →L[ℝ] X} {d ε : ℝ}

/-- A path of period `d` is compatible with the monodromy `ε • 1`: this is the hypothesis `hMQ` of
the monodromy API (`TauCeti.monodromyLinearOperator` and the results about it) for `Q = ε • 1`. -/
theorem apply_add_smul_one_apply (hper : Function.Periodic M d) (ε : ℝ) (t : ℝ) (x : X) :
    M (t + d) ((ε • 1 : X →L[ℝ] X) x) = (ε • 1 : X →L[ℝ] X) (M t x) := by
  simp [hper t]

section Operator

/-- The operator `L w = w' - M w` from the `C¹` maps twisted by `ε` along `d` to the continuous
maps twisted by `ε` along `d`, for a continuous path `M` of bounded operators of period `d`: the
operator `TauCeti.monodromyLinearOperator` for the monodromy `ε • 1`. -/
@[expose] def twistedLinearOperator (hM : Continuous M) (hper : Function.Periodic M d) (ε : ℝ) :
    twistedContDiff X d ε →ₗ[ℝ] twistedContinuous X d ε :=
  monodromyLinearOperator hM (apply_add_smul_one_apply hper ε)

@[simp]
theorem twistedLinearOperator_apply (hM : Continuous M) (hper : Function.Periodic M d)
    (w : twistedContDiff X d ε) (t : ℝ) :
    (twistedLinearOperator hM hper ε w : ℝ → X) t = deriv (w : ℝ → X) t - M t ((w : ℝ → X) t) :=
  monodromyLinearOperator_apply hM _ w t

/-- A `C¹` twisted map `w` solves `w' = M w + f` exactly when `L w = f`. -/
theorem twistedLinearOperator_eq_iff (hM : Continuous M) (hper : Function.Periodic M d)
    (w : twistedContDiff X d ε) (f : twistedContinuous X d ε) :
    twistedLinearOperator hM hper ε w = f ↔
      ∀ t, HasDerivAt (w : ℝ → X) (M t ((w : ℝ → X) t) + (f : ℝ → X) t) t :=
  monodromyLinearOperator_eq_iff hM _ w f

end Operator

variable [CompleteSpace X]

section Solutions

/-- A solution of `w' = M w + f`, with `M` periodic and `f` continuous and twisted by `ε` along
`d`, is twisted by `ε` exactly when `(ε - Ψ(d)) (w 0) = Ψ(d) (∫₀ᵈ Ψ(s)⁻¹ (f s) ds)`. -/
theorem forall_add_eq_smul_iff_smul_one_sub_apply_eq (hM : Continuous M)
    (hper : Function.Periodic M d) {f : ℝ → X} (hfc : Continuous f)
    (hf : ∀ t, f (t + d) = ε • f t) {w : ℝ → X} (hw : ∀ t, HasDerivAt w (M t (w t) + f t) t) :
    (∀ t, w (t + d) = ε • w t) ↔
      (ε • 1 - dysonSeriesLeft M d : X →L[ℝ] X) (w 0) =
        dysonSeriesLeft M d (∫ s in 0..d, dysonSeries (-M) s (f s)) := by
  simpa only [smul_apply, one_apply_eq_self] using forall_add_eq_apply_iff_sub_apply_eq hM
    (apply_add_smul_one_apply hper ε) hfc (f := f) (by simpa using hf) hw

/-- **An a priori estimate for twisted solutions.** Let `Ψ = dysonSeriesLeft M` be the propagator of
`w' = M w` and suppose that `ε - Ψ(d)` is invertible. Then there is a constant `C ≥ 0` such that
every solution of `w' = M w + f`, with `f` continuous and `w d = ε • w 0`, satisfies
`‖w t‖ ≤ C ∫₀ᵈ ‖f s‖ ds` for `t ∈ [0, d]`. Neither `M` nor `f` needs to be periodic. -/
theorem exists_forall_norm_le_mul_integral_norm (hM : Continuous M) (hd : 0 ≤ d)
    (hP : IsUnit (ε • 1 - dysonSeriesLeft M d)) :
    ∃ C, 0 ≤ C ∧ ∀ {f w : ℝ → X}, Continuous f → (∀ t, HasDerivAt w (M t (w t) + f t) t) →
      w d = ε • w 0 → ∀ t ∈ Icc 0 d, ‖w t‖ ≤ C * ∫ s in 0..d, ‖f s‖ := by
  set N := ‖(↑hP.unit⁻¹ : X →L[ℝ] X)‖
  obtain ⟨C, hC, h⟩ := exists_forall_norm_le_mul_integral_norm_of_norm_le hM hd
    (norm_nonneg (↑hP.unit⁻¹ : X →L[ℝ] X))
  refine ⟨C, hC, fun {f w} hf hw hwd => h hf hw ?_⟩
  -- Solving `(ε - Ψ(d)) (w 0) = w d - Ψ(d) (w 0)` for `w 0`.
  have heq : (↑hP.unit : X →L[ℝ] X) (w 0) = w d - dysonSeriesLeft M d (w 0) := by
    rw [hP.unit_spec, sub_apply, smul_apply, one_apply_eq_self, hwd]
  have hw0 : w 0 = (↑hP.unit⁻¹ : X →L[ℝ] X) (w d - dysonSeriesLeft M d (w 0)) := by
    rw [← heq, ← mul_apply_eq_comp, Units.inv_mul, one_apply_eq_self]
  calc ‖w 0‖ = ‖(↑hP.unit⁻¹ : X →L[ℝ] X) (w d - dysonSeriesLeft M d (w 0))‖ := congrArg _ hw0
    _ ≤ N * ‖w d - dysonSeriesLeft M d (w 0)‖ := ContinuousLinearMap.le_opNorm _ _

/-- **The `L²` estimate for twisted solutions.** If `ε - Ψ(d)` is invertible for the propagator
`Ψ = dysonSeriesLeft M` and `d ≥ 0`, there is a constant `C ≥ 0` such that every solution of
`w' = M w + f`, with `f` continuous and `w d = ε • w 0`, satisfies `∫₀ᵈ ‖w‖² ≤ C ∫₀ᵈ ‖f‖²`.
Neither `M` nor `f` needs to be periodic. In finite dimension this is a quantitative form of the
injectivity of `w ↦ w' - M w` given by `ker_monodromyLinearOperator_eq_bot_iff_det_ne_zero`. -/
theorem exists_forall_integral_norm_sq_le_mul_integral_norm_sq (hM : Continuous M) (hd : 0 ≤ d)
    (hP : IsUnit (ε • 1 - dysonSeriesLeft M d)) :
    ∃ C, 0 ≤ C ∧ ∀ ⦃w f : ℝ → X⦄, Continuous f → (∀ t, HasDerivAt w (M t (w t) + f t) t) →
      w d = ε • w 0 → ∫ t in 0..d, ‖w t‖ ^ 2 ≤ C * ∫ t in 0..d, ‖f t‖ ^ 2 := by
  obtain ⟨B, _, hle⟩ := exists_forall_norm_le_mul_integral_norm hM hd hP
  exact ⟨d ^ 2 * B ^ 2, by positivity, fun w f hf hw hwd ↦
    integral_norm_sq_le_of_forall_norm_le_mul hd
      (continuous_iff_continuousAt.2 fun t ↦ (hw t).continuousAt) hf (hle hf hw hwd)⟩

end Solutions

section Endpoint

/-- The endpoint map `E f = Ψ(d) (∫₀ᵈ Ψ(s)⁻¹ (f s) ds)` on continuous maps twisted by `ε`, where
`Ψ = dysonSeriesLeft M` and `Ψ(s)⁻¹ = dysonSeries (-M) s`: the value at time `d` of the solution
of `w' = M w + f` with `w 0 = 0` (`TauCeti.apply_eq_dysonSeriesLeft_apply_add`). -/
@[expose] def twistedEndpoint (hM : Continuous M) (d ε : ℝ) : twistedContinuous X d ε →ₗ[ℝ] X :=
  monodromyEndpoint hM d (ε • 1)

@[simp]
theorem twistedEndpoint_apply (hM : Continuous M) (f : twistedContinuous X d ε) :
    twistedEndpoint hM d ε f =
      dysonSeriesLeft M d (∫ s in 0..d, dysonSeries (-M) s ((f : ℝ → X) s)) :=
  monodromyEndpoint_apply hM f

/-- For `d > 0` and `ε ≠ 0` the endpoint map is surjective. -/
theorem twistedEndpoint_surjective (hM : Continuous M) (hd : 0 < d) (hε : ε ≠ 0) :
    Function.Surjective (twistedEndpoint (X := X) hM d ε) :=
  monodromyEndpoint_surjective hM hd (isUnit_iff_ne_zero.2 hε).smul_bijective

end Endpoint

section KernelCokernel

/-! The kernel, cokernel and determinant-line equivalences below are the monodromy ones for
`Q = ε • 1`, stated with the linear map `ε • 1 - Ψ(d)`. The monodromy statements have
`↑(ε • 1 : X →L[ℝ] X) - ↑Ψ(d)` instead; the two agree definitionally, since the coercion
`(X →L[ℝ] X) → (X →ₗ[ℝ] X)` commutes with scalar multiplication and sends `1` to `1` by `rfl`
(`ContinuousLinearMap.toLinearMap_smul`, `ContinuousLinearMap.toLinearMap_one`). The
definitions reuse the monodromy equivalences through this definitional equality, so their
`_apply` lemmas are the monodromy ones. -/

/-- **The kernel of `L` is the kernel of `ε - Ψ(d)`.** Evaluation at `0` is a linear equivalence
from the twisted solutions of `w' = M w` onto the vectors `x` with `Ψ(d) x = ε • x`; the inverse
sends `x` to `t ↦ Ψ t x`. -/
@[expose] def kerTwistedLinearOperatorEquiv (hM : Continuous M) (hper : Function.Periodic M d)
    (ε : ℝ) :
    LinearMap.ker (twistedLinearOperator hM hper ε) ≃ₗ[ℝ]
      LinearMap.ker (ε • 1 - (↑(dysonSeriesLeft M d) : X →ₗ[ℝ] X)) :=
  kerMonodromyLinearOperatorEquiv hM _

@[simp]
theorem kerTwistedLinearOperatorEquiv_apply (hM : Continuous M) (hper : Function.Periodic M d)
    (w : LinearMap.ker (twistedLinearOperator hM hper ε)) :
    (kerTwistedLinearOperatorEquiv hM hper ε w : X) = (w.val : ℝ → X) 0 :=
  kerMonodromyLinearOperatorEquiv_apply hM _ w

@[simp]
theorem kerTwistedLinearOperatorEquiv_symm_apply (hM : Continuous M)
    (hper : Function.Periodic M d)
    (x : LinearMap.ker (ε • 1 - (↑(dysonSeriesLeft M d) : X →ₗ[ℝ] X))) (t : ℝ) :
    (((kerTwistedLinearOperatorEquiv hM hper ε).symm x).val : ℝ → X) t = dysonSeriesLeft M t x :=
  kerMonodromyLinearOperatorEquiv_symm_apply hM (apply_add_smul_one_apply hper ε) x t

/-- **The cokernel of `L` is the cokernel of `ε - Ψ(d)`.** For `d > 0` and `ε ≠ 0` the endpoint
map induces a linear equivalence from the cokernel of `L = d/dt - M` on maps twisted by `ε` onto
the cokernel of `ε - Ψ(d)`. -/
@[expose] def quotientRangeTwistedLinearOperatorEquiv (hM : Continuous M)
    (hper : Function.Periodic M d) (hd : 0 < d) (hε : ε ≠ 0) :
    (twistedContinuous X d ε ⧸ LinearMap.range (twistedLinearOperator hM hper ε)) ≃ₗ[ℝ]
      X ⧸ LinearMap.range (ε • 1 - (↑(dysonSeriesLeft M d) : X →ₗ[ℝ] X)) :=
  quotientRangeMonodromyLinearOperatorEquiv hM _ hd (isUnit_iff_ne_zero.2 hε).smul_bijective

@[simp]
theorem quotientRangeTwistedLinearOperatorEquiv_mk (hM : Continuous M)
    (hper : Function.Periodic M d) (hd : 0 < d) (hε : ε ≠ 0) (f : twistedContinuous X d ε) :
    quotientRangeTwistedLinearOperatorEquiv hM hper hd hε (Submodule.Quotient.mk f) =
      Submodule.Quotient.mk (twistedEndpoint hM d ε f) :=
  quotientRangeMonodromyLinearOperatorEquiv_mk hM _ hd (isUnit_iff_ne_zero.2 hε).smul_bijective f

end KernelCokernel

section FiniteDimensional

variable [FiniteDimensional ℝ X]

/-- In finite dimension, the kernel of `L = d/dt - M` on maps twisted by `ε` is
finite-dimensional. -/
instance finiteDimensional_ker_twistedLinearOperator (hM : Continuous M)
    (hper : Function.Periodic M d) :
    FiniteDimensional ℝ (LinearMap.ker (twistedLinearOperator hM hper ε)) :=
  finiteDimensional_ker_monodromyLinearOperator hM _

omit [CompleteSpace X] in
/-- In finite dimension, the cokernel of `L = d/dt - M` on maps twisted by `ε` is
finite-dimensional. -/
instance finiteDimensional_quotient_range_twistedLinearOperator (hM : Continuous M)
    (hper : Function.Periodic M d) :
    FiniteDimensional ℝ
      (twistedContinuous X d ε ⧸ LinearMap.range (twistedLinearOperator hM hper ε)) :=
  finiteDimensional_quotient_range_monodromyLinearOperator hM _

omit [CompleteSpace X] in
/-- **Index zero.** In finite dimension, for `d > 0`, the kernel and the cokernel of
`L = d/dt - M` on maps twisted by `ε` have the same dimension. -/
theorem finrank_ker_twistedLinearOperator_eq_finrank_quotient_range (hM : Continuous M)
    (hper : Function.Periodic M d) (hd : 0 < d) :
    Module.finrank ℝ (LinearMap.ker (twistedLinearOperator hM hper ε)) =
      Module.finrank ℝ
        (twistedContinuous X d ε ⧸ LinearMap.range (twistedLinearOperator hM hper ε)) := by
  obtain rfl | hε := eq_or_ne ε 0
  · -- A map twisted by `0` vanishes.
    have : Subsingleton (twistedContinuous X d (0 : ℝ)) :=
      subsingleton_of_forall_eq 0 fun f ↦ Subtype.ext <| funext fun t ↦ by
        simpa using (mem_twistedContinuous.1 f.property).2 (t - d)
    have : Subsingleton (twistedContDiff X d (0 : ℝ)) :=
      subsingleton_of_forall_eq 0 fun w ↦ Subtype.ext <| funext fun t ↦ by
        simpa using (mem_twistedContDiff.1 w.property).2 (t - d)
    simp only [Module.finrank_zero_of_subsingleton]
  · exact finrank_ker_monodromyLinearOperator_eq_finrank_quotient_range hM _ hd
      (isUnit_iff_ne_zero.2 hε).smul_bijective

end FiniteDimensional

section DeterminantLine

/-- **The determinant line of `L` is that of `ε - Ψ(d)`.** For `d > 0` and `ε ≠ 0`, evaluation at
`0` on the kernel (`TauCeti.kerTwistedLinearOperatorEquiv`) and the endpoint map on the cokernel
(`TauCeti.quotientRangeTwistedLinearOperatorEquiv`) identify the determinant line
`det (ker L) ⊗ (det (coker L))^*` of `L = d/dt - M` on maps twisted by `ε` with the determinant
line of the operator `ε - Ψ(d)` on `X`. -/
@[expose] def detLineTwistedLinearOperatorEquiv (hM : Continuous M) (hper : Function.Periodic M d)
    (hd : 0 < d) (hε : ε ≠ 0) :
    (twistedLinearOperator hM hper ε).detLine ≃ₗ[ℝ]
      (ε • 1 - (↑(dysonSeriesLeft M d) : X →ₗ[ℝ] X)).detLine :=
  detLineMonodromyLinearOperatorEquiv hM _ hd (isUnit_iff_ne_zero.2 hε).smul_bijective

end DeterminantLine

section CoverPullback

/-- **The return map of a loop traversed `n` times.** For a continuous loop `S` on `AddCircle d`,
read with period `n d` through the `n`-sheeted covering (`AddCircle.coverPullback`), the propagator
over the period `n d` is the `n`-th power of the return map `Ψ(d)` of `S`. -/
theorem dysonSeriesLeft_coverPullback {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    [CompleteSpace B] (n : ℕ) (S : C(AddCircle d, B)) :
    dysonSeriesLeft (fun t : ℝ ↦ AddCircle.coverPullback n S t) (n * d) =
      dysonSeriesLeft (fun t : ℝ ↦ S t) d ^ n := by
  simp only [AddCircle.coverPullback_coe]
  exact dysonSeriesLeft_natCast_mul_of_periodic (AddCircle.continuous_comp_coe S)
    (AddCircle.periodic_comp_coe S) n

end CoverPullback

end TauCeti
