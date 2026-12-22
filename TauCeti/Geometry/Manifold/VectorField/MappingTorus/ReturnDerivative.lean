/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.Complete
public import TauCeti.Geometry.Manifold.Flow.Return.Derivative
public import TauCeti.Geometry.Manifold.VectorField.MappingTorus.Linearization
import TauCeti.Geometry.Manifold.Flow.Monodromy
import TauCeti.Geometry.Manifold.IntegralCurve.Basic
import TauCeti.LinearAlgebra.Eigenspace.Transport

/-!
# Return derivatives of closed suspension orbits

Let `φ : M ≃ₘ⟮I, I⟯ M` be a diffeomorphism of a locally compact Hausdorff smooth
manifold. Let `Y_φ = (ℝ × M) / ((t, x) ∼ (t + 1, φ⁻¹ x))` be its smooth mapping
torus and `T = ∂_t` its suspension vector field (`TauCeti.SmoothMappingTorus.timeVectorField`).
This file identifies the normal return derivatives of the closed orbits of `T` with the
differentials of iterates of `φ`. The derivative comparisons assume that the model is boundaryless
and the model space is complete.

The maximal flow of `T` (`TauCeti.flowOf`) is the suspension flow `[t, x] ↦ [t + s, x]`
(`TauCeti.SmoothMappingTorus.flowOf_timeVectorField`), defined for all times
(`TauCeti.SmoothMappingTorus.isCompleteVectorField_timeVectorField`). If `x` is a periodic point
of `φ` of period `d`, the point `p = [t, x]` returns to itself at time `d`. For any function `g`
whose level through `p` is a local section transverse to `T`, the normal return derivative
`TauCeti.normalReturnDerivative T g d p` of that section is conjugate to the differential
`dφ^d_x` (`TauCeti.SmoothMappingTorus.exists_linearEquiv_normalReturnDerivative_timeVectorField`).
The conjugating isomorphism sends a tangent vector `u` of `M` at `x` to the projection of the fibre
vector `d[t, ·]_x u` onto the tangent space `ker dg_p` of the section along `T`. This is the
section-level form of the vertical block `dφ^d_x` of the linearized suspension flow
(`TauCeti.SmoothMappingTorus.mfderiv_flow_mfderiv_mk`).

Consequently the eigenvalues of the normal return derivative are those of `dφ^d_x`
(`TauCeti.SmoothMappingTorus.hasEigenvalue_normalReturnDerivative_timeVectorField_iff`), and the
closed orbit through `[t, x]` passes the eigenvalue-one test of closed-return genericity exactly
when `x` is a nondegenerate fixed point of `φ^d`
(`TauCeti.SmoothMappingTorus.not_hasEigenvalue_one_normalReturnDerivative_timeVectorField_iff`).
Since `x` is also periodic of period `d m`, the `m`-th iterate of the closed orbit has normal
return derivative conjugate to `dφ^{d m}_x = (dφ^d_x)^m`, so suspensions exhibit the iterate
phenomena of closed-return genericity; see
`TauCeti.Examples.Geometry.Manifold.Flow.MappingTorus` for the dilation `x ↦ 2 x` and the
reflection `x ↦ -x` of the line.

## Main results

* `TauCeti.SmoothMappingTorus.flowOf_timeVectorField`: the flow of `T` is the suspension flow.
* `TauCeti.SmoothMappingTorus.flowOf_neg_timeVectorField`: the flow of `-T` is the suspension flow
  run backwards.
* `TauCeti.SmoothMappingTorus.isCompleteVectorField_timeVectorField`: `T` is complete.
* `TauCeti.SmoothMappingTorus.exists_linearEquiv_normalReturnDerivative_timeVectorField`: the
  normal return derivative of the closed orbit through a periodic point `x` of period `d` is
  conjugate to `dφ^d_x`.
* `TauCeti.SmoothMappingTorus.hasEigenvalue_normalReturnDerivative_timeVectorField_iff`: its
  eigenvalues are those of `dφ^d_x`.
* `TauCeti.SmoothMappingTorus.not_hasEigenvalue_one_normalReturnDerivative_timeVectorField_iff`:
  it has no eigenvalue `1` exactly when `x` is a nondegenerate fixed point of `φ^d`.

## References

* G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, AMS Graduate Studies in
  Mathematics 140, 2012, §12.2 (the Poincaré map of a closed orbit and its derivative).
* J. Palis, W. de Melo, *Geometric Theory of Dynamical Systems*, Springer 1982, Chapter 3 (the
  suspension of a diffeomorphism and the Poincaré maps of its closed orbits).
-/

public section

noncomputable section

open Function Manifold Set
open scoped Manifold ContDiff

namespace TauCeti

namespace SmoothMappingTorus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [LocallyCompactSpace M]
  (φ : M ≃ₘ⟮I, I⟯ M)

/-! ### The flow of the suspension vector field -/

/-- The suspension vector field is complete: its orbits are those of the suspension flow, which
is defined for all times. -/
theorem isCompleteVectorField_timeVectorField : IsCompleteVectorField (timeVectorField φ) :=
  isCompleteVectorField_of_forall_exists_isMIntegralCurve fun y ↦
    ⟨fun s ↦ flow φ s y, by simp, isMIntegralCurve_flow φ y⟩

/-- Every pair of a time and a point lies in the domain of the flow of the suspension vector
field. -/
theorem mem_flowDomain_timeVectorField (s : ℝ) (y : SmoothMappingTorus φ) :
    (s, y) ∈ flowDomain (timeVectorField φ) :=
  (isCompleteVectorField_timeVectorField φ).mem_flowDomain s y

/-- **The flow of the suspension vector field is the suspension flow**:
`flowOf T s y = [t + s, x]` for `y = [t, x]`. -/
@[simp high]
theorem flowOf_timeVectorField (s : ℝ) (y : SmoothMappingTorus φ) :
    flowOf (timeVectorField φ) s y = flow φ s y := by
  simpa using flowOf_eq_of_isMIntegralCurve (fun _ ↦ (contMDiff_timeVectorField φ).contMDiffAt)
    (isMIntegralCurve_flow φ y) s

/-- **The flow of `-T` is the suspension flow run backwards**: `flowOf (-T) s [t, x] = [t - s, x]`.
-/
@[simp high]
theorem flowOf_neg_timeVectorField (s : ℝ) (y : SmoothMappingTorus φ) :
    flowOf (-timeVectorField φ) s y = flow φ (-s) y := by
  simpa using flowOf_eq_of_isMIntegralCurve
    (fun _ ↦ ((contMDiff_timeVectorField (n := 1) φ).neg_section).contMDiffAt)
    (isMIntegralCurve_flow φ y).comp_neg s

/-- At a periodic point `x` of `φ` of period `d`, the flow of the suspension vector field returns
`[t, x]` to itself at time `d`. -/
theorem flowOf_timeVectorField_mk_of_isPeriodicPt {d : ℕ} {x : M} (hx : IsPeriodicPt φ d x)
    (t : ℝ) : flowOf (timeVectorField φ) d (mk φ t x) = mk φ t x := by
  rw [flowOf_timeVectorField, flow_mk, mk_add_natCast, hx.eq]

/-! ### The normal return derivative -/

variable [I.Boundaryless] [CompleteSpace E] {d : ℕ} {x : M} {t : ℝ} {g : SmoothMappingTorus φ → ℝ}

/-- **The return map of a closed suspension orbit is the monodromy.** Let `x` be a periodic point
of `φ` of period `d`, and let `g` satisfy `dg_p(T) ≠ 0` at `p = [t, x]`. If the return derivative
takes values in `ker dg_p`, as for a transverse `C¹` section, the normal return derivative
at time `d` is conjugate to `dφ^d_x` by an isomorphism `e` from `T_x M` onto `ker dg_p`
which sends `u` to the projection
of the fibre vector `d[t, ·]_x u` along `T`. -/
theorem exists_linearEquiv_normalReturnDerivative_timeVectorField
    (hx : IsPeriodicPt φ d x)
    (hgT : mvfderiv (𝓘(ℝ).prod I) g (mk φ t x) (timeVectorField φ (mk φ t x)) ≠ 0)
    {h : LinearMap.range (returnDerivative (timeVectorField φ) g d (mk φ t x)) ≤
      LinearMap.ker (mvfderiv (𝓘(ℝ).prod I) g (mk φ t x) :
        TangentSpace (𝓘(ℝ).prod I) (mk φ t x) →ₗ[ℝ] ℝ)} :
    ∃ e : TangentSpace I x ≃ₗ[ℝ] LinearMap.ker (mvfderiv (𝓘(ℝ).prod I) g (mk φ t x) :
        TangentSpace (𝓘(ℝ).prod I) (mk φ t x) →ₗ[ℝ] ℝ),
      (∀ u, (e u : TangentSpace (𝓘(ℝ).prod I) (mk φ t x)) -
          mfderiv I (𝓘(ℝ).prod I) (mk φ t) x u ∈ ℝ ∙ timeVectorField φ (mk φ t x)) ∧
        ∀ u, normalReturnDerivative (timeVectorField φ) g d (mk φ t x) h (e u) =
          e (mfderiv I I (⇑φ)^[d] x u) := by
  set p := mk φ t x
  set T := timeVectorField φ p
  set ι : TangentSpace I x →L[ℝ] TangentSpace (𝓘(ℝ).prod I) p := mfderiv I (𝓘(ℝ).prod I) (mk φ t) x
  -- The fibre vectors form a complement `ξ` of the line of `T`, preserved by the time-`d` map,
  -- which acts on them as `dφ^d_x`; projecting `ker dg_p` onto `ξ` along `T` conjugates the normal
  -- return derivative to this restriction.
  have hξ : IsCompl (LinearMap.range (ι : TangentSpace I x →ₗ[ℝ] _)) (ℝ ∙ T) := by
    have h := isCompl_span_timeVectorField_ker_mfderiv_proj φ p
    rw [← range_mfderiv_mk] at h
    exact h.symm
  let ι' := LinearEquiv.ofInjective _ (injective_mfderiv_mk φ (n := ∞) (by simp) t x)
  -- Both tangent spaces of `M` at `x` and at `φ^d x` are the model space `E`.
  let D : Module.End ℝ (TangentSpace I x) := (mfderiv I I (⇑φ)^[d] x).toLinearMap
  have hflow : flowOf (timeVectorField φ) d = flow φ d := funext (flowOf_timeVectorField φ d)
  have hconj := equivOfIsCompl_conj_normalReturnDerivative (contMDiff_timeVectorField φ)
    (mem_flowDomain_timeVectorField φ d p) (flowOf_timeVectorField_mk_of_isPeriodicPt φ hx t)
    hgT (h := h) hξ (R := ι'.conj D) (by
      intro w
      obtain ⟨u, rfl⟩ := ι'.surjective w
      rw [hflow, LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply,
        LinearEquiv.ofInjective_apply, LinearEquiv.ofInjective_apply]
      exact (mfderiv_flow_natCast_mfderiv_mk_of_isPeriodicPt φ t hx u).symm)
  set P := Submodule.equivOfIsCompl _ _ _ (isCompl_ker_mvfderiv_span_singleton hgT) hξ
  refine ⟨ι'.trans P.symm, fun u ↦ ?_, fun u ↦ P.injective ?_⟩
  · have := Submodule.equivOfIsCompl_apply_sub_mem _ _ _ hξ
      (isCompl_ker_mvfderiv_span_singleton hgT) (ι' u)
    rw [LinearEquiv.ofInjective_apply, ContinuousLinearMap.coe_coe] at this
    rwa [LinearEquiv.trans_apply, Submodule.equivOfIsCompl_symm]
  · have := LinearMap.congr_fun hconj (ι' u)
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.conj_apply_apply,
      LinearEquiv.symm_apply_apply] at this
    exact this.trans (P.apply_symm_apply (ι' (D u))).symm

private theorem hasEigenvalue_normalReturnDerivative_iff_iterate
    (hx : IsPeriodicPt φ d x)
    (hgT : mvfderiv (𝓘(ℝ).prod I) g (mk φ t x) (timeVectorField φ (mk φ t x)) ≠ 0)
    {h : LinearMap.range (returnDerivative (timeVectorField φ) g d (mk φ t x)) ≤
      LinearMap.ker (mvfderiv (𝓘(ℝ).prod I) g (mk φ t x) :
        TangentSpace (𝓘(ℝ).prod I) (mk φ t x) →ₗ[ℝ] ℝ)} (μ : ℝ) :
    (normalReturnDerivative (timeVectorField φ) g d (mk φ t x) h).HasEigenvalue μ ↔
      Module.End.HasEigenvalue (mfderiv I I (⇑φ)^[d] x).toLinearMap μ := by
  obtain ⟨e, -, he⟩ := exists_linearEquiv_normalReturnDerivative_timeVectorField φ hx hgT
    (h := h)
  let D : Module.End ℝ (TangentSpace I x) := (mfderiv I I (⇑φ)^[d] x).toLinearMap
  exact (hasEigenvalue_iff_of_intertwine (e := e) (f := D) (fun u ↦ (he u).symm) μ).symm

/-- **The eigenvalues of the return map of a closed suspension orbit** are those of the
monodromy: for a periodic point `x` of `φ` of period `d` and a section through `[t, x]` transverse
to `T`, the normal return derivative at time `d` has the eigenvalue `μ` exactly when `dφ^d_x` does,
that is, when `dφ^d_x u = μ • u` for some nonzero `u`. -/
theorem hasEigenvalue_normalReturnDerivative_timeVectorField_iff
    (hx : IsPeriodicPt φ d x)
    (hgT : mvfderiv (𝓘(ℝ).prod I) g (mk φ t x) (timeVectorField φ (mk φ t x)) ≠ 0)
    {h : LinearMap.range (returnDerivative (timeVectorField φ) g d (mk φ t x)) ≤
      LinearMap.ker (mvfderiv (𝓘(ℝ).prod I) g (mk φ t x) :
        TangentSpace (𝓘(ℝ).prod I) (mk φ t x) →ₗ[ℝ] ℝ)} (μ : ℝ) :
    (normalReturnDerivative (timeVectorField φ) g d (mk φ t x) h).HasEigenvalue μ ↔
      ∃ u : TangentSpace I x, u ≠ 0 ∧ mfderiv I I (⇑φ)^[d] x u = μ • u := by
  let D : Module.End ℝ (TangentSpace I x) := (mfderiv I I (⇑φ)^[d] x).toLinearMap
  have hμ : D.HasEigenvalue μ ↔
      (normalReturnDerivative (timeVectorField φ) g d (mk φ t x) h).HasEigenvalue μ := by
    exact (hasEigenvalue_normalReturnDerivative_iff_iterate φ hx hgT μ).symm
  rw [← hμ, Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff]
  simp only [Module.End.mem_eigenspace_iff, and_comm]
  -- `D u` is `mfderiv I I (⇑φ)^[d] x u` (`ContinuousLinearMap.coe_coe`) only up to the defeq
  -- `TangentSpace I (φ^[d] x) = TangentSpace I x = E` used to type `D` as an endomorphism, so
  -- `simp` cannot rewrite it and the two sides agree by `rfl`.
  rfl

/-- **The eigenvalue-one test for a closed suspension orbit.** For a periodic point `x` of `φ` of
period `d` and a section through `[t, x]` transverse to `T`, the normal return derivative at time
`d` has no eigenvalue `1` exactly when `x` is a nondegenerate fixed point of `φ^d`. -/
theorem not_hasEigenvalue_one_normalReturnDerivative_timeVectorField_iff
    (hx : IsPeriodicPt φ d x)
    (hgT : mvfderiv (𝓘(ℝ).prod I) g (mk φ t x) (timeVectorField φ (mk φ t x)) ≠ 0)
    {h : LinearMap.range (returnDerivative (timeVectorField φ) g d (mk φ t x)) ≤
      LinearMap.ker (mvfderiv (𝓘(ℝ).prod I) g (mk φ t x) :
        TangentSpace (𝓘(ℝ).prod I) (mk φ t x) →ₗ[ℝ] ℝ)} :
    ¬ (normalReturnDerivative (timeVectorField φ) g d (mk φ t x) h).HasEigenvalue 1 ↔
      IsNondegenerateFixedPt I (⇑φ)^[d] x := by
  have hdiff : MDifferentiableAt I I (⇑φ)^[d] x :=
    (φ.contMDiff.iterate d x).mdifferentiableAt (by simp)
  rw [isNondegenerateFixedPt_iff_not_hasEigenvalue_one hx hdiff]
  exact not_congr (hasEigenvalue_normalReturnDerivative_iff_iterate φ hx hgT 1)

end SmoothMappingTorus

end TauCeti
