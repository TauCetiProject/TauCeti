/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.Complete
public import TauCeti.Geometry.Manifold.Flow.ReturnDerivative
public import TauCeti.Geometry.Manifold.VectorField.MappingTorus.Linearization

/-!
# Return derivatives of closed suspension orbits

Let `φ : M ≃ₘ⟮I, I⟯ M` be a diffeomorphism of a finite-dimensional boundaryless locally compact
Hausdorff smooth manifold, let `Y_φ = (ℝ × M) / ((t, x) ∼ (t + 1, φ⁻¹ x))` be its smooth mapping
torus and `T = ∂_t` its suspension vector field (`TauCeti.SmoothMappingTorus.timeVectorField`).
This file identifies the return maps of the closed orbits of `T` with the iterates of `φ`.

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

/-- The suspension vector field `T` is a `C¹` section of the tangent bundle. -/
private theorem contMDiff_one_timeVectorField :
    ContMDiff (𝓘(ℝ).prod I) (𝓘(ℝ).prod I).tangent 1 (fun y ↦
      (⟨y, timeVectorField φ y⟩ : TangentBundle (𝓘(ℝ).prod I) (SmoothMappingTorus φ))) :=
  (contMDiff_timeVectorField φ).of_le (by simp)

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

variable [I.Boundaryless]

/-- **The flow of the suspension vector field is the suspension flow**:
`flowOf T s y = [t + s, x]` for `y = [t, x]`. -/
@[simp high]
theorem flowOf_timeVectorField (s : ℝ) (y : SmoothMappingTorus φ) :
    flowOf (timeVectorField φ) s y = flow φ s y := by
  simpa using flowOf_eq_of_isMIntegralCurve (contMDiff_one_timeVectorField φ)
    (isMIntegralCurve_flow φ y) s

/-- At a periodic point `x` of `φ` of period `d`, the flow of the suspension vector field returns
`[t, x]` to itself at time `d`. -/
theorem flowOf_timeVectorField_mk_of_isPeriodicPt {d : ℕ} {x : M} (hx : IsPeriodicPt φ d x)
    (t : ℝ) : flowOf (timeVectorField φ) d (mk φ t x) = mk φ t x := by
  rw [flowOf_timeVectorField, flow_mk, mk_add_natCast, hx.eq]

/-! ### The normal return derivative -/

variable [FiniteDimensional ℝ E] {d : ℕ} {x : M} {t : ℝ} {g : SmoothMappingTorus φ → ℝ}

/-- The return derivative of the closed orbit through a periodic point `x` of period `d`, on the
fibre vector `d[t, ·]_x u`, is `d[t, ·]_x (dφ^d_x u)` up to a multiple of `T`: the return branch is
the time-`d` map followed by a correction along the flow. -/
private theorem exists_returnDerivative_timeVectorField_mfderiv_mk_eq
    (hx : IsPeriodicPt φ d x) (hg : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) 1 g (mk φ t x))
    (hgT : mvfderiv (𝓘(ℝ).prod I) g (mk φ t x) (timeVectorField φ (mk φ t x)) ≠ 0)
    (u : TangentSpace I x) :
    ∃ c : ℝ, returnDerivative (timeVectorField φ) g d (mk φ t x)
        (mfderiv I (𝓘(ℝ).prod I) (mk φ t) x u) =
      c • timeVectorField φ (mk φ t x) +
        mfderiv I (𝓘(ℝ).prod I) (mk φ t) x (mfderiv I I (⇑φ)^[d] x u) := by
  have hret := flowOf_timeVectorField_mk_of_isPeriodicPt φ hx t
  -- The time-`d` map of the flow of `T` is the time-`d` map of the suspension flow, which moves
  -- fibre vectors along the fibres and returns them by `dφ^d`.
  have hflow : flowOf (timeVectorField φ) d = flow φ d := funext (flowOf_timeVectorField φ d)
  have key : mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (flowOf (timeVectorField φ) d) (mk φ t x)
      (mfderiv I (𝓘(ℝ).prod I) (mk φ t) x u) =
        mfderiv I (𝓘(ℝ).prod I) (mk φ t) x (mfderiv I I (⇑φ)^[d] x u) := by
    rw [hflow, mfderiv_flow_mfderiv_mk, mfderiv_mk_add_natCast φ (by simp), hx.eq]
  have hT : timeVectorField φ (flowOf (timeVectorField φ) d (mk φ t x)) =
      timeVectorField φ (mk φ t x) := by
    rw [hret]
  refine ⟨mvfderiv (𝓘(ℝ).prod I) (flowHittingTime (timeVectorField φ) g d (mk φ t x)) (mk φ t x)
    (mfderiv I (𝓘(ℝ).prod I) (mk φ t) x u), ?_⟩
  rw [returnDerivative_apply, mfderiv_flowTransition_apply (contMDiff_one_timeVectorField φ)
    (mem_flowDomain_timeVectorField φ _ _) (by rwa [hret]) (by rwa [hret]), key, hT]
  -- The two sides differ only in the tangent space, at `flowOf T d [t, x]` or at `[t, x]`, in which
  -- the sum is formed; both are the model space.
  rfl

/-- **The return map of a closed suspension orbit is the monodromy.** Let `x` be a periodic point
of `φ` of period `d`, and let `g` be a `C¹` function near `p = [t, x]` with `dg_p(T) ≠ 0`, so that
its level through `p` is a local section transverse to the suspension vector field `T`. Then the
normal return derivative of this section at time `d` is conjugate to `dφ^d_x`, by an isomorphism
`e` from `T_x M` onto the tangent space `ker dg_p` of the section which sends `u` to the projection
of the fibre vector `d[t, ·]_x u` along `T`. -/
theorem exists_linearEquiv_normalReturnDerivative_timeVectorField
    (hx : IsPeriodicPt φ d x) (hg : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) 1 g (mk φ t x))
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
  set dg : TangentSpace (𝓘(ℝ).prod I) p →L[ℝ] ℝ := mvfderiv (𝓘(ℝ).prod I) g p
  set T := timeVectorField φ p
  set ι : TangentSpace I x →L[ℝ] TangentSpace (𝓘(ℝ).prod I) p := mfderiv I (𝓘(ℝ).prod I) (mk φ t) x
  -- Two vectors of `ker dg` which differ by a multiple of `T` are equal.
  have hdisjT : Disjoint (LinearMap.ker (dg : TangentSpace (𝓘(ℝ).prod I) p →ₗ[ℝ] ℝ)) (ℝ ∙ T) :=
    (isCompl_ker_mvfderiv_span_singleton hgT).disjoint
  have heq {a b : TangentSpace (𝓘(ℝ).prod I) p} (ha : dg a = 0) (hb : dg b = 0)
      (hab : a - b ∈ ℝ ∙ T) : a = b :=
    sub_eq_zero.1 (Submodule.disjoint_def.1 hdisjT _ (Submodule.sub_mem _ ha hb) hab)
  -- `e` sends `u` to the projection of `ι u` onto `ker dg` along `T`: both the fibre vectors and
  -- `ker dg` are complements of the line of `T`, so both are identified with the quotient by it.
  have h₁ : IsCompl (ℝ ∙ T) (LinearMap.range (ι : TangentSpace I x →ₗ[ℝ] _)) := by
    have h := isCompl_span_timeVectorField_ker_mfderiv_proj φ p
    rwa [← range_mfderiv_mk] at h
  have h₂ := (isCompl_ker_mvfderiv_span_singleton hgT).symm
  let e : TangentSpace I x ≃ₗ[ℝ] LinearMap.ker (dg : TangentSpace (𝓘(ℝ).prod I) p →ₗ[ℝ] ℝ) :=
    (LinearEquiv.ofInjective _ (injective_mfderiv_mk φ (n := ∞) (by simp) t x)).trans
      ((Submodule.quotientEquivOfIsCompl _ _ h₁).symm.trans
        (Submodule.quotientEquivOfIsCompl _ _ h₂))
  have hL (u : TangentSpace I x) : (e u : TangentSpace (𝓘(ℝ).prod I) p) - ι u ∈ ℝ ∙ T :=
    (Submodule.Quotient.eq _).1 (Submodule.mk_quotientEquivOfIsCompl_apply h₂ _)
  have hret := flowOf_timeVectorField_mk_of_isPeriodicPt φ hx t
  have hPT : returnDerivative (timeVectorField φ) g d p T = 0 := by
    rw [returnDerivative_apply]
    exact mfderiv_flowTransition_apply_eq_zero (contMDiff_one_timeVectorField φ)
      (mem_flowDomain_timeVectorField φ d p) (by rwa [hret]) (by rwa [hret])
  have hconj (u : TangentSpace I x) : normalReturnDerivative (timeVectorField φ) g d p h (e u) =
      e (mfderiv I I (⇑φ)^[d] x u) := by
    refine Subtype.ext ?_
    rw [coe_normalReturnDerivative_apply]
    refine heq (h (LinearMap.mem_range_self _ _)) (e _).property ?_
    -- The return derivative kills `T`, so on `e u` it is its value on `ι u`.
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 (hL u)
    have hP : returnDerivative (timeVectorField φ) g d p (e u) =
        returnDerivative (timeVectorField φ) g d p (ι u) := by
      rw [← sub_eq_zero, ← map_sub, ← hb, map_smul, hPT, smul_zero]
    obtain ⟨c, hc⟩ := exists_returnDerivative_timeVectorField_mfderiv_mk_eq φ hx hg hgT u
    rw [hP, hc]
    convert Submodule.sub_mem _ (Submodule.smul_mem _ c (Submodule.mem_span_singleton_self T))
      (hL (mfderiv I I (⇑φ)^[d] x u)) using 1
    abel
  exact ⟨e, hL, hconj⟩

/-- **The eigenvalues of the return map of a closed suspension orbit** are those of the
monodromy: for a periodic point `x` of `φ` of period `d` and a section through `[t, x]` transverse
to `T`, the normal return derivative at time `d` has the eigenvalue `μ` exactly when `dφ^d_x` does,
that is, when `dφ^d_x u = μ • u` for some nonzero `u`. -/
theorem hasEigenvalue_normalReturnDerivative_timeVectorField_iff
    (hx : IsPeriodicPt φ d x) (hg : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) 1 g (mk φ t x))
    (hgT : mvfderiv (𝓘(ℝ).prod I) g (mk φ t x) (timeVectorField φ (mk φ t x)) ≠ 0)
    {h : LinearMap.range (returnDerivative (timeVectorField φ) g d (mk φ t x)) ≤
      LinearMap.ker (mvfderiv (𝓘(ℝ).prod I) g (mk φ t x) :
        TangentSpace (𝓘(ℝ).prod I) (mk φ t x) →ₗ[ℝ] ℝ)} (μ : ℝ) :
    (normalReturnDerivative (timeVectorField φ) g d (mk φ t x) h).HasEigenvalue μ ↔
      ∃ u : TangentSpace I x, u ≠ 0 ∧ mfderiv I I (⇑φ)^[d] x u = μ • u := by
  obtain ⟨e, -, he⟩ := exists_linearEquiv_normalReturnDerivative_timeVectorField φ hx hg hgT
    (h := h)
  refine ⟨fun hμ ↦ ?_, fun ⟨u, hu0, hu⟩ ↦ Module.End.hasEigenvalue_of_hasEigenvector (x := e u)
    (Module.End.hasEigenvector_iff.2 ⟨Module.End.mem_eigenspace_iff.2 ?_, by simpa using hu0⟩)⟩
  · obtain ⟨w, hw⟩ := hμ.exists_hasEigenvector
    obtain ⟨hwμ, hw0⟩ := Module.End.hasEigenvector_iff.1 hw
    refine ⟨e.symm w, by simpa using hw0, e.injective ?_⟩
    rw [← he, LinearEquiv.apply_symm_apply, map_smul, LinearEquiv.apply_symm_apply]
    exact Module.End.mem_eigenspace_iff.1 hwμ
  · rw [he, hu, map_smul]

/-- **The eigenvalue-one test for a closed suspension orbit.** For a periodic point `x` of `φ` of
period `d` and a section through `[t, x]` transverse to `T`, the normal return derivative at time
`d` has no eigenvalue `1` exactly when `x` is a nondegenerate fixed point of `φ^d`. -/
theorem not_hasEigenvalue_one_normalReturnDerivative_timeVectorField_iff
    (hx : IsPeriodicPt φ d x) (hg : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) 1 g (mk φ t x))
    (hgT : mvfderiv (𝓘(ℝ).prod I) g (mk φ t x) (timeVectorField φ (mk φ t x)) ≠ 0)
    {h : LinearMap.range (returnDerivative (timeVectorField φ) g d (mk φ t x)) ≤
      LinearMap.ker (mvfderiv (𝓘(ℝ).prod I) g (mk φ t x) :
        TangentSpace (𝓘(ℝ).prod I) (mk φ t x) →ₗ[ℝ] ℝ)} :
    ¬ (normalReturnDerivative (timeVectorField φ) g d (mk φ t x) h).HasEigenvalue 1 ↔
      IsNondegenerateFixedPt I (⇑φ)^[d] x := by
  have hdiff : MDifferentiableAt I I (⇑φ)^[d] x := by
    rw [← Diffeomorph.coe_pow]
    exact (φ ^ d).mdifferentiable (by simp) x
  rw [hasEigenvalue_normalReturnDerivative_timeVectorField_iff φ hx hg hgT]
  refine ⟨fun H ↦ isNondegenerateFixedPt_iff.2
      ⟨hx, hdiff, fun u hu ↦ by_contra fun hu0 ↦ H ⟨u, hu0, by rwa [one_smul]⟩⟩,
    fun hnd ⟨u, hu0, hu⟩ ↦ hu0 ((isNondegenerateFixedPt_iff.1 hnd).2.2 u (by rwa [one_smul] at hu))⟩

end SmoothMappingTorus

end TauCeti
