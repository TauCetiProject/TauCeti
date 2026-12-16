/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.Transition
public import TauCeti.LinearAlgebra.Eigenspace.Range
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Basic
import TauCeti.LinearAlgebra.Charpoly.Comp
import TauCeti.LinearAlgebra.Eigenspace.Transport

/-!
# Derivatives of return germs

Let `v` be a `C¹` vector field on a boundaryless Banach manifold, and let `p` return to itself
at time `T₀`. Only the characteristic polynomial results assume finite dimension.
For a function `g` that is `C¹` at `p` with `dg_p (v p) ≠ 0`, whose level through `p`
is a local section transverse to `v`, the return branch `P_p = TauCeti.flowTransition v g T₀ p`
flows every point near `p` back into that section. This file studies its derivative
`DP_p : T_p M → T_p M` at `p`, the linearized return map `TauCeti.returnDerivative v g T₀ p`.

A transition to a transverse section kills the field to first order
(`TauCeti.mfderiv_flowTransition_apply_eq_zero`),
since the transition is constant on the base trajectory for sufficiently small flow times
from the base point. The differential lands in the kernel of the derivative of the
function cutting out the target section (`TauCeti.mvfderiv_comp_mfderiv_flowTransition`). For a
return branch, `DP_p` is therefore zero on the line spanned by `v p` and maps `T_p M` into the
tangent space `ker dg_p` of the section (`TauCeti.range_returnDerivative_le_ker`). Its restriction
to `ker dg_p` is the normal return derivative `TauCeti.normalReturnDerivative`, the derivative of
the return map of the section. The generalized eigenvectors of `DP_p` for a nonzero eigenvalue lie
in `ker dg_p` (`TauCeti.genEigenspace_returnDerivative_le_ker`), so the nonzero eigenvalues of the
normal return derivative are those of `DP_p` (`TauCeti.hasEigenvalue_normalReturnDerivative_iff`).
The derivative of the time-`0` transition to a section through `p` is the projection of `T_p M`
onto `ker dg_p` along `v p` (`TauCeti.mfderiv_flowTransition_zero_apply`). It comes from the
derivative `w ↦ w + dτ_p(w) • v p` of `z ↦ flowOf v (τ z) z` for a time `τ` vanishing at `p`
(`TauCeti.hasMFDerivAt_flowOf_comp_of_eq_zero` in `TauCeti.Geometry.Manifold.Flow.Basic`). For a
general transition `h` at time `T`, differentiating `z ↦ flowOf v (τ z) z` with `τ` the hitting
time gives `Dh w = dτ_p w • v + DΦ_T w` for the time-`T` map `Φ_T` of the flow
(`TauCeti.mfderiv_flowTransition_apply`).
Here the velocity in the first term is evaluated at `Φ_T p`. When `T = 0` and `dg_p (v p) = 0`,
the chosen time is constant zero and the transition is the identity.

Derivatives of transitions compose as the transitions do (`TauCeti.mfderiv_flowTransition_comp`).
If the flow carries `p` to `q` at time `T`, the transition `h` from the section through `p` to a
section through `q` therefore intertwines the linearized return maps,
`Dh ∘ DP_p = DP_q ∘ Dh` (`TauCeti.returnDerivative_comp_mfderiv_flowTransition`). The derivative
`Dh` is not invertible, as it kills `v p`, so this does not by itself conjugate `DP_p` to `DP_q`.
Splitting the return at times `T₀ + T` and `-T` writes the two derivatives as composites
in opposite orders. In finite dimension they have the same characteristic polynomial
(`TauCeti.charpoly_returnDerivative_eq`) by `LinearMap.charpoly_comp_comm`. This is the linear
counterpart of the ambient factorization `TauCeti.flowTransition_eventuallyEq_comp`.
Since the `k`-fold iterate for `k ≠ 0` agrees with the return germ at time
`k * T₀`, the linearized return map at time `k * T₀` is the `k`-th power of the one at time `T₀`
(`TauCeti.returnDerivative_natCast_mul`), so the same holds for every power
(`TauCeti.charpoly_returnDerivative_pow_eq`). Likewise the normal derivative of the time-`0`
transition is the identity (`TauCeti.normalReturnDerivative_zero`), and that of the return branch
at time `k * T₀` is the `k`-th power of the normal return derivative
(`TauCeti.normalReturnDerivative_natCast_mul`).

On the tangent space of the source section the derivative of the reverse transition is a left
inverse of `Dh` (`TauCeti.mfderiv_flowTransition_neg_apply_mfderiv_flowTransition`). So `Dh`
restricts to an isomorphism between the tangent spaces `ker dg_p` and `ker dg'_q` of the sections,
which conjugates the normal return derivatives
(`TauCeti.exists_linearEquiv_comp_normalReturnDerivative`). Hence the characteristic polynomial
and the eigenvalues of the normal return derivative, in particular its eigenvalue-one test, do not
depend on the section or the base point (`TauCeti.charpoly_normalReturnDerivative_eq`,
`TauCeti.hasEigenvalue_normalReturnDerivative_iff_of_flowOf`). As the generalized eigenvectors of
`DP_p` for nonzero eigenvalues lie in `ker dg_p`, `Dh` also restricts to an isomorphism between
the generalized eigenspaces of `DP_p` and `DP_q` for every nonzero eigenvalue and every exponent
(`TauCeti.exists_linearEquiv_genEigenspace_returnDerivative`). At zero every positive exponent
gives the velocity line (`TauCeti.genEigenspace_returnDerivative_zero_eq_span`). Thus the
finrank is independent of the section and the base point for all scalars and exponents
(`TauCeti.finrank_genEigenspace_returnDerivative_eq`). The eigenvalue comparisons, including
`TauCeti.hasEigenvalue_returnDerivative_iff` for the full derivative, apply in infinite
dimension as well. They only use the endpoint of the transport. If the specified time is outside
the flow domain, the endpoint is the starting point and time zero suffices
(`TauCeti.exists_mem_flowDomain_of_flowOf_eq`).

The linearized and normal return maps depend only on the field near the orbit: if `w` agrees
with `v` on an open set containing the trajectory of `p` up to time `T₀`, they are the same for
`v` and `w` (`TauCeti.returnDerivative_eq_of_eqOn`, `TauCeti.normalReturnDerivative_eq_of_eqOn`),
so the orbit is nondegenerate for `w` exactly when it is for `v`.

As in `TauCeti.Geometry.Manifold.Flow.Transition`, `T₀` need not be the least period, and the
return branch need not be the first return to the section.

## Main definitions

* `TauCeti.returnDerivative v g T₀ p`: the linearized return map, the derivative at `p` of the
  return branch at time `T₀` of the section `{g = g p}`.
* `TauCeti.normalReturnDerivative v g T₀ p h`: the normal return derivative, the restriction of
  the linearized return map to the tangent space `ker dg_p` of the section.

## Main results

* `TauCeti.mfderiv_flowTransition_apply_eq_zero`: the derivative of a transition to a transverse
  section kills the field.
* `TauCeti.mvfderiv_comp_mfderiv_flowTransition`: the derivative of a transition lands in the
  tangent space of the target section; `TauCeti.range_returnDerivative_le_ker` is the same for the
  linearized return map.
* `TauCeti.mfderiv_flowTransition_apply`: the derivative of a transition in terms of the hitting
  time and the flow.
* `TauCeti.ker_mfderiv_flowTransition_le_span`: for any target level the derivative can kill
  only multiples of the field. Thus `TauCeti.mfderiv_flowTransition_injOn` needs only a
  nonvanishing directional derivative of the source level.
* `TauCeti.mfderiv_flowTransition_comp`: derivatives of transitions compose.
* `TauCeti.mfderiv_flowTransition_zero_apply` gives the projection onto the tangent space of a
  transverse section along the field, and the identity when the denominator vanishes.
* `TauCeti.mfderiv_flowTransition_neg_apply_mfderiv_flowTransition`: on the tangent space of the
  source section, the derivative of the reverse transition is a left inverse.
* `TauCeti.hasEigenvalue_normalReturnDerivative_iff`: the normal return derivative and the
  linearized return map have the same nonzero eigenvalues.
* `TauCeti.mvfderiv_eq_zero_or_transverse_of_range_returnDerivative_le_ker`: the range condition
  forces transversality at a closed return unless the level differential is zero.
* `TauCeti.returnDerivative_comp_mfderiv_flowTransition`: transitions intertwine the linearized
  return maps.
* `TauCeti.charpoly_returnDerivative_eq`: the characteristic polynomial of the linearized return
  map is independent of the section and the base point.
* `TauCeti.hasEigenvalue_returnDerivative_iff`: so are its eigenvalues.
* `TauCeti.charpoly_returnDerivative_pow_eq`: the same for every power.
* `TauCeti.exists_linearEquiv_comp_normalReturnDerivative`: transitions conjugate the normal
  return derivatives.
* `TauCeti.charpoly_normalReturnDerivative_eq`: the characteristic polynomial of the normal return
  derivative is independent of the section and the base point.
* `TauCeti.exists_linearEquiv_genEigenspace_returnDerivative`,
  `TauCeti.finrank_genEigenspace_returnDerivative_eq`: transitions identify generalized eigenspaces
  for nonzero scalars, and finranks agree for all scalars, including zero.
  `TauCeti.exists_linearEquiv_eigenspace_returnDerivative` and
  `TauCeti.finrank_eigenspace_returnDerivative_eq` are the same for eigenspaces.
* `TauCeti.hasEigenvalue_normalReturnDerivative_iff_of_flowOf`: the eigenvalues of the normal
  return derivative, and so its eigenvalue-one test, do not depend on the section or the base
  point.
* `TauCeti.returnDerivative_natCast_mul`: the linearized return map of an iterate.
* `TauCeti.normalReturnDerivative_zero`, `TauCeti.normalReturnDerivative_natCast_mul`: the normal
  return derivative of the time-`0` transition and of an iterate.
* `TauCeti.charpoly_normalReturnDerivative_pow_eq`: the characteristic polynomial of every power of
  the normal return derivative is independent of the section and the base point.
* `TauCeti.returnDerivative_eq_of_eqOn`, `TauCeti.normalReturnDerivative_eq_of_eqOn`: the
  linearized and normal return maps depend only on the field near the orbit.

## References

* G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, AMS Graduate Studies in
  Mathematics 140, 2012, §12.2 (the Poincaré map and its derivative; Theorem 12.4).
* J. Palis, W. de Melo, *Geometric Theory of Dynamical Systems*, Springer 1982, Chapter 3, §1
  (the Poincaré maps of a closed orbit at different sections are conjugate).
-/

public section

noncomputable section

open Function Manifold Set Filter
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I 1 M] [BoundarylessManifold I M]
  {v : (x : M) → TangentSpace I x} {g g' : M → ℝ} {T T' T₀ : ℝ} {p q r : M}

variable (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)))

section Banach

variable [CompleteSpace E]

/-- The derivative at `p` of the return branch `flowTransition v g T₀ p` at time `T₀` of the
section `{g = g p}`, as an endomorphism of `T_pM`: the linearized return map. When `p` returns to
itself at time `T₀` and the section is transverse to `v`, it takes values in the tangent space
`ker dg_p` of the section (`TauCeti.range_returnDerivative_le_ker`), and its nonzero eigenvalues
are those of its restriction `TauCeti.normalReturnDerivative` to that tangent space
(`TauCeti.hasEigenvalue_normalReturnDerivative_iff`). -/
def returnDerivative (v : (x : M) → TangentSpace I x) (g : M → ℝ) (T₀ : ℝ) (p : M) :
    Module.End ℝ (TangentSpace I p) :=
  -- All tangent spaces of `M` are the model space `E`, so the derivative, which lands in the
  -- tangent space at `flowTransition v g T₀ p p`, is read as an endomorphism of `T_pM`.
  (show TangentSpace I p →L[ℝ] TangentSpace I p from
    mfderiv I I (flowTransition v g T₀ p) p).toLinearMap

/-- The linearized return map is the differential of the transition, read as an
endomorphism using the common model space of the source and target tangent spaces. -/
theorem returnDerivative_def :
    returnDerivative v g T₀ p = (show TangentSpace I p →L[ℝ] TangentSpace I p from
      mfderiv I I (flowTransition v g T₀ p) p).toLinearMap :=
  (rfl)

@[simp]
theorem returnDerivative_apply (w : TangentSpace I p) :
    returnDerivative v g T₀ p w = mfderiv I I (flowTransition v g T₀ p) p w :=
  (rfl)

/-- The normal return derivative: the restriction of the linearized return map
`TauCeti.returnDerivative v g T₀ p` to the tangent space `ker dg_p` of the section `{g = g p}`,
given that the linearized return map takes values there. When `p` returns to itself at time `T₀`
and the section is transverse to `v`, this holds by `TauCeti.range_returnDerivative_le_ker`. -/
def normalReturnDerivative (v : (x : M) → TangentSpace I x) (g : M → ℝ) (T₀ : ℝ) (p : M)
    (h : LinearMap.range (returnDerivative v g T₀ p) ≤
      LinearMap.ker (mvfderiv I g p : TangentSpace I p →ₗ[ℝ] ℝ)) :
    Module.End ℝ (LinearMap.ker (mvfderiv I g p : TangentSpace I p →ₗ[ℝ] ℝ)) :=
  (returnDerivative v g T₀ p).restrict fun w _ ↦ h (LinearMap.mem_range_self _ w)

@[simp]
theorem coe_normalReturnDerivative_apply
    {h : LinearMap.range (returnDerivative v g T₀ p) ≤
      LinearMap.ker (mvfderiv I g p : TangentSpace I p →ₗ[ℝ] ℝ)}
    (w : LinearMap.ker (mvfderiv I g p : TangentSpace I p →ₗ[ℝ] ℝ)) :
    (normalReturnDerivative v g T₀ p h w : TangentSpace I p) = returnDerivative v g T₀ p w :=
  (rfl)

/-- The normal return derivative is the restriction of the linearized return map to `ker dg_p`. -/
theorem normalReturnDerivative_def
    {h : LinearMap.range (returnDerivative v g T₀ p) ≤
      LinearMap.ker (mvfderiv I g p : TangentSpace I p →ₗ[ℝ] ℝ)} :
    normalReturnDerivative v g T₀ p h =
      (returnDerivative v g T₀ p).restrict fun w _ ↦ h (LinearMap.mem_range_self _ w) :=
  (rfl)

/-- **The normal return derivative has the nonzero eigenvalues of the linearized return map.** -/
theorem hasEigenvalue_normalReturnDerivative_iff
    {h : LinearMap.range (returnDerivative v g T₀ p) ≤
      LinearMap.ker (mvfderiv I g p : TangentSpace I p →ₗ[ℝ] ℝ)} {μ : ℝ} (hμ : μ ≠ 0) :
    (normalReturnDerivative v g T₀ p h).HasEigenvalue μ ↔
      (returnDerivative v g T₀ p).HasEigenvalue μ :=
  Module.End.hasEigenvalue_restrict_iff_of_range_le h hμ

include hv

section Transition

variable (hT : (T, p) ∈ flowDomain v) (hg : ContMDiffAt I 𝓘(ℝ) 1 g (flowOf v T p))
  (hgv : mvfderiv I g (flowOf v T p) (v (flowOf v T p)) ≠ 0)
include hT hg hgv

/-- **The derivative of a transition kills the field.** The transition to a section through
`flowOf v T p` is constant along the trajectory through `p` for small times from `p`, so its
derivative at `p` vanishes on
the field `v p`. -/
theorem mfderiv_flowTransition_apply_eq_zero :
    mfderiv I I (flowTransition v g T p) p (v p) = 0 := by
  have hconst : flowTransition v g T p ∘ (fun s ↦ flowOf v s p) =ᶠ[𝓝 0]
      fun _ ↦ flowOf v T p :=
    eventually_flowTransition_flowOf hv hT hg hgv
  -- The velocity of the trajectory at time `0` is `v p`.
  have hvel : mfderiv 𝓘(ℝ) I (fun s ↦ flowOf v s p) 0 (1 : ℝ) = v p :=
    (mfderiv_flowOf_trajectory_zero_apply hv p 1).trans (one_smul ℝ (v p))
  have hzero : mfderiv 𝓘(ℝ) I (flowTransition v g T p ∘ fun s ↦ flowOf v s p) 0 (1 : ℝ) = 0 := by
    rw [hconst.mfderiv_eq, mfderiv_const, ContinuousLinearMap.comp_zero]
    exact zero_apply _
  rw [← hvel]
  exact (mfderiv_comp_apply_of_eq (0 : ℝ) (mdifferentiableAt_flowTransition (g := g) hv hT)
    (mdifferentiableAt_flowOf hv (mem_flowDomain_zero (hv p))) (flowOf_zero v p) (1 : ℝ)).symm.trans
    hzero

/-- **The derivative of a transition lands in the tangent space of the section.** The transition
carries a neighbourhood of `p` into the level of `g` through `flowOf v T p`, so the derivative of
`g` vanishes on the range of the derivative of the transition. -/
theorem mvfderiv_comp_mfderiv_flowTransition :
    mvfderiv I g (flowOf v T p) ∘L mfderiv I I (flowTransition v g T p) p = 0 := by
  have hconst : g ∘ flowTransition v g T p =ᶠ[𝓝 p] fun _ ↦ g (flowOf v T p) := by
    filter_upwards [eventually_flowHittingTime hv hT hg hgv] with z hz
    rw [comp_apply, flowTransition_apply]
    exact hz.2
  ext w
  have hzero : mvfderiv I (g ∘ flowTransition v g T p) p w = 0 := by
    simp [mvfderiv, hconst.mfderiv_eq]
  exact (mvfderiv_comp_apply_of_eq p (hg.mdifferentiableAt one_ne_zero)
    (mdifferentiableAt_flowTransition (g := g) hv hT) (flowTransition_self ..) w).symm.trans hzero

end Transition

/-- **The derivative of a transition.** For any level function, including the constant-time
case, the transition `z ↦ flowOf v (τ z) z` has derivative
`w ↦ dτ_p w • v (flowOf v T p) + DΦ_T w` at `p`, where `Φ_T = flowOf v T`. -/
theorem mfderiv_flowTransition_apply (hT : (T, p) ∈ flowDomain v) (w : TangentSpace I p) :
    mfderiv I I (flowTransition v g T p) p w =
      mvfderiv I (flowHittingTime v g T p) p w • v (flowOf v T p) +
        mfderiv I I (flowOf v T) p w := by
  have h := mfderiv_flowOf_comp_prodMk_apply hv
    (mdifferentiableAt_flowHittingTime (v := v) (g := g) (T := T) (p := p))
    mdifferentiableAt_id (by simpa using hT) w
  rw [mfderiv_id, ContinuousLinearMap.id_apply, id_eq, flowHittingTime_self] at h
  rw [flowTransition_def]
  exact h

/-- The derivative of a transition to a section through `q` takes values in the tangent space
`ker dg_q` of the section. This is `TauCeti.mvfderiv_comp_mfderiv_flowTransition` with the target
point `q = flowOf v T p` given as a separate variable. -/
theorem mvfderiv_mfderiv_flowTransition_apply_eq_zero (hT : (T, p) ∈ flowDomain v)
    (hq : flowOf v T p = q) (hg : ContMDiffAt I 𝓘(ℝ) 1 g q) (hgv : mvfderiv I g q (v q) ≠ 0)
    (w : TangentSpace I p) : mvfderiv I g q (mfderiv I I (flowTransition v g T p) p w) = 0 := by
  subst hq
  exact DFunLike.congr_fun (mvfderiv_comp_mfderiv_flowTransition hv hT hg hgv) w

/-- **Derivatives of transitions compose.** If the flow carries `p` to `q` at time `T` and `q` to
`r` at time `T'`, then the derivative at `p` of the transition for any level at `q`, followed
by the derivative at `q` of the transition to a section through `r`, is the derivative at `p` of
the transition to the section through `r` at time `T + T'`. -/
theorem mfderiv_flowTransition_comp (hT : (T, p) ∈ flowDomain v) (hq : flowOf v T p = q)
    (hT' : (T', q) ∈ flowDomain v) (hr : flowOf v T' q = r) (hg' : ContMDiffAt I 𝓘(ℝ) 1 g' r)
    (hg'v : mvfderiv I g' r (v r) ≠ 0) :
    mfderiv I I (flowTransition v g' T' q) q ∘L mfderiv I I (flowTransition v g T p) p =
      mfderiv I I (flowTransition v g' (T + T') p) p := by
  have hh := mdifferentiableAt_flowTransition (g := g) hv hT
  have hh' := mdifferentiableAt_flowTransition (g := g') hv hT'
  ext w
  have hcomp := flowTransition_comp_eventuallyEq (g := g) hv hT hq hT' hr hg' hg'v
  exact (mfderiv_comp_apply_of_eq p hh' hh (by rw [flowTransition_self, hq]) w).symm.trans
    (DFunLike.congr_fun hcomp.mfderiv_eq w)

/-- **Derivative of the time-zero transition.** For `C¹` data and `dg_p (v p) ≠ 0`, this is
the projection onto `ker dg_p` along `v p`. If the denominator vanishes, the time is constant
zero, the derivative is the identity and the formula holds by division by zero. -/
theorem mfderiv_flowTransition_zero_apply (hg : ContMDiffAt I 𝓘(ℝ) 1 g p)
    (w : TangentSpace I p) :
    mfderiv I I (flowTransition v g 0 p) p w =
      w - (mvfderiv I g p w / mvfderiv I g p (v p)) • v p := by
  by_cases hgv : mvfderiv I g p (v p) = 0
  · have hid := (flowTransition_zero_eq_id_or_transverse (v := v) (g := g) (p := p)).resolve_right
      fun h ↦ h.2.2 hgv
    rw [hid, mfderiv_id, ContinuousLinearMap.id_apply, hgv, div_zero, zero_smul, sub_zero]
  have h0 := mem_flowDomain_zero (hv p)
  have hπ := mfderiv_flowTransition_apply (g := g) hv h0 w
  rw [show flowOf v 0 = id from funext (flowOf_zero v), mfderiv_id,
    ContinuousLinearMap.id_apply, id_eq, add_comm] at hπ
  have hker := mvfderiv_mfderiv_flowTransition_apply_eq_zero hv h0 (flowOf_zero v p) hg hgv w
  rw [hπ, map_add, map_smul, smul_eq_mul] at hker
  have hτw : mvfderiv I (flowHittingTime v g 0 p) p w =
      -(mvfderiv I g p w / mvfderiv I g p (v p)) := by
    field_simp
    linear_combination hker
  rw [hπ, hτw, neg_smul, ← sub_eq_add_neg]

omit hv in
/-- The time-zero transition has identity derivative on the kernel of the level differential.
This includes the constant-time case. -/
theorem mfderiv_flowTransition_zero_apply_of_mvfderiv_eq_zero {w : TangentSpace I p}
    (hw : mvfderiv I g p w = 0) :
    mfderiv I I (flowTransition v g 0 p) p w = w := by
  rcases flowTransition_zero_eq_id_or_transverse (v := v) (g := g) (p := p) with
    h | ⟨hv, hg, _⟩
  · rw [h, mfderiv_id, ContinuousLinearMap.id_apply]
  · rw [mfderiv_flowTransition_zero_apply hv hg, hw, zero_div, zero_smul, sub_zero]

section Inverse

variable (hT : (T, p) ∈ flowDomain v) (hq : flowOf v T p = q) (hg : ContMDiffAt I 𝓘(ℝ) 1 g p)
  (hgv : mvfderiv I g p (v p) ≠ 0)
include hT hq hg hgv

/-- The left-inverse property of the reverse transition, with the reverse time `S = -T` given as
a separate variable. -/
private theorem mfderiv_flowTransition_apply_mfderiv_flowTransition_of_add_eq_zero {S : ℝ}
    (hS : T + S = 0) {w : TangentSpace I p} (hw : mvfderiv I g p w = 0) :
    mfderiv I I (flowTransition v g S q) q (mfderiv I I (flowTransition v g' T p) p w) = w := by
  obtain rfl : S = -T := by linarith
  have hneg : (-T, q) ∈ flowDomain v := hq ▸ neg_mem_flowDomain_flowOf hv hT
  have hback : flowOf v (-T) q = p := hq ▸ flowOf_neg_flowOf hv hT
  have hcomp := DFunLike.congr_fun
    (mfderiv_flowTransition_comp (g := g') hv hT hq hneg hback hg hgv) w
  rw [add_neg_cancel] at hcomp
  exact hcomp.trans (mfderiv_flowTransition_zero_apply_of_mvfderiv_eq_zero hw)

/-- **The derivative of the reverse transition is a left inverse on the section.** If the flow
carries `p` to `q` at time `T`, the derivative at `p` of the transition for an arbitrary level
at `q`, followed by the derivative at `q` of the reverse transition at time `-T` back to the section
`{g = g p}`, is the identity on the tangent space `ker dg_p` of that section. -/
theorem mfderiv_flowTransition_neg_apply_mfderiv_flowTransition {w : TangentSpace I p}
    (hw : mvfderiv I g p w = 0) :
    mfderiv I I (flowTransition v g (-T) q) q (mfderiv I I (flowTransition v g' T p) p w) = w :=
  mfderiv_flowTransition_apply_mfderiv_flowTransition_of_add_eq_zero hv hT hq hg hgv
    (add_neg_cancel T) hw

end Inverse

/-- The kernel of a transition derivative is contained in the velocity line, for an
arbitrary target level. The fixed-time flow has injective differential and carries the
initial velocity to the final one. -/
theorem ker_mfderiv_flowTransition_le_span (hT : (T, p) ∈ flowDomain v) :
    LinearMap.ker (mfderiv I I (flowTransition v g T p) p).toLinearMap ≤ ℝ ∙ v p := by
  intro w hw
  have h := (mfderiv_flowTransition_apply (g := g) hv hT w).symm.trans (LinearMap.mem_ker.mp hw)
  refine Submodule.mem_span_singleton.2 ⟨-mvfderiv I (flowHittingTime v g T p) p w,
    (bijective_mfderiv_flowOf hv hT).1 ?_⟩
  rw [map_smul, mfderiv_flowOf_apply_self hv hT, neg_smul]
  exact (eq_neg_of_add_eq_zero_right h).symm

/-- **The derivative of a transition is injective on the kernel of a transverse differential.**
Only the nonvanishing of `dg_p(v p)` matters for the source level function. The target
level function is arbitrary. -/
theorem mfderiv_flowTransition_injOn (hT : (T, p) ∈ flowDomain v)
    (hgv : mvfderiv I g p (v p) ≠ 0) :
    InjOn (mfderiv I I (flowTransition v g' T p) p) {w | mvfderiv I g p w = 0} :=
  LinearMap.disjoint_ker_iff_injOn.mp
    ((isCompl_ker_mvfderiv_span_singleton hgv).disjoint.mono_right
      (ker_mfderiv_flowTransition_le_span (g := g') hv hT))

/-- If `p` returns to itself at time `T₀`, the linearized return map of a transverse section
through `p` takes values in the tangent space `ker dg_p` of the section. -/
theorem range_returnDerivative_le_ker (hP : (T₀, p) ∈ flowDomain v) (hp : flowOf v T₀ p = p)
    (hg : ContMDiffAt I 𝓘(ℝ) 1 g p) (hgv : mvfderiv I g p (v p) ≠ 0) :
    LinearMap.range (returnDerivative v g T₀ p) ≤
      LinearMap.ker (mvfderiv I g p : TangentSpace I p →ₗ[ℝ] ℝ) :=
  fun _ ⟨w, hw⟩ ↦ hw ▸ mvfderiv_mfderiv_flowTransition_apply_eq_zero hv hP hp hg hgv w

/-- The generalized eigenvectors of the linearized return map for a nonzero eigenvalue lie in the
tangent space `ker dg_p` of the section. -/
theorem genEigenspace_returnDerivative_le_ker (hP : (T₀, p) ∈ flowDomain v)
    (hp : flowOf v T₀ p = p) (hg : ContMDiffAt I 𝓘(ℝ) 1 g p) (hgv : mvfderiv I g p (v p) ≠ 0)
    {μ : ℝ} (hμ : μ ≠ 0) (k : ℕ∞) :
    (returnDerivative v g T₀ p).genEigenspace μ k ≤
      LinearMap.ker (mvfderiv I g p : TangentSpace I p →ₗ[ℝ] ℝ) :=
  Module.End.genEigenspace_le_of_range_le (range_returnDerivative_le_ker hv hP hp hg hgv)
    hμ.isUnit k

/-- The eigenvectors of the linearized return map for a nonzero eigenvalue lie in the tangent space
`ker dg_p` of the section. -/
theorem eigenspace_returnDerivative_le_ker (hP : (T₀, p) ∈ flowDomain v) (hp : flowOf v T₀ p = p)
    (hg : ContMDiffAt I 𝓘(ℝ) 1 g p) (hgv : mvfderiv I g p (v p) ≠ 0) {μ : ℝ} (hμ : μ ≠ 0) :
    (returnDerivative v g T₀ p).eigenspace μ ≤
      LinearMap.ker (mvfderiv I g p : TangentSpace I p →ₗ[ℝ] ℝ) :=
  genEigenspace_returnDerivative_le_ker hv hP hp hg hgv hμ 1

/-- **The linearized return map of an iterate is the iterate of the linearized return map.** If
`p` returns to itself at time `T₀`, then for `k ≠ 0` the linearized return map at time `k * T₀` of
any level function is the `k`-th power of the one at time `T₀`. -/
theorem returnDerivative_natCast_mul (hP : (T₀, p) ∈ flowDomain v) (hp : flowOf v T₀ p = p)
    {k : ℕ} (hk : k ≠ 0) :
    returnDerivative v g (k * T₀) p = returnDerivative v g T₀ p ^ k := by
  have hfix : flowTransition v g T₀ p p = p := by rw [flowTransition_self, hp]
  have hd := (mdifferentiableAt_flowTransition (g := g) hv hP).hasMFDerivAt.iterate hfix k
  have hiter := flowTransition_iterate_eventuallyEq (g := g) hv hP hp hk
  refine LinearMap.ext fun w ↦ ?_
  rw [returnDerivative_def, returnDerivative_def, ← ContinuousLinearMap.toLinearMap_pow]
  exact (DFunLike.congr_fun hiter.mfderiv_eq w).symm.trans (DFunLike.congr_fun hd.mfderiv w)

omit hv in
/-- The normal derivative of the time-zero transition is the identity whenever the
derivative takes values in the kernel of the level differential. -/
@[simp]
theorem normalReturnDerivative_zero
    {h : LinearMap.range (returnDerivative v g 0 p) ≤
      LinearMap.ker (mvfderiv I g p : TangentSpace I p →ₗ[ℝ] ℝ)} :
    normalReturnDerivative v g 0 p h = 1 := by
  ext w
  rw [coe_normalReturnDerivative_apply, returnDerivative_apply, one_apply_eq_self]
  exact mfderiv_flowTransition_zero_apply_of_mvfderiv_eq_zero (LinearMap.mem_ker.1 w.property)

/-- **The normal return derivative of an iterate.** The normal derivative at time `k * T₀`
is the `k`-th power of the one at time `T₀`. For positive `k` the ambient transition germs
iterate. At `k = 0` the derivative restricts to the identity on the kernel of the level
differential, even when the ambient transition is not the identity. -/
theorem normalReturnDerivative_natCast_mul (hP : (T₀, p) ∈ flowDomain v)
    (hp : flowOf v T₀ p = p) (k : ℕ)
    {h : LinearMap.range (returnDerivative v g T₀ p) ≤
      LinearMap.ker (mvfderiv I g p : TangentSpace I p →ₗ[ℝ] ℝ)}
    {hk : LinearMap.range (returnDerivative v g (k * T₀) p) ≤
      LinearMap.ker (mvfderiv I g p : TangentSpace I p →ₗ[ℝ] ℝ)} :
    normalReturnDerivative v g (k * T₀) p hk = normalReturnDerivative v g T₀ p h ^ k := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  ext w
  rw [coe_normalReturnDerivative_apply, normalReturnDerivative_def (h := h),
    Module.End.pow_restrict, LinearMap.coe_restrict_apply,
    returnDerivative_natCast_mul hv hP hp hk0]

/-- For a transverse section, the generalized eigenspace at zero is the velocity line
for every positive exponent, including infinity. Each positive power of the derivative
is itself a return derivative, so its kernel cannot grow beyond this line. -/
theorem genEigenspace_returnDerivative_zero_eq_span (hP : (T₀, p) ∈ flowDomain v)
    (hp : flowOf v T₀ p = p) (hg : ContMDiffAt I 𝓘(ℝ) 1 g p) (hgv : mvfderiv I g p (v p) ≠ 0)
    {k : ℕ∞} (hk : k ≠ 0) :
    (returnDerivative v g T₀ p).genEigenspace 0 k = ℝ ∙ v p := by
  apply le_antisymm
  · intro w hw
    obtain ⟨n, -, hn⟩ := Module.End.mem_genEigenspace.mp hw
    rw [zero_smul, sub_zero] at hn
    rcases eq_or_ne n 0 with rfl | hn0
    · rw [pow_zero, LinearMap.mem_ker, one_apply_eq_self] at hn
      exact hn ▸ Submodule.zero_mem _
    rw [← returnDerivative_natCast_mul hv hP hp hn0] at hn
    exact ker_mfderiv_flowTransition_le_span (g := g) hv
      (flowOf_natCast_mul_of_flowOf_eq hv hP hp n).1 hn
  rw [Submodule.span_singleton_le_iff_mem, Module.End.mem_genEigenspace]
  refine ⟨1, ?_, ?_⟩
  · simpa using Order.one_le_iff_ne_zero.mpr hk
  rw [zero_smul, sub_zero, pow_one, LinearMap.mem_ker, returnDerivative_apply]
  exact mfderiv_flowTransition_apply_eq_zero hv hP (by rwa [hp]) (by rwa [hp])

/-- The field direction is an eigenvector of the linearized return map of a transverse
section with eigenvalue zero. -/
theorem hasEigenvalue_zero_returnDerivative (hP : (T₀, p) ∈ flowDomain v)
    (hp : flowOf v T₀ p = p) (hg : ContMDiffAt I 𝓘(ℝ) 1 g p) (hgv : mvfderiv I g p (v p) ≠ 0) :
    (returnDerivative v g T₀ p).HasEigenvalue 0 := by
  rw [Module.End.hasEigenvalue_iff, Module.End.eigenspace]
  rw [genEigenspace_returnDerivative_zero_eq_span hv hP hp hg hgv one_ne_zero,
    Ne, Submodule.span_singleton_eq_bot]
  exact fun h0 ↦ hgv (by rw [h0, map_zero])

/-- If the return derivative lands in the kernel of the level differential, then either the
differential vanishes or the level is transverse. Indeed, in the constant-time case the
derivative of the flow is surjective. -/
theorem mvfderiv_eq_zero_or_transverse_of_range_returnDerivative_le_ker
    (hP : (T₀, p) ∈ flowDomain v) (hp : flowOf v T₀ p = p)
    (h : LinearMap.range (returnDerivative v g T₀ p) ≤
      LinearMap.ker (mvfderiv I g p : TangentSpace I p →ₗ[ℝ] ℝ)) :
    mvfderiv I g p = 0 ∨ ContMDiffAt I 𝓘(ℝ) 1 g p ∧ mvfderiv I g p (v p) ≠ 0 := by
  rcases flowHittingTime_eq_const_or_transverse (v := v) (g := g) (T := T₀) (p := p) with
    ht | ⟨-, -, hg⟩
  · have he : flowTransition v g T₀ p = flowOf v T₀ := by
      ext z
      rw [flowTransition_apply, ht]
    left
    ext u
    obtain ⟨w, hw⟩ := (bijective_mfderiv_flowOf hv hP).2 u
    refine LinearMap.mem_ker.mp (h ⟨w, ?_⟩)
    rw [returnDerivative_apply, he]
    exact hw
  right
  rwa [hp] at hg

private theorem contMDiffAt_of_range_returnDerivative_le_ker
    (hP : (T₀, p) ∈ flowDomain v) (hp : flowOf v T₀ p = p) (hgv : mvfderiv I g p (v p) ≠ 0)
    (h : LinearMap.range (returnDerivative v g T₀ p) ≤
      LinearMap.ker (mvfderiv I g p : TangentSpace I p →ₗ[ℝ] ℝ)) :
    ContMDiffAt I 𝓘(ℝ) 1 g p :=
  ((mvfderiv_eq_zero_or_transverse_of_range_returnDerivative_le_ker hv hP hp h).resolve_left
    fun h0 ↦ hgv (by simp [h0])).1

end Banach

include hv

section Return

variable (hT : (T, p) ∈ flowDomain v) (hq : flowOf v T p = q) (hP : (T₀, p) ∈ flowDomain v)
  (hp : flowOf v T₀ p = p) (hg : ContMDiffAt I 𝓘(ℝ) 1 g p) (hgv : mvfderiv I g p (v p) ≠ 0)
  (hg' : ContMDiffAt I 𝓘(ℝ) 1 g' q) (hg'v : mvfderiv I g' q (v q) ≠ 0)
include hq hP hp

include hT hg' hg'v in
/-- **Transitions intertwine the linearized return maps.** If the flow carries `p` to `q`
at time `T` and `p` returns to itself at time `T₀`, the derivative `dh` of the transition between
any level at `p` and a transverse section at `q`, read as a linear map into `T_qM`, intertwines the
linearized return maps at time `T₀`: `dP_q ∘ dh = dh ∘ dP_p`. -/
theorem returnDerivative_comp_mfderiv_flowTransition [CompleteSpace E] :
    -- The derivative lands in the tangent space at `flowTransition v g' T p p`, which is `q` only
    -- propositionally; it is read as a map into the tangent space at `q`, which is the same `E`.
    returnDerivative v g' T₀ q ∘ₗ (show TangentSpace I p →L[ℝ] TangentSpace I q from
      mfderiv I I (flowTransition v g' T p) p).toLinearMap =
    (show TangentSpace I p →L[ℝ] TangentSpace I q from
      mfderiv I I (flowTransition v g' T p) p).toLinearMap ∘ₗ returnDerivative v g T₀ p := by
  obtain ⟨hQ, hq'⟩ := hq ▸ flowOf_flowOf_of_flowOf_eq hv hP hp
  -- Both sides are derivatives of the transition at time `T + T₀ = T₀ + T`.
  have hq₀ := mfderiv_flowTransition_comp (g := g') hv hT hq hQ hq' hg' hg'v
  have hp₀ := mfderiv_flowTransition_comp (g := g) hv hP hp hT hq hg' hg'v
  rw [add_comm] at hp₀
  exact LinearMap.ext fun w ↦ (DFunLike.congr_fun hq₀ w).trans (DFunLike.congr_fun hp₀ w).symm

include hgv hg'v

section Charpoly

variable [FiniteDimensional ℝ E]
include hg hg'

/-- **The characteristic polynomial of a return derivative is independent of the section and of
the base point.** If the flow carries `p` to `q` at time `T` and `p` returns to itself at time
`T₀`, then the linearized return maps at time `T₀` of sections through `p` and through `q` have
the same characteristic polynomial. Taking `q = p` and `T = 0`, two sections through the same
point give linearized return maps with the same characteristic polynomial. -/
theorem charpoly_returnDerivative_eq :
    (returnDerivative v g T₀ p).charpoly = (returnDerivative v g' T₀ q).charpoly := by
  obtain ⟨T, hT, hq⟩ := exists_mem_flowDomain_of_flowOf_eq hP hq
  have hback : flowOf v (-T) q = p := hq ▸ flowOf_neg_flowOf hv hT
  have hneg : (-T, q) ∈ flowDomain v := hq ▸ neg_mem_flowDomain_flowOf hv hT
  obtain ⟨hsum, he⟩ := flowOf_add hv hP (t := T) (by rwa [hp])
  have hsumq : flowOf v (T₀ + T) p = q := by rw [← he, hp, hq]
  have hA := mfderiv_flowTransition_comp (g := g') hv hsum hsumq hneg hback hg hgv
  have hB := mfderiv_flowTransition_comp (g := g) hv hneg hback hsum hsumq hg' hg'v
  rw [add_neg_cancel_right] at hA
  rw [show -T + (T₀ + T) = T₀ by ring] at hB
  rw [returnDerivative_def, returnDerivative_def, ← hA, ← hB]
  exact LinearMap.charpoly_comp_comm _ _
    (by rw [finrank_tangentSpace, finrank_tangentSpace])

/-- **The same holds for every iterate.** If the flow carries `p` to `q` at time `T` and `p`
returns to itself at time `T₀`, then for every `k` the `k`-th powers of the linearized return maps
at time `T₀` of sections through `p` and through `q` have the same characteristic polynomial. By
`TauCeti.returnDerivative_natCast_mul`, for `k ≠ 0` these are the linearized return maps of the
`k`-fold iterates of the return branches. -/
theorem charpoly_returnDerivative_pow_eq (k : ℕ) :
    (returnDerivative v g T₀ p ^ k).charpoly = (returnDerivative v g' T₀ q ^ k).charpoly := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp only [pow_zero]
    -- Both sides are the characteristic polynomial of the identity of the model space `E`.
    rfl
  obtain ⟨hQ, hq'⟩ := hq ▸ flowOf_flowOf_of_flowOf_eq hv hP hp
  obtain ⟨hkP, hkp⟩ := flowOf_natCast_mul_of_flowOf_eq hv hP hp k
  rw [← returnDerivative_natCast_mul hv hP hp hk,
    ← returnDerivative_natCast_mul hv hQ hq' hk]
  exact charpoly_returnDerivative_eq hv hq hkP hkp hg hgv hg' hg'v

end Charpoly

include hT in
/-- **Transitions conjugate the normal return derivatives.** If the flow carries `p` to `q` at time
`T` and `p` returns to itself at time `T₀`, the derivative `dh` of the transition between
transverse sections through `p` and through `q` restricts to an isomorphism `e` from the tangent
space `ker dg_p` of the first section onto the tangent space `ker dg'_q` of the second, and `e`
conjugates the normal return derivatives at time `T₀`: `N_q ∘ e = e ∘ N_p`. -/
theorem exists_linearEquiv_comp_normalReturnDerivative [CompleteSpace E]
    {h : LinearMap.range (returnDerivative v g T₀ p) ≤
      LinearMap.ker (mvfderiv I g p : TangentSpace I p →ₗ[ℝ] ℝ)}
    {h' : LinearMap.range (returnDerivative v g' T₀ q) ≤
      LinearMap.ker (mvfderiv I g' q : TangentSpace I q →ₗ[ℝ] ℝ)} :
    ∃ e : LinearMap.ker (mvfderiv I g p : TangentSpace I p →ₗ[ℝ] ℝ) ≃ₗ[ℝ]
        LinearMap.ker (mvfderiv I g' q : TangentSpace I q →ₗ[ℝ] ℝ),
      (∀ w, (e w : TangentSpace I q) = mfderiv I I (flowTransition v g' T p) p w) ∧
        normalReturnDerivative v g' T₀ q h' ∘ₗ e.toLinearMap =
          e.toLinearMap ∘ₗ normalReturnDerivative v g T₀ p h := by
  obtain ⟨hQ, hq'⟩ := hq ▸ flowOf_flowOf_of_flowOf_eq hv hP hp
  have hg := contMDiffAt_of_range_returnDerivative_le_ker hv hP hp hgv h
  have hg' := contMDiffAt_of_range_returnDerivative_le_ker hv hQ hq' hg'v h'
  have hneg : (-T, q) ∈ flowDomain v := hq ▸ neg_mem_flowDomain_flowOf hv hT
  have hback : flowOf v (-T) q = p := hq ▸ flowOf_neg_flowOf hv hT
  -- The derivatives of the transition and of the reverse transition take values in the tangent
  -- spaces of the target sections.
  have hmaps := mvfderiv_mfderiv_flowTransition_apply_eq_zero hv hT hq hg' hg'v
  have hmaps' := mvfderiv_mfderiv_flowTransition_apply_eq_zero hv hneg hback hg hgv
  let f : LinearMap.ker (mvfderiv I g p : TangentSpace I p →ₗ[ℝ] ℝ) →ₗ[ℝ]
      LinearMap.ker (mvfderiv I g' q : TangentSpace I q →ₗ[ℝ] ℝ) :=
    (show TangentSpace I p →L[ℝ] TangentSpace I q from
      mfderiv I I (flowTransition v g' T p) p).toLinearMap.restrict fun w _ ↦ hmaps w
  let f' : LinearMap.ker (mvfderiv I g' q : TangentSpace I q →ₗ[ℝ] ℝ) →ₗ[ℝ]
      LinearMap.ker (mvfderiv I g p : TangentSpace I p →ₗ[ℝ] ℝ) :=
    -- As in `returnDerivative_comp_mfderiv_flowTransition`, the derivative lands in the tangent
    -- space at `flowTransition v g (-T) q q`, which is `p` only propositionally; it is read as a
    -- map into the tangent space at `p`, which is the same `E`.
    (show TangentSpace I q →L[ℝ] TangentSpace I p from
      mfderiv I I (flowTransition v g (-T) q) q).toLinearMap.restrict fun u _ ↦ hmaps' u
  refine ⟨LinearEquiv.ofLinearMap f f' ?_ ?_, fun w ↦ rfl, ?_⟩
  · refine LinearMap.ext fun u ↦ Subtype.ext ?_
    exact mfderiv_flowTransition_apply_mfderiv_flowTransition_of_add_eq_zero hv hneg hback hg'
      hg'v (neg_add_cancel T) u.property
  · refine LinearMap.ext fun w ↦ Subtype.ext ?_
    exact mfderiv_flowTransition_neg_apply_mfderiv_flowTransition hv hT hq hg hgv
        w.property
  · refine LinearMap.ext fun w ↦ Subtype.ext ?_
    exact LinearMap.congr_fun
      (returnDerivative_comp_mfderiv_flowTransition (g := g) hv hT hq hP hp hg' hg'v) w

section NormalCharpoly

variable [FiniteDimensional ℝ E]

/-- **The characteristic polynomial of the normal return derivative does not depend on the section
or the base point.** If the flow carries `p` to `q` at time `T` and `p` returns to itself at time
`T₀`, the normal return derivatives at time `T₀` of transverse sections through `p` and through `q`
have the same characteristic polynomial. -/
theorem charpoly_normalReturnDerivative_eq
    {h : LinearMap.range (returnDerivative v g T₀ p) ≤
      LinearMap.ker (mvfderiv I g p : TangentSpace I p →ₗ[ℝ] ℝ)}
    {h' : LinearMap.range (returnDerivative v g' T₀ q) ≤
      LinearMap.ker (mvfderiv I g' q : TangentSpace I q →ₗ[ℝ] ℝ)} :
    (normalReturnDerivative v g T₀ p h).charpoly =
      (normalReturnDerivative v g' T₀ q h').charpoly := by
  obtain ⟨T, hT, hq⟩ := exists_mem_flowDomain_of_flowOf_eq hP hq
  obtain ⟨e, -, he⟩ :=
    exists_linearEquiv_comp_normalReturnDerivative hv hT hq hP hp hgv hg'v
      (h := h) (h' := h')
  have hconj : e.conj (normalReturnDerivative v g T₀ p h) = normalReturnDerivative v g' T₀ q h' :=
    LinearMap.ext fun u ↦ by
      rw [LinearEquiv.conj_apply_apply]
      simpa using (LinearMap.congr_fun he (e.symm u)).symm
  rw [← hconj, LinearEquiv.charpoly_conj]

/-- **Iterates of the normal return derivative.** If the flow carries `p` to `q` at time `T` and
`p` returns to itself at time `T₀`, then for every `k` the `k`-th powers of the normal return
derivatives at time `T₀` of transverse sections through `p` and through `q` have the same
characteristic polynomial. By `TauCeti.normalReturnDerivative_natCast_mul`, these are the normal
derivatives of the `k`-fold iterates of the return branches. -/
theorem charpoly_normalReturnDerivative_pow_eq (k : ℕ)
    {h : LinearMap.range (returnDerivative v g T₀ p) ≤
      LinearMap.ker (mvfderiv I g p : TangentSpace I p →ₗ[ℝ] ℝ)}
    {h' : LinearMap.range (returnDerivative v g' T₀ q) ≤
      LinearMap.ker (mvfderiv I g' q : TangentSpace I q →ₗ[ℝ] ℝ)} :
    (normalReturnDerivative v g T₀ p h ^ k).charpoly =
      (normalReturnDerivative v g' T₀ q h' ^ k).charpoly := by
  obtain ⟨hQ, hq'⟩ := hq ▸ flowOf_flowOf_of_flowOf_eq hv hP hp
  have hg := contMDiffAt_of_range_returnDerivative_le_ker hv hP hp hgv h
  have hg' := contMDiffAt_of_range_returnDerivative_le_ker hv hQ hq' hg'v h'
  obtain ⟨hkP, hkp⟩ := flowOf_natCast_mul_of_flowOf_eq hv hP hp k
  obtain ⟨hkQ, hkq⟩ := flowOf_natCast_mul_of_flowOf_eq hv hQ hq' k
  rw [← normalReturnDerivative_natCast_mul hv hP hp k
      (hk := range_returnDerivative_le_ker hv hkP hkp hg hgv),
    ← normalReturnDerivative_natCast_mul hv hQ hq' k
      (hk := range_returnDerivative_le_ker hv hkQ hkq hg' hg'v)]
  exact charpoly_normalReturnDerivative_eq hv hq hkP hkp hgv hg'v

end NormalCharpoly

variable [CompleteSpace E]

section Eigenspaces

include hg hg'

include hT in
/-- **The nonzero generalized eigenspaces of linearized return maps do not depend on the section or
the base point.** If the flow carries `p` to `q` at time `T` and `p` returns to itself at time
`T₀`, then for every `μ ≠ 0` and every `k : ℕ∞` the generalized eigenspaces for `μ` and exponent
`k` of the linearized return maps at time `T₀` of transverse sections through `p` and through `q`
are isomorphic, through the derivative of the transition between the sections. -/
theorem exists_linearEquiv_genEigenspace_returnDerivative {μ : ℝ} (hμ : μ ≠ 0) (k : ℕ∞) :
    ∃ e : (returnDerivative v g T₀ p).genEigenspace μ k ≃ₗ[ℝ]
        (returnDerivative v g' T₀ q).genEigenspace μ k,
      ∀ w, (e w : TangentSpace I q) = mfderiv I I (flowTransition v g' T p) p w := by
  obtain ⟨hQ, hq'⟩ := hq ▸ flowOf_flowOf_of_flowOf_eq hv hP hp
  have hK := range_returnDerivative_le_ker hv hP hp hg hgv
  have hK' := range_returnDerivative_le_ker hv hQ hq' hg' hg'v
  obtain ⟨e, he, hconj⟩ :=
    exists_linearEquiv_comp_normalReturnDerivative hv hT hq hP hp hgv hg'v
      (h := hK) (h' := hK')
  -- For `μ ≠ 0` the generalized eigenspaces of a linearized return map lie in the tangent space of
  -- the section, where they are those of the normal return derivative.
  have hG {x : M} {f : M → ℝ} (hR : LinearMap.range (returnDerivative v f T₀ x) ≤
      LinearMap.ker (mvfderiv I f x : TangentSpace I x →ₗ[ℝ] ℝ))
      (hle : (returnDerivative v f T₀ x).genEigenspace μ k ≤
        LinearMap.ker (mvfderiv I f x : TangentSpace I x →ₗ[ℝ] ℝ)) :
      (returnDerivative v f T₀ x).genEigenspace μ k =
        ((normalReturnDerivative v f T₀ x hR).genEigenspace μ k).map
          (LinearMap.ker (mvfderiv I f x : TangentSpace I x →ₗ[ℝ] ℝ)).subtype := by
    rw [normalReturnDerivative, ← Submodule.inf_genEigenspace, inf_eq_right.2 hle]
  -- The conjugacy `e` carries the generalized eigenspaces of the normal return derivatives onto
  -- each other.
  have hmap : ((normalReturnDerivative v g T₀ p hK).genEigenspace μ k).map e.toLinearMap =
      (normalReturnDerivative v g' T₀ q hK').genEigenspace μ k := by
    rw [map_genEigenspace_eq_of_intertwine (e := e.toLinearMap) e.injective
      (g := normalReturnDerivative v g' T₀ q hK') (fun x ↦ (LinearMap.congr_fun hconj x).symm) μ k,
      LinearMap.range_eq_top.mpr e.surjective, top_inf_eq]
  have hGp := hG hK (genEigenspace_returnDerivative_le_ker hv hP hp hg hgv hμ k)
  have hGq := hG hK' (genEigenspace_returnDerivative_le_ker hv hQ hq' hg' hg'v hμ k)
  -- Apart from `e`, every step of the composite keeps the underlying vector, so the composite
  -- sends `w` to `e w`, which is `dh w` by `he`.
  exact ⟨(LinearEquiv.ofEq _ _ hGp).trans <| (Submodule.equivSubtypeMap _ _).symm.trans <|
    (e.ofSubmodules _ _ hmap).trans <| (Submodule.equivSubtypeMap _ _).trans <|
      LinearEquiv.ofEq _ _ hGq.symm, fun w ↦ he _⟩

include hT in
/-- **The nonzero eigenspaces of linearized return maps do not depend on the section or the
base point.** If the flow carries `p` to `q` at time `T` and `p` returns to itself at time `T₀`,
then for every `μ ≠ 0` the eigenspaces for `μ` of the linearized return maps at time `T₀` of
transverse sections through `p` and through `q` are isomorphic, through the derivative of the
transition between the sections. -/
theorem exists_linearEquiv_eigenspace_returnDerivative {μ : ℝ} (hμ : μ ≠ 0) :
    ∃ e : (returnDerivative v g T₀ p).eigenspace μ ≃ₗ[ℝ]
        (returnDerivative v g' T₀ q).eigenspace μ,
      ∀ w, (e w : TangentSpace I q) = mfderiv I I (flowTransition v g' T p) p w :=
  exists_linearEquiv_genEigenspace_returnDerivative hv hT hq hP hp hg hgv hg' hg'v hμ 1

/-- The generalized eigenspaces of the linearized return maps at time `T₀` of transverse
sections through two points of a periodic orbit have the same finrank for every scalar.
In finite dimension, `k = ⊤` gives equality of algebraic multiplicities. -/
theorem finrank_genEigenspace_returnDerivative_eq (μ : ℝ) (k : ℕ∞) :
    Module.finrank ℝ ((returnDerivative v g T₀ p).genEigenspace μ k) =
      Module.finrank ℝ ((returnDerivative v g' T₀ q).genEigenspace μ k) := by
  rcases eq_or_ne μ 0 with rfl | hμ
  · rcases eq_or_ne k 0 with rfl | hk
    · rw [Module.End.genEigenspace_zero, Module.End.genEigenspace_zero, finrank_bot, finrank_bot]
    obtain ⟨hQ, hq'⟩ := hq ▸ flowOf_flowOf_of_flowOf_eq hv hP hp
    rw [genEigenspace_returnDerivative_zero_eq_span hv hP hp hg hgv hk,
      genEigenspace_returnDerivative_zero_eq_span hv hQ hq' hg' hg'v hk,
      finrank_span_singleton (show v p ≠ 0 from fun h ↦ hgv (by rw [h, map_zero])),
      finrank_span_singleton (show v q ≠ 0 from fun h ↦ hg'v (by rw [h, map_zero]))]
  obtain ⟨T, hT, hq⟩ := exists_mem_flowDomain_of_flowOf_eq hP hq
  exact (exists_linearEquiv_genEigenspace_returnDerivative hv hT hq hP hp hg hgv hg' hg'v hμ k)
    |>.choose.finrank_eq

/-- For every scalar, the eigenspaces of the linearized return maps at time `T₀` of transverse
sections through two points of a periodic orbit have the same finrank. -/
theorem finrank_eigenspace_returnDerivative_eq (μ : ℝ) :
    Module.finrank ℝ ((returnDerivative v g T₀ p).eigenspace μ) =
      Module.finrank ℝ ((returnDerivative v g' T₀ q).eigenspace μ) :=
  finrank_genEigenspace_returnDerivative_eq hv hq hP hp hg hgv hg' hg'v μ 1

end Eigenspaces

/-- **The eigenvalues of the normal return derivative do not depend on the section or the base
point.** The normal return derivative at time `T₀` of a transverse section through `p` has
eigenvalue `μ` exactly when that of a transverse section through any point `q` of the orbit does.
For `μ = 1` this is the eigenvalue-one test. -/
theorem hasEigenvalue_normalReturnDerivative_iff_of_flowOf
    {h : LinearMap.range (returnDerivative v g T₀ p) ≤
      LinearMap.ker (mvfderiv I g p : TangentSpace I p →ₗ[ℝ] ℝ)}
    {h' : LinearMap.range (returnDerivative v g' T₀ q) ≤
      LinearMap.ker (mvfderiv I g' q : TangentSpace I q →ₗ[ℝ] ℝ)} (μ : ℝ) :
    (normalReturnDerivative v g T₀ p h).HasEigenvalue μ ↔
      (normalReturnDerivative v g' T₀ q h').HasEigenvalue μ := by
  obtain ⟨T, hT, hq⟩ := exists_mem_flowDomain_of_flowOf_eq hP hq
  obtain ⟨e, -, he⟩ :=
    exists_linearEquiv_comp_normalReturnDerivative hv hT hq hP hp hgv hg'v (h := h) (h' := h')
  exact hasEigenvalue_iff_of_intertwine (e := e) (fun x ↦ (LinearMap.congr_fun he x).symm) μ

include hg hg' in
/-- **The eigenvalues of a return derivative are independent of the section and of the base
point.** If the flow carries `p` to `q` at time `T` and `p` returns to itself at time `T₀`, then
`μ` is an eigenvalue of the linearized return map of a section through `p` exactly when it is one
at `q` for a section through `q`. For `μ = 1`, whether `1` is an eigenvalue of the full derivative
`DP_p` on `T_p M` is independent of these choices; for the normal return derivative on the
section, see `TauCeti.hasEigenvalue_normalReturnDerivative_iff_of_flowOf`. -/
theorem hasEigenvalue_returnDerivative_iff (μ : ℝ) :
    (returnDerivative v g T₀ p).HasEigenvalue μ ↔ (returnDerivative v g' T₀ q).HasEigenvalue μ := by
  obtain ⟨hQ, hq'⟩ := hq ▸ flowOf_flowOf_of_flowOf_eq hv hP hp
  rcases eq_or_ne μ 0 with rfl | hμ
  · exact iff_of_true (hasEigenvalue_zero_returnDerivative hv hP hp hg hgv)
      (hasEigenvalue_zero_returnDerivative hv hQ hq' hg' hg'v)
  have h := range_returnDerivative_le_ker hv hP hp hg hgv
  have h' := range_returnDerivative_le_ker hv hQ hq' hg' hg'v
  rw [← hasEigenvalue_normalReturnDerivative_iff (h := h) hμ,
    ← hasEigenvalue_normalReturnDerivative_iff (h := h') hμ,
    hasEigenvalue_normalReturnDerivative_iff_of_flowOf hv hq hP hp hgv hg'v]

end Return

section Locality

variable [CompleteSpace E] {w : (x : M) → TangentSpace I x} {U : Set M}
  (hw : CMDiff 1 (fun y ↦ (⟨y, w y⟩ : TangentBundle I M))) (hU : IsOpen U) (hvw : EqOn w v U)
  (hT : (T, p) ∈ flowDomain v) (hTU : MapsTo (fun s ↦ flowOf v s p) (uIcc 0 T) U)
include hw hU hvw hT hTU

/-- **Linearized return maps depend only on the field near the orbit.** If `w` agrees with `v` on
an open set containing the trajectory of `p` under `v` from time `0` to time `T`, then the
derivatives at `p` of the transitions for any level function agree. For a closed
orbit, `flowOf v T p = p`, these are the linearized return maps, so the orbit is nondegenerate for
`w` exactly when it is for `v`. -/
theorem returnDerivative_eq_of_eqOn : returnDerivative w g T p = returnDerivative v g T p := by
  ext u
  -- The cast between the tangent spaces at the two equal values of the transitions is the
  -- identity.
  have h := flowTransition_eventuallyEq_of_eqOn (g := g) hv hw hU hvw hT hTU
  rw [returnDerivative_apply, returnDerivative_apply]
  exact DFunLike.congr_fun (h.mfderiv_eq (I := I) (I' := I)) u

/-- **Normal return maps depend only on the field near the orbit.** The normal return derivatives
of `v` and `w` at `p` agree when `w` agrees with `v` on an open set containing the trajectory of
`p` under `v` from time `0` to time `T`. -/
theorem normalReturnDerivative_eq_of_eqOn
    {hrw : LinearMap.range (returnDerivative w g T p) ≤
      LinearMap.ker (mvfderiv I g p : TangentSpace I p →ₗ[ℝ] ℝ)}
    {hrv : LinearMap.range (returnDerivative v g T p) ≤
      LinearMap.ker (mvfderiv I g p : TangentSpace I p →ₗ[ℝ] ℝ)} :
    normalReturnDerivative w g T p hrw = normalReturnDerivative v g T p hrv := by
  ext u
  simp only [coe_normalReturnDerivative_apply,
    returnDerivative_eq_of_eqOn hv hw hU hvw hT hTU]

end Locality

end TauCeti
