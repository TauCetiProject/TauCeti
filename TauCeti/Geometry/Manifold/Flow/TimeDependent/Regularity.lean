/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.TimeDependent
import TauCeti.Geometry.Manifold.IntegralCurve.Regularity

/-!
# Solutions of a `C^n` time-dependent equation are `C^(n + 1)`

Let `X` be a time-dependent vector field on a boundaryless manifold `M`, jointly `C^n` in the time
and the point. A curve `γ` with `γ' t = X t (γ t)` at all times lifts, through its clock, to the
integral curve `t ↦ (t, γ t)` of the autonomous suspension `(t, x) ↦ (1, X t x)` on `ℝ × M`
(`TauCeti.isMIntegralCurve_timeDependentSuspensionField`). The suspension is a `C^n` vector field,
so its integral curves are `C^(n + 1)`, and so is `γ`
(`TauCeti.contMDiff_succ_of_forall_hasMFDerivAt_timeDependent`).

This gains one derivative over
`TauCeti.contMDiff_of_contMDiff_of_forall_hasMFDerivAt_timeDependent`, which reads `γ` off the
`C^n` time-dependent flow, and needs no completeness of the model space. For
a jointly `C²` time-dependent Hamiltonian, whose Hamiltonian vector field is `C¹`, it makes every
periodic orbit `C²`, the regularity at which caps and actions of loops are defined.

## Main results

* `TauCeti.isMIntegralCurve_timeDependentSuspensionField`: a solution of the time-dependent
  equation, lifted through its clock, is an integral curve of the suspension.
* `TauCeti.contMDiff_succ_of_forall_hasMFDerivAt_timeDependent`: a solution of a `C^n`
  time-dependent equation is `C^(n + 1)`.
-/

public section

open scoped Manifold ContDiff

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {X : ℝ → (x : M) → TangentSpace I x} {γ : ℝ → M}

/-- A curve `γ` solving the time-dependent equation `γ' t = X t (γ t)` at all times lifts, through
its clock, to the integral curve `t ↦ (t, γ t)` of the suspension of `X`. -/
theorem isMIntegralCurve_timeDependentSuspensionField
    (hγ : ∀ t, HasMFDerivAt 𝓘(ℝ, ℝ) I γ t ((1 : ℝ →L[ℝ] ℝ).smulRight (X t (γ t)))) :
    IsMIntegralCurve (fun t ↦ (t, γ t)) (timeDependentSuspensionField X) := fun t ↦ by
  have hfield : timeDependentSuspensionField X (t, γ t) = (1, X t (γ t)) :=
    Prod.ext (timeDependentSuspensionField_fst X _) (timeDependentSuspensionField_snd X _)
  have hid : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun r : ℝ ↦ r) t (ContinuousLinearMap.id ℝ ℝ) :=
    hasMFDerivAt_iff_hasFDerivAt.2 (hasFDerivAt_id t)
  rw [hfield]
  -- Both derivatives send `r` to `(r, r • X t (γ t))`; the clock component on the right is
  -- `r • 1 = r * 1`.
  exact (hid.prodMk (hγ t)).congr_mfderiv
    (ContinuousLinearMap.ext fun r ↦ Prod.ext (mul_one (M := ℝ) r).symm rfl)

/-- **Solutions of a `C^n` time-dependent equation are `C^(n + 1)`.** On a boundaryless manifold, a
curve `γ` with `γ' t = X t (γ t)` at all times is `C^(n + 1)` when the time-dependent field `X` is
jointly `C^n` in the time and the point. -/
theorem contMDiff_succ_of_forall_hasMFDerivAt_timeDependent [BoundarylessManifold I M] (n : ℕ)
    [IsManifold I (n + 1 : ℕ) M]
    (hX : let _ : IsManifold I 1 M := IsManifold.of_le (n := (n + 1 : ℕ)) (by
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le n));
      ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent n
        (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
    (hγ : ∀ t, HasMFDerivAt 𝓘(ℝ, ℝ) I γ t ((1 : ℝ →L[ℝ] ℝ).smulRight (X t (γ t)))) :
    ContMDiff 𝓘(ℝ, ℝ) I (n + 1 : ℕ) γ := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := (n + 1 : ℕ)) (by
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))
  -- The lift `t ↦ (t, γ t)` is an integral curve of the `C^n` suspension, hence `C^(n + 1)`.
  exact contMDiff_snd.comp (Manifold.contMDiff_succ_of_isMIntegralCurve n
    (isMIntegralCurve_timeDependentSuspensionField hγ)
    (contMDiff_timeDependentSuspensionField hX))

end TauCeti
