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

No completeness of the model space is needed. For a jointly `C²` time-dependent Hamiltonian, whose
Hamiltonian vector field is `C¹`, it makes every periodic orbit `C²`, the regularity at which caps
and actions of loops are defined.

## Main results

* `TauCeti.contMDiff_succ_of_forall_hasMFDerivAt_timeDependent`: a solution of a `C^n`
  time-dependent equation is `C^(n + 1)`.
* `TauCeti.contMDiff_of_contMDiff_of_forall_hasMFDerivAt_timeDependent`: a solution of a `C^n`
  time-dependent equation is `C^n`, for every `n : ℕ∞`, including `n = ∞`.
-/

public section

open scoped Manifold ContDiff

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {X : ℝ → (x : M) → TangentSpace I x} {γ : ℝ → M}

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

/-- **Solutions of a `C^n` time-dependent equation are `C^n`.** On a boundaryless manifold, a
curve `γ` with `γ' u = X u (γ u)` at all times is `C^n` when the time-dependent field `X` is jointly
`C^n`, for any `n : ℕ∞`. This applies in particular to the periodic solutions of `X`
(`TauCeti.periodicSolutions`). -/
theorem contMDiff_of_contMDiff_of_forall_hasMFDerivAt_timeDependent [BoundarylessManifold I M]
    [IsManifold I 1 M] {n : ℕ∞} [IsManifold I n M]
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent n
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
    (hγ : ∀ u, HasMFDerivAt 𝓘(ℝ, ℝ) I γ u ((1 : ℝ →L[ℝ] ℝ).smulRight (X u (γ u)))) :
    ContMDiff 𝓘(ℝ, ℝ) I n γ := by
  -- Each finite order `k ≤ n` is reached from the `C^k` field, which gives even `C^(k + 1)`.
  have hk (k : ℕ) (hk : (k : ℕ∞) ≤ n) : ContMDiff 𝓘(ℝ, ℝ) I k γ := by
    cases k with
    | zero =>
      have : IsManifold I (0 + 1 : ℕ) M := by simpa using ‹IsManifold I 1 M›
      exact (contMDiff_succ_of_forall_hasMFDerivAt_timeDependent 0 (hX.of_le (by simp)) hγ).of_le
        (by simp)
    | succ k =>
      have : IsManifold I (k + 1 : ℕ) M := IsManifold.of_le (n := n) (by exact_mod_cast hk)
      exact contMDiff_succ_of_forall_hasMFDerivAt_timeDependent k
        (hX.of_le (by exact_mod_cast (Nat.cast_le.2 k.le_succ).trans hk)) hγ
  induction n using ENat.recTopCoe with
  | top => exact contMDiff_infty.2 fun k ↦ hk k le_top
  | coe n => exact hk n le_rfl

end TauCeti
