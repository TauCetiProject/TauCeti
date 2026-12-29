/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.TimeDependent.Linearized

/-!
# Nondegeneracy of periodic solutions run backwards

Let `X` be a time-dependent vector field with a complete suspension, and let
`X' t = -X (θ - t)` be the field run backwards from the time `θ`. The solution `t ↦ γ (θ - t)` of
`X'` retraces the solution `γ` of `X`. If `γ` has period `θ`, the linearized return maps of the two
solutions are inverse to each other (`TauCeti.linearizedFlowAlong_comp_const_sub_apply`), so they
have the same fixed vectors, and `γ` is nondegenerate if and only if the reversed solution is. This
file states the implication from `γ` to the reversed solution; the converse is the same statement
for `X'`.

## Main results

* `TauCeti.IsNondegenerateFixedPt.of_reversed`: the starting point of a nondegenerate periodic
  solution of `X` is a nondegenerate fixed point of the return map of the reversed field.
-/

public section

open Function
open scoped Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I 1 M] [BoundarylessManifold I M]
  {X X' : ℝ → (x : M) → TangentSpace I x} {γ : ℝ → M} {θ : ℝ}

/-- **A nondegenerate periodic solution stays nondegenerate when it is run backwards.** Let the
suspension of `X` be complete, let `γ` be a `θ`-periodic solution of `X`, and let
`X' t = -X (θ - t)`. If `γ 0` is a nondegenerate fixed point of the return map `φ_{0,θ}` of `X`,
then it is a nondegenerate fixed point of the return map of `X'`, whose differential at `γ 0` is the
inverse. -/
theorem IsNondegenerateFixedPt.of_reversed
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
    (hcomplete : IsCompleteVectorField (timeDependentSuspensionField X))
    (hX' : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, X' p.1 p.2⟩ : TangentBundle I M)))
    (hX'X : ∀ t y, X' t y = -X (θ - t) y) (hγ : γ ∈ periodicSolutions X θ)
    (h : IsNondegenerateFixedPt I (timeDependentFlowOf X 0 θ) (γ 0)) :
    IsNondegenerateFixedPt I (timeDependentFlowOf X' 0 θ) (γ 0) := by
  have hγs := (mem_periodicSolutions.1 hγ).1
  have hγθ : γ θ = γ 0 := by simpa using (mem_periodicSolutions.1 hγ).2 0
  have hγ' : (fun t ↦ γ (θ - t)) ∈ periodicSolutions X' θ := by
    rw [show X' = fun t y ↦ -X (θ - t) y from funext fun t ↦ funext (hX'X t)]
    exact comp_const_sub_mem_periodicSolutions hγ θ
  have hγ'θ : γ (θ - θ) = γ (θ - 0) := by rw [sub_self, sub_zero, hγθ]
  have key := (isNondegenerateFixedPt_iff_linearizedFlowAlong hX'
    (mem_periodicSolutions.1 hγ').1 hγ'θ).2 fun v hv ↦ ?_
  · simpa only [sub_zero, hγθ] using key
  · -- Write `v = Φ(θ) w`. The reversed flow carries `v` back to `w`, so `w = v` is fixed by `Φ(θ)`.
    -- All tangent spaces are the model space `E`, in which the vectors are compared.
    obtain ⟨w, rfl⟩ : ∃ w : TangentSpace I (γ 0), linearizedFlowAlong hX hγs θ w = v :=
      (linearizedFlowAlong hX hγs θ).surjective v
    have hw := linearizedFlowAlong_comp_const_sub_apply hX hγs hcomplete hX' hX'X
      (mem_periodicSolutions.1 hγ').1 θ w
    have h₀ : (linearizedFlowAlong hX hγs (θ - θ) w : E) = w := by
      rw [sub_self]
      exact linearizedFlowAlong_zero hX hγs w
    have hw₀ : w = 0 := (isNondegenerateFixedPt_iff_linearizedFlowAlong hX hγs hγθ).1 h w
      (hv.symm.trans (hw.trans h₀))
    exact (congrArg (linearizedFlowAlong hX hγs θ) hw₀).trans (map_zero _)

end TauCeti
