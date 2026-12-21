/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorField.LieBracket
public import TauCeti.Geometry.Manifold.Flow.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.Analysis.ODE.Gronwall.TwoSided
import TauCeti.Geometry.Manifold.Flow.LieBracket

/-!
# Flows preserving a distribution spanned by vector fields

Let `X` be a `C¹` vector field with maximal flow `φ = flowOf X` on a `C²` boundaryless manifold
modelled on a finite-dimensional space, and let `D` assign to every point `x` a subspace `D x` of
the tangent space. Suppose that near every point `D` is spanned by finitely many vector fields
`Y₁, …, Yₙ`, differentiable there, whose Lie brackets with `X` are combinations
`[X, Yᵢ] = ∑ₖ cᵢₖ Yₖ` with continuous coefficients. Then the differential of every time-`t` map
carries `D` onto itself: `dφₜ (D x) = D (φₜ x)` wherever `φₜ x` is defined
(`TauCeti.map_mfderiv_flowOf_eq_of_mlieBracket_eq_sum`). The dimension of `D x` may vary with
`x`, so `D` need not be a distribution of constant rank; this is the invariance step of the
Stefan–Sussmann orbit theorem.

The hypothesis asks for more than `TauCeti.PreservesDistribution I D X`, which only requires
brackets of `X` with fields tangent to `D` to be tangent to `D`. When the rank of `D` varies, that
does not make `D` invariant: on `ℝ`, the field `∂ₓ` preserves the distribution that is `0` on
`(-∞, 0]` and `ℝ` on `(0, ∞)` in that sense, but its flow does not preserve it.

Along a trajectory, the pullbacks `wᵢ(s) = (φₛ^* Yᵢ)ₓ` solve the linear system
`wᵢ' = ∑ₖ cᵢₖ(φₛ x) wₖ` (`TauCeti.hasDerivAt_mpullback_flowOf_mlieBracket`). By Grönwall's
inequality their span does not move while `φₛ x` stays where the `Yᵢ` are defined
(`TauCeti.span_mpullback_flowOf_eq_of_mlieBracket_eq_sum`). That span is the preimage of
`D (φₛ x)` under `dφₛ`, which is therefore constant on the interval of definition.

## Main results

* `TauCeti.span_mpullback_flowOf_eq_of_mlieBracket_eq_sum`: the pullbacks of the generators span
  the same subspace at any two times between which the trajectory stays where they are defined.
* `TauCeti.map_mfderiv_flowOf_eq_of_mlieBracket_eq_sum`: the flow preserves `D`.

## References

* H. J. Sussmann, *Orbits of families of vector fields and integrability of distributions*,
  Trans. Amer. Math. Soc. 180 (1973), 171–188.
* P. Stefan, *Accessible sets, orbits, and foliations with singularities*, Proc. London Math.
  Soc. (3) 29 (1974), 699–713.
-/

public section

open Set Filter Submodule VectorField
open scoped Manifold Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [IsManifold I 2 M]
  {X : (x : M) → TangentSpace I x} {x : M}

/-- One inclusion of `TauCeti.span_mpullback_flowOf_eq_of_mlieBracket_eq_sum`. -/
private theorem span_mpullback_flowOf_le_of_mlieBracket_eq_sum (hX : CMDiff 1 (T% X))
    {ι : Type*} [Fintype ι] {Y : ι → (x : M) → TangentSpace I x} {c : ι → ι → M → ℝ} {W : Set M}
    (hY : ∀ i, ∀ y ∈ W, MDiffAt (T% (Y i)) y) (hc : ∀ i k, ContinuousOn (c i k) W)
    (hXY : ∀ i, ∀ y ∈ W, mlieBracket I X (Y i) y = ∑ k, c i k y • Y k y) {s₁ s₂ : ℝ}
    (hseg : ∀ σ ∈ uIcc s₁ s₂, (σ, x) ∈ flowDomain X ∧ flowOf X σ x ∈ W) :
    span ℝ (range fun i ↦ mpullback I I (flowOf X s₂) (Y i) x) ≤
      span ℝ (range fun i ↦ mpullback I I (flowOf X s₁) (Y i) x) := by
  have : IsManifold I 1 M := .of_le (n := 2) (by norm_num)
  rw [span_le]
  rintro _ ⟨i, rfl⟩
  rw [SetLike.mem_coe, ← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
  intro φ hφ
  -- The values of `φ` on the pulled-back generators solve a linear system with zero initial value.
  let γ : ℝ → M := fun σ ↦ flowOf X σ x
  let g : ℝ → ι → ℝ := fun σ k ↦ φ (mpullback I I (flowOf X σ) (Y k) x)
  let g' : ℝ → ι → ℝ := fun σ k ↦ ∑ l, c k l (γ σ) * g σ l
  -- On the model space `E` of the tangent spaces, `φ` is continuous.
  let φE : E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) φ
  have hg : ∀ σ ∈ uIcc s₁ s₂, HasDerivAt g (g' σ) σ := by
    intro σ hσ
    refine hasDerivAt_pi.2 fun k ↦ ?_
    have h := φE.hasFDerivAt.comp_hasDerivAt σ
      (hasDerivAt_mpullback_flowOf_mlieBracket hX (hseg σ hσ).1 (hY k _ (hseg σ hσ).2))
    refine h.congr_deriv ?_
    -- `(φₛ^* [X, Yₖ])ₓ = ∑ₗ cₖₗ(φₛ x) (φₛ^* Yₗ)ₓ`, since `(dφₛ)⁻¹` is linear.
    have hv : mpullback I I (flowOf X σ) (mlieBracket I X (Y k)) x =
        ∑ l, c k l (γ σ) • mpullback I I (flowOf X σ) (Y l) x := by
      simp only [mpullback_apply, hXY k _ (hseg σ hσ).2, map_sum, map_smul, γ]
    exact (congrArg φ hv).trans (by simp only [map_sum, map_smul, smul_eq_mul, g', g])
  -- The coefficients are bounded along the compact time interval.
  have hγ : ContinuousOn γ (uIcc s₁ s₂) := fun σ hσ ↦
    (isMIntegralCurveAt_flowOf hX (hseg σ hσ).1).hasMFDerivAt.continuousAt.continuousWithinAt
  have hcont : ContinuousOn (fun σ (p : ι × ι) ↦ c p.1 p.2 (γ σ)) (uIcc s₁ s₂) :=
    continuousOn_pi.2 fun p ↦ (hc p.1 p.2).comp hγ fun σ hσ ↦ (hseg σ hσ).2
  obtain ⟨C, hC⟩ := isCompact_uIcc.exists_bound_of_continuousOn hcont
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC s₁ left_mem_uIcc)
  have hbound : ∀ σ ∈ uIcc s₁ s₂, ‖g' σ‖ ≤ (Fintype.card ι * C) * ‖g σ‖ + 0 := by
    intro σ hσ
    rw [add_zero]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k ↦ ?_
    calc ‖g' σ k‖ ≤ ∑ l, ‖c k l (γ σ) * g σ l‖ := norm_sum_le _ _
      _ ≤ ∑ _l : ι, C * ‖g σ‖ := Finset.sum_le_sum fun l _ ↦ by
          rw [norm_mul]
          exact mul_le_mul ((norm_le_pi_norm (fun p : ι × ι ↦ c p.1 p.2 (γ σ)) (k, l)).trans
            (hC σ hσ)) (norm_le_pi_norm (g σ) l) (norm_nonneg _) hC0
      _ = (Fintype.card ι * C) * ‖g σ‖ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
  have hg₁ : ‖g s₁‖ ≤ 0 := by
    have : g s₁ = 0 := funext fun k ↦
      (mem_dualAnnihilator φ).1 hφ _ (subset_span ⟨k, rfl⟩)
    rw [this, norm_zero]
  have h := norm_le_gronwallBound_of_norm_derivWithin_le left_mem_uIcc
    (fun σ hσ ↦ (hg σ hσ).hasDerivWithinAt) hg₁ hbound s₂ right_mem_uIcc
  rw [gronwallBound_ε0_δ0, norm_le_zero_iff] at h
  exact congrFun h i

/-- **Pulled-back generators span a fixed subspace.** Let `X` be a `C¹` vector field with maximal
flow `φ`, and let `Y₁, …, Yₙ` be vector fields differentiable at the points of a set `W`, whose
Lie brackets with `X` there are combinations `[X, Yᵢ] = ∑ₖ cᵢₖ Yₖ` with coefficients continuous on
`W`. If the trajectory of `x` is defined and lies in `W` at all times between `s₁` and `s₂`, then
the pullbacks `(φₛ^* Yᵢ)ₓ` span the same subspace of the tangent space at `x` for `s = s₁` and for
`s = s₂`. -/
theorem span_mpullback_flowOf_eq_of_mlieBracket_eq_sum (hX : CMDiff 1 (T% X))
    {ι : Type*} [Fintype ι] {Y : ι → (x : M) → TangentSpace I x} {c : ι → ι → M → ℝ} {W : Set M}
    (hY : ∀ i, ∀ y ∈ W, MDiffAt (T% (Y i)) y) (hc : ∀ i k, ContinuousOn (c i k) W)
    (hXY : ∀ i, ∀ y ∈ W, mlieBracket I X (Y i) y = ∑ k, c i k y • Y k y) {s₁ s₂ : ℝ}
    (hseg : ∀ σ ∈ uIcc s₁ s₂, (σ, x) ∈ flowDomain X ∧ flowOf X σ x ∈ W) :
    span ℝ (range fun i ↦ mpullback I I (flowOf X s₂) (Y i) x) =
      span ℝ (range fun i ↦ mpullback I I (flowOf X s₁) (Y i) x) :=
  le_antisymm (span_mpullback_flowOf_le_of_mlieBracket_eq_sum hX hY hc hXY hseg)
    (span_mpullback_flowOf_le_of_mlieBracket_eq_sum hX hY hc hXY (uIcc_comm s₁ s₂ ▸ hseg))

/-- **Flows preserving a distribution spanned by vector fields.** Let `X` be a `C¹` vector field
with maximal flow `φ`, and let `D` be a family of subspaces of the tangent spaces such that near
every point `D` is spanned by finitely many vector fields `Y₁, …, Yₙ`, differentiable there, whose
Lie brackets with `X` are combinations `[X, Yᵢ] = ∑ₖ cᵢₖ Yₖ` with continuous coefficients. Then
`dφₜ (D x) = D (φₜ x)` wherever `φₜ x` is defined. The dimension of `D` may vary, and `X` need not
be complete. -/
theorem map_mfderiv_flowOf_eq_of_mlieBracket_eq_sum (hX : CMDiff 1 (T% X))
    {D : (x : M) → Submodule ℝ (TangentSpace I x)}
    (hD : ∀ y, ∃ W ∈ 𝓝 y, ∃ (n : ℕ) (Y : Fin n → (x : M) → TangentSpace I x)
      (c : Fin n → Fin n → M → ℝ), (∀ i, ∀ y ∈ W, MDiffAt (T% (Y i)) y) ∧
      (∀ i k, ContinuousOn (c i k) W) ∧ (∀ y ∈ W, D y = span ℝ (range fun i ↦ Y i y)) ∧
      ∀ i, ∀ y ∈ W, mlieBracket I X (Y i) y = ∑ k, c i k y • Y k y)
    {t : ℝ} (ht : (t, x) ∈ flowDomain X) :
    (D x).map (mfderiv I I (flowOf X t) x : TangentSpace I x →ₗ[ℝ] _) = D (flowOf X t x) := by
  have : IsManifold I 1 M := .of_le (n := 2) (by norm_num)
  -- The preimage `Q s` of `D (φₛ x)` under `dφₛ` is spanned by the pulled-back generators.
  let Q : ℝ → Submodule ℝ (TangentSpace I x) := fun s ↦
    (D (flowOf X s x)).comap (mfderiv I I (flowOf X s) x : TangentSpace I x →ₗ[ℝ] _)
  have hQ {s : ℝ} {n : ℕ} {Y : Fin n → (x : M) → TangentSpace I x} {W : Set M}
      (hs : (s, x) ∈ flowDomain X) (hsW : flowOf X s x ∈ W)
      (hDW : ∀ y ∈ W, D y = span ℝ (range fun i ↦ Y i y)) :
      Q s = span ℝ (range fun i ↦ mpullback I I (flowOf X s) (Y i) x) := by
    have hinv := isInvertible_mfderiv_flowOf hX hs
    simp only [Q]
    ext v
    rw [Submodule.mem_comap, hDW _ hsW, mem_span_range_iff_exists_fun,
      mem_span_range_iff_exists_fun]
    simp only [mpullback_apply, ContinuousLinearMap.coe_coe]
    refine exists_congr fun a ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [← hinv.inverse_apply_self v, ← h, map_sum]
      simp only [map_smul]
    · rw [← h, map_sum]
      simp only [map_smul, hinv.self_apply_inverse]
  -- `Q` is locally constant on the interval of times at which the flow through `x` is defined.
  have hloc (s₁ : ℝ) (hs₁ : (s₁, x) ∈ flowDomain X) : ∀ᶠ s₂ in 𝓝 s₁, Q s₁ = Q s₂ := by
    obtain ⟨W, hW, n, Y, c, hY, hc, hDW, hXY⟩ := hD (flowOf X s₁ x)
    have hU : ∀ᶠ σ in 𝓝 s₁, (σ, x) ∈ flowDomain X ∧ flowOf X σ x ∈ W :=
      ((isOpen_setOf_mem_flowDomain hX continuous_id continuous_const).eventually_mem hs₁).and
        ((isMIntegralCurveAt_flowOf hX hs₁).hasMFDerivAt.continuousAt.eventually_mem hW)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hU
    filter_upwards [Metric.ball_mem_nhds s₁ hε] with s₂ hs₂
    have hseg : ∀ σ ∈ uIcc s₁ s₂, (σ, x) ∈ flowDomain X ∧ flowOf X σ x ∈ W := fun σ hσ ↦
      hball σ <| by
        rw [Metric.mem_ball, Real.dist_eq] at hs₂ ⊢
        exact (abs_sub_left_of_mem_uIcc hσ).trans_lt hs₂
    rw [hQ (hseg s₁ left_mem_uIcc).1 (hseg s₁ left_mem_uIcc).2 hDW,
      hQ (hseg s₂ right_mem_uIcc).1 (hseg s₂ right_mem_uIcc).2 hDW]
    exact (span_mpullback_flowOf_eq_of_mlieBracket_eq_sum hX hY hc hXY hseg).symm
  -- The interval of definition is connected, so `Q t = Q 0 = D x`.
  have hQt : Q 0 = Q t :=
    (ordConnected_setOf_mem_flowDomain X x).isPreconnected.induction₂' (fun a b ↦ Q a = Q b)
      (fun a ha ↦ ((hloc a ha).filter_mono nhdsWithin_le_nhds).mono fun _ hb ↦ ⟨hb, hb.symm⟩)
      (fun _ _ _ _ _ _ h₁ h₂ ↦ h₁.trans h₂) (mem_flowDomain_zero_of_mem ht) ht
  have hQ0 : Q 0 = D x := by
    simp only [Q]
    rw [show flowOf X 0 = id from funext (flowOf_zero X), mfderiv_id]
    ext v
    simp
  rw [← hQ0, hQt, map_comap_eq_of_surjective (isInvertible_mfderiv_flowOf hX ht).surjective]

end TauCeti
