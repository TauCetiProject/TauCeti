/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci.Endomorphism
import TauCeti.Geometry.Manifold.VectorBundle.ConstantRank
import TauCeti.Analysis.Normed.Operator.Splitting.KernelTransport

/-!
# Local frames and temporal transport of Ricci kernels

Raising a Ricci index with a nondegenerate metric does not change its kernel. When Ricci
nullity is locally constant, each null vector extends to a smooth local null section.
Along a time-dependent family of connections at a fixed point, nonincreasing nullity and
a derivative vanishing on the current kernel imply backward inclusion of the kernels.
The latter is a conditional result; it does not derive either hypothesis from Ricci flow.

## References

* B. Kleiner and J. Lott, *Notes on Perelman's papers*, Appendix A.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincare conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public section

open Bundle Filter Module Set
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

section Spatial

variable (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov ∞]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))

/-- Raising a Ricci index preserves its kernel. -/
theorem ker_ricciEndomorphism (x : M) :
    (cov.ricciEndomorphism g x).ker = (cov.ricciTensor x).toContinuousBilinearMap.ker := by
  rw [ricciEndomorphism_def, ContinuousLinearMap.toLinearMap_comp]
  exact LinearMap.ker_comp_of_ker_eq_bot _
    (LinearMap.ker_eq_bot.mpr (g.isStrong.isInvertible x).inverse.injective)

/-- A null vector extends to a smooth local null section wherever Ricci nullity is locally
constant. No sign or symmetry assumption on the Ricci tensor is needed. -/
theorem exists_contMDiffOn_ricci_null_section {x : M}
    (hdim : ∀ᶠ y in 𝓝 x, finrank ℝ (cov.ricciTensor y).toContinuousBilinearMap.ker =
      finrank ℝ (cov.ricciTensor x).toContinuousBilinearMap.ker)
    {v : TangentSpace I x} (hv : v ∈ (cov.ricciTensor x).toContinuousBilinearMap.ker) :
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ ∃ V : Π y : M, TangentSpace I y,
      CMDiff[U] ∞ (T% V) ∧ V x = v ∧
      ∀ y ∈ U, V y ∈ (cov.ricciTensor y).toContinuousBilinearMap.ker := by
  obtain ⟨S, hS, hSo, hx⟩ := mem_nhds_iff.mp hdim
  have hr (y : M) (hy : y ∈ S) : finrank ℝ (cov.ricciTensor y).toContinuousBilinearMap.range =
      finrank ℝ (cov.ricciTensor x).toContinuousBilinearMap.range := by
    have h₁ := LinearMap.finrank_range_add_finrank_ker
      (cov.ricciTensor y).toContinuousBilinearMap.toLinearMap
    have h₂ := LinearMap.finrank_range_add_finrank_ker
      (cov.ricciTensor x).toContinuousBilinearMap.toLinearMap
    rw [hS hy] at h₁
    have he : finrank ℝ (TangentSpace I y) = finrank ℝ (TangentSpace I x) := rfl
    omega
  obtain ⟨U, _, hU, hxU, X, hX, hXd⟩ :=
    exists_isSubbundleFrameOn_ker hSo cov.contMDiff_ricciTensor.contMDiffOn hr hx
  let c := (hX.basis hxU).equivFun ⟨v, hv⟩
  let V : Π y : M, TangentSpace I y := fun y ↦ ∑ i, c i • X i y
  refine ⟨U, hU, hxU, V, ?_, ?_, fun y hy ↦ ?_⟩
  · exact ContMDiffOn.sum_section fun i _ ↦ (hXd i).const_smul_section
  -- Unfold the chosen section to read its value from the frame's coordinate inverse.
  · change (∑ i, c i • X i x) = v
    rw [← hX.coe_basis_equivFun_symm hxU]
    exact congrArg Subtype.val ((hX.basis hxU).equivFun.symm_apply_apply ⟨v, hv⟩)
  · exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hX.apply_mem i hy)

end Spatial

section Temporal

variable {cov : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)}
  [∀ t, ContMDiffCovariantDerivative (cov t) ∞]
  [RiemannianBundle (TangentSpace I : M → Type _)] {a b : ℝ}

/-- The Ricci kernel of a time-dependent family of connections decreases by inclusion if its
dimension is nonincreasing and the derivative of every fixed Ricci pairing vanishes on current
null vectors. Time continuity suffices at the initial endpoint. -/
theorem ricciKernel_antitoneOn_of_derivative_apply_eq_zero (x : M)
    (hc : ContinuousOn (fun t ↦ ((cov t).ricciTensor x).toContinuousBilinearMap) (Icc a b))
    (hA : ∀ t ∈ Ioc a b, ∀ v w : TangentSpace I x,
      DifferentiableWithinAt ℝ (fun s ↦ (cov s).ricciTensor x v w) (Ioc a b) t)
    (hdim : AntitoneOn (fun t ↦ finrank ℝ ((cov t).ricciTensor x).toContinuousBilinearMap.ker)
      (Ioc a b))
    (hann : ∀ t ∈ Ioc a b, ∀ v : TangentSpace I x,
      (∀ w, (cov t).ricciTensor x v w = 0) →
      ∀ w, HasDerivWithinAt (fun s ↦ (cov s).ricciTensor x v w) 0 (Ioc a b) t) :
    AntitoneOn (fun t ↦ ((cov t).ricciTensor x).toContinuousBilinearMap.ker) (Icc a b) := by
  let A : ℝ → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
    fun t ↦ ((cov t).ricciTensor x).toContinuousBilinearMap
  refine ContinuousLinearMap.antitoneOn_ker_of_derivative_apply₂_eq_zero
    (A := A) hc hA hdim fun t ht v hv w ↦ ?_
  have hv₀ : A t v = 0 := hv
  exact hann t ht v (fun w ↦ by
    -- Use the continuous bilinear map bundled in `A` to apply its kernel equation.
    change A t v w = 0
    rw [hv₀]
    rfl) w

end Temporal

end CovariantDerivative
