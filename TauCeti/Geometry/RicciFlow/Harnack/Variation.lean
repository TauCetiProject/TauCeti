/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.BilinearTensor.Variation
public import TauCeti.Geometry.RicciFlow.Harnack.ThreeTensor
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap

/-!
# Variation of Hamilton's three-tensor

The derivative of the antisymmetrized covariant Ricci derivative follows from the bilinear
tensor variation formula. For a torsion-free family, the connection velocity is symmetric,
and the terms from the antisymmetrized slots cancel.

## References

* B. Chow et al., *The Ricci Flow: Techniques and Applications, Part II*, §15.4, Lemma 15.18.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle Filter
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {cov : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)}
  [∀ s, CovariantDerivative.ContMDiffCovariantDerivative (cov s) ∞]
  {h : (y : M) → TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ}
  {t : ℝ} {x : M}

/-- For a family of torsion-free connections, Hamilton's three-tensor has variation
`(∇_u h)(v,w) - (∇_v h)(u,w) - Ric(v,A(u,w)) + Ric(u,A(v,w))`,
where `h` is the Ricci variation and `A(u,w) = A x w u` is the connection velocity
in direction `u` acting on `w`.
The correction involving the first two slots cancels by torsion-freeness. -/
theorem hasDerivAt_harnackP_of_hasDerivAt_difference
    (hreg : ContMDiffAt (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 2
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) q.2
          ((cov q.1).ricciTensor q.2).toContinuousBilinearMap) (t, x))
    (hh : ∀ᶠ y in 𝓝 x, ∀ a c, HasDerivAt (fun s ↦ (cov s).ricciTensor y a c) (h y a c) t)
    {A : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] TangentSpace I y}
    (hA : HasDerivAt (fun s ↦ (cov s).difference (cov t) x) (A x) t)
    (hcov : ∀ᶠ s in 𝓝 t, (cov s).IsTorsionFree) (u v w : TangentSpace I x) :
    HasDerivAt (fun s ↦ (cov s).harnackP x u v w)
      ((cov t).derivBilinearTensor h x v w u - (cov t).derivBilinearTensor h x u w v -
        (cov t).ricciTensor x v (A x w u) + (cov t).ricciTensor x u (A x w v)) t := by
  have hh' : ∀ᶠ y in 𝓝 x, ∀ a c, HasDerivAt
      (fun s ↦ ((cov s).ricciTensor y).toContinuousBilinearMap a c) (h y a c) t := by
    simpa only [LinearMap.toContinuousBilinearMap_apply] using hh
  have h₁ := hasDerivAt_derivBilinearTensor_of_hasDerivAt_difference hreg hh' hA v w u
  have h₂ := hasDerivAt_derivBilinearTensor_of_hasDerivAt_difference hreg hh' hA u w v
  have hsymm : A x u v = A x v u := by
    have hder := (TauCeti.hasDerivAt_clm_apply₂ (F := E) (F' := E) (G := E)).mp hA
    exact ((hder u v).congr_of_eventuallyEq (hcov.mono fun s hs ↦
      hs.difference_apply_comm hcov.self_of_nhds x v u)).unique (hder v u)
  have hdiff := h₁.sub h₂
  refine (hdiff.congr_of_eventuallyEq (.of_forall fun s ↦ ?_)).congr_deriv ?_
  · simp only [(cov s).harnackP_def, (cov s).derivRicciTensor_def, Pi.sub_apply]
  · simp only [LinearMap.toContinuousBilinearMap_apply, hsymm]
    ring

end TauCeti.Manifold
