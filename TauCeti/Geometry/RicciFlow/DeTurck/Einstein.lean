/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.DeTurck.Tensor
public import TauCeti.Geometry.RicciFlow.Einstein

/-!
# Einstein solutions to the Ricci–DeTurck equation

At a point `x` and a time `t` with `2 * c * t < 1`, the Einstein family `(1 - 2 c t) g₀`
satisfies the Ricci–DeTurck equation at `x` with background metric `g₀` if and only if
`Ric(g₀) = c g₀` at `x`.

## References

* Peter Topping, *Lectures on the Ricci Flow*, §5.2.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle CovariantDerivative
open scoped ContDiff Manifold

namespace Bundle.ContMDiffRiemannianMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  (g₀ : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
  {c t : ℝ}

/-- At a time `t` with `2 * c * t < 1`, the Einstein family satisfies the Ricci–DeTurck
equation at `x` if and only if `Ric(g₀) = c g₀` at `x`. -/
theorem hasDerivAt_inner_einsteinFlow_ricciDeTurck_iff (ht : 2 * c * t < 1) (x : M) :
    (∀ u v : TangentSpace I x, HasDerivAt (fun τ ↦ (g₀.einsteinFlow c τ).inner x u v)
      (((g₀.einsteinFlow c t).ricciDeTurckTensor g₀ x :
        TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) u v) t) ↔
    ∀ u v : TangentSpace I x, g₀.ricciTensor x u v = c * g₀.inner x u v := by
  have hvalue (u v : TangentSpace I x) :
      ((g₀.einsteinFlow c t).ricciDeTurckTensor g₀ x :
        TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) u v =
        -2 * (g₀.einsteinFlow c t).ricciTensor x u v := by
    rw [einsteinFlow_of_lt ht]
    exact g₀.ricciDeTurckTensor_rescale_const_apply (sub_pos.mpr ht) x u v
  simp only [hvalue, ricciTensor_def]
  rw [g₀.hasDerivAt_inner_einsteinFlow_iff ht]
  constructor
  · intro h u v
    exact congrArg (fun b ↦ b u v) h
  · intro h
    ext u v
    exact h u v

end Bundle.ContMDiffRiemannianMetric
