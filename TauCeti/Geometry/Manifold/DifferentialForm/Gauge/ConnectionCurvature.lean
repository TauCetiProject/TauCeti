/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.YangMills.GaugeIdentities
public import TauCeti.Geometry.Manifold.DifferentialForm.Gauge.Curvature

/-!
# The curvature form of an algebra-valued one-form

For a one-form `A` on a manifold with values in a normed algebra `𝔸`, such as the continuous
endomorphisms of a normed space, this file defines the two-form `Ω = dA + A ∧ A`, the wedge being
taken with respect to the product of `𝔸`. No regularity of `A` is needed for the definition, and
the manifold and `𝔸` may be infinite-dimensional.

## Main definitions and results

* `TauCeti.RoughForm.connectionCurvature`: the two-form `Ω = dA + A ∧ A`.
* `TauCeti.RoughForm.connectionCurvature_apply`: `Ω(v, w) = dA(v, w) + [A(v), A(w)]`.
* `TauCeti.gaugeCurvature_val_eq_connectionCurvature`: for smooth `A` this is the curvature
  `dA + ½ [A ∧ A]` for the commutator bracket.
* `TauCeti.RoughForm.connectionCurvature_ofSubsingletonLIE_apply`: on a normed space it is the
  curvature `TauCeti.connectionCurvature` of `A` as a gauge potential, so that
  `Ω_x(v, w) = DA_x(v)(w) - DA_x(w)(v) + [A_x(v), A_x(w)]`.

## References

* J. Barzen, F. Leymann, *Mathematics of Spacetime: A Guided Tour Through The Underlying
  Differential Topology and Differential Geometry*,
  [arXiv:2606.02616](https://arxiv.org/abs/2606.02616), Lemma 24, for the coordinate formula on the
  tangent bundle.
-/

public section

noncomputable section

open scoped Manifold

namespace TauCeti

variable {E H M 𝔸 : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- The **curvature form** `Ω = dA + A ∧ A` of a one-form `A` with values in a normed algebra,
where the wedge is taken with respect to the product of the algebra. -/
def RoughForm.connectionCurvature (A : RoughForm I M 𝔸 1) : RoughForm I M 𝔸 2 :=
  mextDeriv A + A.wedgeWith (ContinuousLinearMap.mul ℝ 𝔸) A

theorem RoughForm.connectionCurvature_def (A : RoughForm I M 𝔸 1) :
    A.connectionCurvature = mextDeriv A + A.wedgeWith (ContinuousLinearMap.mul ℝ 𝔸) A :=
  (rfl)

/-- The curvature form on two tangent vectors: `Ω(v, w) = dA(v, w) + [A(v), A(w)]`. -/
theorem RoughForm.connectionCurvature_apply (A : RoughForm I M 𝔸 1) (x : M)
    (v w : TangentSpace I x) :
    A.connectionCurvature x ![v, w] = mextDeriv A x ![v, w] + ⁅A x ![v], A x ![w]⁆ := by
  rw [connectionCurvature_def, Pi.add_apply, _root_.add_apply, wedgeWith_apply_one_one,
    Ring.lie_def, ContinuousLinearMap.mul_apply', ContinuousLinearMap.mul_apply']

/-- The zero one-form is flat. -/
@[simp]
theorem RoughForm.connectionCurvature_zero :
    RoughForm.connectionCurvature (0 : RoughForm I M 𝔸 1) = 0 := by
  simp [connectionCurvature_def]

/-- For a smooth one-form with values in a normed algebra, the curvature form `dA + A ∧ A` is the
curvature `dA + ½ [A ∧ A]` for the commutator bracket. -/
theorem gaugeCurvature_val_eq_connectionCurvature [IsManifold I 2 M] {β : 𝔸 →L[ℝ] 𝔸 →L[ℝ] 𝔸}
    (hβ : ∀ a b, β a b = ⁅a, b⁆) (A : SmoothForm I M 𝔸 1) :
    (gaugeCurvature β A).val = RoughForm.connectionCurvature A.val := by
  ext x m
  have hm : m = ![m 0, m 1] := (FinVec.etaExpand_eq m).symm
  rw [hm, gaugeCurvature_val β (fun a b ↦ by rw [hβ, hβ, Ring.lie_def, Ring.lie_def, neg_sub]),
    RoughForm.connectionCurvature_apply, hβ]

/-- On a normed space, the curvature form `dA + A ∧ A` of a one-form `A` is the curvature of `A` as
a gauge potential. Its value on `v` and `w` is therefore
`DA_x(v)(w) - DA_x(w)(v) + [A_x(v), A_x(w)]`, by `TauCeti.connectionCurvature_apply`. Where `A` is
not differentiable, both sides use the value zero of the derivative. -/
theorem RoughForm.connectionCurvature_ofSubsingletonLIE_apply (A : E → E →L[ℝ] 𝔸) (x v w : E) :
    RoughForm.connectionCurvature (I := 𝓘(ℝ, E)) (M := E)
        (fun y ↦ ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := 𝔸)
          (0 : Fin 1) (A y)) x ![v, w] =
      TauCeti.connectionCurvature ℝ A x v w := by
  have hd : fderiv ℝ (fun y ↦ ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E)
      (F := 𝔸) (0 : Fin 1) (A y)) x = _ :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := 𝔸)
      (0 : Fin 1)).comp_fderiv
  have hA (u : E) : ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := 𝔸)
      (0 : Fin 1) (A x) ![u] = A x u := by simp
  refine (RoughForm.connectionCurvature_apply _ x v w).trans ?_
  refine (congrArg₂ (· + ·) ((DFunLike.congr_fun (mextDeriv_eq_extDeriv (F := 𝔸) _ x) _).trans
    (extDeriv_apply_pair x v w)) (congrArg₂ Bracket.bracket (hA v) (hA w))).trans ?_
  rw [hd, TauCeti.connectionCurvature_apply]
  simp

end TauCeti
