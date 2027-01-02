/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
public import Mathlib.Topology.VectorBundle.Riemannian
public import TauCeti.Analysis.InnerProductSpace.TwoDim
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.SecondCovariantDerivative
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Basic
public import TauCeti.LinearAlgebra.Complex.LinearPart
import TauCeti.Analysis.Normed.Operator.AntilinearPart
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# The antilinear part of a covariant derivative

Let `V` be a real vector bundle with a field `J` of complex structures and a covariant
derivative `∇`, over a manifold `M` with an almost complex structure `j`. The `j`-antilinear part
of the covariant derivative of a section `α` is

`∂bar_∇ α = (∇α + J ∇α ∘ j) / 2`

(`CovariantDerivative.covariantDBar`), pointwise the complex-antilinear part
`TauCeti.complexAntilinearPart` of `∇α` (`CovariantDerivative.toLinearMap_covariantDBar`).
Where `J² = -1` it is antilinear, `∂bar_∇ α (j v) = -J ∂bar_∇ α (v)`
(`CovariantDerivative.covariantDBar_apply_apply`), and the derivative along `j v` is
`∇_{j v} α = J ∇_v α - 2 J ∂bar_∇ α (v)`
(`CovariantDerivative.covariantDerivative_apply_eq_sub_covariantDBar`). So the remaining part
`∂_∇ α = ∇α - ∂bar_∇ α` is complex linear
(`CovariantDerivative.isComplexLinear_covariantDerivative_sub_covariantDBar`), and `|∂_∇ α| ≤ |∇α|`
where `j` and `J` are isometric
(`CovariantDerivative.norm_covariantDerivative_sub_covariantDBar_le`). Where `J` does not
increase norms, bounds on `∇α` and `∂bar_∇ α` show that `∇α` is nearly complex linear on pairs of
vectors `(v, v')` with `v'` near `j v`
(`CovariantDerivative.norm_covariantDerivative_add_le_of_norm_covariantDBar_le`). Where `J` is
skew-adjoint with `J² = -1`, the coordinate of `∂bar_∇ α (v)` in the frame `(e, J e)` of a vector
`e` is `(z(∇_v α) + i z(∇_{j v} α)) / 2`, for the coordinate `z = ⟪e, ·⟫ + i ⟪J e, ·⟫`
(`CovariantDerivative.frameCoordCLM_covariantDBar_apply`).
Where `J` is only skew-adjoint,
`⟪J ∇_v α, ∇_{j v} α⟫ = |∂_v α|² - |∂bar_v α|²`
(`CovariantDerivative.inner_apply_covariantDerivative_apply`).

For a smooth section `α` and a smooth field `J`, `∂bar_∇ α` is a smooth section of `Hom(TM, V)`
(`CovariantDerivative.contMDiff_covariantDBar`). Given a connection `∇ᵀ` on the tangent bundle,
its covariant derivative is expressed through the second covariant derivative `∇²α` of `α`:

`(∇_u ∂bar_∇ α)(w) = (∇²α(u, w) + (∇_u J)(∇_{j w} α) + J ∇²α(u, j w) + J ∇_{(∇_u j) w} α) / 2`

(`CovariantDerivative.hom_covariantDBar_apply`). Where `J` is parallel with `J² = -1`, this gives
the second covariant derivative in a `j`-rotated direction,
`∇²α(u, j w) = J ∇²α(u, w) - 2 J (∇_u ∂bar_∇ α)(w) - ∇_{(∇_u j) w} α`
(`CovariantDerivative.secondCovariantDerivative_apply_apply_eq_sub_covariantDBar`).
No integrability of `j` is assumed, only the norm bounds, the frame coordinate and the inner
product identity use metrics, and only the identity for `∇²α(u, j w)` uses the compatibility of `∇`
with `J`.
-/

public section

open Bundle
open scoped ContDiff InnerProductSpace Manifold

noncomputable section

namespace CovariantDerivative

section Basic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)] [FiberBundle F V]
  (cov : CovariantDerivative I F V) (J : Π x : M, V x →L[ℝ] V x)
  (j : TauCeti.SmoothAlmostComplexStructure I M)

/-- The `j`-antilinear part `∂bar_∇ α = (∇α + J ∇α ∘ j) / 2` of the covariant derivative of a
section `α` of a bundle with a field `J` of complex structures, over a manifold with an almost
complex structure `j`. -/
def covariantDBar (α : Π x : M, V x) (x : M) : TangentSpace I x →L[ℝ] V x :=
  (j.toEndomorphism x).antilinearPart (J x) (cov α x)

/-- `∂bar_∇ α` evaluated on a vector. -/
@[simp]
theorem covariantDBar_apply (α : Π x : M, V x) (x : M) (v : TangentSpace I x) :
    cov.covariantDBar J j α x v = (2⁻¹ : ℝ) • (cov α x v + J x (cov α x (j x v))) := by
  simp [covariantDBar, ContinuousLinearMap.antilinearPart_apply]

/-- Pointwise, `∂bar_∇ α` is the complex-antilinear part `TauCeti.complexAntilinearPart` of
`∇α` for `j` and `J`. -/
theorem toLinearMap_covariantDBar (α : Π x : M, V x) (x : M) :
    (cov.covariantDBar J j α x).toLinearMap = TauCeti.complexAntilinearPart
      (j.toEndomorphism x).toLinearMap (J x).toLinearMap (cov α x).toLinearMap := by
  rw [covariantDBar, ContinuousLinearMap.toLinearMap_antilinearPart]

/-- `∂bar_∇ α` is antilinear: `∂bar_∇ α (j v) = -J ∂bar_∇ α (v)`. -/
theorem covariantDBar_apply_apply (α : Π x : M, V x) {x : M} (hJ : ∀ a, J x (J x a) = -a)
    (v : TangentSpace I x) :
    cov.covariantDBar J j α x (j x v) = -J x (cov.covariantDBar J j α x v) := by
  have h := TauCeti.isComplexAntilinear_complexAntilinearPart
    (j.almostComplexStructureAt x).square_neg (J' := (J x).toLinearMap) (LinearMap.ext hJ)
    (cov α x).toLinearMap
  rw [j.almostComplexStructureAt_toLinearMap, ← toLinearMap_covariantDBar] at h
  exact h.apply v

/-- Where `J² = -1`, the derivative along `j v` is determined by the derivative along `v` and
`∂bar_∇ α`: `∇_{j v} α = J ∇_v α - 2 J ∂bar_∇ α (v)`. -/
theorem covariantDerivative_apply_eq_sub_covariantDBar (α : Π x : M, V x) {x : M}
    (hJ : ∀ a, J x (J x a) = -a) (v : TangentSpace I x) :
    cov α x (j x v) = J x (cov α x v) - (2 : ℝ) • J x (cov.covariantDBar J j α x v) := by
  rw [covariantDBar_apply, map_smul, map_add, hJ]
  module

/-- The `j`-linear part `∂_∇ α = ∇α - ∂bar_∇ α` of the covariant derivative is complex linear:
`∂_∇ α (j v) = J ∂_∇ α (v)`. -/
theorem isComplexLinear_covariantDerivative_sub_covariantDBar (α : Π x : M, V x) {x : M}
    (hJ : ∀ a, J x (J x a) = -a) :
    TauCeti.IsComplexLinear (j.toEndomorphism x).toLinearMap (J x).toLinearMap
      (cov α x - cov.covariantDBar J j α x).toLinearMap := by
  refine TauCeti.isComplexLinear_of_apply fun v ↦ ?_
  simp only [ContinuousLinearMap.coe_coe, sub_apply]
  rw [cov.covariantDerivative_apply_eq_sub_covariantDBar J j α hJ,
    cov.covariantDBar_apply_apply J j α hJ, map_sub]
  module

/-- Where `j` and `J` preserve the norms, `|∂_∇ α| ≤ |∇α|` for the `j`-linear part
`∂_∇ α = ∇α - ∂bar_∇ α` of the covariant derivative, since
`∂_∇ α (v) = (∇_v α - J ∇_{j v} α) / 2`. -/
theorem norm_covariantDerivative_sub_covariantDBar_le
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] (α : Π x : M, V x) {x : M}
    (hj : ∀ v : TangentSpace I x, ‖j x v‖ = ‖v‖) (hJ : ∀ a, ‖J x a‖ = ‖a‖) :
    ‖cov α x - cov.covariantDBar J j α x‖ ≤ ‖cov α x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (ContinuousLinearMap.opNorm_nonneg _) fun v ↦ ?_
  have h : (cov α x - cov.covariantDBar J j α x) v =
      (2⁻¹ : ℝ) • (cov α x v - J x (cov α x (j x v))) := by
    rw [sub_apply, covariantDBar_apply]
    module
  have h₁ := norm_sub_le (cov α x v) (J x (cov α x (j x v)))
  have h₂ := (cov α x).le_opNorm v
  have h₃ := (cov α x).le_opNorm (j x v)
  rw [hJ] at h₁
  rw [hj] at h₃
  rw [h, norm_smul, Real.norm_of_nonneg (by positivity)]
  linarith

/-- If `∇α` and `∂bar_∇ α` are bounded at a point where `J` does not increase norms, `∇α` is complex
linear up to a small error on tangent vectors `v` and `v'` with `v'` near `j v`, since
`∇_v α + J ∇_{v'} α = J ∇_{v' - j v} α + 2 ∂bar_∇ α (v)`. -/
theorem norm_covariantDerivative_add_le_of_norm_covariantDBar_le
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] (α : Π x : M, V x) {x : M}
    (hJ : ∀ a, ‖J x a‖ ≤ ‖a‖) {A B a c : ℝ} (hA : ‖cov α x‖ ≤ A)
    (hB : ‖cov.covariantDBar J j α x‖ ≤ B) {v v' : TangentSpace I x} (hv : ‖v‖ ≤ a)
    (hv' : ‖v' - j x v‖ ≤ c) :
    ‖cov α x v + J x (cov α x v')‖ ≤ A * c + 2 * B * a := by
  have hsplit : cov α x v + J x (cov α x v') =
      J x (cov α x (v' - j x v)) + (2 : ℝ) • cov.covariantDBar J j α x v := by
    rw [covariantDBar_apply, map_sub, map_sub]
    module
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (hJ _).trans ((cov α x).le_of_opNorm_le_of_le hA hv')
  · rw [norm_smul, Real.norm_ofNat, mul_assoc]
    gcongr
    exact (cov.covariantDBar J j α x).le_of_opNorm_le_of_le hB hv

end Basic

section Inner

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)] [FiberBundle F V]
  (cov : CovariantDerivative I F V) (J : Π x : M, V x →L[ℝ] V x)
  (j : TauCeti.SmoothAlmostComplexStructure I M)

/-- **The frame coordinate of `∂bar_∇ α`.** Where `J` is skew-adjoint with `J² = -1`, the coordinate
of `∂bar_∇ α (v)` in a vector `e` of the fibre is `(z(∇_v α) + i z(∇_{j v} α)) / 2`, where
`z = ⟪e, ·⟫ + i ⟪J e, ·⟫` is the coordinate in `e`. -/
theorem frameCoordCLM_covariantDBar_apply (α : Π x : M, V x) {x : M}
    (hJs : ∀ a b, inner ℝ (J x a) b = -inner ℝ a (J x b)) (hJ : ∀ a, J x (J x a) = -a) (e : V x)
    (v : TangentSpace I x) :
    TauCeti.frameCoordCLM (J x) e (cov.covariantDBar J j α x v) =
      (TauCeti.frameCoordCLM (J x) e (cov α x v) +
        Complex.I * TauCeti.frameCoordCLM (J x) e (cov α x (j x v))) / 2 := by
  simp only [covariantDBar_apply, map_smul, map_add, TauCeti.frameCoordCLM_apply,
    TauCeti.frameCoord_apply_right hJs hJ, Complex.real_smul]
  push_cast
  ring

/-- On a complex line `(v, j v)` of the base, at a point where `J` is skew-adjoint,
`⟪J ∇_v α, ∇_{j v} α⟫ = |∂_v α|² - |∂bar_v α|²`, where `∂_∇ α = ∇α - ∂bar_∇ α`. The identity does
not use `J² = -1`. -/
theorem inner_apply_covariantDerivative_apply (α : Π x : M, V x) {x : M}
    (hJ : ∀ a b, ⟪J x a, b⟫_ℝ = -⟪a, J x b⟫_ℝ) (v : TangentSpace I x) :
    ⟪J x (cov α x v), cov α x (j x v)⟫_ℝ =
      ‖cov α x v - cov.covariantDBar J j α x v‖ ^ 2 - ‖cov.covariantDBar J j α x v‖ ^ 2 := by
  rw [norm_sub_sq_real, covariantDBar_apply, real_inner_smul_right, inner_add_right,
    real_inner_self_eq_norm_sq, hJ]
  ring

end Inner

section Derivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)] [FiberBundle F V]
  [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  (cov : CovariantDerivative I F V) [ContMDiffCovariantDerivative cov ∞]
  (covT : CovariantDerivative I E (TangentSpace I : M → Type _))
  {J : Π x : M, V x →L[ℝ] V x} (j : TauCeti.SmoothAlmostComplexStructure I M)
  {α : Π x : M, V x}

omit [FiniteDimensional ℝ E] [T2Space M] [FiniteDimensional ℝ F]
  [ContMDiffVectorBundle ∞ F V I] in
/-- For a smooth field `J` and a smooth section `α`, `∂bar_∇ α` is a smooth section of
`Hom(TM, V)`. -/
theorem contMDiff_covariantDBar
    (hJ : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun y ↦ V y →L[ℝ] V y) x (J x)))
    (hα : CMDiff ∞ (T% α)) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] F)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] F) (E := fun y ↦ TangentSpace I y →L[ℝ] V y) x
        (cov.covariantDBar J j α x)) := by
  have hD := cov.contMDiff_covariantDerivative (n := ∞) (by simpa using hα)
  simp only [covariantDBar, ContinuousLinearMap.antilinearPart_def]
  exact (hD.add_section (hJ.clm_bundle_comp (hD.clm_bundle_comp
    j.toEndomorphism.contMDiff))).const_smul_section

/-- **The covariant derivative of `∂bar_∇ α`.** For a connection `∇ᵀ` on the tangent bundle, a
smooth section `α` and a smooth field `J`, the covariant derivative of
`∂bar_∇ α`, a section of `Hom(TM, V)`, is

`(∇_u ∂bar_∇ α)(w) = (∇²α(u, w) + (∇_u J)(∇_{j w} α) + J ∇²α(u, j w) + J ∇_{(∇_u j) w} α) / 2`,

where `∇²α` is the second covariant derivative built with `∇ᵀ`. -/
theorem hom_covariantDBar_apply
    (hJ : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun y ↦ V y →L[ℝ] V y) x (J x)))
    (hα : CMDiff ∞ (T% α)) (x : M) (u w : TangentSpace I x) :
    covT.hom cov (cov.covariantDBar J j α) x u w = (2⁻¹ : ℝ) •
      (cov.secondCovariantDerivative covT α x u w + cov.hom cov J x u (cov α x (j x w)) +
        J x (cov.secondCovariantDerivative covT α x u (j x w)) +
        J x (cov α x (covT.hom covT j.toEndomorphism x u w))) := by
  obtain ⟨W, hW, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ w
  have hα1 : CMDiff (∞ + 1) (T% α) := by simpa using hα
  have hjW : CMDiff ∞ (T% (fun y ↦ j y (W y))) := j.contMDiff_apply hW
  have hs₁ : CMDiff ∞ (T% (fun y ↦ cov α y (W y))) := cov.contMDiff_apply hW hα1
  have hs₂ : CMDiff ∞ (T% (fun y ↦ cov α y (j y (W y)))) := cov.contMDiff_apply hjW hα1
  have hJx : MDiffAt (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun y ↦ V y →L[ℝ] V y) y (J y))
      x := (hJ x).mdifferentiableAt (by simp)
  have hJs₂ : MDiffAt (T% (fun y ↦ J y (cov α y (j y (W y))))) x :=
    hJx.clm_bundle_apply (hs₂.mdifferentiableAt (by simp))
  have hθW : (fun y ↦ cov.covariantDBar J j α y (W y)) =
      (2⁻¹ : ℝ) • ((fun y ↦ cov α y (W y)) + fun y ↦ J y (cov α y (j y (W y)))) := by
    funext y
    simp [covariantDBar_apply]
  rw [hom_apply covT cov ((cov.contMDiff_covariantDBar j hJ hα x).mdifferentiableAt (by simp))
      (hW.mdifferentiableAt (by simp)) u, hθW,
    cov.isCovariantDerivativeOnUniv.smul_const _
      (mdifferentiableAt_add_section (hs₁.mdifferentiableAt (by simp)) hJs₂),
    cov.isCovariantDerivativeOnUniv.add (hs₁.mdifferentiableAt (by simp)) hJs₂]
  rw [smul_apply, add_apply,
    covariantDerivative_clm_apply cov cov hJx (hs₂.mdifferentiableAt (by simp)),
    secondCovariantDerivative_apply cov covT hα x hW u,
    secondCovariantDerivative_apply cov covT hα x hjW u,
    covariantDerivative_clm_apply covT covT (j.mdifferentiableAt_toEndomorphism x)
      (hW.mdifferentiableAt (by simp)) u, covariantDBar_apply]
  simp only [map_add, map_sub, smul_add, smul_sub]
  abel

/-- **The second covariant derivative in a `j`-rotated direction.** For a smooth field `J` that is
parallel at `x` with `J² = -1` there, a smooth section `α` and any connection `∇ᵀ` on the tangent
bundle,

`∇²α(u, j w) = J ∇²α(u, w) - 2 J (∇_u ∂bar_∇ α)(w) - ∇_{(∇_u j) w} α`,

where `∇²α` is built with `∇ᵀ` and `∇_u j` is the derivative of `j` for `∇ᵀ`. -/
theorem secondCovariantDerivative_apply_apply_eq_sub_covariantDBar
    (hJ : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun y ↦ V y →L[ℝ] V y) x (J x)))
    (hα : CMDiff ∞ (T% α)) {x : M} (hpar : cov.hom cov J x = 0) (hsq : ∀ a, J x (J x a) = -a)
    (u w : TangentSpace I x) :
    cov.secondCovariantDerivative covT α x u (j x w) =
      J x (cov.secondCovariantDerivative covT α x u w) -
        (2 : ℝ) • J x (covT.hom cov (cov.covariantDBar J j α) x u w) -
        cov α x (covT.hom covT j.toEndomorphism x u w) := by
  rw [cov.hom_covariantDBar_apply covT j hJ hα x u w, hpar]
  simp only [zero_apply, add_zero, map_smul, map_add, hsq, smul_add, smul_neg, smul_smul]
  norm_num
  abel

end Derivative

end CovariantDerivative
