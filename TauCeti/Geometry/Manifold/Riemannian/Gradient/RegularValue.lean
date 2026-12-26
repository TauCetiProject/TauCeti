/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import TauCeti.Geometry.Manifold.RegularValue
public import Mathlib.Analysis.Normed.Module.Normalize
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Unit

/-!
# Gradients at regular points and regular values

At a regular point `x` of a function `f : M → ℝ`, the Riemannian gradient is nonzero
(`TauCeti.IsRegularPoint.mgradient_ne_zero`), so the derivative of `f` along it is
`df_x(grad f x) = |grad f x|² > 0`
(`TauCeti.IsRegularPoint.mvfderiv_apply_mgradient_pos`): `f` strictly increases along its gradient
there. Every scalar value is regular for a function with unit Riemannian gradient
(`TauCeti.Manifold.isRegularValue_of_unit_mgradient`).

Let `a` be a regular value of `f`. The unit gradient `grad f / |grad f|` has norm one on the level
set `f⁻¹(a)` (`TauCeti.IsRegularValue.norm_normalize_mgradient`), and it is smooth along every
smooth map with values in `f⁻¹(a)`
(`TauCeti.Manifold.contMDiff_normalize_mgradient_of_forall_eq`).
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Function Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti.Manifold

section Level

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (TangentSpace I : M → Type _)] {f : M → ℝ}

/-- A unit gradient makes every scalar value regular. -/
theorem isRegularValue_of_unit_mgradient
    (hunit : ∀ x, inner ℝ (mgradient I f x) (mgradient I f x) = 1) (c : ℝ) :
    IsRegularValue I 𝓘(ℝ) f c := by
  rw [isRegularValue_iff]
  intro x _
  rw [isRegularPoint_iff_mvfderiv_ne_zero]
  intro hz
  have h := mvfderiv_apply_mgradient (I := I) (f := f) (x := x)
  rw [hz, zero_apply, hunit] at h
  exact zero_ne_one h

/-- The gradient of `f` is nonzero at a regular point of `f`. -/
theorem _root_.TauCeti.IsRegularPoint.mgradient_ne_zero {x : M}
    (hx : IsRegularPoint I 𝓘(ℝ) f x) : mgradient I f x ≠ 0 := by
  rw [Ne, mgradient_eq_zero_iff]
  exact isRegularPoint_iff_mvfderiv_ne_zero.mp hx

/-- At a regular point `x` of `f`, the derivative of `f` along its gradient is positive:
`df_x(grad f x) = |grad f x|² > 0`. -/
theorem _root_.TauCeti.IsRegularPoint.mvfderiv_apply_mgradient_pos {x : M}
    (hx : IsRegularPoint I 𝓘(ℝ) f x) : 0 < mvfderiv I f x (mgradient I f x) := by
  rw [mvfderiv_apply_mgradient, real_inner_self_pos]
  exact hx.mgradient_ne_zero

/-- The unit gradient of `f` has norm one at every point where `f` takes a given regular value. -/
theorem _root_.TauCeti.IsRegularValue.norm_normalize_mgradient {a : ℝ}
    (hreg : IsRegularValue I 𝓘(ℝ) f a) {x : M} (hx : f x = a) :
    ‖NormedSpace.normalize (mgradient I f x)‖ = 1 :=
  NormedSpace.norm_normalize (hreg.isRegularPoint hx).mgradient_ne_zero

/-- For a `C^k` metric, the unit gradient of a `C^{k+1}` function `f` is `C^k` along every `C^k`
map `ι` with values in the level set of a regular value of `f`. -/
theorem contMDiff_normalize_mgradient_of_forall_eq {E' H' M' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M']
    [ChartedSpace H' M'] {k : ℕ∞ω} [IsManifold I (k + 1) M]
    [IsContMDiffRiemannianBundle I k E (fun x : M ↦ TangentSpace I x)] {ι : M' → M} {a : ℝ}
    (hι : ContMDiff I' I k ι) (hf : ContMDiff I 𝓘(ℝ) (k + 1) f)
    (hreg : IsRegularValue I 𝓘(ℝ) f a) (hlevel : ∀ y, f (ι y) = a) :
    ContMDiff I' I.tangent k fun y ↦
      (⟨ι y, NormedSpace.normalize (mgradient I f (ι y))⟩ : TangentBundle I M) := fun y ↦
  (contMDiffAt_normalize_mgradient (hf (ι y))
    (hreg.isRegularPoint (hlevel y)).mgradient_ne_zero).comp y (hι y)

end Level

end TauCeti.Manifold
