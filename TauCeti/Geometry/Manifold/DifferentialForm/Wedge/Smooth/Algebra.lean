/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.MapCoeff
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.TwoForm

/-!
# Wedge powers and traces of algebra-valued one-forms

Let `a` be a smooth one-form with values in a normed algebra `𝔸`, for instance a matrix-valued
one-form, and write `a ∧ a` for the wedge along the multiplication of `𝔸`. The wedge of `a` with
itself along the commutator is `2 a ∧ a` (`TauCeti.SmoothForm.wedgeWith_commutator_self`), the
statement for smooth forms of `ContinuousAlternatingMap.bracketWedge_commutator_self_of_odd`.

Let `τ` be a trace on `𝔸`, a continuous linear map with `τ(xy) = τ(yx)`. The trace of a wedge is
graded cyclic, `τ(φ ∧ ψ) = (-1) ^ (k * l) τ(ψ ∧ φ)`
(`TauCeti.SmoothForm.mapCoeff_wedgeWith_mul_comm_apply`), and the three-form
`τ(a ∧ a ∧ a)` takes on three tangent vectors the value

`τ(a³)(u, v, w) = 3 τ(a(u) (a(v) a(w) - a(w) a(v)))`

(`TauCeti.SmoothForm.mapCoeff_wedgeWith_wedgeWith_self_apply`). Each cyclic permutation of the three
vectors gives the same trace, and the six permutations form two cyclic classes, of opposite sign.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter II (the bracket of Lie-algebra-valued one-forms and the structure equation).
-/

public section

open scoped Manifold ContDiff

namespace TauCeti.SmoothForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- For an algebra-valued one-form `a`, the wedge of `a` with itself along the commutator is twice
the wedge along the multiplication: `[a ∧ a] = 2 a ∧ a`. -/
theorem wedgeWith_commutator_self {μ : 𝔸 →L[ℝ] 𝔸 →L[ℝ] 𝔸} (hμ : ∀ x y, μ x y = x * y - y * x)
    (a : SmoothForm I M 𝔸 1) :
    wedgeWith μ a a = (2 : ℝ) • wedgeWith (.mul ℝ 𝔸) a a := by
  refine SmoothBundleForm.ext_eval₂ fun x v w ↦ ?_
  simp only [SmoothBundleForm.eval₂_apply, Submodule.coe_smul, Pi.smul_apply, _root_.smul_apply,
    wedgeWith_apply_one_one, hμ, ContinuousLinearMap.mul_apply']
  module

/-- **The trace of a wedge is graded cyclic**: for a trace `τ`, a `k`-form `φ` and an `l`-form `ψ`,
`τ(φ ∧ ψ) = (-1) ^ (k * l) τ(ψ ∧ φ)`. -/
theorem mapCoeff_wedgeWith_mul_comm_apply {k l : ℕ} (τ : 𝔸 →L[ℝ] W)
    (hτ : ∀ x y, τ (x * y) = τ (y * x)) (φ : SmoothForm I M 𝔸 k) (ψ : SmoothForm I M 𝔸 l) (x : M)
    (v : Fin (k + l) → TangentSpace I x) :
    (mapCoeff τ (wedgeWith (.mul ℝ 𝔸) φ ψ)).val x v =
      (-1 : ℝ) ^ (k * l) •
        (mapCoeff τ (wedgeWith (.mul ℝ 𝔸) ψ φ)).val x (v ∘ Fin.cast (Nat.add_comm l k)) := by
  rw [mapCoeff_wedgeWith_eq_postcomp, mapCoeff_wedgeWith_eq_postcomp]
  exact wedgeWith_comm _ (fun a b ↦ by simpa using hτ a b) φ ψ x v

/-- **The trace of the cube of an algebra-valued one-form.** For a trace `τ`,
`τ(a ∧ a ∧ a)(u, v, w) = 3 τ(a(u) (a(v) a(w) - a(w) a(v)))`. -/
theorem mapCoeff_wedgeWith_wedgeWith_self_apply (τ : 𝔸 →L[ℝ] W) (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (a : SmoothForm I M 𝔸 1) (x : M) (u v w : TangentSpace I x) :
    (mapCoeff τ (wedgeWith (.mul ℝ 𝔸) (wedgeWith (.mul ℝ 𝔸) a a) a)).val x ![u, v, w] =
      (3 : ℝ) • τ (a.val x ![u] * (a.val x ![v] * a.val x ![w] - a.val x ![w] * a.val x ![v])) := by
  rw [coe_mapCoeff, RoughForm.mapCoeff_apply, wedgeWith_apply_two_one, wedgeWith_apply_one_one,
    wedgeWith_apply_one_one, wedgeWith_apply_one_one]
  -- The values of `a` are taken in `𝔸`, the fibre of the trivial bundle.
  set A : 𝔸 := a.val x ![u]
  set B : 𝔸 := a.val x ![v]
  set C : 𝔸 := a.val x ![w]
  simp only [ContinuousLinearMap.mul_apply']
  simp only [map_add, map_sub, sub_mul, mul_sub, mul_assoc]
  have h₁ (X Y Z : 𝔸) : τ (X * (Y * Z)) = τ (Y * (Z * X)) := by rw [hτ, mul_assoc]
  rw [h₁ B C A, h₁ C A B, h₁ C B A, h₁ B A C]
  module

end TauCeti.SmoothForm
