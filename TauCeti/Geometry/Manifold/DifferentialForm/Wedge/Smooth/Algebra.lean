/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.MapCoeff
import TauCeti.Analysis.Normed.Module.Alternating.Wedge.Commutator
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.TwoForm

/-!
# Wedge powers and traces of algebra-valued forms

Let `a` be a smooth form with values in a normed algebra `𝔸`, for instance a matrix-valued
one-form, and write `a ∧ a` for the wedge along the multiplication of `𝔸`. If `a` has odd degree,
the wedge of `a` with itself along the commutator is `2 a ∧ a`
(`TauCeti.SmoothForm.wedgeWith_commutator_self_of_odd`), the statement for smooth forms of
`ContinuousAlternatingMap.bracketWedge_commutator_self_of_odd`.

Let `τ` be a trace on `𝔸`, a continuous linear map with `τ(xy) = τ(yx)`. The trace of a wedge is
graded cyclic, `τ(φ ∧ ψ) = (-1) ^ (k * l) τ(ψ ∧ φ)`
(`TauCeti.SmoothForm.mapCoeff_wedgeWith_mul_comm_apply`). In particular a two-form and a one-form
commute under the trace (`TauCeti.SmoothForm.mapCoeff_wedgeWith_mul_comm_two_one`). For a one-form
`a` the three-form `τ(a ∧ a ∧ a)` takes on three tangent vectors the value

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

/-- For an algebra-valued form `a` of odd degree, the wedge of `a` with itself along the commutator
is twice the wedge along the multiplication: `[a ∧ a] = 2 a ∧ a`. -/
theorem wedgeWith_commutator_self_of_odd {k : ℕ} {μ : 𝔸 →L[ℝ] 𝔸 →L[ℝ] 𝔸}
    (hμ : ∀ x y, μ x y = x * y - y * x) (hk : Odd k) (a : SmoothForm I M 𝔸 k) :
    wedgeWith μ a a = (2 : ℝ) • wedgeWith (.mul ℝ 𝔸) a a := by
  obtain rfl : μ = .mul ℝ 𝔸 - (ContinuousLinearMap.mul ℝ 𝔸).flip := by
    ext x y
    simp [hμ]
  refine Subtype.ext <| funext fun x ↦ ?_
  rw [Submodule.coe_smul, Pi.smul_apply, coe_wedgeWith, coe_wedgeWith, RoughForm.wedgeWith_apply',
    RoughForm.wedgeWith_apply']
  -- The tangent spaces are the model space `E` by definition, and the pointwise formula uses its
  -- norm.
  have h (φ : E [⋀^Fin k]→L[ℝ] 𝔸) :=
    ContinuousAlternatingMap.bracketWedge_commutator_self_of_odd φ hk
  simp only [bracketWedge_def, ContinuousAlternatingMap.wedgeMul_def] at h
  exact h (a.val x)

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

/-- A two-form commutes with a one-form under a trace `τ`: `τ(φ ∧ ψ) = τ(ψ ∧ φ)`. -/
theorem mapCoeff_wedgeWith_mul_comm_two_one (τ : 𝔸 →L[ℝ] W) (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (φ : SmoothForm I M 𝔸 2) (ψ : SmoothForm I M 𝔸 1) :
    mapCoeff (k := 3) τ (wedgeWith (k := 2) (l := 1) (.mul ℝ 𝔸) φ ψ) =
      mapCoeff (k := 3) τ (wedgeWith (k := 1) (l := 2) (.mul ℝ 𝔸) ψ φ) := by
  refine SmoothBundleForm.ext fun x v ↦ ?_
  have h := mapCoeff_wedgeWith_mul_comm_apply (k := 2) (l := 1) τ hτ φ ψ x v
  -- The indices `Fin (1 + 2)` and `Fin (2 + 1)` are both `Fin 3`, and the cast is the identity.
  have hcast : v ∘ Fin.cast (Nat.add_comm 1 2) = v := funext fun i ↦ congrArg v (Fin.cast_eq_self i)
  rwa [mul_one, neg_one_sq, one_smul, hcast] at h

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
