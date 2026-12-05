/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.ExteriorPower.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ExteriorDerivative

/-!
# The alternating sum of a covariant derivative of a two-form

The pointwise computation of the Dirac operator of the canonical spinor of an almost Kähler
four-manifold (`TauCeti.SeibergWitten.sum_ι_apply_eq_zero_of_twoVectorAlternatingSum_eq_zero`)
takes the covariant derivative `θ v = ∇_v ω` of the Kähler form `ω` as data, recorded by
two-vectors of a Euclidean space, and uses `dω = 0` through the vanishing of the alternating sum
`TauCeti.twoVectorAlternatingSum θ`. This file identifies that alternating sum with the exterior
derivative, for a real two-form, a torsion-free point of a connection on the tangent bundle such
as the Levi-Civita connection, and a map from the Euclidean space to the tangent space such as the
inverse of an orthonormal frame.

## Main results

* `CovariantDerivative.twoVectorAlternatingSum_eq_mextDeriv`: the alternating sum of the
  covariant derivative of a two-form, read through two-vectors, is its exterior derivative.

## References

* C. H. Taubes, *SW ⇒ Gr: From the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, §1(c) (the canonical connection and `D_{A₀} u₀ = 0`).
-/

public noncomputable section

open Bundle
open scoped ContDiff Manifold

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) {x : M}

/-- **The alternating sum of a covariant derivative of a two-form is its exterior derivative.**
Let `τ : V → T_x M` be a map from a Euclidean space, such as the inverse of an orthonormal frame,
and let `θ : V → ⋀²V` record the covariant derivative of a real two-form `φ` at a torsion-free
point: `⟪θ a, b ∧ c⟫ = (∇_{τ a} φ)(τ b, τ c)`. Then the alternating sum
`θ(a)(b, c) - θ(b)(a, c) + θ(c)(a, b)` (`TauCeti.twoVectorAlternatingSum`) is `dφ(τ a, τ b, τ c)`.
In particular it vanishes when `φ` is closed, such as the Kähler form of an almost Kähler
manifold with `∇` the Levi-Civita connection. -/
theorem twoVectorAlternatingSum_eq_mextDeriv {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (ht : cov.torsion x = 0)
    {φ : TauCeti.RoughForm I M ℝ 2}
    (hφ : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] ℝ) y (φ y)) x)
    (τ : V → TangentSpace I x) {θ : V → ⋀[ℝ]^2 V}
    (hθ : ∀ a b c, inner ℝ (θ a) (exteriorPower.ιMulti ℝ 2 ![b, c]) =
      cov.continuousAlternatingMap (Fin 2) (trivial ℝ) φ x (τ a) ![τ b, τ c])
    (a b c : V) :
    TauCeti.twoVectorAlternatingSum θ a b c = TauCeti.mextDeriv φ x ![τ a, τ b, τ c] := by
  rw [TauCeti.twoVectorAlternatingSum_def, hθ, hθ, hθ,
    cov.mextDeriv_apply_two_of_torsion_eq_zero ht hφ]

end CovariantDerivative
