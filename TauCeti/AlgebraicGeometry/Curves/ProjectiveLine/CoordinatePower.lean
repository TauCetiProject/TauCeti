/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.ProjectiveLine.FiniteCover
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Power

/-!
# Coordinate powers of the projective line and the fields `k(xⁿ) ⊆ k(x)`

Over a field `k`, a dominant `k`-morphism from a regular proper curve to `ℙ¹_k` is determined by
the rational function it pulls the affine coordinate `x` back to
(`AlgebraicGeometry.Scheme.eq_homToProjectiveLine_iff`). This file identifies the morphisms
corresponding to powers of a rational function.

For a transcendental rational function `t` on a regular proper curve `X` and `n > 0`, the cover
`X ⟶ ℙ¹_k` defined by `tⁿ` is the cover defined by `t` followed by the coordinate power
`[x₀ : x₁] ↦ [x₀ⁿ : x₁ⁿ]` (`AlgebraicGeometry.Scheme.homToProjectiveLine_pow`). On `ℙ¹_k` itself
the cover defined by `x` is the identity, so the coordinate power is the cover defined by `xⁿ`
(`TauCeti.AlgebraicGeometry.projectiveLine.coordinatePower_eq_homToProjectiveLine`). Writing `y`
for the coordinate of the source and `x = yⁿ` for the pulled-back coordinate of the target, the
inclusion of function fields `k(x) ⊆ k(y)` with `yⁿ = x` thus corresponds to the coordinate power
`ℙ¹_k ⟶ ℙ¹_k`, whose degree `n` is `[k(y) : k(x)]`
(`TauCeti.AlgebraicGeometry.projectiveLine.finrank_fieldRange_functionFieldMap_coordinatePower`).
For `n = 2` the coordinate power is the squaring map `ℙ¹ → ℙ¹` corresponding to `k(x) ⊆ k(y)`
with `y² = x`, of degree `2`, in every characteristic.

## Main results

* `AlgebraicGeometry.Scheme.homToProjectiveLine_pow`: the cover defined by `tⁿ` is the cover
  defined by `t` followed by the `n`-th coordinate power.
* `TauCeti.AlgebraicGeometry.projectiveLine.homToProjectiveLine_coordinateFunction`: on `ℙ¹_k`,
  the cover defined by the affine coordinate is the identity.
* `TauCeti.AlgebraicGeometry.projectiveLine.eq_coordinatePower_iff`: a dominant `k`-endomorphism
  of `ℙ¹_k` is the `n`-th coordinate power exactly when it pulls `x` back to `xⁿ`.
* `TauCeti.AlgebraicGeometry.projectiveLine.coordinatePower_eq_homToProjectiveLine`: the `n`-th
  coordinate power is the cover of `ℙ¹_k` defined by `xⁿ`.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Section I.6.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Appendix B.
-/

public section

open CategoryTheory TauCeti TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [X.IsCurveOver k]
  [∀ y : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (y : X))]
  {t : X.functionField} (ht : Transcendental k t)

/-- **The cover defined by a power factors through a coordinate power**: for a transcendental
rational function `t` on a regular proper curve and `n > 0`, the morphism to `ℙ¹_k` pulling the
affine coordinate back to `tⁿ` is the morphism pulling it back to `t`, followed by the coordinate
power `[x₀ : x₁] ↦ [x₀ⁿ : x₁ⁿ]`. -/
theorem homToProjectiveLine_pow (n : ℕ) [NeZero n] :
    homToProjectiveLine (ht.pow (Nat.pos_of_neZero n)) =
      homToProjectiveLine ht ≫ projectiveLine.coordinatePower k n := by
  refine ((eq_homToProjectiveLine_iff _ _).mpr ?_).symm
  rw [Hom.functionFieldMap_comp, CommRingCat.comp_apply,
    projectiveLine.functionFieldMap_coordinatePower_coordinateFunction, map_pow,
    homToProjectiveLine_functionFieldMap_coordinateFunction]

end AlgebraicGeometry.Scheme

namespace TauCeti.AlgebraicGeometry.projectiveLine

open _root_.AlgebraicGeometry

variable (k : Type u) [Field k]

/-- **On the projective line, the cover defined by the affine coordinate is the identity.** -/
@[simp]
theorem homToProjectiveLine_coordinateFunction :
    Scheme.homToProjectiveLine (transcendental_coordinateFunction k) = 𝟙 (projectiveLine k) :=
  ((Scheme.eq_homToProjectiveLine_iff _ _).mpr (by simp)).symm

/-- **The coordinate power corresponds to `k(xⁿ) ⊆ k(x)`**: for `n > 0`, the `n`-th coordinate
power `[x₀ : x₁] ↦ [x₀ⁿ : x₁ⁿ]` of `ℙ¹_k` is the morphism to `ℙ¹_k` pulling the affine coordinate
back to `xⁿ`, the morphism induced by the embedding of function fields `x ↦ xⁿ`. -/
theorem coordinatePower_eq_homToProjectiveLine (n : ℕ) [NeZero n] :
    coordinatePower k n =
      Scheme.homToProjectiveLine
        ((transcendental_coordinateFunction k).pow (Nat.pos_of_neZero n)) := by
  rw [Scheme.homToProjectiveLine_pow (transcendental_coordinateFunction k),
    homToProjectiveLine_coordinateFunction, Category.id_comp]

/-- **A coordinate power is determined by its pullback of the affine coordinate**: for `n > 0`,
a dominant `k`-endomorphism of `ℙ¹_k` is the `n`-th coordinate power exactly when it pulls the
affine coordinate `x` back to `xⁿ`. -/
theorem eq_coordinatePower_iff (n : ℕ) [NeZero n] (f : projectiveLine k ⟶ projectiveLine k)
    [f.IsOver (Spec (.of k))] [IsDominant f] :
    f = coordinatePower k n ↔
      f.functionFieldMap (coordinateFunction k) = coordinateFunction k ^ n := by
  rw [coordinatePower_eq_homToProjectiveLine, Scheme.eq_homToProjectiveLine_iff]

end TauCeti.AlgebraicGeometry.projectiveLine
