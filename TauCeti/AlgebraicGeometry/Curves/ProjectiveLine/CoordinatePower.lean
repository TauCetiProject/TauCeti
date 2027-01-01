/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.ProjectiveLine.FiniteCover
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Power
import TauCeti.FieldTheory.RatFunc.PowerTower

/-!
# Coordinate powers of the projective line and the fields `k(xⁿ) ⊆ k(x)`

Over a field `k`, a dominant `k`-morphism from a regular proper curve to `ℙ¹_k` is determined by
the rational function it pulls the affine coordinate `x` back to
(`AlgebraicGeometry.Scheme.eq_homToProjectiveLine_iff`). This file identifies the morphisms
corresponding to powers of a rational function.

For a transcendental rational function `t` on a regular proper curve `X` and `n > 0`, the cover
`X ⟶ ℙ¹_k` defined by `tⁿ` is the cover defined by `t` followed by the coordinate power
`[x₀ : x₁] ↦ [x₀ⁿ : x₁ⁿ]` (`AlgebraicGeometry.Scheme.homToProjectiveLine_pow`). On `ℙ¹_k` itself
the cover defined by `x` is the identity
(`TauCeti.AlgebraicGeometry.projectiveLine.homToProjectiveLine_coordinateFunction`), so the
coordinate power is the cover defined by `xⁿ`
(`TauCeti.AlgebraicGeometry.projectiveLine.coordinatePower_eq_homToProjectiveLine`). Writing `y`
for the coordinate of the source and `x = yⁿ` for the pulled-back coordinate of the target, the
inclusion of function fields `k(x) ⊆ k(y)` with `yⁿ = x` thus corresponds to the coordinate power
`ℙ¹_k ⟶ ℙ¹_k`, whose degree `n` is `[k(y) : k(x)]`
(`TauCeti.AlgebraicGeometry.projectiveLine.finrank_fieldRange_functionFieldMap_coordinatePower`).
For `n = 2` the coordinate power is the squaring map `ℙ¹ → ℙ¹` corresponding to `k(x) ⊆ k(y)`
with `y² = x`, of degree `2`, in every characteristic. Over any domain `R`, a dominant
`R`-endomorphism of `ℙ¹_R` is the `n`-th coordinate power exactly when it pulls `x` back to `xⁿ`
(`TauCeti.AlgebraicGeometry.projectiveLine.eq_coordinatePower_iff`).

## Main results

* `AlgebraicGeometry.Scheme.homToProjectiveLine_pow`: the cover defined by `tⁿ` is the cover
  defined by `t` followed by the `n`-th coordinate power.
* `TauCeti.AlgebraicGeometry.projectiveLine.coordinatePower_eq_homToProjectiveLine`: the `n`-th
  coordinate power is the cover of `ℙ¹_k` defined by `xⁿ`.
* `TauCeti.AlgebraicGeometry.projectiveLine.finrank_adjoin_coordinateFunction_pow`: the function
  field `k(x)` of `ℙ¹_k` has degree `n` over its subfield `k(xⁿ)`.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Section I.6.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Appendix B.
-/

public section

open CategoryTheory TauCeti TauCeti.AlgebraicGeometry
open scoped IntermediateField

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

/-- **The coordinate power corresponds to `k(xⁿ) ⊆ k(x)`**: for `n > 0`, the `n`-th coordinate
power `[x₀ : x₁] ↦ [x₀ⁿ : x₁ⁿ]` of `ℙ¹_k` is the morphism to `ℙ¹_k` pulling the affine coordinate
back to `xⁿ`, the morphism induced by the embedding of function fields `x ↦ xⁿ`. -/
theorem coordinatePower_eq_homToProjectiveLine (n : ℕ) [NeZero n] :
    coordinatePower k n =
      Scheme.homToProjectiveLine
        ((transcendental_coordinateFunction k).pow (Nat.pos_of_neZero n)) := by
  rw [Scheme.homToProjectiveLine_pow (transcendental_coordinateFunction k),
    homToProjectiveLine_coordinateFunction, Category.id_comp]

/-- **`[k(x) : k(xⁿ)] = n`**: the function field `k(x)` of `ℙ¹_k` has degree `n` over the subfield
generated over `k` by the `n`-th power of the affine coordinate. -/
theorem finrank_adjoin_coordinateFunction_pow (n : ℕ) :
    Module.finrank k⟮coordinateFunction k ^ n⟯ (projectiveLine k).functionField = n := by
  rw [← IntermediateField.relfinrank_top_right, ← adjoin_coordinateFunction_eq_top,
    (transcendental_coordinateFunction k).relfinrank_adjoin_pow_adjoin n]

end TauCeti.AlgebraicGeometry.projectiveLine
