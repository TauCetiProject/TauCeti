/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.InnerConjugation
public import TauCeti.GroupTheory.CrossedCocycle.Twist

/-!
# Twisting actions on affine group schemes by crossed cocycles

On the coordinate ring, compose the given automorphism with the inner automorphism
associated to the cocycle value. On points the resulting action is
`θ ⋆ x = c(θ) θ(x) c(θ)⁻¹`. Its fixed points represent the stabilizer of `c` under the
gauge action.

## Main declarations

* `cocycleTwist` defines the action on the coordinate ring.
* `mapCocycle` extends the values of the cocycle from `R` to an `R`-algebra.
* `pointsAction_cocycleTwist` computes the twisted action on points.
* `cocycleTwist_smul` identifies gauge transformations with conjugation of the twist.
-/

public section

open CategoryTheory WithConv
open _root_.CommHopfAlgCat (innerAut innerAut_asIso)

namespace TauCeti.CommHopfAlgCat

universe u w w'

variable {R : Type u} [CommRing R] {H : _root_.CommHopfAlgCat.{u} R} {Θ : Type w} [Monoid Θ]

/-- The twist of an action `ρ` of `Θ` on `G` by a crossed cocycle `c` with values in `G(R)`. On
points, it is the action `θ ⋆ x = c(θ) θ(x) c(θ)⁻¹`, see
`TauCeti.CommHopfAlgCat.pointsAction_cocycleTwist`. -/
noncomputable def cocycleTwist (ρ : Θ →* Aut H) (c : CrossedCocycle (pointsAction ρ R)) :
    Θ →* Aut H where
  toFun θ := H.innerAut (c θ) * ρ θ
  map_one' := by simp
  map_mul' s t := by
    rw [c.apply_mul, map_mul, map_mul, mul_assoc, ← mul_assoc _ (ρ s), innerAut_pointsAction]
    simp only [mul_assoc]

/-- The twisted action on the coordinate ring is the product of an inner automorphism and the given
action. -/
@[simp]
theorem cocycleTwist_apply (ρ : Θ →* Aut H) (c : CrossedCocycle (pointsAction ρ R)) (θ : Θ) :
    cocycleTwist ρ c θ = H.innerAut (c θ) * ρ θ :=
  (rfl)

/-- The twist by the trivial cocycle is the given action. -/
@[simp]
theorem cocycleTwist_one (ρ : Θ →* Aut H) : cocycleTwist ρ 1 = ρ :=
  MonoidHom.ext fun θ ↦ by simp

/-- Gauge-equivalent cocycles give conjugate twisted actions. -/
theorem cocycleTwist_smul (ρ : Θ →* Aut H) (g : WithConv (H →ₐ[R] R))
    (c : CrossedCocycle (pointsAction ρ R)) (θ : Θ) :
    cocycleTwist ρ (g • c) θ = H.innerAut g * cocycleTwist ρ c θ * (H.innerAut g)⁻¹ := by
  rw [cocycleTwist_apply, cocycleTwist_apply, CrossedCocycle.smul_apply,
    map_mul, map_mul, map_inv, eq_mul_inv_iff_mul_eq]
  simp only [mul_assoc]
  rw [← innerAut_pointsAction ρ θ g, inv_mul_cancel_left]

/-- The crossed cocycle with values in `G(A)` of a crossed cocycle with values in `G(R)`. -/
noncomputable def mapCocycle {ρ : Θ →* Aut H} (c : CrossedCocycle (pointsAction ρ R)) (A : Type w')
    [CommRing A] [Algebra R A] : CrossedCocycle (pointsAction ρ A) :=
  c.map (AlgHom.mapValue (Algebra.ofId R A)) (mapValue_pointsAction ρ (Algebra.ofId R A))

/-- The values of the crossed cocycle with values in `G(A)`. -/
@[simp]
theorem mapCocycle_apply {ρ : Θ →* Aut H} (c : CrossedCocycle (pointsAction ρ R)) (A : Type w')
    [CommRing A] [Algebra R A] (θ : Θ) :
    mapCocycle c A θ = AlgHom.mapValue (Algebra.ofId R A) (c θ) :=
  CrossedCocycle.map_apply _ _ c θ

/-- Extending a cocycle to the base ring leaves it unchanged. -/
@[simp]
theorem mapCocycle_self {ρ : Θ →* Aut H} (c : CrossedCocycle (pointsAction ρ R)) :
    mapCocycle c R = c := by
  ext θ x
  simp

/-- Extending the trivial cocycle gives the trivial cocycle. -/
@[simp]
theorem mapCocycle_one {ρ : Θ →* Aut H} (A : Type w') [CommRing A] [Algebra R A] :
    mapCocycle (1 : CrossedCocycle (pointsAction ρ R)) A = 1 := by
  rw [mapCocycle, CrossedCocycle.map_one]

/-- Extending the coefficients commutes with the gauge action. -/
@[simp]
theorem mapCocycle_smul {ρ : Θ →* Aut H} (g : WithConv (H →ₐ[R] R))
    (c : CrossedCocycle (pointsAction ρ R)) (A : Type w') [CommRing A] [Algebra R A] :
    mapCocycle (g • c) A = AlgHom.mapValue (Algebra.ofId R A) g • mapCocycle c A := by
  rw [mapCocycle, CrossedCocycle.map_smul, mapCocycle]

/-- The twisted action on points is the action `θ ⋆ x = c(θ) θ(x) c(θ)⁻¹`, which is the twist of the
action on points by the cocycle with values in `G(A)`. -/
@[simp]
theorem pointsAction_cocycleTwist (ρ : Θ →* Aut H) (c : CrossedCocycle (pointsAction ρ R))
    (A : Type w') [CommRing A] [Algebra R A] :
    pointsAction (cocycleTwist ρ c) A = (mapCocycle c A).twistAction := by
  refine MonoidHom.ext fun θ ↦ MulEquiv.ext fun x ↦ ?_
  rw [CrossedCocycle.twistAction_apply, mapCocycle_apply, ← pointsAction_innerAut]
  ext h
  rw [pointsAction_apply_apply, pointsAction_apply_apply, pointsAction_apply_apply,
    cocycleTwist_apply, mul_inv_rev]
  simp

end TauCeti.CommHopfAlgCat
