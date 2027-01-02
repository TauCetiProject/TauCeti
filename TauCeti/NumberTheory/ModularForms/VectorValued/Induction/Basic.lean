/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.VectorValued.Slash
public import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Basic

/-!
# Induction and coinduction of vector-valued coefficient representations

For an arbitrary subgroup `Γ ≤ SL₂(ℤ)` and a representation `σ` of `Γ`, this module builds the
coinduced carrier `Representation.coindV`, the induced carrier `Representation.IndV`, their
`SL₂(ℤ)`-actions and their evaluation coordinates. For a finite-index subgroup Mathlib's
induction–coinduction equivalence identifies the two carriers, and the induced coordinates are the
coinduced ones read through it.

Nothing here refers to a level or to a scaling matrix. `ModularForms.VectorValued.ScaledInduction`
specializes every declaration to `Γ = Γ₀(M)` and the coefficient representation conjugated by
`diag(M, 1)`.

The slash convention is a **right** action. Subgroup covariance `f ∣ h = σ(h) f` gives the
defining relation `x(hg) = σ(h) x(g)` in `Representation.coindV`.

## References

* F. Calegari, V. Dimitrov and Y. Tang, *The unbounded denominators conjecture*,
  J. Amer. Math. Soc. 38 (2025), 627–702, arXiv:2109.09040, Definition 7.3.1
  and Remark 7.3.2, pp. 688–689, for the right slash convention.
-/

public noncomputable section

open Matrix Matrix.SpecialLinearGroup UpperHalfPlane
open TauCeti.UpperHalfPlane TauCeti.VectorValuedModularForm
open scoped Manifold MatrixGroups

namespace TauCeti.RepresentationInduction

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- The coinduced carrier of a representation of a subgroup. -/
abbrev CoinducedCarrier (Γ : Subgroup SL(2, ℤ)) (σ : Representation ℂ Γ W) :=
  Representation.coindV Γ.subtype σ

/-- Coinduction of a subgroup representation to `SL₂(ℤ)`. -/
def coinducedRepresentation (Γ : Subgroup SL(2, ℤ)) (σ : Representation ℂ Γ W) :
    Representation ℂ SL(2, ℤ) (CoinducedCarrier Γ σ) :=
  Representation.coind Γ.subtype σ

/-- The general coinduced representation is Mathlib's right-translation representation. -/
theorem coinducedRepresentation_def (Γ : Subgroup SL(2, ℤ)) (σ : Representation ℂ Γ W) :
    coinducedRepresentation Γ σ = Representation.coind Γ.subtype σ := by
  rfl

/-- Coinduction acts by right translation on the evaluation argument. -/
@[simp]
theorem coinducedRepresentation_apply (Γ : Subgroup SL(2, ℤ))
    (σ : Representation ℂ Γ W) (δ g : SL(2, ℤ)) (x : CoinducedCarrier Γ σ) :
    coinducedRepresentation Γ σ δ x g = x (g * δ) :=
  Representation.coe_coind_apply Γ.subtype σ δ g x

/-- The carrier of the representation induced from a finite-index subgroup. -/
abbrev InducedCarrier (Γ : Subgroup SL(2, ℤ)) (σ : Representation ℂ Γ W) :=
  Representation.IndV Γ.subtype σ

/-- The right-coset coordinate index of a subgroup. -/
abbrev RightCosetIndex (Γ : Subgroup SL(2, ℤ)) :=
  Quotient (QuotientGroup.rightRel Γ)

/-- Induction of a subgroup representation to `SL₂(ℤ)`. -/
noncomputable def inducedRepresentation (Γ : Subgroup SL(2, ℤ))
    (σ : Representation ℂ Γ W) : Representation ℂ SL(2, ℤ) (InducedCarrier Γ σ) :=
  Representation.ind Γ.subtype σ

/-- The general induced representation is Mathlib's native induced action. -/
theorem inducedRepresentation_def (Γ : Subgroup SL(2, ℤ)) (σ : Representation ℂ Γ W) :
    inducedRepresentation Γ σ = Representation.ind Γ.subtype σ := by
  rfl

/-- The finite-index induction–coinduction equivalence intertwines the induced actions. -/
theorem indCoindEquiv_inducedRepresentation (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex]
    [DecidableRel (QuotientGroup.rightRel Γ)]
    (σ : Representation ℂ Γ W) (δ : SL(2, ℤ)) (x : InducedCarrier Γ σ) :
    Representation.indCoindEquiv σ (inducedRepresentation Γ σ δ x) =
      coinducedRepresentation Γ σ δ (Representation.indCoindEquiv σ x) := by
  classical
  exact Representation.IntertwiningMap.isIntertwining _ _
    (Representation.indCoindEquiv σ).toIntertwiningMap δ x

/-- Evaluation is a linear coordinate on a coinduced carrier. -/
def coinducedCoordinate (Γ : Subgroup SL(2, ℤ)) (σ : Representation ℂ Γ W)
    (g : SL(2, ℤ)) : CoinducedCarrier Γ σ →ₗ[ℂ] W :=
  LinearMap.proj g ∘ₗ (Representation.coindV Γ.subtype σ).subtype

/-- A coinduced coordinate evaluates at its group argument. -/
theorem coinducedCoordinate_apply (Γ : Subgroup SL(2, ℤ))
    (σ : Representation ℂ Γ W) (g : SL(2, ℤ)) (x : CoinducedCarrier Γ σ) :
    coinducedCoordinate Γ σ g x = x g := by
  rfl

/-- Coinduced coordinates jointly determine their carrier element. -/
theorem coinducedCoordinate_ext (Γ : Subgroup SL(2, ℤ))
    (σ : Representation ℂ Γ W) {x y : CoinducedCarrier Γ σ}
    (h : ∀ g, coinducedCoordinate Γ σ g x = coinducedCoordinate Γ σ g y) : x = y := by
  apply Subtype.ext
  funext g
  exact h g

/-- Left multiplication by a subgroup element acts through the coefficient representation. -/
@[simp]
theorem coinducedCoordinate_subgroup (Γ : Subgroup SL(2, ℤ))
    (σ : Representation ℂ Γ W) (γ : Γ) (g : SL(2, ℤ)) (x : CoinducedCarrier Γ σ) :
    coinducedCoordinate Γ σ ((γ : SL(2, ℤ)) * g) x =
      σ γ (coinducedCoordinate Γ σ g x) :=
  x.property γ g

/-- The full-group action moves a coinduced coordinate by right multiplication. -/
@[simp]
theorem coinducedCoordinate_action (Γ : Subgroup SL(2, ℤ))
    (σ : Representation ℂ Γ W) (g δ : SL(2, ℤ)) (x : CoinducedCarrier Γ σ) :
    coinducedCoordinate Γ σ g (coinducedRepresentation Γ σ δ x) =
      coinducedCoordinate Γ σ (g * δ) x := by
  simpa only [coinducedCoordinate_apply] using coinducedRepresentation_apply Γ σ δ g x

/-- A coordinate on the induced carrier, transported through induction–coinduction. -/
noncomputable def inducedCoordinate (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex]
    [DecidableRel (QuotientGroup.rightRel Γ)]
    (σ : Representation ℂ Γ W) (g : SL(2, ℤ)) : InducedCarrier Γ σ →ₗ[ℂ] W :=
  by
    classical
    exact coinducedCoordinate Γ σ g ∘ₗ
      (Representation.indCoindEquiv σ).toLinearEquiv.toLinearMap

/-- An induced coordinate evaluates the corresponding coinduced function. -/
theorem inducedCoordinate_apply (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex]
    [DecidableRel (QuotientGroup.rightRel Γ)]
    (σ : Representation ℂ Γ W) (g : SL(2, ℤ)) (x : InducedCarrier Γ σ) :
    inducedCoordinate Γ σ g x = Representation.indCoindEquiv σ x g := by
  classical
  rfl

/-- Induced coordinates jointly determine their carrier element. -/
theorem inducedCoordinate_ext (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex]
    [DecidableRel (QuotientGroup.rightRel Γ)]
    (σ : Representation ℂ Γ W) {x y : InducedCarrier Γ σ}
    (h : ∀ g, inducedCoordinate Γ σ g x = inducedCoordinate Γ σ g y) : x = y := by
  classical
  apply EquivLike.injective (Representation.indCoindEquiv σ)
  apply coinducedCoordinate_ext Γ σ
  intro g
  simpa only [coinducedCoordinate_apply, inducedCoordinate_apply] using h g

/-- The full-group action moves an induced coordinate by right multiplication. -/
@[simp]
theorem inducedCoordinate_action (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex]
    [DecidableRel (QuotientGroup.rightRel Γ)]
    (σ : Representation ℂ Γ W) (g δ : SL(2, ℤ)) (x : InducedCarrier Γ σ) :
    inducedCoordinate Γ σ g (inducedRepresentation Γ σ δ x) =
      inducedCoordinate Γ σ (g * δ) x := by
  classical
  rw [inducedCoordinate_apply, inducedCoordinate_apply,
    indCoindEquiv_inducedRepresentation, coinducedRepresentation_apply]

/-- Left multiplication by a subgroup element acts on induced coordinates through `σ`. -/
@[simp]
theorem inducedCoordinate_subgroup (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex]
    [DecidableRel (QuotientGroup.rightRel Γ)]
    (σ : Representation ℂ Γ W) (γ : Γ) (g : SL(2, ℤ)) (x : InducedCarrier Γ σ) :
    inducedCoordinate Γ σ ((γ : SL(2, ℤ)) * g) x =
      σ γ (inducedCoordinate Γ σ g x) := by
  classical
  rw [inducedCoordinate_apply, inducedCoordinate_apply]
  exact coinducedCoordinate_subgroup Γ σ γ g _

end TauCeti.RepresentationInduction
