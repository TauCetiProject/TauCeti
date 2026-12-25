/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.Infinitesimal.Basic
public import TauCeti.CategoryTheory.Monoidal.Cartesian.CommGrp.Torsion

/-!
# Tangent logarithms of a commutative group scheme with an action of a semiring

Let `G` be a commutative group scheme over `S` with an action `ρ` of a semiring `O`, and
`s : Spec B ⟶ S`. A *tangent logarithm* for `χ : O → B` and `b : O` is a function `ω` sending each
point of `G` over `Spec.map φ ≫ s`, for `φ : B ⟶ C`, to an element of `C`, such that on points
infinitesimal for a surjective `ψ : C ⟶ C'` with square-zero kernel it turns the action of `a`
into multiplication by `φ (χ a)`, is additive, takes values in the kernel of `ψ`, commutes with
changes of rings, and vanishes only at points killed by `ρ b`. It is the linear form on the tangent
space through which `ρ b` factors when `ρ b` has rank one on the Lie algebra.

## Main definitions

* `TauCeti.GroupScheme.IsTangentLogAt`: the properties of a tangent logarithm at one point.
* `TauCeti.GroupScheme.IsTangentLog`: a tangent logarithm, with these properties at every point
  infinitesimal for a surjective ring homomorphism with square-zero kernel.

## Main results

* `TauCeti.GroupScheme.isTangentLog_iff`: unfolding lemma for `IsTangentLog`.
* `TauCeti.GroupScheme.IsTangentLog.comp_mul_asHom_eq_one`: an infinitesimal point is killed by
  `b * a` when `φ (χ a) = 0`.

## Implementation notes

Adapted from `New.ThetaObject.IsTangentLogAt` and `New.ThetaObject.IsTangentLog` in
https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Shimura/ThetaModuli/ThetaFamilyRigidity.lean
(Apache 2.0, Copyright 2026 Anthropic, PBC), there for the group scheme of an object of a theta
family over a local ring; here `G`, `O` and the base ring `B` are arbitrary.
`TauCeti.GroupScheme.IsTangentLog.comp_mul_asHom_eq_one` is adapted from the second half of
`New.Variety.AgreeModEps.ringChar_smul_and_smul_eq_zero` in
https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Shimura/Deformation/TangentBound.lean
(same commit, licence and copyright). Existence from a Lie chart with the signature condition is
`TauCeti.GroupScheme.IsLieChart.exists_isTangentLog_of_hasSignature`.
-/

public section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

universe u

namespace TauCeti.GroupScheme

variable {S : Scheme.{u}} {G : Over S} [GrpObj G] [IsCommMonObj G] {O : Type*} [Semiring O]
  {ρ : O →+* End (CommGrp.mk G)} {B : CommRingCat.{u}}

variable (ρ) in
/-- **The properties of a tangent logarithm at one point.** Let `G` carry an action `ρ` of `O`,
`s : Spec B ⟶ S`, `χ : O → B` and `b : O`. A function `ω` sending each point of `G` over
`Spec.map φ ≫ s` to an element of `C`, for `φ : B ⟶ C`, satisfies these properties at a point `y`
over `Spec.map φ ≫ s`, for `ψ : C ⟶ C'`, if it turns the action of `a` on `y` into multiplication by
`φ (χ a)`, vanishes at `y` only if `ρ b` kills `y`, is additive at `y` on points infinitesimal for
`ψ`, takes at `y` a value in the kernel of `ψ`, and commutes at `y` with changes of rings. -/
structure IsTangentLogAt (s : Spec B ⟶ S) (χ : O → B) (b : O)
    (ω : ∀ ⦃C : CommRingCat.{u}⦄ (φ : B ⟶ C), (Over.mk (Spec.map φ ≫ s) ⟶ G) → C)
    {C C' : CommRingCat.{u}} (φ : B ⟶ C) (ψ : C ⟶ C') (y : Over.mk (Spec.map φ ≫ s) ⟶ G) :
    Prop where
  /-- `ω` turns the action of `a` into multiplication by `φ (χ a)`. -/
  comp_asHom (a : O) : ω φ (y ≫ (ρ a).asHom.hom.hom.hom) = φ (χ a) * ω φ y
  /-- A zero of `ω` is killed by `ρ b`. -/
  comp_asHom_eq_one : ω φ y = 0 → y ≫ (ρ b).asHom.hom.hom.hom = 1
  /-- `ω` is additive on points infinitesimal for `ψ`. -/
  mul ⦃x : Over.mk (Spec.map φ ≫ s) ⟶ G⦄ :
    x ∈ infinitesimalPoints G (Spec.map ψ) (Spec.map φ ≫ s) → ω φ (y * x) = ω φ y + ω φ x
  /-- The value of `ω` lies in the kernel of `ψ`. -/
  mem_ker : ω φ y ∈ RingHom.ker ψ.hom
  /-- `ω` commutes with a change of rings `φ' : C ⟶ D`. -/
  comp ⦃D : CommRingCat.{u}⦄ (φ' : C ⟶ D)
    (q : Over.mk (Spec.map (φ ≫ φ') ≫ s) ⟶ Over.mk (Spec.map φ ≫ s)) :
    q.left = Spec.map φ' → ω (φ ≫ φ') (q ≫ y) = φ' (ω φ y)

variable (ρ) in
/-- **Tangent logarithms.** A function `ω` sending each point of `G` over `Spec.map φ ≫ s` to an
element of `C`, for `φ : B ⟶ C`, is a *tangent logarithm* for `χ : O → B` and `b : O` if it
satisfies `TauCeti.GroupScheme.IsTangentLogAt` at every point infinitesimal for a surjective
`ψ : C ⟶ C'` whose kernel has square zero. -/
def IsTangentLog (s : Spec B ⟶ S) (χ : O → B) (b : O)
    (ω : ∀ ⦃C : CommRingCat.{u}⦄ (φ : B ⟶ C), (Over.mk (Spec.map φ ≫ s) ⟶ G) → C) : Prop :=
  ∀ ⦃C C' : CommRingCat.{u}⦄ (φ : B ⟶ C) (ψ : C ⟶ C'), Function.Surjective ψ →
    RingHom.ker ψ.hom ^ 2 = ⊥ → ∀ y ∈ infinitesimalPoints G (Spec.map ψ) (Spec.map φ ≫ s),
      IsTangentLogAt ρ s χ b ω φ ψ y

variable (ρ) in
/-- Unfolding lemma for `TauCeti.GroupScheme.IsTangentLog`: a tangent logarithm satisfies
`TauCeti.GroupScheme.IsTangentLogAt` at every point infinitesimal for a surjective ring
homomorphism with square-zero kernel. -/
theorem isTangentLog_iff {s : Spec B ⟶ S} {χ : O → B} {b : O}
    {ω : ∀ ⦃C : CommRingCat.{u}⦄ (φ : B ⟶ C), (Over.mk (Spec.map φ ≫ s) ⟶ G) → C} :
    IsTangentLog ρ s χ b ω ↔
      ∀ ⦃C C' : CommRingCat.{u}⦄ (φ : B ⟶ C) (ψ : C ⟶ C'), Function.Surjective ψ →
        RingHom.ker ψ.hom ^ 2 = ⊥ → ∀ y ∈ infinitesimalPoints G (Spec.map ψ) (Spec.map φ ≫ s),
          IsTangentLogAt ρ s χ b ω φ ψ y :=
  Iff.rfl

/-- **Infinitesimal points killed by a product.** For a tangent logarithm for `χ` and `b`, a point
infinitesimal for a surjective `ψ` with square-zero kernel is killed by `b * a` when `φ (χ a) = 0`.
-/
theorem IsTangentLog.comp_mul_asHom_eq_one {s : Spec B ⟶ S} {χ : O → B} {b : O}
    {ω : ∀ ⦃C : CommRingCat.{u}⦄ (φ : B ⟶ C), (Over.mk (Spec.map φ ≫ s) ⟶ G) → C}
    (hω : IsTangentLog ρ s χ b ω) {C C' : CommRingCat.{u}} {φ : B ⟶ C} {ψ : C ⟶ C'}
    (hψ : Function.Surjective ψ) (hker : RingHom.ker ψ.hom ^ 2 = ⊥)
    {y : Over.mk (Spec.map φ ≫ s) ⟶ G}
    (hy : y ∈ infinitesimalPoints G (Spec.map ψ) (Spec.map φ ≫ s)) {a : O} (ha : φ (χ a) = 0) :
    y ≫ (ρ (b * a)).asHom.hom.hom.hom = 1 := by
  have hay : y ≫ (ρ a).asHom.hom.hom.hom ∈ infinitesimalPoints G (Spec.map ψ) (Spec.map φ ≫ s) :=
    by simpa using infinitesimalPoints_le_comap (ρ a).asHom.hom.hom.hom hy
  rw [ρ.comp_mul_asHom]
  refine (hω φ ψ hψ hker _ hay).comp_asHom_eq_one ?_
  rw [(hω φ ψ hψ hker y hy).comp_asHom, ha, zero_mul]

end TauCeti.GroupScheme
