/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Chow.PrincipalIntersection.Restriction

/-!
# Restriction of principal relations to a principal divisor

Let `i : D ⟶ X` be cut out by `f` on a scheme locally of finite type over a field.
If `g` and `f` have no common zero of codimension one on a component of a cycle, restriction
to `D` commutes with intersection by `g` (`Chow.principalRestriction_principalIntersection`).
For a quotient of two global functions satisfying this condition, the restriction of the
principal divisor on an integral closed subscheme is rationally equivalent to zero on `D`
(`Chow.principalRestriction_map_div_mem_ratEquiv`).

This is the proper-intersection case of the descent argument in the GromovWitten contributors'
[CartierGysin.lean](https://github.com/Paul-Lez/GromovWitten/blob/f27f369076556f42df6f09bb02cdd802fc0bfa2f/GromovWitten/AlgebraicGeometry/IntersectionTheory/CartierGysin.lean#L460-L485)
under Apache 2.0. Here the ratio of global functions allows us to use commutativity of
intersections and the projection formula directly.
-/

public section

open AlgebraicGeometry CategoryTheory Order
open AlgebraicGeometry.Scheme.IdealSheafData (ofIdealTop)

universe u

namespace TauCeti.AlgebraicGeometry.Chow

variable {X D : Scheme.{u}} (κ : Type u) [Field κ] [X.Over (Spec (.of κ))]
  [LocallyOfFiniteType (X ↘ Spec (.of κ))] [IsLocallyNoetherian X]
  [IsLocallyNoetherian D] {i : D ⟶ X} [IsClosedImmersion i] {f : Γ(X, ⊤)}

include κ in
/-- Restriction to a principal divisor commutes with intersection by a function whose zeros
meet that divisor in codimension at least two on every component of the cycle. -/
theorem principalRestriction_principalIntersection (hi : i.ker = ofIdealTop (Ideal.span {f}))
    (g : Γ(X, ⊤)) {α : AlgebraicCycle X ℤ}
    (h : ∀ v ∈ α.support, ∀ x, v ⤳ x → x ∉ X.basicOpen f → x ∉ X.basicOpen g →
      height x + 1 ≠ height v) :
    principalRestriction i f (principalIntersection g α) =
      principalIntersection (i.appTop g) (principalRestriction i f α) := by
  apply AlgebraicCycle.map_height_injective_of_isClosedImmersion i
  rw [map_principalRestriction hi, map_principalIntersection, map_principalRestriction hi,
    principalIntersection_comm κ f g h]

include κ in
/-- The restriction of the divisor of a ratio of global functions is rationally equivalent
to zero on `D` if neither function has a common zero with `f` in codimension one on the
integral subscheme. The difference of intersections on the right computes the restricted
cycle itself, using the restrictions of the numerator and denominator to `D`. -/
theorem principalRestriction_map_div_mem_ratEquiv [DecidableEq X]
    (hi : i.ker = ofIdealTop (Ideal.span {f})) {W : Scheme.{u}} [IsIntegral W]
    [IsLocallyNoetherian W] (j : W ⟶ X) [IsClosedImmersion j] (r : W.functionFieldˣ)
    {g h : Γ(X, ⊤)} (hg : W.germToFunctionField ⊤ (j.appTop g) ≠ 0)
    (hr : W.germToFunctionField ⊤ (j.appTop h) * r = W.germToFunctionField ⊤ (j.appTop g))
    {d : ℤ} (hd : j (genericPoint W) ∈ pointsOfDimension X (d + 1 + 1))
    (hp : ∀ x, j (genericPoint W) ⤳ x → x ∉ X.basicOpen f →
      height x + 1 = height (j (genericPoint W)) → x ∈ X.basicOpen g ∧ x ∈ X.basicOpen h)
    {β : cyclesOfDimension D d}
    (hβ : (β : AlgebraicCycle D ℤ) =
      principalRestriction i f (AlgebraicCycle.map j height height (AlgebraicCycle.div r))) :
    let δ := principalRestriction i f
      (Function.locallyFinsuppWithin.single (j (genericPoint W)) 1)
    β ∈ RatEquiv D d ∧ (β : AlgebraicCycle D ℤ) =
      principalIntersection (i.appTop g) δ - principalIntersection (i.appTop h) δ := by
  let α := Function.locallyFinsuppWithin.single (j (genericPoint W)) (1 : ℤ)
  have ha : α ∈ cyclesOfDimension X (d + 1 + 1) := single_mem_cyclesOfDimension hd 1
  have hc (t : Γ(X, ⊤)) (ht : ∀ x, j (genericPoint W) ⤳ x → x ∉ X.basicOpen f →
      height x + 1 = height (j (genericPoint W)) → x ∈ X.basicOpen t) :
      principalRestriction i f (principalIntersection t α) =
        principalIntersection (i.appTop t) (principalRestriction i f α) := by
    apply principalRestriction_principalIntersection κ hi
    intro v hv x hvx hxf hxt he
    have : v = j (genericPoint W) := by
      by_contra hne
      exact hv (by simp [α, Function.locallyFinsuppWithin.single_apply, hne])
    subst v
    exact hxt (ht x hvx hxf he)
  have heq : (β : AlgebraicCycle D ℤ) =
      principalIntersection (i.appTop g) (principalRestriction i f α) -
        principalIntersection (i.appTop h) (principalRestriction i f α) := by
    rw [hβ, map_div_eq_principalIntersection_sub j r hg hr, map_sub,
      hc g (fun x hx hxf he ↦ (hp x hx hxf he).1), hc h (fun x hx hxf he ↦ (hp x hx hxf he).2)]
  let γ : cyclesOfDimension D (d + 1) :=
    ⟨principalRestriction i f α, principalRestriction_mem_cyclesOfDimension κ i f ha⟩
  obtain ⟨s, hs, -⟩ := RatEquivFamily.exists_cycle_ofSupport_eq_principalIntersection_sub
    γ (i.appTop g) (i.appTop h)
  exact ⟨mem_ratEquiv_iff.mpr ⟨.ofSupport γ s, hs.trans heq.symm⟩, heq⟩

end TauCeti.AlgebraicGeometry.Chow
