/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DeltaRing.MonoidAlgebra
public import TauCeti.RingTheory.Prismatic.Ainf
public import TauCeti.RingTheory.Prismatic.Crystalline
public import TauCeti.RingTheory.Prismatic.Log.BreuilKisin
public import TauCeti.RingTheory.Prismatic.Log.PrelogPrism
public import TauCeti.RingTheory.Prismatic.Orientation

/-!
# Checks for prelog prisms

* The zero chart `(ℤ_p, (p), ℕ → ℤ_p, 1 ↦ 0)` is a bounded prelog prism of rank one.
* Over the trivial monoid, prelog prisms are exactly prisms.
* Forgetting the zero chart `(W(k), (p), ℕ → W(k), 1 ↦ 0)` gives the crystalline prism
  `(W(k), (p))`.
* The rank-one `δ_log`-triple `(ℤ_p[x], (x), x^ℕ)`, with `δ x = 0`, is not a prelog prism: the
  generator of a prism ideal is distinguished, so its `δ` is a unit, while `δ x = 0`.
* The Breuil–Kisin prelog prism `(W(k)⟦u⟧, (E), ℕ → W(k)⟦u⟧, n ↦ u ^ n)` is bounded and of rank
  one, and reducing it along `u ↦ 0` gives the ideal `(p)` of `W(k)`, as `E(0)` is `p` times a
  unit.
* The Teichmüller prelog prism `(A_inf(A), ker θ, A♭)` of an integral perfectoid ring `A` is
  bounded and of rank one, and every `ϖ ∈ A♭`, for which `A♭` is `ϖ`-adically complete, with
  `θ(E([ϖ])) = 0` gives a map of prelog prisms `u ↦ [ϖ]` from the Breuil–Kisin prelog prism.
* The Teichmüller prelog prism `(A_inf(A), ker θ, (A♭)⁰)` on the nonzerodivisors `(A♭)⁰` of `A♭`
  (which is `A♭∖{0}` when `A♭` is a domain) is bounded with `δ_log = 0`, and every such `ϖ` that
  is a nonzerodivisor gives the map `u ↦ [ϖ]` into it, with `ℕ → (A♭)⁰`, `1 ↦ ϖ`.
-/

public section

namespace TauCeti.PrelogPrismChecks

open DeltaRing

variable (p : ℕ) [Fact p.Prime]

/-- The zero chart `(ℤ_p, (p), ℕ → ℤ_p, 1 ↦ 0)` is a bounded prelog prism of rank one. -/
example : (PrelogPrism.zeroChart (Prism.padicInt (p := p))).IsBounded ∧
    (PrelogPrism.zeroChart (Prism.padicInt (p := p))).IsRankOne :=
  ⟨by simpa using Prism.isBounded_padicInt, PrelogPrism.isRankOne_zeroChart _⟩

/-- Over the trivial monoid, prelog prisms are prisms. -/
example (A : Type*) [CommRing A] [DeltaRing p A] : PrelogPrism p (1 : Unit →* A) ≃ Prism p A :=
  PrelogPrism.prismEquivOfSubsingleton

/-- The prism underlying the zero chart on `(W(k), (p))` is the crystalline prism `(W(k), (p))`. -/
example (k : Type*) [CommRing k] [CharP k p] [PerfectRing k p] :
    (PrelogPrism.zeroChart (Prism.wittVector (p := p) (k := k))).toPrism.IsCrystalline := by
  simpa using Prism.isCrystalline_wittVector

/-- The `δ`-structure on `ℤ_p[x]`, the monoid algebra of the multiplicative monoid `ℕ`, with
`δ x = 0`. -/
noncomputable local instance : DeltaRing p (MonoidAlgebra ℤ_[p] (Multiplicative ℕ)) :=
  DeltaRing.monoidAlgebra _ PadicInt.isRegular_natCast_p

/-- `(ℤ_p[x], (x), x^ℕ)`, with the monoid-algebra `δ`-structure `δ x = 0`, is not a prelog
prism: the generator `x` of a prism ideal would be distinguished, so `δ x` would be a unit. -/
example : ¬∃ P : PrelogPrism p (MonoidAlgebra.of ℤ_[p] (Multiplicative ℕ)),
    P.ideal = Ideal.span {MonoidAlgebra.of ℤ_[p] _ (.ofAdd 1)} := by
  rintro ⟨P, hP⟩
  have h := isDistinguished_iff.mp (Prism.Orientation.isDistinguished (P := P.toPrism) ⟨_, hP⟩)
  rw [delta_monoidAlgebra_of (delta_single_monoidAlgebra PadicInt.isRegular_natCast_p)] at h
  exact not_isUnit_zero h

section BreuilKisin

open scoped PowerSeries

variable {p} {k : Type*} [Field k] [CharP k p] [PerfectRing k p] {E : Polynomial (WittVector p k)}
  (hE : E.IsEisensteinAt (Ideal.span {(p : WittVector p k)})) (hE₀ : 0 < E.natDegree)

/-- The Breuil–Kisin prelog prism is bounded and of rank one. -/
example : (PrelogPrism.breuilKisin hE hE₀).IsBounded ∧
    (PrelogPrism.breuilKisin hE hE₀).IsRankOne :=
  ⟨by simpa using Prism.isBounded_breuilKisin hE hE₀, PrelogPrism.isRankOne_breuilKisin hE hE₀⟩

/-- Reducing the Breuil–Kisin prelog prism along `u ↦ 0`: by rigidity, `(E)` generates the ideal
`(p)` of `W(k)`. -/
example : (Ideal.span {(E : (WittVector p k)⟦X⟧)}).map PowerSeries.constantCoeff =
    Ideal.span {(p : WittVector p k)} := by
  simpa using (PrelogPrism.Hom.constantCoeff hE hE₀).map_ideal_eq

variable {A : Type*} [CommRing A] [Perfectoid.IsIntegralPerfectoid p A] [Fact ¬IsUnit (p : A)]

/-- The Teichmüller prelog prism `(A_inf(A), ker θ, A♭)` is bounded and of rank one. -/
example : (PrelogPrism.teichmuller (Prism.ainf p A)).IsBounded ∧
    (PrelogPrism.teichmuller (Prism.ainf p A)).IsRankOne :=
  ⟨by simpa using Prism.isBounded_ainf, PrelogPrism.isRankOne_teichmuller _⟩

/-- The map of prelog prisms `u ↦ [ϖ]` from the Breuil–Kisin prelog prism to
`(A_inf(A), ker θ, A♭)`, for `ϖ ∈ A♭` with `θ(E([ϖ])) = 0`. -/
example (σ : k →+* PreTilt A p) (ϖ : PreTilt A p) [IsAdicComplete (Ideal.span {ϖ}) (PreTilt A p)]
    (h : WittVector.fontaineTheta A p (TauCeti.WittVector.kisinMap p σ ϖ E) = 0) :
    Nonempty (PrelogPrism.Hom (PrelogPrism.breuilKisin hE hE₀)
      (PrelogPrism.teichmuller (Prism.ainf p A))) :=
  ⟨PrelogPrism.Hom.kisinMap hE hE₀ σ ϖ _ (by simpa using h)⟩

/-- The Teichmüller prelog prism `(A_inf(A), ker θ, (A♭)⁰)` on the nonzerodivisors of `A♭` is
bounded and of rank one: `δ [x] = 0` for every `x`, so `δ_log = 0`. -/
example :
    (PrelogPrism.teichmullerSubmonoid (Prism.ainf p A) (nonZeroDivisors (PreTilt A p))).IsBounded ∧
      ∀ x, (PrelogPrism.teichmullerSubmonoid (Prism.ainf p A)
        (nonZeroDivisors (PreTilt A p))).deltaLog x = 0 :=
  ⟨by simpa using Prism.isBounded_ainf, fun x ↦ by simp⟩

/-- The map of prelog prisms `u ↦ [ϖ]` from the Breuil–Kisin prelog prism to
`(A_inf(A), ker θ, (A♭)⁰)` on the nonzerodivisors of `A♭`, with `ℕ → (A♭)⁰`, `1 ↦ ϖ`, for a
nonzerodivisor `ϖ ∈ A♭` with `θ(E([ϖ])) = 0`. -/
example (σ : k →+* PreTilt A p) (ϖ : PreTilt A p) [IsAdicComplete (Ideal.span {ϖ}) (PreTilt A p)]
    (hϖ : ϖ ∈ nonZeroDivisors (PreTilt A p))
    (h : WittVector.fontaineTheta A p (TauCeti.WittVector.kisinMap p σ ϖ E) = 0) :
    Nonempty (PrelogPrism.Hom (PrelogPrism.breuilKisin hE hE₀)
      (PrelogPrism.teichmullerSubmonoid (Prism.ainf p A) (nonZeroDivisors (PreTilt A p)))) :=
  ⟨PrelogPrism.Hom.kisinMapSubmonoid hE hE₀ σ ϖ _ (by simpa using h) _ hϖ⟩

end BreuilKisin

end TauCeti.PrelogPrismChecks
