/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DeltaRing.MonoidAlgebra
public import TauCeti.RingTheory.Prismatic.Crystalline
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

end TauCeti.PrelogPrismChecks
