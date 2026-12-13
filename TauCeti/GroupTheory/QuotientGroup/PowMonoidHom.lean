/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Power classes of a commutative group under equivalences

The group of `n`-th power classes of a commutative group `G` is the quotient
`G ⧸ (powMonoidHom n).range`, the spelling `Mathlib.RingTheory.DedekindDomain.SelmerGroup` uses.
This file transports that quotient along a multiplicative equivalence of arbitrary commutative
groups, not only groups of units. For units of commutative monoids, Mathlib's `Units.ModPow`
(`Mathlib.GroupTheory.QuotientGroup.UnitsModPow`) provides the same quotient together with
`Units.ModPow.congr` and the product decomposition `Units.ModPow.piEquiv`.

## Main definitions

* `QuotientGroup.congrRangePowMonoidHom`: an equivalence `G ≃* H` induces
  `G ⧸ (powMonoidHom n).range ≃* H ⧸ (powMonoidHom n).range`.

## Main results

* `QuotientGroup.congrRangePowMonoidHom_refl`, `QuotientGroup.congrRangePowMonoidHom_trans`: the
  induced equivalence of power classes sends the identity to the identity and composites to
  composites.
* `QuotientGroup.pow_eq_one_quotient_range_powMonoidHom`: every `n`-th power class is killed by
  `n`.

## Provenance

`QuotientGroup.congrRangePowMonoidHom` is adapted, with the author's proof, from Michael Stoll's
`EllipticCurves` project (`github.com/MichaelStollBayreuth/EllipticCurves`, Apache-2.0, commit
`66889eada51a`), `EllipticCurves/Mathlib/Basic.lean`, section `modPow`, where it is stated for
the source's `Units.modPow` abbreviation.
`QuotientGroup.pow_eq_one_quotient_range_powMonoidHom`,
`QuotientGroup.congrRangePowMonoidHom_refl` and `QuotientGroup.congrRangePowMonoidHom_trans` are
not from the source.
-/

public section

namespace QuotientGroup

variable {G H : Type*} [CommGroup G] [CommGroup H]

/-- A multiplicative equivalence of commutative groups induces one on the quotients by the
subgroups of `n`-th powers. -/
def congrRangePowMonoidHom (e : G ≃* H) (n : ℕ) :
    G ⧸ (powMonoidHom n : G →* G).range ≃* H ⧸ (powMonoidHom n : H →* H).range :=
  QuotientGroup.congr _ _ e (e.map_range_powMonoidHom n)

@[simp]
lemma congrRangePowMonoidHom_mk (e : G ≃* H) (n : ℕ) (g : G) :
    congrRangePowMonoidHom e n (QuotientGroup.mk g) = QuotientGroup.mk (e g) :=
  (rfl)

/-- The inverse of `congrRangePowMonoidHom e n` is induced by the inverse of `e`. -/
@[simp]
lemma congrRangePowMonoidHom_symm (e : G ≃* H) (n : ℕ) :
    (congrRangePowMonoidHom e n).symm = congrRangePowMonoidHom e.symm n := by
  rw [congrRangePowMonoidHom, QuotientGroup.congr_symm, congrRangePowMonoidHom]

/-- The identity equivalence induces the identity on power classes. -/
@[simp]
lemma congrRangePowMonoidHom_refl (n : ℕ) :
    congrRangePowMonoidHom (MulEquiv.refl G) n = MulEquiv.refl _ :=
  MulEquiv.ext fun x ↦ by
    induction x using QuotientGroup.induction_on with
    | H g => rw [congrRangePowMonoidHom_mk, MulEquiv.refl_apply, MulEquiv.refl_apply]

/-- The equivalence of power classes induced by a composite is the composite of the induced
equivalences. -/
lemma congrRangePowMonoidHom_trans {I : Type*} [CommGroup I] (e : G ≃* H) (e' : H ≃* I) (n : ℕ) :
    congrRangePowMonoidHom (e.trans e') n =
      (congrRangePowMonoidHom e n).trans (congrRangePowMonoidHom e' n) :=
  MulEquiv.ext fun x ↦ by
    induction x using QuotientGroup.induction_on with
    | H g => rw [MulEquiv.trans_apply, congrRangePowMonoidHom_mk, congrRangePowMonoidHom_mk,
        congrRangePowMonoidHom_mk, MulEquiv.trans_apply]

/-- Every class modulo the subgroup of `n`-th powers is killed by `n`. -/
@[simp]
theorem pow_eq_one_quotient_range_powMonoidHom (n : ℕ)
    (x : G ⧸ (powMonoidHom n : G →* G).range) :
    x ^ n = 1 := by
  induction x using QuotientGroup.induction_on with
  | H g => rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; exact ⟨g, rfl⟩

end QuotientGroup

end
