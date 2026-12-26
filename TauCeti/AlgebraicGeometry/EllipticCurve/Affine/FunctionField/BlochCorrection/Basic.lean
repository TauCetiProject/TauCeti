/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.TorsionDivisor
public import TauCeti.FieldTheory.FunctionField.SymbolCandidate.BlochCorrection

/-!
# Bloch's correction on an elliptic curve

Let `E` be an elliptic curve over a field `F` with origin `O`, `C` an integer and `S` a finite set
of rational points killed by `C`, for instance the nonzero points of a finite group of rational
points of exponent dividing `C`. Let `f, g` be functions on `E` whose zeros and poles lie in
`S ∪ {O}`. The symbol `{f, g}` in `K₂` of the function field may have nontrivial tame values at
the points of `S` and at `O`, but the multiple `C {f, g}` can be corrected by symbols with a
constant entry: the candidate

`C {f, g} + ∑_{P ∈ S} {f_P, c_P}`,

where `f_P` has divisor `C(P) - C(O)` and `c_P ∈ Fˣ` is the tame value of `{f, g}` at `P`, has
tame value one at every place of the function field, that is, at every closed point of `E`. Its
class in `K₂` of the function field is therefore in the kernel of the tame symbol. This is how
Bloch constructs elements of `K₂` of an elliptic curve from torsion points.

The functions `f_P` exist because the points of `S` are killed by `C`, and the constants `c_P`
because the residue field at a rational point is `F`.

## Main results

* `WeierstrassCurve.Affine.tame_blochCorrection_eq_one`: Bloch's correction has tame value one at
  every place.
* `WeierstrassCurve.Affine.exists_tame_blochCorrection_eq_one`: if the points of `S` are killed by
  `C`, then functions `f_P` and constants `c_P` as above exist.

## References

* S. Bloch, *Algebraic K-theory and zeta functions of elliptic curves*, Proceedings of the
  International Congress of Mathematicians, Helsinki, 1978, vol. 2, 511–515.
* M. Young, *K₂ and L-series of elliptic curves over real quadratic fields*, Lemma 3.1.
-/

public section

namespace WeierstrassCurve.Affine

open TauCeti AlgebraicGeometry SymbolCandidate

variable {F : Type*} [Field F] (W : WeierstrassCurve.Affine F) [W.IsElliptic]
  {C : ℤ} {f g : W.FunctionFieldˣ} {S : Finset W.Point}

/-- **Bloch's correction on an elliptic curve** (Bloch; Young, Lemma 3.1). Let `f, g` have zeros and
poles only at `O` and at the points of a finite set `S` of rational points. For each `P ∈ S` let
`f_P` have divisor `C(P) - C(O)` and let `c_P ∈ Fˣ` be the tame value of `{f, g}` at `P`. Then
`C {f, g} + ∑_{P ∈ S} {f_P, c_P}` has tame value one at every place. -/
theorem tame_blochCorrection_eq_one
    (hsupp : ∀ Q : Place F W.FunctionField,
      (Q.ord (f : W.FunctionField) ≠ 0 ∨ Q.ord (g : W.FunctionField) ≠ 0) →
        Q = Place.infinity W ∨ ∃ P ∈ S, Q = (W.pointEquivDegreeOnePlace P).val)
    {fP : W.Point → W.FunctionFieldˣ}
    (hfP : ∀ P ∈ S, Divisor.principal W.isFunctionField (fP P) =
      C • (WeilDivisor.ofPoint (W.pointEquivDegreeOnePlace P).val -
        WeilDivisor.ofPoint (Place.infinity W)))
    {c : W.Point → Fˣ}
    (hc : ∀ P ∈ S, (W.pointEquivDegreeOnePlace P).val.tameValue f g =
      Units.map (algebraMap F (W.pointEquivDegreeOnePlace P).val.ResidueField : F →* _) (c P))
    (Q : Place F W.FunctionField) :
    tame Q (blochCorrection C f g S fP c) = 1 :=
  SymbolCandidate.tame_blochCorrection_eq_one W.isFunctionField Place.degree_infinity
    (Subtype.val_injective.comp W.pointEquivDegreeOnePlace.injective).injOn hsupp hfP hc Q

/-- **A symbol supported on points killed by `C` can be corrected after multiplication by `C`.**
Let `f, g` have zeros and poles only at `O` and at the points of a finite set `S` of rational points
with `C • P = O` for each `P ∈ S`. Then there are functions `f_P` with divisor `C(P) - C(O)` and
constants `c_P ∈ Fˣ` equal to the tame values of `{f, g}` at the points `P ∈ S`, and
`C {f, g} + ∑_{P ∈ S} {f_P, c_P}` has tame value one at every place. -/
theorem exists_tame_blochCorrection_eq_one [DecidableEq F] (hS : ∀ P ∈ S, C • P = 0)
    (hsupp : ∀ Q : Place F W.FunctionField,
      (Q.ord (f : W.FunctionField) ≠ 0 ∨ Q.ord (g : W.FunctionField) ≠ 0) →
        Q = Place.infinity W ∨ ∃ P ∈ S, Q = (W.pointEquivDegreeOnePlace P).val) :
    ∃ (fP : W.Point → W.FunctionFieldˣ) (c : W.Point → Fˣ),
      (∀ P ∈ S, Divisor.principal W.isFunctionField (fP P) =
        C • (WeilDivisor.ofPoint (W.pointEquivDegreeOnePlace P).val -
          WeilDivisor.ofPoint (Place.infinity W))) ∧
      (∀ P ∈ S, (W.pointEquivDegreeOnePlace P).val.tameValue f g =
        Units.map (algebraMap F (W.pointEquivDegreeOnePlace P).val.ResidueField : F →* _) (c P)) ∧
      ∀ Q : Place F W.FunctionField, tame Q (blochCorrection C f g S fP c) = 1 := by
  choose! fP hfP using fun P hP ↦ W.exists_principal_eq_zsmul_ofPoint_sub_infinity (hS P hP)
  choose c hc using fun P : W.Point ↦ Place.exists_eq_map_algebraMap_of_degree_eq_one
    (W.pointEquivDegreeOnePlace P).property ((W.pointEquivDegreeOnePlace P).val.tameValue f g)
  exact ⟨fP, c, hfP, fun P _ ↦ hc P, W.tame_blochCorrection_eq_one hsupp hfP fun P _ ↦ hc P⟩

end WeierstrassCurve.Affine
