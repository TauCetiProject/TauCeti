/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Basic
public import TauCeti.FieldTheory.FunctionField.Place.Map
public import TauCeti.RingTheory.Norm.Units
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.RingTheory.Valuation.UnitGroup
import TauCeti.RingTheory.Valuation.ValuationSubring

/-!
# The residue of a function at a place, and its norm to the constants

A function `f` that is a unit at a place `P` has a nonzero residue `f(P)` in the residue field
`F_P`, and pushing that residue down to the constants `k` by the field norm gives a value that
does not depend on `P` for its home. This file builds those two maps and extends the second by
`1` to a total function of the place.

The norm is what makes a *product over places* possible at all: `f(P)` lives in `F_P`, which
varies with `P`, so without a common target the factors of a product like Weil reciprocity's
`f(div g)` would live in different fields.

**The norm is the classical field norm exactly when `F_P` is finite over `k`.** `Algebra.norm` is
`LinearMap.det` of multiplication, so on a residue field that is *not* module-finite over `k` it
takes Mathlib's junk value `1` (`Algebra.norm_eq_one_of_not_module_finite`), and then so does
`normResidue`. That regime never arises where this API is meant to be used: over a function field
every place has finite residue degree, by `TauCeti.Place.finiteDimensional_residueField`. The
definitions below are stated without a finiteness hypothesis for the reason
`TauCeti.Place.degree` is — the hypothesis would be unused in the term, since `Algebra.norm` does
not consume one — so the guarantee is recorded here rather than in the signature.

## Main definitions

* `TauCeti.Place.residueUnit`: the residue `f(P)` of a function that is a unit at `P`, as a unit
  of the residue field.
* `TauCeti.Place.normResidue`: the norm to `k` of that residue, as a unit of `k`.
* `TauCeti.Place.normResidueOrOne`: the same, extended by `1` at the places where `f` is not a
  unit, so that it is a total function of the place. Totality is what lets
  `TauCeti.Divisor.eval` be a homomorphism outright.

## Main results

* `TauCeti.Place.coe_residueUnit` and `TauCeti.Place.coe_normResidue`: the underlying field values
  of the two units: `IsLocalRing.residue` and the `Algebra.norm` of it. Both are `@[simp]`, and
  are named after `TauCeti.Algebra.coe_normUnits`, the adjacent lemma of the same shape.
* `TauCeti.Place.normResidueOrOne_of_ord_eq_zero` and
  `TauCeti.Place.normResidueOrOne_of_ord_ne_zero`: the two branches of the total extension.
* `TauCeti.Place.normUnits_residueUnit_eq_normResidueOrOne`: the norm of the residue of a unit at
  `P` is its total local factor.
* `TauCeti.Place.normResidueOrOne_map_algebraMap`: the local factor of a nonzero constant `c` is
  `c ^ deg P`.
* `TauCeti.Place.ord_mul_eq_zero`, `ord_inv_eq_zero` and `ord_div_eq_zero`
  (in `Place/Basic.lean`): admissibility is a subgroup condition on `Fˣ`. They are public because
  `residueUnit` carries its admissibility proof as an argument, so a law about `f * g`, `f⁻¹` or
  `f / g` has to name a proof for the *composite* in its own left-hand side; these are those
  names. The identity case needs no such lemma — `((1 : Fˣ) : F)` is `1` definitionally, so
  `TauCeti.Place.ord_one` already has the right type.
* `TauCeti.Place.residueUnit_eq_map_unitGroupToResidueFieldUnits`: `residueUnit` is the residue
  of a unit of the valuation subring of the valuation of `P`, read in `P.ResidueField`.
* `TauCeti.Place.residueUnit_eq_map_algebraMap_iff`: the residue of `f` at `P` is the constant `c`
  exactly when `f - c` vanishes at `P`.
* `TauCeti.Place.hasFiniteMulSupport_normUnits`, `TauCeti.Place.finprod_normUnits_mul` and
  `TauCeti.Place.finprod_normUnits_mulSingle`: for families of units of the residue fields at all
  places, the finiteness, the multiplicativity and the one-place case of the product of the norms.
* `TauCeti.totalNormHom k F`: this product of the norms to `k`, as a homomorphism on the direct
  sum of the groups of units of the residue fields at all places (`TauCeti.totalNormHom_apply`).
* `TauCeti.Place.residueUnit_map`: the residue is invariant under isomorphisms of function fields.
* The group laws in the function: `residueUnit_one`, `residueUnit_neg_one`, `residueUnit_mul`,
  `residueUnit_inv`, `residueUnit_div` and their `normResidue` counterparts, together with
  `normResidueOrOne_one`, `normResidueOrOne_mul`, `normResidueOrOne_inv` and
  `normResidueOrOne_div` for the total form.
  Each partial law assumes only what its *inputs* need — `residueUnit_one` and `normResidue_one`
  assume nothing at all — and derives the composite's order itself. The total form is asymmetric:
  `normResidueOrOne_mul` and `normResidueOrOne_div` need both arguments admissible, while
  `normResidueOrOne_inv` needs nothing, since `ord_P f⁻¹ = -ord_P f` vanishes exactly when
  `ord_P f` does.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.8 — the local factors
  of the divisor evaluation used there to construct the Weil pairing.
-/

public section

namespace TauCeti.Place

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- The element of `𝒪_P`'s unit group named by a unit of order zero.

This is the **only** place the subtype representation of `ValuationSubring.unitGroup` is used.
That group is a subgroup of `Fˣ`, so its operations are computed on values, and the four laws
below — product, identity, inverse, integer power — are therefore `rfl`. Every group law for
`residueUnit` and `normResidue` is one of them pushed through a `MonoidHom`, or, in the case of
the quotient laws, a product and an inverse composed. -/
private def unitGroupMk (P : Place k F) (f : Fˣ) (hf : P.ord (f : F) = 0) :
    P.integers.unitGroup :=
  ⟨f, (P.mem_unitGroup_iff_ord_eq_zero f).2 hf⟩

private theorem coe_unitGroupMk (P : Place k F) (f : Fˣ) (h : P.ord (f : F) = 0) :
    P.integers.unitGroup.subtype (P.unitGroupMk f h) = f := rfl

private theorem coe_unitGroupMulEquiv_unitGroupMk (P : Place k F) (f : Fˣ)
    (hf : P.ord (f : F) = 0) :
    ((P.integers.unitGroupMulEquiv (P.unitGroupMk f hf) : P.integersˣ) : P.integers)
      = ⟨(f : F), P.mem_integers_iff_ord_nonneg.2 hf.ge⟩ := rfl

/-- **The residue `f(P)` of a function that is a unit at `P`**, as a unit of the residue field.
Being a unit is what makes the residue nonzero, which is what lets it be raised to a negative
power in `TauCeti.Divisor.eval`.

This is Mathlib's `ValuationSubring.unitGroupToResidueFieldUnits` at the unit-group element `f`
names, rather than a residue paired with a separate proof that it is nonzero. -/
-- Being the image of a `MonoidHom` is what makes the group laws below `map_one`, `map_mul` and
-- `map_inv`, and the `normResidue` ones those composed with `Algebra.normUnits`, itself a
-- `MonoidHom`.
noncomputable def residueUnit (P : Place k F) (f : Fˣ) (hf : P.ord (f : F) = 0) :
    P.ResidueFieldˣ :=
  P.integers.unitGroupToResidueFieldUnits (P.unitGroupMk f hf)

/-- The residue field element underlying `residueUnit`: the residue of `f` in `𝒪_P / 𝔪_P`. -/
@[simp]
theorem coe_residueUnit (P : Place k F) (f : Fˣ) (hf : P.ord (f : F) = 0) :
    (P.residueUnit f hf : P.ResidueField)
      = IsLocalRing.residue P.integers ⟨(f : F), P.mem_integers_iff_ord_nonneg.2 hf.ge⟩ := by
  rw [residueUnit, ValuationSubring.coe_unitGroupToResidueFieldUnits_apply,
    coe_unitGroupMulEquiv_unitGroupMk]
  -- what remains is `IsLocalRing.residue`'s own definition as `Ideal.Quotient.mk` of the maximal
  -- ideal, not a fact about how the unit group is represented.
  rfl

/-- The residue at a place of a function of order zero is its residue as a unit of the valuation
subring of the valuation of `P`, read in `P.ResidueField` through
`TauCeti.Place.residueFieldEquivValuationSubring`. This is how residues of units computed for a
general valuation `F → ℤᵐ⁰`, such as tame symbols, are compared with `residueUnit`. -/
theorem residueUnit_eq_map_unitGroupToResidueFieldUnits (P : Place k F) {f : Fˣ}
    (hf : P.ord (f : F) = 0) :
    P.residueUnit f hf =
      Units.map (P.residueFieldEquivValuationSubring.symm : _ →* P.ResidueField)
        (P.valuation.valuationSubring.unitGroupToResidueFieldUnits
          ⟨f, (P.valuation.mem_unitGroup_iff_ord_eq_zero f).2 (by rwa [ord_valuation])⟩) := by
  ext
  rw [Units.coe_map, MonoidHom.coe_ofClass, ValuationSubring.coe_unitGroupToResidueFieldUnits_apply,
    ← IsLocalRing.residue_def]
  simp

/-- **The norm to `k` of the residue of a function that is a unit at `P`.** The residue field
varies with `P`; the norm is what puts the value in `k`, the one field all the local factors of
`TauCeti.Divisor.eval` have to share.

This is the classical field norm precisely when `Module.Finite k P.ResidueField` — which
`TauCeti.Place.finiteDimensional_residueField` supplies for every place of a function field.
Absent that, `Algebra.norm` is the junk value `1`
(`Algebra.norm_eq_one_of_not_module_finite`), exactly as `TauCeti.Place.degree` is junk `0`
absent the same hypothesis. -/
-- Finiteness is documented rather than assumed: `Algebra.normUnits` consumes no such argument, so
-- a hypothesis here would be unused, which `unusedArguments` rejects. `TauCeti.Place.degree`
-- records the same convention for `Module.finrank`.
noncomputable def normResidue (P : Place k F) (f : Fˣ) (hf : P.ord (f : F) = 0) : kˣ :=
  Algebra.normUnits k (P.residueUnit f hf)

/-- The element of `k` underlying `normResidue`: the norm of the residue. -/
@[simp]
theorem coe_normResidue (P : Place k F) (f : Fˣ) (hf : P.ord (f : F) = 0) :
    (P.normResidue f hf : k) = Algebra.norm k (P.residueUnit f hf : P.ResidueField) := by
  simp [normResidue]

/-- `normResidue` extended by `1` where `f` is not a unit, making it a total function of the
place. `1` is the only workable neutral value: the coefficient of a place in a divisor is an
*integer*, so the local factor is raised to a possibly negative power, and only a value in `kˣ`
survives that. -/
noncomputable def normResidueOrOne (P : Place k F) (f : Fˣ) : kˣ :=
  if hf : P.ord (f : F) = 0 then P.normResidue f hf else 1

/-- Where `f` is a unit at `P`, the total local factor is the genuine norm of the residue. -/
@[simp]
theorem normResidueOrOne_of_ord_eq_zero {P : Place k F} {f : Fˣ} (hf : P.ord (f : F) = 0) :
    P.normResidueOrOne f = P.normResidue f hf := by
  simp [normResidueOrOne, hf]

/-- The norm of the residue of a function that is a unit at `P` is its total local factor. -/
theorem normUnits_residueUnit_eq_normResidueOrOne {P : Place k F} {f : Fˣ}
    (hf : P.ord (f : F) = 0) :
    Algebra.normUnits k (P.residueUnit f hf) = P.normResidueOrOne f :=
  (normResidueOrOne_of_ord_eq_zero hf).symm

/-- Where `f` is not a unit at `P`, the total local factor is the neutral value `1`. -/
@[simp]
theorem normResidueOrOne_of_ord_ne_zero {P : Place k F} {f : Fˣ} (hf : P.ord (f : F) ≠ 0) :
    P.normResidueOrOne f = 1 := by
  simp [normResidueOrOne, hf]

private theorem unitGroupMk_mul {P : Place k F} {f g : Fˣ} (hf : P.ord (f : F) = 0)
    (hg : P.ord (g : F) = 0) :
    P.unitGroupMk (f * g) (ord_mul_eq_zero hf hg)
      = P.unitGroupMk f hf * P.unitGroupMk g hg := rfl

private theorem unitGroupMk_one (P : Place k F) :
    P.unitGroupMk 1 P.ord_one = 1 := rfl

private theorem unitGroupMk_inv {P : Place k F} {f : Fˣ} (hf : P.ord (f : F) = 0) :
    P.unitGroupMk f⁻¹ (ord_inv_eq_zero hf) = (P.unitGroupMk f hf)⁻¹ := rfl

private theorem unitGroupMk_zpow {P : Place k F} {f : Fˣ} (hf : P.ord (f : F) = 0) (n : ℤ) :
    P.unitGroupMk (f ^ n) (ord_zpow_eq_zero hf n) = P.unitGroupMk f hf ^ n := rfl

/-- **The residue is multiplicative in the function**, at a place where both factors are units:
`(f g)(P) = f(P) · g(P)`. -/
@[simp]
theorem residueUnit_mul {P : Place k F} {f g : Fˣ} (hf : P.ord (f : F) = 0)
    (hg : P.ord (g : F) = 0) :
    P.residueUnit (f * g) (ord_mul_eq_zero hf hg) =
      P.residueUnit f hf * P.residueUnit g hg := by
  rw [residueUnit, residueUnit, residueUnit, ← map_mul, unitGroupMk_mul hf hg]

/-- **The norm of the residue is multiplicative in the function**, at a place where both factors
are units. -/
@[simp]
theorem normResidue_mul {P : Place k F} {f g : Fˣ} (hf : P.ord (f : F) = 0)
    (hg : P.ord (g : F) = 0) :
    P.normResidue (f * g) (ord_mul_eq_zero hf hg) =
      P.normResidue f hf * P.normResidue g hg := by
  rw [normResidue, normResidue, normResidue, residueUnit_mul hf hg, map_mul]

/-- **The residue of the constant `1` is `1`.** -/
@[simp]
theorem residueUnit_one (P : Place k F) :
    P.residueUnit 1 P.ord_one = 1 := by
  rw [residueUnit, ← map_one P.integers.unitGroupToResidueFieldUnits, unitGroupMk_one]

/-- **The residue of the constant `-1` is `-1`.** -/
@[simp]
theorem residueUnit_neg_one (P : Place k F) :
    P.residueUnit (-1) (by simp [ord_neg]) = -1 := by
  rw [residueUnit_eq_map_unitGroupToResidueFieldUnits,
    ValuationSubring.unitGroupToResidueFieldUnits_neg_one, Units.map_neg_one]

/-- **The residue of a nonzero constant `c ∈ kˣ` is `c` itself**, read in the residue field. -/
@[simp]
theorem residueUnit_map_algebraMap (P : Place k F) (c : kˣ) :
    P.residueUnit (Units.map (algebraMap k F : k →* F) c) (by simp) =
      Units.map (algebraMap k P.ResidueField : k →* P.ResidueField) c := by
  ext
  simp only [coe_residueUnit, Units.coe_map, MonoidHom.coe_ofClass, algebraMap_residueField]
  exact congrArg _ (Subtype.ext (IsScalarTower.algebraMap_apply k P.integers F (c : k)))

/-- **The residue of a function is the constant `c` exactly when `f - c` vanishes at `P`.** The
multiplicative form `P.valuation (f - c) < 1` avoids the junk value `ord_P 0 = 0`, which occurs
when `f` is itself the constant `c`. -/
theorem residueUnit_eq_map_algebraMap_iff (P : Place k F) {f : Fˣ} (hf : P.ord (f : F) = 0)
    (c : kˣ) :
    P.residueUnit f hf = Units.map (algebraMap k P.ResidueField : k →* P.ResidueField) c ↔
      P.valuation (f - algebraMap k F c) < 1 := by
  rw [← P.residueUnit_map_algebraMap c, ← Units.val_inj, coe_residueUnit, coe_residueUnit,
    ← P.residueFieldEquivValuationSubring.injective.eq_iff,
    residueFieldEquivValuationSubring_residue, residueFieldEquivValuationSubring_residue,
    P.valuation.residue_eq_residue_iff_sub_lt_one]
  simp

/-- **The local factor of a nonzero constant `c ∈ kˣ` is `c ^ deg P`**: its residue is `c`, whose
norm from the residue field is `c ^ [k(P) : k]`. -/
theorem normResidueOrOne_map_algebraMap (P : Place k F) (c : kˣ) :
    P.normResidueOrOne (Units.map (algebraMap k F : k →* F) c) = c ^ P.degree := by
  rw [← normUnits_residueUnit_eq_normResidueOrOne (by simp), residueUnit_map_algebraMap,
    Algebra.normUnits_unitsMap_algebraMap, degree_eq_finrank]

/-- **The residue inverts with the function**: `f⁻¹(P) = f(P)⁻¹`. -/
@[simp]
theorem residueUnit_inv {P : Place k F} {f : Fˣ} (hf : P.ord (f : F) = 0) :
    P.residueUnit f⁻¹ (ord_inv_eq_zero hf) = (P.residueUnit f hf)⁻¹ := by
  rw [residueUnit, residueUnit, ← map_inv, unitGroupMk_inv hf]

/-- **The residue takes powers with the function**: `(f ^ n)(P) = f(P) ^ n`. -/
@[simp]
theorem residueUnit_zpow {P : Place k F} {f : Fˣ} (hf : P.ord (f : F) = 0) (n : ℤ) :
    P.residueUnit (f ^ n) (ord_zpow_eq_zero hf n) = P.residueUnit f hf ^ n := by
  rw [residueUnit, residueUnit, ← map_zpow, unitGroupMk_zpow hf]

/-- **The residue divides with the function**: `(f / g)(P) = f(P) / g(P)`, at a place where both
are units. -/
@[simp]
theorem residueUnit_div {P : Place k F} {f g : Fˣ} (hf : P.ord (f : F) = 0)
    (hg : P.ord (g : F) = 0) :
    P.residueUnit (f / g) (ord_div_eq_zero hf hg) =
      P.residueUnit f hf / P.residueUnit g hg := by
  -- division is multiplication by an inverse, so this needs no representation lemma of its own
  conv_rhs => rw [div_eq_mul_inv, ← residueUnit_inv hg]
  exact residueUnit_mul hf (ord_inv_eq_zero hg)

/-- **The norm of the residue inverts with the function**: `N(f⁻¹(P)) = N(f(P))⁻¹`. -/
@[simp]
theorem normResidue_inv {P : Place k F} {f : Fˣ} (hf : P.ord (f : F) = 0) :
    P.normResidue f⁻¹ (ord_inv_eq_zero hf) = (P.normResidue f hf)⁻¹ := by
  rw [normResidue, normResidue, residueUnit_inv hf, map_inv]

/-- **The norm of the residue divides with the function**: `N((f / g)(P)) = N(f(P)) / N(g(P))`. -/
@[simp]
theorem normResidue_div {P : Place k F} {f g : Fˣ} (hf : P.ord (f : F) = 0)
    (hg : P.ord (g : F) = 0) :
    P.normResidue (f / g) (ord_div_eq_zero hf hg) =
      P.normResidue f hf / P.normResidue g hg := by
  rw [normResidue, normResidue, normResidue, residueUnit_div hf hg, map_div]

/-- **The norm of the residue takes powers with the function**: `N((f ^ n)(P)) = N(f(P)) ^ n`. -/
@[simp]
theorem normResidue_zpow {P : Place k F} {f : Fˣ} (hf : P.ord (f : F) = 0) (n : ℤ) :
    P.normResidue (f ^ n) (ord_zpow_eq_zero hf n) = P.normResidue f hf ^ n := by
  rw [normResidue, normResidue, residueUnit_zpow hf, map_zpow]

/-- **The total local factor is multiplicative in the function**, at a place where both factors
are units. The hypotheses cannot be dropped: at a place where `f` and `g` have opposite nonzero
orders, `f * g` is a unit while neither factor is, so the left side is a genuine norm and the
right side is `1`. -/
@[simp]
theorem normResidueOrOne_mul {P : Place k F} {f g : Fˣ} (hf : P.ord (f : F) = 0)
    (hg : P.ord (g : F) = 0) :
    P.normResidueOrOne (f * g) = P.normResidueOrOne f * P.normResidueOrOne g := by
  rw [normResidueOrOne_of_ord_eq_zero (ord_mul_eq_zero hf hg),
    normResidueOrOne_of_ord_eq_zero hf, normResidueOrOne_of_ord_eq_zero hg,
    normResidue_mul hf hg]

/-- For a function of order zero at `P`, multiplication by a nonzero constant scales its local
norm by that constant raised to the degree of the place. -/
theorem normResidueOrOne_map_algebraMap_mul {P : Place k F} {f : Fˣ}
    (hf : P.ord (f : F) = 0) (c : kˣ) :
    P.normResidueOrOne (Units.map (algebraMap k F : k →* F) c * f) =
      c ^ P.degree * P.normResidueOrOne f := by
  rw [normResidueOrOne_mul (P.ord_algebraMap c) hf, normResidueOrOne_map_algebraMap]

/-- The residue of the constant `1` has norm `1`. -/
@[simp]
theorem normResidue_one (P : Place k F) :
    P.normResidue 1 P.ord_one = 1 := by
  rw [normResidue, residueUnit_one, map_one]

-- Not `@[simp]`: since `normResidueOrOne_of_ord_eq_zero` is `@[simp]` and `simp` can discharge
-- `ord_P 1 = 0` on its own, the total form is rewritten to `normResidue` before this could fire.
-- `normResidue_one` above is the `@[simp]` rule for that normal form.
/-- The constant `1` has local factor `1`. -/
theorem normResidueOrOne_one (P : Place k F) : P.normResidueOrOne (1 : Fˣ) = 1 := by
  rw [normResidueOrOne_of_ord_eq_zero P.ord_one, normResidue_one]

/-- **Inversion needs no admissibility hypothesis.** `ord_P f⁻¹ = -ord_P f` vanishes exactly when
`ord_P f` does, so the two places of `normResidueOrOne`'s case split correspond under inversion
and both branches invert. Contrast `normResidueOrOne_mul`, where the hypotheses cannot be
dropped: a product can leave the subgroup `{ord_P = 0}` open on neither factor. -/
@[simp]
theorem normResidueOrOne_inv (P : Place k F) (f : Fˣ) :
    P.normResidueOrOne f⁻¹ = (P.normResidueOrOne f)⁻¹ := by
  by_cases hf : P.ord (f : F) = 0
  · rw [normResidueOrOne_of_ord_eq_zero (ord_inv_eq_zero hf),
      normResidueOrOne_of_ord_eq_zero hf, normResidue_inv hf]
  · have hfinv : P.ord ((f⁻¹ : Fˣ) : F) ≠ 0 :=
      fun h ↦ hf (by simpa using ord_inv_eq_zero h)
    rw [normResidueOrOne_of_ord_ne_zero hfinv, normResidueOrOne_of_ord_ne_zero hf, inv_one]

/-- **Powers need no admissibility hypothesis**, for the same reason as `normResidueOrOne_inv`:
where `f` is not a unit neither is any nonzero power of it, and both sides are `1`. -/
@[simp]
theorem normResidueOrOne_zpow (P : Place k F) (f : Fˣ) (n : ℤ) :
    P.normResidueOrOne (f ^ n) = P.normResidueOrOne f ^ n := by
  by_cases hf : P.ord (f : F) = 0
  · rw [normResidueOrOne_of_ord_eq_zero (ord_zpow_eq_zero hf n),
      normResidueOrOne_of_ord_eq_zero hf, normResidue_zpow hf]
  · rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have h : P.ord ((f ^ n : Fˣ) : F) ≠ 0 := by
        rw [Units.val_zpow_eq_zpow_val, P.ord_zpow]
        exact mul_ne_zero hn hf
      rw [normResidueOrOne_of_ord_ne_zero h, normResidueOrOne_of_ord_ne_zero hf, one_zpow]

/-- **The total local factor divides in the function**, at a place where both arguments are
units. Like `normResidueOrOne_mul`, and unlike `normResidueOrOne_inv`, the hypotheses cannot be
dropped: a quotient can be a unit where neither argument is. -/
@[simp]
theorem normResidueOrOne_div {P : Place k F} {f g : Fˣ} (hf : P.ord (f : F) = 0)
    (hg : P.ord (g : F) = 0) :
    P.normResidueOrOne (f / g) = P.normResidueOrOne f / P.normResidueOrOne g := by
  rw [div_eq_mul_inv, normResidueOrOne_mul hf (ord_inv_eq_zero hg),
    normResidueOrOne_inv, div_eq_mul_inv]

/-- The residue of a finite product of local units is the product of their residues. -/
@[simp]
theorem residueUnit_prod {ι : Type*} (P : Place k F) (s : Finset ι) (f : ι → Fˣ)
    (h : ∀ i ∈ s, P.ord (f i) = 0) :
    P.residueUnit (∏ i ∈ s, f i) (ord_prod_eq_zero h) =
      ∏ i : s, P.residueUnit (f i) (h i i.prop) := by
  simp only [residueUnit, ← map_prod]
  apply congrArg P.integers.unitGroupToResidueFieldUnits
  apply P.integers.unitGroup.subtype_injective
  simp only [map_prod, coe_unitGroupMk, Finset.prod_coe_sort]

/-- The residue norm preserves finite products of local units. -/
@[simp]
theorem normResidue_prod {ι : Type*} (P : Place k F) (s : Finset ι) (f : ι → Fˣ)
    (h : ∀ i ∈ s, P.ord (f i) = 0) :
    P.normResidue (∏ i ∈ s, f i) (ord_prod_eq_zero h) =
      ∏ i : s, P.normResidue (f i) (h i i.prop) := by
  simp only [normResidue, residueUnit_prod P s f h, map_prod]

/-- The total residue norm is multiplicative on finite products of local units. -/
@[simp]
theorem normResidueOrOne_prod {ι : Type*} (P : Place k F) (s : Finset ι)
    (f : ι → Fˣ) (h : ∀ i ∈ s, P.ord (f i) = 0) :
    P.normResidueOrOne (∏ i ∈ s, f i) = ∏ i ∈ s, P.normResidueOrOne (f i) := by
  rw [normResidueOrOne_of_ord_eq_zero (ord_prod_eq_zero h), normResidue_prod P s f h,
    ← Finset.prod_coe_sort s (fun i ↦ P.normResidueOrOne (f i))]
  exact Finset.prod_congr rfl fun i _ ↦ (normResidueOrOne_of_ord_eq_zero (h i i.prop)).symm

/-- Multiplying a signed product of units at `P` by a constant `c ∈ kˣ` multiplies its
residue norm by `c ^ deg P`. -/
theorem normResidueOrOne_map_algebraMap_mul_prod_zpow {ι : Type*} (P : Place k F)
    (s : Finset ι) (u : ι → Fˣ) (x : ι → ℤ) (hu : ∀ i ∈ s, P.ord (u i) = 0) (c : kˣ) :
    P.normResidueOrOne (Units.map (algebraMap k F : k →* F) c * ∏ i ∈ s, u i ^ x i) =
      c ^ P.degree * ∏ i ∈ s, P.normResidueOrOne (u i) ^ x i := by
  have h (i : ι) (hi : i ∈ s) : P.ord ↑(u i ^ x i) = 0 :=
    ord_zpow_eq_zero (hu i hi) (x i)
  rw [normResidueOrOne_mul (by simp) (ord_prod_eq_zero h), normResidueOrOne_map_algebraMap,
    normResidueOrOne_prod P s _ h]
  simp_rw [normResidueOrOne_zpow]

/-- The residue at the transported place `P.map e` of the image under `e` of a function `f` of order
zero is the image of the residue of `f` at `P`. -/
@[simp]
theorem residueUnit_map {F' : Type*} [Field F'] [Algebra k F'] (e : F ≃ₐ[k] F') (P : Place k F)
    {f : Fˣ} (hf : P.ord (f : F) = 0) :
    (P.map e).residueUnit (Units.map (e : F →* F') f) (by simpa using hf) =
      Units.map (residueFieldEquivMap e P : P.ResidueField →* (P.map e).ResidueField)
        (P.residueUnit f hf) := by
  ext
  simp only [coe_residueUnit, Units.coe_map, MonoidHom.coe_ofClass, residueFieldEquivMap_residue]
  exact congrArg _ (Subtype.ext (by simp))

/-! ### Families of units of the residue fields -/

/-- The norms of a family of units of the residue fields have finite support if the family does. -/
theorem hasFiniteMulSupport_normUnits {w : ∀ P : Place k F, P.ResidueFieldˣ}
    (hw : {P | w P ≠ 1}.Finite) : Function.HasFiniteMulSupport fun P ↦ Algebra.normUnits k (w P) :=
  hw.subset fun P hP h ↦ hP (by simp [h])

/-- The product over all places of the norms to `k` is multiplicative on the families of units of
the residue fields whose norms have finite support. -/
theorem finprod_normUnits_mul {v w : ∀ P : Place k F, P.ResidueFieldˣ}
    (hv : Function.HasFiniteMulSupport fun P ↦ Algebra.normUnits k (v P))
    (hw : Function.HasFiniteMulSupport fun P ↦ Algebra.normUnits k (w P)) :
    ∏ᶠ P, Algebra.normUnits k ((v * w) P) =
      (∏ᶠ P, Algebra.normUnits k (v P)) * ∏ᶠ P, Algebra.normUnits k (w P) := by
  simp only [Pi.mul_apply, map_mul]
  exact finprod_mul_distrib hv hw

/-- The product of the norms of a family concentrated at one place is the norm of its value
there. -/
@[simp]
theorem finprod_normUnits_mulSingle [DecidableEq (Place k F)] (P : Place k F)
    (u : P.ResidueFieldˣ) :
    ∏ᶠ Q, Algebra.normUnits k ((Pi.mulSingle P u : ∀ Q : Place k F, Q.ResidueFieldˣ) Q) =
      Algebra.normUnits k u := by
  rw [finprod_congr fun Q ↦ Pi.apply_mulSingle
    (fun Q : Place k F ↦ (Algebra.normUnits k : Q.ResidueFieldˣ → kˣ)) (fun _ ↦ map_one _) P u Q,
    finprod_mulSingle]

end TauCeti.Place

/-! ### The total norm -/

namespace TauCeti

open scoped DirectSum

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

variable (k F) in
open scoped Classical in
/-- The **total norm** `⨁_P k(P)ˣ → kˣ`, written additively: the product of the norms
`N_{k(P)/k}`. -/
noncomputable def totalNormHom : (⨁ P : Place k F, Additive P.ResidueFieldˣ) →+ Additive kˣ :=
  DirectSum.toAddMonoid fun _ ↦ (Algebra.normUnits k).toAdditive

@[simp]
theorem totalNormHom_of [DecidableEq (Place k F)] (P : Place k F) (u : Additive P.ResidueFieldˣ) :
    totalNormHom k F (DirectSum.of (fun P : Place k F ↦ Additive P.ResidueFieldˣ) P u) =
      .ofMul (Algebra.normUnits k u.toMul) := by
  rw [totalNormHom]
  refine .trans ?_ (DirectSum.toAddMonoid_of (γ := Additive kˣ)
    (fun P : Place k F ↦ (Algebra.normUnits k : P.ResidueFieldˣ →* kˣ).toAdditive) P u)
  congr!

/-- The total norm is the product over all places of the norms. -/
theorem totalNormHom_apply (w : ⨁ P : Place k F, Additive P.ResidueFieldˣ) :
    totalNormHom k F w = .ofMul (∏ᶠ P, Algebra.normUnits k (w P).toMul) := by
  classical
  have hfin (v : ⨁ P : Place k F, Additive P.ResidueFieldˣ) :=
    Place.hasFiniteMulSupport_normUnits (w := fun P ↦ (v P).toMul) (DFinsupp.finite_support v)
  induction w using DirectSum.induction_on with
  | zero => simp
  | of P u =>
    rw [totalNormHom_of, ← Place.finprod_normUnits_mulSingle P u.toMul]
    refine congrArg _ (finprod_congr fun Q ↦ congrArg _ ?_)
    rcases eq_or_ne Q P with rfl | hQ
    · simp
    · rw [Pi.mulSingle_eq_of_ne hQ, DirectSum.of_eq_of_ne _ _ _ hQ, toMul_zero]
  | add v w hv hw =>
    rw [map_add, hv, hw, ← ofMul_mul, ← Place.finprod_normUnits_mul (hfin v) (hfin w)]
    rfl

end TauCeti
