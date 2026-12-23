/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.ZeroLocus

/-!
# Restricting rational functions along a morphism

Let `X` be an integral scheme and `i : V ⟶ X` a morphism from an irreducible scheme, for instance
an integral closed subscheme. A nonzero rational function `f` on `X` that is a unit `a` of the local
ring of `X` at the image of the generic point of `V` restricts to the nonzero rational function
`f|_V` on `V`, the image of `a` under the stalk map of `i`.

At a point whose local ring is a discrete valuation ring, for instance a codimension-one point of
a normal locally Noetherian scheme, a nonzero rational function of order zero is a unit. For two
nonzero rational functions `x`, `y` and a point `w`, the function `y ^ ord_w(x) / x ^ ord_w(y)` has
order zero at `w`; up to the sign `(-1) ^ (ord_w(x) ord_w(y))`, its restriction to the closure of a
codimension-one point `w` is the tame symbol of `y` and `x` at `w`, in the convention of
`Valuation.tameSymbol`.

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.restrictFunction i f`: the restriction `f|_V` of a nonzero rational
  function `f` on `X` along `i : V ⟶ X`, when `f` is a unit at the image of the generic point of
  `V`.
* `TauCeti.AlgebraicGeometry.Scheme.tameQuotient x y w`: the rational function
  `y ^ ord_w(x) / x ^ ord_w(y)`, of order zero at `w`.

## Main results

* `TauCeti.AlgebraicGeometry.Scheme.exists_isUnit_algebraMap_eq_of_ord_eq_zero`: a nonzero
  rational function of order zero at a point whose local ring is a discrete valuation ring is a unit
  there.
* `AlgebraicGeometry.Scheme.Hom.restrictFunction_mul_of_isUnit`: the restriction along `i` is
  multiplicative on functions that are units at the image of the generic point of `V`.
* `AlgebraicGeometry.Scheme.Hom.restrictFunction_mul`: the restriction along `i` is multiplicative
  on functions of order zero at the image of the generic point of `V`, when the local ring there is
  a discrete valuation ring.
-/

public section

open AlgebraicGeometry Order

universe u

namespace TauCeti.AlgebraicGeometry.Scheme

variable {X : Scheme.{u}} [IsIntegral X]

/-- **Functions of order zero are units.** If the local ring at `p` is a discrete valuation ring,
for instance at a codimension-one point of a normal locally Noetherian scheme
(`TauCeti.AlgebraicGeometry.IsNormalScheme.isDiscreteValuationRing_stalk`), a nonzero rational
function of order zero at `p` is the image of a unit of that local ring. -/
theorem exists_isUnit_algebraMap_eq_of_ord_eq_zero [IsLocallyNoetherian X] {p : X}
    [IsDiscreteValuationRing (X.presheaf.stalk p)] {f : X.functionFieldˣ}
    (hf : X.ord (f : X.functionField) p = 0) :
    ∃ a : X.presheaf.stalk p, IsUnit a ∧ algebraMap _ X.functionField a = f := by
  have hp : coheight p = 1 := AlgebraicGeometry.Scheme.coheight_eq_one_of_isDiscreteValuationRing
  obtain ⟨a, ha⟩ := (AlgebraicGeometry.Scheme.exists_algebraMap_eq_iff_ord_nonneg (x := p)
    (f : X.functionField)).mpr hf.ge
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact f.ne_zero (by rw [← ha, map_zero])
  refine ⟨a, (ord_algebraMap_eq_zero_iff_isUnit hp ha0).mp (by rwa [ha]), ha⟩

section TameQuotient

variable [IsLocallyNoetherian X]

/-- The rational function `y ^ ord_w(x) / x ^ ord_w(y)` of two nonzero rational functions `x` and
`y` at a point `w`. It has order zero at `w` (`TauCeti.AlgebraicGeometry.Scheme.ord_tameQuotient`);
up to the sign `(-1) ^ (ord_w(x) ord_w(y))`, its residue at a codimension-one point is the tame
symbol of `y` and `x`. -/
noncomputable def tameQuotient (x y : X.functionFieldˣ) (w : X) : X.functionFieldˣ :=
  y ^ X.ord (x : X.functionField) w / x ^ X.ord (y : X.functionField) w

/-- `tameQuotient x y w` is `y ^ ord_w(x) / x ^ ord_w(y)`. -/
theorem tameQuotient_def (x y : X.functionFieldˣ) (w : X) :
    tameQuotient x y w = y ^ X.ord (x : X.functionField) w / x ^ X.ord (y : X.functionField) w :=
  (rfl)

/-- `y ^ ord_w(x) / x ^ ord_w(y)` has order zero at `w`. -/
@[simp]
theorem ord_tameQuotient (x y : X.functionFieldˣ) (w : X) :
    X.ord (tameQuotient x y w : X.functionField) w = 0 := by
  rw [tameQuotient, Units.val_div_eq_div_val, Units.val_zpow_eq_zpow_val,
    Units.val_zpow_eq_zpow_val,
    AlgebraicGeometry.Scheme.ord_div _ (zpow_ne_zero _ y.ne_zero) (zpow_ne_zero _ x.ne_zero),
    AlgebraicGeometry.Scheme.ord_zpow, AlgebraicGeometry.Scheme.ord_zpow, mul_comm, sub_self]

/-- Exchanging `x` and `y` inverts `y ^ ord_w(x) / x ^ ord_w(y)`. -/
theorem tameQuotient_swap (x y : X.functionFieldˣ) (w : X) :
    tameQuotient y x w = (tameQuotient x y w)⁻¹ := by
  rw [tameQuotient, tameQuotient, inv_div]

/-- `y ^ ord_w(x) / x ^ ord_w(y)` is multiplicative in `y`. -/
theorem tameQuotient_mul_right (x y₁ y₂ : X.functionFieldˣ) (w : X) :
    tameQuotient x (y₁ * y₂) w = tameQuotient x y₁ w * tameQuotient x y₂ w := by
  rw [tameQuotient, tameQuotient, tameQuotient, Units.val_mul,
    AlgebraicGeometry.Scheme.ord_mul y₁.ne_zero y₂.ne_zero, mul_zpow, zpow_add, div_mul_div_comm]

/-- `x ^ ord_w(x) / x ^ ord_w(x) = 1`. -/
@[simp]
theorem tameQuotient_self (x : X.functionFieldˣ) (w : X) : tameQuotient x x w = 1 :=
  div_self' _

end TameQuotient

end TauCeti.AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.Scheme.Hom

variable {V X : Scheme.{u}} [IsIntegral X] [IrreducibleSpace V] (i : V ⟶ X)

open Classical in
/-- The restriction `f|_V` of a nonzero rational function `f` on `X` along `i : V ⟶ X`, when `f` is
a unit at the image of the generic point of `V`: the image under the stalk map of `i` of the unit
germ of `f` there (`AlgebraicGeometry.Scheme.Hom.restrictFunction_eq`), which is unique because `X`
is integral. It is `1` when `f` is not a unit at that point. On a normal locally Noetherian scheme,
a function of order zero at a codimension-one point is a unit there
(`TauCeti.AlgebraicGeometry.Scheme.exists_isUnit_algebraMap_eq_of_ord_eq_zero`); otherwise
`AlgebraicGeometry.Scheme.Hom.restrictFunction_of_not_isUnit` gives the value `1`. -/
noncomputable def restrictFunction (f : X.functionFieldˣ) : V.functionFieldˣ :=
  if h : ∃ a : X.presheaf.stalk (i (genericPoint V)), IsUnit a ∧
      algebraMap _ X.functionField a = f then
    Units.map (i.stalkMap _).hom.toMonoidHom h.choose_spec.1.unit
  else 1

variable {i} in
/-- **The restriction of a rational function.** If `a` is a unit germ of `f` at the image of the
generic point of `V`, then the restriction of `f` along `i` is the image of `a`. -/
theorem restrictFunction_eq {f : X.functionFieldˣ} {a : X.presheaf.stalk (i (genericPoint V))}
    (ha : IsUnit a) (haf : algebraMap _ X.functionField a = f) :
    i.restrictFunction f = Units.map (i.stalkMap _).hom.toMonoidHom ha.unit := by
  have h : ∃ a : X.presheaf.stalk (i (genericPoint V)), IsUnit a ∧
      algebraMap _ X.functionField a = f := ⟨a, ha, haf⟩
  rw [restrictFunction, dite_eq_left h]
  -- The chosen germ is `a`, since germs of rational functions on an integral scheme are
  -- determined by their images in the function field.
  obtain rfl : h.choose = a := FaithfulSMul.algebraMap_injective _ X.functionField
    (h.choose_spec.2.trans haf.symm)
  -- The units `h.choose_spec.1.unit` and `ha.unit` now agree by proof irrelevance.
  rfl

/-- The restriction of the constant function `1` is `1`. -/
@[simp]
theorem restrictFunction_one : i.restrictFunction 1 = 1 := by
  rw [restrictFunction_eq isUnit_one (map_one _)]
  ext
  simp

variable {i} in
/-- The restriction of a function that is not a unit at the image of the generic point of `V` is
the junk value `1`. -/
theorem restrictFunction_of_not_isUnit {f : X.functionFieldˣ}
    (h : ∀ a : X.presheaf.stalk (i (genericPoint V)), algebraMap _ X.functionField a = f →
      ¬IsUnit a) :
    i.restrictFunction f = 1 := by
  simp only [restrictFunction, dite_eq_right_iff]
  rintro ⟨a, ha, haf⟩
  exact absurd ha (h a haf)

variable {i} in
/-- **Restriction is multiplicative** on functions that are units at the image of the generic point
of `V`. -/
theorem restrictFunction_mul_of_isUnit {f g : X.functionFieldˣ}
    {a b : X.presheaf.stalk (i (genericPoint V))} (ha : IsUnit a)
    (haf : algebraMap _ X.functionField a = f) (hb : IsUnit b)
    (hbg : algebraMap _ X.functionField b = g) :
    i.restrictFunction (f * g) = i.restrictFunction f * i.restrictFunction g := by
  rw [restrictFunction_eq ha haf, restrictFunction_eq hb hbg,
    restrictFunction_eq (ha.mul hb) (by rw [map_mul, haf, hbg, Units.val_mul]), ← map_mul]
  congr 1
  ext
  simp

variable {i} in
/-- Restriction commutes with inversion on functions that are units at the image of the generic
point of `V`. -/
theorem restrictFunction_inv_of_isUnit {f : X.functionFieldˣ}
    {a : X.presheaf.stalk (i (genericPoint V))} (ha : IsUnit a)
    (haf : algebraMap _ X.functionField a = f) :
    i.restrictFunction f⁻¹ = (i.restrictFunction f)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← restrictFunction_mul_of_isUnit (ha.unit⁻¹).isUnit
    (by rw [map_units_inv, IsUnit.unit_spec, haf, Units.val_inv_eq_inv_val]) ha haf,
    inv_mul_cancel, restrictFunction_one]

/-- **Restriction is multiplicative** on functions of order zero at the image of the generic point
of `V`, when the local ring there is a discrete valuation ring, for instance at a codimension-one
point of a normal locally Noetherian scheme. -/
theorem restrictFunction_mul [IsLocallyNoetherian X]
    [IsDiscreteValuationRing (X.presheaf.stalk (i (genericPoint V)))] {f g : X.functionFieldˣ}
    (hf : X.ord (f : X.functionField) (i (genericPoint V)) = 0)
    (hg : X.ord (g : X.functionField) (i (genericPoint V)) = 0) :
    i.restrictFunction (f * g) = i.restrictFunction f * i.restrictFunction g := by
  obtain ⟨a, ha, haf⟩ :=
    TauCeti.AlgebraicGeometry.Scheme.exists_isUnit_algebraMap_eq_of_ord_eq_zero hf
  obtain ⟨b, hb, hbg⟩ :=
    TauCeti.AlgebraicGeometry.Scheme.exists_isUnit_algebraMap_eq_of_ord_eq_zero hg
  exact restrictFunction_mul_of_isUnit ha haf hb hbg

/-- Restriction commutes with inversion on functions of order zero at the image of the generic point
of `V`, when the local ring there is a discrete valuation ring. -/
theorem restrictFunction_inv [IsLocallyNoetherian X]
    [IsDiscreteValuationRing (X.presheaf.stalk (i (genericPoint V)))] {f : X.functionFieldˣ}
    (hf : X.ord (f : X.functionField) (i (genericPoint V)) = 0) :
    i.restrictFunction f⁻¹ = (i.restrictFunction f)⁻¹ := by
  obtain ⟨a, ha, haf⟩ :=
    TauCeti.AlgebraicGeometry.Scheme.exists_isUnit_algebraMap_eq_of_ord_eq_zero hf
  exact restrictFunction_inv_of_isUnit ha haf

end AlgebraicGeometry.Scheme.Hom
