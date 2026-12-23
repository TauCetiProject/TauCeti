/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.OrderOfVanishing.Basic
public import TauCeti.AlgebraicGeometry.Scheme.Normal
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.ZeroLocus

/-!
# Restricting rational functions along a morphism

Let `X` be an integral scheme and `i : V ⟶ X` a morphism from an irreducible scheme, for instance
an integral closed subscheme. A nonzero rational function `f` on `X` that is a unit `a` of the local
ring of `X` at the image of the generic point of `V` restricts to the nonzero rational function
`f|_V` on `V`, the image of `a` under the stalk map of `i`.

On a normal locally Noetherian scheme the local ring at a codimension-one point is a discrete
valuation ring, so a nonzero rational function of order zero there is a unit. For two nonzero
rational functions `x`, `y` and a point `w`, the function `y ^ ord_w(x) / x ^ ord_w(y)` has order
zero at `w`; up to the sign `(-1) ^ (ord_w(x) ord_w(y))`, its restriction to the closure of a
codimension-one point `w` is the tame symbol of `y` and `x` at `w`, in the convention of
`Valuation.tameSymbol`.

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.restrictFunction i f`: the restriction `f|_V` of a nonzero rational
  function `f` on `X` along `i : V ⟶ X`, when `f` is a unit at the image of the generic point of
  `V`.
* `TauCeti.AlgebraicGeometry.Scheme.tameQuotient x y w`: the rational function
  `y ^ ord_w(x) / x ^ ord_w(y)`, of order zero at `w`.

## Main results

* `TauCeti.AlgebraicGeometry.Scheme.exists_isUnit_algebraMap_eq_of_ord_eq_zero`: on a normal
  locally Noetherian scheme, a nonzero rational function of order zero at a codimension-one point is
  a unit there.
* `AlgebraicGeometry.Scheme.Hom.restrictFunction_mul`: on a normal locally Noetherian scheme, the
  restriction along `i` is multiplicative on functions of order zero at the image of the generic
  point of `V`, when that point has codimension one.
-/

public section

open AlgebraicGeometry Order

universe u

namespace TauCeti.AlgebraicGeometry.Scheme

variable {X : Scheme.{u}} [IsIntegral X]

/-- **Functions of order zero are units.** On a normal locally Noetherian scheme, a nonzero rational
function of order zero at a codimension-one point `p` is the image of a unit of the local ring at
`p`, which is a discrete valuation ring. -/
theorem exists_isUnit_algebraMap_eq_of_ord_eq_zero [IsLocallyNoetherian X] [IsNormalScheme X]
    {p : X} (hp : coheight p = 1) {f : X.functionFieldˣ} (hf : X.ord (f : X.functionField) p = 0) :
    ∃ a : X.presheaf.stalk p, IsUnit a ∧ algebraMap _ X.functionField a = f := by
  have := IsNormalScheme.isDiscreteValuationRing_stalk p hp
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
(`TauCeti.AlgebraicGeometry.Scheme.exists_isUnit_algebraMap_eq_of_ord_eq_zero`). -/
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

/-- **Restriction is multiplicative** on a normal locally Noetherian scheme, for functions of order
zero at the image of the generic point of `V`, when that point has codimension one. -/
theorem restrictFunction_mul [IsLocallyNoetherian X]
    [TauCeti.AlgebraicGeometry.IsNormalScheme X] (hw : coheight (i (genericPoint V)) = 1)
    {f g : X.functionFieldˣ}
    (hf : X.ord (f : X.functionField) (i (genericPoint V)) = 0)
    (hg : X.ord (g : X.functionField) (i (genericPoint V)) = 0) :
    i.restrictFunction (f * g) = i.restrictFunction f * i.restrictFunction g := by
  obtain ⟨a, ha, haf⟩ := TauCeti.AlgebraicGeometry.Scheme.exists_isUnit_algebraMap_eq_of_ord_eq_zero
    hw hf
  obtain ⟨b, hb, hbg⟩ := TauCeti.AlgebraicGeometry.Scheme.exists_isUnit_algebraMap_eq_of_ord_eq_zero
    hw hg
  rw [restrictFunction_eq ha haf, restrictFunction_eq hb hbg,
    restrictFunction_eq (ha.mul hb) (by rw [map_mul, haf, hbg, Units.val_mul]), ← map_mul]
  congr 1
  ext
  simp

/-- On a normal locally Noetherian scheme, restriction commutes with inversion, for functions of
order zero at the image of the generic point of `V`, when that point has codimension one. -/
theorem restrictFunction_inv [IsLocallyNoetherian X]
    [TauCeti.AlgebraicGeometry.IsNormalScheme X] (hw : coheight (i (genericPoint V)) = 1)
    {f : X.functionFieldˣ}
    (hf : X.ord (f : X.functionField) (i (genericPoint V)) = 0) :
    i.restrictFunction f⁻¹ = (i.restrictFunction f)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  have hf' : X.ord ((f⁻¹ : X.functionFieldˣ) : X.functionField) (i (genericPoint V)) = 0 := by
    rw [Units.val_inv_eq_inv_val, AlgebraicGeometry.Scheme.ord_inv, hf, neg_zero]
  rw [← restrictFunction_mul i hw hf' hf, inv_mul_cancel, restrictFunction_one]

end AlgebraicGeometry.Scheme.Hom
