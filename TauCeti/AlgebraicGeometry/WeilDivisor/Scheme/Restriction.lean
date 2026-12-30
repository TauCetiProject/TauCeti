/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import TauCeti.AlgebraicGeometry.Scheme.Stalk.Specializes
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Order
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.ZeroLocus

/-!
# Restricting rational functions along a morphism

Let `X` be an integral scheme and `i : V ⟶ X` a morphism from an irreducible scheme, for instance
an integral closed subscheme. A nonzero rational function `f` on `X` that is a unit `a` of the local
ring of `X` at the image of the generic point of `V` restricts to the nonzero rational function
`f|_V` on `V`, the image of `a` under the stalk map of `i`.

At a point whose local ring is a discrete valuation ring, for instance a codimension-one point of
a normal locally Noetherian scheme, a nonzero rational function of order zero is a unit. This
applies to the function `y ^ ord_w(x) / x ^ ord_w(y)` of two nonzero rational functions `x`, `y`
at a point `w` (`TauCeti.AlgebraicGeometry.Scheme.tameQuotient`), which has order zero at `w`; up
to the sign `(-1) ^ (ord_w(x) ord_w(y))`, its restriction to the closure of a codimension-one
point `w` is the tame symbol of `y` and `x` at `w`, in the convention of `Valuation.tameSymbol`.

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.restrictFunction i f`: the restriction `f|_V` of a nonzero rational
  function `f` on `X` along `i : V ⟶ X`, when `f` is a unit at the image of the generic point of
  `V`.

## Main results

* `TauCeti.AlgebraicGeometry.Scheme.exists_isUnit_algebraMap_eq_of_ord_eq_zero`: a nonzero
  rational function of order zero at a point whose local ring is a discrete valuation ring is a unit
  there.
* `AlgebraicGeometry.Scheme.Hom.restrictFunction_mul_of_isUnit`: the restriction along `i` is
  multiplicative on functions that are units at the image of the generic point of `V`.
* `AlgebraicGeometry.Scheme.Hom.restrictFunction_mul`: the restriction along `i` is multiplicative
  on functions of order zero at the image of the generic point of `V`, when the local ring there is
  a discrete valuation ring.
* `AlgebraicGeometry.Scheme.Hom.restrictFunction_inv`: the restriction along `i` commutes with
  inversion.
* `AlgebraicGeometry.Scheme.Hom.restrictFunction_zpow_of_isUnit` and
  `AlgebraicGeometry.Scheme.Hom.restrictFunction_zpow`: the restriction along `i` commutes with
  integral powers of functions that are units at the image of the generic point of `V`, and of all
  functions when the local ring there is a discrete valuation ring.
* `TauCeti.AlgebraicGeometry.Scheme.exists_eq_div_of_ord_eq_zero`: if the local ring at
  `v` is a discrete valuation ring, a rational function of order zero at `v` is, at a specialization
  `z` of `v`, a fraction of germs which are units at `v`.
* `AlgebraicGeometry.Scheme.Hom.ord_restrictFunction_eq_sub`: the order of the restriction of a
  rational function which is a fraction of germs, at a point of codimension one of `V` at which the
  stalk map of `i` is surjective.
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

/-- A rational function of order zero at a generization `v` of `z` whose local ring is a discrete
valuation ring is a fraction of germs at `z` which are units at `v`. -/
theorem exists_eq_div_of_ord_eq_zero [IsLocallyNoetherian X] {v z : X} (h : v ⤳ z)
    [IsDiscreteValuationRing (X.presheaf.stalk v)] {P : Ideal (X.presheaf.stalk z)}
    (hP : (IsLocalRing.maximalIdeal (X.presheaf.stalk v)).comap
      (X.presheaf.stalkSpecializes h).hom = P)
    {f : X.functionFieldˣ} (hf : X.ord (f : X.functionField) v = 0) :
    ∃ a b : X.presheaf.stalk z, a ∉ P ∧ b ∉ P ∧
      (f : X.functionField) = algebraMap _ X.functionField a / algebraMap _ _ b := by
  obtain ⟨u, hu, huf⟩ := exists_isUnit_algebraMap_eq_of_ord_eq_zero hf
  exact exists_eq_div_of_isUnit h hP hu huf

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

/-- **Restriction commutes with inversion.** This needs no hypothesis on `f`: `f⁻¹` is a unit at
the image of the generic point of `V` exactly when `f` is, and otherwise both restrictions are the
junk value `1`. -/
@[simp]
theorem restrictFunction_inv (f : X.functionFieldˣ) :
    i.restrictFunction f⁻¹ = (i.restrictFunction f)⁻¹ := by
  by_cases h : ∃ a : X.presheaf.stalk (i (genericPoint V)), IsUnit a ∧
      algebraMap _ X.functionField a = f
  · obtain ⟨a, ha, haf⟩ := h
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← restrictFunction_mul_of_isUnit (ha.unit⁻¹).isUnit
      (by rw [map_units_inv, IsUnit.unit_spec, haf, Units.val_inv_eq_inv_val]) ha haf,
      inv_mul_cancel, restrictFunction_one]
  · -- Neither `f` nor `f⁻¹` is a unit at the image of the generic point of `V`.
    rw [restrictFunction_of_not_isUnit (fun a haf ha ↦ h ⟨a, ha, haf⟩),
      restrictFunction_of_not_isUnit fun b hbf hb ↦ h ⟨_, (hb.unit⁻¹).isUnit, ?_⟩, inv_one]
    rw [map_units_inv, IsUnit.unit_spec, hbf, Units.val_inv_eq_inv_val, inv_inv]

variable {i} in
/-- **Restriction commutes with integral powers** of a function that is a unit at the image of the
generic point of `V`. -/
theorem restrictFunction_zpow_of_isUnit {f : X.functionFieldˣ}
    {a : X.presheaf.stalk (i (genericPoint V))} (ha : IsUnit a)
    (haf : algebraMap _ X.functionField a = f) (n : ℤ) :
    i.restrictFunction (f ^ n) = i.restrictFunction f ^ n := by
  have h : Units.map (algebraMap _ X.functionField).toMonoidHom ha.unit = f :=
    Units.ext (by simpa using haf)
  rw [restrictFunction_eq ha haf, restrictFunction_eq (ha.unit ^ n).isUnit
    (by rw [← h, ← map_zpow]; exact (Units.coe_map _ _).symm), ← map_zpow]
  congr 1
  ext
  simp

/-- **Restriction commutes with integral powers** when the local ring at the image of the generic
point of `V` is a discrete valuation ring. If `f` has nonzero order there, both sides are the junk
value `1`. -/
@[simp]
theorem restrictFunction_zpow [IsLocallyNoetherian X]
    [IsDiscreteValuationRing (X.presheaf.stalk (i (genericPoint V)))] (f : X.functionFieldˣ)
    (n : ℤ) : i.restrictFunction (f ^ n) = i.restrictFunction f ^ n := by
  by_cases hf : X.ord (f : X.functionField) (i (genericPoint V)) = 0
  · obtain ⟨a, ha, haf⟩ :=
      TauCeti.AlgebraicGeometry.Scheme.exists_isUnit_algebraMap_eq_of_ord_eq_zero hf
    exact restrictFunction_zpow_of_isUnit ha haf n
  obtain rfl | hn := eq_or_ne n 0
  · simp
  -- Functions of nonzero order are not units, so both restrictions are the junk value `1`.
  have hunit {g : X.functionFieldˣ} (hg : X.ord (g : X.functionField) (i (genericPoint V)) ≠ 0)
      (a : X.presheaf.stalk (i (genericPoint V))) (hag : algebraMap _ X.functionField a = g) :
      ¬IsUnit a := fun ha ↦ hg <| hag ▸
    (TauCeti.AlgebraicGeometry.Scheme.ord_algebraMap_eq_zero_iff_isUnit
      coheight_eq_one_of_isDiscreteValuationRing ha.ne_zero).mpr ha
  rw [restrictFunction_of_not_isUnit (hunit ?_), restrictFunction_of_not_isUnit (hunit hf),
    one_zpow]
  rw [Units.val_zpow_eq_zpow_val, ord_zpow]
  exact mul_ne_zero hn hf

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry.Scheme

section Restrict

variable {V X : Scheme.{u}} [IsIntegral V] [IsIntegral X] [IsLocallyNoetherian V] (i : V ⟶ X)

/-- **The order of a restricted function through fractions.** Let `i : V ⟶ X` be a morphism of
integral schemes, `v` the image of the generic point of `V` and `z` the image of a point `w` of
codimension one in `V` at which the stalk map of `i` is surjective, for instance any such point if
`i` is the inclusion of an integral closed subscheme. If the rational
function `f` is the fraction `a / b` of germs at `z` which are units at `v`, then the order of
`f|_V` at `w` is `ord(a) - ord(b)`, computed in the quotient of `𝒪_{X,z}` by the prime of `v`. -/
theorem Hom.ord_restrictFunction_eq_sub {v z : X} (h : v ⤳ z) (hv : i (genericPoint V) = v)
    {w : V} (hz : i w = z) (hs : Function.Surjective (i.stalkMap w)) (hw : coheight w = 1)
    {P : Ideal (X.presheaf.stalk z)} (hP : (IsLocalRing.maximalIdeal (X.presheaf.stalk v)).comap
      (X.presheaf.stalkSpecializes h).hom = P)
    {f : X.functionFieldˣ} {a b : X.presheaf.stalk z} (ha : a ∉ P) (hb : b ∉ P)
    (hf : (f : X.functionField) = algebraMap _ X.functionField a / algebraMap _ _ b) :
    V.ord (i.restrictFunction f : V.functionField) w =
      ((Ring.ord (X.presheaf.stalk z ⧸ P) (Ideal.Quotient.mk P a)).toNat : ℤ) -
      (Ring.ord (X.presheaf.stalk z ⧸ P) (Ideal.Quotient.mk P b)).toNat := by
  subst hv hz
  have hker := i.ker_stalkMap_eq_comap_maximalIdeal w
  rw [hP] at hker
  have hunit {c : X.presheaf.stalk (i w)} (hc : c ∉ P) :
      IsUnit ((X.presheaf.stalkSpecializes h).hom c) :=
    IsLocalRing.notMem_maximalIdeal.mp (Ideal.mem_comap.not.mp (hP ▸ hc))
  -- the order at `w` of the restriction of a germ at `i w`
  have hord (c : X.presheaf.stalk (i w)) := i.ord_algebraMap_stalkMap hs hw hker c
  simp only [i.algebraMap_stalkMap] at hord
  let u : (X.presheaf.stalk (i (genericPoint V)))ˣ := (hunit ha).unit * (hunit hb).unit⁻¹
  have hu : algebraMap _ X.functionField (u : X.presheaf.stalk (i (genericPoint V))) = f := by
    rw [hf, Units.val_mul, map_mul, map_units_inv, IsUnit.unit_spec, IsUnit.unit_spec,
      TauCeti.AlgebraicGeometry.Scheme.algebraMap_stalkSpecializes,
      TauCeti.AlgebraicGeometry.Scheme.algebraMap_stalkSpecializes, div_eq_mul_inv]
  rw [Hom.restrictFunction_eq u.isUnit hu, ← hord, ← hord, ← ord_div w
    ((hunit ha).map (i.stalkMap _).hom).ne_zero ((hunit hb).map (i.stalkMap _).hom).ne_zero]
  congr 1
  rw [Units.coe_map, IsUnit.unit_spec, Units.val_mul, map_mul, div_eq_mul_inv]
  congr 1
  exact map_units_inv _ _

end Restrict

end AlgebraicGeometry.Scheme
