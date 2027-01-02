/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Place.Residue
public import TauCeti.RingTheory.Valuation.Discrete.TameSymbol.Basic

/-!
# The tame value of two functions at a place

For a place `P` of `K / k` and `f, g ∈ Kˣ`, the **tame value**
`tameValue P f g = (-1) ^ (ord_P f · ord_P g) · (f ^ ord_P g / g ^ ord_P f)(P)` is a unit of the
residue field `K_P`. It is the tame symbol `Valuation.tameSymbol` of the normalized valuation of
`P`, read in the residue field `P.ResidueField` of the place through
`TauCeti.Place.residueFieldEquivValuationSubring`, so that it can be compared with the residues
`TauCeti.Place.residueUnit` of the place.

On a function field of one variable the tame values at all places are the components of the
degree-two boundary map of the localisation sequence of the regular projective model, and a sum of
symbols with tame value one at every place gives a class in `K₂` of the curve. The value lies in
`K_Pˣ` itself, not in `kˣ` after a norm: at a place of degree larger than one the norm can be one
when the tame value is not.

With this convention `tameValue P u t = u(P)` and `tameValue P t u = u(P)⁻¹` for `t` of order one
and `u` of order zero. This is the convention of Dokchitser, de Jeu and Zagier; the tame symbol of
Weibel's *K-book*, Lemma III.6.3, is its inverse.

## Main definitions

* `TauCeti.Place.tameValue P f g`: the tame value of `f` and `g` at `P`, in `P.ResidueFieldˣ`.

## Main results

* `TauCeti.Place.tameValue_eq_residueUnit`: the defining formula
  `(-1) ^ (ord_P f · ord_P g) · (f ^ ord_P g / g ^ ord_P f)(P)`.
* `TauCeti.Place.normResidueOrOne_tameUnit`: the norm of the tame value is the local factor
  `TauCeti.Place.normResidueOrOne` of the tame unit `Valuation.tameUnit` of the valuation of `P`.
* `TauCeti.Place.tameValue_zpow_mul_zpow_mul`: the leading-unit formula
  `tameValue P (t ^ a u) (t ^ b w) = (-1) ^ (a b) u(P) ^ b w(P) ^ (-a)` for `t` of order one and
  `u`, `w` of order zero; in particular it does not depend on `t`.
* `TauCeti.Place.tameValue_mul_left`, `TauCeti.Place.tameValue_mul_right`,
  `TauCeti.Place.tameValue_swap`: bimultiplicativity and antisymmetry.
* `TauCeti.Place.tameValue_of_add_eq_one`, `TauCeti.Place.tameValue_one_sub`: the Steinberg
  relation.
* `TauCeti.Place.tameValue_of_ord_eq_zero`: two units at `P` have tame value one.
* `TauCeti.Place.tameValue_map_algebraMap_left`, `TauCeti.Place.tameValue_map_algebraMap_right`:
  the tame value of a function `f` against a nonzero constant `c` is `c ^ (± ord_P f)`.
* `TauCeti.Place.tameValue_self`: `tameValue P f f = (-1) ^ ord_P f`.
* `TauCeti.Place.tameValue_map`: the tame value is invariant under isomorphisms of function fields.

## References

* T. Dokchitser, R. de Jeu and D. Zagier, *Numerical verification of Beilinson's conjecture for
  K₂ of hyperelliptic curves*, (3.1).
* C. Weibel, *The K-book*, Lemma III.6.3.
-/

public section

namespace TauCeti.Place

variable {k K : Type*} [Field k] [Field K] [Algebra k K] (P : Place k K)

/-- The **tame value** of `f, g ∈ Kˣ` at a place `P`:
`(-1) ^ (ord_P f · ord_P g) · (f ^ ord_P g / g ^ ord_P f)(P)`, a unit of the residue field of `P`
(`TauCeti.Place.tameValue_eq_residueUnit`). It is the tame symbol `Valuation.tameSymbol` of the
valuation of `P`, read in `P.ResidueField`.

With this convention `tameValue P u t = u(P)` for `t` of order one and `u` of order zero
(`TauCeti.Place.tameValue_of_ord_eq_zero_of_ord_eq_one`); the tame symbol of Weibel's *K-book*,
Lemma III.6.3, is `tameValue P g f = (tameValue P f g)⁻¹` (`TauCeti.Place.tameValue_swap`). -/
noncomputable def tameValue (f g : Kˣ) : P.ResidueFieldˣ :=
  Units.map (P.residueFieldEquivValuationSubring.symm : _ →* P.ResidueField)
    (P.valuation.tameSymbol f g)

theorem tameValue_def (f g : Kˣ) :
    P.tameValue f g = Units.map (P.residueFieldEquivValuationSubring.symm : _ →* P.ResidueField)
      (P.valuation.tameSymbol f g) :=
  (rfl)

/-- The function `f ^ ord_P g / g ^ ord_P f` entering the tame value has order zero at `P`. -/
theorem ord_zpow_div_zpow_eq_zero (f g : Kˣ) :
    P.ord ((f ^ P.ord (g : K) / g ^ P.ord (f : K) : Kˣ) : K) = 0 := by
  rw [← P.ordAddMonoidHom_apply]
  simp [mul_comm]

/-- **The defining formula of the tame value**:
`tameValue P f g = (-1) ^ (ord_P f · ord_P g) · (f ^ ord_P g / g ^ ord_P f)(P)`, where the
function `f ^ ord_P g / g ^ ord_P f` has order zero at `P`. -/
theorem tameValue_eq_residueUnit (f g : Kˣ) :
    P.tameValue f g = (-1) ^ (P.ord (f : K) * P.ord (g : K)) *
      P.residueUnit (f ^ P.ord (g : K) / g ^ P.ord (f : K)) (P.ord_zpow_div_zpow_eq_zero f g) := by
  have h1 : P.ord ((-1 : Kˣ) : K) = 0 := by simp [ord_neg]
  have hn : P.ord (((-1) ^ (P.ord (f : K) * P.ord (g : K)) : Kˣ) : K) = 0 :=
    ord_zpow_eq_zero h1 _
  have hq := P.ord_zpow_div_zpow_eq_zero f g
  have hunit : P.valuation.tameUnit f g =
      (-1) ^ (P.ord (f : K) * P.ord (g : K)) * (f ^ P.ord (g : K) / g ^ P.ord (f : K)) := by
    simp [Valuation.tameUnit_def, ord_valuation, mul_assoc, div_eq_mul_inv]
  rw [tameValue_def, Valuation.tameSymbol_def]
  simp only [hunit]
  rw [← residueUnit_eq_map_unitGroupToResidueFieldUnits P (ord_mul_eq_zero hn hq),
    residueUnit_mul hn hq, residueUnit_zpow h1, residueUnit_neg_one]

/-- The norm of the tame value of `f` and `g` at `P` is the local factor of the tame unit
`Valuation.tameUnit` of the valuation of `P`, a function of order zero at `P`. -/
theorem normResidueOrOne_tameUnit (f g : Kˣ) :
    P.normResidueOrOne (P.valuation.tameUnit f g) = Algebra.normUnits k (P.tameValue f g) := by
  have h : P.ord (P.valuation.tameUnit f g : K) = 0 := by
    rw [← ord_valuation]
    exact Valuation.ord_tameUnit _ f g
  rw [← normUnits_residueUnit_eq_normResidueOrOne h,
    residueUnit_eq_map_unitGroupToResidueFieldUnits, tameValue_def, Valuation.tameSymbol_def]

/-! ### Bimultiplicativity and antisymmetry -/

/-- The tame value is multiplicative in its first argument. -/
theorem tameValue_mul_left (f₁ f₂ g : Kˣ) :
    P.tameValue (f₁ * f₂) g = P.tameValue f₁ g * P.tameValue f₂ g := by
  simp only [tameValue_def, Valuation.tameSymbol_mul_left, map_mul]

/-- The tame value is multiplicative in its second argument. -/
theorem tameValue_mul_right (f g₁ g₂ : Kˣ) :
    P.tameValue f (g₁ * g₂) = P.tameValue f g₁ * P.tameValue f g₂ := by
  simp only [tameValue_def, Valuation.tameSymbol_mul_right, map_mul]

/-- **Swapping the arguments inverts the tame value.** In particular the tame symbol of Weibel's
*K-book*, Lemma III.6.3, is `tameValue P g f`. -/
theorem tameValue_swap (f g : Kˣ) : P.tameValue g f = (P.tameValue f g)⁻¹ := by
  simp only [tameValue_def, Valuation.tameSymbol_swap P.valuation f g, map_inv]

/-- The tame value of `1` and any function is one. -/
@[simp]
theorem tameValue_one_left (g : Kˣ) : P.tameValue 1 g = 1 := by
  simp [tameValue_def]

/-- The tame value of any function and `1` is one. -/
@[simp]
theorem tameValue_one_right (f : Kˣ) : P.tameValue f 1 = 1 := by
  simp [tameValue_def]

/-- The tame value inverts when its first argument is inverted. -/
theorem tameValue_inv_left (f g : Kˣ) : P.tameValue f⁻¹ g = (P.tameValue f g)⁻¹ := by
  simp only [tameValue_def, Valuation.tameSymbol_inv_left, map_inv]

/-- The tame value inverts when its second argument is inverted. -/
theorem tameValue_inv_right (f g : Kˣ) : P.tameValue f g⁻¹ = (P.tameValue f g)⁻¹ := by
  simp only [tameValue_def, Valuation.tameSymbol_inv_right, map_inv]

/-- The tame value commutes with integer powers of its first argument. -/
theorem tameValue_zpow_left (f g : Kˣ) (n : ℤ) :
    P.tameValue (f ^ n) g = P.tameValue f g ^ n := by
  simp only [tameValue_def, Valuation.tameSymbol_zpow_left, map_zpow]

/-- The tame value commutes with integer powers of its second argument. -/
theorem tameValue_zpow_right (f g : Kˣ) (n : ℤ) :
    P.tameValue f (g ^ n) = P.tameValue f g ^ n := by
  simp only [tameValue_def, Valuation.tameSymbol_zpow_right, map_zpow]

/-! ### Units at the place -/

/-- The tame value of a function `u` of order zero and any `f` is `u(P) ^ ord_P f`. -/
theorem tameValue_of_ord_eq_zero_left {u : Kˣ} (hu : P.ord (u : K) = 0) (f : Kˣ) :
    P.tameValue u f = P.residueUnit u hu ^ P.ord (f : K) := by
  have := P.valuation.tameSymbol_coe_left
    ⟨u, (P.valuation.mem_unitGroup_iff_ord_eq_zero u).2 (by rwa [ord_valuation])⟩ f
  rw [tameValue_def, this, map_zpow, ← residueUnit_eq_map_unitGroupToResidueFieldUnits P hu,
    ord_valuation]

/-- The tame value of any `f` and a function `u` of order zero is `u(P) ^ (-ord_P f)`. -/
theorem tameValue_of_ord_eq_zero_right (f : Kˣ) {u : Kˣ} (hu : P.ord (u : K) = 0) :
    P.tameValue f u = P.residueUnit u hu ^ (-P.ord (f : K)) := by
  rw [tameValue_swap, tameValue_of_ord_eq_zero_left P hu, zpow_neg]

/-- The tame value of a nonzero constant `c ∈ kˣ` and any `f` is `c ^ ord_P f`, read in the
residue field. -/
theorem tameValue_map_algebraMap_left (c : kˣ) (f : Kˣ) :
    P.tameValue (Units.map (algebraMap k K : k →* K) c) f =
      Units.map (algebraMap k P.ResidueField : k →* P.ResidueField) c ^ P.ord (f : K) := by
  rw [tameValue_of_ord_eq_zero_left P (by simp), residueUnit_map_algebraMap]

/-- The tame value of any `f` and a nonzero constant `c ∈ kˣ` is `c ^ (-ord_P f)`, read in the
residue field. -/
theorem tameValue_map_algebraMap_right (f : Kˣ) (c : kˣ) :
    P.tameValue f (Units.map (algebraMap k K : k →* K) c) =
      Units.map (algebraMap k P.ResidueField : k →* P.ResidueField) c ^ (-P.ord (f : K)) := by
  rw [tameValue_of_ord_eq_zero_right P f (by simp), residueUnit_map_algebraMap]

/-- If `u` has the value `c ∈ kˣ` at `P`, the tame value of `u` and any `f` is `c ^ ord_P f`, read
in the residue field. -/
theorem tameValue_of_valuation_sub_algebraMap_lt_one_left {u : Kˣ} (c : kˣ)
    (hu : P.valuation (u - algebraMap k K c) < 1) (f : Kˣ) :
    P.tameValue u f =
      Units.map (algebraMap k P.ResidueField : k →* P.ResidueField) c ^ P.ord (f : K) := by
  have h := P.ord_eq_zero_of_valuation_sub_algebraMap_lt_one c hu
  rw [tameValue_of_ord_eq_zero_left P h, (P.residueUnit_eq_map_algebraMap_iff h c).2 hu]

/-- If `u` has the value `c ∈ kˣ` at `P`, the tame value of any `f` and `u` is `c ^ (-ord_P f)`,
read in the residue field. -/
theorem tameValue_of_valuation_sub_algebraMap_lt_one_right (f : Kˣ) {u : Kˣ} (c : kˣ)
    (hu : P.valuation (u - algebraMap k K c) < 1) :
    P.tameValue f u =
      Units.map (algebraMap k P.ResidueField : k →* P.ResidueField) c ^ (-P.ord (f : K)) := by
  rw [tameValue_swap, tameValue_of_valuation_sub_algebraMap_lt_one_left P c hu, zpow_neg]

/-- **Two functions of order zero have tame value one.** -/
theorem tameValue_of_ord_eq_zero {f g : Kˣ} (hf : P.ord (f : K) = 0) (hg : P.ord (g : K) = 0) :
    P.tameValue f g = 1 := by
  rw [tameValue_of_ord_eq_zero_left P hf, hg, zpow_zero]

/-- The tame value of a function `u` of order zero and a function `t` of order one is the residue
`u(P)`. -/
theorem tameValue_of_ord_eq_zero_of_ord_eq_one {u t : Kˣ} (hu : P.ord (u : K) = 0)
    (ht : P.ord (t : K) = 1) : P.tameValue u t = P.residueUnit u hu := by
  rw [tameValue_of_ord_eq_zero_left P hu, ht, zpow_one]

/-- The tame value of a function `t` of order one and a function `u` of order zero is the inverse
residue `u(P)⁻¹`. -/
theorem tameValue_of_ord_eq_one_of_ord_eq_zero {t u : Kˣ} (ht : P.ord (t : K) = 1)
    (hu : P.ord (u : K) = 0) : P.tameValue t u = (P.residueUnit u hu)⁻¹ := by
  rw [tameValue_of_ord_eq_zero_right P t hu, ht, zpow_neg_one]

/-- The tame value of a function with itself is the sign `(-1) ^ ord_P f`. -/
theorem tameValue_self (f : Kˣ) : P.tameValue f f = (-1) ^ P.ord (f : K) := by
  rw [tameValue_def, Valuation.tameSymbol_self, map_zpow, Units.map_neg_one, ord_valuation]

/-- **The leading-unit formula.** For `t` of order one and `u`, `w` of order zero,
`tameValue P (t ^ a u) (t ^ b w) = (-1) ^ (a b) · u(P) ^ b · w(P) ^ (-a)`. Every pair of nonzero
functions has this form by `TauCeti.Place.exists_eq_zpow_mul_unit`, and as the left-hand side
depends only on the product, the right-hand side does not depend on the choice of `t`. -/
theorem tameValue_zpow_mul_zpow_mul {t : Kˣ} (ht : P.ord (t : K) = 1) (a b : ℤ) {u w : Kˣ}
    (hu : P.ord (u : K) = 0) (hw : P.ord (w : K) = 0) :
    P.tameValue (t ^ a * u) (t ^ b * w) =
      (-1) ^ (a * b) * P.residueUnit u hu ^ b * P.residueUnit w hw ^ (-a) := by
  simp only [tameValue_mul_left, tameValue_mul_right, tameValue_zpow_left, tameValue_zpow_right,
    tameValue_self, ht, tameValue_of_ord_eq_one_of_ord_eq_zero P ht hw,
    tameValue_of_ord_eq_zero_of_ord_eq_one P hu ht, tameValue_of_ord_eq_zero P hu hw, zpow_one,
    mul_one, inv_zpow', zpow_mul, mul_zpow]

/-! ### The Steinberg relation and signs -/

/-- **The Steinberg relation**: `tameValue P r s = 1` whenever `r + s = 1`. -/
theorem tameValue_of_add_eq_one {r s : Kˣ} (h : (r : K) + s = 1) : P.tameValue r s = 1 := by
  rw [tameValue_def, Valuation.tameSymbol_of_add_eq_one P.valuation h, map_one]

/-- **The Steinberg relation** in the form `tameValue P f (1 - f) = 1` for `f ≠ 0, 1`. -/
theorem tameValue_one_sub {f : Kˣ} (hf : (f : K) ≠ 1) :
    P.tameValue f (Units.mk0 (1 - f) (sub_ne_zero.2 hf.symm)) = 1 :=
  P.tameValue_of_add_eq_one (by simp)

/-- The tame value of `f` and `-f` is one. -/
theorem tameValue_self_neg (f : Kˣ) : P.tameValue f (-f) = 1 := by
  rw [tameValue_def, Valuation.tameSymbol_self_neg, map_one]

/-- The tame value of `-1` and `f` is the sign `(-1) ^ ord_P f`. -/
theorem tameValue_neg_one_left (f : Kˣ) : P.tameValue (-1) f = (-1) ^ P.ord (f : K) := by
  rw [tameValue_def, Valuation.tameSymbol_neg_one_left, map_zpow, Units.map_neg_one,
    ord_valuation]

/-- The tame value of `f` and `-1` is the sign `(-1) ^ ord_P f`. -/
theorem tameValue_neg_one_right (f : Kˣ) : P.tameValue f (-1) = (-1) ^ P.ord (f : K) := by
  rw [tameValue_def, Valuation.tameSymbol_neg_one_right, map_zpow, Units.map_neg_one,
    ord_valuation]

/-! ### Transport along isomorphisms -/

/-- **The tame value is invariant under isomorphisms of function fields**: the tame value at the
transported place `P.map e` of the images of `f` and `g` is the image of their tame value at `P`. -/
@[simp]
theorem tameValue_map {K' : Type*} [Field K'] [Algebra k K'] (e : K ≃ₐ[k] K') (f g : Kˣ) :
    (P.map e).tameValue (Units.map (e : K →* K') f) (Units.map (e : K →* K') g) =
      Units.map (residueFieldEquivMap e P : P.ResidueField →* (P.map e).ResidueField)
        (P.tameValue f g) := by
  have h (x : Kˣ) : (P.map e).ord (Units.map (e : K →* K') x : K') = P.ord (x : K) :=
    ord_map_apply e P x
  simp only [tameValue_eq_residueUnit, h, map_mul, map_zpow, Units.map_neg_one,
    ← residueUnit_map e P, map_div]

end TauCeti.Place
