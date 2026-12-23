/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Chow.Basic
public import TauCeti.AlgebraicGeometry.Chow.DivisorClass
public import TauCeti.AlgebraicGeometry.Chow.PDivisor.Basic
public import TauCeti.AlgebraicGeometry.Chow.TopDimension
public import TauCeti.AlgebraicGeometry.IdealSheaf.Noetherian
public import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.Scheme.CodimensionOnePoint
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Order
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.ZeroLocus

/-!
# Intersection of `P`-divisors with rational equivalences on normal schemes

Let `X` be an integral locally Noetherian scheme and `x, y` nonzero rational functions on `X`. At a
point `w`, the rational function `y ^ ord_w(x) / x ^ ord_w(y)` has order zero, so on a normal scheme
it is a unit of the discrete valuation ring `𝒪_{X,w}` at a codimension-one point `w`, and restricts
to a nonzero rational function on the reduced closure `W` of `w`. Up to the sign
`(-1) ^ (ord_w(x) ord_w(y))`, this is the tame symbol of `y` and `x` at `w`, in the convention of
`Valuation.tameSymbol`. For a set `S` of codimension-one
points at which `x` has nonzero order, the members `(W, (y ^ ord_w(x) / x ^ ord_w(y))|_W)`,
`w ∈ S`, form a rational equivalence (`Chow.RatEquivFamily.tame`). Its cycle is
`Σ_{w ∈ S} div((y ^ ord_w(x) / x ^ ord_w(y))|_W)`. It vanishes for `y = x`, and on a normal scheme
it is additive in `y` and changes sign when `x` and `y` are exchanged (if `y` too has nonzero order
at every point of `S`).

Kresch builds from it the intersection of `P`-divisors with rational equivalences. For a
`P`-divisor `D` with defining function `x` on a normal integral scheme `M` and `y ∈ k(M)ˣ`,

* `D · (M, y)` is this family over the components `W` of the support `|D|`, that is, over the
  codimension-one points of `|D|` (Kresch, Definition 1.6, for `V = M`);
* for a second `P`-divisor `E` with defining function `y`, `ω(D, E)` is this family over the
  components common to `|D|` and `|E|`, the rational equivalence of Kresch, Corollary 1.10, and
  `ω(E, D) = -ω(D, E)` on cycles.

On a normal scheme the support of `D` is read off its Weil divisor
(`AlgebraicGeometry.Scheme.cartierSupport_eq_closure`), so its codimension-one points are the
points off `U'` at which `x` has nonzero order. For an integral closed subscheme `V` that is not
normal, Kresch's `D · (V, y)` is the pushforward of this construction from the normalization of `V`.

## Main definitions

* `TauCeti.AlgebraicGeometry.Scheme.tameQuotient x y w`: the rational function
  `y ^ ord_w(x) / x ^ ord_w(y)`, of order zero at `w`.
* `TauCeti.AlgebraicGeometry.Scheme.restrictClosure w f`: the restriction of a rational function
  `f` that is a unit at `w` to the function field of the reduced closure of `w`.
* `TauCeti.AlgebraicGeometry.Chow.RatEquivFamily.tame x y S`: the rational equivalence
  `Σ_{w ∈ S} (closure {w}, (y ^ ord_w(x) / x ^ ord_w(y))|_{closure {w}})`.
* `TauCeti.AlgebraicGeometry.PDivisor.intersectionWithFunction D k hM y`: Kresch's `D · (M, y)` on
  a normal integral scheme `M` of dimension `j + 2` over a field `k`, a rational equivalence in
  dimension `j` supported in `|D|`.
* `TauCeti.AlgebraicGeometry.PDivisor.ratEquivalence D E k hM`: Kresch's `ω(D, E)`, supported in
  `|D| ∩ |E|`.

## Main results

* `TauCeti.AlgebraicGeometry.Scheme.restrictClosure_mul`: on a normal scheme, restriction to the
  closure of a codimension-one point is multiplicative on functions of order zero there.
* `TauCeti.AlgebraicGeometry.Chow.RatEquivFamily.cycle_tame_mul_right`,
  `TauCeti.AlgebraicGeometry.Chow.RatEquivFamily.cycle_tame_swap` and
  `TauCeti.AlgebraicGeometry.Chow.RatEquivFamily.cycle_tame_self`: on a normal scheme the cycle of
  the family is additive in `y` and antisymmetric, and it vanishes for `y = x`.
* `TauCeti.AlgebraicGeometry.PDivisor.cycle_intersectionWithFunction_mul`: the cycle of
  `D · (M, y)` is additive in `y`, and
  `TauCeti.AlgebraicGeometry.PDivisor.cycle_intersectionWithFunction_definingFunction`:
  the cycle of `D · (M, x)` vanishes for the defining function `x` (Kresch, Remark 1.7).
* `TauCeti.AlgebraicGeometry.PDivisor.cycle_ratEquivalence_swap`: `ω(E, D) = -ω(D, E)` on cycles.

## References

* A. Kresch, *Canonical rational equivalence of intersections of divisors*, Invent. Math. 136
  (1999), 483–496, arXiv:alg-geom/9710011: Definitions 1.5–1.6, Remark 1.7 and the rational
  equivalence `ω(D, E)` of Corollary 1.10 (arXiv v2, pp. 4–6).
-/

public section

open AlgebraicGeometry Order Topology TopologicalSpace CategoryTheory
open AlgebraicGeometry.Scheme.IdealSheafData

universe u

namespace TauCeti.AlgebraicGeometry

namespace Scheme

variable {X : Scheme.{u}} [IsIntegral X]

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

section RestrictClosure

open Classical in
/-- The restriction of a nonzero rational function `f` to the reduced closure `W` of a point `w`,
when `f` is a unit at `w`: the image in the function field of `W` of the unit germ of `f` at `w`
(`TauCeti.AlgebraicGeometry.Scheme.restrictClosure_eq`), which is unique because `X` is integral.
It is `1` when `f` is not a unit at `w`. On a normal locally Noetherian scheme, a function of order
zero at a codimension-one point is a unit there
(`TauCeti.AlgebraicGeometry.Scheme.exists_isUnit_algebraMap_eq_of_ord_eq_zero`). -/
noncomputable def restrictClosure (w : X) (f : X.functionFieldˣ) :
    (vanishingIdeal ⟨closure {w}, isClosed_closure⟩).subscheme.functionFieldˣ :=
  if h : ∃ a : X.presheaf.stalk ((vanishingIdeal ⟨closure {w}, isClosed_closure⟩).subschemeι
      (genericPoint (vanishingIdeal ⟨closure {w}, isClosed_closure⟩).subscheme)),
      IsUnit a ∧ algebraMap _ X.functionField a = f then
    Units.map ((vanishingIdeal ⟨closure {w}, isClosed_closure⟩).subschemeι.stalkMap
      _).hom.toMonoidHom h.choose_spec.1.unit
  else 1

/-- **The restriction to the closure of a point.** If `a` is a unit germ of `f` at the image of
the generic point of the reduced closure `W` of `w`, that is, at `w`, then the restriction of `f`
to `W` is the image of `a`. -/
theorem restrictClosure_eq {w : X} {f : X.functionFieldˣ}
    {a : X.presheaf.stalk ((vanishingIdeal ⟨closure {w}, isClosed_closure⟩).subschemeι
      (genericPoint (vanishingIdeal ⟨closure {w}, isClosed_closure⟩).subscheme))}
    (ha : IsUnit a) (haf : algebraMap _ X.functionField a = f) :
    restrictClosure w f = Units.map
      ((vanishingIdeal ⟨closure {w}, isClosed_closure⟩).subschemeι.stalkMap _).hom.toMonoidHom
        ha.unit := by
  have h : ∃ a : X.presheaf.stalk ((vanishingIdeal ⟨closure {w}, isClosed_closure⟩).subschemeι
      (genericPoint (vanishingIdeal ⟨closure {w}, isClosed_closure⟩).subscheme)),
      IsUnit a ∧ algebraMap _ X.functionField a = f := ⟨a, ha, haf⟩
  rw [restrictClosure, dite_eq_left h]
  -- The chosen germ is `a`, since germs of rational functions on an integral scheme are
  -- determined by their images in the function field.
  obtain rfl : h.choose = a := FaithfulSMul.algebraMap_injective _ X.functionField
    (h.choose_spec.2.trans haf.symm)
  -- The units `h.choose_spec.1.unit` and `ha.unit` now agree by proof irrelevance.
  rfl

/-- The restriction of the constant function `1` is `1`. -/
@[simp]
theorem restrictClosure_one (w : X) : restrictClosure w 1 = 1 := by
  rw [restrictClosure_eq isUnit_one (map_one _)]
  ext
  simp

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

/-- **Restriction to the closure of a codimension-one point is multiplicative** on a normal locally
Noetherian scheme, for functions of order zero at the point. -/
theorem restrictClosure_mul [IsLocallyNoetherian X] [IsNormalScheme X] {w : X}
    (hw : coheight w = 1) {f g : X.functionFieldˣ} (hf : X.ord (f : X.functionField) w = 0)
    (hg : X.ord (g : X.functionField) w = 0) :
    restrictClosure w (f * g) = restrictClosure w f * restrictClosure w g := by
  -- Unit germs at the image of the generic point of the closure, which is `w`.
  have hp := subschemeι_genericPoint_vanishingIdeal_closure_singleton w
  obtain ⟨a, ha, haf⟩ := exists_isUnit_algebraMap_eq_of_ord_eq_zero (hp ▸ hw) (hp ▸ hf)
  obtain ⟨b, hb, hbg⟩ := exists_isUnit_algebraMap_eq_of_ord_eq_zero (hp ▸ hw) (hp ▸ hg)
  rw [restrictClosure_eq ha haf, restrictClosure_eq hb hbg,
    restrictClosure_eq (ha.mul hb) (by rw [map_mul, haf, hbg, Units.val_mul]), ← map_mul]
  congr 1
  ext
  simp

/-- On a normal locally Noetherian scheme, restriction to the closure of a codimension-one point
commutes with inversion, for functions of order zero at the point. -/
theorem restrictClosure_inv [IsLocallyNoetherian X] [IsNormalScheme X] {w : X}
    (hw : coheight w = 1) {f : X.functionFieldˣ} (hf : X.ord (f : X.functionField) w = 0) :
    restrictClosure w f⁻¹ = (restrictClosure w f)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  have hf' : X.ord ((f⁻¹ : X.functionFieldˣ) : X.functionField) w = 0 := by
    rw [Units.val_inv_eq_inv_val, AlgebraicGeometry.Scheme.ord_inv, hf, neg_zero]
  rw [← restrictClosure_mul hw hf' hf, inv_mul_cancel, restrictClosure_one]

end RestrictClosure

end Scheme

namespace Chow.RatEquivFamily

section MapHeight

variable {W X : Scheme.{u}} (i : W ⟶ X) [QuasiCompact i]

/-- The pushforward of the zero cycle is zero, by additivity of the pushforward. -/
private theorem map_height_zero : AlgebraicCycle.map i height height (0 : AlgebraicCycle W ℤ) = 0 :=
  (left_eq_add (a := AlgebraicCycle.map i height height 0)).mp
    (by rw [← AlgebraicCycle.map_add, add_zero])

/-- The pushforward commutes with negation, by additivity of the pushforward. -/
private theorem map_height_neg (c : AlgebraicCycle W ℤ) :
    AlgebraicCycle.map i height height (-c) = -AlgebraicCycle.map i height height c :=
  eq_neg_of_add_eq_zero_left (by rw [← AlgebraicCycle.map_add, neg_add_cancel, map_height_zero])

end MapHeight

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]

section Tame

variable {j : ℤ} (x y : X.functionFieldˣ) (S : Set X)
  (hSx : S ⊆ {w | X.ord (x : X.functionField) w ≠ 0}) (hSj : S ⊆ pointsOfDimension X (j + 1))

/-- **Kresch's rational equivalence of two functions along a set of prime divisors.** For nonzero
rational functions `x`, `y` and a set `S` of points of dimension `j + 1` at which `x` has nonzero
order, hence of codimension one, the family with members the reduced closures `W` of the points
`w ∈ S` and rational functions the restrictions `(y ^ ord_w(x) / x ^ ord_w(y))|_W`
(`TauCeti.AlgebraicGeometry.Scheme.restrictClosure`); on a normal scheme the function
`y ^ ord_w(x) / x ^ ord_w(y)`, of order zero at `w`, is a unit at `w`, so it does restrict to `W`.
It is exposed because its index type is `S`: `Chow.RatEquivFamily.component_tame` below is stated
at the points of `S`. -/
@[expose] noncomputable def tame : RatEquivFamily X j where
  ι := S
  W w := (vanishingIdeal ⟨closure {w.val}, isClosed_closure⟩).subscheme
  i w := (vanishingIdeal ⟨closure {w.val}, isClosed_closure⟩).subschemeι
  genericPoint_mem w :=
    genericPoint_subscheme_vanishingIdeal_closure_mem_pointsOfDimension (hSj w.property)
  r w := Scheme.restrictClosure w.val (Scheme.tameQuotient x y w.val)
  locallyFinite := by
    -- The points of `S` are locally finite, being points where `x` has nonzero order, and an open
    -- set meets the closure of a point only if it contains the point.
    simp_rw [range_subschemeι, coe_support_vanishingIdeal, Closeds.coe_mk]
    refine LocallyFinite.closure fun z ↦ ?_
    obtain ⟨t, ht, hfin⟩ := Scheme.exists_mem_nhds_finite_inter_support_ord x z
    refine ⟨t, ht, (hfin.preimage Subtype.val_injective.injOn).subset ?_⟩
    rintro ⟨w, hw⟩ ⟨_, rfl, hwt⟩
    exact ⟨hwt, hSx hw⟩

/-- The summand of `tame x y S` at `w ∈ S` is the pushforward from the reduced closure `W` of `w`
of the principal cycle of `(y ^ ord_w(x) / x ^ ord_w(y))|_W`. -/
@[simp]
theorem component_tame (w : S) :
    (tame x y S hSx hSj).component w =
      AlgebraicCycle.map (vanishingIdeal ⟨closure {w.val}, isClosed_closure⟩).subschemeι height
        height (AlgebraicCycle.div
          (Scheme.restrictClosure w.val (Scheme.tameQuotient x y w.val))) :=
  -- The members of `tame x y S hSx hSj` are by definition the reduced closures of the points of
  -- `S`, with the restricted functions.
  component_def (tame x y S hSx hSj) w

/-- The cycle of `tame x y S` is `Σ_{w ∈ S} div((y ^ ord_w(x) / x ^ ord_w(y))|_W)`, pushed forward
from the reduced closures `W` of the points `w`. -/
theorem cycle_tame_apply (p : X) :
    (tame x y S hSx hSj).cycle p = ∑ᶠ w : S,
      AlgebraicCycle.map (vanishingIdeal ⟨closure {w.val}, isClosed_closure⟩).subschemeι height
        height (AlgebraicCycle.div
          (Scheme.restrictClosure w.val (Scheme.tameQuotient x y w.val))) p := by
  rw [cycle_apply]
  exact finsum_congr fun w ↦ congr($(component_tame x y S hSx hSj w) p)

/-- The cycle of `tame x y S` is supported in the closure of `S`. -/
theorem support_cycle_tame_subset : (tame x y S hSx hSj).cycle.support ⊆ closure S := by
  intro p hp
  rw [Function.mem_support, cycle_apply] at hp
  obtain ⟨w, hw⟩ : ∃ w, (tame x y S hSx hSj).component w p ≠ 0 := by
    by_contra! h
    exact hp (finsum_eq_zero_of_forall_eq_zero h)
  have hpw : p ∈ Set.range (vanishingIdeal ⟨closure {w.val}, isClosed_closure⟩).subschemeι :=
    (tame x y S hSx hSj).support_component_subset w hw
  rw [range_subschemeι, coe_support_vanishingIdeal, Closeds.coe_mk] at hpw
  exact closure_mono (Set.singleton_subset_iff.mpr w.property) hpw

/-- For each point `p`, only finitely many summands of `tame x y S` are nonzero at `p`. -/
private theorem finite_support_tame_apply
    (hSx : S ⊆ {w | X.ord (x : X.functionField) w ≠ 0}) (hSj : S ⊆ pointsOfDimension X (j + 1))
    (p : X) :
    (Function.support fun w : S ↦
      AlgebraicCycle.map (vanishingIdeal ⟨closure {w.val}, isClosed_closure⟩).subschemeι height
        height (AlgebraicCycle.div (Scheme.restrictClosure w.val (Scheme.tameQuotient x y w.val)))
          p).Finite := by
  have h : (fun w : S ↦ AlgebraicCycle.map
      (vanishingIdeal ⟨closure {w.val}, isClosed_closure⟩).subschemeι height height
        (AlgebraicCycle.div (Scheme.restrictClosure w.val (Scheme.tameQuotient x y w.val))) p) =
      fun w ↦ (tame x y S hSx hSj).component w p :=
    funext fun w ↦ congr($(component_tame x y S hSx hSj w) p).symm
  rw [h]
  exact Function.locallyFinsupp.finite_support_apply _
    (tame x y S hSx hSj).locallyFinite_support_component p

/-- **Additivity in the second function.** On a normal scheme, the cycle of `tame x (y₁ y₂) S` is
the sum of the cycles of `tame x y₁ S` and `tame x y₂ S`. -/
theorem cycle_tame_mul_right [IsNormalScheme X] (y₁ y₂ : X.functionFieldˣ) :
    (tame x (y₁ * y₂) S hSx hSj).cycle =
      (tame x y₁ S hSx hSj).cycle + (tame x y₂ S hSx hSj).cycle := by
  ext p
  rw [Function.locallyFinsuppWithin.coe_add, Pi.add_apply, cycle_tame_apply, cycle_tame_apply,
    cycle_tame_apply, ← finsum_add_distrib (finite_support_tame_apply x y₁ S hSx hSj p)
      (finite_support_tame_apply x y₂ S hSx hSj p)]
  refine finsum_congr fun w ↦ ?_
  have hw : coheight w.val = 1 := Scheme.coheight_eq_one_of_ord_ne_zero (hSx w.property)
  rw [Scheme.tameQuotient_mul_right,
    Scheme.restrictClosure_mul hw (Scheme.ord_tameQuotient _ _ _) (Scheme.ord_tameQuotient _ _ _),
    AlgebraicCycle.div_mul, AlgebraicCycle.map_add, Function.locallyFinsuppWithin.coe_add,
    Pi.add_apply]

/-- **Antisymmetry.** On a normal scheme, if both `x` and `y` have nonzero order at every point of
`S`, the cycle of `tame y x S` is the negative of that of `tame x y S`. -/
theorem cycle_tame_swap [IsNormalScheme X] (hSy : S ⊆ {w | X.ord (y : X.functionField) w ≠ 0}) :
    (tame y x S hSy hSj).cycle = -(tame x y S hSx hSj).cycle := by
  ext p
  rw [Function.locallyFinsuppWithin.coe_neg, Pi.neg_apply, cycle_tame_apply, cycle_tame_apply,
    ← finsum_neg_distrib]
  refine finsum_congr fun w ↦ ?_
  have hw : coheight w.val = 1 := Scheme.coheight_eq_one_of_ord_ne_zero (hSx w.property)
  rw [Scheme.tameQuotient_swap, Scheme.restrictClosure_inv hw (Scheme.ord_tameQuotient _ _ _),
    AlgebraicCycle.div_inv, map_height_neg, Function.locallyFinsuppWithin.coe_neg, Pi.neg_apply]

/-- The cycle of `tame x y S` depends on `S` only as a set. -/
private theorem cycle_tame_congr {T : Set X} (hST : S = T)
    (hTx : T ⊆ {w | X.ord (x : X.functionField) w ≠ 0}) (hTj : T ⊆ pointsOfDimension X (j + 1)) :
    (tame x y S hSx hSj).cycle = (tame x y T hTx hTj).cycle := by
  subst hST
  rfl

/-- The cycle of `tame x x S` vanishes: `x ^ ord_w(x) / x ^ ord_w(x) = 1`. -/
@[simp]
theorem cycle_tame_self : (tame x x S hSx hSj).cycle = 0 := by
  ext p
  rw [cycle_tame_apply]
  simp only [Scheme.tameQuotient_self, Scheme.restrictClosure_one, AlgebraicCycle.div_one]
  exact finsum_eq_zero_of_forall_eq_zero fun w ↦ by
    rw [map_height_zero, Function.locallyFinsuppWithin.coe_zero, Pi.zero_apply]

end Tame

end Chow.RatEquivFamily

namespace PDivisor

variable {M : Scheme.{u}} [IsIntegral M]
  [IsLocallyNoetherian (M.fromSpecStalk (genericPoint M)).normalization] [IsLocallyNoetherian M]
  [IsNormalScheme M] (D E : PDivisor M)

/-- **The prime divisors of the support on a normal scheme.** On a normal scheme, the
codimension-one points of the support of a `P`-divisor are the points off `U'` at which its
defining function has nonzero order, the generic points of the components of its Weil divisor. -/
theorem mem_support_and_coheight_eq_one_iff {w : M} :
    w ∈ D.support ∧ coheight w = 1 ↔
      w ∉ D.U' ∧ M.ord (D.definingFunction : M.functionField) w ≠ 0 := by
  constructor
  · rintro ⟨hw, hw1⟩
    have hwU := D.mem_support_iff.mp hw
    have hw' : w ∈ M.cartierSupport D.U' D.definingFunction := by
      rwa [D.cartierSupport_eq]
    rw [M.cartierSupport_eq_closure, Scheme.mem_closure_setOf_ord_ne_zero_iff] at hw'
    obtain ⟨q, -, hq0, hqw⟩ := hw'
    have hq1 : coheight q = 1 := Scheme.coheight_eq_one_of_ord_ne_zero hq0
    -- A codimension-one point specializing to the codimension-one point `w` is `w` itself.
    obtain rfl : w = q := by
      by_contra hne
      have h2 := CodimensionOnePoint.two_le_coheight_of_mem_closure_of_ne (i := ⟨q, hq1⟩)
        (specializes_iff_mem_closure.mp hqw) hne
      rw [hw1] at h2
      exact absurd h2 (by decide)
    exact ⟨hwU, hq0⟩
  · rintro ⟨hwU, hw0⟩
    exact ⟨D.mem_support_iff.mpr hwU, Scheme.coheight_eq_one_of_ord_ne_zero hw0⟩

/-- On a normal scheme, the defining function of a `P`-divisor has nonzero order at every
codimension-one point of its support. -/
theorem ord_definingFunction_ne_zero {w : M} (hw : w ∈ D.support) (hw1 : coheight w = 1) :
    M.ord (D.definingFunction : M.functionField) w ≠ 0 :=
  ((D.mem_support_and_coheight_eq_one_iff).mp ⟨hw, hw1⟩).2

variable (k : Type u) [Field k] [M.Over (Spec (.of k))] [LocallyOfFiniteType (M ↘ Spec (.of k))]
  {j : ℤ}

section IntersectionWithFunction

/-- **Intersection of a `P`-divisor with a rational function on a normal scheme** (Kresch,
Definition 1.6, for `V = M`). For a `P`-divisor `D` with defining function `x` on a normal integral
scheme `M` of dimension `j + 2` over a field `k`, and a nonzero rational function `y`, the rational
equivalence `D · (M, y) = Σ_W (W, (y ^ ord_W(x) / x ^ ord_W(y))|_W)` in dimension `j`, over the
irreducible components `W` of the support of `D`: the reduced closures of the codimension-one
points of the support. -/
noncomputable def intersectionWithFunction
    (hM : genericPoint M ∈ Chow.pointsOfDimension M (j + 1 + 1)) (y : M.functionFieldˣ) :
    Chow.RatEquivFamily M j :=
  Chow.RatEquivFamily.tame D.definingFunction y {w | w ∈ D.support ∧ coheight w = 1}
    (fun _ hw ↦ D.ord_definingFunction_ne_zero hw.1 hw.2)
    (fun _ hw ↦ Chow.mem_pointsOfDimension_of_coheight_eq_one k hM hw.2)

variable {k}

/-- `D · (M, y)` is the family `Chow.RatEquivFamily.tame x y` over the codimension-one points of
the support of `D`, for the defining function `x` of `D`. -/
theorem intersectionWithFunction_def
    (hM : genericPoint M ∈ Chow.pointsOfDimension M (j + 1 + 1)) (y : M.functionFieldˣ) :
    D.intersectionWithFunction k hM y =
      Chow.RatEquivFamily.tame D.definingFunction y {w | w ∈ D.support ∧ coheight w = 1}
        (fun _ hw ↦ D.ord_definingFunction_ne_zero hw.1 hw.2)
        (fun _ hw ↦ Chow.mem_pointsOfDimension_of_coheight_eq_one k hM hw.2) :=
  (rfl)

/-- The cycle of `D · (M, y)` is supported in the support of `D`. -/
theorem support_cycle_intersectionWithFunction_subset
    (hM : genericPoint M ∈ Chow.pointsOfDimension M (j + 1 + 1)) (y : M.functionFieldˣ) :
    (D.intersectionWithFunction k hM y).cycle.support ⊆ D.support := by
  rw [intersectionWithFunction_def]
  exact (Chow.RatEquivFamily.support_cycle_tame_subset _ _ _ _ _).trans
    (D.isClosed_support.closure_subset_iff.mpr fun _ hw ↦ hw.1)

/-- **Additivity in the function.** The cycle of `D · (M, y₁ y₂)` is the sum of the cycles of
`D · (M, y₁)` and `D · (M, y₂)`. -/
theorem cycle_intersectionWithFunction_mul
    (hM : genericPoint M ∈ Chow.pointsOfDimension M (j + 1 + 1)) (y₁ y₂ : M.functionFieldˣ) :
    (D.intersectionWithFunction k hM (y₁ * y₂)).cycle =
      (D.intersectionWithFunction k hM y₁).cycle + (D.intersectionWithFunction k hM y₂).cycle := by
  simp only [intersectionWithFunction_def]
  exact Chow.RatEquivFamily.cycle_tame_mul_right _ _ _ _ _ _

/-- The cycle of `D · (M, 1)` vanishes. -/
@[simp]
theorem cycle_intersectionWithFunction_one
    (hM : genericPoint M ∈ Chow.pointsOfDimension M (j + 1 + 1)) :
    (D.intersectionWithFunction k hM 1).cycle = 0 := by
  have h := D.cycle_intersectionWithFunction_mul (k := k) hM 1 1
  rwa [mul_one, left_eq_add] at h

/-- The cycle of `D · (M, y⁻¹)` is the negative of that of `D · (M, y)`. -/
@[simp]
theorem cycle_intersectionWithFunction_inv
    (hM : genericPoint M ∈ Chow.pointsOfDimension M (j + 1 + 1)) (y : M.functionFieldˣ) :
    (D.intersectionWithFunction k hM y⁻¹).cycle = -(D.intersectionWithFunction k hM y).cycle := by
  refine eq_neg_of_add_eq_zero_left ?_
  rw [← cycle_intersectionWithFunction_mul, inv_mul_cancel, cycle_intersectionWithFunction_one]

/-- **The defining function intersects trivially**: the cycle of `D · (M, x)` vanishes for the
defining function `x` of `D`, as `x ^ ord_W(x) / x ^ ord_W(x) = 1` (the first example of Kresch,
Remark 1.7).
By `TauCeti.AlgebraicGeometry.PDivisor.cycle_intersectionWithFunction_mul`, `D · (M, c x)` for a
nonzero rational function `c` then has the cycle of `D · (M, c)`. -/
@[simp]
theorem cycle_intersectionWithFunction_definingFunction
    (hM : genericPoint M ∈ Chow.pointsOfDimension M (j + 1 + 1)) :
    (D.intersectionWithFunction k hM D.definingFunction).cycle = 0 := by
  rw [intersectionWithFunction_def]
  exact Chow.RatEquivFamily.cycle_tame_self _ _ _ _

end IntersectionWithFunction

section RatEquivalence

/-- **Kresch's rational equivalence `ω(D, E)` on a normal scheme.** For two `P`-divisors `D`, `E`
with defining functions `x`, `y` on a normal integral scheme `M` of dimension `j + 2` over a field
`k`, the rational equivalence `ω(D, E) = Σ_W (W, (y ^ ord_W(x) / x ^ ord_W(y))|_W)` in dimension
`j`, over the irreducible components `W` common to the supports of `D` and `E`: the reduced
closures of the codimension-one points of `|D| ∩ |E|`. -/
noncomputable def ratEquivalence (hM : genericPoint M ∈ Chow.pointsOfDimension M (j + 1 + 1)) :
    Chow.RatEquivFamily M j :=
  Chow.RatEquivFamily.tame D.definingFunction E.definingFunction
    {w | w ∈ D.support ∧ w ∈ E.support ∧ coheight w = 1}
    (fun _ hw ↦ D.ord_definingFunction_ne_zero hw.1 hw.2.2)
    (fun _ hw ↦ Chow.mem_pointsOfDimension_of_coheight_eq_one k hM hw.2.2)

variable {k}

/-- `ω(D, E)` is the family `Chow.RatEquivFamily.tame x y` over the codimension-one points of
`|D| ∩ |E|`, for the defining functions `x` of `D` and `y` of `E`. -/
theorem ratEquivalence_def (hM : genericPoint M ∈ Chow.pointsOfDimension M (j + 1 + 1)) :
    D.ratEquivalence E k hM =
      Chow.RatEquivFamily.tame D.definingFunction E.definingFunction
        {w | w ∈ D.support ∧ w ∈ E.support ∧ coheight w = 1}
        (fun _ hw ↦ D.ord_definingFunction_ne_zero hw.1 hw.2.2)
        (fun _ hw ↦ Chow.mem_pointsOfDimension_of_coheight_eq_one k hM hw.2.2) :=
  (rfl)

/-- The cycle of `ω(D, E)` is supported in `|D| ∩ |E|`. -/
theorem support_cycle_ratEquivalence_subset
    (hM : genericPoint M ∈ Chow.pointsOfDimension M (j + 1 + 1)) :
    (D.ratEquivalence E k hM).cycle.support ⊆ D.support ∩ E.support := by
  rw [ratEquivalence_def]
  exact (Chow.RatEquivFamily.support_cycle_tame_subset _ _ _ _ _).trans
    ((D.isClosed_support.inter E.isClosed_support).closure_subset_iff.mpr fun _ hw ↦ ⟨hw.1, hw.2.1⟩)

/-- **Antisymmetry of `ω`**: the cycle of `ω(E, D)` is the negative of that of `ω(D, E)`. -/
theorem cycle_ratEquivalence_swap (hM : genericPoint M ∈ Chow.pointsOfDimension M (j + 1 + 1)) :
    (E.ratEquivalence D k hM).cycle = -(D.ratEquivalence E k hM).cycle := by
  rw [ratEquivalence_def, ratEquivalence_def]
  exact (Chow.RatEquivFamily.cycle_tame_congr _ _ _ _ _
    (T := {w | w ∈ D.support ∧ w ∈ E.support ∧ coheight w = 1}) (by simp only [and_left_comm])
      (fun _ hw ↦ E.ord_definingFunction_ne_zero hw.2.1 hw.2.2)
      (fun _ hw ↦ Chow.mem_pointsOfDimension_of_coheight_eq_one k hM hw.2.2)).trans
    (Chow.RatEquivFamily.cycle_tame_swap _ _ _ _ _ _)

/-- The cycle of `ω(D, D)` vanishes. -/
@[simp]
theorem cycle_ratEquivalence_self (hM : genericPoint M ∈ Chow.pointsOfDimension M (j + 1 + 1)) :
    (D.ratEquivalence D k hM).cycle = 0 := by
  rw [ratEquivalence_def]
  exact Chow.RatEquivFamily.cycle_tame_self _ _ _ _

end RatEquivalence

end PDivisor

end TauCeti.AlgebraicGeometry
