/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Basic
public import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
public import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic
import Mathlib.RingTheory.SimpleModule.Basic
import TauCeti.AlgebraicGeometry.Scheme.Stalk.Specializes
import TauCeti.RingTheory.Length
import TauCeti.RingTheory.OrderOfVanishing.Basic

/-!
# Orders of rational functions at codimension-one points

For a locally Noetherian integral scheme `X`, Mathlib defines the order of vanishing
`Scheme.ord f x : ℤ` of a rational function at a point. This file packages its restriction to
nonzero rational functions at a codimension-one point as an additive homomorphism

`SchemeWeilDivisor.orderAt x : Additive X.functionFieldˣ →+ ℤ`.

This is the local algebraic input for the scheme-theoretic principal-divisor map. Constructing
that map also requires the separate global theorem that a nonzero rational function has nonzero
order at only finitely many codimension-one points; no finiteness assumption is hidden here.

Elementary facts about `Scheme.ord` itself are recorded first, alongside Mathlib's
`Scheme.ord_one` and `Scheme.ord_inv`: orders are invariant under compatible stalk isomorphisms
(`AlgebraicGeometry.Scheme.ord_eq_of_stalkRingEquiv`), in particular under dominant morphisms
inducing an isomorphism of local rings at the point
(`AlgebraicGeometry.Scheme.Hom.ord_functionFieldMap_of_isIso_stalkMap`), such as dominant open
immersions and isomorphisms.
A rational function that restricts to a unit on an affine open has order zero there
(`AlgebraicGeometry.Scheme.Hom.ord_eq_zero_of_functionFieldMap_eq_algebraMap`).
A function regular on `U` has no poles there, so its order at every point of `U` is nonnegative
(`Scheme.ord_germToFunctionField_nonneg`). On an element of the local ring at a codimension-one
point, the order is the length `Ring.ord` of its quotient (`Scheme.ord_algebraMap_stalk`).
For a morphism `i : V ⟶ X` whose stalk map at a point is surjective, such as a closed immersion, the
order at that point of the pullback of a germ on `X` is computed in the quotient of the local ring
of `X` by the kernel of the stalk map (`AlgebraicGeometry.Scheme.Hom.ord_algebraMap_stalkMap`).
More generally, at a codimension-one generization `η`
of a point `x`, the order of a germ at `x` is the `Ring.ord` of its image in `𝒪_{X,η}`
(`Scheme.ord_algebraMap_stalk_of_specializes`), and in particular it is nonnegative
(`Scheme.ord_algebraMap_stalk_nonneg`). It vanishes exactly when the germ lies outside the prime
of `𝒪_{X,x}` under the maximal ideal of `𝒪_{X,η}` (`Scheme.ord_algebraMap_stalk_eq_zero_iff`),
and a generator of that prime has order one (`Scheme.ord_algebraMap_stalk_eq_one`).
For nonzero rational functions `x`, `y` and a point `w`, the function
`Scheme.tameQuotient x y w = y ^ ord_w(x) / x ^ ord_w(y)` has order zero at `w`
(`Scheme.ord_tameQuotient`); up to sign, its residue at a codimension-one point is the tame symbol.

Where the local ring at a codimension-one point is a discrete valuation ring, `orderAt` is
surjective onto `ℤ` (`SchemeWeilDivisor.exists_orderAt_eq`): the powers of a uniformizer supply
a rational function of each prescribed order.

The construction reuses Mathlib's `AlgebraicGeometry.Scheme.ord`, `ordHom`, and
`ord_eq_unzero_ordHom`; no external formalization is vendored.
-/

public section

open AlgebraicGeometry

namespace TauCeti

namespace AlgebraicGeometry

universe u

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]

noncomputable section

namespace Scheme

/-- **Orders of vanishing are invariant under compatible stalk isomorphisms.** For points
`x : X` and `y : Y` of locally Noetherian integral schemes, a ring isomorphism
`σ : 𝒪_{X,x} ≃+* 𝒪_{Y,y}` compatible with a ring homomorphism `τ : K(X) →+* K(Y)` preserves
orders of vanishing (`TauCeti.Ring.ordFrac_map_of_ringEquiv`). -/
theorem _root_.AlgebraicGeometry.Scheme.ord_eq_of_stalkRingEquiv {Y : Scheme.{u}}
    [IsIntegral Y] [IsLocallyNoetherian Y] {x : X} {y : Y}
    (σ : X.presheaf.stalk x ≃+* Y.presheaf.stalk y) (τ : X.functionField →+* Y.functionField)
    (hcompat : ∀ a : X.presheaf.stalk x,
      τ (algebraMap (X.presheaf.stalk x) X.functionField a) =
        algebraMap (Y.presheaf.stalk y) Y.functionField (σ a))
    (g : X.functionField) :
    Y.ord (τ g) y = X.ord g x := by
  have hco : Order.coheight x = Order.coheight y := WithBot.coe_injective <| by
    rw [← ringKrullDim_stalk_eq_coheight, ← ringKrullDim_stalk_eq_coheight,
      ringKrullDim_eq_of_ringEquiv σ]
  by_cases hx : Order.coheight x = 1
  · have hy : Order.coheight y = 1 := hco.symm.trans hx
    rw [AlgebraicGeometry.Scheme.ord_eq_ordHom_of_coheight_eq_one hy,
      AlgebraicGeometry.Scheme.ord_eq_ordHom_of_coheight_eq_one hx]
    congr 2
    have := krullDimLE_of_coheight_le hx.le
    have := krullDimLE_of_coheight_le hy.le
    exact TauCeti.Ring.ordFrac_map_of_ringEquiv σ τ hcompat g
  · rw [AlgebraicGeometry.Scheme.ord_eq_zero_of_coheight_neq_one (hco ▸ hx),
      AlgebraicGeometry.Scheme.ord_eq_zero_of_coheight_neq_one hx]

open CategoryTheory in
/-- **Orders of vanishing are local.** Let `f : W ⟶ X` be a dominant morphism of locally
Noetherian integral schemes inducing an isomorphism of local rings `𝒪_{X,f w} ⟶ 𝒪_{W,w}` at a
point `w`. Then the order at `w` of the pullback `f^* g` of a rational function `g` is the order of
`g` at `f w`: the isomorphism of local rings is compatible with `f^*`, and lengths are invariant
under ring isomorphisms (`TauCeti.Ring.ordFrac_map_of_ringEquiv`). -/
@[simp]
lemma _root_.AlgebraicGeometry.Scheme.Hom.ord_functionFieldMap_of_isIso_stalkMap
    {W : Scheme.{u}} [IsIntegral W] [IsLocallyNoetherian W] (f : W ⟶ X) [IsDominant f]
    {w : W} [IsIso (f.stalkMap w)]
    (g : X.functionField) :
    W.ord (f.functionFieldMap g) w = X.ord g (f w) :=
  _root_.AlgebraicGeometry.Scheme.ord_eq_of_stalkRingEquiv
    (asIso (f.stalkMap w)).commRingCatIsoToRingEquiv
    f.functionFieldMap.hom (f.functionFieldMap_algebraMap_stalk w) g

open CategoryTheory in
/-- A rational function whose pullback to an affine open is a unit of its coordinate ring has
order zero at every point of the open. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.ord_eq_zero_of_functionFieldMap_eq_algebraMap
    {A : Type u} [CommRing A] [IsDomain A] (j : Spec (.of A) ⟶ X)
    [IsOpenImmersion j] [IsDominant j] {f : X.functionField} {a : A} (ha : IsUnit a)
    (hf : j.functionFieldMap f = algebraMap A (Spec (.of A)).functionField a)
    {x : X} (hx : x ∈ Set.range j) : X.ord f x = 0 := by
  have := isLocallyNoetherian_of_isOpenImmersion j
  obtain ⟨y, rfl⟩ := hx
  rw [← j.ord_functionFieldMap_of_isIso_stalkMap, hf, ← germToFunctionField_ΓSpecIso_inv]
  exact _root_.AlgebraicGeometry.Scheme.ord_of_isUnit
    (ha.map (_root_.AlgebraicGeometry.Scheme.ΓSpecIso (.of A)).inv.hom) (x := y) trivial

/-- A regular function on `U` has nonnegative order at every point of `U`: it has no poles where
it is defined. -/
lemma ord_germToFunctionField_nonneg {U : X.Opens} [Nonempty U] (a : Γ(X, U)) {x : X}
    (hx : x ∈ U) : 0 ≤ X.ord (X.germToFunctionField U a) x := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · have h := Scheme.ord_le_smul hx ha (1 : X.functionField)
    rwa [Algebra.smul_def, mul_one, RingHom.algebraMap_toAlgebra,
      AlgebraicGeometry.Scheme.ord_one, Pi.zero_apply] at h

/-- A rational function has nonzero order only at points of codimension one. -/
theorem coheight_eq_one_of_ord_ne_zero {f : X.functionField} {x : X} (h : X.ord f x ≠ 0) :
    Order.coheight x = 1 := by
  by_contra hx
  exact h (_root_.AlgebraicGeometry.Scheme.ord_eq_zero_of_coheight_neq_one hx f)

/-- At a codimension-one point `x`, the order of the image in the function field of an element `c`
of the local ring `𝒪_{X,x}` is its order of vanishing `Ring.ord`, the length of `𝒪_{X,x} ⧸ (c)`.
Both sides are `0` for `c = 0`. -/
theorem ord_algebraMap_stalk {x : X} (hx : Order.coheight x = 1)
    (c : X.presheaf.stalk x) :
    X.ord (algebraMap (X.presheaf.stalk x) X.functionField c) x =
      (Ring.ord (X.presheaf.stalk x) c).toNat := by
  have : Ring.KrullDimLE 1 (X.presheaf.stalk x) := krullDimLE_of_coheight_le hx.le
  rcases eq_or_ne c 0 with rfl | hc
  · have htop := TauCeti.length_self_eq_top_of_ringKrullDim_pos (A := X.presheaf.stalk x)
      (by rw [ringKrullDim_stalk_eq_coheight, hx]; exact zero_lt_one)
    rw [map_zero, _root_.AlgebraicGeometry.Scheme.ord_zero, Ring.ord_zero, htop,
      ENat.toNat_top, Pi.zero_apply, Nat.cast_zero]
  have hnz : c ∈ nonZeroDivisors (X.presheaf.stalk x) := mem_nonZeroDivisors_of_ne_zero hc
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (Ring.ord_ne_top hnz)
  have hne : algebraMap (X.presheaf.stalk x) X.functionField c ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hc
  rw [X.ord_eq_iff hx hne, ← hn, ENat.toNat_natCast]
  simp only [_root_.AlgebraicGeometry.Scheme.ordHom]
  rw [Ring.ordFrac_eq_ord _, Ring.ordMonoidWithZeroHom_eq_coe _ hnz hn.symm]

/-- For a morphism `i : V ⟶ X` and a point `w` of `V` of codimension one at which the stalk map of
`i` is surjective, for instance if `i` is a closed immersion, the order at `w` of the pullback of a
germ `c` at `i w` is the order of vanishing `Ring.ord` of the class of `c` in the quotient of
`𝒪_{X,i w}` by the kernel of the stalk map, which is the local ring of `V` at `w`. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.ord_algebraMap_stalkMap {V X : Scheme.{u}}
    [IsIntegral V] [IsLocallyNoetherian V] (i : V ⟶ X) {w : V}
    (hs : Function.Surjective (i.stalkMap w)) (hw : Order.coheight w = 1)
    {P : Ideal (X.presheaf.stalk (i w))} (hP : RingHom.ker (i.stalkMap w).hom = P)
    (c : X.presheaf.stalk (i w)) :
    V.ord (algebraMap _ V.functionField (i.stalkMap w c)) w =
      (Ring.ord (X.presheaf.stalk (i w) ⧸ P) (Ideal.Quotient.mk P c)).toNat := by
  subst hP
  rw [ord_algebraMap_stalk hw, ← TauCeti.Ring.ord_ringEquiv
    (RingHom.quotientKerEquivOfSurjective hs),
    RingHom.quotientKerEquivOfSurjective_apply_mk]

/-- At a codimension-one generization `η` of `x`, the order of a germ at `x` is the order of
vanishing `Ring.ord` of its image in the one-dimensional local ring `𝒪_{X,η}`. -/
theorem ord_algebraMap_stalk_of_specializes {x η : X} (hη : Order.coheight η = 1) (h : η ⤳ x)
    (b : X.presheaf.stalk x) :
    X.ord (algebraMap (X.presheaf.stalk x) X.functionField b) η =
      (Ring.ord (X.presheaf.stalk η) ((X.presheaf.stalkSpecializes h).hom b)).toNat := by
  rw [← algebraMap_stalkSpecializes h, ord_algebraMap_stalk hη]

/-- A germ at `x` has nonnegative order at every codimension-one generization of `x`. -/
theorem ord_algebraMap_stalk_nonneg {x η : X} (hη : Order.coheight η = 1) (h : η ⤳ x)
    (b : X.presheaf.stalk x) :
    0 ≤ X.ord (algebraMap (X.presheaf.stalk x) X.functionField b) η := by
  rw [ord_algebraMap_stalk_of_specializes hη h]
  exact Int.natCast_nonneg _

/-- At a codimension-one generization `η` of `x`, a nonzero germ at `x` has order zero exactly
when it lies outside the prime of `𝒪_{X,x}` lying under the maximal ideal of `𝒪_{X,η}`. -/
theorem ord_algebraMap_stalk_eq_zero_iff {x η : X} (hη : Order.coheight η = 1) (h : η ⤳ x)
    {b : X.presheaf.stalk x} (hb : b ≠ 0) :
    X.ord (algebraMap (X.presheaf.stalk x) X.functionField b) η = 0 ↔
      b ∉ (IsLocalRing.maximalIdeal (X.presheaf.stalk η)).comap
        (X.presheaf.stalkSpecializes h).hom := by
  have hc := (map_ne_zero_iff _ (stalkSpecializes_injective h)).mpr hb
  have : Ring.KrullDimLE 1 (X.presheaf.stalk η) := krullDimLE_of_coheight_le hη.le
  have hnt := Ring.ord_ne_top (mem_nonZeroDivisors_of_ne_zero hc)
  rw [ord_algebraMap_stalk_of_specializes hη h, Ideal.mem_comap, IsLocalRing.mem_maximalIdeal,
    mem_nonunits_iff, not_not, ← TauCeti.Ring.ord_eq_zero_iff, Int.natCast_eq_zero,
    ENat.toNat_eq_zero]
  exact or_iff_left hnt

/-- At a codimension-one generization `η` of `x`, a generator of the prime of `𝒪_{X,x}`
lying under the maximal ideal of `𝒪_{X,η}` has order one at `η`: its image generates the maximal
ideal of `𝒪_{X,η}`. -/
theorem ord_algebraMap_stalk_eq_one {x η : X} (hη : Order.coheight η = 1) (h : η ⤳ x)
    {p : X.presheaf.stalk x}
    (hp : (IsLocalRing.maximalIdeal (X.presheaf.stalk η)).comap
      (X.presheaf.stalkSpecializes h).hom = Ideal.span {p}) :
    X.ord (algebraMap (X.presheaf.stalk x) X.functionField p) η = 1 := by
  rw [ord_algebraMap_stalk_of_specializes hη h]
  suffices Ring.ord (X.presheaf.stalk η) ((X.presheaf.stalkSpecializes h).hom p) = 1 by
    rw [this, ENat.toNat_one, Nat.cast_one]
  let := (X.presheaf.stalkSpecializes h).hom.toAlgebra
  have := isLocalization_stalkSpecializes h
  have hmax : IsLocalRing.maximalIdeal (X.presheaf.stalk η) =
      Ideal.span {(X.presheaf.stalkSpecializes h).hom p} := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal
      ((IsLocalRing.maximalIdeal (X.presheaf.stalk η)).comap (X.presheaf.stalkSpecializes h).hom),
      hp, Ideal.map_span, Set.image_singleton, RingHom.algebraMap_toAlgebra]
  rw [Ring.ord, ← hmax, Module.length_eq_one_iff, isSimpleModule_iff_isCoatom]
  exact (IsLocalRing.maximalIdeal.isMaximal _).out

section TameQuotient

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
    _root_.AlgebraicGeometry.Scheme.ord_div _ (zpow_ne_zero _ y.ne_zero)
      (zpow_ne_zero _ x.ne_zero),
    _root_.AlgebraicGeometry.Scheme.ord_zpow, _root_.AlgebraicGeometry.Scheme.ord_zpow, mul_comm,
    sub_self]

/-- Exchanging `x` and `y` inverts `y ^ ord_w(x) / x ^ ord_w(y)`. -/
theorem tameQuotient_swap (x y : X.functionFieldˣ) (w : X) :
    tameQuotient y x w = (tameQuotient x y w)⁻¹ := by
  rw [tameQuotient, tameQuotient, inv_div]

/-- `y ^ ord_w(x) / x ^ ord_w(y)` is multiplicative in `y`. -/
theorem tameQuotient_mul_right (x y₁ y₂ : X.functionFieldˣ) (w : X) :
    tameQuotient x (y₁ * y₂) w = tameQuotient x y₁ w * tameQuotient x y₂ w := by
  rw [tameQuotient, tameQuotient, tameQuotient, Units.val_mul,
    _root_.AlgebraicGeometry.Scheme.ord_mul y₁.ne_zero y₂.ne_zero, mul_zpow, zpow_add,
    div_mul_div_comm]

/-- `x ^ ord_w(x) / x ^ ord_w(x) = 1`. -/
@[simp]
theorem tameQuotient_self (x : X.functionFieldˣ) (w : X) : tameQuotient x x w = 1 :=
  div_self' _

end TameQuotient

end Scheme

namespace SchemeWeilDivisor

/-- The order of a nonzero rational function at a codimension-one point, as an additive
homomorphism from the additive form of the unit group of the function field. -/
noncomputable def orderAt (x : CodimensionOnePoint X) :
    Additive (X.functionFieldˣ) →+ ℤ :=
  MonoidHom.toAdditiveLeft
    (WithZero.unitsWithZeroEquiv.toMonoidHom.comp
      (Units.map (X.ordHom x x.property).toMonoidHom))

/-- Evaluating `orderAt` gives Mathlib's integer-valued order of vanishing. -/
@[simp]
lemma orderAt_apply (x : CodimensionOnePoint X) (f : Additive X.functionFieldˣ) :
    orderAt x f = X.ord ((Additive.toMul f : X.functionFieldˣ) : X.functionField) x := by
  rw [X.ord_eq_unzero_ordHom x.property
    (Units.ne_zero (Additive.toMul f : X.functionFieldˣ))]
  simp only [orderAt, MonoidHom.toAdditiveLeft_apply_apply, MonoidHom.coe_comp,
    MulEquiv.coe_toMonoidHom, Function.comp_apply, WithZero.unitsWithZeroEquiv_apply]
  congr 1

/-- **Every integer is an order of vanishing.** At a codimension-one point whose local ring is a
discrete valuation ring, a uniformizer has order one, so its integer powers realize every integer
as the order of a nonzero rational function. -/
theorem exists_orderAt_eq (x : CodimensionOnePoint X)
    [IsDiscreteValuationRing (X.presheaf.stalk (x : X))] (n : ℤ) :
    ∃ g : Additive X.functionFieldˣ, orderAt x g = n := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (X.presheaf.stalk (x : X))
  have hinj := IsFractionRing.injective (X.presheaf.stalk (x : X)) X.functionField
  have hne : algebraMap (X.presheaf.stalk (x : X)) X.functionField ϖ ≠ 0 := fun h ↦
    hϖ.ne_zero (hinj (h.trans (map_zero _).symm))
  have hord : X.ord (algebraMap (X.presheaf.stalk (x : X)) X.functionField ϖ) (x : X) = 1 := by
    rw [X.ord_eq_iff x.property hne]
    simp only [_root_.AlgebraicGeometry.Scheme.ordHom]
    rw [Ring.ordFrac_irreducible hϖ, WithZero.exp_eq_coe_ofAdd]
  refine ⟨n • Additive.ofMul (Units.mk0 _ hne), ?_⟩
  rw [map_zsmul, orderAt_apply]
  simp [hord]

end SchemeWeilDivisor

end

end AlgebraicGeometry

end TauCeti
