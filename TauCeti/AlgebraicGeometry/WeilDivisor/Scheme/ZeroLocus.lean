/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Scheme.Opens
public import TauCeti.AlgebraicGeometry.Scheme.ZeroLocusComponents
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Principal
public import TauCeti.RingTheory.OrderOfVanishing

/-!
# The divisor of zeros of a global function

Let `X` be an integral locally Noetherian scheme and `a` a nonzero global function on `X`. At a
codimension-one point `x`, the order of vanishing of `a` is zero exactly when `a` is a unit at
`x`, and positive exactly when `a` vanishes at `x`; the order is never negative because `a` is a
regular function. When `X` is moreover Noetherian, the principal divisor of `a` is therefore an
effective Weil divisor whose support consists exactly of the codimension-one points of the zero
locus `V(a)`, that is, by `TauCeti.AlgebraicGeometry.Scheme.maximal_mem_zeroLocus_iff`, of the
generic points of the irreducible components of `V(a)`. In particular `V(a)` has finitely many
irreducible components.

This is the divisor of zeros of a regular function: `div(a) = ∑ ord_C(a) [C]` over the
components `C` of `V(a)`, with all coefficients positive. Its application is to a model of a
curve over a discrete valuation ring, where `a` is the uniformizer and `V(a)` is the special
fibre, whose components then carry the multiplicities `ord_C(π)`.

## Main results

* `TauCeti.AlgebraicGeometry.Scheme.ord_algebraMap_eq_zero_iff_isUnit`: a nonzero germ at a
  codimension-one point is a unit exactly when its order there is zero;
* `TauCeti.AlgebraicGeometry.Scheme.ord_germToFunctionField_eq_zero_iff`: the order of a nonzero
  regular function at a codimension-one point vanishes exactly when the function is a unit there;
* `TauCeti.AlgebraicGeometry.Scheme.ord_germToFunctionField_eq_zero_of_mem_basicOpen`: a regular
  function has order zero at every point where it does not vanish;
* `TauCeti.AlgebraicGeometry.Scheme.ord_germToFunctionField_pos_iff`: the order of a nonzero
  regular function at a codimension-one point is positive exactly when the function vanishes there;
* `TauCeti.AlgebraicGeometry.Scheme.exists_coheight_eq_one_specializes_ord_pos`: a nonzero germ
  vanishing at a point has positive order at a codimension-one generization of it, by Krull's
  principal ideal theorem;
* `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.finite_setOf_mem_zeroLocus`: the zero locus of a
  nonzero global function on a Noetherian integral scheme contains finitely many codimension-one
  points;
* `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.principalDivisor_ofMul_mk0_nonneg`: the
  principal divisor of a nonzero global function is effective;
* `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.mem_support_principalDivisor_ofMul_mk0`: its
  support is the set of codimension-one points of the zero locus.

## References

* R. Hartshorne, *Algebraic Geometry*, Section II.6, the divisor of a rational function.
-/

public section

open AlgebraicGeometry Order

namespace TauCeti

namespace AlgebraicGeometry

universe u

variable {X : Scheme.{u}} [IsIntegral X]

namespace Scheme

variable [IsLocallyNoetherian X]

/-- **Germs of order zero are the units.** A nonzero germ at a codimension-one point `x` is a
unit of the local ring exactly when its rational function has order zero at `x`. -/
theorem ord_algebraMap_eq_zero_iff_isUnit {x : X} (hx : coheight x = 1)
    {a : X.presheaf.stalk x} (ha : a ≠ 0) :
    X.ord (algebraMap (X.presheaf.stalk x) X.functionField a) x = 0 ↔ IsUnit a := by
  rw [X.ord_eq_iff hx (Scheme.algebraMap_functionField_ne_zero ha), ofAdd_zero,
    WithZero.coe_one]
  -- `ordHom` is the order of vanishing `Ring.ordFrac` of the one-dimensional local ring at `x`.
  have : Ring.KrullDimLE 1 (X.presheaf.stalk x) := krullDimLE_of_coheight_le hx.le
  simp only [Scheme.ordHom]
  exact Ring.isUnit_iff_ordFrac_one.symm

/-- The order of a nonzero regular function on `U` at a codimension-one point of `U` vanishes
exactly when the function is a unit at that point. -/
theorem ord_germToFunctionField_eq_zero_iff {U : X.Opens} [Nonempty U] {a : Γ(X, U)}
    (ha : a ≠ 0) {x : X} (hxU : x ∈ U) (hx : coheight x = 1) :
    X.ord (X.germToFunctionField U a) x = 0 ↔ x ∈ X.basicOpen a := by
  have hα : X.presheaf.germ U x hxU a ≠ 0 := fun h ↦
    ha (germ_injective_of_isIntegral X x hxU (h.trans (map_zero _).symm))
  rw [← X.algebraMap_germ_eq_germToFunctionField hxU, ord_algebraMap_eq_zero_iff_isUnit hx hα,
    X.mem_basicOpen'' a x, exists_prop_of_true hxU]

/-- A regular function on `U` has order zero at the points where it does not vanish. -/
theorem ord_germToFunctionField_eq_zero_of_mem_basicOpen {U : X.Opens} [Nonempty U] {a : Γ(X, U)}
    {x : X} (hx : x ∈ X.basicOpen a) : X.ord (X.germToFunctionField U a) x = 0 := by
  by_contra h
  have ha : a ≠ 0 := by
    rintro rfl
    exact h (by rw [map_zero, X.ord_zero, Pi.zero_apply])
  exact h ((ord_germToFunctionField_eq_zero_iff ha (X.basicOpen_le a hx)
    (coheight_eq_one_of_ord_ne_zero h)).mpr hx)

/-- The order of a nonzero regular function on `U` at a codimension-one point of `U` is positive
exactly when the function vanishes at that point. -/
theorem ord_germToFunctionField_pos_iff {U : X.Opens} [Nonempty U] {a : Γ(X, U)} (ha : a ≠ 0)
    {x : X} (hxU : x ∈ U) (hx : coheight x = 1) :
    0 < X.ord (X.germToFunctionField U a) x ↔ x ∈ X.zeroLocus {a} := by
  rw [Scheme.zeroLocus_singleton, Set.mem_compl_iff, SetLike.mem_coe,
    ← ord_germToFunctionField_eq_zero_iff ha hxU hx]
  have h := ord_germToFunctionField_nonneg a hxU
  omega

/-- **A nonunit vanishes in codimension one.** A nonzero germ `b` in the maximal ideal of the
local ring at `w` has positive order at some codimension-one generization of `w`, the generic
point of a component of the zero locus of `b` through `w`. -/
theorem exists_coheight_eq_one_specializes_ord_pos {w : X} {b : X.presheaf.stalk w}
    (hb : b ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk w)) (hb0 : b ≠ 0) :
    ∃ η : X, coheight η = 1 ∧ η ⤳ w ∧
      0 < X.ord (algebraMap (X.presheaf.stalk w) X.functionField b) η := by
  obtain ⟨W, hwW, r, rfl⟩ : ∃ (W : X.Opens) (hwW : w ∈ W) (r : Γ(X, W)),
      X.presheaf.germ W w hwW r = b := X.presheaf.exists_germ_eq b
  have : Nonempty W := ⟨⟨w, hwW⟩⟩
  set a : Γ(W.toScheme, ⊤) := W.topIso.inv r
  have ha : a ≠ 0 := by
    intro h
    have hr : W.topIso.hom a = r := CategoryTheory.Iso.inv_hom_id_apply W.topIso r
    exact hb0 (by rw [← hr, h, map_zero, map_zero])
  -- A point of the open subscheme `W` lies in the basic open of `a` exactly when its image in
  -- `X` lies in the basic open of `r`.
  have hmem (y : W.toScheme) : y ∈ W.toScheme.basicOpen a ↔ y.val ∈ X.basicOpen r := by
    rw [← Scheme.Opens.ι_image_basicOpen_topIso_inv W r]
    exact (W.ι.isOpenEmbedding.injective.mem_set_image).symm
  let w' : W.toScheme := ⟨w, hwW⟩
  have hwZ : w' ∈ W.toScheme.zeroLocus {a} := by
    rw [Scheme.zeroLocus_singleton]
    intro h
    exact (IsLocalRing.mem_maximalIdeal _).mp hb ((X.mem_basicOpen r w hwW).mp ((hmem w').mp h))
  obtain ⟨y, hy, hyw⟩ := exists_maximal_mem_zeroLocus_specializes hwZ
  have hy1 : coheight y.val = 1 :=
    (coheight_eq_of_isOpenImmersion (x := y) W.ι).trans
      (coheight_eq_one_of_maximal_mem_zeroLocus ha hy)
  have hyw' : y.val ⤳ w := hyw.map continuous_subtypeVal
  refine ⟨y.val, hy1, hyw', lt_of_le_of_ne (ord_algebraMap_stalk_nonneg hy1 hyw' _) ?_⟩
  -- The germ of `r` at `y` is not a unit, since `y` lies in the zero locus of `a`.
  refine fun h ↦ (ord_algebraMap_stalk_eq_zero_iff hy1 hyw' hb0).mp h.symm ?_
  have hyZ : y ∉ W.toScheme.basicOpen a := by
    have := hy.prop
    rwa [Scheme.zeroLocus_singleton] at this
  rw [hmem, X.mem_basicOpen r y.val (hyw'.mem_open W.isOpen hwW)] at hyZ
  rw [Ideal.mem_comap, ← CommRingCat.comp_apply, TopCat.Presheaf.germ_stalkSpecializes]
  exact (IsLocalRing.mem_maximalIdeal _).mpr hyZ

end Scheme

namespace SchemeWeilDivisor

variable [IsNoetherian X]

/-- The zero locus of a nonzero global function on a Noetherian integral scheme contains only
finitely many codimension-one points: it misses the nonempty open complement of that zero
locus. -/
theorem finite_setOf_mem_zeroLocus {a : Γ(X, ⊤)} (ha : a ≠ 0) :
    {x : CodimensionOnePoint X | (x : X) ∈ X.zeroLocus {a}}.Finite := by
  have : Nonempty (X.basicOpen a) := ⟨⟨genericPoint X, Scheme.genericPoint_mem_basicOpen ha⟩⟩
  refine (CodimensionOnePoint.finite_setOfPred_notMem (X.basicOpen a)).subset fun x hx ↦ ?_
  simpa [Scheme.zeroLocus_singleton] using hx

/-- The principal divisor of a nonzero global function is effective: a regular function has no
poles. -/
theorem principalDivisor_ofMul_mk0_nonneg {a : Γ(X, ⊤)}
    (ha : X.germToFunctionField ⊤ a ≠ 0) :
    0 ≤ (WeilDivisor.OrderSystem.ofScheme X).principalDivisor
      (Additive.ofMul (Units.mk0 _ ha)) := by
  rw [WeilDivisor.nonneg_iff]
  intro x
  rw [WeilDivisor.OrderSystem.coeff_principalDivisor, WeilDivisor.OrderSystem.ofScheme_ord,
    orderAt_apply, toMul_ofMul, Units.val_mk0]
  exact Scheme.ord_germToFunctionField_nonneg a trivial

/-- The support of the principal divisor of a nonzero global function consists of the
codimension-one points at which the function vanishes, that is, the generic points of the
irreducible components of its zero locus. -/
theorem mem_support_principalDivisor_ofMul_mk0 {a : Γ(X, ⊤)}
    (ha : X.germToFunctionField ⊤ a ≠ 0) (x : CodimensionOnePoint X) :
    x ∈ ((WeilDivisor.OrderSystem.ofScheme X).principalDivisor
        (Additive.ofMul (Units.mk0 _ ha))).support ↔
      (x : X) ∈ X.zeroLocus {a} := by
  have ha' : a ≠ 0 := fun h ↦ ha (h ▸ map_zero _)
  rw [WeilDivisor.mem_support_iff, WeilDivisor.OrderSystem.coeff_principalDivisor,
    WeilDivisor.OrderSystem.ofScheme_ord, orderAt_apply, toMul_ofMul, Units.val_mk0,
    ← Scheme.ord_germToFunctionField_pos_iff ha' trivial x.property]
  have h := Scheme.ord_germToFunctionField_nonneg a (x := x) trivial
  omega

end SchemeWeilDivisor

end AlgebraicGeometry

end TauCeti
