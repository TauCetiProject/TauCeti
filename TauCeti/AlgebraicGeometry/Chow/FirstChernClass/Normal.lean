/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Chow.FirstChernClass
public import TauCeti.AlgebraicGeometry.Scheme.Normal
import TauCeti.AlgebraicGeometry.CartierDivisor.Pullback
import TauCeti.AlgebraicGeometry.Chow.DivisorClass
import TauCeti.AlgebraicGeometry.Chow.Tame.Reciprocity

/-!
# Commutativity of the intersection of two divisors on a normal scheme

Let `D` and `E` be Cartier divisors on a normal integral scheme `X` of dimension `k + 2`, locally of
finite type over a field. This file proves `c₁(𝒪(D)) ∩ [E] = c₁(𝒪(E)) ∩ [D]` in `CH_k(X)`. For
principal `E` it says that `c₁(𝒪(D))` kills the divisors of rational functions, which is the reason
why the first Chern class descends to Chow groups.

At every point `v` of codimension one choose local equations `x_v` of `D` and `y_v` of `E`. The
divisor `D - div x_v` is trivial at `v`, so it restricts to a Cartier divisor `D_v` on the closure
of `v`, whose line bundle is the restriction of `𝒪(D)`; let `E_v` be the similar restriction of `E`.
Fix a point `z` and local equations `x` and `y` of `D` and `E` at `z`. They are also local equations
at every `v` specializing to `z`, so `ord_v(x) = ord_v(D)` and `ord_v(y) = ord_v(E)`, and the
quotient `y ^ ord_v(x) / x ^ ord_v(y)` is the product of `y_v ^ ord_v(D) / x_v ^ ord_v(E)`,
`(y / y_v) ^ ord_v(D)` and `(x / x_v) ^ (-ord_v(E))`. By tame reciprocity for the fixed functions
`x` and `y`, the orders at `z` of the restrictions of the full quotients
`y ^ ord_v(x) / x ^ ord_v(y)` add up to zero over all `v`. So
`Σ_v ord_v(E) [D_v] - Σ_v ord_v(D) [E_v]` has the same coefficient at `z` as the sum of the divisors
of the restrictions of `y_v ^ ord_v(D) / x_v ^ ord_v(E)`. These functions do not depend on `z`, so
this sum is a rational equivalence.

## Main declarations

* `Chow.cyclesC1_toLineBundleClass_comm_of_isNormalScheme`: `c₁(𝒪(D)) ∩ [E] = c₁(𝒪(E)) ∩ [D]`;
* `Chow.cyclesC1_div_eq_zero_of_isNormalScheme`: `c₁(L) ∩ div r = 0`.

Both statements hold on every integral scheme locally of finite type over a field (Fulton,
Theorem 2.4), which reduces to the normal case by passing to the normalization and pushing forward
along it with the projection formula `Chow.properPushforward_cyclesC1`. This is done in
`TauCeti.AlgebraicGeometry.Chow.FirstChernClass.ChowGroup`: for the second statement in
`Chow.cyclesC1_eq_zero_of_mem_ratEquiv`, where it makes `c₁(L)` descend to Chow groups, and for the
first in `Chow.cyclesC1_toLineBundleClass_comm`, through the commutativity `Chow.c1_comm` of first
Chern classes on Chow groups.

## References

* W. Fulton, *Intersection Theory*, 2nd ed., Theorem 2.4.
* [The Stacks Project, Tag 02TG](https://stacks.math.columbia.edu/tag/02TG).
-/

public section

open AlgebraicGeometry Order Topology TopologicalSpace CategoryTheory
open AlgebraicGeometry.Scheme.IdealSheafData

universe u

namespace TauCeti.AlgebraicGeometry.Chow

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]

section RestrictedDivisor

variable (D : Scheme.CartierDivisor X) (v : X)

/-- A chosen local equation of `D` at `v`. -/
private noncomputable def localEquation : X.functionFieldˣ :=
  (D.exists_isLocalEquationAt v).choose

omit [IsLocallyNoetherian X] in
private lemma isLocalEquationAt_localEquation : D.IsLocalEquationAt v (localEquation D v) :=
  (D.exists_isLocalEquationAt v).choose_spec

omit [IsLocallyNoetherian X] in
private lemma isLocalEquationAt_one_sub :
    (D - Scheme.principalCartierDivisor X (localEquation D v)).IsLocalEquationAt
      ((vanishingIdeal ⟨closure {v}, isClosed_closure⟩).subschemeι (genericPoint _)) 1 := by
  rw [subschemeι_genericPoint_vanishingIdeal_closure_singleton]
  exact (isLocalEquationAt_localEquation D v).sub_principalCartierDivisor

/-- A Cartier divisor on the closure of `v` whose line bundle is the restriction of `𝒪(D)`: the
restriction of the linearly equivalent divisor `D - div g`, for a local equation `g` of `D` at
`v`. -/
private noncomputable def restrictedDivisor :
    Scheme.CartierDivisor (vanishingIdeal ⟨closure {v}, isClosed_closure⟩).subscheme :=
  (D - Scheme.principalCartierDivisor X (localEquation D v)).pullback _
    (isLocalEquationAt_one_sub D v)

omit [IsLocallyNoetherian X] in
private lemma toLineBundleClass_restrictedDivisor :
    (restrictedDivisor D v).toLineBundleClass = LineBundleClass.pullback
      (vanishingIdeal ⟨closure {v}, isClosed_closure⟩).subschemeι D.toLineBundleClass := by
  rw [restrictedDivisor, Scheme.CartierDivisor.toLineBundleClass_pullback]
  congr 1
  refine Scheme.CartierDivisor.toLineBundleClass_eq_iff.mpr
    ⟨(localEquation D v)⁻¹, ?_⟩
  simp

variable {D v}

/-- The coefficients of the restricted divisor are the orders of the restriction of `x / g`, where
`x` is a local equation of `D` and `g` is the chosen local equation of `D` at `v`. -/
private lemma toAlgebraicCycle_restrictedDivisor_apply {x : X.functionFieldˣ}
    {z : (vanishingIdeal ⟨closure {v}, isClosed_closure⟩).subscheme}
    (hx : D.IsLocalEquationAt ((vanishingIdeal ⟨closure {v}, isClosed_closure⟩).subschemeι z) x) :
    (restrictedDivisor D v).toAlgebraicCycle z = AlgebraicCycle.div
      ((vanishingIdeal ⟨closure {v}, isClosed_closure⟩).subschemeι.restrictFunction
        (x * (localEquation D v)⁻¹)) z := by
  have h := hx.mul
    (Scheme.CartierDivisor.isLocalEquationAt_principalCartierDivisor _ (localEquation D v)).inv
  rw [← sub_eq_add_neg] at h
  obtain ⟨a, ha⟩ := (h.of_specializes
    ((genericPoint_specializes z).map (Scheme.Hom.continuous _))).exists_unit_eq
      (isLocalEquationAt_one_sub D v)
  rw [← ha] at h ⊢
  rw [restrictedDivisor, Scheme.CartierDivisor.toAlgebraicCycle_apply_eq_ord
    (Scheme.CartierDivisor.isLocalEquationAt_pullback (isLocalEquationAt_one_sub D v) h),
    Scheme.Hom.restrictFunction_eq a.isUnit (by simp), AlgebraicCycle.div_apply]
  congr 2
  ext
  simp

end RestrictedDivisor

section Identity

variable (D E : Scheme.CartierDivisor X) (v : X)

private lemma ord_mul_inv_localEquation {x : X.functionFieldˣ} (hx : D.IsLocalEquationAt v x) :
    X.ord ((x * (localEquation D v)⁻¹ : X.functionFieldˣ) : X.functionField) v = 0 := by
  rw [Units.val_mul, Units.val_inv_eq_inv_val,
    X.ord_mul x.ne_zero (inv_ne_zero (Units.ne_zero _)), X.ord_inv,
    ← Scheme.CartierDivisor.toAlgebraicCycle_apply_eq_ord hx,
    ← Scheme.CartierDivisor.toAlgebraicCycle_apply_eq_ord (isLocalEquationAt_localEquation D v),
    add_neg_cancel]

/-- The restriction to the closure of `v` of the tame quotient of the chosen local equations of
`D` and `E` at `v`. -/
private noncomputable def localTameFunction :
    (vanishingIdeal ⟨closure {v}, isClosed_closure⟩).subscheme.functionFieldˣ :=
  (vanishingIdeal ⟨closure {v}, isClosed_closure⟩).subschemeι.restrictFunction
    (Scheme.tameQuotient (localEquation D v) (localEquation E v) v)

variable {D E v} in
/-- The tame quotient of local equations `x` and `y` of `D` and `E` at `v` is the tame quotient of
the chosen local equations at `v`, times powers of the functions `y / y_v` and `x / x_v` of order
zero at `v`. -/
private lemma tameQuotient_eq_mul {x y : X.functionFieldˣ} (hx : D.IsLocalEquationAt v x)
    (hy : E.IsLocalEquationAt v y) :
    Scheme.tameQuotient x y v =
      Scheme.tameQuotient (localEquation D v) (localEquation E v) v *
        ((y * (localEquation E v)⁻¹) ^ D.toAlgebraicCycle v *
          (x * (localEquation D v)⁻¹) ^ (-E.toAlgebraicCycle v)) := by
  rw [Scheme.tameQuotient_def, Scheme.tameQuotient_def,
    ← Scheme.CartierDivisor.toAlgebraicCycle_apply_eq_ord hx,
    ← Scheme.CartierDivisor.toAlgebraicCycle_apply_eq_ord hy,
    ← Scheme.CartierDivisor.toAlgebraicCycle_apply_eq_ord (isLocalEquationAt_localEquation D v),
    ← Scheme.CartierDivisor.toAlgebraicCycle_apply_eq_ord (isLocalEquationAt_localEquation E v),
    zpow_neg, ← div_eq_mul_inv, div_mul_div_comm, ← mul_zpow, ← mul_zpow,
    mul_mul_inv_cancel'_right, mul_mul_inv_cancel'_right]

variable {D E v} in
/-- At a point `z` of the closure of a point `v` of codimension one, the tame divisor of local
equations of `D` and `E` at `z` differs from the divisor of the tame function of local equations at
`v` by multiples of the restrictions of `D` and `E`. -/
private lemma tameDivisor_apply_eq [IsNormalScheme X] {x y : X.functionFieldˣ} {z : X}
    (hv : coheight v = 1) (hx : D.IsLocalEquationAt z x) (hy : E.IsLocalEquationAt z y) :
    tameDivisor x y v z =
      AlgebraicCycle.map (vanishingIdeal ⟨closure {v}, isClosed_closure⟩).subschemeι height height
          (AlgebraicCycle.div (localTameFunction D E v)) z +
        (D.toAlgebraicCycle v •
          AlgebraicCycle.map (vanishingIdeal ⟨closure {v}, isClosed_closure⟩).subschemeι
            height height (restrictedDivisor E v).toAlgebraicCycle z -
        E.toAlgebraicCycle v •
          AlgebraicCycle.map (vanishingIdeal ⟨closure {v}, isClosed_closure⟩).subschemeι
            height height (restrictedDivisor D v).toAlgebraicCycle z) := by
  by_cases hz : v ⤳ z
  swap
  · have hz' := mt (mem_range_subschemeι_vanishingIdeal_closure_singleton_iff v z).mp hz
    rw [tameDivisor_def]
    simp only [AlgebraicCycle.map_apply_eq_zero_of_notMem_range _ _ _ _ hz', smul_zero, sub_zero,
      add_zero]
  obtain ⟨z, rfl⟩ := (mem_range_subschemeι_vanishingIdeal_closure_singleton_iff v z).mpr hz
  have hxv := hx.of_specializes hz
  have hyv := hy.of_specializes hz
  have hη := subschemeι_genericPoint_vanishingIdeal_closure_singleton v
  have := IsNormalScheme.isDiscreteValuationRing_stalk _ (hη.symm ▸ hv)
  -- The factors have order zero at `v`, the image of the generic point of the closure of `v`, so
  -- the restriction is multiplicative on them.
  have hord {t : X.functionFieldˣ} (ht : X.ord (t : X.functionField) v = 0) :
      X.ord (t : X.functionField) ((vanishingIdeal
        ⟨closure {v}, isClosed_closure⟩).subschemeι (genericPoint _)) = 0 := by
    rw [hη, ht]
  have hzpow {t : X.functionFieldˣ} (ht : X.ord (t : X.functionField) v = 0) (n : ℤ) :
      X.ord ((t ^ n : X.functionFieldˣ) : X.functionField) v = 0 := by
    rw [Units.val_zpow_eq_zpow_val, X.ord_zpow, ht, mul_zero]
  have hD := ord_mul_inv_localEquation D v hxv
  have hE := ord_mul_inv_localEquation E v hyv
  have hDn := hzpow hD (-E.toAlgebraicCycle v)
  have hEn := hzpow hE (D.toAlgebraicCycle v)
  have hprod : X.ord (((y * (localEquation E v)⁻¹) ^ D.toAlgebraicCycle v *
      (x * (localEquation D v)⁻¹) ^ (-E.toAlgebraicCycle v) : X.functionFieldˣ) :
        X.functionField) v = 0 := by
    rw [Units.val_mul, X.ord_mul (Units.ne_zero _) (Units.ne_zero _), hEn, hDn, add_zero]
  simp only [tameDivisor_def, AlgebraicCycle.map_height_apply_of_isClosedImmersion,
    toAlgebraicCycle_restrictedDivisor_apply hx, toAlgebraicCycle_restrictedDivisor_apply hy]
  rw [tameQuotient_eq_mul hxv hyv,
    Scheme.Hom.restrictFunction_mul _ (hord (Scheme.ord_tameQuotient _ _ _)) (hord hprod),
    Scheme.Hom.restrictFunction_mul _ (hord hEn) (hord hDn),
    Scheme.Hom.restrictFunction_zpow, Scheme.Hom.restrictFunction_zpow,
    ← localTameFunction]
  simp only [AlgebraicCycle.div_mul, AlgebraicCycle.div_zpow,
    Function.locallyFinsuppWithin.coe_add, Function.locallyFinsuppWithin.coe_neg,
    Function.locallyFinsuppWithin.coe_zsmul, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, neg_smul,
    sub_eq_add_neg]

/-- The reduced cycle of the union of the supports of the cycles of `D` and `E`: its coefficients
are `1` where `D` or `E` has a nonzero coefficient, and `0` elsewhere. -/
private noncomputable def supportCycle : AlgebraicCycle X ℤ :=
  D.toAlgebraicCycle.mapRange (fun n : ℤ ↦ if n = 0 then 0 else 1) (by simp) ⊔
    E.toAlgebraicCycle.mapRange (fun n : ℤ ↦ if n = 0 then 0 else 1) (by simp)

private lemma supportCycle_apply :
    supportCycle D E v =
      if D.toAlgebraicCycle v = 0 ∧ E.toAlgebraicCycle v = 0 then 0 else 1 := by
  by_cases hD : D.toAlgebraicCycle v = 0 <;> by_cases hE : E.toAlgebraicCycle v = 0 <;>
    simp [supportCycle, Function.locallyFinsuppWithin.max_apply, hD, hE]

private lemma coheight_eq_one_of_supportCycle_ne_zero (h : supportCycle D E v ≠ 0) :
    coheight v = 1 := by
  by_contra hv
  exact h (by simp [supportCycle_apply,
    D.toAlgebraicCycle_apply_of_coheight_ne_one hv,
    E.toAlgebraicCycle_apply_of_coheight_ne_one hv])

/-- `tameDivisor_apply_eq`, at every point of `X` and with the coefficients of `supportCycle`. -/
private lemma tameDivisor_apply_eq_supportCycle [IsNormalScheme X] {x y : X.functionFieldˣ} {z : X}
    (hx : D.IsLocalEquationAt z x) (hy : E.IsLocalEquationAt z y) :
    tameDivisor x y v z =
      supportCycle D E v •
        AlgebraicCycle.map (vanishingIdeal ⟨closure {v}, isClosed_closure⟩).subschemeι height height
          (Scheme.principalCartierDivisor _ (localTameFunction D E v)).toAlgebraicCycle z +
        (D.toAlgebraicCycle v •
          AlgebraicCycle.map (vanishingIdeal ⟨closure {v}, isClosed_closure⟩).subschemeι
            height height (restrictedDivisor E v).toAlgebraicCycle z -
        E.toAlgebraicCycle v •
          AlgebraicCycle.map (vanishingIdeal ⟨closure {v}, isClosed_closure⟩).subschemeι
            height height (restrictedDivisor D v).toAlgebraicCycle z) := by
  by_cases hv : coheight v = 1
  swap
  · rw [tameDivisor_eq_zero_of_coheight_ne_one _ _ hv,
      D.toAlgebraicCycle_apply_of_coheight_ne_one hv,
      E.toAlgebraicCycle_apply_of_coheight_ne_one hv,
      not_imp_comm.mp (coheight_eq_one_of_supportCycle_ne_zero D E v) hv]
    simp
  rw [tameDivisor_apply_eq hv hx hy, Scheme.CartierDivisor.toAlgebraicCycle_principalCartierDivisor]
  congr 1
  rw [supportCycle_apply]
  split_ifs with h
  swap
  · rw [one_smul]
  · obtain ⟨hD, hE⟩ := h
    have hf : localTameFunction D E v = 1 := by
      rw [localTameFunction, Scheme.tameQuotient_def,
        ← Scheme.CartierDivisor.toAlgebraicCycle_apply_eq_ord (isLocalEquationAt_localEquation D v),
        ← Scheme.CartierDivisor.toAlgebraicCycle_apply_eq_ord (isLocalEquationAt_localEquation E v),
        hD, hE, zpow_zero, zpow_zero, div_one, Scheme.Hom.restrictFunction_one]
    rw [hf, AlgebraicCycle.div_one, AlgebraicCycle.map_zero, Function.locallyFinsuppWithin.coe_zero,
      Pi.zero_apply, smul_zero]

end Identity

section Field

variable (κ : Type u) [Field κ] [X.Over (Spec (.of κ))] [LocallyOfFiniteType (X ↘ Spec (.of κ))]

include κ in
/-- The intersections `E ∩ [D]` and `D ∩ [E]`, formed with the restricted divisors, differ by the
divisors of the tame functions. -/
private lemma cartierIntersection_sub_eq [IsNormalScheme X] (D E : Scheme.CartierDivisor X) :
    cartierIntersection (restrictedDivisor D) E.toAlgebraicCycle -
        cartierIntersection (restrictedDivisor E) D.toAlgebraicCycle =
      cartierIntersection (fun v ↦ Scheme.principalCartierDivisor _ (localTameFunction D E v))
        (supportCycle D E) := by
  ext z
  obtain ⟨x, hx⟩ := D.exists_isLocalEquationAt z
  obtain ⟨y, hy⟩ := E.exists_isLocalEquationAt z
  have h := finsum_tameDivisor_apply_eq_zero x y κ z
  have hfin (α : AlgebraicCycle X ℤ) (F : ∀ v : X,
      Scheme.CartierDivisor (vanishingIdeal ⟨closure {v}, isClosed_closure⟩).subscheme) :
      (Function.support fun v ↦ α v • AlgebraicCycle.map
        (vanishingIdeal ⟨closure {v}, isClosed_closure⟩).subschemeι height height
          (F v).toAlgebraicCycle z).Finite :=
    Function.locallyFinsupp.finite_support_apply _
      (Function.locallyFinsupp.locallyFinite_support_zsmul _ (fun _ ↦
        AlgebraicCycle.support_map_subschemeι_vanishingIdeal_subset height _ height
          (F _).toAlgebraicCycle) α) z
  have h1 := hfin (supportCycle D E) fun v ↦
    Scheme.principalCartierDivisor _ (localTameFunction D E v)
  have h2 := hfin D.toAlgebraicCycle (restrictedDivisor E)
  have h3 := hfin E.toAlgebraicCycle (restrictedDivisor D)
  rw [finsum_congr fun v ↦ tameDivisor_apply_eq_supportCycle D E v hx hy,
    finsum_add_distrib h1 ((h2.union h3).subset (Function.support_sub _ _)),
    finsum_sub_distrib h2 h3] at h
  rw [Function.locallyFinsuppWithin.coe_sub, Pi.sub_apply, cartierIntersection_apply,
    cartierIntersection_apply, cartierIntersection_apply]
  linear_combination -h

/-- **Commutativity of the intersection of two Cartier divisors** (Fulton, *Intersection Theory*,
Theorem 2.4), on a normal scheme: `c₁(𝒪(D)) ∩ [E] = c₁(𝒪(E)) ∩ [D]` for Cartier divisors `D` and
`E` on a normal integral scheme of dimension `k + 2`, locally of finite type over a field. -/
theorem cyclesC1_toLineBundleClass_comm_of_isNormalScheme [IsNormalScheme X] {k : ℤ}
    (hX : genericPoint X ∈ pointsOfDimension X (k + 1 + 1)) (D E : Scheme.CartierDivisor X) :
    cyclesC1 κ k D.toLineBundleClass
        ⟨E.toAlgebraicCycle, E.toAlgebraicCycle_mem_cyclesOfDimension κ hX⟩ =
      cyclesC1 κ k E.toLineBundleClass
        ⟨D.toAlgebraicCycle, D.toAlgebraicCycle_mem_cyclesOfDimension κ hX⟩ := by
  rw [cyclesC1_eq_cycleClass κ fun v _ ↦ toLineBundleClass_restrictedDivisor D v,
    cyclesC1_eq_cycleClass κ fun v _ ↦ toLineBundleClass_restrictedDivisor E v,
    cycleClass_eq_cycleClass_iff]
  refine cartierIntersection_mem_ratEquiv _ ⟨supportCycle D E, ?_⟩
    (fun v _ ↦ Scheme.CartierDivisor.mem_principalSubgroup.mpr
      ⟨localTameFunction D E v, rfl⟩) ?_
  swap
  · rw [AddSubgroup.coe_sub, coe_cyclesCartierIntersection, coe_cyclesCartierIntersection]
    exact cartierIntersection_sub_eq κ D E
  exact mem_cyclesOfDimension_iff.mpr fun v hv ↦ mem_pointsOfDimension_of_coheight_eq_one κ hX
    (coheight_eq_one_of_supportCycle_ne_zero D E v hv)

/-- On a normal integral scheme of dimension `k + 2`, locally of finite type over a field, the first
Chern class of a line bundle kills the divisors of rational functions. -/
theorem cyclesC1_div_eq_zero_of_isNormalScheme [IsNormalScheme X] {k : ℤ}
    (hX : genericPoint X ∈ pointsOfDimension X (k + 1 + 1)) (a : LineBundleClass X)
    (r : X.functionFieldˣ) {α : cyclesOfDimension X (k + 1)}
    (hα : (α : AlgebraicCycle X ℤ) = AlgebraicCycle.div r) : cyclesC1 κ k a α = 0 := by
  obtain ⟨D, rfl⟩ := Scheme.CartierDivisor.toLineBundleClass_surjective a
  have h := cyclesC1_toLineBundleClass_comm_of_isNormalScheme κ hX D
    (Scheme.principalCartierDivisor X r)
  have h1 : (Scheme.principalCartierDivisor X r).toLineBundleClass = 1 := by simp
  rw [h1, cyclesC1_one, zero_apply] at h
  rw [← h]
  congr 1
  exact Subtype.ext
    (hα.trans (Scheme.CartierDivisor.toAlgebraicCycle_principalCartierDivisor r).symm)

end Field

end TauCeti.AlgebraicGeometry.Chow
