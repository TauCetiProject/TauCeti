/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicCycle.Principal
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Cartier.Inverse

/-!
# The cycle of a Cartier divisor

A Cartier divisor `D` on a locally Noetherian integral scheme `X` has an associated cycle
`[D] = Σ_x ord_x(f_x) [x]`, where `f_x` is a local equation of `D` at `x` and the sum runs over the
points of codimension one. The sum is locally finite because `D` has a single equation near each
point, and the orders of that equation have locally finite support. In contrast to the Weil divisor
`Scheme.CartierDivisor.toWeilDivisor`, which is a finite sum, no quasi-compactness is needed.

## Main declarations

* `Scheme.CartierDivisor.toAlgebraicCycle`: the cycle of a Cartier divisor, as an additive map;
* `Scheme.CartierDivisor.toAlgebraicCycle_apply_eq_ord`: its coefficient at a point is the order
  there of any local equation;
* `Scheme.CartierDivisor.toAlgebraicCycle_principalCartierDivisor`: the cycle of the principal
  Cartier divisor of `f` is the principal cycle `div f`;
* `Scheme.CartierDivisor.toAlgebraicCycle_toWeilDivisor`: on a Noetherian scheme it is the cycle of
  the associated Weil divisor.

## References

* W. Fulton, *Intersection Theory*, 2nd ed., §2.1.
* [The Stacks Project, Section 42.24](https://stacks.math.columbia.edu/tag/02SI).
-/

public section

open AlgebraicGeometry Order Topology TopologicalSpace

universe u

namespace TauCeti.AlgebraicGeometry.Scheme.CartierDivisor

variable {X : Scheme.{u}} [IsIntegral X]

section LocallyNoetherian

variable [IsLocallyNoetherian X]

open Classical in
/-- The coefficient of the cycle of a Cartier divisor at a point: its order at a point of
codimension one, and zero elsewhere. -/
private noncomputable def cycleCoeff (D : CartierDivisor X) (x : X) : ℤ :=
  if hx : coheight x = 1 then D.orderAt ⟨x, hx⟩ else 0

private lemma cycleCoeff_of_coheight_eq_one (D : CartierDivisor X) {x : X} (hx : coheight x = 1) :
    cycleCoeff D x = D.orderAt ⟨x, hx⟩ :=
  dite_eq_left hx

private lemma cycleCoeff_of_coheight_ne_one (D : CartierDivisor X) {x : X} (hx : coheight x ≠ 1) :
    cycleCoeff D x = 0 :=
  dite_eq_right hx

private lemma cycleCoeff_zero (x : X) : cycleCoeff 0 x = 0 := by
  by_cases hx : coheight x = 1
  · rw [cycleCoeff_of_coheight_eq_one _ hx, orderAt_zero]
  · rw [cycleCoeff_of_coheight_ne_one _ hx]

private lemma cycleCoeff_add (D E : CartierDivisor X) (x : X) :
    cycleCoeff (D + E) x = cycleCoeff D x + cycleCoeff E x := by
  by_cases hx : coheight x = 1
  · simp only [cycleCoeff_of_coheight_eq_one _ hx, orderAt_add]
  · simp only [cycleCoeff_of_coheight_ne_one _ hx, add_zero]

private lemma cycleCoeff_eq_ord {D : CartierDivisor X} {x : X} {f : X.functionFieldˣ}
    (hf : D.IsLocalEquationAt x f) : cycleCoeff D x = X.ord (f : X.functionField) x := by
  by_cases hx : coheight x = 1
  · obtain ⟨V, hxV, hV⟩ := isLocalEquationAt_iff.mp hf
    have : Nonempty V := ⟨⟨x, hxV⟩⟩
    rw [cycleCoeff_of_coheight_eq_one D hx,
      D.orderAt_eq_of_restrict_eq_rationalUnitClass ⟨x, hx⟩ V hxV (Additive.ofMul f) hV.symm]
    simp
  · rw [cycleCoeff_of_coheight_ne_one D hx, Scheme.ord_eq_zero_of_coheight_neq_one hx]

/-- The cycle `[D] = Σ_x ord_x(f_x) [x]` of a Cartier divisor `D` on a locally Noetherian integral
scheme, where `f_x` is any local equation of `D` at `x`. -/
noncomputable def toAlgebraicCycle : CartierDivisor X →+ AlgebraicCycle X ℤ where
  toFun D :=
    { toFun := cycleCoeff D
      supportWithinDomain' := Set.subset_univ _
      supportLocallyFiniteWithinDomain' := fun z _ ↦ by
        -- Near `z`, the coefficients are the orders of a single rational function.
        obtain ⟨f, hf⟩ := D.exists_isLocalEquationAt z
        obtain ⟨V, hzV, hV⟩ := isLocalEquationAt_iff.mp hf
        have : Nonempty V := ⟨⟨z, hzV⟩⟩
        obtain ⟨t, ht, hfin⟩ := Scheme.exists_mem_nhds_finite_inter_support_ord f z
        refine ⟨V ∩ t, Filter.inter_mem (V.isOpen.mem_nhds hzV) ht, hfin.subset ?_⟩
        rintro x ⟨⟨hxV, hxt⟩, hx⟩
        refine ⟨hxt, ?_⟩
        rwa [Function.mem_support,
          cycleCoeff_eq_ord (isLocalEquationAt_of_rationalUnitClass_eq hV hxV)] at hx }
  map_zero' := by
    ext x
    exact cycleCoeff_zero x
  map_add' D E := by
    ext x
    rw [Function.locallyFinsuppWithin.coe_add, Pi.add_apply]
    exact cycleCoeff_add D E x

/-- The coefficients of `toAlgebraicCycle D` are `cycleCoeff D`, by definition. -/
private lemma toAlgebraicCycle_apply_eq_cycleCoeff (D : CartierDivisor X) (x : X) :
    D.toAlgebraicCycle x = cycleCoeff D x :=
  rfl

/-- The coefficient of the cycle of a Cartier divisor at a point is the order there of any local
equation. -/
theorem toAlgebraicCycle_apply_eq_ord {D : CartierDivisor X} {x : X} {f : X.functionFieldˣ}
    (hf : D.IsLocalEquationAt x f) : D.toAlgebraicCycle x =
      X.ord (f : X.functionField) x := by
  rw [toAlgebraicCycle_apply_eq_cycleCoeff, cycleCoeff_eq_ord hf]

/-- The coefficient of the cycle of a Cartier divisor at a point of codimension one is the order of
the divisor there. -/
@[simp]
theorem toAlgebraicCycle_apply (D : CartierDivisor X) (x : CodimensionOnePoint X) :
    D.toAlgebraicCycle x = D.orderAt x := by
  rw [toAlgebraicCycle_apply_eq_cycleCoeff, cycleCoeff_of_coheight_eq_one D x.property]

/-- The cycle of a Cartier divisor vanishes at points whose codimension is not one. -/
@[simp]
theorem toAlgebraicCycle_apply_of_coheight_ne_one (D : CartierDivisor X) {x : X}
    (hx : coheight x ≠ 1) : D.toAlgebraicCycle x = 0 := by
  rw [toAlgebraicCycle_apply_eq_cycleCoeff, cycleCoeff_of_coheight_ne_one D hx]

/-- The cycle of a Cartier divisor is a Weil divisor in Mathlib's sense: it is supported in
codimension one. -/
theorem isWeilDivisor_toAlgebraicCycle (D : CartierDivisor X) :
    D.toAlgebraicCycle.IsWeilDivisor :=
  AlgebraicCycle.isWeilDivisor_iff.mpr fun _ hx ↦
    by_contra fun h ↦ hx (D.toAlgebraicCycle_apply_of_coheight_ne_one h)

/-- The cycle of the principal Cartier divisor of a nonzero rational function `f` is the principal
cycle `div f`. -/
@[simp]
theorem toAlgebraicCycle_principalCartierDivisor (f : X.functionFieldˣ) :
    (principalCartierDivisor X f).toAlgebraicCycle = AlgebraicCycle.div f := by
  ext x
  rw [toAlgebraicCycle_apply_eq_ord (isLocalEquationAt_principalCartierDivisor x f),
    AlgebraicCycle.div_apply]

end LocallyNoetherian

/-- On a Noetherian integral scheme, the cycle of a Cartier divisor is the cycle of its Weil
divisor. -/
@[simp]
theorem toAlgebraicCycle_toWeilDivisor [IsNoetherian X] (D : CartierDivisor X) :
    SchemeWeilDivisor.toAlgebraicCycle D.toWeilDivisor = D.toAlgebraicCycle := by
  ext x
  by_cases hx : coheight x = 1
  · rw [SchemeWeilDivisor.toAlgebraicCycle_apply _ ⟨x, hx⟩, D.toAlgebraicCycle_apply ⟨x, hx⟩,
      ← WeilDivisor.coeff_eq_apply, coeff_toWeilDivisor]
  · rw [SchemeWeilDivisor.toAlgebraicCycle_apply_of_coheight_ne_one _ _ hx,
      D.toAlgebraicCycle_apply_of_coheight_ne_one hx]

end TauCeti.AlgebraicGeometry.Scheme.CartierDivisor
