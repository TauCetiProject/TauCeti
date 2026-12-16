/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Divisor.AffineModel
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Basic

/-!
# Riemann–Roch spaces as intersections of chart ideals

An *affine model* of an algebraic function field `F / k` is a Dedekind `k`-subalgebra `R` of `F`
with fraction field `F`; its finite chart is the set of places at which every element of `R` is
regular, and these places are the height one primes of `R`
(`TauCeti.Place.heightOneSpectrumEquiv`). A divisor `D` of `F / k` then has a *chart ideal* on
`R`: the invertible fractional ideal of `R` whose multiplicity at the height one prime of a place
`P` of the chart is the coefficient `D P`.

This file proves that the Riemann–Roch space is cut out by chart ideals. If two affine models
`R₁` and `R₂` have charts covering all places, then

`L(D) = (D_{R₁})⁻¹ ∩ (D_{R₂})⁻¹`

as `k`-subspaces of `F` (`TauCeti.riemannRochSpace_eq_inf_chartIdeal`). This is because a nonzero
function lies in `(D_R)⁻¹` exactly when its order at every place `P` of the chart of `R` is at least
`-D P` (`TauCeti.Divisor.mem_chartIdeal_inv_iff`). The membership condition is the multiplicative
one of `TauCeti.riemannRochSpace`, so `0` belongs to every side without a separate clause.

When the two charts are complementary, the pair of chart ideals is a group isomorphism from
divisors onto pairs of invertible fractional ideals (`TauCeti.Divisor.chartIdealProdEquiv`).
Principal divisors go to principal ideals (`TauCeti.Divisor.chartIdeal_principal`), and the zero
and pole divisors of a function regular on a chart, or with inverse regular on it, are computed
on that chart.

The standard pair of charts attached to a function `x` are the integral closure `R_x` of `k[x]`,
the holomorphy ring of the places where `x` is regular
(`TauCeti.restrictScalars_integralClosure_adjoin_eq_holomorphyRing`), and the semilocal holomorphy
ring of the poles of `x`. The latter is, mathematically, the integral closure in `F` of the local
ring of `k[1/x]` at `1/x`, since the places at which that local ring is regular are the poles of
`x` (compare `TauCeti.restrictScalars_integralClosure_eq_holomorphyRing`). For these charts the pole
shifts read `D + r (x)_∞ ↦ (D_fin, x^(-r) D_∞)` and `D + r (x)₀ ↦ (x^r D_fin, D_∞)`
(`TauCeti.Divisor.twoChartIdealEquiv_add_zsmul_poles` and
`TauCeti.Divisor.twoChartIdealEquiv_add_zsmul_zeros`). This two-chart description of `L(D)` is the
starting point for computing Riemann–Roch spaces with bases of the two lattices over `k[x]` and
over the local ring at infinity.

## Main definitions

* `TauCeti.Divisor.chartIdeal`: the chart ideal of a divisor on an affine model.
* `TauCeti.Divisor.chartIdealProdEquiv`: the pair of chart ideals on two complementary affine
  models, as an additive equivalence.
* `TauCeti.Divisor.twoChartIdealEquiv`: that equivalence for the charts of `x`, where `x` is regular
  and where `x` has a pole.

## Main results

* `TauCeti.Divisor.mem_chartIdeal_inv_iff`: membership in the inverse of a chart ideal is the
  Riemann–Roch condition at the places of the chart.
* `TauCeti.riemannRochSpace_eq_inf_chartIdeal`: `L(D)` is the intersection of the inverse chart
  ideals on two affine models whose charts cover the places.
* `TauCeti.riemannRochSpace_eq_inf_twoChartIdeal`: the same for the two charts of `x`.
* `TauCeti.Divisor.chartIdeal_principal`: principal divisors give principal ideals.

## References

* F. Hess, *Computing Riemann–Roch spaces in algebraic function fields and related topics*,
  J. Symbolic Comput. 33 (2002), Proposition 9 and Remark 10.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Section III.2.
-/

public section

open IsDedekindDomain
open scoped nonZeroDivisors

namespace TauCeti

open AlgebraicGeometry AlgebraicGeometry.WeilDivisor

universe u v w w'

variable {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F]
  {R : Type w} [CommRing R] [IsDedekindDomain R] [Algebra k R] [Algebra R F]
  [IsScalarTower k R F] [IsFractionRing R F]
  {R₁ : Type w} {R₂ : Type w'} [CommRing R₁] [IsDedekindDomain R₁] [Algebra k R₁]
  [Algebra R₁ F] [IsScalarTower k R₁ F] [IsFractionRing R₁ F] [CommRing R₂] [IsDedekindDomain R₂]
  [Algebra k R₂] [Algebra R₂ F] [IsScalarTower k R₂ F] [IsFractionRing R₂ F]

namespace Divisor

/-! ### The chart ideal of a divisor -/

variable (R) in
/-- **The chart ideal of a divisor** on an affine model `R` of `F / k`: the invertible fractional
ideal of `R` whose multiplicity at a height one prime `𝔭` is the coefficient of the divisor at the
place of `𝔭`. The coefficients at the places infinite on `R` do not contribute. -/
noncomputable def chartIdeal : Divisor k F →+ Additive (FractionalIdeal R⁰ F)ˣ :=
  (fractionalIdealDivisorAddEquiv R F).symm.toAddMonoidHom.comp (restrict R)

/-- The divisor on `R` of the chart ideal of `D` is the restriction of `D` to the chart. -/
@[simp]
theorem fractionalIdealDivisor_chartIdeal (D : Divisor k F) :
    fractionalIdealDivisor R F (chartIdeal R D) = restrict R D := by
  rw [← fractionalIdealDivisorAddEquiv_apply, chartIdeal, AddMonoidHom.comp_apply,
    AddEquiv.coe_toAddMonoidHom, AddEquiv.apply_symm_apply]

/-- The multiplicity of the chart ideal of `D` at a height one prime `𝔭` is the coefficient of
`D` at the place of `𝔭`. -/
@[simp]
theorem count_chartIdeal (D : Divisor k F) (𝔭 : HeightOneSpectrum R) :
    FractionalIdeal.count F 𝔭
        ((Additive.toMul (chartIdeal R D) : (FractionalIdeal R⁰ F)ˣ) : FractionalIdeal R⁰ F) =
      D.coeff (Place.ofPrime k F 𝔭) := by
  rw [← coeff_fractionalIdealDivisor, fractionalIdealDivisor_chartIdeal, coeff_restrict]

/-- The chart ideal of `D` is trivial exactly when `D` vanishes at every place of the chart. -/
theorem chartIdeal_eq_zero_iff {D : Divisor k F} :
    chartIdeal R D = 0 ↔
      ∀ P : Place k F, (∀ r : R, algebraMap R F r ∈ P.integers) → D.coeff P = 0 := by
  rw [chartIdeal, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    AddEquivClass.map_eq_zero_iff]
  refine ⟨fun h P hP ↦ ?_, fun h ↦ WeilDivisor.ext fun 𝔭 ↦ ?_⟩
  · obtain ⟨𝔭, rfl⟩ := (Place.exists_eq_ofPrime_iff k F P).mpr hP
    rw [← coeff_restrict, h, coeff_zero]
  · rw [coeff_restrict, coeff_zero]
    exact h _ (Place.algebraMap_mem_integers_ofPrime k F 𝔭)

/-- A divisor of the model `R`, pushed forward to `F / k` along `TauCeti.Place.ofPrime`, has as
chart ideal the invertible fractional ideal of that divisor. -/
@[simp]
theorem chartIdeal_pushforward (E : WeilDivisor (HeightOneSpectrum R)) :
    chartIdeal R (pushforward (Place.ofPrime k F) E) =
      (fractionalIdealDivisorAddEquiv R F).symm E := by
  rw [chartIdeal, AddMonoidHom.comp_apply, restrict_pushforward, AddEquiv.coe_toAddMonoidHom]

/-- The chart ideal of the pushforward of the divisor of `I` is `I`. -/
theorem chartIdeal_pushforward_fractionalIdealDivisor (I : Additive (FractionalIdeal R⁰ F)ˣ) :
    chartIdeal R (pushforward (Place.ofPrime k F) (fractionalIdealDivisor R F I)) = I := by
  rw [chartIdeal_pushforward, ← fractionalIdealDivisorAddEquiv_apply, AddEquiv.symm_apply_apply]

/-- Every invertible fractional ideal of `R` is the chart ideal of a divisor, which may be chosen
supported on the chart. -/
theorem chartIdeal_surjective : Function.Surjective (chartIdeal (k := k) (F := F) R) :=
  fun I ↦ ⟨_, chartIdeal_pushforward_fractionalIdealDivisor I⟩

/-- **Membership in the inverse of a chart ideal** is the Riemann–Roch condition `v_P f ≤ exp (D P)`
at the places `P` of the chart. In additive form, a nonzero `f` lies in `(D_R)⁻¹` exactly when
`ord_P f ≥ -D P` at every place of the chart. -/
@[simp]
theorem mem_chartIdeal_inv_iff {D : Divisor k F} {f : F} :
    f ∈ ((Additive.toMul (chartIdeal R D) : (FractionalIdeal R⁰ F)ˣ) : FractionalIdeal R⁰ F)⁻¹ ↔
      ∀ P : Place k F, (∀ r : R, algebraMap R F r ∈ P.integers) →
        P.valuation f ≤ WithZero.exp (D.coeff P) := by
  rw [FractionalIdeal.mem_iff_forall_valuation_le_exp_neg_count (inv_ne_zero (Units.ne_zero _))]
  simp_rw [FractionalIdeal.count_inv, count_chartIdeal, neg_neg]
  refine ⟨fun h P hP ↦ ?_, fun h 𝔭 ↦ ?_⟩
  · obtain ⟨𝔭, rfl⟩ := (Place.exists_eq_ofPrime_iff k F P).mpr hP
    rw [Place.valuation_ofPrime]
    exact h 𝔭
  · simpa only [Place.valuation_ofPrime] using
      h _ (Place.algebraMap_mem_integers_ofPrime k F 𝔭)

/-! ### Principal, zero and pole divisors -/

/-- **Principal divisors give principal ideals**: the chart ideal of `div z` on every affine model
is the principal fractional ideal generated by `z`. -/
@[simp]
theorem chartIdeal_principal (hF : IsFunctionField k F) (z : Fˣ) :
    chartIdeal R (principal hF z) = Additive.ofMul (toPrincipalIdeal R F z) := by
  rw [chartIdeal, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, restrict_principal,
    AddEquiv.symm_apply_eq, fractionalIdealDivisorAddEquiv_toPrincipalIdeal]

/-- A function regular at every place of the chart has trivial pole divisor there. -/
theorem chartIdeal_poles_of_forall_mem_integers (hF : IsFunctionField k F) {z : Fˣ}
    (hz : ∀ P : Place k F, (∀ r : R, algebraMap R F r ∈ P.integers) → (z : F) ∈ P.integers) :
    chartIdeal R (poles hF z) = 0 :=
  chartIdeal_eq_zero_iff.mpr fun P hP ↦ (coeff_poles_eq_zero_iff hF z P).mpr (hz P hP)

/-- On a chart where `z` is regular, the zero divisor of `z` gives the principal ideal `(z)`. -/
theorem chartIdeal_zeros_of_forall_mem_integers (hF : IsFunctionField k F) {z : Fˣ}
    (hz : ∀ P : Place k F, (∀ r : R, algebraMap R F r ∈ P.integers) → (z : F) ∈ P.integers) :
    chartIdeal R (zeros hF z) = Additive.ofMul (toPrincipalIdeal R F z) := by
  rw [← chartIdeal_principal hF, ← zeros_sub_poles, map_sub,
    chartIdeal_poles_of_forall_mem_integers hF hz, sub_zero]

/-- A function whose inverse is regular at every place of the chart has trivial zero divisor
there. -/
theorem chartIdeal_zeros_of_forall_inv_mem_integers (hF : IsFunctionField k F) {z : Fˣ}
    (hz : ∀ P : Place k F, (∀ r : R, algebraMap R F r ∈ P.integers) → (z : F)⁻¹ ∈ P.integers) :
    chartIdeal R (zeros hF z) = 0 := by
  have h := chartIdeal_poles_of_forall_mem_integers (R := R) hF (z := z⁻¹)
    (by simpa only [Units.val_inv_eq_inv_val] using hz)
  rwa [poles_eq_zeros_inv, inv_inv] at h

/-- On a chart where `z⁻¹` is regular, the pole divisor of `z` gives the principal ideal
`(z⁻¹)`. -/
theorem chartIdeal_poles_of_forall_inv_mem_integers (hF : IsFunctionField k F) {z : Fˣ}
    (hz : ∀ P : Place k F, (∀ r : R, algebraMap R F r ∈ P.integers) → (z : F)⁻¹ ∈ P.integers) :
    chartIdeal R (poles hF z) = Additive.ofMul (toPrincipalIdeal R F z⁻¹) := by
  rw [poles_eq_zeros_inv]
  exact chartIdeal_zeros_of_forall_mem_integers hF
    (by simpa only [Units.val_inv_eq_inv_val] using hz)

/-! ### Two charts -/

/-- A divisor pushed forward from the model `R₂` has trivial chart ideal on an affine model `R₁`
whose chart is disjoint from that of `R₂`. -/
private theorem chartIdeal_pushforward_of_disjoint
    (hdisj : ∀ P : Place k F, (∀ r : R₁, algebraMap R₁ F r ∈ P.integers) →
      ¬ ∀ r : R₂, algebraMap R₂ F r ∈ P.integers)
    (E : WeilDivisor (HeightOneSpectrum R₂)) :
    chartIdeal R₁ (pushforward (Place.ofPrime k F) E) = 0 := by
  refine chartIdeal_eq_zero_iff.mpr fun P hP ↦ ?_
  rw [coeff_eq_apply, pushforward_apply]
  refine Finsupp.mapDomain_of_notMem_range _ _ fun ⟨𝔭, h⟩ ↦ hdisj P hP ?_
  rw [← h]
  exact Place.algebraMap_mem_integers_ofPrime k F 𝔭

variable (R₁ R₂) in
/-- **Divisors are pairs of invertible fractional ideals on two complementary charts**: if every
place is finite on exactly one of the affine models `R₁` and `R₂`, then sending a divisor to its
pair of chart ideals is an additive equivalence. -/
noncomputable def chartIdealProdEquiv
    (hcompl : ∀ P : Place k F, (∀ r : R₁, algebraMap R₁ F r ∈ P.integers) ↔
      ¬ ∀ r : R₂, algebraMap R₂ F r ∈ P.integers) :
    Divisor k F ≃+ Additive (FractionalIdeal R₁⁰ F)ˣ × Additive (FractionalIdeal R₂⁰ F)ˣ :=
  AddEquiv.ofBijective ((chartIdeal R₁).prod (chartIdeal R₂)) ⟨
    (injective_iff_map_eq_zero _).mpr fun D hD ↦ WeilDivisor.ext fun P ↦ by
      rw [AddMonoidHom.prod_apply, Prod.mk_eq_zero] at hD
      rw [coeff_zero]
      by_cases hP : ∀ r : R₁, algebraMap R₁ F r ∈ P.integers
      · exact chartIdeal_eq_zero_iff.mp hD.1 P hP
      · exact chartIdeal_eq_zero_iff.mp hD.2 P (not_not.mp ((hcompl P).not.mp hP)),
    fun I ↦ ⟨pushforward (Place.ofPrime k F) (fractionalIdealDivisor R₁ F I.1) +
        pushforward (Place.ofPrime k F) (fractionalIdealDivisor R₂ F I.2), by
      rw [AddMonoidHom.prod_apply, map_add, map_add,
        chartIdeal_pushforward_fractionalIdealDivisor,
        chartIdeal_pushforward_fractionalIdealDivisor,
        chartIdeal_pushforward_of_disjoint fun P h ↦ (hcompl P).mp h,
        chartIdeal_pushforward_of_disjoint fun P h h' ↦ (hcompl P).mp h' h, add_zero, zero_add]⟩⟩

@[simp]
theorem chartIdealProdEquiv_apply
    (hcompl : ∀ P : Place k F, (∀ r : R₁, algebraMap R₁ F r ∈ P.integers) ↔
      ¬ ∀ r : R₂, algebraMap R₂ F r ∈ P.integers) (D : Divisor k F) :
    chartIdealProdEquiv R₁ R₂ hcompl D = (chartIdeal R₁ D, chartIdeal R₂ D) :=
  (rfl)

end Divisor

open Divisor

/-- **The Riemann–Roch space is an intersection of chart ideals** (Hess, Proposition 9): if every
place is finite on one of the affine models `R₁` and `R₂`, then
`L(D) = (D_{R₁})⁻¹ ∩ (D_{R₂})⁻¹` as `k`-subspaces of `F`. -/
theorem riemannRochSpace_eq_inf_chartIdeal
    (hcover : ∀ P : Place k F, (∀ r : R₁, algebraMap R₁ F r ∈ P.integers) ∨
      ∀ r : R₂, algebraMap R₂ F r ∈ P.integers) (D : Divisor k F) :
    riemannRochSpace D =
      ((((Additive.toMul (chartIdeal R₁ D) : (FractionalIdeal R₁⁰ F)ˣ) :
          FractionalIdeal R₁⁰ F)⁻¹ : FractionalIdeal R₁⁰ F) :
            Submodule R₁ F).restrictScalars k ⊓
        ((((Additive.toMul (chartIdeal R₂ D) : (FractionalIdeal R₂⁰ F)ˣ) :
          FractionalIdeal R₂⁰ F)⁻¹ : FractionalIdeal R₂⁰ F) :
            Submodule R₂ F).restrictScalars k := by
  ext f
  simp only [Submodule.mem_inf, Submodule.restrictScalars_mem, FractionalIdeal.mem_coeToSubmodule,
    mem_chartIdeal_inv_iff, mem_riemannRochSpace_iff]
  exact ⟨fun h ↦ ⟨fun P _ ↦ h P, fun P _ ↦ h P⟩,
    fun h P ↦ (hcover P).elim (h.1 P) (h.2 P)⟩

/-! ### The two charts of a function -/

variable (hF : IsFunctionField k F) (x : Fˣ)

include hF in
/-- The chart of the functions regular where `x` is and the chart of the functions regular at the
poles of `x` are complementary. -/
private theorem forall_mem_integers_holomorphyRing_iff_not_forall :
    ∀ P : Place k F,
      (∀ r : holomorphyRing {P : Place k F | (x : F) ∈ P.integers},
          algebraMap _ F r ∈ P.integers) ↔
        ¬ ∀ r : holomorphyRing {P : Place k F | (x : F) ∈ P.integers}ᶜ,
          algebraMap _ F r ∈ P.integers := fun P ↦ by
  rw [forall_algebraMap_mem_integers_holomorphyRing_iff hF,
    forall_algebraMap_mem_integers_holomorphyRing_iff hF, Set.mem_compl_iff, not_not]

variable [IsDedekindDomain (holomorphyRing {P : Place k F | (x : F) ∈ P.integers})]
  [IsFractionRing (holomorphyRing {P : Place k F | (x : F) ∈ P.integers}) F]
  [IsDedekindDomain (holomorphyRing {P : Place k F | (x : F) ∈ P.integers}ᶜ)]
  [IsFractionRing (holomorphyRing {P : Place k F | (x : F) ∈ P.integers}ᶜ) F]

include hF in
/-- **The two chart ideals of a divisor along `x`**: the chart ideals on the functions regular
wherever `x` is (the integral closure `R_x` of `k[x]`) and on the functions regular at the poles of
`x`. The instance arguments are supplied, for `x` transcendental over `k`, by
`TauCeti.isDedekindDomain_holomorphyRing_setOf_mem`,
`TauCeti.isFractionRing_holomorphyRing_setOf_mem`,
`TauCeti.isDedekindDomain_holomorphyRing_of_finite` and
`TauCeti.isFractionRing_holomorphyRing_compl_setOf_mem`. -/
noncomputable def Divisor.twoChartIdealEquiv :
    Divisor k F ≃+
      Additive (FractionalIdeal (holomorphyRing {P : Place k F | (x : F) ∈ P.integers})⁰ F)ˣ ×
        Additive (FractionalIdeal (holomorphyRing {P : Place k F | (x : F) ∈ P.integers}ᶜ)⁰ F)ˣ :=
  chartIdealProdEquiv _ _ (forall_mem_integers_holomorphyRing_iff_not_forall hF x)

@[simp]
theorem Divisor.twoChartIdealEquiv_apply (D : Divisor k F) :
    twoChartIdealEquiv hF x D = (chartIdeal _ D, chartIdeal _ D) :=
  (rfl)

/-- On the two charts of `x`, a principal divisor `div z` gives the principal ideals `(z)`. -/
theorem Divisor.twoChartIdealEquiv_principal (z : Fˣ) :
    twoChartIdealEquiv hF x (principal hF z) =
      (Additive.ofMul (toPrincipalIdeal _ F z), Additive.ofMul (toPrincipalIdeal _ F z)) := by
  rw [twoChartIdealEquiv_apply, chartIdeal_principal, chartIdeal_principal]

/-- **Shifting by the pole divisor of `x`** changes only the chart at the poles of `x`:
`D + r (x)_∞` has chart ideals `(D_fin, x^(-r) D_∞)`. -/
theorem Divisor.twoChartIdealEquiv_add_zsmul_poles (D : Divisor k F) (r : ℤ) :
    twoChartIdealEquiv hF x (D + r • poles hF x) =
      twoChartIdealEquiv hF x D + (0, Additive.ofMul (toPrincipalIdeal _ F (x ^ (-r)))) := by
  rw [twoChartIdealEquiv_apply, twoChartIdealEquiv_apply, map_add, map_add, map_zsmul, map_zsmul,
    chartIdeal_poles_of_forall_mem_integers hF fun P hP ↦
      (forall_algebraMap_mem_integers_holomorphyRing_iff hF).mp hP,
    chartIdeal_poles_of_forall_inv_mem_integers hF fun P hP ↦ ?_, smul_zero, Prod.mk_add_mk,
    add_zero, ← ofMul_zpow, ← map_zpow, zpow_neg, inv_zpow]
  exact (P.integers.mem_or_inv_mem _).resolve_left
    ((forall_algebraMap_mem_integers_holomorphyRing_iff hF).mp hP)

/-- **Shifting by the zero divisor of `x`** changes only the chart where `x` is regular:
`D + r (x)₀` has chart ideals `(x^r D_fin, D_∞)`. -/
theorem Divisor.twoChartIdealEquiv_add_zsmul_zeros (D : Divisor k F) (r : ℤ) :
    twoChartIdealEquiv hF x (D + r • zeros hF x) =
      twoChartIdealEquiv hF x D + (Additive.ofMul (toPrincipalIdeal _ F (x ^ r)), 0) := by
  rw [twoChartIdealEquiv_apply, twoChartIdealEquiv_apply, map_add, map_add, map_zsmul, map_zsmul,
    chartIdeal_zeros_of_forall_mem_integers hF fun P hP ↦
      (forall_algebraMap_mem_integers_holomorphyRing_iff hF).mp hP,
    chartIdeal_zeros_of_forall_inv_mem_integers hF fun P hP ↦ ?_, smul_zero, Prod.mk_add_mk,
    add_zero, ← ofMul_zpow, ← map_zpow]
  exact (P.integers.mem_or_inv_mem _).resolve_left
    ((forall_algebraMap_mem_integers_holomorphyRing_iff hF).mp hP)

/-- **The two-chart description of `L(D)`** (Hess, Proposition 9): `L(D) = (D_fin)⁻¹ ∩ (D_∞)⁻¹`,
where `D_fin` and `D_∞` are the chart ideals of `D` on the functions regular wherever `x` is and on
the functions regular at the poles of `x`. -/
theorem riemannRochSpace_eq_inf_twoChartIdeal (D : Divisor k F) :
    riemannRochSpace D =
      ((((Additive.toMul (twoChartIdealEquiv hF x D).1 :
          (FractionalIdeal (holomorphyRing {P : Place k F | (x : F) ∈ P.integers})⁰ F)ˣ) :
          FractionalIdeal (holomorphyRing {P : Place k F | (x : F) ∈ P.integers})⁰ F)⁻¹ :
          FractionalIdeal (holomorphyRing {P : Place k F | (x : F) ∈ P.integers})⁰ F) :
          Submodule (holomorphyRing {P : Place k F | (x : F) ∈ P.integers}) F).restrictScalars k ⊓
        ((((Additive.toMul (twoChartIdealEquiv hF x D).2 :
          (FractionalIdeal (holomorphyRing {P : Place k F | (x : F) ∈ P.integers}ᶜ)⁰ F)ˣ) :
          FractionalIdeal (holomorphyRing {P : Place k F | (x : F) ∈ P.integers}ᶜ)⁰ F)⁻¹ :
          FractionalIdeal (holomorphyRing {P : Place k F | (x : F) ∈ P.integers}ᶜ)⁰ F) :
          Submodule (holomorphyRing {P : Place k F | (x : F) ∈ P.integers}ᶜ) F).restrictScalars k :=
  riemannRochSpace_eq_inf_chartIdeal (fun P ↦ by
    rw [forall_algebraMap_mem_integers_holomorphyRing_iff hF,
      forall_algebraMap_mem_integers_holomorphyRing_iff hF]
    exact em _) D

end TauCeti
