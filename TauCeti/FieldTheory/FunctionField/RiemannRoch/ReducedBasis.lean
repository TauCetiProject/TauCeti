/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Divisor.ChartIdeal
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Genus
public import TauCeti.FieldTheory.RatFunc.ReducedBasis
import TauCeti.FieldTheory.FunctionField.AffineModel.IntegralClosure
import TauCeti.FieldTheory.FunctionField.Place.Extension.Basic
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Japanese
import TauCeti.FieldTheory.RatFunc.Transcendental
import TauCeti.LinearAlgebra.Basis.Basic
import TauCeti.RingTheory.Algebraic.Basic
import TauCeti.RingTheory.IntegralClosure.MvPolynomial

/-!
# Reduced bases of Riemann–Roch spaces

Let `F / k` be an algebraic function field with a `k(x)`-algebra structure, so that
`x ∈ F`, the image of the variable, is transcendental over `k`. A divisor `D` of `F` has two
lattices in `F`:

* the `k[x]`-lattice `TauCeti.Divisor.finiteLattice`, of the functions `f` with
  `ord_P f ≥ -D P` at every place `P` where `x` is regular;
* the lattice at infinity `TauCeti.Divisor.inftyLattice`, a module over the valuation ring
  `𝒪_∞` of the place at infinity of `k(x)`, of the functions `f` with `ord_P f ≥ -D P` at every
  pole `P` of `x`.

They are the inverse chart ideals `(D_fin)⁻¹` and `(D_∞)⁻¹` of `D` on the two charts of `x`
(`TauCeti.Divisor.mem_finiteLattice_iff_mem_chartIdeal_inv`,
`TauCeti.Divisor.mem_inftyLattice_iff_mem_chartIdeal_inv`). Both are finitely generated, with no
separability hypothesis on `F / k(x)`: the integral closures of `k[x]` and of `𝒪_∞` in `F` are
finite because these rings are Japanese. Both span `F` over `k(x)`, and
`L(D + r (x)_∞)` consists of the `f` in the `k[x]`-lattice with `x ^ (-r) • f` in the lattice at
infinity (`TauCeti.Divisor.mem_riemannRochSpace_add_zsmul_poles_iff`).

So the lattice theorem `TauCeti.exists_reducedBasis` applies: there are a basis `v₁, …, vₙ` of
the `k[x]`-lattice, `n = [F : k(x)]`, and integers `d₁ ≥ ⋯ ≥ dₙ`, the `k[x]`-invariants of `D`,
such that `x ^ dᵢ • vᵢ` is a basis of the lattice at infinity
(`TauCeti.Divisor.exists_reducedBasis`; the invariants are unique by
`TauCeti.ReducedBasis.exponent_eq_of_antitone`). For every `r ∈ ℤ`
the functions `x ^ j * vᵢ` with `0 ≤ j ≤ dᵢ + r` form a `k`-basis of `L(D + r (x)_∞)`
(`TauCeti.ReducedBasis.riemannRochBasis`). Hence `ℓ(D) = ∑ max (0, dᵢ + 1)`, and over an exact
constant field Riemann–Roch gives `∑ dᵢ = deg D + 1 - g - n`.

## Main definitions

* `TauCeti.Divisor.finiteLattice` and `TauCeti.Divisor.inftyLattice`: the two lattices of a
  divisor.
* `TauCeti.ReducedBasis.riemannRochBasis`: the `k`-basis `x ^ j * vᵢ`, `0 ≤ j ≤ dᵢ + r`, of
  `L(D + r (x)_∞)` given by a reduced basis.

## Main results

* `TauCeti.isIntegral_integers_infty_iff`: the integral closure of `𝒪_∞` in `F` consists of the
  functions regular at the poles of `x`.
* `TauCeti.Divisor.exists_reducedBasis`: reduced bases of the two lattices of a divisor exist,
  with `[F : k(x)]` elements and decreasing exponents.
* `TauCeti.ReducedBasis.dim_add_zsmul_poles` and `TauCeti.ReducedBasis.dim_eq_sum`:
  `ℓ(D + r (x)_∞) = ∑ max (0, dᵢ + r + 1)` and `ℓ(D) = ∑ max (0, dᵢ + 1)`.
* `TauCeti.ReducedBasis.sum_exponent`: `∑ dᵢ = deg D + 1 - g - [F : k(x)]` over an exact constant
  field.

## References

* F. Hess, *Computing Riemann–Roch spaces in algebraic function fields and related topics*,
  J. Symbolic Comput. 33 (2002), 425–445: Proposition 9, Theorem 7 and Corollary 11.
-/

public section

open Polynomial
open scoped nonZeroDivisors

namespace TauCeti

open AlgebraicGeometry

variable {k : Type*} [Field k]

variable {F : Type*} [Field F]

/-- A submodule `N` of `F` over a Noetherian ring `A` whose integral closure in `F` is finite is
finitely generated as soon as one nonzero `a` multiplies all of `N` into that closure. -/
private theorem finite_of_forall_isIntegral_mul {A : Type*} [CommRing A] [IsNoetherianRing A]
    [Algebra A F] [Module.Finite A (integralClosure A F)] (N : Submodule A F) {a : F} (ha : a ≠ 0)
    (h : ∀ f ∈ N, IsIntegral A (a * f)) : Module.Finite A N :=
  let φ : N →ₗ[A] integralClosure A F :=
    { toFun f := ⟨a * f, h f f.property⟩
      map_add' f g := Subtype.ext (mul_add a f g)
      map_smul' c f := Subtype.ext (by simp [Algebra.smul_def, mul_left_comm]) }
  .of_injective φ fun f g hfg ↦ Subtype.ext (mul_left_cancel₀ ha (congrArg Subtype.val hfg))

/-- A submodule `N` of `F` over a domain `A` with fraction field `K` spans `F` over `K` as soon as
one nonzero `b` multiplies every element of `F` integral over `A` into `N`. -/
private theorem span_eq_top_of_forall_isIntegral {A K : Type*} [CommRing A] [Field K]
    [Algebra A K] [IsFractionRing A K] [Algebra K F] [Algebra A F] [IsScalarTower A K F]
    [Algebra.IsAlgebraic K F] (N : Submodule A F) {b : F} (hb : b ≠ 0)
    (h : ∀ g : F, IsIntegral A g → b * g ∈ N) : Submodule.span K (N : Set F) = ⊤ := by
  have : IsDomain A := (IsFractionRing.injective A K).isDomain
  refine eq_top_iff.mpr fun f _ ↦ ?_
  -- `c • (f / b)` is integral over `A` for some nonzero `c`, so `c • f` lies in `N`
  obtain ⟨c, hc0, hc⟩ := ((IsFractionRing.isAlgebraic_iff A K F).mpr
    (Algebra.IsAlgebraic.isAlgebraic (f / b))).exists_integral_multiple
  have hmem : c • f ∈ N := by
    simpa only [mul_smul_comm, mul_div_cancel₀ f hb] using h _ hc
  have hc' : algebraMap A K c ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr hc0
  rw [← inv_smul_smul₀ hc' f, algebraMap_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span hmem)

variable [Algebra k F]

/-- Valuations multiply: bounds `exp c` on `a` and `exp d` on `f` give the bound `exp (c + d)` on
`a * f`. -/
private theorem valuation_mul_le_exp_add {P : Place k F} {a f : F} {c d : ℤ}
    (ha : P.valuation a ≤ WithZero.exp c) (hf : P.valuation f ≤ WithZero.exp d) :
    P.valuation (a * f) ≤ WithZero.exp (c + d) := by
  rw [map_mul, WithZero.exp_add]
  exact mul_le_mul' ha hf

variable [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]

/-- A place at which `x` has a pole restricts to the place at infinity of `k(x)`, so every rational
function regular at infinity is regular there. -/
theorem algebraMap_mem_integers_of_X_notMem (hF : IsFunctionField k F) {P : Place k F}
    (hP : algebraMap (RatFunc k) F RatFunc.X ∉ P.integers) (c : (Place.infty k).integers) :
    algebraMap (RatFunc k) F c ∈ P.integers := by
  have : FiniteDimensional (RatFunc k) F := isFunctionField_iff_functionField.mp hF
  have hQ : P.restrict k (RatFunc k) = Place.infty k := by
    refine Place.X_notMem_integers_iff_eq_infty.mp ?_
    rw [← Place.integers_comap_restrict]
    exact hP
  have hc : (c : RatFunc k) ∈ (P.restrict k (RatFunc k)).integers := by
    rw [hQ]
    exact c.property
  rwa [← Place.integers_comap_restrict] at hc

/-- **The integral closure of `𝒪_∞` in `F`** consists of the functions regular at every pole of
`x`: it is the semilocal ring of the poles of `x`. -/
theorem isIntegral_integers_infty_iff (hF : IsFunctionField k F) {g : F} :
    IsIntegral (Place.infty k).integers g ↔
      ∀ P : Place k F, algebraMap (RatFunc k) F RatFunc.X ∉ P.integers → g ∈ P.integers := by
  refine ⟨fun h P hP ↦ P.mem_integers_of_isIntegral (fun c ↦ ?_) h, fun hg ↦ ?_⟩
  · rw [IsScalarTower.algebraMap_apply (Place.infty k).integers (RatFunc k) F,
      ValuationSubring.algebraMap_apply]
    exact algebraMap_mem_integers_of_X_notMem hF hP c
  -- `g` lies in the holomorphy ring of the places where the image of `𝒪_∞` is regular, which are
  -- poles of `x`, so `g` is integral over that image (Stichtenoth, Theorem 3.2.6)
  have : FiniteDimensional (RatFunc k) F := isFunctionField_iff_functionField.mp hF
  have : IsScalarTower k (Place.infty k).integers F := .of_algebraMap_eq fun c ↦ by
    rw [IsScalarTower.algebraMap_apply k (RatFunc k) F,
      IsScalarTower.algebraMap_apply (Place.infty k).integers (RatFunc k) F,
      ValuationSubring.algebraMap_apply, Place.coe_algebraMap_constants]
  let φ := IsScalarTower.toAlgHom k (Place.infty k).integers F
  have hmem : g ∈ (integralClosure φ.range F).restrictScalars k := by
    rw [restrictScalars_integralClosure_eq_holomorphyRing hF]
    refine mem_holomorphyRing_iff.mpr fun P hP ↦ hg P fun hx ↦ ?_
    have hQ : Place.infty k = P.restrict k (RatFunc k) := Place.eq_of_integers_le fun c hc ↦ by
      rw [← Place.integers_comap_restrict]
      exact hP ⟨⟨c, hc⟩, rfl⟩
    refine Place.X_notMem_integers_iff_eq_infty.mpr hQ.symm ?_
    rw [← Place.integers_comap_restrict]
    exact hx
  let : Algebra (Place.infty k).integers φ.range := φ.rangeRestrict.toRingHom.toAlgebra
  have : IsScalarTower (Place.infty k).integers φ.range F := .of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.IsIntegral (Place.infty k).integers φ.range :=
    .of_surjective (Algebra.ofId _ _) φ.rangeRestrict_surjective
  exact isIntegral_trans g hmem

namespace Divisor

/-- **The lattice at infinity of a divisor** `D`, a module over the valuation ring `𝒪_∞` of the
place at infinity of `k(x)`: the functions `f` with `ord_P f ≥ -D P` at every pole `P` of `x`. It
is the inverse of the chart ideal of `D` on the functions regular at the poles of `x`. -/
noncomputable def inftyLattice (hF : IsFunctionField k F) (D : Divisor k F) :
    Submodule (Place.infty k).integers F where
  carrier := {f | ∀ P : Place k F, algebraMap (RatFunc k) F RatFunc.X ∉ P.integers →
    P.valuation f ≤ WithZero.exp (D.coeff P)}
  zero_mem' P _ := by simp
  add_mem' hf hg P hP := (P.valuation.map_add _ _).trans (max_le (hf P hP) (hg P hP))
  smul_mem' c f hf P hP := by
    rw [Subring.smul_def, Algebra.smul_def, map_mul]
    exact mul_le_of_le_one_of_le
      (P.mem_integers_iff.mp (algebraMap_mem_integers_of_X_notMem hF hP c)) (hf P hP)

/-- Membership in the lattice at infinity is the Riemann–Roch condition at the poles of `x`. -/
theorem mem_inftyLattice_iff {hF : IsFunctionField k F} {D : Divisor k F} {f : F} :
    f ∈ inftyLattice hF D ↔ ∀ P : Place k F, algebraMap (RatFunc k) F RatFunc.X ∉ P.integers →
      P.valuation f ≤ WithZero.exp (D.coeff P) :=
  (Iff.rfl)

/-- The lattice at infinity of a divisor is finitely generated over `𝒪_∞`. -/
theorem finite_inftyLattice (hF : IsFunctionField k F) (D : Divisor k F) :
    Module.Finite (Place.infty k).integers (inftyLattice hF D) := by
  have : FiniteDimensional (RatFunc k) F := isFunctionField_iff_functionField.mp hF
  have : Module.Finite (Place.infty k).integers (integralClosure (Place.infty k).integers F) :=
    Ring.IsJapanese.finite_integralClosure (RatFunc k) F
  set u : Fˣ := (Units.map (algebraMap (RatFunc k) F : RatFunc k →* F)
    (Units.mk0 RatFunc.X RatFunc.X_ne_zero))⁻¹
  have hu : (u : F) = (algebraMap (RatFunc k) F RatFunc.X)⁻¹ := by simp [u]
  -- a nonzero `a` with `ord_P a ≥ D P` at every pole `P` of `x`
  obtain ⟨n, hn⟩ := exists_riemannRochSpace_nsmul_poles_add_sub_ne_bot hF
    (hu ▸ transcendental_algebraMap_X.inv) D 0
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  refine finite_of_forall_isIntegral_mul _ ha0 fun f hf ↦
    (isIntegral_integers_infty_iff hF).mpr fun P hP ↦ ?_
  have hcoeff : (poles hF u).coeff P = 0 := (coeff_poles_eq_zero_iff hF u P).mpr <| by
    rw [hu]
    exact (P.integers.mem_or_inv_mem _).resolve_left hP
  have h₁ := mem_riemannRochSpace_iff.mp ha P
  simp only [WeilDivisor.coeff_sub, WeilDivisor.coeff_add, WeilDivisor.coeff_nsmul, hcoeff,
    WeilDivisor.coeff_zero, mul_zero, zero_add, zero_sub] at h₁
  rw [P.mem_integers_iff, ← WithZero.exp_zero, ← neg_add_cancel (D.coeff P)]
  exact valuation_mul_le_exp_add h₁ (hf P hP)

/-- The lattice at infinity of a divisor spans `F` over `k(x)`. -/
theorem span_inftyLattice (hF : IsFunctionField k F) (D : Divisor k F) :
    Submodule.span (RatFunc k) (inftyLattice hF D : Set F) = ⊤ := by
  have : FiniteDimensional (RatFunc k) F := isFunctionField_iff_functionField.mp hF
  set u : Fˣ := (Units.map (algebraMap (RatFunc k) F : RatFunc k →* F)
    (Units.mk0 RatFunc.X RatFunc.X_ne_zero))⁻¹
  have hu : (u : F) = (algebraMap (RatFunc k) F RatFunc.X)⁻¹ := by simp [u]
  -- a nonzero `b` of the lattice
  obtain ⟨n, hn⟩ := exists_riemannRochSpace_nsmul_poles_add_sub_ne_bot hF
    (hu ▸ transcendental_algebraMap_X.inv) 0 D
  obtain ⟨b, hb, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  refine span_eq_top_of_forall_isIntegral _ hb0 fun g hg P hP ↦ ?_
  have hcoeff : (poles hF u).coeff P = 0 := (coeff_poles_eq_zero_iff hF u P).mpr <| by
    rw [hu]
    exact (P.integers.mem_or_inv_mem _).resolve_left hP
  have h₁ := mem_riemannRochSpace_iff.mp hb P
  simp only [WeilDivisor.coeff_add, WeilDivisor.coeff_nsmul, hcoeff, mul_zero, zero_add,
    sub_zero] at h₁
  have h₂ := P.mem_integers_iff.mp ((isIntegral_integers_infty_iff hF).mp hg P hP)
  rw [← add_zero (D.coeff P)]
  exact valuation_mul_le_exp_add h₁ (by rwa [WithZero.exp_zero])

omit [IsScalarTower k (RatFunc k) F] in
/-- At a pole `P` of `x`, the valuation of `x ^ t • f` is `exp (t c) • v_P f`, where `c` is the
coefficient of `(x)_∞` at `P`. -/
private theorem valuation_X_zpow_smul (hF : IsFunctionField k F) {P : Place k F}
    (hP : algebraMap (RatFunc k) F RatFunc.X ∉ P.integers) (t : ℤ) (f : F) :
    P.valuation ((RatFunc.X : RatFunc k) ^ t • f) =
      WithZero.exp (t * (poles hF (Units.map (algebraMap (RatFunc k) F : RatFunc k →* F)
        (Units.mk0 RatFunc.X RatFunc.X_ne_zero))).coeff P) * P.valuation f := by
  have hx := (valuation_eq_exp_coeff_poles_iff hF (Units.map (algebraMap (RatFunc k) F :
    RatFunc k →* F) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)) P).mpr (by
      simpa using (P.integers.mem_or_inv_mem _).resolve_left hP)
  simp only [Units.coe_map, Units.val_mk0, MonoidHom.coe_ofClass] at hx
  rw [Algebra.smul_def, map_mul, map_zpow₀, map_zpow₀, hx, ← WithZero.exp_zsmul, smul_eq_mul]

end Divisor

variable [Algebra k[X] F] [IsScalarTower k[X] (RatFunc k) F]

/-- The image of a polynomial `p` under `k[X] → F` is `p` evaluated at `x`. -/
private theorem algebraMap_polynomial_eq_aeval (p : k[X]) :
    algebraMap k[X] F p = aeval (algebraMap (RatFunc k) F RatFunc.X) p := by
  rw [IsScalarTower.algebraMap_apply k[X] (RatFunc k) F, aeval_algebraMap_apply,
    RatFunc.aeval_X_left_eq_algebraMap]

/-- A polynomial in `x` is regular wherever `x` is. -/
theorem algebraMap_polynomial_mem_integers {P : Place k F}
    (hP : algebraMap (RatFunc k) F RatFunc.X ∈ P.integers) (p : k[X]) :
    algebraMap k[X] F p ∈ P.integers := by
  rw [algebraMap_polynomial_eq_aeval]
  have : Algebra.adjoin k {algebraMap (RatFunc k) F RatFunc.X} ≤
      holomorphyRing {Q : Place k F | algebraMap (RatFunc k) F RatFunc.X ∈ Q.integers} :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr (mem_holomorphyRing_iff.mpr fun _ hQ ↦ hQ))
  exact coe_holomorphyRing_subset_integers hP (this (aeval_mem_adjoin_singleton k _))

namespace Divisor

/-- **The `k[x]`-lattice of a divisor** `D`: the functions `f` with `ord_P f ≥ -D P` at every place
`P` at which `x` is regular. It is the inverse of the chart ideal of `D` on the integral closure of
`k[x]` in `F`. -/
noncomputable def finiteLattice (D : Divisor k F) : Submodule k[X] F where
  carrier := {f | ∀ P : Place k F, algebraMap (RatFunc k) F RatFunc.X ∈ P.integers →
    P.valuation f ≤ WithZero.exp (D.coeff P)}
  zero_mem' P _ := by simp
  add_mem' hf hg P hP := (P.valuation.map_add _ _).trans (max_le (hf P hP) (hg P hP))
  smul_mem' c f hf P hP := by
    rw [Algebra.smul_def, map_mul]
    exact mul_le_of_le_one_of_le
      (P.mem_integers_iff.mp (algebraMap_polynomial_mem_integers hP c)) (hf P hP)

/-- Membership in the `k[x]`-lattice is the Riemann–Roch condition at the places where `x` is
regular. -/
theorem mem_finiteLattice_iff {D : Divisor k F} {f : F} :
    f ∈ finiteLattice D ↔ ∀ P : Place k F, algebraMap (RatFunc k) F RatFunc.X ∈ P.integers →
      P.valuation f ≤ WithZero.exp (D.coeff P) :=
  (Iff.rfl)

/-- The `k[x]`-lattice of a divisor is finitely generated over `k[x]`. -/
theorem finite_finiteLattice (hF : IsFunctionField k F) (D : Divisor k F) :
    Module.Finite k[X] (finiteLattice D) := by
  have : FiniteDimensional (RatFunc k) F := isFunctionField_iff_functionField.mp hF
  have : Module.Finite k[X] (integralClosure k[X] F) :=
    Ring.IsJapanese.finite_integralClosure (RatFunc k) F
  set u : Fˣ := Units.map (algebraMap (RatFunc k) F : RatFunc k →* F)
    (Units.mk0 RatFunc.X RatFunc.X_ne_zero)
  have hu : (u : F) = algebraMap (RatFunc k) F RatFunc.X := by simp [u]
  -- a nonzero `a` with `ord_P a ≥ D P` at every place `P` where `x` is regular
  obtain ⟨n, hn⟩ := exists_riemannRochSpace_nsmul_poles_add_sub_ne_bot hF
    (hu ▸ transcendental_algebraMap_X) D 0
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  refine finite_of_forall_isIntegral_mul _ ha0 fun f hf ↦ ?_
  have hmem : a * f ∈ holomorphyRing {P : Place k F |
      algebraMap (RatFunc k) F RatFunc.X ∈ P.integers} := mem_holomorphyRing_iff.mpr fun P hP ↦ by
    have hcoeff : (poles hF u).coeff P = 0 := (coeff_poles_eq_zero_iff hF u P).mpr (hu ▸ hP)
    have h₁ := mem_riemannRochSpace_iff.mp ha P
    simp only [WeilDivisor.coeff_sub, WeilDivisor.coeff_add, WeilDivisor.coeff_nsmul, hcoeff,
      WeilDivisor.coeff_zero, mul_zero, zero_add, zero_sub] at h₁
    rw [P.mem_integers_iff, ← WithZero.exp_zero, ← neg_add_cancel (D.coeff P)]
    exact valuation_mul_le_exp_add h₁ (hf P hP)
  refine isIntegral_map_holomorphyRing_setOf_mem hF (holomorphyRing _).val.toRingHom
    (fun c ↦ ?_) ?_ ⟨_, hmem⟩
  · rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Subalgebra.coe_val, Subalgebra.coe_algebraMap,
      ← aeval_C (algebraMap (RatFunc k) F RatFunc.X), ← algebraMap_polynomial_eq_aeval]
    exact isIntegral_algebraMap
  · rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Subalgebra.coe_val,
      ← aeval_X (R := k) (algebraMap (RatFunc k) F RatFunc.X), ← algebraMap_polynomial_eq_aeval]
    exact isIntegral_algebraMap

/-- The `k[x]`-lattice of a divisor spans `F` over `k(x)`. -/
theorem span_finiteLattice (hF : IsFunctionField k F) (D : Divisor k F) :
    Submodule.span (RatFunc k) (finiteLattice D : Set F) = ⊤ := by
  have : FiniteDimensional (RatFunc k) F := isFunctionField_iff_functionField.mp hF
  set u : Fˣ := Units.map (algebraMap (RatFunc k) F : RatFunc k →* F)
    (Units.mk0 RatFunc.X RatFunc.X_ne_zero)
  have hu : (u : F) = algebraMap (RatFunc k) F RatFunc.X := by simp [u]
  -- a nonzero `b` of the lattice
  obtain ⟨n, hn⟩ := exists_riemannRochSpace_nsmul_poles_add_sub_ne_bot hF
    (hu ▸ transcendental_algebraMap_X) 0 D
  obtain ⟨b, hb, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  refine span_eq_top_of_forall_isIntegral _ hb0 fun g hg P hP ↦ ?_
  have hcoeff : (poles hF u).coeff P = 0 := (coeff_poles_eq_zero_iff hF u P).mpr (hu ▸ hP)
  have h₁ := mem_riemannRochSpace_iff.mp hb P
  simp only [WeilDivisor.coeff_add, WeilDivisor.coeff_nsmul, hcoeff, mul_zero, zero_add,
    sub_zero] at h₁
  have h₂ := P.mem_integers_iff.mp
    (P.mem_integers_of_isIntegral (algebraMap_polynomial_mem_integers hP) hg)
  rw [← add_zero (D.coeff P)]
  exact valuation_mul_le_exp_add h₁ (by rwa [WithZero.exp_zero])

/-- **Riemann–Roch spaces from the two lattices.** A function lies in `L(D + r (x)_∞)` exactly
when it lies in the `k[x]`-lattice of `D` and `x ^ (-r) • f` lies in the lattice at infinity
of `D`. -/
theorem mem_riemannRochSpace_add_zsmul_poles_iff (hF : IsFunctionField k F) (D : Divisor k F)
    (r : ℤ) {f : F} :
    f ∈ riemannRochSpace (D + r • poles hF (Units.map (algebraMap (RatFunc k) F : RatFunc k →* F)
      (Units.mk0 RatFunc.X RatFunc.X_ne_zero))) ↔
      f ∈ finiteLattice D ∧ (RatFunc.X : RatFunc k) ^ (-r) • f ∈ inftyLattice hF D := by
  set u : Fˣ := Units.map (algebraMap (RatFunc k) F : RatFunc k →* F)
    (Units.mk0 RatFunc.X RatFunc.X_ne_zero)
  have hu : (u : F) = algebraMap (RatFunc k) F RatFunc.X := by simp [u]
  -- at a pole of `x` the two conditions agree, after scaling by `x ^ (-r)`
  have hpole : ∀ P : Place k F, algebraMap (RatFunc k) F RatFunc.X ∉ P.integers →
      (P.valuation f ≤ WithZero.exp (D.coeff P + r * (poles hF u).coeff P) ↔
        P.valuation ((RatFunc.X : RatFunc k) ^ (-r) • f) ≤ WithZero.exp (D.coeff P)) :=
    fun P hP ↦ by
      rw [valuation_X_zpow_smul hF hP, neg_mul, WithZero.exp_neg,
        inv_mul_le_iff₀ (by simp), ← WithZero.exp_add, add_comm (D.coeff P)]
  -- at a place where `x` is regular, `(x)_∞` vanishes
  have hfin : ∀ P : Place k F, algebraMap (RatFunc k) F RatFunc.X ∈ P.integers →
      (poles hF u).coeff P = 0 := fun P hP ↦ (coeff_poles_eq_zero_iff hF u P).mpr (hu ▸ hP)
  simp only [mem_riemannRochSpace_iff, mem_finiteLattice_iff, mem_inftyLattice_iff,
    WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul]
  refine ⟨fun h ↦ ⟨fun P hP ↦ ?_, fun P hP ↦ (hpole P hP).mp (h P)⟩, fun h P ↦ ?_⟩
  · simpa [hfin P hP] using h P
  · by_cases hP : algebraMap (RatFunc k) F RatFunc.X ∈ P.integers
    · simpa [hfin P hP] using h.1 P hP
    · exact (hpole P hP).mpr (h.2 P hP)

/-! ### The lattices as inverse chart ideals -/

section ChartIdeal

variable (hF : IsFunctionField k F)

omit [Algebra k[X] F] [IsScalarTower k[X] (RatFunc k) F] in
/-- The lattice at infinity of `D` is the inverse `(D_∞)⁻¹` of the chart ideal of `D` on the
functions regular at the poles of `x`. -/
theorem mem_inftyLattice_iff_mem_chartIdeal_inv
    [IsDedekindDomain (holomorphyRing {P : Place k F |
      algebraMap (RatFunc k) F RatFunc.X ∈ P.integers}ᶜ)]
    [IsFractionRing (holomorphyRing {P : Place k F |
      algebraMap (RatFunc k) F RatFunc.X ∈ P.integers}ᶜ) F] (D : Divisor k F) {f : F} :
    f ∈ inftyLattice hF D ↔
      f ∈ ((Additive.toMul (chartIdeal (holomorphyRing {P : Place k F |
        algebraMap (RatFunc k) F RatFunc.X ∈ P.integers}ᶜ) D) :
          (FractionalIdeal (holomorphyRing {P : Place k F |
            algebraMap (RatFunc k) F RatFunc.X ∈ P.integers}ᶜ)⁰ F)ˣ) :
          FractionalIdeal (holomorphyRing {P : Place k F |
            algebraMap (RatFunc k) F RatFunc.X ∈ P.integers}ᶜ)⁰ F)⁻¹ := by
  simp only [mem_chartIdeal_inv_iff, forall_algebraMap_mem_integers_holomorphyRing_iff hF,
    Set.mem_compl_iff, Set.mem_ofPred_eq, mem_inftyLattice_iff]

include hF in
/-- The `k[x]`-lattice of `D` is the inverse `(D_fin)⁻¹` of the chart ideal of `D` on the
integral closure of `k[x]` in `F`, the functions regular wherever `x` is. -/
theorem mem_finiteLattice_iff_mem_chartIdeal_inv
    [IsDedekindDomain (holomorphyRing {P : Place k F |
      algebraMap (RatFunc k) F RatFunc.X ∈ P.integers})]
    [IsFractionRing (holomorphyRing {P : Place k F |
      algebraMap (RatFunc k) F RatFunc.X ∈ P.integers}) F] (D : Divisor k F) {f : F} :
    f ∈ finiteLattice D ↔
      f ∈ ((Additive.toMul (chartIdeal (holomorphyRing {P : Place k F |
        algebraMap (RatFunc k) F RatFunc.X ∈ P.integers}) D) :
          (FractionalIdeal (holomorphyRing {P : Place k F |
            algebraMap (RatFunc k) F RatFunc.X ∈ P.integers})⁰ F)ˣ) :
          FractionalIdeal (holomorphyRing {P : Place k F |
            algebraMap (RatFunc k) F RatFunc.X ∈ P.integers})⁰ F)⁻¹ := by
  simp only [mem_chartIdeal_inv_iff, forall_algebraMap_mem_integers_holomorphyRing_iff hF,
    Set.mem_ofPred_eq, mem_finiteLattice_iff]

end ChartIdeal

end Divisor

/-! ### Reduced bases of a divisor -/

namespace ReducedBasis

variable {hF : IsFunctionField k F} {D : Divisor k F} {ι : Type*}
  (rb : ReducedBasis ι (Divisor.finiteLattice D) (Divisor.inftyLattice hF D))

include rb in
/-- A reduced basis of the two lattices of a divisor is a basis of `F` over `k(x)`: it has
`[F : k(x)]` elements. -/
theorem card_eq_finrank [Fintype ι] : Fintype.card ι = Module.finrank (RatFunc k) F := by
  have hspan : Submodule.span (RatFunc k) (Set.range fun i ↦ (rb.finiteBasis i : F)) = ⊤ := by
    rw [← Divisor.span_finiteLattice hF D, ← Submodule.span_span_of_tower k[X],
      rb.finiteBasis.span_range_coe]
  rw [← finrank_span_eq_card rb.linearIndependent_finiteBasis, hspan, finrank_top]

/-- The coordinates of `u` in the `k`-basis `x ^ j • v i` of the `k[x]`-lattice are the
coefficients of the coordinates of `u` in the `k[x]`-basis `v`. -/
private theorem support_subset_iff (r : ℤ) (u : Divisor.finiteLattice D) :
    (∀ i j, (rb.finiteBasis.repr u i).coeff j ≠ 0 → (j : ℤ) ≤ rb.exponent i + r) ↔
      ∀ i, rb.finiteBasis.repr u i ≠ 0 →
        ((rb.finiteBasis.repr u i).natDegree : ℤ) + -r ≤ rb.exponent i := by
  refine ⟨fun h i hi ↦ ?_, fun h i j hj ↦ ?_⟩
  · have := h i _ (leadingCoeff_ne_zero.mpr hi)
    omega
  · have h₁ := h i fun h0 ↦ by simp [h0] at hj
    have h₂ : j ≤ (rb.finiteBasis.repr u i).natDegree := le_natDegree_of_ne_zero hj
    omega

/-- The `k`-basis `x ^ j • v i` of the `k[x]`-lattice, obtained from the monomial basis of `k[x]`
and the basis `v`: its vectors and its coordinates. -/
private theorem exists_basis_X_pow_smul [IsScalarTower k k[X] F] :
    ∃ B : Module.Basis (ι × ℕ) k (Divisor.finiteLattice D),
      (∀ p, (B p : F) = algebraMap (RatFunc k) F RatFunc.X ^ p.2 * (rb.finiteBasis p.1 : F)) ∧
        ∀ u p, B.repr u p = (rb.finiteBasis.repr u p.1).coeff p.2 := by
  refine ⟨(basisMonomials k).smulTower' rb.finiteBasis, fun p ↦ ?_, fun u p ↦ ?_⟩
  · rw [Module.Basis.smulTower'_apply, coe_basisMonomials, Submodule.coe_smul, Algebra.smul_def,
      algebraMap_polynomial_eq_aeval, aeval_monomial, map_one, one_mul]
  · -- the coordinate functions of the monomial basis are the coefficients
    have hcoord : (basisMonomials k).coord p.2 = lcoeff k p.2 :=
      (basisMonomials k).ext fun i ↦ by
        rw [Module.Basis.coord_apply, Module.Basis.repr_self, coe_basisMonomials, lcoeff_apply,
          coeff_monomial, Finsupp.single_apply]
    rw [Module.Basis.smulTower'_repr, ← Module.Basis.coord_apply, hcoord, lcoeff_apply]

/-- `k` acts on `F` through `k[x]`. -/
private theorem isScalarTower_polynomial : IsScalarTower k k[X] F :=
  .of_algebraMap_eq fun c ↦ by
    rw [Polynomial.algebraMap_apply, algebraMap_polynomial_eq_aeval, aeval_C,
      Algebra.algebraMap_self, RingHom.id_apply]

/-- The functions `x ^ j * v i` are linearly independent over `k`. -/
theorem linearIndependent_X_pow_mul :
    LinearIndependent k fun p : ι × ℕ ↦
      algebraMap (RatFunc k) F RatFunc.X ^ p.2 * (rb.finiteBasis p.1 : F) := by
  have := isScalarTower_polynomial (k := k) (F := F)
  obtain ⟨B, hB, -⟩ := rb.exists_basis_X_pow_smul
  have := B.linearIndependent.map' ((Divisor.finiteLattice D).subtype.restrictScalars k)
    (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  simpa only [Function.comp_def, LinearMap.restrictScalars_apply, Submodule.subtype_apply,
    hB] using this

/-- **A `k`-basis of `L(D + r (x)_∞)`** (Hess, Theorem 7): the functions `x ^ j * v i` with
`0 ≤ j ≤ d i + r` span the Riemann–Roch space `L(D + r (x)_∞)` over `k`. -/
theorem span_X_pow_mul (r : ℤ) :
    Submodule.span k (Set.range fun p : {p : ι × ℕ // (p.2 : ℤ) ≤ rb.exponent p.1 + r} ↦
      algebraMap (RatFunc k) F RatFunc.X ^ p.val.2 * (rb.finiteBasis p.val.1 : F)) =
      riemannRochSpace (D + r • Divisor.poles hF (Units.map (algebraMap (RatFunc k) F :
        RatFunc k →* F) (Units.mk0 RatFunc.X RatFunc.X_ne_zero))) := by
  have := isScalarTower_polynomial (k := k) (F := F)
  have := Divisor.finite_finiteLattice hF D
  have : Finite ι := Module.Finite.finite_basis rb.finiteBasis
  obtain ⟨B, hB, hrepr⟩ := rb.exists_basis_X_pow_smul
  have hrange : (Set.range fun p : {p : ι × ℕ // (p.2 : ℤ) ≤ rb.exponent p.1 + r} ↦
      algebraMap (RatFunc k) F RatFunc.X ^ p.val.2 * (rb.finiteBasis p.val.1 : F)) =
      ((Divisor.finiteLattice D).subtype.restrictScalars k) ''
        (B '' {p | (p.2 : ℤ) ≤ rb.exponent p.1 + r}) := by
    ext y
    constructor
    · rintro ⟨⟨p, hp⟩, rfl⟩
      exact ⟨B p, ⟨p, hp, rfl⟩, hB p⟩
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨⟨p, hp⟩, (hB p).symm⟩
  ext y
  rw [Divisor.mem_riemannRochSpace_add_zsmul_poles_iff, hrange, Submodule.span_image,
    Submodule.mem_map]
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨u.property, (rb.X_zpow_smul_mem_iff u (-r)).mpr ((rb.support_subset_iff r u).mp
      fun i j hij ↦ ?_)⟩
    have hij' : (i, j) ∈ (B.repr u).support := Finsupp.mem_support_iff.mpr (by rwa [hrepr])
    exact B.mem_span_image.mp hu hij'
  · rintro ⟨hy, hy'⟩
    refine ⟨⟨y, hy⟩, B.mem_span_image.mpr fun p hp ↦ ?_, rfl⟩
    exact (rb.support_subset_iff r ⟨y, hy⟩).mpr ((rb.X_zpow_smul_mem_iff ⟨y, hy⟩ (-r)).mp hy')
      p.1 p.2 (by rwa [← hrepr, ← Finsupp.mem_support_iff])

/-- **The reduced `k`-basis of `L(D + r (x)_∞)`** (Hess, Theorem 7): for a reduced basis `v` of the
two lattices of `D` with exponents `d`, the functions `x ^ j * v i` with `0 ≤ j ≤ d i + r`. -/
noncomputable def riemannRochBasis (r : ℤ) :
    Module.Basis {p : ι × ℕ // (p.2 : ℤ) ≤ rb.exponent p.1 + r} k
      (riemannRochSpace (D + r • Divisor.poles hF (Units.map (algebraMap (RatFunc k) F :
        RatFunc k →* F) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)))) :=
  (Module.Basis.span (rb.linearIndependent_X_pow_mul.comp _ Subtype.val_injective)).map
    (LinearEquiv.ofEq _ _ (rb.span_X_pow_mul r))

/-- The vectors of `TauCeti.ReducedBasis.riemannRochBasis` are the functions `x ^ j * v i`. -/
@[simp]
theorem coe_riemannRochBasis (r : ℤ)
    (p : {p : ι × ℕ // (p.2 : ℤ) ≤ rb.exponent p.1 + r}) :
    (rb.riemannRochBasis r p : F) =
      algebraMap (RatFunc k) F RatFunc.X ^ p.val.2 * (rb.finiteBasis p.val.1 : F) := by
  simp [riemannRochBasis, Module.Basis.span_apply]

/-- **The dimension of `L(D + r (x)_∞)`** (Hess, Theorem 7):
`ℓ(D + r (x)_∞) = ∑ max (0, d i + r + 1)` for the exponents `d` of a reduced basis of the two
lattices of `D`. -/
theorem dim_add_zsmul_poles [Fintype ι] (r : ℤ) :
    Divisor.dim (D + r • Divisor.poles hF (Units.map (algebraMap (RatFunc k) F :
      RatFunc k →* F) (Units.mk0 RatFunc.X RatFunc.X_ne_zero))) =
      ∑ i, (rb.exponent i + r + 1).toNat := by
  -- for each `i`, the admissible `j` are `0, …, d i + r`
  let e : ∀ i, {j : ℕ // (j : ℤ) ≤ rb.exponent i + r} ≃ Fin (rb.exponent i + r + 1).toNat :=
    fun i ↦ ((Equiv.subtypeEquivRight fun j ↦ by omega).trans Fin.equivSubtype.symm)
  have := fun i ↦ Finite.of_equiv _ (e i).symm
  rw [Divisor.dim_def, Module.finrank_eq_nat_card_basis (rb.riemannRochBasis r),
    Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype fun i (j : ℕ) ↦
      (j : ℤ) ≤ rb.exponent i + r), Nat.card_sigma]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Nat.card_congr (e i), Nat.card_eq_fintype_card, Fintype.card_fin]

/-- **The dimension of `L(D)`** (Hess, Corollary 11): `ℓ(D) = ∑ max (0, d i + 1)` for the exponents
`d` of a reduced basis of the two lattices of `D`. -/
theorem dim_eq_sum [Fintype ι] : Divisor.dim D = ∑ i, (rb.exponent i + 1).toNat := by
  simpa using rb.dim_add_zsmul_poles 0

/-- **The sum of the `k[x]`-invariants** (Hess, Corollary 11): over an exact constant field `k`,
the exponents of a reduced basis of the two lattices of `D` add up to
`deg D + 1 - g - [F : k(x)]`. -/
theorem sum_exponent (hex : IsIntegrallyClosedIn k F) [Fintype ι] :
    ∑ i, rb.exponent i =
      Divisor.degree D + 1 - genus k F - Module.finrank (RatFunc k) F := by
  set u : Fˣ := Units.map (algebraMap (RatFunc k) F : RatFunc k →* F)
    (Units.mk0 RatFunc.X RatFunc.X_ne_zero)
  have hu : (u : F) = algebraMap (RatFunc k) F RatFunc.X := by simp [u]
  have hdeg : Divisor.degree (Divisor.poles hF u) = Module.finrank (RatFunc k) F := by
    rw [Divisor.degree_poles hF u (hu ▸ transcendental_algebraMap_X), hu,
      finrank_adjoin_algebraMap_X]
  have : FiniteDimensional (RatFunc k) F := isFunctionField_iff_functionField.mp hF
  have hn : 0 < Module.finrank (RatFunc k) F := Module.finrank_pos
  have hcard := rb.card_eq_finrank
  -- Riemann–Roch holds in large degree; shift `D` far enough that it applies and every
  -- `d i + r + 1` is nonnegative
  obtain ⟨c, hc⟩ := exists_forall_dim_eq_degree_add_one_sub_genus hF hex
  set r : ℤ := (c - Divisor.degree D).toNat + ∑ i, |rb.exponent i|
  have hr : ∀ i, 0 ≤ rb.exponent i + r + 1 := fun i ↦ by
    have := Finset.single_le_sum (f := fun i ↦ |rb.exponent i|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_univ i)
    have := neg_abs_le (rb.exponent i)
    omega
  have hr' : c - Divisor.degree D ≤ r * Module.finrank (RatFunc k) F := by
    have : 0 ≤ ∑ i, |rb.exponent i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    nlinarith [Int.self_le_toNat (c - Divisor.degree D)]
  have h := hc (D + r • Divisor.poles hF u) (by
    rw [Divisor.degree_add, map_zsmul, hdeg, smul_eq_mul]
    linarith)
  rw [rb.dim_add_zsmul_poles, Nat.cast_sum, Divisor.degree_add, map_zsmul, hdeg] at h
  simp only [Int.toNat_of_nonneg (hr _), Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, hcard, nsmul_eq_mul, smul_eq_mul] at h
  linarith

end ReducedBasis

namespace Divisor

/-- **Existence of reduced bases for a divisor** (Hess, Theorem 7): the two lattices of `D` have a
reduced basis, indexed by `Fin [F : k(x)]`, whose exponents decrease. The exponents are then the
`k[x]`-invariants of `D`; they are unique by `TauCeti.ReducedBasis.exponent_eq_of_antitone`. -/
theorem exists_reducedBasis (hF : IsFunctionField k F) (D : Divisor k F) :
    ∃ rb : ReducedBasis (Fin (Module.finrank (RatFunc k) F)) (finiteLattice D)
      (inftyLattice hF D), Antitone rb.exponent := by
  have := finite_finiteLattice hF D
  have := finite_inftyLattice hF D
  obtain ⟨rb, hrb⟩ := TauCeti.exists_reducedBasis
    ((span_finiteLattice hF D).trans (span_inftyLattice hF D).symm)
  have h := rb.card_eq_finrank
  rw [Fintype.card_fin] at h
  rw [← h]
  exact ⟨rb, hrb⟩

end Divisor

end TauCeti
