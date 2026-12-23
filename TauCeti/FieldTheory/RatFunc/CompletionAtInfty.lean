/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.RatFunc.Valuation
public import Mathlib.RingTheory.LaurentSeries
import TauCeti.FieldTheory.FunctionField.Place.Expansion.Laurent.Basic
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic
import TauCeti.FieldTheory.RatFunc.Valuation
import TauCeti.RingTheory.LaurentSeries.Basic
import TauCeti.RingTheory.Valuation.Surjective

/-!
# Laurent expansions and polynomial parts in `RatFunc.CompletionAtInfty`

The completion `RatFunc.CompletionAtInfty K` of `K(T)` with respect to `RatFunc.inftyValuation`
is the Laurent-series field `K((T⁻¹))`. This file equips `RatFunc.CompletionAtInfty K` with its
canonical `K`-algebra and `K[T]`-algebra structures, computes valuations of polynomials and powers
of `T`, and constructs the valuation-preserving ring isomorphism
`RatFunc.completionAtInftyEquivLaurentSeries` onto `LaurentSeries K` (carrying `T` to `X⁻¹`, the
inverse of the Laurent uniformizer at infinity).

Through this isomorphism, every element `x : RatFunc.CompletionAtInfty K` has well-defined
`T^d`-coefficients `RatFunc.CompletionAtInfty.coeff x d` for `d : ℤ`, only finitely many of which
with `d ≥ 0` are nonzero. Splitting at `d = 0` gives the polynomial part
`RatFunc.CompletionAtInfty.polyPart x : K[X]` and strictly-negative Laurent part
`RatFunc.CompletionAtInfty.negPart x : RatFunc.CompletionAtInfty K` with `Valued.v (negPart x) < 1`,
together with the constant-coefficient ring homomorphism
`RatFunc.CompletionAtInfty.constantCoeff` on the valuation subring `𝒪_∞`.

## Main definitions

* `RatFunc.CompletionAtInfty.unitX`: the variable `T` as a unit of `RatFunc.CompletionAtInfty K`.
* `RatFunc.completionAtInftyEquivLaurentSeries`: valuation-preserving ring isomorphism
  `RatFunc.CompletionAtInfty K ≃+* LaurentSeries K` sending `T` to `X⁻¹`.
* `RatFunc.CompletionAtInfty.coeff`: the `T^d`-coefficient (`d : ℤ`) of an element of
  `RatFunc.CompletionAtInfty K`.
* `RatFunc.CompletionAtInfty.constantCoeff`: the `T⁰`-coefficient ring homomorphism on the
  valuation subring of `RatFunc.CompletionAtInfty K`.
* `RatFunc.CompletionAtInfty.polyPart`: the polynomial part `∑_{d ≥ 0} (coeff x d) T^d`.
* `RatFunc.CompletionAtInfty.negPart`: the strictly negative Laurent part `x - polyPart x`.

## Main results

* `RatFunc.CompletionAtInfty.valuation_algebraMap_polynomial`:
  `Valued.v (p : K_∞) = exp p.natDegree` for `p ≠ 0`.
* `RatFunc.CompletionAtInfty.valuation_le_exp_iff`,
  `RatFunc.CompletionAtInfty.valuation_lt_exp_iff`: valuation bounds in terms of vanishing of
  coefficients `coeff x m`.
* `RatFunc.CompletionAtInfty.valuation_negPart_lt_one`: `Valued.v (negPart x) < 1`.
* `RatFunc.CompletionAtInfty.valuation_negPart_lt_exp_iff`: for `c ≥ 0`,
  `Valued.v (negPart x) < exp (-c)` iff there exists `y : K[X]` with `Valued.v (x + y) < exp (-c)`.
-/

public section

open scoped LaurentSeries Polynomial WithZero

namespace RatFunc

namespace CompletionAtInfty

variable {K : Type*} [Field K]

/-! ### Algebra structures and valuations -/

section Algebra

variable [DecidableEq (RatFunc K)]

noncomputable instance instAlgebraPolynomial : Algebra K[X] (CompletionAtInfty K) :=
  Algebra.compHom (CompletionAtInfty K) (algebraMap K[X] (RatFunc K))

instance instIsScalarTowerPolynomial :
    IsScalarTower K[X] (RatFunc K) (CompletionAtInfty K) :=
  IsScalarTower.of_algebraMap_eq' rfl

noncomputable instance instAlgebraBase : Algebra K (CompletionAtInfty K) :=
  Algebra.compHom (CompletionAtInfty K) (algebraMap K (RatFunc K))

instance instIsScalarTowerBaseRatFunc :
    IsScalarTower K (RatFunc K) (CompletionAtInfty K) :=
  IsScalarTower.of_algebraMap_eq' rfl

instance instIsScalarTowerBasePolynomial :
    IsScalarTower K K[X] (CompletionAtInfty K) :=
  IsScalarTower.of_algebraMap_eq fun c =>
    congrArg (algebraMap (RatFunc K) (CompletionAtInfty K))
      (IsScalarTower.algebraMap_apply K K[X] (RatFunc K) c)

/-- `algebraMap (RatFunc K) (CompletionAtInfty K)` is definitionally the underlying
`UniformSpace.Completion` coercion for `RatFunc.inftyValued K`. -/
private theorem algebraMap_ratFunc_eq_completionCoe (a : RatFunc K) :
    algebraMap (RatFunc K) (CompletionAtInfty K) a =
      @UniformSpace.Completion.coe' (RatFunc K) (RatFunc.inftyValued K).toUniformSpace a :=
  rfl

@[simp]
theorem valuation_algebraMap_ratFunc (x : RatFunc K) :
    Valued.v (algebraMap (RatFunc K) (CompletionAtInfty K) x) = RatFunc.inftyValuation K x := by
  rw [valuedCompletionAtInfty.def, algebraMap_ratFunc_eq_completionCoe]
  exact (@Valued.extensionValuation_apply_coe (RatFunc K) _ _ _ (inftyValued K) x).trans <| by
    rw [inftyValued.def, inftyValuation_apply]

theorem valuation_algebraMap_polynomial {p : K[X]} (hp : p ≠ 0) :
    Valued.v (algebraMap K[X] (CompletionAtInfty K) p) = WithZero.exp (p.natDegree : ℤ) := by
  rw [IsScalarTower.algebraMap_apply K[X] (RatFunc K) (CompletionAtInfty K),
    valuation_algebraMap_ratFunc, inftyValuation_apply, inftyValuation.polynomial K hp]

theorem valuation_algebraMap_polynomial_lt_exp_iff {p : K[X]} {n : ℕ} :
    Valued.v (algebraMap K[X] (CompletionAtInfty K) p) < WithZero.exp (n : ℤ) ↔
      p.degree < n := by
  rw [IsScalarTower.algebraMap_apply K[X] (RatFunc K) (CompletionAtInfty K),
    valuation_algebraMap_ratFunc, RatFunc.inftyValuation_algebraMap_lt_exp_iff]

theorem valuation_algebraMap_polynomial_lt_one_iff {p : K[X]} :
    Valued.v (algebraMap K[X] (CompletionAtInfty K) p) < 1 ↔ p = 0 := by
  simpa [← WithZero.exp_zero] using (valuation_algebraMap_polynomial_lt_exp_iff (p := p) (n := 0))

/-- A polynomial whose image in `CompletionAtInfty K` has valuation below `exp m` for `m ≤ 0` is
`0`. -/
theorem eq_zero_of_valuation_algebraMap_polynomial_lt_exp {p : K[X]} {m : ℤ} (hm : m ≤ 0)
    (hp : Valued.v (algebraMap K[X] (CompletionAtInfty K) p) < WithZero.exp m) : p = 0 := by
  have hle : WithZero.exp m ≤ (1 : ℤᵐ⁰) := by
    simpa [← WithZero.exp_zero, WithZero.exp_le_exp] using hm
  exact valuation_algebraMap_polynomial_lt_one_iff.mp (hp.trans_le hle)

-- Not a simp lemma: `valuation_algebraMap_ratFunc` and `inftyValuation.X` already prove this.
theorem valuation_algebraMap_X :
    Valued.v (algebraMap (RatFunc K) (CompletionAtInfty K) RatFunc.X) = WithZero.exp 1 := by
  rw [valuation_algebraMap_ratFunc, inftyValuation.X]

-- Not a simp lemma: `map_zpow₀`, `valuation_algebraMap_ratFunc`, and `inftyValuation.X` prove this.
theorem valuation_algebraMap_X_zpow (n : ℤ) :
    Valued.v (algebraMap (RatFunc K) (CompletionAtInfty K) RatFunc.X ^ n) = WithZero.exp n := by
  rw [map_zpow₀, valuation_algebraMap_X, ← WithZero.exp_zsmul, smul_eq_mul, mul_one]

theorem valuation_algebraMap_base {c : K} (hc : c ≠ 0) :
    Valued.v (algebraMap K (CompletionAtInfty K) c) = 1 := by
  rw [IsScalarTower.algebraMap_apply K (RatFunc K) (CompletionAtInfty K),
    valuation_algebraMap_ratFunc, RatFunc.algebraMap_eq_C, inftyValuation.C K hc]

@[simp]
theorem valuation_algebraMap_base_le_one (c : K) :
    Valued.v (algebraMap K (CompletionAtInfty K) c) ≤ 1 := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · exact (valuation_algebraMap_base hc).le

@[simp]
theorem algebraMap_polynomial_C (c : K) :
    algebraMap K[X] (CompletionAtInfty K) (Polynomial.C c) =
      algebraMap K (CompletionAtInfty K) c :=
  (IsScalarTower.algebraMap_apply K K[X] (CompletionAtInfty K) c).symm

@[simp]
theorem algebraMap_polynomial_X :
    algebraMap K[X] (CompletionAtInfty K) Polynomial.X =
      algebraMap (RatFunc K) (CompletionAtInfty K) RatFunc.X := by
  rw [IsScalarTower.algebraMap_apply K[X] (RatFunc K) (CompletionAtInfty K),
    RatFunc.algebraMap_X]

theorem algebraMap_polynomial_injective :
    Function.Injective (algebraMap K[X] (CompletionAtInfty K)) := by
  rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
  intro p hp
  rw [← valuation_algebraMap_polynomial_lt_one_iff, hp, map_zero]
  exact zero_lt_one

theorem algebraMap_X_ne_zero :
    algebraMap (RatFunc K) (CompletionAtInfty K) RatFunc.X ≠ 0 := by
  intro h
  have := congrArg Valued.v h
  simp at this

/-- The polynomial variable `T` as a unit of `RatFunc.CompletionAtInfty K`. -/
noncomputable def unitX (K : Type*) [Field K] [DecidableEq (RatFunc K)] :
    (CompletionAtInfty K)ˣ :=
  Units.mk0 (algebraMap (RatFunc K) (CompletionAtInfty K) RatFunc.X) algebraMap_X_ne_zero

@[simp]
theorem val_unitX :
    ((unitX K : (CompletionAtInfty K)ˣ) : CompletionAtInfty K) =
      algebraMap (RatFunc K) (CompletionAtInfty K) RatFunc.X := by
  rw [unitX, Units.val_mk0]

-- Not a simp lemma: `Units.val_zpow_eq_zpow_val` and `val_unitX` already prove this.
theorem val_unitX_zpow (n : ℤ) :
    ((unitX K ^ n : (CompletionAtInfty K)ˣ) : CompletionAtInfty K) =
      algebraMap (RatFunc K) (CompletionAtInfty K) RatFunc.X ^ n := by
  simp [val_unitX]

-- Not a simp lemma: `Units.val_zpow_eq_zpow_val`, `val_unitX`, and `inftyValuation.X` prove this.
theorem valuation_unitX_zpow (n : ℤ) :
    Valued.v ((unitX K ^ n : (CompletionAtInfty K)ˣ) : CompletionAtInfty K) = WithZero.exp n := by
  rw [val_unitX_zpow, valuation_algebraMap_X_zpow]

end Algebra

end CompletionAtInfty

/-! ### Identification with `LaurentSeries K` -/

section LaurentIso

open TauCeti.Place

variable (K : Type*) [Field K] [DecidableEq (RatFunc K)]

private noncomputable def inftyUniformEquiv :
    @UniformEquiv (WithVal (infty K).valuation) (RatFunc K)
      inferInstance (RatFunc.inftyValued K).toUniformSpace :=
  letI := RatFunc.inftyValued K
  WithVal.uniformEquiv (R := RatFunc K) (v := (infty K).valuation)
    (w := (RatFunc.inftyValued K).v) rfl <| by
      rw [TauCeti.Place.valuation_infty (k := K)]
      exact Valuation.IsEquiv.refl

private noncomputable def completionAtInftyEquivPlaceCompletion :
    RatFunc.CompletionAtInfty K ≃+* (infty K).Completion :=
  letI := RatFunc.inftyValued K
  UniformSpace.Completion.mapRingEquiv (WithVal.equiv (infty K).valuation).symm
    (inftyUniformEquiv K).symm.uniformContinuous.continuous
    (inftyUniformEquiv K).uniformContinuous.continuous

private theorem continuous_completionAtInftyEquivPlaceCompletion :
    Continuous (completionAtInftyEquivPlaceCompletion K) :=
  @UniformSpace.Completion.continuous_map (RatFunc K)
    (RatFunc.inftyValued K).toUniformSpace (WithVal (infty K).valuation) inferInstance
    (WithVal.equiv (infty K).valuation).symm

private theorem completionAtInftyEquivPlaceCompletion_coe (a : RatFunc K) :
    completionAtInftyEquivPlaceCompletion K
        (algebraMap (RatFunc K) (RatFunc.CompletionAtInfty K) a) =
      (infty K).completionEmbedding a := by
  let _ := RatFunc.inftyValued K
  have h := UniformSpace.Completion.mapRingEquiv_apply
    (f := (WithVal.equiv (infty K).valuation).symm)
    (inftyUniformEquiv K).symm.uniformContinuous.continuous
    (inftyUniformEquiv K).uniformContinuous.continuous
    (algebraMap (RatFunc K) (RatFunc.CompletionAtInfty K) a)
  rw [TauCeti.Place.completionEmbedding_apply,
    CompletionAtInfty.algebraMap_ratFunc_eq_completionCoe]
  exact h.trans (UniformSpace.Completion.map_coe (inftyUniformEquiv K).symm.uniformContinuous a)

private theorem isEquiv_comap_completionAtInftyEquivPlaceCompletion :
    ((infty K).completionPlace.valuation.comap
      (completionAtInftyEquivPlaceCompletion K).toRingHom).IsEquiv
      (Valued.v : Valuation (RatFunc.CompletionAtInfty K) ℤᵐ⁰) := by
  let w : Valuation (RatFunc.CompletionAtInfty K) ℤᵐ⁰ :=
    (infty K).completionPlace.valuation.comap (completionAtInftyEquivPlaceCompletion K).toRingHom
  apply Valuation.isEquiv_of_val_le_one
  have hw_clopen : IsClopen {z : RatFunc.CompletionAtInfty K | w z ≤ 1} := by
    have hball : IsClopen {y : (infty K).Completion |
        (infty K).completionPlace.valuation y ≤ (1 : ℤᵐ⁰)} := by
      have hEq : {y : (infty K).Completion |
          (infty K).completionPlace.valuation y ≤ (1 : ℤᵐ⁰)} =
          {y : (infty K).Completion | Valued.v.restrict y ≤ 1} := by
        ext y
        simp only [Set.mem_ofPred_eq, TauCeti.Place.completionPlace_valuation,
          Valuation.restrict_le_one_iff]
      rw [hEq]
      exact Valued.isClopen_closedBall _ (r := 1) one_ne_zero
    exact hball.preimage (continuous_completionAtInftyEquivPlaceCompletion K)
  have hv_clopen : IsClopen {z : RatFunc.CompletionAtInfty K | Valued.v z ≤ (1 : ℤᵐ⁰)} := by
    have hEq : {z : RatFunc.CompletionAtInfty K | Valued.v z ≤ (1 : ℤᵐ⁰)} =
        {z : RatFunc.CompletionAtInfty K | Valued.v.restrict z ≤ 1} := by
      ext z
      simp only [Set.mem_ofPred_eq, Valuation.restrict_le_one_iff]
    rw [hEq]
    exact Valued.isClopen_closedBall _ (r := 1) one_ne_zero
  have hcl : IsClosed {z : RatFunc.CompletionAtInfty K | w z ≤ 1 ↔ Valued.v z ≤ 1} :=
    (Homeomorph.refl _).isClosed_setOfPred_iff hw_clopen hv_clopen
  intro z
  refine @UniformSpace.Completion.induction_on (RatFunc K)
    (RatFunc.inftyValued K).toUniformSpace
    (fun z : RatFunc.CompletionAtInfty K => w z ≤ 1 ↔ Valued.v z ≤ 1) z hcl fun a => ?_
  rw [← CompletionAtInfty.algebraMap_ratFunc_eq_completionCoe]
  simp only [w, Valuation.comap_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    completionAtInftyEquivPlaceCompletion_coe, completionPlace_valuation,
    valuation_completionEmbedding, CompletionAtInfty.valuation_algebraMap_ratFunc,
    TauCeti.Place.valuation_infty]

private theorem valuation_completionAtInftyEquivPlaceCompletion
    (x : RatFunc.CompletionAtInfty K) :
    (infty K).completionPlace.valuation (completionAtInftyEquivPlaceCompletion K x) =
      Valued.v x := by
  let w : Valuation (RatFunc.CompletionAtInfty K) ℤᵐ⁰ :=
    (infty K).completionPlace.valuation.comap (completionAtInftyEquivPlaceCompletion K).toRingHom
  have hequiv : w.IsEquiv Valued.v := isEquiv_comap_completionAtInftyEquivPlaceCompletion K
  have hsurj (u : Valuation (RatFunc.CompletionAtInfty K) ℤᵐ⁰)
      (hu : ∀ n : ℤ,
        u (algebraMap (RatFunc K) (RatFunc.CompletionAtInfty K) (RatFunc.X ^ n)) =
          WithZero.exp n) :
      Function.Surjective u := by
    intro γ
    rcases eq_or_ne γ 0 with rfl | hγ
    · exact ⟨0, map_zero _⟩
    · exact ⟨algebraMap (RatFunc K) (RatFunc.CompletionAtInfty K)
        (RatFunc.X ^ (WithZero.log γ)), (hu (WithZero.log γ)).trans (WithZero.exp_log hγ)⟩
  have hw_surj : Function.Surjective w := hsurj w fun n => by
    simp only [w, Valuation.comap_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      completionAtInftyEquivPlaceCompletion_coe, completionPlace_valuation,
      valuation_completionEmbedding, TauCeti.Place.valuation_infty, RatFunc.inftyValuation.X_zpow]
  have hv_surj : Function.Surjective (Valued.v : Valuation (RatFunc.CompletionAtInfty K) ℤᵐ⁰) :=
    hsurj Valued.v fun n => by
      rw [CompletionAtInfty.valuation_algebraMap_ratFunc, RatFunc.inftyValuation.X_zpow]
  exact DFunLike.congr_fun (Valuation.eq_of_isEquiv_of_surjective hw_surj hv_surj hequiv) x

/-- Valuation-preserving ring isomorphism between `RatFunc.CompletionAtInfty K` and
`LaurentSeries K`, sending `T` to `X⁻¹`. -/
noncomputable def completionAtInftyEquivLaurentSeries :
    RatFunc.CompletionAtInfty K ≃+* LaurentSeries K :=
  (completionAtInftyEquivPlaceCompletion K).trans
    ((infty K).completionEquivLaurentSeries (degree_infty K) ord_infty_inv_X).toRingEquiv

@[simp]
theorem valuation_completionAtInftyEquivLaurentSeries (x : RatFunc.CompletionAtInfty K) :
    Valued.v (completionAtInftyEquivLaurentSeries K x) = Valued.v x := by
  rw [completionAtInftyEquivLaurentSeries, RingEquiv.trans_apply]
  exact (TauCeti.Place.valuation_completionEquivLaurentSeries (infty K) (degree_infty K)
      ord_infty_inv_X (completionAtInftyEquivPlaceCompletion K x)).trans
    (valuation_completionAtInftyEquivPlaceCompletion K x)

@[simp]
theorem completionAtInftyEquivLaurentSeries_algebraMap_X :
    completionAtInftyEquivLaurentSeries K
        (algebraMap (RatFunc K) (RatFunc.CompletionAtInfty K) RatFunc.X) =
      HahnSeries.single (-1) 1 := by
  apply inv_injective
  rw [← map_inv₀, ← map_inv₀, completionAtInftyEquivLaurentSeries, RingEquiv.trans_apply,
    completionAtInftyEquivPlaceCompletion_coe]
  have h : ((infty K).completionEquivLaurentSeries (degree_infty K) ord_infty_inv_X).toRingEquiv
      ((infty K).completionEmbedding RatFunc.X⁻¹) = HahnSeries.single 1 1 := by
    simpa [laurentSeriesExpansion_apply] using
      (infty K).laurentSeriesExpansion_uniformizer (degree_infty K) ord_infty_inv_X
  rw [h, HahnSeries.inv_single, inv_one, neg_neg]

@[simp]
theorem completionAtInftyEquivLaurentSeries_algebraMap_base (c : K) :
    completionAtInftyEquivLaurentSeries K
        (algebraMap K (RatFunc.CompletionAtInfty K) c) =
      HahnSeries.C c := by
  rw [completionAtInftyEquivLaurentSeries, RingEquiv.trans_apply,
    IsScalarTower.algebraMap_apply K (RatFunc K) (RatFunc.CompletionAtInfty K),
    completionAtInftyEquivPlaceCompletion_coe, AlgHom.commutes]
  have h := (infty K).completionEquivLaurentSeries_algebraMap (degree_infty K) ord_infty_inv_X c
  exact h.trans (by simp [HahnSeries.algebraMap_apply'])

theorem completionAtInftyEquivLaurentSeries_algebraMap_polynomial_coeff (p : K[X]) (n : ℤ) :
    (completionAtInftyEquivLaurentSeries K
        (algebraMap K[X] (RatFunc.CompletionAtInfty K) p)).coeff n =
      if n ≤ 0 then p.coeff (-n).toNat else 0 := by
  induction p using Polynomial.induction_on' generalizing n with
  | add p q hp hq =>
    simp only [map_add, HahnSeries.coeff_add, hp, hq, Polynomial.coeff_add]
    split_ifs <;> simp
  | monomial m a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [map_mul, CompletionAtInfty.algebraMap_polynomial_C, map_pow,
      CompletionAtInfty.algebraMap_polynomial_X,
      completionAtInftyEquivLaurentSeries_algebraMap_base, HahnSeries.C_apply,
      completionAtInftyEquivLaurentSeries_algebraMap_X, HahnSeries.single_pow, Int.nsmul_eq_mul,
      mul_neg, mul_one, one_pow, HahnSeries.single_mul_single, zero_add,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_zero]
    rw [HahnSeries.coeff_single]
    split_ifs <;> first | rfl | omega

end LaurentIso

/-! ### Coefficients, polynomial part, and negative Laurent part -/

namespace CompletionAtInfty

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]

/-- The `T^d`-coefficient (`d : ℤ`) of an element `x : RatFunc.CompletionAtInfty K`. -/
noncomputable def coeff (x : CompletionAtInfty K) (d : ℤ) : K :=
  (completionAtInftyEquivLaurentSeries K x).coeff (-d)

/-- Defining formula for `RatFunc.CompletionAtInfty.coeff` via
`RatFunc.completionAtInftyEquivLaurentSeries`. -/
theorem coeff_def (x : CompletionAtInfty K) (d : ℤ) :
    coeff x d = (completionAtInftyEquivLaurentSeries K x).coeff (-d) := by
  rfl

/-- Two elements of `RatFunc.CompletionAtInfty K` with the same `T^d`-coefficients for all
`d : ℤ` are equal. -/
theorem ext_coeff {x y : CompletionAtInfty K} (h : ∀ d : ℤ, coeff x d = coeff y d) : x = y := by
  apply (completionAtInftyEquivLaurentSeries K).injective
  ext n
  simpa [coeff_def] using h (-n)

@[simp]
theorem coeff_zero (d : ℤ) : coeff (0 : CompletionAtInfty K) d = 0 := by
  simp [coeff]

@[simp]
theorem coeff_add (x y : CompletionAtInfty K) (d : ℤ) :
    coeff (x + y) d = coeff x d + coeff y d := by
  simp [coeff]

@[simp]
theorem coeff_neg (x : CompletionAtInfty K) (d : ℤ) :
    coeff (-x) d = -coeff x d := by
  simp [coeff]

@[simp]
theorem coeff_sub (x y : CompletionAtInfty K) (d : ℤ) :
    coeff (x - y) d = coeff x d - coeff y d := by
  simp [coeff]

@[simp]
theorem coeff_sum {ι : Type*} (s : Finset ι) (f : ι → CompletionAtInfty K) (d : ℤ) :
    coeff (∑ i ∈ s, f i) d = ∑ i ∈ s, coeff (f i) d := by
  simp [coeff, map_sum, HahnSeries.coeff_sum]

@[simp]
theorem coeff_algebraMap_base_mul (c : K) (x : CompletionAtInfty K) (d : ℤ) :
    coeff (algebraMap K (CompletionAtInfty K) c * x) d = c * coeff x d := by
  simp [coeff]

@[simp]
theorem coeff_smul (c : K) (x : CompletionAtInfty K) (d : ℤ) :
    coeff (c • x) d = c * coeff x d := by
  rw [Algebra.smul_def, coeff_algebraMap_base_mul]

@[simp]
theorem coeff_algebraMap_X_zpow_mul (j : ℤ) (x : CompletionAtInfty K) (d : ℤ) :
    coeff (algebraMap (RatFunc K) (CompletionAtInfty K) RatFunc.X ^ j * x) d =
      coeff x (d - j) := by
  have hpow : (HahnSeries.single (-1 : ℤ) (1 : K)) ^ j = HahnSeries.single (-j) 1 := by
    rw [← inv_one, ← HahnSeries.inv_single, inv_zpow, ← zpow_neg, ← RatFunc.single_zpow, inv_one]
  simp only [coeff, map_mul, map_zpow₀,
    completionAtInftyEquivLaurentSeries_algebraMap_X, hpow,
    HahnSeries.coeff_single_mul, one_mul]
  congr 1
  omega

@[simp]
theorem coeff_mul_algebraMap_X_zpow (x : CompletionAtInfty K) (j d : ℤ) :
    coeff (x * algebraMap (RatFunc K) (CompletionAtInfty K) RatFunc.X ^ j) d =
      coeff x (d - j) := by
  rw [mul_comm, coeff_algebraMap_X_zpow_mul]

@[simp]
theorem coeff_algebraMap_polynomial (p : K[X]) (d : ℤ) :
    coeff (algebraMap K[X] (CompletionAtInfty K) p) d =
      if 0 ≤ d then p.coeff d.toNat else 0 := by
  simp only [coeff, completionAtInftyEquivLaurentSeries_algebraMap_polynomial_coeff]
  split_ifs with h1 h2 h3
  · rw [neg_neg]
  · exfalso; omega
  · exfalso; omega
  · rfl

theorem coeff_eq_zero_of_valuation_lt {x : CompletionAtInfty K} {d : ℤ}
    (h : Valued.v x < WithZero.exp d) : coeff x d = 0 := by
  rw [coeff]
  have hle : Valued.v (completionAtInftyEquivLaurentSeries K x) ≤ WithZero.exp (-(-d + 1) : ℤ) := by
    rw [valuation_completionAtInftyEquivLaurentSeries, show -(-d + 1) = d - 1 by omega]
    rw [← sub_add_cancel d 1, WithZero.exp_add] at h
    exact (WithZero.lt_mul_exp_iff_le WithZero.exp_ne_zero).mp h
  exact LaurentSeries.coeff_zero_of_lt_valuation K hle (by omega)

theorem valuation_le_exp_iff {x : CompletionAtInfty K} {d : ℤ} :
    Valued.v x ≤ WithZero.exp d ↔ ∀ m : ℤ, d < m → coeff x m = 0 := by
  rw [← valuation_completionAtInftyEquivLaurentSeries K x, show d = -(-d) by omega,
    LaurentSeries.valuation_le_iff_coeff_lt_eq_zero]
  refine ⟨fun h m hm => h (-m) (by omega), fun h n hn => ?_⟩
  simpa [coeff] using h (-n) (by omega)

theorem valuation_lt_exp_iff {x : CompletionAtInfty K} {d : ℤ} :
    Valued.v x < WithZero.exp d ↔ ∀ m : ℤ, d ≤ m → coeff x m = 0 := by
  rw [← sub_add_cancel d 1, WithZero.exp_add, WithZero.lt_mul_exp_iff_le WithZero.exp_ne_zero,
    valuation_le_exp_iff]
  refine ⟨fun h m hm => h m (by omega), fun h m hm => h m (by omega)⟩

theorem valuation_lt_exp_of_le_of_coeff_eq_zero {x : CompletionAtInfty K} {d : ℤ}
    (hle : Valued.v x ≤ WithZero.exp d) (hc : coeff x d = 0) :
    Valued.v x < WithZero.exp d := by
  rw [valuation_lt_exp_iff]
  intro m hm
  rcases eq_or_lt_of_le hm with rfl | hlt
  · exact hc
  · exact valuation_le_exp_iff.mp hle m hlt

/-- The constant-coefficient ring homomorphism `x ↦ coeff x 0` on the valuation subring
`𝒪_∞` of `RatFunc.CompletionAtInfty K`. -/
noncomputable def constantCoeff (K : Type*) [Field K] [DecidableEq (RatFunc K)] :
    (Valued.v : Valuation (CompletionAtInfty K) ℤᵐ⁰).valuationSubring →+* K where
  toFun a := coeff (a : CompletionAtInfty K) 0
  map_one' := by
    have : ((1 : (Valued.v : Valuation (CompletionAtInfty K) ℤᵐ⁰).valuationSubring) :
        CompletionAtInfty K) = algebraMap K (CompletionAtInfty K) 1 := by simp
    rw [this, ← mul_one (algebraMap K (CompletionAtInfty K) 1), coeff_algebraMap_base_mul]
    simp [coeff]
  map_mul' a b := by
    have ha' : Valued.v (completionAtInftyEquivLaurentSeries K (a : CompletionAtInfty K)) ≤ 1 := by
      rw [valuation_completionAtInftyEquivLaurentSeries]
      exact a.property
    have hb' : Valued.v (completionAtInftyEquivLaurentSeries K (b : CompletionAtInfty K)) ≤ 1 := by
      rw [valuation_completionAtInftyEquivLaurentSeries]
      exact b.property
    obtain ⟨fa, hfa⟩ := (_root_.LaurentSeries.val_le_one_iff_eq_coe K _).mp ha'
    obtain ⟨fb, hfb⟩ := (_root_.LaurentSeries.val_le_one_iff_eq_coe K _).mp hb'
    simp only [coeff, neg_zero]
    rw [MulMemClass.coe_mul, map_mul, ← hfa, ← hfb, ← map_mul, ← Nat.cast_zero,
      HahnSeries.ofPowerSeries_apply_coeff, HahnSeries.ofPowerSeries_apply_coeff,
      HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_zero_eq_constantCoeff, map_mul]
  map_zero' := by simp
  map_add' a b := by simp

@[simp]
theorem constantCoeff_apply
    (a : (Valued.v : Valuation (CompletionAtInfty K) ℤᵐ⁰).valuationSubring) :
    constantCoeff K a = coeff (a : CompletionAtInfty K) 0 := by
  rw [constantCoeff, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]

theorem valuation_eq_one_iff_constantCoeff_ne_zero
    (a : (Valued.v : Valuation (CompletionAtInfty K) ℤᵐ⁰).valuationSubring) :
    Valued.v (a : CompletionAtInfty K) = 1 ↔ constantCoeff K a ≠ 0 := by
  have ha : Valued.v (a : CompletionAtInfty K) ≤ 1 := a.property
  constructor
  · intro hv hc
    have hlt : Valued.v (a : CompletionAtInfty K) < 1 := by
      simpa [← WithZero.exp_zero] using
        valuation_lt_exp_of_le_of_coeff_eq_zero (by simpa using ha) hc
    exact hlt.ne hv
  · intro hc
    refine le_antisymm ha (not_lt.mp fun hlt => hc ?_)
    rw [constantCoeff_apply]
    exact coeff_eq_zero_of_valuation_lt (by simpa using hlt)

/-- The polynomial part `∑_{d ≥ 0} (coeff x d) T^d` of `x : RatFunc.CompletionAtInfty K`. -/
noncomputable def polyPart (x : CompletionAtInfty K) : K[X] :=
  letI := Classical.decEq (CompletionAtInfty K)
  let D : ℕ := if x = 0 then 0 else (WithZero.log (Valued.v x)).toNat
  ⟨Finsupp.onFinset (Finset.range (D + 1)) (fun n : ℕ => coeff x n) <| by
    intro n hn
    rw [Finset.mem_range]
    by_contra hlt
    apply hn
    by_cases hx : x = 0
    · simp [hx]
    · have hle : Valued.v x ≤ WithZero.exp (D : ℤ) := by
        have hv : Valued.v x ≠ 0 := by simp [hx]
        rw [← WithZero.exp_log hv, WithZero.exp_le_exp]
        simp only [D, hx, ↓reduceIte]
        omega
      exact valuation_le_exp_iff.mp hle n (by omega)⟩

@[simp]
theorem coeff_polyPart (x : CompletionAtInfty K) (n : ℕ) :
    (polyPart x).coeff n = coeff x n := by
  simp [polyPart]

@[simp]
theorem polyPart_zero : polyPart (0 : CompletionAtInfty K) = 0 := by
  ext n
  simp

@[simp]
theorem polyPart_add (x y : CompletionAtInfty K) :
    polyPart (x + y) = polyPart x + polyPart y := by
  ext n
  simp

@[simp]
theorem polyPart_neg (x : CompletionAtInfty K) :
    polyPart (-x) = -polyPart x := by
  ext n
  simp

/-- `polyPart` is additive and respects subtraction. -/
@[simp]
theorem polyPart_sub (x y : CompletionAtInfty K) :
    polyPart (x - y) = polyPart x - polyPart y := by
  ext n
  simp

/-- `polyPart` commutes with scalar multiplication by `K`. -/
@[simp]
theorem polyPart_smul (c : K) (x : CompletionAtInfty K) :
    polyPart (c • x) = c • polyPart x := by
  ext n
  simp

@[simp]
theorem polyPart_algebraMap_polynomial (p : K[X]) :
    polyPart (algebraMap K[X] (CompletionAtInfty K) p) = p := by
  ext n
  simp [coeff_algebraMap_polynomial]

/-- The strictly negative Laurent part `x - polyPart x` of `x : RatFunc.CompletionAtInfty K`. -/
noncomputable def negPart (x : CompletionAtInfty K) : CompletionAtInfty K :=
  x - algebraMap K[X] (CompletionAtInfty K) (polyPart x)

/-- Defining formula for `RatFunc.CompletionAtInfty.negPart`. -/
theorem negPart_def (x : CompletionAtInfty K) :
    negPart x = x - algebraMap K[X] (CompletionAtInfty K) (polyPart x) := by
  dsimp [negPart]

/-- Every element of `CompletionAtInfty K` is the sum of its polynomial part and its strictly
negative Laurent part. -/
@[simp]
theorem algebraMap_polyPart_add_negPart (x : CompletionAtInfty K) :
    algebraMap K[X] (CompletionAtInfty K) (polyPart x) + negPart x = x := by
  rw [negPart_def, add_sub_cancel]

@[simp]
theorem coeff_negPart (x : CompletionAtInfty K) (d : ℤ) :
    coeff (negPart x) d = if d < 0 then coeff x d else 0 := by
  rw [negPart_def, coeff_sub, coeff_algebraMap_polynomial]
  by_cases hd : d < 0
  · simp [hd, not_le.mpr hd]
  · have hnd : 0 ≤ d := not_lt.mp hd
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hnd
    simp [hd, hnd]

@[simp]
theorem negPart_zero : negPart (0 : CompletionAtInfty K) = 0 := by
  simp [negPart_def]

@[simp]
theorem negPart_add (x y : CompletionAtInfty K) :
    negPart (x + y) = negPart x + negPart y := by
  simp [negPart_def, map_add]
  ring

@[simp]
theorem negPart_neg (x : CompletionAtInfty K) :
    negPart (-x) = -negPart x := by
  simp [negPart_def]
  ring

/-- `negPart` respects subtraction. -/
@[simp]
theorem negPart_sub (x y : CompletionAtInfty K) :
    negPart (x - y) = negPart x - negPart y := by
  simp [negPart_def, map_sub]
  ring

/-- `negPart` commutes with scalar multiplication by `K`. -/
@[simp]
theorem negPart_smul (c : K) (x : CompletionAtInfty K) :
    negPart (c • x) = c • negPart x := by
  rw [negPart_def, negPart_def, polyPart_smul, smul_sub, Algebra.smul_def c (polyPart x),
    map_mul, Polynomial.algebraMap_eq, algebraMap_polynomial_C, ← Algebra.smul_def]

@[simp]
theorem negPart_algebraMap_polynomial (p : K[X]) :
    negPart (algebraMap K[X] (CompletionAtInfty K) p) = 0 := by
  simp [negPart_def]

theorem negPart_add_algebraMap_polynomial (x : CompletionAtInfty K) (p : K[X]) :
    negPart (x + algebraMap K[X] (CompletionAtInfty K) p) = negPart x := by
  rw [negPart_add, negPart_algebraMap_polynomial, add_zero]

theorem valuation_negPart_lt_one (x : CompletionAtInfty K) :
    Valued.v (negPart x) < 1 := by
  rw [← WithZero.exp_zero, valuation_lt_exp_iff]
  intro m hm
  rw [coeff_negPart, ite_eq_right (fun h => absurd h (not_lt.mpr hm))]

theorem eq_polyPart_and_negPart_of_add {x r : CompletionAtInfty K} {p : K[X]}
    (hx : x = algebraMap K[X] (CompletionAtInfty K) p + r) (hr : Valued.v r < 1) :
    p = polyPart x ∧ r = negPart x := by
  have hdiff : algebraMap K[X] (CompletionAtInfty K) (polyPart x - p) = r - negPart x := by
    rw [map_sub, negPart_def, hx]
    ring
  have hlt : Valued.v (algebraMap K[X] (CompletionAtInfty K) (polyPart x - p)) < 1 := by
    rw [hdiff]
    exact (Valuation.map_sub _ _ _).trans_lt (max_lt hr (valuation_negPart_lt_one x))
  have hp : p = polyPart x :=
    (sub_eq_zero.mp (valuation_algebraMap_polynomial_lt_one_iff.mp hlt)).symm
  refine ⟨hp, ?_⟩
  subst hp
  rw [sub_self, map_zero, eq_comm, sub_eq_zero] at hdiff
  exact hdiff

theorem eq_neg_polyPart_of_valuation_add_lt {x : CompletionAtInfty K} {y : K[X]} {c : ℤ}
    (hc : 0 ≤ c) (h : Valued.v (x + algebraMap K[X] (CompletionAtInfty K) y) < WithZero.exp (-c)) :
    y = -polyPart x := by
  have hlt1 : Valued.v (x + algebraMap K[X] (CompletionAtInfty K) y) < 1 :=
    h.trans_le (by simpa [← WithZero.exp_zero, WithZero.exp_le_exp] using neg_nonpos.mpr hc)
  have hx : x = algebraMap K[X] (CompletionAtInfty K) (-y) +
      (x + algebraMap K[X] (CompletionAtInfty K) y) := by
    rw [map_neg]
    ring
  have h1 := (eq_polyPart_and_negPart_of_add hx hlt1).1
  exact neg_eq_iff_eq_neg.mp h1

theorem valuation_negPart_lt_exp_iff {x : CompletionAtInfty K} {c : ℤ} (hc : 0 ≤ c) :
    Valued.v (negPart x) < WithZero.exp (-c) ↔
      ∃ y : K[X], Valued.v (x + algebraMap K[X] (CompletionAtInfty K) y) < WithZero.exp (-c) := by
  constructor
  · intro h
    refine ⟨-polyPart x, ?_⟩
    simpa [negPart_def, sub_eq_add_neg, map_neg] using h
  · rintro ⟨y, hy⟩
    have hy_eq := eq_neg_polyPart_of_valuation_add_lt hc hy
    subst hy_eq
    simpa [negPart_def, sub_eq_add_neg, map_neg] using hy

end CompletionAtInfty

end RatFunc
