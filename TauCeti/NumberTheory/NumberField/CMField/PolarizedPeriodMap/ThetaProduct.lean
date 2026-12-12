/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.AppellHumbert.RiemannRelation
public import TauCeti.NumberTheory.NumberField.CMField.PolarizedPeriodMap.AnalyticFamily
public import TauCeti.NumberTheory.NumberField.CMField.PolarizedPeriodMap.PaddedDatum
import TauCeti.Analysis.Complex.Circle.BigOperators

/-!
# Products of theta coordinates along a Riemann tuple

Let `x = (β_Y, Q, B)` be a polarized period map for PEL data `D` which is a theta torus
(`TauCeti.PolarizedPeriodMap.IsThetaTorus`), so that multiplication by `conj c` is adjoint to
multiplication by `c ∈ 𝓞_E` for `B`. Let `r` be the padded norm of `D`, `T[r]` the `r`-torsion of
`T`, `a_t` the point over a torsion class `t` and `θ_t` the theta coordinates of a function `ϑ`.

For families `a, b : K → 𝓞_E` with `Σ_k conj (a_k) a_k = r` and `Σ_k conj (a_k) b_k = 0`, the maps
`z ↦ a_k z` and the vectors `b_k w` form a Riemann tuple from `B` to `r B`
(`TauCeti.PolarizedPeriodMap.IsThetaTorus.isRiemannTuple`). For `μ : K → T` and `w ∈ V` the
**theta product** is `P(μ; z) = Π_k θ_{μ_k} (a_k z + b_k w)`
(`TauCeti.PolarizedPeriodMap.thetaProduct`). If `ϑ` is a theta function of `(B, χ_D)` for
`Λ_{T[r]}` and `Σ_k conj (a_k) μ_k = t`, then `P(μ; ·)` is a theta function of the datum of degree
`r` twisted by the character `l ↦ exp (2πi E_B (a_t, l))` of `Λ_{T[r]}`
(`TauCeti.PolarizedPeriodMap.IsThetaTorus.thetaProduct_mem_thetaSpace`). Products with the same
`t` thus lie in one theta space.

The twisted-translation law needs no theta-torus assumption. Let `x` be any polarized period map,
`ϑ` a theta function of `(B, χ_D)` for `Λ_0` and `Σ_k conj (a_k) a_k = m` any norm sum. For `y`
over `s ∈ T`, the twisted translation of the `k`-th theta-coordinate factor by `a_k Q y` turns
`P(μ)` into a phase times `P(a s + μ)`
(`TauCeti.PolarizedPeriodMap.prod_twistedTranslate_thetaCoord`). These two results are the input
of Riemann's theta relation.

## Main definitions and results

* `TauCeti.PolarizedPeriodMap.thetaProduct`: the product `z ↦ Π_k θ_{μ_k} (a_k z + b_k w)`.
* `TauCeti.PolarizedPeriodMap.IsThetaTorus.isRiemannTuple`: the Riemann tuple `(a_k, b_k w)`.
* `TauCeti.PolarizedPeriodMap.IsThetaTorus.thetaProduct_mem_thetaSpace`: theta products are theta
  functions of the twisted datum of degree `r`.
* `TauCeti.PolarizedPeriodMap.prod_twistedTranslate_thetaCoord`: applying the twisted translation
  by `a_k Q y` to the `k`-th factor turns `P(μ)` into a phase times `P(a s + μ)`.

## Attribution

Adapted from `New.ThetaTori.ThetaTorus.thetaProduct`, `New.ThetaTori.ThetaTorus.IsRiemannTuple`,
`New.ThetaTori.ThetaTorus.thetaShift_thetaProduct`,
`New.ThetaTori.ThetaTorus.thetaShift_periodPoint_thetaProduct` and the theta-space step of
`New.ThetaTori.ThetaTorus.riemann_relation` (file
`src/Lib/Shimura/ThetaNormality/RiemannRelation.lean`, the folder `grh` of grh-lean,
https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Shimura/ThetaNormality/RiemannRelation.lean,
commit `72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC). Here the product is shown to be a
theta function by the Riemann tuple lemmas, and `ϑ` is any theta function for `Λ_{T[r]}`.
-/

public section

noncomputable section

open Module IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix NumberField
  TauCeti.GlobalNumberFields
open scoped NumberField.AdeleRing Real

namespace TauCeti.PolarizedPeriodMap

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} {φ₀ : Φ}
  {n : Type*} [Fintype n] [DecidableEq n] {D : PELData E Φ φ₀ n} {g : GL n 𝔸ᶠ[E]}
  {ℓ : Matrix n n ℂ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  (x : PolarizedPeriodMap D g ℓ V) {K : Type*} [Fintype K]

/-- The **theta product** `z ↦ Π_k θ_{μ_k} (a_k z + b_k w)` of the theta coordinates `θ_s` of
`ϑ`, where `𝓞_E` acts on `V` through `Q`. -/
def thetaProduct (ϑ : V → ℂ) (a b : K → 𝓞 E) (μ : K → D.dualTorsion) (w : V) : V → ℂ :=
  fun z ↦ ∏ k, x.thetaCoord ϑ (μ k)
    (x.scalarAction (algebraMap (𝓞 E) E (a k)) z + x.scalarAction (algebraMap (𝓞 E) E (b k)) w)

/-- The defining formula of `TauCeti.PolarizedPeriodMap.thetaProduct`. -/
theorem thetaProduct_def (ϑ : V → ℂ) (a b : K → 𝓞 E) (μ : K → D.dualTorsion) (w : V) :
    x.thetaProduct ϑ a b μ w = fun z ↦ ∏ k, x.thetaCoord ϑ (μ k)
      (x.scalarAction (algebraMap (𝓞 E) E (a k)) z +
        x.scalarAction (algebraMap (𝓞 E) E (b k)) w) :=
  (rfl)

variable {x}

/-- The actions of two elements of `E` on `V` commute. -/
private theorem scalarAction_comm (c c' : E) (v : V) :
    x.scalarAction c (x.scalarAction c' v) = x.scalarAction c' (x.scalarAction c v) := by
  simpa only [mul_apply_eq_comp] using
    DFunLike.congr_fun ((Commute.all c c').map x.scalarAction).eq v

/-- If `Σ_k conj (a_k) a_k = m`, then `Σ_k E_B (a_k u, a_k v) = m E_B (u, v)`. -/
theorem sum_riemannForm_scalarAction {a : K → 𝓞 E} {m : ℕ}
    (ha : ∑ k, IsCMField.ringOfIntegersComplexConj E (a k) * a k = m) (u v : V) :
    ∑ k, x.form.riemannForm (x.scalarAction (algebraMap (𝓞 E) E (a k)) u)
      (x.scalarAction (algebraMap (𝓞 E) E (a k)) v) = m * x.form.riemannForm u v := by
  have hm : ∑ k, star (algebraMap (𝓞 E) E (a k)) * algebraMap (𝓞 E) E (a k) = m := by
    simpa [IsCMField.star_eq_complexConj] using congrArg (algebraMap (𝓞 E) E) ha
  simp only [riemannForm_scalarAction_left,
    ← mul_apply_eq_comp (x.scalarAction _) (x.scalarAction _), ← map_mul]
  rw [← map_sum (x.form.riemannForm u), ← sum_apply, ← map_sum x.scalarAction, hm, map_natCast,
    ContinuousLinearMap.natCast_apply, map_nsmul, nsmul_eq_mul]

/-- **The twist of a theta product.** If `v` is dual to `Λ_0` and `Σ_k conj (a_k) μ_k = t`, then
`Π_k exp (2πi E_B (a_{μ_k}, a_k v)) = exp (2πi E_B (a_t, v))`, as `Σ_k conj (a_k) a_{μ_k}` is
congruent to `a_t` modulo `Λ_0`. -/
theorem prod_circleExp_riemannForm_liftPoint {a : K → 𝓞 E} {μ : K → n → AdeleQuotient (𝓞 E) E}
    {t : n → AdeleQuotient (𝓞 E) E}
    (ht : ∑ k, IsCMField.ringOfIntegersComplexConj E (a k) • μ k = t)
    {v : V} (hv : v ∈ x.form.riemannForm.dualSubmodule x.periodLattice) :
    ∏ k, Circle.exp (2 * π * x.form.riemannForm (x.liftPoint (μ k))
      (x.scalarAction (algebraMap (𝓞 E) E (a k)) v)) =
        Circle.exp (2 * π * x.form.riemannForm (x.liftPoint t) v) := by
  rw [← x.form.circleExp_riemannForm_eq_of_sub_mem hv
    (x.liftPoint_sum_smul_sub_mem_periodLattice _ _ ht), ← Circle.exp_sum]
  -- `E_B (conj a_k a_{μ_k}, v) = E_B (a_{μ_k}, a_k v)`
  have h (k : K) : x.form.riemannForm (x.scalarAction (algebraMap (𝓞 E) E
      (IsCMField.ringOfIntegersComplexConj E (a k))) (x.liftPoint (μ k))) v =
        x.form.riemannForm (x.liftPoint (μ k)) (x.scalarAction (algebraMap (𝓞 E) E (a k)) v) := by
    simpa only [← RingOfIntegers.coe_eq_algebraMap, IsCMField.star_eq_complexConj,
      IsCMField.coe_ringOfIntegersComplexConj, IsCMField.complexConj_apply_apply] using
      riemannForm_scalarAction_left x
        (algebraMap (𝓞 E) E (IsCMField.ringOfIntegersComplexConj E (a k))) (x.liftPoint (μ k)) v
  simp only [map_sum, LinearMap.sum_apply, Finset.mul_sum, h]

/-- **The Riemann tuples of a theta torus.** If `Σ_k conj (a_k) a_k = r` and
`Σ_k conj (a_k) b_k = 0` in `𝓞_E`, then multiplication by the `a_k` and the vectors `b_k w` form a
Riemann tuple from `B` to `r B`. The theta-torus condition supplies the adjointness of the
`𝓞_E`-action for `B`. -/
theorem IsThetaTorus.isRiemannTuple (hx : x.IsThetaTorus) {a b : K → 𝓞 E}
    (ha : ∑ k, IsCMField.ringOfIntegersComplexConj E (a k) * a k = D.paddedNorm)
    (hb : ∑ k, IsCMField.ringOfIntegersComplexConj E (a k) * b k = 0) (w : V) :
    IsRiemannTuple (fun _ ↦ x.form) (D.paddedNorm • x.form)
      (fun k ↦ x.scalarAction (algebraMap (𝓞 E) E (a k)))
      (fun k ↦ x.scalarAction (algebraMap (𝓞 E) E (b k)) w) := by
  let : Star (𝓞 E) := ⟨IsCMField.ringOfIntegersComplexConj E⟩
  have hs (c : 𝓞 E) : star c = IsCMField.ringOfIntegersComplexConj E c := rfl -- the local star
  refine .of_sum_star_mul (F := x.scalarAction.comp (algebraMap (𝓞 E) E))
    (fun c u v ↦ (hx.form_scalarAction c u v).trans ?_) ha hb w
  simp only [RingHom.comp_apply, hs, ← RingOfIntegers.coe_eq_algebraMap,
    IsCMField.coe_ringOfIntegersComplexConj, IsCMField.star_eq_complexConj]

/-- **Theta products are theta functions.** Let `x` be a theta torus, `ϑ` a theta function of
`(B, χ_D)` for `Λ_{T[r]}`, `a, b : K → 𝓞_E` with `Σ_k conj (a_k) a_k = r` and
`Σ_k conj (a_k) b_k = 0`, and `μ : K → T` with `Σ_k conj (a_k) μ_k = t`. Then the theta product
`z ↦ Π_k θ_{μ_k} (a_k z + b_k w)` is a theta function of the datum `r (B, χ_D)` of degree `r`
twisted by the character `l ↦ exp (2πi E_B (a_t, l))` of `Λ_{T[r]}`. The theta-torus condition
supplies the adjointness of the `𝓞_E`-action for `B`. -/
theorem IsThetaTorus.thetaProduct_mem_thetaSpace (hx : x.IsThetaTorus) {ϑ : V → ℂ}
    (hϑ : ϑ ∈ (x.appellHumbertData (x.latticeOver D.rTorsion)
      (x.latticeOver_mono D.rTorsion_le_lagrangian)).thetaSpace) {a b : K → 𝓞 E}
    (ha : ∑ k, IsCMField.ringOfIntegersComplexConj E (a k) * a k = D.paddedNorm)
    (hb : ∑ k, IsCMField.ringOfIntegersComplexConj E (a k) * b k = 0)
    {μ : K → D.dualTorsion} {t : n → AdeleQuotient (𝓞 E) E}
    (ht : ∑ k, IsCMField.ringOfIntegersComplexConj E (a k) •
      (μ k : n → AdeleQuotient (𝓞 E) E) = t) (w : V) :
    x.thetaProduct ϑ a b μ w ∈ (x.paddedAppellHumbertData + AppellHumbertData.ofAddChar
      ((x.appellHumbertData (x.latticeOver D.rTorsion)
        (x.latticeOver_mono D.rTorsion_le_lagrangian)).riemannChar
          (x.liftPoint t))).thetaSpace := by
  set D₀ := x.appellHumbertData (x.latticeOver D.rTorsion)
    (x.latticeOver_mono D.rTorsion_le_lagrangian)
  let β := x.scalarAction (algebraMap (𝓞 E) E D.rescaledBeta)
  rw [thetaProduct_def]
  refine IsRiemannTuple.prod_mem_thetaSpace (D := fun k ↦ D₀ + AppellHumbertData.ofAddChar
    (D₀.riemannChar (x.liftPoint (μ k)))) ?_ (fun k _ ↦ scalarAction_mem_latticeOver_rTorsion _)
    (fun l ↦ ?_) fun k ↦ thetaCoord_mem_thetaSpace_add_ofAddChar D.rTorsion_le_lagrangian hϑ _
  · simp only [AppellHumbertData.form_add_ofAddChar, form_paddedAppellHumbertData, D₀,
      form_appellHumbertData]
    exact hx.isRiemannTuple ha hb w
  -- the multipliers give `χ_D (l) ^ r`, the twists give `exp (2πi E_B (a_t, l))`
  have hβ (k : K) : x.scalarAction (algebraMap (𝓞 E) E (a k)) (β l) =
      β (x.scalarAction (algebraMap (𝓞 E) E (a k)) l) := scalarAction_comm _ _ _
  have hχ : ∑ k, π * x.form.riemannForm (β (x.scalarAction (algebraMap (𝓞 E) E (a k)) l))
      (x.scalarAction (algebraMap (𝓞 E) E (a k)) l) =
        D.paddedNorm * (π * x.form.riemannForm (β l) l) := by
    simp only [← hβ, ← Finset.mul_sum, sum_riemannForm_scalarAction ha, mul_left_comm]
  simp only [AppellHumbertData.semichar_add, Pi.mul_apply, semichar_paddedAppellHumbertData_apply,
    AppellHumbertData.semichar_ofAddChar, AppellHumbertData.riemannChar_apply, D₀,
    semichar_appellHumbertData_apply, riemannForm_appellHumbertData, Finset.prod_mul_distrib,
    prod_circleExp_riemannForm_liftPoint (μ := fun k ↦ (μ k : n → AdeleQuotient (𝓞 E) E)) ht
      (x.latticeOver_le_dualSubmodule_periodLattice
      (D.rTorsion_le_lagrangian.trans D.lagrangian_le_dualTorsion) l.property)]
  simp only [β] at hχ
  rw [← Circle.exp_sum, hχ, Circle.exp_natCast_mul]

/-- **Twisted translation of a theta product.** Let `ϑ` be a theta function of `(B, χ_D)` for
`Λ_0`, `Σ_k conj (a_k) a_k = m`, `Σ_k conj (a_k) μ_k = t`, and `u = Q y` with `[y]_g = s ∈ T`.
The twisted translation of each factor by `a_k u` turns the product into
`exp (πi E_B (u, β₁ u)) ^ m exp (2πi E_B (a_t, β₁ u))` times the theta product for the indices
`a_k s + μ_k`. The phase depends on the `μ_k` only through `t`. -/
theorem prod_twistedTranslate_thetaCoord {ϑ : V → ℂ}
    (hϑ : ϑ ∈ (x.appellHumbertData x.periodLattice (x.latticeOver_mono bot_le)).thetaSpace)
    {a : K → 𝓞 E} {m : ℕ} (ha : ∑ k, IsCMField.ringOfIntegersComplexConj E (a k) * a k = m)
    (b : K → 𝓞 E) {μ : K → D.dualTorsion} {t : n → AdeleQuotient (𝓞 E) E}
    (ht : ∑ k, IsCMField.ringOfIntegersComplexConj E (a k) • (μ k : n → AdeleQuotient (𝓞 E) E) = t)
    {y : n → E} {s : D.dualTorsion} (hy : g.torsionClass y = s) (w z : V) :
    ∏ k, (x.appellHumbertData x.periodLattice (x.latticeOver_mono bot_le)).twistedTranslate
        (x.scalarAction (algebraMap (𝓞 E) E (a k)) (x.periodPoint y)) (x.thetaCoord ϑ (μ k))
        (x.scalarAction (algebraMap (𝓞 E) E (a k)) z +
          x.scalarAction (algebraMap (𝓞 E) E (b k)) w) =
      ((Circle.exp (π * x.form.riemannForm (x.periodPoint y)
          (x.scalarAction (algebraMap (𝓞 E) E D.rescaledBeta) (x.periodPoint y))) ^ m *
        Circle.exp (2 * π * x.form.riemannForm (x.liftPoint t)
          (x.scalarAction (algebraMap (𝓞 E) E D.rescaledBeta) (x.periodPoint y))) : Circle) : ℂ) *
        x.thetaProduct ϑ a b (fun k ↦ a k • s + μ k) w z := by
  -- the theta law for each factor, at the point `a_k Q y = Q (a_k y)` over `a_k s`
  have hk (k : K) := twistedTranslate_thetaCoord hϑ (y := algebraMap (𝓞 E) E (a k) • y)
    (s := a k • s) (by rw [algebraMap_smul, map_smul, hy, PELData.coe_smul_dualTorsion]) (μ k)
  simp only [← scalarAction_periodPoint, bicharacter_apply] at hk
  set β := x.scalarAction (algebraMap (𝓞 E) E D.rescaledBeta)
  set u := x.periodPoint y
  have hβ (k : K) : β (x.scalarAction (algebraMap (𝓞 E) E (a k)) u) =
      x.scalarAction (algebraMap (𝓞 E) E (a k)) (β u) := scalarAction_comm _ _ _
  have h₁ : ∏ k, Circle.exp (π * x.form.riemannForm (x.scalarAction (algebraMap (𝓞 E) E (a k)) u)
      (x.scalarAction (algebraMap (𝓞 E) E (a k)) (β u))) =
        Circle.exp (π * x.form.riemannForm u (β u)) ^ m := by
    rw [← Circle.exp_sum, ← Finset.mul_sum, sum_riemannForm_scalarAction ha, mul_left_comm,
      Circle.exp_natCast_mul]
  have hu : β u ∈ x.form.riemannForm.dualSubmodule x.periodLattice := by
    rw [x.dualSubmodule_periodLattice]
    exact x.scalarAction_rescaledBeta_mem_latticeOver le_rfl (by simp [u, hy])
  rw [thetaProduct_def]
  simp only [hk, hβ, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, ← Circle.coe_prod, h₁,
    prod_circleExp_riemannForm_liftPoint
    (μ := fun k ↦ (μ k : n → AdeleQuotient (𝓞 E) E)) ht hu, Circle.coe_mul]

end TauCeti.PolarizedPeriodMap
