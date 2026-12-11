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
(`TauCeti.PolarizedPeriodMap.IsThetaTorus.thetaProduct_mem_thetaSpace`). The twist only depends
on `t`, so two such products with the same `t` lie in one space of theta functions, the input of
Riemann's theta relation
(`TauCeti.AppellHumbertData.IsPositive.finrank_mul_sum_prod_twistedTranslate_mul_prod`).

## Main definitions and results

* `TauCeti.PolarizedPeriodMap.thetaProduct`: the product `z ↦ Π_k θ_{μ_k} (a_k z + b_k w)`.
* `TauCeti.PolarizedPeriodMap.IsThetaTorus.isRiemannTuple`: the Riemann tuple `(a_k, b_k w)`.
* `TauCeti.PolarizedPeriodMap.IsThetaTorus.thetaProduct_mem_thetaSpace`: theta products are theta
  functions of the twisted datum of degree `r`.

## Attribution

Adapted from `New.ThetaTori.ThetaTorus.thetaProduct`, `New.ThetaTori.ThetaTorus.IsRiemannTuple`,
`New.ThetaTori.ThetaTorus.thetaShift_thetaProduct` and the theta-space step of
`New.ThetaTori.ThetaTorus.riemann_relation` (file
`src/Lib/Shimura/ThetaNormality/RiemannRelation.lean`, the folder `grh` of grh-lean,
https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Shimura/ThetaNormality/RiemannRelation.lean,
commit `72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC). Here the product is shown to be a
theta function by the Riemann tuple lemmas for Appell–Humbert data, and `ϑ` is any theta function
for `Λ_{T[r]}`.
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

/-- Multiplication by `c ∈ 𝓞_E` maps `Λ_{T[r]}` into itself, as `T[r]` is an `𝓞_E`-submodule. -/
theorem scalarAction_mem_latticeOver_rTorsion (c : 𝓞 E) {u : V}
    (hu : u ∈ x.latticeOver D.rTorsion) :
    x.scalarAction (algebraMap (𝓞 E) E c) u ∈ x.latticeOver D.rTorsion := by
  refine x.scalarAction_mem_latticeOver c (fun s hs ↦ ?_) hu
  rw [D.rTorsion_eq_ker_nsmulAddMonoidHom, AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply] at hs ⊢
  rw [smul_comm, hs, smul_zero]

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
  exact IsRiemannTuple.of_sum_star_mul (F := x.scalarAction.comp (algebraMap (𝓞 E) E))
    (fun c u v ↦ (hx.form_scalarAction c u v).trans
      (by rw [IsCMField.star_eq_complexConj, ← RingOfIntegers.coe_eq_algebraMap,
        ← IsCMField.coe_ringOfIntegersComplexConj]; rfl)) ha hb w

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
  have hR := hx.isRiemannTuple ha hb w
  -- `Σ_k conj (a_k) a_{μ_k} - a_t ∈ Λ_0`, as the torsion class map is `𝓞_E`-linear
  have hsub : ∑ k, x.scalarAction (algebraMap (𝓞 E) E
      (IsCMField.ringOfIntegersComplexConj E (a k))) (x.liftPoint (μ k)) - x.liftPoint t ∈
        x.periodLattice := by
    choose y hy hya using fun k ↦ x.exists_periodPoint_eq_liftPoint (μ k)
    simp only [← hya, scalarAction_periodPoint, algebraMap_smul, ← map_sum]
    exact x.periodPoint_sub_liftPoint_mem_periodLattice (by simp [map_sum, map_smul, hy, ht])
  rw [thetaProduct_def]
  refine IsRiemannTuple.prod_mem_thetaSpace (D := fun k ↦ D₀ + AppellHumbertData.ofAddChar
    (D₀.riemannChar (x.liftPoint (μ k)))) ?_ (fun k _ ↦ scalarAction_mem_latticeOver_rTorsion _)
    (fun l ↦ ?_) fun k ↦ thetaCoord_mem_thetaSpace_add_ofAddChar D.rTorsion_le_lagrangian hϑ _
  · simp only [AppellHumbertData.form_add_ofAddChar, form_paddedAppellHumbertData, D₀,
      form_appellHumbertData]
    exact hR
  -- the multipliers give `χ_D (l) ^ r`, the twists give `exp (2πi E_B (a_t, l))`
  have hβ (k : K) : x.scalarAction (algebraMap (𝓞 E) E (a k)) (β l) =
      β (x.scalarAction (algebraMap (𝓞 E) E (a k)) l) := by
    simp only [β, ← mul_apply_eq_comp, ← map_mul, mul_comm]
  have hχ : ∑ k, π * x.form.riemannForm (β (x.scalarAction (algebraMap (𝓞 E) E (a k)) l))
      (x.scalarAction (algebraMap (𝓞 E) E (a k)) l) =
        D.paddedNorm * (π * x.form.riemannForm (β l) l) := by
    have h := hR.riemannForm_eq_sum (β l) l
    simp only [ContinuousLinearMap.riemannForm_nsmul, LinearMap.smul_apply, nsmul_eq_mul,
      hβ] at h
    rw [← Finset.mul_sum, ← h]
    ring
  have hψ : ∑ k, 2 * π * x.form.riemannForm (x.liftPoint (μ k))
      (x.scalarAction (algebraMap (𝓞 E) E (a k)) l) = 2 * π * x.form.riemannForm
        (∑ k, x.scalarAction (algebraMap (𝓞 E) E
          (IsCMField.ringOfIntegersComplexConj E (a k))) (x.liftPoint (μ k))) l := by
    simp only [map_sum, LinearMap.sum_apply, Finset.mul_sum, riemannForm_scalarAction_left,
      IsCMField.star_eq_complexConj, ← RingOfIntegers.coe_eq_algebraMap,
      ← IsCMField.coe_ringOfIntegersComplexConj, IsCMField.ringOfIntegersComplexConj_apply_apply]
  simp only [AppellHumbertData.semichar_add, Pi.mul_apply, semichar_paddedAppellHumbertData_apply,
    AppellHumbertData.semichar_ofAddChar, AppellHumbertData.riemannChar_apply, D₀,
    semichar_appellHumbertData_apply, riemannForm_appellHumbertData, Finset.prod_mul_distrib,
    ← Circle.exp_sum, hψ]
  simp only [β] at hχ
  rw [hχ, Circle.exp_natCast_mul]
  rw [ContinuousLinearMap.circleExp_riemannForm_eq_of_sub_mem x.form
    (x.latticeOver_le_dualSubmodule_periodLattice
      (D.rTorsion_le_lagrangian.trans D.lagrangian_le_dualTorsion) l.property) hsub]

end TauCeti.PolarizedPeriodMap
