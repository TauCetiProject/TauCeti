/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Distribution.AnalyticStage
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Module.Coefficients
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Module.Eval

/-!
# Analytic stages as tuples of restricted series

The analytic stage `LA_h(E) = C₀(ZMod (pʰ) × ℕ, E)` stores, for every residue class `a` modulo
`pʰ`, the coefficients `c(a, n)` of a power series `∑ₙ c(a, n) wⁿ` in the disc coordinate
`w = (x - a.val) / pʰ`. Each of these is a restricted series in one variable at radius one with
coefficients in `E`, an element of the module-valued carrier
`TauCeti.MvPowerSeries.IsRestrictedFamily.Gauss (fun _ : Unit ↦ 1) E`, whose exponents are the
monomials `Unit →₀ ℕ` of Mathlib's one-variable power series.

This file identifies `LA_h(E)` with the tuples of such series, one for each class:

```text
LA_h(E) ≃ₗᵢ ∏_{a ∈ ZMod (pʰ)} E⟨w⟩,      c ↦ (∑ₙ c(a, n) wⁿ)_a,
```

with the maximum of the Gauss norms on the product
(`TauCeti.AnalyticStage.restrictedSeriesEquiv`). It is the composite of currying
`C₀(ZMod (pʰ) × ℕ, E) ≃ C₀(ZMod (pʰ), C₀(ℕ, E))`, of the finite product
`C₀(ZMod (pʰ), F) ≃ (ZMod (pʰ) → F)`, and, on each factor, of the inverse of the unit-radius
coefficient isometry of restricted series. No `ℤ_p`-structure on `E` is involved: the
identification is linear and isometric over every seminormed ring acting boundedly on `E`.

Under this identification, stage evaluation is evaluation of restricted series: on the disc of
`a`, the value of `TauCeti.AnalyticStage.eval S c` at `a.val + pʰ w` is the value
`TauCeti.MvPowerSeries.familyEval` at `w` of the series of `c` on that disc
(`TauCeti.AnalyticStage.eval_natCast_val_add_mul_eq_familyEval`), and at an arbitrary point `x` it
is the value of the series of the class of `x` at the disc coordinate of `x`
(`TauCeti.AnalyticStage.eval_apply_eq_familyEval`). Coordinatewise maps of coefficients on the stage
are coefficientwise maps of the restricted series
(`TauCeti.AnalyticStage.restrictedSeriesEquiv_compLeft`).

## Main definitions

* `TauCeti.AnalyticStage.restrictedSeriesEquiv S`: the isometry of `LA_h(E)` with the tuples,
  indexed by `ZMod (pʰ)`, of `E`-valued restricted series in one variable at radius one.

## Main results

* `TauCeti.AnalyticStage.restrictedSeriesEquiv_apply`,
  `TauCeti.AnalyticStage.restrictedSeriesEquiv_symm_apply`: the coefficient formulas in both
  directions.
* `TauCeti.AnalyticStage.restrictedSeriesEquiv_single`: a coordinate vector of the stage is a
  monomial on one disc.
* `TauCeti.AnalyticStage.familyEval_restrictedSeriesEquiv`: the value at `w` of the series on the
  disc of `a` is `∑ₙ wⁿ • c(a, n)`.
* `TauCeti.AnalyticStage.eval_natCast_val_add_mul_eq_familyEval`,
  `TauCeti.AnalyticStage.eval_apply_eq_familyEval`: stage evaluation is evaluation of the
  restricted series on the discs;
  `TauCeti.AnalyticStage.eval_restrictedSeriesEquiv_symm_natCast_val_add_mul` evaluates the
  stage vector of a tuple of series.
* `TauCeti.AnalyticStage.restrictedSeriesEquiv_compLeft`: compatibility with coefficient maps.

## References

* Y. Amice, *Interpolation p-adique*, Bull. Soc. Math. France 92 (1964), 117–180.
* P. Colmez, *Fonctions d'une variable p-adique*, Astérisque 330 (2010), §I.4.
* S. Bosch, U. Güntzer and R. Remmert, *Non-Archimedean Analysis*, §5.1.
-/

public section

open scoped ZeroAtInfty

namespace TauCeti

namespace AnalyticStage

open MvPowerSeries.IsRestrictedFamily (Gauss)

variable {p h : ℕ} {E : Type*} [NormedAddCommGroup E]

/-- The exponent `n` of a one-variable series, as the monomial exponent `Finsupp.single () n` in
the discrete exponent space of restricted families. -/
private noncomputable def exponentHomeomorph : ℕ ≃ₜ WithDiscreteTopology (Unit →₀ ℕ) :=
  Homeomorph.ofDiscrete ((Finsupp.uniqueEquiv ()).symm.trans (WithTopology.equiv _ ⊥).symm)

private theorem exponentHomeomorph_symm_toTopology (t : Unit →₀ ℕ) :
    exponentHomeomorph.symm (WithTopology.toTopology ⊥ t) = t () :=
  (rfl)

variable (S : Type*) [SeminormedRing S] [Module S E] [IsBoundedSMul S E]

section Equiv

variable [NeZero p]

variable (p h E) in
/-- **Analytic stages as tuples of restricted series.** The analytic stage
`LA_h(E) = C₀(ZMod (pʰ) × ℕ, E)` is isometric to the product, over the residue classes `a`
modulo `pʰ` and with the maximum norm, of the `E`-valued restricted series in one variable at
radius one: the coefficient vector `c` goes to the tuple of series `∑ₙ c(a, n) wⁿ`. It is linear
over every seminormed ring `S` acting boundedly on `E`. -/
noncomputable def restrictedSeriesEquiv :
    AnalyticStage p h E ≃ₗᵢ[S] (ZMod (p ^ h) → Gauss (fun _ : Unit ↦ 1) E) where
  toLinearEquiv :=
    ((ZeroAtInftyContinuousMap.curryEquiv S E).trans
      (ZeroAtInftyContinuousMap.equivFunOnFintype S C₀(ℕ, E))).toLinearEquiv.trans <|
      .piCongrRight fun _ ↦ ((ZeroAtInftyContinuousMap.congrLeft S E exponentHomeomorph).trans
        (Gauss.coeffLinearIsometryEquiv S).symm).toLinearEquiv
  norm_map' c := by
    rw [← ((ZeroAtInftyContinuousMap.curryEquiv S E).trans
      (ZeroAtInftyContinuousMap.equivFunOnFintype S C₀(ℕ, E))).norm_map c]
    simp only [Pi.norm_def, LinearEquiv.trans_apply, LinearEquiv.piCongrRight_apply,
      LinearIsometryEquiv.coe_toLinearEquiv, LinearIsometryEquiv.nnNorm_map]

/-- The series of `restrictedSeriesEquiv S c` on the disc of `a` has the coefficients of `c`
on that disc: its coefficient of the monomial `t` is `c(a, t ())`. -/
@[simp]
theorem restrictedSeriesEquiv_apply (c : AnalyticStage p h E) (a : ZMod (p ^ h))
    (t : Unit →₀ ℕ) : restrictedSeriesEquiv p h E S c a t = c (a, t ()) := by
  simp [restrictedSeriesEquiv, exponentHomeomorph_symm_toTopology]

/-- The inverse of `restrictedSeriesEquiv S` reads the coefficient of `wⁿ` in the series of the
disc of `a`. -/
@[simp]
theorem restrictedSeriesEquiv_symm_apply (F : ZMod (p ^ h) → Gauss (fun _ : Unit ↦ 1) E)
    (a : ZMod (p ^ h)) (n : ℕ) :
    (restrictedSeriesEquiv p h E S).symm F (a, n) = F a (Finsupp.single () n) := by
  obtain ⟨c, rfl⟩ := (restrictedSeriesEquiv p h E S).surjective F
  simp

/-- A coordinate vector of the stage is a monomial on one disc: `single (a, n) e` becomes the
series `e wⁿ` on the disc of `a` and the zero series on the other discs. -/
@[simp]
theorem restrictedSeriesEquiv_single (a : ZMod (p ^ h)) (n : ℕ) (e : E) :
    restrictedSeriesEquiv p h E S (ZeroAtInftyContinuousMap.single (a, n) e) =
      Pi.single a (Gauss.ofFinsupp S _ (Finsupp.single (Finsupp.single () n) e)) := by
  funext b
  refine Gauss.ext fun t ↦ ?_
  obtain ⟨m, rfl⟩ : ∃ m, t = Finsupp.single () m := ⟨t (), by ext; simp⟩
  by_cases hb : b = a
  · subst hb
    by_cases hm : m = n <;> simp [ZeroAtInftyContinuousMap.single_apply, hm]
  · simp [ZeroAtInftyContinuousMap.single_apply, hb]

/-- Coordinatewise maps of coefficients on the stage are coefficientwise maps of the restricted
series on each disc. -/
theorem restrictedSeriesEquiv_compLeft {F : Type*} [NormedAddCommGroup F] [Module S F]
    [IsBoundedSMul S F] (φ : E →L[S] F) {C : ℝ} (hφ : ∀ e, ‖φ e‖ ≤ C * ‖e‖)
    (c : AnalyticStage p h E) :
    restrictedSeriesEquiv p h F S (ZeroAtInftyContinuousMap.compLeft φ ⟨C, hφ⟩ c) =
      fun a ↦ Gauss.mapLinearMap (φ : E →ₗ[S] F) hφ (restrictedSeriesEquiv p h E S c a) := by
  funext a
  refine Gauss.ext fun t ↦ ?_
  simp [ZeroAtInftyContinuousMap.compLeft_apply]

/-- The value at `w` of the series of `restrictedSeriesEquiv S c` on the disc of `a` is the
sum `∑ₙ wⁿ • c(a, n)`, for `w` in any commutative semiring acting on `E`. -/
theorem familyEval_restrictedSeriesEquiv {R : Type*} [CommSemiring R] [Module R E]
    (c : AnalyticStage p h E) (a : ZMod (p ^ h)) (w : R) :
    MvPowerSeries.familyEval (fun _ : Unit ↦ w) (restrictedSeriesEquiv p h E S c a) =
      ∑' n, w ^ n • c (a, n) := by
  rw [MvPowerSeries.familyEval_def, ← (Finsupp.uniqueEquiv ()).symm.tsum_eq]
  simp

end Equiv

section Eval

variable [Fact p.Prime] [Module ℤ_[p] E] [IsBoundedSMul ℤ_[p] E] [IsUltrametricDist E]
  [CompleteSpace E] (T : Type*) [Semiring T] [Module T E] [ContinuousConstSMul T E]
  [SMulCommClass ℤ_[p] T E]

/-- **Stage evaluation is evaluation of restricted series.** On the disc of `a`, the value of
the stage evaluation of `c` at `a.val + pʰ w` is the value at `w` of the restricted series of `c`
on that disc. -/
theorem eval_natCast_val_add_mul_eq_familyEval (c : AnalyticStage p h E) (a : ZMod (p ^ h))
    (w : ℤ_[p]) :
    eval T c ((a.val : ℤ_[p]) + (p : ℤ_[p]) ^ h * w) =
      MvPowerSeries.familyEval (fun _ : Unit ↦ w) (restrictedSeriesEquiv p h E S c a) := by
  rw [eval_natCast_val_add_mul, familyEval_restrictedSeriesEquiv]

/-- The value of the stage evaluation of `c` at `x` is the value of the restricted series of `c`
on the disc of `x` at the disc coordinate of `x`. -/
theorem eval_apply_eq_familyEval (c : AnalyticStage p h E) (x : ℤ_[p]) :
    eval T c x =
      MvPowerSeries.familyEval (fun _ : Unit ↦ ((PadicInt.discHomeomorph p h).symm x).2)
        (restrictedSeriesEquiv p h E S c (PadicInt.toZModPow h x)) := by
  rw [eval_apply, familyEval_restrictedSeriesEquiv]

/-- A tuple of restricted series, one for each disc, evaluates on the disc of `a` to the series
of index `a`: the stage vector of the tuple takes at `a.val + pʰ w` the value at `w` of the series
of index `a`. -/
theorem eval_restrictedSeriesEquiv_symm_natCast_val_add_mul
    (F : ZMod (p ^ h) → Gauss (fun _ : Unit ↦ 1) E) (a : ZMod (p ^ h)) (w : ℤ_[p]) :
    eval T ((restrictedSeriesEquiv p h E S).symm F) ((a.val : ℤ_[p]) + (p : ℤ_[p]) ^ h * w) =
      MvPowerSeries.familyEval (fun _ : Unit ↦ w) (F a) := by
  rw [eval_natCast_val_add_mul_eq_familyEval S, LinearIsometryEquiv.apply_symm_apply]

end Eval

end AnalyticStage

end TauCeti
