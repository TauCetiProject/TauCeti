/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.RealCoordinates
public import TauCeti.NumberTheory.NumberField.Global.Adeles.AddChar.Torsion

/-!
# Integrality at finite points under Heisenberg translations

Evaluating a theta function of a translated vector at a finite point gives the value at
another finite point times a finite adelic phase. The phase and the semicharacter used to
sign a translation are roots of unity, so both drop out under a valuation of `ℂ`. Finite sums
of signed translates therefore preserve integrality of all finite-point theta values. The
argument only needs the Heisenberg product law and linearity of the theta functional.

This is the integrality argument of `New.Space.norm_mul_vacElem_le_one_of_eq_sum` in
`Lib/Weil/Construction/FourierInversion.lean` of [lsernau/grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Weil/Construction/FourierInversion.lean
-/

public section

open NumberField TauCeti.GlobalNumberFields
open scoped NumberField NumberField.AdeleRing

namespace TauCeti.WeilData

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E}
  (W : WeilData Φ) {n : Type*} [Fintype n]
  {Γ₀ : Type*} [LinearOrderedCommMonoidWithZero Γ₀] (v : Valuation ℂ Γ₀)

/-- The factor used to sign a finite translation is a unit for every valuation. -/
@[simp↓] theorem valuation_semichar (a : n → 𝔸ᶠ[E]) : v (W.semichar a : ℂ) = 1 := by
  rw [W.semichar_eq_finiteAdeleAddChar, valuation_finiteAdeleAddChar]

variable [DecidableEq n] {s : n → ℤˣ}

/-- Between finite vectors the adelic Heisenberg phase is a unit for every valuation,
independently of the signature at infinity. -/
@[simp↓] theorem valuation_adelicHeisenbergDatum_finVec_finVec (s : n → ℤˣ) (x a : n → 𝔸ᶠ[E]) :
    v (adelicHeisenbergDatum n (W.j / 2) W.half_j_mem_skewAdjoint s
      (W.finVec x) (W.finVec a) : ℂ) = 1 := by
  simp [W.finVec_apply, dotProduct]

variable {M : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M]
  (ρ : (adelicHeisenbergDatum n (W.j / 2) W.half_j_mem_skewAdjoint s).Representation M)
  (θ : M →ₗ[ℂ] ℂ)

/-- The valuation of the theta value of a finite translate at `x` is the valuation of the
original theta value at `x + a`. This uses theta values `θ (ρ (finVec x) f)`, rather than the
underlying function values of a reproducing-model vector. -/
@[simp↓] theorem valuation_apply_finVec_apply_finVec (f : M) (x a : n → 𝔸ᶠ[E]) :
    v (θ (ρ (W.finVec x) (ρ (W.finVec a) f))) = v (θ (ρ (W.finVec (x + a)) f)) := by
  rw [ρ.apply_apply, ← W.finVec_add, map_smul]
  simp only [smul_eq_mul, map_mul, W.valuation_adelicHeisenbergDatum_finVec_finVec, one_mul]

/-- An unnormalized finite sum of signed Heisenberg translates of a vector with integral
finite-point theta values again has integral finite-point theta values. In particular, if the
sum is a scalar multiple of the vacuum, its finite-point theta values are integral. The
second shift may vary by summand, and there is no restriction on the size of the finite sum. -/
theorem valuation_le_one_of_eq_sum_semichar_smul {ι : Type*} (S : Finset ι)
    (a b : ι → n → 𝔸ᶠ[E]) {f g : M} (hf : ∀ x, v (θ (ρ (W.finVec x) f)) ≤ 1)
    (hg : g = ∑ i ∈ S, (W.semichar (a i) : ℂ) • ρ (W.finVec (a i)) (ρ (W.finVec (b i)) f))
    (x : n → 𝔸ᶠ[E]) : v (θ (ρ (W.finVec x) g)) ≤ 1 := by
  rw [hg, map_sum, map_sum]
  refine v.map_sum_le fun i _ ↦ ?_
  simpa only [map_smul, smul_eq_mul, map_mul, W.valuation_semichar, one_mul,
    W.valuation_apply_finVec_apply_finVec] using hf ((x + a i) + b i)

end TauCeti.WeilData
