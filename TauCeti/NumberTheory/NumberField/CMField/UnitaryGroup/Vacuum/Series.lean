/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Vacuum.Summable

/-!
# The series of translates weighted by vacuum coefficients

For a set `A` of finite places, coefficients `c` on `G_f` and a function `y` on `G(s)`, the series
`rallisSeries c A y g = Σ_{q ∈ G_f/K_A} c(r(q)) · y(g · (1, r(q)))` sums the right translates of
`y` by the representatives `r(q)` of the cosets of the level `K_A` (`cosetRep`). If `E` contains
roots of `X² + X + 1` and `X² + 1`, `2n < M` and `|c| ≤ [L : L ∩ g⁻¹L]^{-M/2}`, then for bounded
`y` the series converges uniformly (`tendstoUniformly_rallisSeries`), is bounded by the sum of the
moduli times `sup |y|` (`norm_rallisSeries_le`) and is continuous for continuous `y`
(`continuous_rallisSeries`); it commutes with left translations (`rallisSeries_comp_mul_left`).

Adapted from grh-lean (https://github.com/lsernau/grh-lean, commit
72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC):
`New.SiegelWeil.rallisSeries`, `New.SiegelWeil.tendstoUniformly_rallisSeries`,
`New.SiegelWeil.norm_rallisSeries_le`, `New.SiegelWeil.continuous_rallisSeries` and
`New.SiegelWeil.rallisSeries_comp_mul_left` of `src/Lib/SiegelWeil/UnramifiedSeries/`.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open scoped NumberField.AdeleRing

namespace TauCeti.finiteAdelicUnitaryGroup

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]
  {s : ι → ℤˣ}

/-- The series `Σ_{q ∈ G_f/K_A} c(r(q)) · y(g · (1, r(q)))` of right translates of `y` by the
representatives `r(q)` of the cosets of `K_A`, weighted by the coefficients `c`. -/
def rallisSeries (c : finiteAdelicUnitaryGroup E ι → ℂ) (A : Set (HeightOneSpectrum (𝓞 E)))
    (y : adelicUnitaryGroup E s → ℂ) (g : adelicUnitaryGroup E s) : ℂ :=
  ∑' q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A,
    c (cosetRep q) * y (g * adelicUnitaryGroup.ofFinite E s (cosetRep q))

/-- The series of translates commutes with left translations: applied to `g' ↦ y (x * g')` and
evaluated at `g`, it is the series of `y` at `x * g`. -/
theorem rallisSeries_comp_mul_left (c : finiteAdelicUnitaryGroup E ι → ℂ)
    (A : Set (HeightOneSpectrum (𝓞 E))) (y : adelicUnitaryGroup E s → ℂ)
    (x g : adelicUnitaryGroup E s) :
    rallisSeries c A (fun g' ↦ y (x * g')) g = rallisSeries c A y (x * g) := by
  simp only [rallisSeries, mul_assoc]

variable {ω i : 𝓞 E} (hω : ω ^ 2 + ω + 1 = 0) (hi : i ^ 2 + 1 = 0) {M : ℕ}
  (hM : 2 * Nat.card ι < M) {c : finiteAdelicUnitaryGroup E ι → ℂ}
  (hc : ∀ g, ‖c g‖ ≤ vacuumCoeffNorm M g) (A : Set (HeightOneSpectrum (𝓞 E)))
include hω hi hM hc

/-- Coefficients bounded by the moduli of the vacuum coefficients are absolutely summable over
the cosets of `K_A`. -/
theorem summable_norm_cosetRep_of_le_vacuumCoeffNorm :
    Summable fun q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A ↦ ‖c (cosetRep q)‖ :=
  (summable_vacuumCoeffNorm_cosetRep hω hi hM A).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    fun _ ↦ hc _

/-- For `y` bounded by `C`, the partial sums of `rallisSeries c A y` over finite sets of cosets
converge to it uniformly. -/
theorem tendstoUniformly_rallisSeries {y : adelicUnitaryGroup E s → ℂ} {C : ℝ}
    (hy : ∀ g, ‖y g‖ ≤ C) :
    TendstoUniformly (fun (Q : Finset (finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A)) g ↦
      ∑ q ∈ Q, c (cosetRep q) * y (g * adelicUnitaryGroup.ofFinite E s (cosetRep q)))
      (rallisSeries c A y) Filter.atTop :=
  tendstoUniformly_tsum ((summable_norm_cosetRep_of_le_vacuumCoeffNorm hω hi hM hc A).mul_right C)
    fun _ _ ↦ norm_mul_le_of_le le_rfl (hy _)

/-- For `y` bounded by `C`, `|rallisSeries c A y| ≤ (Σ_q |c(r(q))|) · C`. -/
theorem norm_rallisSeries_le {y : adelicUnitaryGroup E s → ℂ} {C : ℝ} (hy : ∀ g, ‖y g‖ ≤ C)
    (g : adelicUnitaryGroup E s) :
    ‖rallisSeries c A y g‖ ≤
      (∑' q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A, ‖c (cosetRep q)‖) * C :=
  tsum_of_norm_bounded
    ((summable_norm_cosetRep_of_le_vacuumCoeffNorm hω hi hM hc A).hasSum.mul_right C)
    fun _ ↦ norm_mul_le_of_le le_rfl (hy _)

/-- For `y` continuous and bounded, `rallisSeries c A y` is continuous. -/
theorem continuous_rallisSeries {y : adelicUnitaryGroup E s → ℂ} (hy_cont : Continuous y)
    {C : ℝ} (hy : ∀ g, ‖y g‖ ≤ C) : Continuous (rallisSeries c A y) :=
  (tendstoUniformly_rallisSeries hω hi hM hc A hy).continuous (.of_forall fun _ ↦ by fun_prop)

end TauCeti.finiteAdelicUnitaryGroup
