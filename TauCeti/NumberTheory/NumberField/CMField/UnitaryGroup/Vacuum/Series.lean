/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Vacuum.Summable

/-!
# The series of translates over `G_f/K_A` weighted by coefficients

For a set `A` of finite places, coefficients `c` on `G_f` and a function `y` on `G(s)`, the series
`rallisSeries c A y g = Σ_{q ∈ G_f/K_A} c(r(q)) · y(g · (1, r(q)))` sums the right translates of
`y` by the representatives `r(q)` of the cosets of the level `K_A` (`cosetRep`). If the moduli
`|c(r(q))|` are summable, then for bounded `y` the series converges absolutely and uniformly
(`summable_norm_rallisSeries_term`, `hasSum_rallisSeries`,
`tendstoUniformly_rallisSeries`), is bounded by the sum of the moduli times `sup |y|`
(`norm_rallisSeries_le`) and is continuous for continuous `y` (`continuous_rallisSeries`); it
commutes with left translations (`rallisSeries_comp_mul_left`).
Let `A₂` be disjoint from `A₁ ∪ conj A₁`. On the elements supported on `A₁ ∪ A₂` and its conjugate,
let `c` be right invariant under `K₀` and multiplicative for disjoint supports. If the moduli of `c`
are summable at `A₁ ∪ A₂`, and `y` is bounded and fixed by the elements of `K₀` supported on
`A₁ ∪ A₂` and its conjugate, then the series of `y` at `A₁ ∪ A₂` is the series at `A₁` of its series
at `A₂` (`rallisSeries_union`). On constant functions the series is multiplication by the sum of the
coefficients (`rallisSeries_const`).
The moduli are summable when `E` contains roots of `X² + X + 1` and `X² + 1`, `2n < M` and
`|c(r(q))| ≤ [L : L ∩ r(q)⁻¹L]^{-M/2}` on the representatives
(`summable_norm_cosetRep_of_le_vacuumCoeffNorm`).

With `c` the vacuum coefficient `(b(det g)·Δ(g)^M)⁻¹`, whose modulus is `[L : L ∩ g⁻¹L]^{-M/2}`,
this is the series of translates used in the unramified part of the Rallis inner product formula
in Weil's convergent range:
S. Rallis, *Injectivity properties of liftings associated to Weil representations*, Compositio
Math. 52 (1984); J.-S. Li, *Non-vanishing theorems for the cohomology of certain arithmetic
quotients*, J. Reine Angew. Math. 428 (1992).

Adapted from grh-lean (https://github.com/lsernau/grh-lean, commit
72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC):
`New.SiegelWeil.rallisSeries`, `New.SiegelWeil.tendstoUniformly_rallisSeries`,
`New.SiegelWeil.norm_rallisSeries_le`, `New.SiegelWeil.continuous_rallisSeries` and
`New.SiegelWeil.rallisSeries_comp_mul_left` of `src/Lib/SiegelWeil/UnramifiedSeries/`.
`rallisSeries_union` and `rallisSeries_const` are adapted from
leanprover-community/riemann-hypothesis at bc0e48a9c6,
`src/Lib/SiegelWeil/UnramifiedSeries/RallisSeries.lean` (`New.SiegelWeil.rallisSeries_union`,
`New.SiegelWeil.rallisSeries_const`), which descends from the same source.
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

/-- The defining sum of `rallisSeries`. -/
theorem rallisSeries_def (c : finiteAdelicUnitaryGroup E ι → ℂ)
    (A : Set (HeightOneSpectrum (𝓞 E))) (y : adelicUnitaryGroup E s → ℂ)
    (g : adelicUnitaryGroup E s) :
    rallisSeries c A y g = ∑' q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A,
      c (cosetRep q) * y (g * adelicUnitaryGroup.ofFinite E s (cosetRep q)) := (rfl)

/-- The series of translates at `g` is the sum of `u ↦ c(u) y(g (1, u))` over the cosets of
`K_A`. -/
theorem rallisSeries_eq_cosetSum (c : finiteAdelicUnitaryGroup E ι → ℂ)
    (A : Set (HeightOneSpectrum (𝓞 E))) (y : adelicUnitaryGroup E s → ℂ)
    (g : adelicUnitaryGroup E s) :
    rallisSeries c A y g =
      cosetSum (fun u ↦ c u * y (g * adelicUnitaryGroup.ofFinite E s u)) A := by
  rw [rallisSeries_def, cosetSum_def]

/-- The series of translates of the constant function `a` is the constant
`(∑_q c(r(q))) · a`. -/
@[simp]
theorem rallisSeries_const (c : finiteAdelicUnitaryGroup E ι → ℂ)
    (A : Set (HeightOneSpectrum (𝓞 E))) (a : ℂ) :
    rallisSeries c A (fun _ : adelicUnitaryGroup E s ↦ a) = fun _ ↦ cosetSum c A * a := by
  funext g
  rw [rallisSeries_def, cosetSum_def, tsum_mul_right]

/-- The series of translates commutes with left translations: applied to `g' ↦ y (x * g')` and
evaluated at `g`, it is the series of `y` at `x * g`. -/
@[simp]
theorem rallisSeries_comp_mul_left (c : finiteAdelicUnitaryGroup E ι → ℂ)
    (A : Set (HeightOneSpectrum (𝓞 E))) (y : adelicUnitaryGroup E s → ℂ)
    (x g : adelicUnitaryGroup E s) :
    rallisSeries c A (fun g' ↦ y (x * g')) g = rallisSeries c A y (x * g) := by
  simp only [rallisSeries_def, mul_assoc]

/-- If `E` contains roots of `X² + X + 1` and `X² + 1` and `2n < M`, coefficients bounded on the
representatives by the moduli of the vacuum coefficients are absolutely summable over the cosets
of `K_A`. -/
theorem summable_norm_cosetRep_of_le_vacuumCoeffNorm {ω i : 𝓞 E} (hω : ω ^ 2 + ω + 1 = 0)
    (hi : i ^ 2 + 1 = 0) {M : ℕ} (hM : 2 * Nat.card ι < M) {c : finiteAdelicUnitaryGroup E ι → ℂ}
    (A : Set (HeightOneSpectrum (𝓞 E)))
    (hc : ∀ q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A,
      ‖c (cosetRep q)‖ ≤ vacuumCoeffNorm M (cosetRep q)) :
    Summable fun q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A ↦ ‖c (cosetRep q)‖ :=
  (summable_vacuumCoeffNorm_cosetRep hω hi hM A).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hc

variable {c : finiteAdelicUnitaryGroup E ι → ℂ} {A : Set (HeightOneSpectrum (𝓞 E))}
  (hc : Summable fun q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A ↦ ‖c (cosetRep q)‖)
  {y : adelicUnitaryGroup E s → ℂ} {C : ℝ} (hy : ∀ g, ‖y g‖ ≤ C)
include hc hy

/-- If `Σ_q ‖c(r(q))‖ < ∞` and `y` is bounded, the terms of `rallisSeries c A y g` are absolutely
summable. -/
theorem summable_norm_rallisSeries_term (g : adelicUnitaryGroup E s) :
    Summable fun q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A ↦
      ‖c (cosetRep q) * y (g * adelicUnitaryGroup.ofFinite E s (cosetRep q))‖ :=
  (hc.mul_right C).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun _ ↦ norm_mul_le_of_le le_rfl (hy _)

/-- If `Σ_q ‖c(r(q))‖ < ∞` and `y` is bounded, the terms of `rallisSeries c A y g` sum to it. -/
theorem hasSum_rallisSeries (g : adelicUnitaryGroup E s) :
    HasSum (fun q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A ↦
      c (cosetRep q) * y (g * adelicUnitaryGroup.ofFinite E s (cosetRep q)))
      (rallisSeries c A y g) :=
  (summable_norm_rallisSeries_term hc hy g).of_norm.hasSum

/-- If `Σ_q ‖c(r(q))‖ < ∞` and `y` is bounded by `C`, the partial sums of `rallisSeries c A y`
over finite sets of cosets converge to it uniformly. -/
theorem tendstoUniformly_rallisSeries :
    TendstoUniformly (fun (Q : Finset (finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A)) g ↦
      ∑ q ∈ Q, c (cosetRep q) * y (g * adelicUnitaryGroup.ofFinite E s (cosetRep q)))
      (rallisSeries c A y) Filter.atTop :=
  tendstoUniformly_tsum (hc.mul_right C) fun _ _ ↦ norm_mul_le_of_le le_rfl (hy _)

/-- If `Σ_q ‖c(r(q))‖ < ∞` and `y` is bounded by `C`, then
`|rallisSeries c A y| ≤ (Σ_q |c(r(q))|) · C`. -/
theorem norm_rallisSeries_le (g : adelicUnitaryGroup E s) :
    ‖rallisSeries c A y g‖ ≤
      (∑' q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A, ‖c (cosetRep q)‖) * C :=
  tsum_of_norm_bounded (hc.hasSum.mul_right C) fun _ ↦ norm_mul_le_of_le le_rfl (hy _)

/-- If `Σ_q ‖c(r(q))‖ < ∞` and `y` is continuous and bounded, `rallisSeries c A y` is
continuous. -/
theorem continuous_rallisSeries (hy_cont : Continuous y) : Continuous (rallisSeries c A y) :=
  (tendstoUniformly_rallisSeries hc hy).continuous (.of_forall fun _ ↦ by fun_prop)

omit hc hy in
/-- **Multiplicativity of the series of translates over the places.** Let `A₂` be disjoint from
`A₁ ∪ conj A₁`, and let `∑_q ‖c(r(q))‖ < ∞` over the cosets of the level at `A₁ ∪ A₂`. On the
elements supported on `A₁ ∪ A₂` and its conjugate, let `c` be right invariant under `K₀`, and let
`c(u v) = c(u) c(v)` for `u` supported on `A₁ ∪ conj A₁` and `v` on `A₂ ∪ conj A₂`. If `y` is
bounded and fixed by the elements of `K₀` supported on `A₁ ∪ A₂` and its conjugate, its series at
`A₁ ∪ A₂` is the series at `A₁` of its series at `A₂`. -/
theorem rallisSeries_union {A₁ A₂ : Set (HeightOneSpectrum (𝓞 E))}
    (h : Disjoint (A₁ ∪ conjPlace ⁻¹' A₁) A₂)
    (hc : Summable fun q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι (A₁ ∪ A₂) ↦
      ‖c (cosetRep q)‖)
    (hc_right : ∀ u ∈ supportedOn E ι ((A₁ ∪ A₂) ∪ conjPlace ⁻¹' (A₁ ∪ A₂)),
      ∀ k ∈ integralAdelicUnitaryGroup E ι ⊓
        supportedOn E ι ((A₁ ∪ A₂) ∪ conjPlace ⁻¹' (A₁ ∪ A₂)), c (u * k) = c u)
    (hc_mul : ∀ u ∈ supportedOn E ι (A₁ ∪ conjPlace ⁻¹' A₁),
      ∀ v ∈ supportedOn E ι (A₂ ∪ conjPlace ⁻¹' A₂), c (u * v) = c u * c v)
    (hy : ∀ g, ‖y g‖ ≤ C)
    (hy_fix : ∀ k ∈ integralAdelicUnitaryGroup E ι ⊓
      supportedOn E ι ((A₁ ∪ A₂) ∪ conjPlace ⁻¹' (A₁ ∪ A₂)),
        ∀ g, y (g * adelicUnitaryGroup.ofFinite E s k) = y g) :
    rallisSeries c (A₁ ∪ A₂) y = rallisSeries c A₁ (rallisSeries c A₂ y) := by
  funext g
  rw [rallisSeries_eq_cosetSum, cosetSum_union h
    (fun u hu k hk ↦ by rw [hc_right u hu k hk, map_mul, ← mul_assoc, hy_fix k hk])
    (summable_norm_rallisSeries_term hc hy g).of_norm, rallisSeries_def]
  refine tsum_congr fun q₁ ↦ ?_
  rw [rallisSeries_def, ← tsum_mul_left]
  refine tsum_congr fun q₂ ↦ ?_
  rw [hc_mul _ (cosetRep_mem_supportedOn q₁) _ (cosetRep_mem_supportedOn q₂), map_mul, mul_assoc,
    mul_assoc g]

end TauCeti.finiteAdelicUnitaryGroup
