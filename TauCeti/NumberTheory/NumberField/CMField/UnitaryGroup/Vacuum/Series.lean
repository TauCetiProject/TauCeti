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

On bounded functions the series of translates is injective in two cases. If
`Σ_q |c(r(q))| < 2 |c(r(1))|`, then `rallisSeries c A y = 0` forces `y = 0`
(`eq_zero_of_rallisSeries_eq_zero_of_tsum_lt`). For arbitrary `A`, let `E` contain roots of
`X² + X + 1` and `X² + 1`, let `2n < M`, and on the elements supported on `A ∪ conj A` let
`|c(u)| ≤ [L : L ∩ u⁻¹L]^{-M/2}` and let `c` be multiplicative for disjoint supports, right
invariant under `K₀` and nonzero at `1`; then `rallisSeries c A y = 0` forces `y = 0` for `y` fixed
by the elements of `K₀` supported on `A ∪ conj A` (`eq_zero_of_rallisSeries_eq_zero`).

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
`New.SiegelWeil.eq_zero_of_rallisSeries_eq_zero` is adapted from the same source.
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

omit hc hy in
/-- An element supported off `A ∪ conj A` that fixes `y` fixes `rallisSeries c A y`: it commutes
with the representatives, which are supported on `A ∪ conj A`. -/
theorem rallisSeries_mul_ofFinite_of_mem_supportedOn_compl {k : finiteAdelicUnitaryGroup E ι}
    (hk : k ∈ supportedOn E ι (A ∪ conjPlace ⁻¹' A)ᶜ)
    (hy : ∀ g, y (g * adelicUnitaryGroup.ofFinite E s k) = y g) (g : adelicUnitaryGroup E s) :
    rallisSeries c A y (g * adelicUnitaryGroup.ofFinite E s k) = rallisSeries c A y g := by
  rw [rallisSeries_def, rallisSeries_def]
  refine tsum_congr fun q ↦ ?_
  have h_comm := (commute_of_mem_supportedOn_of_disjoint disjoint_compl_left hk
    (cosetRep_mem_supportedOn q)).eq
  rw [mul_assoc, ← map_mul, h_comm, map_mul, ← mul_assoc, hy]

/-- **Small-tail injectivity of the series of translates.** If `Σ_q ‖c(r(q))‖ < 2 ‖c(r(1))‖`,
`y` is bounded and `rallisSeries c A y = 0`, then `y = 0`. -/
theorem eq_zero_of_rallisSeries_eq_zero_of_tsum_lt
    (hc_lt : ∑' q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A, ‖c (cosetRep q)‖ <
      2 * ‖c (cosetRep ((1 : finiteAdelicUnitaryGroup E ι) :
        finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A))‖)
    (hy_zero : rallisSeries c A y = 0) :
    y = 0 := by
  classical
  -- Split off the trivial coset `q₀` and bound the tail sum `S_tail < ‖c(r(q₀))‖`.
  let q₀ : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A := (1 : finiteAdelicUnitaryGroup E ι)
  let S_tail : ℝ := ∑' q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A,
    if q = q₀ then 0 else ‖c (cosetRep q)‖
  have h_split_norm : ∑' q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A, ‖c (cosetRep q)‖ =
      ‖c (cosetRep q₀)‖ + S_tail := hc.tsum_eq_add_tsum_ite q₀
  have : S_tail < ‖c (cosetRep q₀)‖ := by linarith
  have hS_sum : Summable fun q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A ↦
      if q = q₀ then (0 : ℝ) else ‖c (cosetRep q)‖ :=
    hc.of_nonneg_of_le (fun q ↦ by split_ifs <;> positivity)
      fun q ↦ by split_ifs <;> [exact norm_nonneg _; exact le_rfl]
  have h_bdd : BddAbove (Set.range fun g ↦ ‖y g‖) := ⟨C, by rintro _ ⟨g, rfl⟩; exact hy g⟩
  let M : ℝ := ⨆ g, ‖y g‖
  have hM_nonneg : 0 ≤ M := le_trans (norm_nonneg (y 1)) (le_ciSup h_bdd 1)
  -- Vanishing of the series at `g (1, r(q₀))⁻¹` isolates the trivial-coset term `c(r(q₀)) y(g)`:
  -- with `M = sup ‖y‖`, the tail bound gives `‖c (cosetRep q₀)‖ * ‖y g‖ ≤ S_tail * M`.
  have h_le (g : adelicUnitaryGroup E s) : ‖c (cosetRep q₀)‖ * ‖y g‖ ≤ S_tail * M := by
    let g' := g * (adelicUnitaryGroup.ofFinite E s (cosetRep q₀))⁻¹
    have h0 := congrFun hy_zero g'
    rw [Pi.zero_apply, rallisSeries_def,
      (summable_norm_rallisSeries_term hc hy g').of_norm.tsum_eq_add_tsum_ite q₀,
      inv_mul_cancel_right] at h0
    have h_eq : c (cosetRep q₀) * y g =
        -∑' q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A,
          if q = q₀ then 0
          else c (cosetRep q) * y (g' * adelicUnitaryGroup.ofFinite E s (cosetRep q)) :=
      eq_neg_of_add_eq_zero_left h0
    rw [← norm_mul, h_eq, norm_neg]
    refine tsum_of_norm_bounded (hS_sum.hasSum.mul_right M) fun q ↦ ?_
    split_ifs
    · simp
    · exact norm_mul_le_of_le le_rfl (le_ciSup h_bdd _)
  have hc₀_pos : 0 < ‖c (cosetRep q₀)‖ := by
    have hS_nonneg : 0 ≤ S_tail := tsum_nonneg fun q ↦ by split_ifs <;> positivity
    linarith
  -- Taking the supremum over `g`: since `S_tail < ‖c (cosetRep q₀)‖`, the inequality
  -- `‖c (cosetRep q₀)‖ * M ≤ S_tail * M` with `M ≥ 0` forces `M = 0`, i.e. `y = 0`.
  have hM_le : M ≤ S_tail * M / ‖c (cosetRep q₀)‖ :=
    ciSup_le fun g ↦ (le_div_iff₀ hc₀_pos).2 (by rw [mul_comm]; exact h_le g)
  have hM_zero : M = 0 := by
    have : ‖c (cosetRep q₀)‖ * M ≤ S_tail * M := by
      rwa [le_div_iff₀ hc₀_pos, mul_comm] at hM_le
    nlinarith
  funext g
  exact norm_le_zero_iff.1 (hM_zero ▸ le_ciSup h_bdd g)

omit hc in
/-- The base case of `eq_zero_of_rallisSeries_eq_zero`: injectivity when the moduli of the vacuum
coefficients sum to at most `3/2` over `G_f/K_A` and bound those of `c`, and `c(r(1)) = 1`. -/
private theorem eq_zero_of_rallisSeries_eq_zero_of_tsum_vacuumCoeffNorm_le {M : ℕ}
    (h_sum : Summable fun q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A ↦
      vacuumCoeffNorm M (cosetRep q))
    (h_le : ∑' q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A,
      vacuumCoeffNorm M (cosetRep q) ≤ 3 / 2)
    (hc_le : ∀ q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A,
      ‖c (cosetRep q)‖ ≤ vacuumCoeffNorm M (cosetRep q))
    (hc_one : c (cosetRep ((1 : finiteAdelicUnitaryGroup E ι) :
      finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A)) = 1)
    (hy_zero : rallisSeries c A y = 0) :
    y = 0 := by
  have hc := h_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hc_le
  refine eq_zero_of_rallisSeries_eq_zero_of_tsum_lt hc hy ?_ hy_zero
  rw [hc_one, norm_one]
  linarith [hc.tsum_le_tsum hc_le h_sum]

omit hc hy in
/-- **Injectivity of the series of translates.** Let `E` contain roots `ω` of `X² + X + 1` and
`i` of `X² + 1`, and let `2n < M`. On the elements supported on `A ∪ conj A`, let
`‖c u‖ ≤ vacuumCoeffNorm M u`, let `c` be multiplicative for disjoint supports and right invariant
under `K₀`, and let `c 1 ≠ 0`. If `y` is bounded and fixed by the elements of `K₀` supported on
`A ∪ conj A`, and `rallisSeries c A y = 0`, then `y = 0`. -/
theorem eq_zero_of_rallisSeries_eq_zero {ω i : 𝓞 E} (hω : ω ^ 2 + ω + 1 = 0)
    (hi : i ^ 2 + 1 = 0) {M : ℕ} (hM : 2 * Nat.card ι < M)
    (hc_le : ∀ u ∈ supportedOn E ι (A ∪ conjPlace ⁻¹' A), ‖c u‖ ≤ vacuumCoeffNorm M u)
    (hc_one : c 1 ≠ 0)
    (hc_mul : ∀ {u₁ u₂ : finiteAdelicUnitaryGroup E ι},
      u₁ ∈ supportedOn E ι (A ∪ conjPlace ⁻¹' A) →
      u₂ ∈ supportedOn E ι (A ∪ conjPlace ⁻¹' A) →
      (∀ w, proj E ι w u₁ = 1 ∨ proj E ι w u₂ = 1) → c (u₁ * u₂) = c u₁ * c u₂)
    (hc_right : ∀ u ∈ supportedOn E ι (A ∪ conjPlace ⁻¹' A),
      ∀ k ∈ integralAdelicUnitaryGroup E ι ⊓ supportedOn E ι (A ∪ conjPlace ⁻¹' A),
        c (u * k) = c u)
    (hy : ∀ g, ‖y g‖ ≤ C)
    (hy_inv : ∀ k ∈ integralAdelicUnitaryGroup E ι ⊓ supportedOn E ι (A ∪ conjPlace ⁻¹' A),
      ∀ g, y (g * adelicUnitaryGroup.ofFinite E s k) = y g)
    (hy_zero : rallisSeries c A y = 0) :
    y = 0 := by
  choose π hπ using fun w : HeightOneSpectrum (𝓞 E) ↦ w.valuation_exists_uniformizer E
  have hϖ (w) : Valued.v (π w : adicCompletion E w) = WithZero.exp (-1 : ℤ) := by
    rw [valuedAdicCompletion_eq_valuation', hπ]
  have hc_one' : c 1 = 1 := by
    have h := hc_mul (one_mem _) (one_mem _) fun _ ↦ .inl (map_one _)
    rwa [mul_one, left_eq_mul₀ hc_one] at h
  have h_mono {B B' : Set (HeightOneSpectrum (𝓞 E))} (h : B ⊆ B') :
      supportedOn E ι (B ∪ conjPlace ⁻¹' B) ≤ supportedOn E ι (B' ∪ conjPlace ⁻¹' B') :=
    supportedOn_mono (Set.union_subset_union h (Set.preimage_mono h))
  -- Induct on `B ⊆ A` via `induction_on_stepWeight`.
  let motive (B : Set (HeightOneSpectrum (𝓞 E))) : Prop := B ⊆ A →
    ∀ (f : adelicUnitaryGroup E s → ℂ), (∃ D, ∀ g, ‖f g‖ ≤ D) →
      (∀ k ∈ integralAdelicUnitaryGroup E ι ⊓ supportedOn E ι (B ∪ conjPlace ⁻¹' B),
        ∀ g, f (g * adelicUnitaryGroup.ofFinite E s k) = f g) →
      rallisSeries c B f = 0 → f = 0
  suffices h_ind : motive A from h_ind subset_rfl y ⟨C, hy⟩ hy_inv hy_zero
  refine induction_on_stepWeight ι A hM hϖ hω hi (motive := motive)
    (fun B hB hBA f ⟨D, hD⟩ _ hf_zero ↦ ?_)
    (fun B₁ B₂ hdisj h₁ h₂ hB f ⟨D, hD⟩ hf_inv hf_zero ↦ ?_)
  · -- Base case: the step weights on `B ∪ conj B` add up to at most `1/3`.
    obtain ⟨h_sum, h_le⟩ :=
      summable_and_tsum_vacuumCoeffNorm_cosetRep_le_of_roots hω hi (fun w _ ↦ hϖ w) hB
    refine eq_zero_of_rallisSeries_eq_zero_of_tsum_vacuumCoeffNorm_le hD h_sum h_le
      (fun q ↦ hc_le _ (h_mono hBA (cosetRep_mem_supportedOn q))) ?_ hf_zero
    simpa [hc_one'] using hc_right 1 (one_mem _) _
      ⟨(cosetRep_mem_integralAdelicUnitaryGroup_iff _).2 rfl,
        h_mono hBA (cosetRep_mem_supportedOn _)⟩
  · -- Union step: `rallisSeries c (B₁ ∪ B₂) f = rallisSeries c B₁ (rallisSeries c B₂ f)`.
    have hB₁ : B₁ ⊆ A := Set.subset_union_left.trans hB
    have hB₂ : B₂ ⊆ A := Set.subset_union_right.trans hB
    have hdisj' :=
      Function.Involutive.disjoint_union_preimage_union_preimage conjPlace_conjPlace hdisj
    have hc_sum {B : Set (HeightOneSpectrum (𝓞 E))} (hBA : B ⊆ A) :=
      summable_norm_cosetRep_of_le_vacuumCoeffNorm hω hi hM B fun q ↦
        hc_le _ (h_mono hBA (cosetRep_mem_supportedOn q))
    rw [rallisSeries_union hdisj (hc_sum hB)
      (fun u hu k hk ↦ hc_right u (h_mono hB hu) k ⟨hk.1, h_mono hB hk.2⟩)
      (fun u hu v hv ↦ hc_mul (h_mono hB₁ hu) (h_mono hB₂ hv) fun w ↦
        or_iff_not_imp_left.2 fun hw ↦ mem_supportedOn_iff.1 hv w <| Set.disjoint_left.1 hdisj' <|
          not_not.1 fun h ↦ hw (mem_supportedOn_iff.1 hu w h)) hD hf_inv] at hf_zero
    refine h₂ hB₂ f ⟨D, hD⟩ (fun k hk ↦ hf_inv k ⟨hk.1, h_mono Set.subset_union_right hk.2⟩)
      (h₁ hB₁ _ ⟨_, norm_rallisSeries_le (hc_sum hB₂) hD⟩ (fun k hk ↦ ?_) hf_zero)
    exact rallisSeries_mul_ofFinite_of_mem_supportedOn_compl
      (supportedOn_mono hdisj'.subset_compl_right hk.2)
      (hf_inv k ⟨hk.1, h_mono Set.subset_union_left hk.2⟩)

end TauCeti.finiteAdelicUnitaryGroup
