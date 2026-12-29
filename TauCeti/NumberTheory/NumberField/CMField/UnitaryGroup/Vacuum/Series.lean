/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Vacuum.Summable
import TauCeti.Analysis.Normed.Module.InfiniteSum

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
coefficients (`rallisSeries_const`). Under bi-invariance of `c` and invariance of `y` under
`K₀ ∩ G_f^A`, right translation by any `k ∈ K_A` commutes with the series
(`rallisSeries_mul_ofFinite_comm`), and in particular fixes the series whenever `k` fixes `y`
(`rallisSeries_mul_ofFinite`).
The moduli are summable when `E` contains roots of `X² + X + 1` and `X² + 1`, `2n < M` and
`|c(r(q))| ≤ [L : L ∩ r(q)⁻¹L]^{-M/2}` on the representatives
(`summable_norm_cosetRep_of_le_vacuumCoeffNorm`).

On bounded functions the series of translates is injective in two cases. If the moduli
`|c(r(q))|` are summable and `Σ_q |c(r(q))| < 2 |c(r(q₀))|` for some coset `q₀`, then
`rallisSeries c A y = 0` forces `y = 0`
(`Summable.eq_zero_of_rallisSeries_eq_zero_of_tsum_lt`). For arbitrary `A`, let `E` contain roots of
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
`New.SiegelWeil.rallisSeries_const`, `New.SiegelWeil.rallisSeries_mul_of_mem_localLevel`), which
descends from the same source.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField NumberField.IsCMField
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

omit hc hy in
/-- **Levels of the series of translates.** Let `c` be invariant on both sides under the integral
elements supported on `A ∪ conj A`, on the elements supported there, and let `y` be fixed by these
integral elements. If `k ∈ K_A` fixes `y`, then `k` fixes `rallisSeries c A y`. No convergence is
assumed. -/
theorem rallisSeries_mul_ofFinite
    (hc_left : ∀ a ∈ integralAdelicUnitaryGroup E ι ⊓ supportedOn E ι (A ∪ conjPlace ⁻¹' A),
      ∀ u ∈ supportedOn E ι (A ∪ conjPlace ⁻¹' A), c (a * u) = c u)
    (hc_right : ∀ u ∈ supportedOn E ι (A ∪ conjPlace ⁻¹' A),
      ∀ a ∈ integralAdelicUnitaryGroup E ι ⊓ supportedOn E ι (A ∪ conjPlace ⁻¹' A),
        c (u * a) = c u)
    (hy : ∀ a ∈ integralAdelicUnitaryGroup E ι ⊓ supportedOn E ι (A ∪ conjPlace ⁻¹' A),
      ∀ g, y (g * adelicUnitaryGroup.ofFinite E s a) = y g)
    {k : finiteAdelicUnitaryGroup E ι} (hk : k ∈ integralOn E ι A)
    (hk_fix : ∀ g, y (g * adelicUnitaryGroup.ofFinite E s k) = y g) (g : adelicUnitaryGroup E s) :
    rallisSeries c A y (g * adelicUnitaryGroup.ofFinite E s k) = rallisSeries c A y g := by
  -- `k = a b` with `a ∈ K₀` supported on `A ∪ conj A` and `b` trivial there; both fix `y`.
  obtain ⟨a, b, ha, hb, rfl⟩ := exists_mul_eq_of_mem_integralOn hk
  have hb_fix g : y (g * adelicUnitaryGroup.ofFinite E s b) = y g := by
    have h := hk_fix (g * adelicUnitaryGroup.ofFinite E s a⁻¹)
    rwa [mul_assoc, ← map_mul, inv_mul_cancel_left, hy _ (inv_mem ha)] at h
  let term (q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A) : ℂ :=
    c (cosetRep q) * y (g * adelicUnitaryGroup.ofFinite E s (cosetRep q))
  -- Translating by `a b` permutes the terms by the action of `a` on the cosets.
  have h_term q : c (cosetRep q) * y (g * adelicUnitaryGroup.ofFinite E s (a * b) *
      adelicUnitaryGroup.ofFinite E s (cosetRep q)) = term (a • q) := by
    set r := cosetRep q with hr
    have hr_supp : r ∈ supportedOn E ι (A ∪ conjPlace ⁻¹' A) := cosetRep_mem_supportedOn q
    have har := mul_mem ha.2 hr_supp
    have h_mk : a • q = ((a * r : finiteAdelicUnitaryGroup E ι) :
        finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A) := by
      rw [← smul_eq_mul, ← MulAction.Quotient.smul_mk, hr, mk_cosetRep]
    have h_comm : b * r = r * b :=
      (commute_of_mem_supportedOn_of_disjoint disjoint_compl_left hb hr_supp).eq
    -- The representative of `a • q` is `a r t` with `t ∈ K₀` supported on `A ∪ conj A`.
    obtain ⟨t, ht, h_rep⟩ : ∃ t ∈ integralAdelicUnitaryGroup E ι ⊓
        supportedOn E ι (A ∪ conjPlace ⁻¹' A), cosetRep (a • q) = a * r * t :=
      ⟨_, by rw [h_mk]; exact inv_mul_cosetRep_mem har, (mul_inv_cancel_left _ _).symm⟩
    have h_shift : y (g * adelicUnitaryGroup.ofFinite E s (a * b) *
        adelicUnitaryGroup.ofFinite E s r) =
        y (g * adelicUnitaryGroup.ofFinite E s (a * r * t)) := calc
      _ = y (g * adelicUnitaryGroup.ofFinite E s (a * r) * adelicUnitaryGroup.ofFinite E s b) := by
        simp only [mul_assoc, ← map_mul, h_comm]
      _ = y (g * adelicUnitaryGroup.ofFinite E s (a * r)) := hb_fix _
      _ = y (g * adelicUnitaryGroup.ofFinite E s (a * r) * adelicUnitaryGroup.ofFinite E s t) :=
        (hy t ht _).symm
      _ = _ := by simp only [map_mul, mul_assoc]
    simp only [term]
    rw [h_rep, hc_right _ har t ht, hc_left a ha r hr_supp, h_shift]
  rw [rallisSeries_def, rallisSeries_def, tsum_congr h_term]
  exact (MulAction.toPerm a).tsum_eq term

omit hc hy in
/-- **Commutation with right translation by `K_A`.** Under the bi-invariance of `c` and invariance
of `y` under `K₀ ∩ G_f^A`, right translation by any `k ∈ K_A` commutes with `rallisSeries c A`. -/
theorem rallisSeries_mul_ofFinite_comm
    (hc_left : ∀ a ∈ integralAdelicUnitaryGroup E ι ⊓ supportedOn E ι (A ∪ conjPlace ⁻¹' A),
      ∀ u ∈ supportedOn E ι (A ∪ conjPlace ⁻¹' A), c (a * u) = c u)
    (hc_right : ∀ u ∈ supportedOn E ι (A ∪ conjPlace ⁻¹' A),
      ∀ a ∈ integralAdelicUnitaryGroup E ι ⊓ supportedOn E ι (A ∪ conjPlace ⁻¹' A),
        c (u * a) = c u)
    (hy : ∀ a ∈ integralAdelicUnitaryGroup E ι ⊓ supportedOn E ι (A ∪ conjPlace ⁻¹' A),
      ∀ g, y (g * adelicUnitaryGroup.ofFinite E s a) = y g)
    {k : finiteAdelicUnitaryGroup E ι} (hk : k ∈ integralOn E ι A)
    (g : adelicUnitaryGroup E s) :
    rallisSeries c A (fun x ↦ y (x * adelicUnitaryGroup.ofFinite E s k)) g =
      rallisSeries c A y (g * adelicUnitaryGroup.ofFinite E s k) := by
  obtain ⟨a, b, ha, hb, rfl⟩ := exists_mul_eq_of_mem_integralOn hk
  have hab : a * b = b * a :=
    (commute_of_mem_supportedOn_of_disjoint disjoint_compl_right ha.2 hb).eq
  have hlhs : rallisSeries c A (fun x ↦ y (x * adelicUnitaryGroup.ofFinite E s (a * b))) g =
      rallisSeries c A y (g * adelicUnitaryGroup.ofFinite E s b) := by
    rw [rallisSeries_def, rallisSeries_def]
    refine tsum_congr fun q ↦ congrArg (c (cosetRep q) * ·) ?_
    have hbr : b * cosetRep q = cosetRep q * b :=
      (commute_of_mem_supportedOn_of_disjoint disjoint_compl_left hb
        (cosetRep_mem_supportedOn q)).eq
    calc y (g * adelicUnitaryGroup.ofFinite E s (cosetRep q) *
            adelicUnitaryGroup.ofFinite E s (a * b))
        = y (g * adelicUnitaryGroup.ofFinite E s b *
            adelicUnitaryGroup.ofFinite E s (cosetRep q) * adelicUnitaryGroup.ofFinite E s a) := by
          simp only [hab, mul_assoc, ← map_mul, hbr]
      _ = y (g * adelicUnitaryGroup.ofFinite E s b *
            adelicUnitaryGroup.ofFinite E s (cosetRep q)) := hy a ha _
  have hrhs : rallisSeries c A y (g * adelicUnitaryGroup.ofFinite E s (a * b)) =
      rallisSeries c A y (g * adelicUnitaryGroup.ofFinite E s b) := by
    rw [hab, map_mul, ← mul_assoc]
    exact rallisSeries_mul_ofFinite hc_left hc_right hy
      (integralAdelicUnitaryGroup_le_integralOn A ha.1) (hy a ha) _
  exact hlhs.trans hrhs.symm

/-- **Small-tail injectivity of the series of translates.** If `Σ_q ‖c(r(q))‖` converges and is
less than `2 ‖c(r(q₀))‖` for some coset `q₀`, `y` is bounded and `rallisSeries c A y = 0`, then
`y = 0`. -/
theorem _root_.Summable.eq_zero_of_rallisSeries_eq_zero_of_tsum_lt
    {q₀ : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A}
    (hc_lt : ∑' q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A, ‖c (cosetRep q)‖ <
      2 * ‖c (cosetRep q₀)‖)
    (hy_zero : rallisSeries c A y = 0) :
    y = 0 :=
  hc.eq_zero_of_hasSum_smul_comp_of_tsum_norm_lt
    (σ := fun q g ↦ g * adelicUnitaryGroup.ofFinite E s (cosetRep q)) hy
    (mul_right_surjective _) hc_lt fun g ↦ by
      simpa [hy_zero] using hasSum_rallisSeries hc hy g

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
  refine hc.eq_zero_of_rallisSeries_eq_zero_of_tsum_lt hy
    (q₀ := ((1 : finiteAdelicUnitaryGroup E ι) : _ ⧸ integralOn E ι A)) ?_ hy_zero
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
      (fun q ↦ hc_le _ (cosetRep_mem_supportedOn_of_subset hBA q)) ?_ hf_zero
    exact (apply_cosetRep_mk (fun u hu k hk ↦
      hc_right u (h_mono hBA hu) k ⟨hk.1, h_mono hBA hk.2⟩) (one_mem _)).trans hc_one'
  · -- Union step: `rallisSeries c (B₁ ∪ B₂) f = rallisSeries c B₁ (rallisSeries c B₂ f)`.
    have hB₁ : B₁ ⊆ A := Set.subset_union_left.trans hB
    have hB₂ : B₂ ⊆ A := Set.subset_union_right.trans hB
    have hdisj' :=
      Function.Involutive.disjoint_union_preimage_union_preimage conjPlace_conjPlace hdisj
    have hc_sum {B : Set (HeightOneSpectrum (𝓞 E))} (hBA : B ⊆ A) :=
      summable_norm_cosetRep_of_le_vacuumCoeffNorm hω hi hM B fun q ↦
        hc_le _ (cosetRep_mem_supportedOn_of_subset hBA q)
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
