/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AutomorphicFunction.FormOfType
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AutomorphicFunction.Petersson
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Vacuum.Summable
import Mathlib.MeasureTheory.Integral.DominatedConvergence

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

This file also establishes the further properties of `rallisSeries`:
* **Right invariance** (`rallisSeries_mul_ofFinite_of_mem`): when `c` is bi-invariant under
  `K₀ ∩ G_f^A` on `G_f^A` and `K₀ ∩ G_f^A ≤ J ≤ K_A`, `rallisSeries c A` preserves right
  `J`-invariance.
* **Termwise integration and Petersson product** (`hasSum_integral_mul_rallisSeries`,
  `hasSum_petersson_rallisSeries`): for any measure `ν` on `G(s)`, integrable `y'` and bounded
  measurable `y`, `Σ_q c(r(q)) · ⟨y', R(x · (1, r(q))) y⟩ = ⟨y', R(x) (rallisSeries c A y)⟩`.
* **Archimedean convolution and forms of type `e`** (`infiniteConv_rallisSeries`,
  `rallisSeriesAutomorphic`, `rallisSeriesAutomorphic_mem_formsOfType`,
  `rallisSeriesAutomorphic_mem_formsOfTypeOfLevel`): `rallisSeries c A` commutes with real
  convolution and preserves forms of type `e` of level `J` for `K₀ ∩ G_f^A ≤ J ≤ K_A`.
* **Multiplicativity** (`rallisSeries_union`): for `A₂` disjoint from `A₁ ∪ conj A₁`,
  `rallisSeries c (A₁ ∪ A₂) y = rallisSeries c A₁ (rallisSeries c A₂ y)`.
* **Injectivity** (`eq_zero_of_rallisSeries_eq_zero_of_tsum_lt`, `eq_zero_of_rallisSeries_eq_zero`):
  when `Σ_q ‖c(r(q))‖ < 2 ‖c(r(1))‖`, and hence for arbitrary `A` when `E` contains roots of
  `X² + X + 1` and `X² + 1`, `2n < M`, `‖c‖ ≤ vacuumCoeffNorm M` on `G_f^A`, `3/4 < ‖c 1‖` and
  `c` is multiplicative on disjoint supports and right-invariant under `K₀ ∩ G_f^A`,
  `rallisSeries c A y = 0` forces `y = 0` on bounded functions fixed by `K₀ ∩ G_f^A`.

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
`New.SiegelWeil.hasSum_petersson_rallisSeries`, `New.SiegelWeil.exists_form_eq_rallisSeries`
and `New.SiegelWeil.eq_zero_of_rallisSeries_eq_zero` are adapted from the same source.
`rallisSeries_union` and `rallisSeries_const` are adapted from
leanprover-community/riemann-hypothesis at bc0e48a9c6,
`src/Lib/SiegelWeil/UnramifiedSeries/RallisSeries.lean` (`New.SiegelWeil.rallisSeries_union`,
`New.SiegelWeil.rallisSeries_const`), which descends from the same source. (feat(UnitaryGroup/Vacuum): forms, Petersson exchange, multiplicativity and injectivity of rallisSeries)
-/

public section
noncomputable section

open BoundedContinuousFunction IsDedekindDomain IsDedekindDomain.HeightOneSpectrum MeasureTheory
  NumberField
open scoped ComplexConjugate ENNReal NumberField.AdeleRing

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
/-! ### Right invariance -/

omit hc hy in
/-- **Right invariance of the series of translates.** Suppose `K₀ ∩ G_f^A ≤ J ≤ K_A`, `c` is
bi-invariant under `K₀ ∩ G_f^A` on `G_f^A`, and `y` is right invariant under `J`. Then
`rallisSeries c A y` is right invariant under `J`. -/
theorem rallisSeries_mul_ofFinite_of_mem
    (hc_left : ∀ k ∈ integralAdelicUnitaryGroup E ι ⊓ supportedOn E ι (A ∪ conjPlace ⁻¹' A),
      ∀ u ∈ supportedOn E ι (A ∪ conjPlace ⁻¹' A), c (k * u) = c u)
    (hc_right : ∀ k ∈ integralAdelicUnitaryGroup E ι ⊓ supportedOn E ι (A ∪ conjPlace ⁻¹' A),
      ∀ u ∈ supportedOn E ι (A ∪ conjPlace ⁻¹' A), c (u * k) = c u)
    {J : Subgroup (finiteAdelicUnitaryGroup E ι)}
    (hJ₁ : integralAdelicUnitaryGroup E ι ⊓ supportedOn E ι (A ∪ conjPlace ⁻¹' A) ≤ J)
    (hJ₂ : J ≤ integralOn E ι A)
    (hy_inv : ∀ j ∈ J, ∀ g, y (g * adelicUnitaryGroup.ofFinite E s j) = y g)
    {j : finiteAdelicUnitaryGroup E ι} (hj : j ∈ J) (g : adelicUnitaryGroup E s) :
    rallisSeries c A y (g * adelicUnitaryGroup.ofFinite E s j) = rallisSeries c A y g := by
  set S := A ∪ conjPlace ⁻¹' A
  have hS : conjPlace ⁻¹' S = S := Function.Involutive.preimage_union_preimage conjPlace_conjPlace A
  -- Decompose `j = j_A * j_c` along `S` and `Sᶜ`; both factors lie in `J`.
  let jA := cut E ι S hS j
  let jc := cut E ι Sᶜ (by rw [Set.preimage_compl, hS]) j
  have hjA_mem : jA ∈ integralAdelicUnitaryGroup E ι ⊓ supportedOn E ι S :=
    ⟨(cut_mem_integralAdelicUnitaryGroup_iff_mem_integralOn hS).2
      (by rw [integralOn_union_preimage_conjPlace]; exact hJ₂ hj), cut_mem_supportedOn hS j⟩
  have hjc_J : jc ∈ J := by
    have : jc = jA⁻¹ * j := eq_inv_mul_of_mul_eq (cut_mul_cut_compl hS j)
    rw [this]; exact mul_mem (inv_mem (hJ₁ hjA_mem)) hj
  -- Each term at `q` equals the term at `jA • q`, which permutes `G_f / K_A`.
  rw [rallisSeries_def, rallisSeries_def]
  conv_rhs => rw [← (MulAction.toPerm jA).tsum_eq]
  refine tsum_congr fun q ↦ ?_
  have hcomm : jc * cosetRep q = cosetRep q * jc :=
    (commute_of_mem_supportedOn_of_disjoint disjoint_compl_left (cut_mem_supportedOn _ j)
      (cosetRep_mem_supportedOn q)).eq
  have hu_supp : jA * cosetRep q ∈ supportedOn E ι S :=
    mul_mem hjA_mem.2 (cosetRep_mem_supportedOn q)
  have hmk : ((jA * cosetRep q : finiteAdelicUnitaryGroup E ι) :
      finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A) = jA • q := by
    rw [← smul_eq_mul, ← MulAction.Quotient.smul_mk, mk_cosetRep]
  have hk_mem : (jA * cosetRep q)⁻¹ * cosetRep (jA • q) ∈
      integralAdelicUnitaryGroup E ι ⊓ supportedOn E ι S := by
    rw [← hmk]; exact inv_mul_cosetRep_mem hu_supp
  have hrep : cosetRep (jA • q) = (jA * cosetRep q) * ((jA * cosetRep q)⁻¹ * cosetRep (jA • q)) :=
    (mul_inv_cancel_left _ _).symm
  have hc_eq : c (cosetRep (jA • q)) = c (cosetRep q) := by
    rw [hrep, hc_right _ hk_mem _ hu_supp, hc_left _ hjA_mem _ (cosetRep_mem_supportedOn q)]
  have hy_eq : y (g * adelicUnitaryGroup.ofFinite E s j *
      adelicUnitaryGroup.ofFinite E s (cosetRep q)) =
      y (g * adelicUnitaryGroup.ofFinite E s (cosetRep (jA • q))) := by
    rw [mul_assoc, ← map_mul, ← cut_mul_cut_compl hS j, mul_assoc jA jc, hcomm, ← mul_assoc jA,
      map_mul, ← mul_assoc, hy_inv jc hjc_J]
    conv_rhs => rw [hrep, map_mul, ← mul_assoc, hy_inv _ (hJ₁ hk_mem)]
  simp only [MulAction.toPerm_apply, hc_eq, hy_eq]

/-! ### Integration, Petersson product and archimedean convolution -/

/-- **Termwise integration against the series of translates.** For any measure space `(α, μ)`,
integrable weight `h : α → ℂ`, map `φ : α → G(s)` such that each translate
`a ↦ y (φ a * (1, r(q)))` is a.e. strongly measurable, bounded `y`, and summable `‖c(r(q))‖`,
`∫ a, h a * rallisSeries c A y (φ a) ∂μ` is the sum of
`c(r(q)) * ∫ a, h a * y (φ a * (1, r(q))) ∂μ`. -/
theorem hasSum_integral_mul_rallisSeries {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {h : α → ℂ} (hh : Integrable h μ) {φ : α → adelicUnitaryGroup E s}
    (hφ : ∀ q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A,
      AEStronglyMeasurable (fun a ↦ y (φ a * adelicUnitaryGroup.ofFinite E s (cosetRep q))) μ) :
    HasSum
      (fun q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A ↦
        c (cosetRep q) * ∫ a, h a * y (φ a * adelicUnitaryGroup.ofFinite E s (cosetRep q)) ∂μ)
      (∫ a, h a * rallisSeries c A y (φ a) ∂μ) := by
  let supp := Function.support fun q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A ↦
    ‖c (cosetRep q)‖
  have : Countable supp := hc.countable_support.to_subtype
  let f (q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A) (a : α) : ℂ :=
    h a * (c (cosetRep q) * y (φ a * adelicUnitaryGroup.ofFinite E s (cosetRep q)))
  have hf_bound (q) (a) : ‖f q a‖ ≤ ‖h a‖ * (‖c (cosetRep q)‖ * C) := by
    simp only [f, norm_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hy _) (norm_nonneg _))
      (norm_nonneg _)
  have hf_int (q : supp) : Integrable (f q.val) μ :=
    (hh.norm.mul_const (‖c (cosetRep q.val)‖ * C)).mono'
      (hh.aestronglyMeasurable.mul (aestronglyMeasurable_const.mul (hφ q.val)))
      (.of_forall (hf_bound q.val))
  have hf_sum : Summable fun q : supp ↦ ∫ a, ‖f q.val a‖ ∂μ :=
    (((hc.subtype (· ∈ supp)).mul_right C).mul_left (∫ a, ‖h a‖ ∂μ)).of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun q ↦ by
        rw [← integral_mul_const]
        exact integral_mono (hf_int q).norm (hh.norm.mul_const _) (hf_bound q.val)
  have h_sub := hasSum_integral_of_summable_integral_norm hf_int hf_sum
  have h_supp : Function.support (fun q ↦ c (cosetRep q) *
      ∫ a, h a * y (φ a * adelicUnitaryGroup.ofFinite E s (cosetRep q)) ∂μ) ⊆ supp :=
    fun q hq hzero ↦ hq (by simp [norm_eq_zero.1 hzero])
  rw [← hasSum_subtype_iff_of_support_subset h_supp]
  convert h_sub using 1
  · funext q
    simp only [Function.comp_apply, f, mul_left_comm (h _) (c _), integral_const_mul]
  · refine integral_congr_ae (.of_forall fun a ↦ ?_)
    dsimp only
    rw [rallisSeries_def, ← tsum_mul_left]
    have h_supp_a : Function.support (fun q ↦ f q a) ⊆ supp := fun q hq hzero ↦
      hq (by simp [f, norm_eq_zero.1 hzero])
    exact (tsum_subtype_eq_of_support_subset h_supp_a).symm

/-- **Termwise Petersson product of the series of translates.** For any measure `ν` on `G(s)`,
an integrable function `y'`, a bounded measurable function `y`, summable `‖c(r(q))‖`, and
`x ∈ G(s)`, the Petersson product `⟨y', R(x) (rallisSeries c A y)⟩` is the sum of
`c(r(q)) · ⟨y', R(x · (1, r(q))) y⟩`. -/
theorem hasSum_petersson_rallisSeries [MeasurableSpace (adelicUnitaryGroup E s)]
    [MeasurableMul₂ (adelicUnitaryGroup E s)] (ν : Measure (adelicUnitaryGroup E s))
    {y' : adelicUnitaryGroup E s → ℂ} (hy' : Integrable y' ν) (hy_meas : Measurable y)
    (x : adelicUnitaryGroup E s) :
    HasSum
      (fun q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A ↦
        c (cosetRep q) * adelicUnitaryGroup.petersson ν y'
          (fun g ↦ y (g * x * adelicUnitaryGroup.ofFinite E s (cosetRep q))))
      (adelicUnitaryGroup.petersson ν y' (fun g ↦ rallisSeries c A y (g * x))) := by
  simpa only [adelicUnitaryGroup.petersson_def] using
    hasSum_integral_mul_rallisSeries hc hy (h := fun g ↦ conj (y' g))
      (Complex.conjCLE.toContinuousLinearMap.integrable_comp hy') (φ := fun g ↦ g * x)
      fun _ ↦ (hy_meas.comp ((measurable_id.mul_const x).mul_const _)).aestronglyMeasurable

/-- **Archimedean convolution commutes with the series of translates.** For any measure `μ` on
`G_∞(s)`, an integrable kernel `k`, a bounded continuous function `y`, and summable `‖c(r(q))‖`,
`R(k) (rallisSeries c A y) = rallisSeries c A (R(k) y)`. -/
theorem infiniteConv_rallisSeries [MeasurableSpace (infiniteAdelicUnitaryGroup E s)]
    [OpensMeasurableSpace (infiniteAdelicUnitaryGroup E s)]
    {μ : Measure (infiniteAdelicUnitaryGroup E s)} {k : infiniteAdelicUnitaryGroup E s → ℂ}
    (hk : Integrable k μ) (hy_cont : Continuous y) (g : adelicUnitaryGroup E s) :
    adelicUnitaryGroup.infiniteConv μ k (rallisSeries c A y) g =
      rallisSeries c A (adelicUnitaryGroup.infiniteConv μ k y) g := by
  have h := (hasSum_integral_mul_rallisSeries hc hy hk
    (φ := fun z ↦ g * adelicUnitaryGroup.ofInfinite E s z) fun _ ↦
      (hy_cont.comp ((continuous_const.mul (adelicUnitaryGroup.continuous_ofInfinite s)).mul
        continuous_const)).aestronglyMeasurable).tsum_eq
  rw [adelicUnitaryGroup.infiniteConv_apply, rallisSeries_def, ← h]
  refine tsum_congr fun q ↦ ?_
  simp only [adelicUnitaryGroup.infiniteConv_apply, mul_assoc,
    adelicUnitaryGroup.ofInfinite_mul_ofFinite]

/-! ### Bounded automorphic functions and forms of type `e` -/

omit hy in
/-- **The series of translates on a bounded automorphic function.** If `‖c(r(q))‖` is summable,
`c` is bi-invariant under `K₀ ∩ G_f^A` on `G_f^A`, and `F` is a bounded automorphic function on `V`
fixed by `K₀ ∩ G_f^A`, then `rallisSeries c A F` is a bounded automorphic function on `V`. -/
def rallisSeriesAutomorphic (V : FramedHermitianSpace E s)
    (hc_left : ∀ k ∈ integralAdelicUnitaryGroup E ι ⊓ supportedOn E ι (A ∪ conjPlace ⁻¹' A),
      ∀ u ∈ supportedOn E ι (A ∪ conjPlace ⁻¹' A), c (k * u) = c u)
    (hc_right : ∀ k ∈ integralAdelicUnitaryGroup E ι ⊓ supportedOn E ι (A ∪ conjPlace ⁻¹' A),
      ∀ u ∈ supportedOn E ι (A ∪ conjPlace ⁻¹' A), c (u * k) = c u)
    (F : V.BoundedAutomorphicFunction)
    (hF_inv : ∀ k ∈ integralAdelicUnitaryGroup E ι ⊓ supportedOn E ι (A ∪ conjPlace ⁻¹' A),
      ∀ g, F (g * adelicUnitaryGroup.ofFinite E s k) = F g) :
    V.BoundedAutomorphicFunction := by
  let K₀_F := F.exists_openSubgroup.choose
  have hK₀_F := F.exists_openSubgroup.choose_spec
  let KA_open : OpenSubgroup (finiteAdelicUnitaryGroup E ι) :=
    ⟨integralOn E ι A, isOpen_integralOn A⟩
  let K_open : OpenSubgroup (finiteAdelicUnitaryGroup E ι) := K₀_F ⊓ KA_open
  let J : Subgroup (finiteAdelicUnitaryGroup E ι) :=
    (integralAdelicUnitaryGroup E ι ⊓ supportedOn E ι (A ∪ conjPlace ⁻¹' A)) ⊔ K_open.toSubgroup
  have hJ_le : J ≤ integralOn E ι A :=
    sup_le (inf_le_left.trans (integralAdelicUnitaryGroup_le_integralOn A)) inf_le_right
  let stab : Subgroup (finiteAdelicUnitaryGroup E ι) :=
    { carrier := {j | ∀ g, F (g * adelicUnitaryGroup.ofFinite E s j) = F g}
      mul_mem' := fun ha hb g ↦ by
        rw [map_mul (adelicUnitaryGroup.ofFinite E s), ← mul_assoc, hb, ha]
      one_mem' := fun g ↦ by simp
      inv_mem' := fun {a} ha g ↦ by
        have := ha (g * adelicUnitaryGroup.ofFinite E s a⁻¹)
        simpa [mul_assoc, ← map_mul (adelicUnitaryGroup.ofFinite E s)] using this.symm }
  have hF_J₁ : integralAdelicUnitaryGroup E ι ⊓ supportedOn E ι (A ∪ conjPlace ⁻¹' A) ≤ stab :=
    fun k hk ↦ hF_inv k hk
  have hF_J₂ : K_open.toSubgroup ≤ stab := fun k hk ↦ hK₀_F k hk.1
  have hF_J : ∀ j ∈ J, ∀ g, F (g * adelicUnitaryGroup.ofFinite E s j) = F g :=
    sup_le hF_J₁ hF_J₂
  exact FramedHermitianSpace.BoundedAutomorphicFunction.ofFunction V (rallisSeries c A F)
    (continuous_rallisSeries hc F.val.norm_coe_le_norm F.continuous)
    ((∑' q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A, ‖c (cosetRep q)‖) * ‖F.val‖)
    (norm_rallisSeries_le hc F.val.norm_coe_le_norm)
    (fun γ hγ g ↦ by
      rw [← rallisSeries_comp_mul_left]
      exact congrArg (rallisSeries c A · g) (funext fun x ↦ F.rationalPoint_mul hγ x))
    K_open
    (fun k hk g ↦ rallisSeries_mul_ofFinite_of_mem hc_left hc_right le_sup_left hJ_le hF_J
      (Subgroup.mem_sup_right hk) g)

omit hy in
/-- The underlying function of `rallisSeriesAutomorphic` is `rallisSeries c A F`. -/
@[simp]
theorem coe_rallisSeriesAutomorphic (V : FramedHermitianSpace E s)
    (hc_left : ∀ k ∈ integralAdelicUnitaryGroup E ι ⊓ supportedOn E ι (A ∪ conjPlace ⁻¹' A),
      ∀ u ∈ supportedOn E ι (A ∪ conjPlace ⁻¹' A), c (k * u) = c u)
    (hc_right : ∀ k ∈ integralAdelicUnitaryGroup E ι ⊓ supportedOn E ι (A ∪ conjPlace ⁻¹' A),
      ∀ u ∈ supportedOn E ι (A ∪ conjPlace ⁻¹' A), c (u * k) = c u)
    (F : V.BoundedAutomorphicFunction)
    (hF_inv : ∀ k ∈ integralAdelicUnitaryGroup E ι ⊓ supportedOn E ι (A ∪ conjPlace ⁻¹' A),
      ∀ g, F (g * adelicUnitaryGroup.ofFinite E s k) = F g) :
    (rallisSeriesAutomorphic hc V hc_left hc_right F hF_inv : adelicUnitaryGroup E s → ℂ) =
      rallisSeries c A F := by
  funext g
  simp [rallisSeriesAutomorphic]

omit hy in
/-- **Preservation of forms of type `e`.** If `F` is a form of type `e` fixed by `K₀ ∩ G_f^A`,
then `rallisSeriesAutomorphic` produces a form of type `e`. -/
theorem rallisSeriesAutomorphic_mem_formsOfType (V : FramedHermitianSpace E s)
    [MeasurableSpace (infiniteAdelicUnitaryGroup E s)]
    [OpensMeasurableSpace (infiniteAdelicUnitaryGroup E s)]
    (μ : Measure (infiniteAdelicUnitaryGroup E s)) (e : infiniteAdelicUnitaryGroup E s → ℂ)
    (hc_left : ∀ k ∈ integralAdelicUnitaryGroup E ι ⊓ supportedOn E ι (A ∪ conjPlace ⁻¹' A),
      ∀ u ∈ supportedOn E ι (A ∪ conjPlace ⁻¹' A), c (k * u) = c u)
    (hc_right : ∀ k ∈ integralAdelicUnitaryGroup E ι ⊓ supportedOn E ι (A ∪ conjPlace ⁻¹' A),
      ∀ u ∈ supportedOn E ι (A ∪ conjPlace ⁻¹' A), c (u * k) = c u)
    {F : V.BoundedAutomorphicFunction}
    (hF_inv : ∀ k ∈ integralAdelicUnitaryGroup E ι ⊓ supportedOn E ι (A ∪ conjPlace ⁻¹' A),
      ∀ g, F (g * adelicUnitaryGroup.ofFinite E s k) = F g)
    (hF : F ∈ V.formsOfType μ e) :
    rallisSeriesAutomorphic hc V hc_left hc_right F hF_inv ∈ V.formsOfType μ e := by
  refine (V.mem_formsOfType_iff _).2 fun he g ↦ ?_
  rw [coe_rallisSeriesAutomorphic, infiniteConv_rallisSeries hc F.val.norm_coe_le_norm he
    F.continuous]
  exact congrArg (rallisSeries c A · g) (funext fun x ↦ (V.mem_formsOfType_iff F).1 hF he x)

omit hy in
/-- **Preservation of forms of type `e` and level `J`.** If `K₀ ∩ G_f^A ≤ J ≤ K_A` and `F` is a
form of type `e` fixed by `J`, then `rallisSeriesAutomorphic` produces a form of type `e` fixed by
`J`. -/
theorem rallisSeriesAutomorphic_mem_formsOfTypeOfLevel (V : FramedHermitianSpace E s)
    [MeasurableSpace (infiniteAdelicUnitaryGroup E s)]
    [OpensMeasurableSpace (infiniteAdelicUnitaryGroup E s)]
    (μ : Measure (infiniteAdelicUnitaryGroup E s)) (e : infiniteAdelicUnitaryGroup E s → ℂ)
    (hc_left : ∀ k ∈ integralAdelicUnitaryGroup E ι ⊓ supportedOn E ι (A ∪ conjPlace ⁻¹' A),
      ∀ u ∈ supportedOn E ι (A ∪ conjPlace ⁻¹' A), c (k * u) = c u)
    (hc_right : ∀ k ∈ integralAdelicUnitaryGroup E ι ⊓ supportedOn E ι (A ∪ conjPlace ⁻¹' A),
      ∀ u ∈ supportedOn E ι (A ∪ conjPlace ⁻¹' A), c (u * k) = c u)
    {J : Subgroup (finiteAdelicUnitaryGroup E ι)}
    (hJ₁ : integralAdelicUnitaryGroup E ι ⊓ supportedOn E ι (A ∪ conjPlace ⁻¹' A) ≤ J)
    (hJ₂ : J ≤ integralOn E ι A) {F : V.BoundedAutomorphicFunction}
    (hF : F ∈ V.formsOfTypeOfLevel μ e J) :
    rallisSeriesAutomorphic hc V hc_left hc_right F
        (fun k hk g ↦ ((V.mem_formsOfTypeOfLevel_iff J F).1 hF).2 k (hJ₁ hk) g) ∈
      V.formsOfTypeOfLevel μ e J := by
  obtain ⟨hF_form, hF_J⟩ := (V.mem_formsOfTypeOfLevel_iff J F).1 hF
  refine (V.mem_formsOfTypeOfLevel_iff J _).2
    ⟨rallisSeriesAutomorphic_mem_formsOfType hc V μ e hc_left hc_right _ hF_form, fun j hj g ↦ ?_⟩
  rw [coe_rallisSeriesAutomorphic]
  exact rallisSeries_mul_ofFinite_of_mem hc_left hc_right hJ₁ hJ₂ hF_J hj g

/-- **Small-tail injectivity of the series of translates.** If `Σ_q ‖c(r(q))‖ < 2 ‖c(r(1))‖`,
`y` is bounded and fixed by `K₀ ∩ G_f^A`, and `rallisSeries c A y = 0`, then `y = 0`. -/
theorem eq_zero_of_rallisSeries_eq_zero_of_tsum_lt
    (hc_lt : ∑' q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A, ‖c (cosetRep q)‖ <
      2 * ‖c (cosetRep ((1 : finiteAdelicUnitaryGroup E ι) :
        finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A))‖)
    (hy_inv : ∀ k ∈ integralAdelicUnitaryGroup E ι ⊓ supportedOn E ι (A ∪ conjPlace ⁻¹' A),
      ∀ g, y (g * adelicUnitaryGroup.ofFinite E s k) = y g)
    (hy_zero : rallisSeries c A y = 0) :
    y = 0 := by
  classical
  -- Split off the trivial coset `q₀` and bound the tail sum `S_tail < ‖c(r(q₀))‖`.
  let q₀ : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A := (1 : finiteAdelicUnitaryGroup E ι)
  have hq₀_mem : cosetRep q₀ ∈ integralAdelicUnitaryGroup E ι ⊓
      supportedOn E ι (A ∪ conjPlace ⁻¹' A) :=
    ⟨(cosetRep_mem_integralAdelicUnitaryGroup_iff q₀).2 rfl, cosetRep_mem_supportedOn q₀⟩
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
  have h_le (g : adelicUnitaryGroup E s) : ‖c (cosetRep q₀)‖ * ‖y g‖ ≤ S_tail * M := by
    have h0 := congrFun hy_zero g
    rw [Pi.zero_apply, rallisSeries_def,
      (summable_norm_rallisSeries_term hc hy g).of_norm.tsum_eq_add_tsum_ite q₀,
      hy_inv _ hq₀_mem] at h0
    have h_eq : c (cosetRep q₀) * y g =
        -∑' q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A,
          if q = q₀ then 0
          else c (cosetRep q) * y (g * adelicUnitaryGroup.ofFinite E s (cosetRep q)) :=
      eq_neg_of_add_eq_zero_left h0
    rw [← norm_mul, h_eq, norm_neg]
    refine tsum_of_norm_bounded (hS_sum.hasSum.mul_right M) fun q ↦ ?_
    split_ifs
    · simp
    · exact norm_mul_le_of_le le_rfl (le_ciSup h_bdd _)
  have hc₀_pos : 0 < ‖c (cosetRep q₀)‖ := by
    have hS_nonneg : 0 ≤ S_tail := tsum_nonneg fun q ↦ by split_ifs <;> positivity
    linarith
  have hM_le : M ≤ S_tail * M / ‖c (cosetRep q₀)‖ :=
    ciSup_le fun g ↦ (le_div_iff₀ hc₀_pos).2 (by rw [mul_comm]; exact h_le g)
  have hM_zero : M = 0 := by
    have : ‖c (cosetRep q₀)‖ * M ≤ S_tail * M := by
      rwa [le_div_iff₀ hc₀_pos, mul_comm] at hM_le
    nlinarith
  funext g
  exact norm_le_zero_iff.1 (hM_zero ▸ le_ciSup h_bdd g)

omit hc hy in
/-- **Injectivity of the series of translates.** Let `E` contain roots `ω` of `X² + X + 1` and
`i` of `X² + 1`, and let `2n < M`. Suppose `c` satisfies `‖c u‖ ≤ vacuumCoeffNorm M u` on `G_f^A`,
`3/4 < ‖c 1‖`, multiplicativity on disjoint-support pairs in `G_f^A`, and right invariance under
`K₀ ∩ G_f^A` on `G_f^A`. If `y` is bounded and fixed by `K₀ ∩ G_f^A` and `rallisSeries c A y = 0`,
then `y = 0`. -/
theorem eq_zero_of_rallisSeries_eq_zero {ω i : 𝓞 E} (hω : ω ^ 2 + ω + 1 = 0)
    (hi : i ^ 2 + 1 = 0) {M : ℕ} (hM : 2 * Nat.card ι < M)
    (hc_le : ∀ u ∈ supportedOn E ι (A ∪ conjPlace ⁻¹' A), ‖c u‖ ≤ vacuumCoeffNorm M u)
    (hc_one : (3 : ℝ) / 4 < ‖c 1‖)
    (hc_mul : ∀ {u₁ u₂ : finiteAdelicUnitaryGroup E ι},
      u₁ ∈ supportedOn E ι (A ∪ conjPlace ⁻¹' A) →
      u₂ ∈ supportedOn E ι (A ∪ conjPlace ⁻¹' A) →
      (∀ w, proj E ι w u₁ = 1 ∨ proj E ι w u₂ = 1) → c (u₁ * u₂) = c u₁ * c u₂)
    (hc_right : ∀ k ∈ integralAdelicUnitaryGroup E ι ⊓ supportedOn E ι (A ∪ conjPlace ⁻¹' A),
      ∀ u ∈ supportedOn E ι (A ∪ conjPlace ⁻¹' A), c (u * k) = c u)
    (hy : ∀ g, ‖y g‖ ≤ C)
    (hy_inv : ∀ k ∈ integralAdelicUnitaryGroup E ι ⊓ supportedOn E ι (A ∪ conjPlace ⁻¹' A),
      ∀ g, y (g * adelicUnitaryGroup.ofFinite E s k) = y g)
    (hy_zero : rallisSeries c A y = 0) :
    y = 0 := by
  choose π hπ using fun w : HeightOneSpectrum (𝓞 E) ↦ w.valuation_exists_uniformizer E
  have hϖ (w) : Valued.v (π w : adicCompletion E w) = WithZero.exp (-1 : ℤ) := by
    rw [valuedAdicCompletion_eq_valuation', hπ]
  -- Induct on `B ⊆ A` via `induction_on_stepWeight`.
  let motive (B : Set (HeightOneSpectrum (𝓞 E))) : Prop := B ⊆ A →
    ∀ (f : adelicUnitaryGroup E s → ℂ), (∃ D, ∀ g, ‖f g‖ ≤ D) →
      (∀ k ∈ integralAdelicUnitaryGroup E ι ⊓ supportedOn E ι (B ∪ conjPlace ⁻¹' B),
        ∀ g, f (g * adelicUnitaryGroup.ofFinite E s k) = f g) →
      rallisSeries c B f = 0 → f = 0
  suffices h_ind : motive A from h_ind Set.Subset.rfl y ⟨C, hy⟩ hy_inv hy_zero
  refine induction_on_stepWeight ι A hM hϖ hω hi (motive := motive)
    (fun B hB hBA f ⟨D, hD⟩ hf_inv hf_zero ↦ ?_)
    (fun B₁ B₂ hdisj h₁ h₂ hB₁₂ f ⟨D, hD⟩ hf_inv hf_zero ↦ ?_)
  · -- Base case: step weight on `B ∪ conj B` is at most `1/3`, so `Σ ‖c(r(q))‖ ≤ 3/2`.
    have hS : B ∪ conjPlace ⁻¹' B ⊆ A ∪ conjPlace ⁻¹' A :=
      Set.union_subset_union hBA (Set.preimage_mono hBA)
    obtain ⟨h_vac_sum, h_vac_le⟩ :=
      summable_and_tsum_vacuumCoeffNorm_cosetRep_le_of_roots hω hi (fun w _ ↦ hϖ w) hB
    have hcB : Summable fun q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι B ↦
        ‖c (cosetRep q)‖ :=
      h_vac_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun q ↦
        hc_le _ (supportedOn_mono hS (cosetRep_mem_supportedOn q))
    have hc_tsum_le : ∑' q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι B, ‖c (cosetRep q)‖ ≤
        3 / 2 :=
      (hcB.tsum_le_tsum (fun q ↦ hc_le _ (supportedOn_mono hS (cosetRep_mem_supportedOn q)))
        h_vac_sum).trans h_vac_le
    have hq₀_mem : cosetRep ((1 : finiteAdelicUnitaryGroup E ι) :
        finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι B) ∈
        integralAdelicUnitaryGroup E ι ⊓ supportedOn E ι (A ∪ conjPlace ⁻¹' A) :=
      ⟨(cosetRep_mem_integralAdelicUnitaryGroup_iff _).2 rfl,
        supportedOn_mono hS (cosetRep_mem_supportedOn _)⟩
    have hc_q₀ : c (cosetRep ((1 : finiteAdelicUnitaryGroup E ι) :
        finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι B)) = c 1 := by
      simpa using hc_right _ hq₀_mem 1 (one_mem _)
    exact eq_zero_of_rallisSeries_eq_zero_of_tsum_lt hcB hD (by rw [hc_q₀]; linarith) hf_inv hf_zero
  · -- Union step: factor `rallisSeries c (B₁ ∪ B₂) f = rallisSeries c B₁ (rallisSeries c B₂ f)`.
    have hB₁A : B₁ ⊆ A := Set.subset_union_left.trans hB₁₂
    have hB₂A : B₂ ⊆ A := Set.subset_union_right.trans hB₁₂
    have hS₁ : B₁ ∪ conjPlace ⁻¹' B₁ ⊆ A ∪ conjPlace ⁻¹' A :=
      Set.union_subset_union hB₁A (Set.preimage_mono hB₁A)
    have hS₂ : B₂ ∪ conjPlace ⁻¹' B₂ ⊆ A ∪ conjPlace ⁻¹' A :=
      Set.union_subset_union hB₂A (Set.preimage_mono hB₂A)
    have hS₁₂ : (B₁ ∪ B₂) ∪ conjPlace ⁻¹' (B₁ ∪ B₂) ⊆ A ∪ conjPlace ⁻¹' A :=
      Set.union_subset_union hB₁₂ (Set.preimage_mono hB₁₂)
    have hdisj' : Disjoint (B₁ ∪ conjPlace ⁻¹' B₁) (B₂ ∪ conjPlace ⁻¹' B₂) :=
      Set.disjoint_union_right.2 ⟨hdisj, by
        simpa [Set.preimage_preimage, conjPlace_conjPlace, and_comm] using hdisj.preimage conjPlace⟩
    have hc₁ := summable_norm_cosetRep_of_le_vacuumCoeffNorm hω hi hM B₁ fun q ↦
      hc_le _ (supportedOn_mono hS₁ (cosetRep_mem_supportedOn q))
    have hc₂ := summable_norm_cosetRep_of_le_vacuumCoeffNorm hω hi hM B₂ fun q ↦
      hc_le _ (supportedOn_mono hS₂ (cosetRep_mem_supportedOn q))
    have h_union : rallisSeries c B₁ (rallisSeries c B₂ f) = 0 := by
      rw [← rallisSeries_union hdisj
        (summable_norm_cosetRep_of_le_vacuumCoeffNorm hω hi hM (B₁ ∪ B₂) fun q ↦
          hc_le _ (supportedOn_mono hS₁₂ (cosetRep_mem_supportedOn q)))
        (fun u hu k hk ↦ hc_right k ⟨hk.1, supportedOn_mono hS₁₂ hk.2⟩ u
          (supportedOn_mono hS₁₂ hu))
        (fun u₁ hu₁ u₂ hu₂ ↦ hc_mul (supportedOn_mono hS₁ hu₁) (supportedOn_mono hS₂ hu₂) fun w ↦ by
          by_cases hw : w ∈ B₁ ∪ conjPlace ⁻¹' B₁
          · exact Or.inr (mem_supportedOn_iff.1 hu₂ w (Set.disjoint_left.1 hdisj' hw))
          · exact Or.inl (mem_supportedOn_iff.1 hu₁ w hw))
        hD hf_inv, hf_zero]
    have h₂_inv : ∀ k ∈ integralAdelicUnitaryGroup E ι ⊓ supportedOn E ι (B₁ ∪ conjPlace ⁻¹' B₁),
        ∀ g, rallisSeries c B₂ f (g * adelicUnitaryGroup.ofFinite E s k) =
          rallisSeries c B₂ f g := by
      intro k hk g
      rw [rallisSeries_def, rallisSeries_def]
      refine tsum_congr fun q ↦ ?_
      have hcomm :=
        (commute_of_mem_supportedOn_of_disjoint hdisj' hk.2 (cosetRep_mem_supportedOn q)).eq
      rw [mul_assoc, ← map_mul, hcomm, map_mul, ← mul_assoc,
        hf_inv k ⟨hk.1, supportedOn_mono (by gcongr <;> simp) hk.2⟩]
    have hf₂_zero : rallisSeries c B₂ f = 0 :=
      h₁ hB₁A (rallisSeries c B₂ f) ⟨_, norm_rallisSeries_le hc₂ hD⟩ h₂_inv h_union
    exact h₂ hB₂A f ⟨D, hD⟩ (fun k hk g ↦ hf_inv k ⟨hk.1, supportedOn_mono
      (by gcongr <;> simp) hk.2⟩ g) hf₂_zero (feat(UnitaryGroup/Vacuum): forms, Petersson exchange, multiplicativity and injectivity of rallisSeries)

end TauCeti.finiteAdelicUnitaryGroup
