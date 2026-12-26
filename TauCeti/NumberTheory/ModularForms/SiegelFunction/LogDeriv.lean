/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.Kato
public import TauCeti.NumberTheory.ModularForms.SiegelFunction.Basic
import TauCeti.Analysis.Calculus.LogDerivUniformlyOn
import TauCeti.Analysis.Complex.UpperHalfPlane.Exp
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.LogDeriv
import TauCeti.Analysis.SpecificLimits.Normed
import TauCeti.Data.ZMod.Divisibility
import TauCeti.NumberTheory.TsumDivisorsAntidiagonal

/-!
# The logarithmic derivative of a Siegel function

For a level `N`, `b ∈ ℤ²` and the torsion index `(α, β) = (b₀ / N, b₁ / N)`, the logarithmic
derivative of the Siegel function `g_(α,β)` is Kato's weight-two Eisenstein series `F^(2)_(α,β)`:

`g_(α,β)' / g_(α,β) = -2πi F^(2)_(α,β)`, that is, `dlog g_(α,β) = -F^(2)_(α,β) dq / q`

with `q = e^{2πiτ}` (Kato, Prop. 3.11(2)). Through it the logarithmic derivatives of the Siegel
units, from whose symbols Kato's Euler system is built, are Eisenstein series of weight two. The
sign is visible on constant terms: for the least lift `0 ≤ α < 1` and `(α, β) ∉ ℤ²`, the
constant term of `F^(2)_(α,β)` is `-B₂(α)/2`, with `B₂(x) = x² - x + 1/6`, while `g_(α,β)` is
`q^(B₂(α)/2)` times a power series in `q^(1/N)` with constant term a nonzero constant.

For `0 ≤ α < 1` the product formula
`g_(α,β) = -e^{π i B₂(α) τ} e^{π i β (α - 1)} (1 - w) ∏_{n ≥ 1} (1 - qⁿ w) (1 - qⁿ w⁻¹)`,
`w = e^{2πi (α τ + β)}`, differentiates logarithmically term by term. Each term
`u v / (1 - v)` with `v = e^{2πi (u τ ± β)}` and `u = j ± α > 0` is a geometric series in `v`,
and writing `u = m / N` turns the result into the double series
`N⁻¹ ∑_{c, m ≥ 1} (δ(m ≡ b₀) ζ_N^(b₁ c) + δ(m ≡ -b₀) ζ_N^(-b₁ c)) m q_N^(c m)`, `q_N = q^(1/N)`,
which regroups by `n = c m` into the nonconstant part of the `q`-expansion of `F^(2)_(α,β)`
(`TauCeti.EisensteinSeries.qExpansion_katoEisensteinF2_coeff`). Changing the lift `b`
multiplies `g_(α,β)` by a constant (`TauCeti.ModularForm.siegelFunction_add_intCast`), which does
not change its logarithmic derivative. The argument follows Mathlib's level-one analogue for the
Dedekind eta function and `E₂`, `ModularForm.logDeriv_eta_eq_E2`, whose corollary
`ModularForm.deriv_eta_eq_E2_mul_eta` is the model for
`TauCeti.ModularForm.deriv_siegelFunction_eq_katoEisensteinF2_mul_siegelFunction`.

## Main results

* `TauCeti.ModularForm.logDeriv_siegelFunction_eq_katoEisensteinF2`:
  `g_(b/N)' / g_(b/N) = -2πi F^(2)_(b/N)` on the upper half-plane, for every `b ∈ ℤ²`.
* `TauCeti.ModularForm.logDeriv_siegelFunction_val_eq_katoEisensteinF2`: the same identity for
  `a : (ℤ/N)²`, indexed by the least nonnegative representatives of `a`.
* `TauCeti.ModularForm.deriv_siegelFunction_eq_katoEisensteinF2_mul_siegelFunction`: the same
  identity as `g_(a/N)' = -2πi F^(2)_(a/N) g_(a/N)`.

## References

* K. Kato, *p-adic Hodge theory and values of zeta functions of modular forms*, Astérisque 295
  (2004), 117–290: Proposition 3.10 (the `q`-expansion of `F^(k)`) and Proposition 3.11(2)
  (`dlog g_(α,β) = -F^(2)_(α,β)`), pp. 140–142.
* D. S. Kubert, S. Lang, *Modular Units*, Grundlehren der mathematischen Wissenschaften 244,
  Chapter 2, §1 (the product formula of the Siegel functions).
-/

public section

open Complex
open UpperHalfPlane hiding I
open scoped Real

namespace TauCeti.ModularForm

/-- The term `s w / (1 - w)` with `w = e^{2πi (s τ + t)}`: up to the factor `-2πi`, the
logarithmic derivative in `τ` of `1 - w`. -/
private noncomputable def lambertTerm (s t : ℝ) (τ : ℂ) : ℂ :=
  s * cexp (2 * π * I * (s * τ + t)) / (1 - cexp (2 * π * I * (s * τ + t)))

/-- For `s > 0` and `τ` in the upper half-plane, `‖e^{2πi (s τ + t)}‖ < 1`: the point `s τ + t`
lies in the upper half-plane. -/
private lemma norm_exp_lt_one {s : ℝ} (hs : 0 < s) (t : ℝ) {τ : ℂ} (hτ : 0 < τ.im) :
    ‖cexp (2 * π * I * (s * τ + t))‖ < 1 :=
  TauCeti.UpperHalfPlane.norm_exp_two_pi_I_mul_add_lt_one hs (y := t) (by simp) ⟨τ, hτ⟩

/-- The logarithmic derivative of `τ ↦ 1 - e^{2πi (s τ + t)}` is `-2πi s w / (1 - w)`. -/
private lemma logDeriv_one_sub_exp (s t : ℝ) (τ : ℂ) :
    logDeriv (fun τ ↦ 1 - cexp (2 * π * I * (s * τ + t))) τ =
      -(2 * π * I) * lambertTerm s t τ := by
  rw [Complex.logDeriv_one_sub_exp_two_pi_mul_I_mul_add, lambertTerm]

/-- The geometric expansion `s w / (1 - w) = ∑_{c ≥ 1} s w^c` for `w = e^{2πi (s τ + t)}`. -/
private lemma hasSum_lambertTerm {s : ℝ} (hs : 0 < s) (t : ℝ) {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun c : ℕ+ ↦ (s : ℂ) * cexp (2 * π * I * (s * τ + t)) ^ (c : ℕ))
      (lambertTerm s t τ) := by
  simpa only [lambertTerm, mul_div_assoc] using
    (hasSum_geometric_pnat (norm_exp_lt_one hs t hτ)).mul_left (s : ℂ)

/-- **The logarithmic derivative of the product formula.** For `r ∉ ℤ²`, the product
`g_r = -e^{π i B₂(r₁) τ} e^{π i r₂ (r₁ - 1)} (1 - w) ∏_{n ≥ 1} (1 - qⁿ w) (1 - qⁿ w⁻¹)`
differentiates logarithmically term by term:
`g_r'/g_r = π i B₂(r₁) - 2πi (r₁ w / (1 - w) + ∑_{n ≥ 1} ((n + r₁) qⁿ w / (1 - qⁿ w) +
(n - r₁) qⁿ w⁻¹ / (1 - qⁿ w⁻¹)))`. -/
private lemma logDeriv_siegelFunction_eq_tsum {r : Fin 2 → ℝ}
    (hr : ∀ s : Fin 2 → ℤ, r ≠ fun i ↦ (s i : ℝ)) {τ : ℂ} (hτ : 0 < τ.im) :
    logDeriv (siegelFunction r) τ = π * I * bernoulliFun 2 (r 0) - 2 * π * I *
      (lambertTerm (r 0) (r 1) τ + ∑' n : ℕ,
        (lambertTerm (n + 1 + r 0) (r 1) τ + lambertTerm (n + 1 - r 0) (-r 1) τ)) := by
  set A : ℂ → ℂ := fun τ ↦
    -cexp (π * I * bernoulliFun 2 (r 0) * τ) * cexp (π * I * r 1 * (r 0 - 1)) with hAdef
  set W : ℂ → ℂ := fun τ ↦ 1 - cexp (2 * π * I * (r 0 * τ + r 1))
  set F : ℕ → ℂ → ℂ := fun n τ ↦
    (1 - cexp (2 * π * I * τ) ^ (n + 1) * cexp (2 * π * I * (r 0 * τ + r 1))) *
      (1 - cexp (2 * π * I * τ) ^ (n + 1) * cexp (-(2 * π * I * (r 0 * τ + r 1)))) with hFdef
  set P : ℂ → ℂ := fun τ ↦ ∏' n : ℕ, F n τ
  have hg : siegelFunction r = fun τ ↦ A τ * W τ * P τ := funext fun τ ↦ siegelFunction_def r τ
  have hne : A τ * W τ * P τ ≠ 0 := by
    simpa only [hg] using siegelFunction_ne_zero hr hτ
  -- each factor of the product is `(1 - e^{2πi ((n + r₁) τ + r₂)}) (1 - e^{2πi ((n - r₁) τ - r₂)})`
  have hF (n : ℕ) : F n = fun τ ↦
      (1 - cexp (2 * π * I * (((n + 1 + r 0 : ℝ) : ℂ) * τ + (r 1 : ℝ)))) *
        (1 - cexp (2 * π * I * (((n + 1 - r 0 : ℝ) : ℂ) * τ + ((-r 1 : ℝ) : ℂ)))) := by
    funext τ
    simp only [hFdef, ← Complex.exp_natCast_mul, ← Complex.exp_add]
    congr 3 <;> push_cast <;> ring
  -- no factor vanishes, since the product does not
  have hF₀ (n : ℕ) : F n τ ≠ 0 := fun h ↦
    right_ne_zero_of_mul hne (tprod_of_exists_eq_zero ⟨n, h⟩)
  have hFd (n : ℕ) : DifferentiableOn ℂ (F n) upperHalfPlaneSet := by
    simp only [hFdef]
    fun_prop
  have hprod : HasProdLocallyUniformlyOn F P upperHalfPlaneSet :=
    hasProdLocallyUniformlyOn_siegelFunction r
  have hPd : DifferentiableAt ℂ P τ :=
    (TendstoLocallyUniformlyOn.differentiableOn hprod
      (Filter.Eventually.of_forall fun s ↦ DifferentiableOn.fun_finsetProd fun n _ ↦ hFd n)
      isOpen_upperHalfPlaneSet).differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds hτ)
  have hA : logDeriv A τ = π * I * bernoulliFun 2 (r 0) := by
    have hd : HasDerivAt (fun z : ℂ ↦ cexp (π * I * bernoulliFun 2 (r 0) * z))
        (cexp (π * I * bernoulliFun 2 (r 0) * τ) * (π * I * bernoulliFun 2 (r 0))) τ := by
      simpa using ((hasDerivAt_id τ).const_mul (π * I * bernoulliFun 2 (r 0) : ℂ)).cexp
    rw [hAdef, logDeriv_mul_const _ _ (Complex.exp_ne_zero _), logDeriv_neg, logDeriv_apply,
      hd.deriv, mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]
  have hP : logDeriv P τ = ∑' n : ℕ, -(2 * π * I) *
      (lambertTerm (n + 1 + r 0) (r 1) τ + lambertTerm (n + 1 - r 0) (-r 1) τ) := by
    rw [hprod.logDeriv_eq_tsum isOpen_upperHalfPlaneSet hFd hτ hF₀ (right_ne_zero_of_mul hne)]
    refine tsum_congr fun n ↦ ?_
    have h := hF₀ n
    rw [hF] at h ⊢
    rw [logDeriv_fun_mul τ (left_ne_zero_of_mul h) (right_ne_zero_of_mul h) (by fun_prop)
      (by fun_prop), logDeriv_one_sub_exp, logDeriv_one_sub_exp, mul_add]
  rw [hg, logDeriv_fun_mul (f := fun τ ↦ A τ * W τ) τ (left_ne_zero_of_mul hne)
      (right_ne_zero_of_mul hne) (by fun_prop) hPd,
    logDeriv_fun_mul τ (left_ne_zero_of_mul (left_ne_zero_of_mul hne))
      (right_ne_zero_of_mul (left_ne_zero_of_mul hne)) (by fun_prop) (by fun_prop),
    hA, hP, logDeriv_one_sub_exp, tsum_mul_left]
  ring

/-! ### Comparison with `F^(2)` -/

section KatoEisensteinF2

open TauCeti.EisensteinSeries

variable {N : ℕ} [NeZero N]

/-- One of the two halves of the double series of `F^(2)` over pairs `(c, m)` of positive
integers: the terms `N⁻¹ ζ_N^(ζ c) m q_N^(c m)` with `m ≡ d mod N`. -/
private noncomputable def halfTerm (d : ℕ) (ζ : ZMod N) (τ : ℍ) (p : ℕ+ × ℕ+) : ℂ :=
  (N : ℂ)⁻¹ * ((if ((p.2 : ℕ) : ZMod N) = d then ZMod.stdAddChar (ζ * ((p.1 : ℕ) : ZMod N))
    else 0) * ((p.2 : ℕ) : ℂ)) * Function.Periodic.qParam N τ ^ ((p.1 : ℕ) * p.2)

private lemma summable_halfTerm (d : ℕ) (ζ : ZMod N) (τ : ℍ) : Summable (halfTerm d ζ τ) := by
  set q := Function.Periodic.qParam N τ
  have hq : ‖‖q‖‖ < 1 := by
    simpa [q] using UpperHalfPlane.norm_qParam_lt_one N τ
  refine .of_norm_bounded (((summable_prod_mul_pow 1 hq).mul_left ((N : ℝ)⁻¹))) fun p ↦ ?_
  have hite : ‖(if ((p.2 : ℕ) : ZMod N) = d then ZMod.stdAddChar (ζ * ((p.1 : ℕ) : ZMod N))
      else 0 : ℂ)‖ ≤ 1 := by
    split_ifs
    · rw [ZMod.stdAddChar_apply, Circle.norm_coe]
    · simp
  simp only [halfTerm, norm_mul, norm_pow, norm_inv, Complex.norm_natCast, pow_one]
  rw [mul_assoc]
  gcongr
  exact mul_le_of_le_one_left (Nat.cast_nonneg _) hite

/-- The fibre of `halfTerm` over `m`: for `m ≡ d mod N` the geometric series in `c` sums to
`(m / N) w / (1 - w)` with `w = e^{2πi ((m / N) τ + t)}`, and otherwise every term vanishes. -/
private lemma hasSum_halfTerm_fiber (d : ℕ) {ζ : ZMod N} {t : ℝ}
    (hζ : ZMod.stdAddChar ζ = cexp (2 * π * I * t)) (τ : ℍ) (m : ℕ+) :
    HasSum (fun c : ℕ+ ↦ halfTerm d ζ τ (c, m))
      (if ((m : ℕ) : ZMod N) = d then lambertTerm ((m : ℕ) / N) t τ else 0) := by
  split_ifs with h
  · have hm : (0 : ℝ) < (m : ℕ) / N := by
      have := NeZero.pos N
      positivity
    convert hasSum_lambertTerm hm t τ.im_pos using 1
    funext c
    have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    have hexp : cexp (2 * π * I * (((m : ℕ) / N : ℝ) * τ + t)) ^ (c : ℕ) =
        cexp (2 * π * I * t) ^ (c : ℕ) * cexp (2 * π * I * τ / N) ^ ((c : ℕ) * m) := by
      rw [← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul,
        ← Complex.exp_add]
      congr 1
      push_cast
      field_simp
      ring
    have hc : ZMod.stdAddChar (ζ * ((c : ℕ) : ZMod N)) = ZMod.stdAddChar ζ ^ (c : ℕ) := by
      rw [mul_comm, ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]
    rw [halfTerm, ite_eq_left h, hc, hζ, Function.Periodic.qParam, hexp]
    push_cast
    field_simp
  · simp [halfTerm, h]

/-- **Summing a half of the double series of `F^(2)` by residue classes.** For `d ≤ N`, the terms
`m ≡ d mod N` of `halfTerm` are indexed by `m = N j + d` with `j ≥ 0` (the class `m ≡ 0` misses
only `m = 0`, which is not a positive integer), and summing over `c` first gives the series of
`(j + d / N) w / (1 - w)` with `w = e^{2πi ((j + d / N) τ + t)}`. -/
private lemma hasSum_lambertTerm_tsum_halfTerm {d : ℕ} (hd : d ≤ N) {ζ : ZMod N} {t : ℝ}
    (hζ : ZMod.stdAddChar ζ = cexp (2 * π * I * t)) (τ : ℍ) :
    HasSum (fun j : ℕ ↦ lambertTerm (j + d / N) t τ) (∑' p, halfTerm d ζ τ p) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  set G : ℕ → ℂ := fun m ↦ if (m : ZMod N) = d then lambertTerm (m / N) t τ else 0 with hG
  have hG0 : G 0 = 0 := by simp [hG, lambertTerm]
  -- sum over `c` first, then over `m ≥ 1`, and add the vanishing term `m = 0`
  have h₁ : HasSum (fun m : ℕ+ ↦ G m) (∑' p, halfTerm d ζ τ p) :=
    ((Equiv.prodComm ℕ+ ℕ+).hasSum_iff.mpr (summable_halfTerm d ζ τ).hasSum).prod_fiberwise
      fun m ↦ hasSum_halfTerm_fiber d hζ τ m
  have h₂ : HasSum G (∑' p, halfTerm d ζ τ p) := by
    simpa [hG0] using hasSum_pnat_iff.mp h₁
  -- the class `m ≡ d` is the image of `j ↦ N j + d`
  have hinj : Function.Injective fun j : ℕ ↦ N * j + d := fun i j h ↦
    Nat.eq_of_mul_eq_mul_left (NeZero.pos N) (by simpa using h)
  have h₃ := (hinj.hasSum_iff fun m hm ↦ ?_).mpr h₂
  · refine h₃.congr_fun fun j ↦ ?_
    simp only [Function.comp_apply, hG, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul,
      zero_add, ite_true]
    congr 1
    field_simp
  · by_contra hGm
    have hmd : (m : ZMod N) = d := by
      by_contra h
      exact hGm (by simp [hG, h])
    rw [Nat.range_mul_add] at hm
    have hlt : m < d := not_le.mp fun h ↦ hm ⟨hmd, h⟩
    have hmod := (ZMod.natCast_eq_natCast_iff' m d N).mp hmd
    rw [Nat.mod_eq_of_lt (hlt.trans_le hd)] at hmod
    rcases hd.lt_or_eq with hdN | rfl
    · rw [Nat.mod_eq_of_lt hdN] at hmod
      omega
    · -- the class of `0` misses only `m = 0`, where `G` vanishes
      rw [Nat.mod_self] at hmod
      exact hGm (hmod ▸ hG0)

/-- `F^(2)_(a/N)(τ)`, for `a ≠ 0`, as `-B₂(α)/2` plus the two halves of its double series, summed
as series of `(j + α) w / (1 - w)` and `(j + 1 - α) w' / (1 - w')`. -/
private lemma katoEisensteinF2_apply_eq {a : Fin 2 → ZMod N} (ha : a ≠ 0) (τ : ℍ) :
    katoEisensteinF2 a τ = -(bernoulliFun 2 ((a 0).val / N) : ℂ) / 2 +
      ∑' p, halfTerm (a 0).val (a 1) τ p + ∑' p, halfTerm (N - (a 0).val) (-a 1) τ p := by
  have hP : (N : ℝ) ∈ (CongruenceSubgroup.Gamma N : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
    simp
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have : Fact (IsCusp OnePoint.infty (CongruenceSubgroup.Gamma N : Subgroup (GL (Fin 2) ℝ))) :=
    ⟨Subgroup.isCusp_of_mem_strictPeriods hN hP⟩
  set q := Function.Periodic.qParam N τ
  set w : ℕ → ℕ → ℂ := fun c m ↦
    ((if (m : ZMod N) = a 0 then ZMod.stdAddChar (a 1 * (c : ZMod N)) else 0) +
      if (m : ZMod N) = -a 0 then ZMod.stdAddChar (-(a 1 * (c : ZMod N))) else 0) * (m : ℂ)
    with hw
  have hneg : (((N - (a 0).val : ℕ) : ZMod N)) = -a 0 := by
    rw [Nat.cast_sub (a 0).val_lt.le, ZMod.natCast_self, zero_sub, ZMod.natCast_zmod_val]
  -- the double series of `F^(2)` is the sum of its two halves
  have hD : HasSum (fun p : ℕ+ × ℕ+ ↦ (N : ℂ)⁻¹ * w p.1 p.2 * q ^ ((p.1 : ℕ) * p.2))
      (∑' p, halfTerm (a 0).val (a 1) τ p + ∑' p, halfTerm (N - (a 0).val) (-a 1) τ p) := by
    refine ((summable_halfTerm _ _ τ).hasSum.add (summable_halfTerm _ _ τ).hasSum).congr_fun
      fun p ↦ ?_
    simp only [halfTerm, hw, hneg, ZMod.natCast_zmod_val, neg_mul]
    ring
  -- regroup it by `n = c m` and compare with the `q`-expansion of `F^(2)`
  have hG := (hD.sum_divisorsAntidiagonal_mul_pow (f := fun c m ↦ (N : ℂ)⁻¹ * w c m)).add
    (hasSum_ite_eq 0 (-(bernoulliFun 2 ((a 0).val / N) : ℂ) / 2))
  refine ((ModularForm.hasSum_qExpansion (katoEisensteinF2 a) hN hP τ).unique
    (hG.congr_fun fun n ↦ ?_)).trans (by ring)
  obtain rfl | hn := eq_or_ne n 0
  · simp [qExpansion_katoEisensteinF2_coeff_zero ha]
  · simp [qExpansion_katoEisensteinF2_coeff ha, hn, hw, Finset.mul_sum, q]

/-- **`dlog g = -F^(2)` for residues modulo `N`.** For `a : (ℤ/N)²` and the torsion index
`(α, β) = (a₀ / N, a₁ / N)` given by the least nonnegative representatives `0 ≤ a₀, a₁ < N`,
the logarithmic derivative of `g_(α,β)` is `-2πi F^(2)_(α,β)`. At `a = 0` both sides vanish. -/
theorem logDeriv_siegelFunction_val_eq_katoEisensteinF2 (a : Fin 2 → ZMod N) (τ : ℍ) :
    logDeriv (siegelFunction fun i ↦ ((a i).val : ℝ) / N) τ =
      -(2 * π * I) * katoEisensteinF2 a τ := by
  obtain rfl | ha := eq_or_ne a 0
  · -- the Siegel function of the integral index `0` vanishes identically
    simp [← Pi.zero_def, logDeriv_apply]
  set r : Fin 2 → ℝ := fun i ↦ ((a i).val : ℝ) / N with hr
  have hζ : ZMod.stdAddChar (a 1) = cexp (2 * π * I * r 1) := by
    have h := ZMod.stdAddChar_coe (N := N) ((a 1).val : ℤ)
    rw [Int.cast_natCast, ZMod.natCast_zmod_val] at h
    rw [h, hr]
    push_cast
    ring_nf
  have hζ' : ZMod.stdAddChar (-a 1) = cexp (2 * π * I * (-r 1 : ℝ)) := by
    rw [AddChar.map_neg_eq_inv, hζ, ← Complex.exp_neg]
    push_cast
    ring_nf
  -- the two halves of the double series of `F^(2)`, summed over residue classes
  have Hpos : HasSum (fun j : ℕ ↦ lambertTerm (j + r 0) (r 1) τ)
      (∑' p, halfTerm (a 0).val (a 1) τ p) :=
    hasSum_lambertTerm_tsum_halfTerm (a 0).val_lt.le hζ τ
  have Hneg : HasSum (fun j : ℕ ↦ lambertTerm (j + 1 - r 0) (-r 1) τ)
      (∑' p, halfTerm (N - (a 0).val) (-a 1) τ p) := by
    refine (hasSum_lambertTerm_tsum_halfTerm (Nat.sub_le N (a 0).val) hζ' τ).congr_fun
      fun j ↦ ?_
    have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    rw [Nat.cast_sub (a 0).val_lt.le, hr]
    congr 1
    field_simp
    ring
  have Hpos' : HasSum (fun n : ℕ ↦ lambertTerm (n + 1 + r 0) (r 1) τ)
      (∑' p, halfTerm (a 0).val (a 1) τ p - lambertTerm (r 0) (r 1) τ) := by
    have := (hasSum_nat_add_iff' 1).mpr Hpos
    simpa [Finset.sum_range_one] using this
  have hr' : ∀ s : Fin 2 → ℤ, r ≠ fun i ↦ (s i : ℝ) :=
    ZMod.fun_val_div_natCast_ne_fun_intCast ha
  rw [logDeriv_siegelFunction_eq_tsum hr' τ.im_pos,
    katoEisensteinF2_apply_eq ha,
    (Hpos'.add Hneg).tsum_eq]
  simp only [hr]
  ring

/-- **`dlog g = -F^(2)` (Kato, Prop. 3.11(2)).** For `b ∈ ℤ²` and `(α, β) = (b₀ / N, b₁ / N)`, the
logarithmic derivative of the Siegel function `g_(α,β)` is `-2πi F^(2)_(α,β)`: as differential
forms, `dlog g_(α,β) = -F^(2)_(α,β) dq / q` with `q = e^{2πiτ}`. The lift `b` of the torsion index
is arbitrary, since changing it multiplies `g_(α,β)` by a constant. For `b ∈ N ℤ²` both sides
vanish, as `g_(α,β)` and `F^(2)_(0,0)` are zero. -/
theorem logDeriv_siegelFunction_eq_katoEisensteinF2 (b : Fin 2 → ℤ) (τ : ℍ) :
    logDeriv (siegelFunction fun i ↦ (b i : ℝ) / N) τ =
      -(2 * π * I) * katoEisensteinF2 (fun i ↦ (b i : ZMod N)) τ := by
  set a : Fin 2 → ZMod N := fun i ↦ (b i : ZMod N) with ha_def
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  -- `b / N` differs from the least nonnegative lift `a / N` by the integral vector `⌊b / N⌋`
  have hb : (fun i ↦ (b i : ℝ) / N) =
      (fun i ↦ ((a i).val : ℝ) / N) + fun i ↦ ((b i / N : ℤ) : ℝ) := by
    funext i
    have h := Int.emod_add_mul_ediv (b i) N
    rw [← ZMod.val_intCast (b i), ← congr_fun ha_def i] at h
    rw [Pi.add_apply, div_eq_iff hN]
    conv_lhs => rw [← h]
    push_cast
    field_simp
  have hev : (siegelFunction fun i ↦ (b i : ℝ) / N) =ᶠ[nhds (τ : ℂ)] fun τ' ↦
      (-1) ^ (b 0 / N * (b 1 / N) + b 0 / N + b 1 / N) *
        cexp (-(π * I * ((b 0 / N : ℤ) * ((a 1).val / N : ℝ) -
          (b 1 / N : ℤ) * ((a 0).val / N : ℝ)))) *
        siegelFunction (fun i ↦ ((a i).val : ℝ) / N) τ' := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with τ' hτ'
    rw [hb, siegelFunction_add_intCast _ _ hτ']
  rw [(logDeriv_congr_nhds hev).eq_of_nhds, logDeriv_const_mul _ _ (mul_ne_zero
    (zpow_ne_zero _ (by norm_num)) (Complex.exp_ne_zero _))]
  exact logDeriv_siegelFunction_val_eq_katoEisensteinF2 a τ

/-- **Kato's `dlog g = -F^(2)`, differentiated form.** For a torsion index
`(α, β) = (a₀ / N, a₁ / N)` with `0 ≤ a₀, a₁ < N`, `g_(α,β)' = -2πi F^(2)_(α,β) g_(α,β)` on the
upper half-plane. -/
theorem deriv_siegelFunction_eq_katoEisensteinF2_mul_siegelFunction (a : Fin 2 → ZMod N) (τ : ℍ) :
    deriv (siegelFunction fun i ↦ ((a i).val : ℝ) / N) τ =
      -(2 * π * I) * katoEisensteinF2 a τ * siegelFunction (fun i ↦ ((a i).val : ℝ) / N) τ := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [← Pi.zero_def]
  rw [← logDeriv_siegelFunction_val_eq_katoEisensteinF2, logDeriv_apply,
    div_mul_cancel₀ _
      (siegelFunction_ne_zero (ZMod.fun_val_div_natCast_ne_fun_intCast ha) τ.coe_im_pos)]

end KatoEisensteinF2

end TauCeti.ModularForm
