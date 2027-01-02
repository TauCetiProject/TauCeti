/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.BaseChange
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.ContinuationAtOne

/-!
# Partial L-values of characters of the norm-one torus

Let `E` be a CM field, `ν` an automorphic character of its norm-one torus `U(1)`, with base change
the Hecke character `ν_E(x) = ν(x / conj x)` of `E`
(`ofNormOneHom`), `ϖ` a family of uniformizers of the
completions `E_v`, and `S` a set of finite places. The **partial Euler product**
(`normOnePartialEulerProduct`) is

  `L^S(s, ν) = ∏_{v ∉ S ∪ conj S} (1 - ν_E(ϖ_v) N(v)^{-s})⁻¹`,

the Euler product of `ν_E` with the factors at `S` and at the conjugates of its places removed. It
converges for `Re s > 1`. The **partial L-value**
(`normOnePartialLValue`) at a real `z ≥ 1` is the Euler
product for `z > 1`, and its limit as `x → 1⁺` at `z = 1`, which exists and is nonzero when `ν`
has nonzero weight and `S` is finite
(`tendsto_normOnePartialEulerProduct_normOnePartialLValue_one`,
`normOnePartialLValue_ne_zero`). The Euler factors do not depend
on the uniformizers at the places where `ν_E` is unramified, so neither does `L^S(z, ν)` when `ν_E`
is unramified outside `S ∪ conj S`.

For `e ∈ ℕ`, the **product of partial L-values**
(`normOnePartialLValueProd`) is

  `L_*(S, ν, e) = (∏_{v ∈ S} N(v))^{e²} ∏_{z = 1}^{e} |L^S(z, ν)|²`,

and `L_*(S, ν, -e) = L_*(S, ν, e)⁻¹` extends it to the integers
(`normOnePartialLValueProdInt`). These are the normalising
factors of the theta integrals with finite data at `S`. The factor from `L_*(e)` to `L_*(e + 1)`
is the square of the **one-step factor** (`normOnePartialLSharp`) at `e + 1`,

  `L♯(S, ν, z) = |L^S(z, ν)| (∏_{v ∈ S} N(v))^{z - 1/2}`.

The base change of `ν` is unitary, so the Euler factors of `ν⁻¹` are the complex conjugates of
those of `ν`, and `L^S(z, ν⁻¹)` is the conjugate of `L^S(z, ν)`. For a second character `ξ` and a
second set `T` of places, the **ratio product** (`normOnePartialLRatioProd`) is

  `Λ(ν, s; ξ) = ∏_{z = 1}^{s} |L^{S ∪ T}(z, (ν ξ)⁻¹)| / |L^S(z, ν⁻¹)|`.

When `ξ` is a twist whose modulus `T` is disjoint from `S`, it measures the change of `L_*` from
`ν` at `S` to the twisted character `(ν ξ)⁻¹` at `S ∪ T`.

## Main definitions

All declarations are in the namespace `TauCeti.GlobalNumberFields.HeckeCharacter`.


* `normOnePartialEulerProduct`: `L^S(s, ν)` for complex `s`.
* `normOnePartialLValue`: `L^S(z, ν)` for real `z ≥ 1`.
* `normOnePartialLValueProd`: `L_*(S, ν, e)` for `e ∈ ℕ`.
* `normOnePartialLValueProdInt`: `L_*(S, ν, e)` for `e ∈ ℤ`.
* `normOnePartialLSharp`: `L♯(S, ν, z)` for real `z`.
* `normOnePartialLRatioProd`: the ratio product `Λ(ν, s; ξ)`.

## Main results

* `normOnePartialEulerProduct_congr_uniformizers`, `normOnePartialLValue_congr_uniformizers`,
  `normOnePartialLValueProd_congr_uniformizers`, `normOnePartialLRatioProd_congr_uniformizers`:
  the Euler product, L-value and products use uniformizers only outside `S` and its conjugates.
* `tendsto_normOnePartialEulerProduct_normOnePartialLValue_one`:
  for `ν` of nonzero weight, uniformizers `ϖ` and finite `S`, `L^S(x, ν) → L^S(1, ν)` as
  `x → 1⁺`.
* `normOnePartialLValue_ne_zero`: under the same hypotheses,
  `L^S(z, ν) ≠ 0`, in particular for real `z ≥ 1`.
* `continuousOn_normOnePartialLValue`: under the same hypotheses, `x ↦ L^S(x, ν)` is continuous on
  `[1, ∞)`.
* `normOnePartialLValueProd_pos`,
  `normOnePartialLValueProdInt_pos`: then `L_*(S, ν, e) > 0`.
* `normOnePartialLSharp_pos`: then `L♯(S, ν, z) > 0`.
* `normOnePartialLValueProd_succ`:
  `L_*(e + 1) = (∏_{v ∈ S} N(v))^{2e + 1} |L^S(e + 1, ν)|² L_*(e)`.
* `normOnePartialLValueProd_succ_eq_normOnePartialLSharp_sq_mul`,
  `normOnePartialLValueProdInt_natCast_add_one_eq_normOnePartialLSharp_sq_mul`:
  `L_*(e + 1) = L♯(e + 1)² L_*(e)` for `e ∈ ℕ`.
* `normOnePartialLValueProdInt_neg_natCast_eq_normOnePartialLSharp_sq_mul`: for `ν` of nonzero
  weight, uniformizers `ϖ` and finite `S`, `L_*(-e) = L♯(e + 1)² L_*(-(e + 1))` for `e ∈ ℕ`.
* `normOnePartialEulerProduct_inv`: `L^S(conj s, ν⁻¹) = conj L^S(s, ν)` for complex `s`.
* `normOnePartialLValue_inv`: for `ν` of nonzero weight, uniformizers `ϖ` and finite `S`,
  `L^S(z, ν⁻¹) = conj L^S(z, ν)`.
* `norm_normOnePartialLValue_inv`, `normOnePartialLValueProd_inv`,
  `normOnePartialLValueProdInt_inv`, `normOnePartialLSharp_inv`:
  `|L^S(z, ν⁻¹)| = |L^S(z, ν)|`, `L_*(S, ν⁻¹, e) = L_*(S, ν, e)` (for `e ∈ ℕ` and `e ∈ ℤ`) and
  `L♯(S, ν⁻¹, z) = L♯(S, ν, z)`.
* `normOnePartialLValueProd_union_eq_mul_prod_div`: for finite `S` and `T`, `L_*(S ∪ T, ν', s)` is
  `L_*(S, ν, s)` times `(∏_{v ∈ T \ S} N(v))^{s²}` times the square of
  `∏_{z = 1}^{s} |L^{S ∪ T}(z, ν')| / |L^S(z, ν)|`, if no `L^S(z, ν)` vanishes.
* `normOnePartialLValueProd_union_mul_inv`, `normOnePartialLValueProd_union_mul`: for `ν` of
  nonzero weight, uniformizers `ϖ` normalized outside `S` and its conjugates, finite `S` and finite
  `T` disjoint from `S`,
  `L_*(S ∪ T, (ν ξ)⁻¹, s) = L_*(S ∪ T, ν ξ, s) = L_*(S, ν, s) (∏_{v ∈ T} N(v))^{s²} Λ(ν, s; ξ)²`.
* `normOnePartialLRatioProd_one_empty`: for `ν` of nonzero weight, uniformizers `ϖ` and finite
  `S`, `Λ(ν, s; 1) = 1` when `T = ∅`.

## References

Adapted from `New.Exchange.lValueProd`, `New.Exchange.lValueProdInt`,
`New.Exchange.continuousOn_L`, `New.Exchange.lSharp`, `New.Exchange.lSharp_pos`,
`New.Exchange.lValueProd_succ`, `New.Exchange.lValueProdInt_succ` and
`New.Exchange.lValueProdInt_neg` in `src/Lib/SiegelWeil/Tower/FiniteTateIntegral.lean`, and from
`New.AutChar.L` in `src/Lib/ClassField/Avatar/HeckeBaseChange.lean`, and from `New.Data.lRatioProd`,
`New.Data.lRatioProd_nonneg`, `New.Data.CriticalPair.L_inv`,
`New.Data.CriticalPair.lValueProd_mul_inv_eq` and `New.Data.CriticalPair.lRatioProd_one_pow` in
`src/New/Determinant/Chain/Moduli.lean`, of the community Riemann
Hypothesis repository (https://github.com/leanprover-community/riemann-hypothesis, commit
`bc0e48a9c6`, Apache 2.0; it descends from https://github.com/lsernau/grh-lean). There the partial
L-value is a limit along the reals greater than `z` at every `z`; here it is the Euler product for
`z > 1` and the limit at `1`, and the uniformizers are a parameter, as in the continuation theorem
`exists_analyticAt_one_primeEulerProduct_ofNormOne_ne_zero` that the limit at `1` rests on. In
`L♯` the power `z - 1/2` is taken of the product of the norms, not of each norm, which agrees for
finite `S`. In `Moduli.lean` the ratio product belongs to a critical pair and the comparison of
`L^S(z, ν⁻¹)` with `L^S(z, ν)` uses a tame part trivial off `S`; here it uses only that the base
change is unitary.
-/

public section

noncomputable section

open Filter Topology IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open scoped ComplexConjugate

namespace TauCeti.GlobalNumberFields.HeckeCharacter

variable {E : Type} [Field E] [NumberField E] [IsCMField E]
  (ν : normOneAutomorphicCharacters E) (ϖ : ∀ v : HeightOneSpectrum (𝓞 E), (v.adicCompletion E)ˣ)
  (S : Set (HeightOneSpectrum (𝓞 E)))

/-- The **partial Euler product** `L^S(s, ν) = ∏_{v ∉ S ∪ conj S} (1 - ν_E(ϖ_v) N(v)^{-s})⁻¹` of the
base change `ν_E` of `ν`, with the factors at the places of `S` and at their conjugates removed,
computed with the family `ϖ`, meant to be uniformizers. It converges for `Re s > 1`. -/
def normOnePartialEulerProduct (s : ℂ) : ℂ :=
  primeEulerProduct ((S ∪ conjPlace ⁻¹' S)ᶜ.indicator
    fun v ↦ ((ofNormOneHom ν).finiteComponent v (ϖ v) : ℂ)) s

/-- The defining formula of `normOnePartialEulerProduct`. -/
theorem normOnePartialEulerProduct_def (s : ℂ) :
    normOnePartialEulerProduct ν ϖ S s = primeEulerProduct ((S ∪ conjPlace ⁻¹' S)ᶜ.indicator
      fun v ↦ ((ofNormOneHom ν).finiteComponent v (ϖ v) : ℂ)) s :=
  (rfl)

/-- If two families agree outside the omitted set `S` and its conjugates, they give the same
partial Euler product. -/
theorem normOnePartialEulerProduct_congr_uniformizers
    {ϖ' : ∀ v : HeightOneSpectrum (𝓞 E), (v.adicCompletion E)ˣ}
    (h : ∀ v ∉ S ∪ conjPlace ⁻¹' S, ϖ v = ϖ' v) :
    normOnePartialEulerProduct ν ϖ S = normOnePartialEulerProduct ν ϖ' S := by
  funext s
  simp only [normOnePartialEulerProduct_def]
  congr 1
  apply Set.indicator_congr
  intro v hv
  exact congrArg (fun u ↦ ((ofNormOneHom ν).finiteComponent v u : ℂ))
    (h v ((Set.mem_compl_iff _ _).mp hv))

/-- The **partial L-value** `L^S(z, ν)` at a real `z ≥ 1`: the partial Euler product for `z > 1`,
and its limit as `x → 1⁺` at `z = 1`. Below `1` it takes the value at `1`, a junk value. -/
def normOnePartialLValue (z : ℝ) : ℂ :=
  if 1 < z then normOnePartialEulerProduct ν ϖ S z
  else limUnder (𝓝[>] (1 : ℝ)) fun x : ℝ ↦ normOnePartialEulerProduct ν ϖ S x

/-- For real `z > 1` the partial L-value is the partial Euler product. -/
theorem normOnePartialLValue_of_one_lt {z : ℝ} (hz : 1 < z) :
    normOnePartialLValue ν ϖ S z = normOnePartialEulerProduct ν ϖ S z := by
  simp [normOnePartialLValue, hz]

/-- For real `z ≤ 1` the partial L-value is the limit of the partial Euler product as `x → 1⁺`,
its value at `1`. -/
theorem normOnePartialLValue_of_le_one {z : ℝ} (hz : z ≤ 1) :
    normOnePartialLValue ν ϖ S z =
      limUnder (𝓝[>] (1 : ℝ)) fun x : ℝ ↦ normOnePartialEulerProduct ν ϖ S x := by
  simp [normOnePartialLValue, not_lt.2 hz]

/-- The partial L-value at `1` is the limit of the partial Euler product as `x → 1⁺`. -/
theorem normOnePartialLValue_one :
    normOnePartialLValue ν ϖ S 1 =
      limUnder (𝓝[>] (1 : ℝ)) fun x : ℝ ↦ normOnePartialEulerProduct ν ϖ S x :=
  normOnePartialLValue_of_le_one ν ϖ S le_rfl

/-- If two families agree outside the omitted set `S` and its conjugates, they give the same
partial L-value. -/
theorem normOnePartialLValue_congr_uniformizers
    {ϖ' : ∀ v : HeightOneSpectrum (𝓞 E), (v.adicCompletion E)ˣ}
    (h : ∀ v ∉ S ∪ conjPlace ⁻¹' S, ϖ v = ϖ' v) (z : ℝ) :
    normOnePartialLValue ν ϖ S z = normOnePartialLValue ν ϖ' S z := by
  simp only [normOnePartialLValue, normOnePartialEulerProduct_congr_uniformizers ν ϖ S h]

/-- The **product of partial L-values** `L_*(S, ν, e) = (∏_{v ∈ S} N(v))^{e²} ∏_{z = 1}^{e}
|L^S(z, ν)|²` for `e ∈ ℕ`, with `N(v)` the absolute norm of `v`. -/
def normOnePartialLValueProd (e : ℕ) : ℝ :=
  (∏ᶠ v ∈ S, (v.asIdeal.absNorm : ℝ)) ^ e ^ 2 *
    ∏ z ∈ Finset.Icc 1 e, ‖normOnePartialLValue ν ϖ S z‖ ^ 2

/-- The defining formula of `normOnePartialLValueProd`. -/
theorem normOnePartialLValueProd_def (e : ℕ) :
    normOnePartialLValueProd ν ϖ S e = (∏ᶠ v ∈ S, (v.asIdeal.absNorm : ℝ)) ^ e ^ 2 *
      ∏ z ∈ Finset.Icc 1 e, ‖normOnePartialLValue ν ϖ S z‖ ^ 2 :=
  (rfl)

/-- The product of partial L-values depends only on uniformizers outside `S` and its conjugates. -/
theorem normOnePartialLValueProd_congr_uniformizers
    {ϖ' : ∀ v : HeightOneSpectrum (𝓞 E), (v.adicCompletion E)ˣ}
    (h : ∀ v ∉ S ∪ conjPlace ⁻¹' S, ϖ v = ϖ' v) (e : ℕ) :
    normOnePartialLValueProd ν ϖ S e = normOnePartialLValueProd ν ϖ' S e := by
  simp only [normOnePartialLValueProd_def, normOnePartialLValue_congr_uniformizers ν ϖ S h]

/-- `L_*(S, ν, 0) = 1`. -/
@[simp]
theorem normOnePartialLValueProd_zero : normOnePartialLValueProd ν ϖ S 0 = 1 := by
  simp [normOnePartialLValueProd_def]

/-- The recursion `L_*(e + 1) = (∏_{v ∈ S} N(v))^{2e + 1} |L^S(e + 1, ν)|² L_*(e)`. -/
theorem normOnePartialLValueProd_succ (e : ℕ) :
    normOnePartialLValueProd ν ϖ S (e + 1) = (∏ᶠ v ∈ S, (v.asIdeal.absNorm : ℝ)) ^ (2 * e + 1) *
      ‖normOnePartialLValue ν ϖ S (e + 1 : ℕ)‖ ^ 2 * normOnePartialLValueProd ν ϖ S e := by
  rw [normOnePartialLValueProd_def, normOnePartialLValueProd_def,
    Finset.prod_Icc_succ_top (by omega), show (e + 1) ^ 2 = 2 * e + 1 + e ^ 2 by ring, pow_add]
  ring

/-- The product `L_*(S, ν, e)` for every integer `e`, extended to negative `e` by
`L_*(S, ν, -e) = L_*(S, ν, e)⁻¹`. -/
def normOnePartialLValueProdInt (e : ℤ) : ℝ :=
  normOnePartialLValueProd ν ϖ S e.toNat / normOnePartialLValueProd ν ϖ S (-e).toNat

/-- The defining formula of `normOnePartialLValueProdInt`. At least one of the two products is
`1`. -/
theorem normOnePartialLValueProdInt_def (e : ℤ) :
    normOnePartialLValueProdInt ν ϖ S e =
      normOnePartialLValueProd ν ϖ S e.toNat / normOnePartialLValueProd ν ϖ S (-e).toNat :=
  (rfl)

/-- `L_*(S, ν, 0) = 1` for the integer extension. -/
@[simp]
theorem normOnePartialLValueProdInt_zero : normOnePartialLValueProdInt ν ϖ S 0 = 1 := by
  simp [normOnePartialLValueProdInt_def]

/-- On natural numbers the integer extension is `L_*(S, ν, e)`. -/
@[simp]
theorem normOnePartialLValueProdInt_natCast (e : ℕ) :
    normOnePartialLValueProdInt ν ϖ S e = normOnePartialLValueProd ν ϖ S e := by
  simp [normOnePartialLValueProdInt]

/-- `L_*(S, ν, -e) = L_*(S, ν, e)⁻¹`. -/
@[simp]
theorem normOnePartialLValueProdInt_neg (e : ℤ) :
    normOnePartialLValueProdInt ν ϖ S (-e) = (normOnePartialLValueProdInt ν ϖ S e)⁻¹ := by
  simp [normOnePartialLValueProdInt]

/-- The **one-step factor** `L♯(S, ν, z) = |L^S(z, ν)| (∏_{v ∈ S} N(v))^{z - 1/2}` at a real `z`,
with `N(v)` the absolute norm of `v`. Its square at `e + 1` is the factor from `L_*(e)` to
`L_*(e + 1)`. -/
def normOnePartialLSharp (z : ℝ) : ℝ :=
  ‖normOnePartialLValue ν ϖ S z‖ * (∏ᶠ v ∈ S, (v.asIdeal.absNorm : ℝ)) ^ (z - 1 / 2)

/-- The defining formula of `normOnePartialLSharp`. -/
theorem normOnePartialLSharp_def (z : ℝ) :
    normOnePartialLSharp ν ϖ S z =
      ‖normOnePartialLValue ν ϖ S z‖ * (∏ᶠ v ∈ S, (v.asIdeal.absNorm : ℝ)) ^ (z - 1 / 2) :=
  (rfl)

/-- `L♯(S, ν, z) ≥ 0`. -/
theorem normOnePartialLSharp_nonneg (z : ℝ) : 0 ≤ normOnePartialLSharp ν ϖ S z :=
  mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (finprod_mem_absNorm_pos S).le _)

/-- The recursion `L_*(e + 1) = L♯(e + 1)² L_*(e)`. -/
theorem normOnePartialLValueProd_succ_eq_normOnePartialLSharp_sq_mul (e : ℕ) :
    normOnePartialLValueProd ν ϖ S (e + 1) =
      normOnePartialLSharp ν ϖ S (e + 1 : ℕ) ^ 2 * normOnePartialLValueProd ν ϖ S e := by
  have hpow : ((∏ᶠ v ∈ S, (v.asIdeal.absNorm : ℝ)) ^ (((e + 1 : ℕ) : ℝ) - 1 / 2)) ^ 2 =
      (∏ᶠ v ∈ S, (v.asIdeal.absNorm : ℝ)) ^ (2 * e + 1) := by
    rw [← Real.rpow_mul_natCast (finprod_mem_absNorm_pos S).le, ← Real.rpow_natCast]
    congr 1
    push_cast
    ring
  rw [normOnePartialLValueProd_succ, normOnePartialLSharp_def, mul_pow, hpow]
  ring

/-- The recursion `L_*(e + 1) = L♯(e + 1)² L_*(e)` for the integer extension at `e ∈ ℕ`. -/
theorem normOnePartialLValueProdInt_natCast_add_one_eq_normOnePartialLSharp_sq_mul (e : ℕ) :
    normOnePartialLValueProdInt ν ϖ S (e + 1) =
      normOnePartialLSharp ν ϖ S (e + 1 : ℕ) ^ 2 * normOnePartialLValueProdInt ν ϖ S e := by
  rw [← Nat.cast_succ, normOnePartialLValueProdInt_natCast, normOnePartialLValueProdInt_natCast,
    normOnePartialLValueProd_succ_eq_normOnePartialLSharp_sq_mul]


/-- The partial Euler product of `ν⁻¹` at `conj s` is the complex conjugate of that of `ν` at
`s`. -/
theorem normOnePartialEulerProduct_inv (s : ℂ) :
    normOnePartialEulerProduct ν⁻¹ ϖ S (conj s) = conj (normOnePartialEulerProduct ν ϖ S s) := by
  rw [normOnePartialEulerProduct_def, normOnePartialEulerProduct_def, ← primeEulerProduct_conj]
  -- the coefficients of `ν⁻¹` are the conjugates of those of `ν`, which have modulus one
  congr 1
  funext v
  by_cases hv : v ∈ (S ∪ conjPlace ⁻¹' S)ᶜ
  · rw [Set.indicator_of_mem hv, Set.indicator_of_mem hv]
    simp
  · rw [Set.indicator_of_notMem hv, Set.indicator_of_notMem hv, map_zero]

/-- For real `z > 1` the partial L-value of `ν⁻¹` is the complex conjugate of that of `ν`. -/
theorem normOnePartialLValue_inv_of_one_lt {z : ℝ} (hz : 1 < z) :
    normOnePartialLValue ν⁻¹ ϖ S z = conj (normOnePartialLValue ν ϖ S z) := by
  rw [normOnePartialLValue_of_one_lt _ _ _ hz, normOnePartialLValue_of_one_lt _ _ _ hz,
    ← normOnePartialEulerProduct_inv, Complex.conj_ofReal]

variable {ν ϖ S} in
/-- If the partial Euler product of `ν` tends to `a` at `1⁺`, that of `ν⁻¹` tends to `conj a`. -/
private theorem tendsto_normOnePartialEulerProduct_inv {a : ℂ}
    (ha : Tendsto (fun x : ℝ ↦ normOnePartialEulerProduct ν ϖ S x) (𝓝[>] 1) (𝓝 a)) :
    Tendsto (fun x : ℝ ↦ normOnePartialEulerProduct ν⁻¹ ϖ S x) (𝓝[>] 1) (𝓝 (conj a)) := by
  simpa only [← normOnePartialEulerProduct_inv, Complex.conj_ofReal] using ha.conj

variable {ν ϖ S} in
/-- If the partial Euler product of `ν` converges at `1⁺`, the partial L-value of `ν⁻¹` at a real
`z` is the complex conjugate of that of `ν`. -/
private theorem normOnePartialLValue_inv_of_tendsto {a : ℂ}
    (ha : Tendsto (fun x : ℝ ↦ normOnePartialEulerProduct ν ϖ S x) (𝓝[>] 1) (𝓝 a)) (z : ℝ) :
    normOnePartialLValue ν⁻¹ ϖ S z = conj (normOnePartialLValue ν ϖ S z) := by
  rcases lt_or_ge 1 z with hz | hz
  · exact normOnePartialLValue_inv_of_one_lt ν ϖ S hz
  · rw [normOnePartialLValue_of_le_one _ _ _ hz, normOnePartialLValue_of_le_one _ _ _ hz,
      (tendsto_normOnePartialEulerProduct_inv ha).limUnder_eq, ha.limUnder_eq]

/-- The partial L-values of `ν⁻¹` and `ν` have the same modulus. -/
@[simp]
theorem norm_normOnePartialLValue_inv (z : ℝ) :
    ‖normOnePartialLValue ν⁻¹ ϖ S z‖ = ‖normOnePartialLValue ν ϖ S z‖ := by
  by_cases h : ∃ a, Tendsto (fun x : ℝ ↦ normOnePartialEulerProduct ν ϖ S x) (𝓝[>] 1) (𝓝 a)
  · obtain ⟨a, ha⟩ := h
    rw [normOnePartialLValue_inv_of_tendsto ha, Complex.norm_conj]
  rcases lt_or_ge 1 z with hz | hz
  · rw [normOnePartialLValue_inv_of_one_lt ν ϖ S hz, Complex.norm_conj]
  -- if neither Euler product converges at `1⁺`, both L-values are the same default value
  have h' : ¬ ∃ b, Tendsto (fun x : ℝ ↦ normOnePartialEulerProduct ν⁻¹ ϖ S x) (𝓝[>] 1) (𝓝 b) :=
    fun ⟨b, hb⟩ ↦ h ⟨conj b, by simpa using tendsto_normOnePartialEulerProduct_inv hb⟩
  rw [normOnePartialLValue_of_le_one _ _ _ hz, normOnePartialLValue_of_le_one _ _ _ hz,
    limUnder_of_not_tendsto h, limUnder_of_not_tendsto h']

/-- `L_*(S, ν⁻¹, e) = L_*(S, ν, e)`. -/
@[simp]
theorem normOnePartialLValueProd_inv (e : ℕ) :
    normOnePartialLValueProd ν⁻¹ ϖ S e = normOnePartialLValueProd ν ϖ S e := by
  simp only [normOnePartialLValueProd_def, norm_normOnePartialLValue_inv]

/-- `L_*(S, ν⁻¹, e) = L_*(S, ν, e)` for every integer `e`. -/
@[simp]
theorem normOnePartialLValueProdInt_inv (e : ℤ) :
    normOnePartialLValueProdInt ν⁻¹ ϖ S e = normOnePartialLValueProdInt ν ϖ S e := by
  simp only [normOnePartialLValueProdInt_def, normOnePartialLValueProd_inv]

/-- `L♯(S, ν⁻¹, z) = L♯(S, ν, z)` for every real `z`. -/
@[simp]
theorem normOnePartialLSharp_inv (z : ℝ) :
    normOnePartialLSharp ν⁻¹ ϖ S z = normOnePartialLSharp ν ϖ S z := by
  simp only [normOnePartialLSharp_def, norm_normOnePartialLValue_inv]

/-- Compare two products of partial L-values by the square of the product of the ratios of the
moduli of the L-values. The additional norm factor comes from the places of `T` outside `S`. -/
theorem normOnePartialLValueProd_union_eq_mul_prod_div (ν' : normOneAutomorphicCharacters E)
    {T : Set (HeightOneSpectrum (𝓞 E))} (hS : S.Finite) (hT : T.Finite) (s : ℕ)
    (hL : ∀ z ∈ Finset.Icc 1 s, normOnePartialLValue ν ϖ S z ≠ 0) :
    normOnePartialLValueProd ν' ϖ (S ∪ T) s =
      normOnePartialLValueProd ν ϖ S s * (∏ᶠ v ∈ T \ S, (v.asIdeal.absNorm : ℝ)) ^ s ^ 2 *
        (∏ z ∈ Finset.Icc 1 s,
          ‖normOnePartialLValue ν' ϖ (S ∪ T) z‖ / ‖normOnePartialLValue ν ϖ S z‖) ^ 2 := by
  have h_norm : ∏ᶠ v ∈ S ∪ T, (v.asIdeal.absNorm : ℝ) =
      (∏ᶠ v ∈ S, (v.asIdeal.absNorm : ℝ)) * ∏ᶠ v ∈ T \ S, (v.asIdeal.absNorm : ℝ) := by
    rw [← Set.union_sdiff_self, finprod_mem_union Set.disjoint_sdiff_right hS hT.sdiff]
  have h_prod : ∏ z ∈ Finset.Icc 1 s, ‖normOnePartialLValue ν' ϖ (S ∪ T) z‖ ^ 2 =
      (∏ z ∈ Finset.Icc 1 s, ‖normOnePartialLValue ν ϖ S z‖ ^ 2) *
        (∏ z ∈ Finset.Icc 1 s,
          ‖normOnePartialLValue ν' ϖ (S ∪ T) z‖ / ‖normOnePartialLValue ν ϖ S z‖) ^ 2 := by
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun z hz ↦ ?_
    rw [← mul_pow, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr (hL z hz))]
  rw [normOnePartialLValueProd_def, normOnePartialLValueProd_def, h_norm, mul_pow, h_prod]
  ring

/-- The **ratio product** `Λ(ν, s; ξ) = ∏_{z = 1}^{s} |L^{S ∪ T}(z, (ν ξ)⁻¹)| / |L^S(z, ν⁻¹)|` of a
character `ν` twisted by `ξ`, for a set `S` of places and the set `T` of places of the modulus of
the twist. -/
def normOnePartialLRatioProd (ξ : normOneAutomorphicCharacters E)
    (T : Set (HeightOneSpectrum (𝓞 E))) (s : ℕ) : ℝ :=
  ∏ z ∈ Finset.Icc 1 s,
    ‖normOnePartialLValue (ν * ξ)⁻¹ ϖ (S ∪ T) z‖ / ‖normOnePartialLValue ν⁻¹ ϖ S z‖

/-- The defining formula of `normOnePartialLRatioProd`. -/
theorem normOnePartialLRatioProd_def (ξ : normOneAutomorphicCharacters E)
    (T : Set (HeightOneSpectrum (𝓞 E))) (s : ℕ) :
    normOnePartialLRatioProd ν ϖ S ξ T s = ∏ z ∈ Finset.Icc 1 s,
      ‖normOnePartialLValue (ν * ξ)⁻¹ ϖ (S ∪ T) z‖ / ‖normOnePartialLValue ν⁻¹ ϖ S z‖ :=
  (rfl)

/-- The ratio product depends only on uniformizers outside `S` and its conjugates. Its numerator
omits the larger set `S ∪ T` and the conjugates of that set. -/
theorem normOnePartialLRatioProd_congr_uniformizers
    {ϖ' : ∀ v : HeightOneSpectrum (𝓞 E), (v.adicCompletion E)ˣ}
    (h : ∀ v ∉ S ∪ conjPlace ⁻¹' S, ϖ v = ϖ' v) (ξ : normOneAutomorphicCharacters E)
    (T : Set (HeightOneSpectrum (𝓞 E))) (s : ℕ) :
    normOnePartialLRatioProd ν ϖ S ξ T s = normOnePartialLRatioProd ν ϖ' S ξ T s := by
  have hST : ∀ v ∉ (S ∪ T) ∪ conjPlace ⁻¹' (S ∪ T), ϖ v = ϖ' v :=
    fun v hv ↦ h v fun hvS ↦ hv
      (Set.union_subset_union Set.subset_union_left (Set.preimage_mono Set.subset_union_left) hvS)
  simp only [normOnePartialLRatioProd_def,
    normOnePartialLValue_congr_uniformizers (ν * ξ)⁻¹ ϖ (S ∪ T) hST,
    normOnePartialLValue_congr_uniformizers ν⁻¹ ϖ S h]

/-- The ratio product over no points is `1`. -/
@[simp]
theorem normOnePartialLRatioProd_zero (ξ : normOneAutomorphicCharacters E)
    (T : Set (HeightOneSpectrum (𝓞 E))) : normOnePartialLRatioProd ν ϖ S ξ T 0 = 1 := by
  simp [normOnePartialLRatioProd_def]

/-- The recursion
`Λ(ν, s + 1; ξ) = |L^{S ∪ T}(s + 1, (ν ξ)⁻¹)| / |L^S(s + 1, ν⁻¹)| · Λ(ν, s; ξ)`. -/
theorem normOnePartialLRatioProd_succ (ξ : normOneAutomorphicCharacters E)
    (T : Set (HeightOneSpectrum (𝓞 E))) (s : ℕ) :
    normOnePartialLRatioProd ν ϖ S ξ T (s + 1) =
      ‖normOnePartialLValue (ν * ξ)⁻¹ ϖ (S ∪ T) (s + 1 : ℕ)‖ /
        ‖normOnePartialLValue ν⁻¹ ϖ S (s + 1 : ℕ)‖ * normOnePartialLRatioProd ν ϖ S ξ T s := by
  rw [normOnePartialLRatioProd_def, normOnePartialLRatioProd_def,
    Finset.prod_Icc_succ_top (by omega), mul_comm]

/-- The ratio product is nonnegative. -/
theorem normOnePartialLRatioProd_nonneg (ξ : normOneAutomorphicCharacters E)
    (T : Set (HeightOneSpectrum (𝓞 E))) (s : ℕ) : 0 ≤ normOnePartialLRatioProd ν ϖ S ξ T s :=
  Finset.prod_nonneg fun _ _ ↦ div_nonneg (norm_nonneg _) (norm_nonneg _)

section NonzeroWeight

variable {ν ϖ S} {μ : InfinitePlace E → ℤ}
  (he : ∀ x : normOneIdeles (maximalRealSubfield E) E,
    IdeleGroup.toFiniteIdele (𝓞 E) E x.val = 1 →
    (ν.val x : ℂ) = ∏ w, InfinitePlace.Completion.extensionEmbedding w
      (w.ideleInfiniteCoord x.val : w.Completion) ^ μ w)
  (hne : μ ≠ 0) (hϖ : ∀ v, Valued.v (ϖ v : v.adicCompletion E) = WithZero.exp (-1))
  (hS : S.Finite)

include he hne hϖ hS

/-- The continuation at `1` of the partial Euler product of a character of nonzero weight: a
function `F`, nonzero at real `s ≥ 1`, that is `L^S(s, ν)` for real `s > 1` and the limit of
`L^S(x, ν)` as `x → 1⁺` at `1`. -/
private theorem exists_tendsto_normOnePartialEulerProduct :
    ∃ F : ℂ → ℂ, Tendsto (fun x : ℝ ↦ normOnePartialEulerProduct ν ϖ S x) (𝓝[>] 1) (𝓝 (F 1)) ∧
      (∀ s : ℝ, 1 < s → F s = normOnePartialEulerProduct ν ϖ S s) ∧ ∀ s : ℝ, 1 ≤ s → F s ≠ 0 := by
  obtain ⟨F, hF, -, -, hF_real, hF_ne⟩ := exists_analyticAt_one_primeEulerProduct_ofNormOne_ne_zero
    (mem_normOneAutomorphicCharacters_iff.mp ν.property) he hne hϖ
    (hS.union (hS.preimage (Function.Involutive.injective conjPlace_conjPlace).injOn))
  have hF_eq (s : ℝ) (hs : 1 < s) : F s = normOnePartialEulerProduct ν ϖ S s := by
    rw [normOnePartialEulerProduct_def, ofNormOneHom_apply]
    exact hF_real s hs
  -- `x ↦ F x` is continuous at `1` along the reals, and agrees with the Euler product for `x > 1`.
  have h_cont : Tendsto (fun x : ℝ ↦ F x) (𝓝[>] 1) (𝓝 (F 1)) :=
    (hF.continuousAt.comp_of_eq Complex.continuous_ofReal.continuousAt Complex.ofReal_one).tendsto
      |>.mono_left nhdsWithin_le_nhds
  exact ⟨F, h_cont.congr' (eventually_nhdsWithin_of_forall hF_eq), hF_eq, hF_ne⟩

/-- For a character `ν` of nonzero weight, uniformizers `ϖ` and a finite set `S`, the partial
Euler product `L^S(x, ν)` tends to `L^S(1, ν)` as `x → 1⁺`. -/
theorem tendsto_normOnePartialEulerProduct_normOnePartialLValue_one :
    Tendsto (fun x : ℝ ↦ normOnePartialEulerProduct ν ϖ S x) (𝓝[>] 1)
      (𝓝 (normOnePartialLValue ν ϖ S 1)) := by
  obtain ⟨F, h_tendsto, -, -⟩ := exists_tendsto_normOnePartialEulerProduct he hne hϖ hS
  rwa [normOnePartialLValue_one, h_tendsto.limUnder_eq]

/-- For a character `ν` of nonzero weight, uniformizers `ϖ` and a finite set `S`, the partial
L-value `L^S(z, ν)` does not vanish, in particular at every real `z ≥ 1`. -/
theorem normOnePartialLValue_ne_zero (z : ℝ) : normOnePartialLValue ν ϖ S z ≠ 0 := by
  obtain ⟨F, h_tendsto, hF_eq, hF_ne⟩ := exists_tendsto_normOnePartialEulerProduct he hne hϖ hS
  by_cases hz : 1 < z
  · rw [normOnePartialLValue_of_one_lt _ _ _ hz, ← hF_eq z hz]
    exact hF_ne z hz.le
  · rw [normOnePartialLValue_of_le_one _ _ _ (not_lt.1 hz), h_tendsto.limUnder_eq]
    simpa using hF_ne 1 le_rfl

/-- For a character `ν` of nonzero weight, uniformizers `ϖ` and a finite set `S`, the partial
L-value `x ↦ L^S(x, ν)` is continuous on `[1, ∞)`. -/
theorem continuousOn_normOnePartialLValue :
    ContinuousOn (normOnePartialLValue ν ϖ S) (Set.Ici 1) := by
  have hshift : (ofNormOneHom ν).shift = 0 := by
    rw [ofNormOneHom_apply]
    exact shift_ofNormOne _
  have hE : ContinuousOn (fun x : ℝ ↦ normOnePartialEulerProduct ν ϖ S x) (Set.Ioi 1) := by
    refine (continuousOn_primeEulerProduct fun v ↦ ?_).congr fun x _ ↦
      normOnePartialEulerProduct_def ν ϖ S x
    exact (norm_indicator_le_norm_self _ v).trans
      (norm_finiteComponent_eq_one_of_shift_eq_zero hshift v (ϖ v)).le
  intro x hx
  rcases (Set.mem_Ici.1 hx).eq_or_lt with rfl | hx1
  · -- at `1` the partial L-value is the limit of the Euler product from the right
    refine continuousWithinAt_Ioi_iff_Ici.1 ?_
    exact (tendsto_normOnePartialEulerProduct_normOnePartialLValue_one he hne hϖ hS).congr'
      (eventually_nhdsWithin_of_forall fun y hy ↦ (normOnePartialLValue_of_one_lt ν ϖ S hy).symm)
  · -- on `(1, ∞)` the partial L-value is the Euler product
    refine (((hE x hx1).continuousAt (Ioi_mem_nhds hx1)).congr ?_).continuousWithinAt
    filter_upwards [Ioi_mem_nhds hx1] with y hy
    exact (normOnePartialLValue_of_one_lt ν ϖ S hy).symm

/-- For a character `ν` of nonzero weight, uniformizers `ϖ` and a finite set `S`,
`L_*(S, ν, e) > 0` for every `e ∈ ℕ`. -/
theorem normOnePartialLValueProd_pos (k : ℕ) : 0 < normOnePartialLValueProd ν ϖ S k := by
  rw [normOnePartialLValueProd_def]
  exact mul_pos (pow_pos (finprod_mem_absNorm_pos S) _) (Finset.prod_pos fun z _ ↦
    pow_pos (norm_pos_iff.2 (normOnePartialLValue_ne_zero he hne hϖ hS z)) _)

/-- For a character `ν` of nonzero weight, uniformizers `ϖ` and a finite set `S`,
`L_*(S, ν, e) > 0` for every integer `e`. -/
theorem normOnePartialLValueProdInt_pos (k : ℤ) : 0 < normOnePartialLValueProdInt ν ϖ S k :=
  div_pos (normOnePartialLValueProd_pos he hne hϖ hS _)
    (normOnePartialLValueProd_pos he hne hϖ hS _)

/-- For a character `ν` of nonzero weight, uniformizers `ϖ` and a finite set `S`,
`L♯(S, ν, z) > 0` for every real `z`, in particular for `z ≥ 1`. -/
theorem normOnePartialLSharp_pos (z : ℝ) : 0 < normOnePartialLSharp ν ϖ S z :=
  mul_pos (norm_pos_iff.2 (normOnePartialLValue_ne_zero he hne hϖ hS z))
    (Real.rpow_pos_of_pos (finprod_mem_absNorm_pos S) _)

/-- For a character `ν` of nonzero weight, uniformizers `ϖ` and a finite set `S`, the downward
recursion `L_*(-e) = L♯(e + 1)² L_*(-(e + 1))` for `e ∈ ℕ`. -/
theorem normOnePartialLValueProdInt_neg_natCast_eq_normOnePartialLSharp_sq_mul (e : ℕ) :
    normOnePartialLValueProdInt ν ϖ S (-e) =
      normOnePartialLSharp ν ϖ S (e + 1 : ℕ) ^ 2 *
        normOnePartialLValueProdInt ν ϖ S (-(e + 1)) := by
  rw [normOnePartialLValueProdInt_neg, normOnePartialLValueProdInt_neg,
    normOnePartialLValueProdInt_natCast_add_one_eq_normOnePartialLSharp_sq_mul, mul_inv,
    mul_inv_cancel_left₀ (pow_pos (normOnePartialLSharp_pos he hne hϖ hS _) 2).ne']

/-- For a character `ν` of nonzero weight, uniformizers `ϖ` and a finite set `S`, the partial
L-value of `ν⁻¹` at a real `z` is the complex conjugate of that of `ν`. -/
theorem normOnePartialLValue_inv (z : ℝ) :
    normOnePartialLValue ν⁻¹ ϖ S z = conj (normOnePartialLValue ν ϖ S z) :=
  normOnePartialLValue_inv_of_tendsto
    (tendsto_normOnePartialEulerProduct_normOnePartialLValue_one he hne hϖ hS) z

omit hϖ hS in
/-- **The L-value product of a twisted character.** For a character `ν` of nonzero weight,
uniformizers `ϖ` normalized outside `S` and its conjugates, a finite set `S`, a character `ξ`
and a finite set `T` disjoint from `S`,
`L_*(S ∪ T, (ν ξ)⁻¹, s) = L_*(S, ν, s) (∏_{v ∈ T} N(v))^{s²} Λ(ν, s; ξ)²`. -/
theorem normOnePartialLValueProd_union_mul_inv
    (hϖS : ∀ v ∉ S ∪ conjPlace ⁻¹' S, Valued.v (ϖ v : v.adicCompletion E) = WithZero.exp (-1))
    (hS : S.Finite) (ξ : normOneAutomorphicCharacters E)
    {T : Set (HeightOneSpectrum (𝓞 E))} (hT : T.Finite) (hST : Disjoint S T) (s : ℕ) :
    normOnePartialLValueProd (ν * ξ)⁻¹ ϖ (S ∪ T) s =
      normOnePartialLValueProd ν ϖ S s * (∏ᶠ v ∈ T, (v.asIdeal.absNorm : ℝ)) ^ s ^ 2 *
        normOnePartialLRatioProd ν ϖ S ξ T s ^ 2 := by
  classical
  choose u hu using fun v : HeightOneSpectrum (𝓞 E) ↦ exists_unit_valued_eq_exp E v (-1)
  let ψ (v : HeightOneSpectrum (𝓞 E)) := if v ∈ S ∪ conjPlace ⁻¹' S then u v else ϖ v
  have hψ (v) : Valued.v (ψ v : v.adicCompletion E) = WithZero.exp (-1) := by
    by_cases hv : v ∈ S ∪ conjPlace ⁻¹' S
    · simpa only [ψ, ite_eq_left hv] using hu v
    · simpa only [ψ, ite_eq_right hv] using hϖS v hv
  have hEq : ∀ v ∉ S ∪ conjPlace ⁻¹' S, ϖ v = ψ v :=
    fun v hv ↦ by simp only [ψ, ite_eq_right hv]
  have hEqUnion : ∀ v ∉ (S ∪ T) ∪ conjPlace ⁻¹' (S ∪ T), ϖ v = ψ v :=
    fun v hv ↦ hEq v fun hvS ↦ hv
      (Set.union_subset_union Set.subset_union_left (Set.preimage_mono Set.subset_union_left) hvS)
  rw [normOnePartialLValueProd_congr_uniformizers (ν * ξ)⁻¹ ϖ (S ∪ T) hEqUnion,
    normOnePartialLValueProd_congr_uniformizers ν ϖ S hEq,
    normOnePartialLRatioProd_congr_uniformizers ν ϖ S hEq]
  have hL (z : ℕ) (_ : z ∈ Finset.Icc 1 s) : normOnePartialLValue ν⁻¹ ψ S z ≠ 0 := by
    rw [normOnePartialLValue_inv he hne hψ hS]
    exact (map_ne_zero _).mpr (normOnePartialLValue_ne_zero he hne hψ hS z)
  rw [normOnePartialLValueProd_union_eq_mul_prod_div ν⁻¹ ψ S (ν * ξ)⁻¹ hS hT s hL,
    normOnePartialLValueProd_inv, hST.sdiff_eq_right, normOnePartialLRatioProd_def]

omit hϖ hS in
/-- **The L-value product of a twisted character.** For a character `ν` of nonzero weight,
uniformizers `ϖ` normalized outside `S` and its conjugates, a finite set `S`, a character `ξ`
and a finite set `T` disjoint from `S`,
`L_*(S ∪ T, ν ξ, s) = L_*(S, ν, s) (∏_{v ∈ T} N(v))^{s²} Λ(ν, s; ξ)²`. -/
theorem normOnePartialLValueProd_union_mul
    (hϖS : ∀ v ∉ S ∪ conjPlace ⁻¹' S, Valued.v (ϖ v : v.adicCompletion E) = WithZero.exp (-1))
    (hS : S.Finite) (ξ : normOneAutomorphicCharacters E)
    {T : Set (HeightOneSpectrum (𝓞 E))} (hT : T.Finite) (hST : Disjoint S T) (s : ℕ) :
    normOnePartialLValueProd (ν * ξ) ϖ (S ∪ T) s =
      normOnePartialLValueProd ν ϖ S s * (∏ᶠ v ∈ T, (v.asIdeal.absNorm : ℝ)) ^ s ^ 2 *
        normOnePartialLRatioProd ν ϖ S ξ T s ^ 2 := by
  rw [← normOnePartialLValueProd_inv,
    normOnePartialLValueProd_union_mul_inv he hne hϖS hS ξ hT hST]

/-- For a character `ν` of nonzero weight, uniformizers `ϖ` and a finite set `S`, the ratio
product at the trivial character with `T = ∅` is `1`. -/
theorem normOnePartialLRatioProd_one_empty (s : ℕ) :
    normOnePartialLRatioProd ν ϖ S 1 ∅ s = 1 := by
  rw [normOnePartialLRatioProd_def]
  refine Finset.prod_eq_one fun z _ ↦ ?_
  rw [mul_one, Set.union_empty, div_self]
  rw [norm_ne_zero_iff, normOnePartialLValue_inv he hne hϖ hS]
  exact (map_ne_zero _).mpr (normOnePartialLValue_ne_zero he hne hϖ hS z)

end NonzeroWeight

end TauCeti.GlobalNumberFields.HeckeCharacter
