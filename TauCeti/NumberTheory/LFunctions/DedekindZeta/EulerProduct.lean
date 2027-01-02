/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.DedekindZeta.EulerKronecker
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Analytic
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Restrict
import TauCeti.NumberTheory.LFunctions.DedekindZeta.Nonvanishing

/-!
# The Euler product of the Dedekind zeta function away from finitely many primes

Remove from the Euler product of `ζ_K` the factors at a finite set `S` of height-one primes.
On `Re s > 1` the remaining product is `(s - 1)⁻¹ M_S(s)`, where

`M_S(s) = (s - 1) ζ_K(s) ∏_{v ∈ S} (1 - N(v) ^ (-s))`

is entire, through `TauCeti.LFunctions.dedekindZetaPoleRemoved`, and does not vanish on the
closed half-plane `Re s ≥ 1`. So the partial Euler product has a simple pole at `s = 1` and no
other zeros or poles on `Re s ≥ 1`. This is the scalar input of equidistribution theorems
for classes attached to the primes of `K` outside `S`, such as Serre's criterion
(J.-P. Serre, *Abelian ℓ-adic representations and elliptic curves*, Chapter I, Appendix).

The nonvanishing rests on `TauCeti.LFunctions.dedekindZetaC_ne_zero_of_one_le_re` and on the
positivity of the residue `NumberField.dedekindZeta_residue K`.
-/

public section

open IsDedekindDomain NumberField

namespace TauCeti.LFunctions

variable {K : Type*} [Field K] [NumberField K]

/-- The pole-removed Dedekind zeta function `(s - 1) ζ_K(s)` does not vanish on `Re s ≥ 1`. -/
theorem dedekindZetaPoleRemoved_ne_zero_of_one_le_re {s : ℂ} (hs : 1 ≤ s.re) :
    dedekindZetaPoleRemoved K s ≠ 0 := by
  rcases eq_or_ne s 1 with rfl | h₁
  · rw [dedekindZetaPoleRemoved_one]
    exact Complex.ofReal_ne_zero.mpr (dedekindZeta_residue_pos K).ne'
  · rw [dedekindZetaPoleRemoved_apply_of_ne_one K h₁]
    exact mul_ne_zero (sub_ne_zero.mpr h₁) (dedekindZetaC_ne_zero_of_one_le_re K hs h₁)

variable (S : Finset (HeightOneSpectrum (𝓞 K)))

/-- The factor `(s - 1) ζ_K(s) ∏_{v ∈ S} (1 - N(v) ^ (-s))` is analytic at every `s`. -/
theorem analyticAt_dedekindZetaPoleRemoved_mul_prod_one_sub_absNorm_cpow_neg (s : ℂ) :
    AnalyticAt ℂ (fun s ↦ dedekindZetaPoleRemoved K s *
      ∏ v ∈ S, (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))) s :=
  (analyticAt_dedekindZetaPoleRemoved K s).mul <| Finset.analyticAt_fun_prod _ fun v _ ↦
    analyticAt_const.sub <| AnalyticAt.cpow analyticAt_const analyticAt_id.neg <|
      Complex.natCast_mem_slitPlane.mpr (Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot)

/-- The factor `(s - 1) ζ_K(s) ∏_{v ∈ S} (1 - N(v) ^ (-s))` does not vanish on `Re s ≥ 1`. -/
theorem dedekindZetaPoleRemoved_mul_prod_one_sub_absNorm_cpow_neg_ne_zero {s : ℂ}
    (hs : 1 ≤ s.re) :
    dedekindZetaPoleRemoved K s * ∏ v ∈ S, (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) ≠ 0 :=
  mul_ne_zero (dedekindZetaPoleRemoved_ne_zero_of_one_le_re hs)
    (prod_one_sub_absNorm_cpow_neg_ne_zero S (zero_lt_one.trans_le hs))

/-- **The Euler product of `ζ_K` away from `S`.** For `Re s > 1`, the product of the local
factors `(1 - N(v) ^ (-s))⁻¹` over the height-one primes `v ∉ S` converges to
`(s - 1)⁻¹ (s - 1) ζ_K(s) ∏_{v ∈ S} (1 - N(v) ^ (-s))`, with the middle factor the pole-removed
Dedekind zeta function. -/
theorem dedekindZeta_eulerProduct_compl_hasProd {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S} ↦
        (1 - (Ideal.absNorm v.val.asIdeal : ℂ) ^ (-s))⁻¹)
      ((s - 1)⁻¹ * (dedekindZetaPoleRemoved K s *
        ∏ v ∈ S, (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))) := by
  classical
  have h₁ : s ≠ 1 := fun h ↦ by simp [h] at hs
  have hne (v : HeightOneSpectrum (𝓞 K)) : 1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s) ≠ 0 := by
    simpa using prod_one_sub_absNorm_cpow_neg_ne_zero {v} (zero_lt_one.trans hs)
  -- Multiply the full Euler product by the finitely many factors `1 - N(v) ^ (-s)`, `v ∈ S`.
  have hfin : HasProd (fun v : HeightOneSpectrum (𝓞 K) ↦
      if v ∈ S then 1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s) else 1)
      (∏ v ∈ S, (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))) := by
    simpa [Finset.prod_ite_mem] using
      hasProd_prod_of_ne_finset_one (s := S) (f := fun v : HeightOneSpectrum (𝓞 K) ↦
        if v ∈ S then 1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s) else 1) fun v hv ↦ by simp [hv]
  have hmul := (dedekindZeta_eulerProduct_hasProd (K := K) hs).mul hfin
  rw [← dedekindZetaC_eq_dedekindZeta K hs, ← inv_mul_cancel_left₀ (sub_ne_zero.mpr h₁)
    (dedekindZetaC K s), ← dedekindZetaPoleRemoved_apply_of_ne_one K h₁, mul_assoc] at hmul
  have heq : (fun v : HeightOneSpectrum (𝓞 K) ↦ (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))⁻¹ *
      if v ∈ S then 1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s) else 1) =
      (S : Set (HeightOneSpectrum (𝓞 K)))ᶜ.mulIndicator
        fun v ↦ (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))⁻¹ := by
    funext v
    by_cases hv : v ∈ S <;> simp [hv, hne v]
  rw [heq, ← hasProd_subtype_iff_mulIndicator] at hmul
  exact (Equiv.subtypeEquivRight fun v ↦ Finset.mem_coe.not).hasProd_iff.mpr hmul

end TauCeti.LFunctions
