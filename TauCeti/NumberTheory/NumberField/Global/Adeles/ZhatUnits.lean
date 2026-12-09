/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.AddChar
public import TauCeti.Data.Rat.EqOneOrNegOnePair

/-!
# Units of `Ô_ℚ` in the finite adeles of a number field

Let `K` be a number field and `Ô_ℚ` the integral finite adeles of `ℚ`. The units of `Ô_ℚ` map to
the units of `𝔸ᶠ[K]` along `ℚ ⊆ K` (`NumberField.zhatUnitsMap`).

* Their images are integral, in `Ô_K`.
* Such an image lies in the diagonal copy of `K` only if it is `±1`: the finite adelic trace
  character `ψ_f` is unchanged by multiplication with a unit of `Ô_ℚ`
  (`TauCeti.GlobalNumberFields.finiteAdeleAddChar_zhatUnitsMap_mul_eq_one_iff`), so if the unit is
  `b ∈ K` then `Tr (b t) ∈ ℤ ↔ Tr t ∈ ℤ` for all `t ∈ K`, which forces `b = ±1`.

## Main results

* `NumberField.zhatUnitsMap_mem_integralAdeles`: units of `Ô_ℚ` are integral in `𝔸ᶠ[K]`.
* `NumberField.eq_one_or_eq_neg_one_of_zhatUnitsMap_eq_algebraMap`: a unit of `Ô_ℚ` that lies in
  `K` inside `𝔸ᶠ[K]` is `±1`.

## References

* https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, file
  `src/Lib/Shimura/HeckeTower/HeckeData.lean` (the proof of `New.Variety.IsFrameFor.unique`);
  Apache 2.0, descended from https://github.com/lsernau/grh-lean.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Module TauCeti TauCeti.GlobalNumberFields

namespace NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- Units of the integral finite adeles `Ô_ℚ` of `ℚ`, read in `𝔸ᶠ[K]`, are integral. -/
theorem zhatUnitsMap_mem_integralAdeles (ε : (integralAdeles ℤ ℚ)ˣ) :
    (zhatUnitsMap K ε : FiniteAdeleRing (𝓞 K) K) ∈ integralAdeles (𝓞 K) K := by
  rw [coe_zhatUnitsMap, mem_integralAdeles]
  intro w
  rw [finiteAdeleExtension_apply]
  exact HeightOneSpectrum.adicCompletionExtension_mem_adicCompletionIntegers ℚ K _ w
    ⟨_, mem_integralAdeles.1 (ε : integralAdeles ℤ ℚ).property (w.under ℤ)⟩

/-- **Units of `Ô_ℚ` in a number field.** If a unit `ε` of the integral finite adeles of `ℚ`,
read in `𝔸ᶠ[K]` (`NumberField.zhatUnitsMap`), is the diagonal image of `b ∈ K`, then `b = 1` or
`b = -1`. -/
theorem eq_one_or_eq_neg_one_of_zhatUnitsMap_eq_algebraMap {ε : (integralAdeles ℤ ℚ)ˣ} {b : K}
    (h : (zhatUnitsMap K ε : FiniteAdeleRing (𝓞 K) K) = algebraMap K _ b) : b = 1 ∨ b = -1 := by
  set T := Algebra.trace ℚ K
  -- the finite adelic character is unchanged by `ε`, so `Tr (b t) ∈ ℤ ↔ Tr t ∈ ℤ`
  -- `Tr t ∈ ℤ` exactly when `ψ_f` is trivial on the diagonal image of `t`
  have hchar (t : K) : T t ∈ Set.range ((↑) : ℤ → ℚ) ↔
      finiteAdeleAddChar K (algebraMap K (FiniteAdeleRing (𝓞 K) K) t) = 1 := by
    simp [finiteAdeleAddChar_algebraMap, numberFieldTraceChar_apply_eq_one_iff, T,
      RingHom.mem_range]
  have hb (t : K) : T (b * t) ∈ Set.range ((↑) : ℤ → ℚ) ↔ T t ∈ Set.range ((↑) : ℤ → ℚ) := by
    rw [hchar, hchar, map_mul, ← h, finiteAdeleAddChar_zhatUnitsMap_mul_eq_one_iff]
  have hT (r : ℚ) (t : K) : T (algebraMap ℚ K r * t) = r * T t := by
    rw [← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul]
  -- `Tr (b ·)` vanishes on the kernel of the trace: every rational multiple `r t` has
  -- `Tr (r t) = 0 ∈ ℤ`, so `Tr (b r t) = r Tr (b t) ∈ ℤ` for all rational `r`
  have hker (t : K) (ht : T t = 0) : T (b * t) = 0 := by
    refine Rat.eq_zero_of_forall_mul_mem_range fun r ↦ ?_
    have hrt : T (algebraMap ℚ K r * t) = 0 := by simp only [hT, ht, mul_zero]
    have hbrt : T (b * (algebraMap ℚ K r * t)) = T (b * t) * r := by
      simp only [mul_left_comm b, hT, mul_comm r]
    have := (hb (algebraMap ℚ K r * t)).2 ⟨0, by rw [hrt, Int.cast_zero]⟩
    rwa [hbrt] at this
  -- so `Tr (b t) = q Tr t` for `q = Tr (b t₀)`, where `Tr t₀ = 1`
  have hd : (finrank ℚ K : ℚ) ≠ 0 := by exact_mod_cast finrank_pos.ne'
  set t₀ : K := algebraMap ℚ K (finrank ℚ K : ℚ)⁻¹
  have ht₀ : T t₀ = 1 := by
    rw [Algebra.trace_algebraMap, nsmul_eq_mul, mul_inv_cancel₀ hd]
  set q := T (b * t₀)
  have hq (t : K) : T (b * t) = q * T t := by
    -- `s = t - Tr t · t₀` has trace `0`, and `Tr (b s) = Tr (b t) - Tr t · q`
    set s := t - algebraMap ℚ K (T t) * t₀
    have hs : T s = 0 := by simp only [s, map_sub, hT, ht₀, mul_one, sub_self]
    have hbs : T (b * s) = T (b * t) - T t * q := by
      simp only [s, mul_sub, map_sub, mul_left_comm b, hT, q]
    have h0 := hker s hs
    rw [hbs, sub_eq_zero] at h0
    rw [h0, mul_comm]
  -- the trace form is nondegenerate, so `b = q`
  have hbq : b = algebraMap ℚ K q := by
    rw [← sub_eq_zero]
    refine (traceForm_nondegenerate ℚ K).1 _ fun t ↦ ?_
    rw [Algebra.traceForm_apply, sub_mul, map_sub, hq, hT, sub_self]
  -- `q s ∈ ℤ ↔ s ∈ ℤ` for every rational `s`, which forces `q = ±1`
  have hs (s : ℚ) : q * s ∈ Set.range ((↑) : ℤ → ℚ) ↔ s ∈ Set.range ((↑) : ℤ → ℚ) := by
    simpa only [hq, hT, ht₀, mul_one] using hb (algebraMap ℚ K s * t₀)
  rw [hbq]
  rcases Rat.eq_one_or_eq_neg_one_of_forall_mul_mem_range_iff hs with h1 | h1 <;> simp [h1]

end NumberField
