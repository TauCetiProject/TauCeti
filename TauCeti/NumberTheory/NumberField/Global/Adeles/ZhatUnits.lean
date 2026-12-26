/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.AddChar
public import TauCeti.Data.Rat.EqOneOrNegOnePair
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.IntegralGL
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.ClassGroup

/-!
# Units of `Ô_ℚ` in the finite adeles of a number field

Let `K` be a number field and `Ô_ℚ` the integral finite adeles of `ℚ`. The units of `Ô_ℚ` map to
the units of `𝔸ᶠ[K]` along `ℚ ⊆ K` (`NumberField.zhatUnitsMap`). Such an image lies in the
diagonal copy of `K` only if it is `±1`: the finite adelic trace character `ψ_f` is unchanged by
multiplication with a unit of `Ô_ℚ`
(`TauCeti.GlobalNumberFields.finiteAdeleAddChar_zhatUnitsMap_mul_eq_one_iff`), so if the unit is
`b ∈ K` then `Tr (b t) ∈ ℤ ↔ Tr t ∈ ℤ` for all `t ∈ K`, which forces `b = ±1`. Conversely,
every finite idele of `ℚ`, read in `𝔸ᶠ[K]`, is such an image after multiplication by a positive
rational number, since `𝔸_{ℚ,f}^× = ℚ_{>0} · Ô_ℚ^×`.

## Main results

* `NumberField.eq_one_or_eq_neg_one_of_zhatUnitsMap_eq_algebraMap`: a unit of `Ô_ℚ` that lies in
  `K` inside `𝔸ᶠ[K]` is `±1`.
* `NumberField.exists_pos_algebraMap_mul_finiteAdeleExtension_eq`: a finite idele of `ℚ`, read in
  `𝔸ᶠ[K]`, times a positive rational number is the image of a unit of `Ô_ℚ`.
* `NumberField.scalar_zhatUnitsMap_mem_range_integralGL`: the scalar matrices of `Ô_ℚ^×` lie in
  `GL_n(Ô_K)`.

## References

* https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, file
  `src/Lib/Shimura/HeckeTower/HeckeData.lean` (the proof of `New.Variety.IsFrameFor.unique`);
  Apache 2.0, descended from https://github.com/lsernau/grh-lean.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Module TauCeti TauCeti.GlobalNumberFields
open scoped NumberField.AdeleRing

namespace NumberField

variable {K : Type*} [Field K] [NumberField K]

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
    simp [finiteAdeleAddChar_algebraMap, numberFieldTraceChar_apply_eq_one_iff, T]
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


variable (K) in
/-- **Finite ideles of `ℚ` in a number field.** The image in `𝔸_{K,f}` of a finite idele of `ℚ`
becomes the image of an everywhere-integral unit `ε ∈ Ô_ℚ^×` after multiplication by a positive
rational number. -/
theorem exists_pos_algebraMap_mul_finiteAdeleExtension_eq (a : (𝔸ᶠ[ℚ])ˣ) :
    ∃ c : ℚ, 0 < c ∧ ∃ ε : (integralAdeles ℤ ℚ)ˣ,
      algebraMap K 𝔸ᶠ[K] c * finiteAdeleExtension (𝓞 ℚ) ℚ (𝓞 K) K a = zhatUnitsMap K ε := by
  -- pass from the finite adeles of `ℚ` over `𝓞 ℚ` to those over `ℤ` along `𝓞 ℚ ≃ ℤ`
  let : Algebra (𝓞 ℚ) ℤ := Rat.ringOfIntegersEquiv.toRingHom.toAlgebra
  have : IsScalarTower (𝓞 ℚ) ℤ ℚ := .of_algebraMap_eq fun x ↦ by
    simp [RingHom.algebraMap_toAlgebra, Rat.ringOfIntegersEquiv_apply_coe]
  have : Algebra.IsIntegral (𝓞 ℚ) ℤ :=
    .of_surjective (Algebra.ofId (𝓞 ℚ) ℤ) Rat.ringOfIntegersEquiv.surjective
  obtain ⟨q, hq, ε, hb⟩ := exists_pos_eq_algebraMap_mul_integralAdeles
    (Units.map (finiteAdeleExtension (𝓞 ℚ) ℚ ℤ ℚ).toMonoidHom a)
  refine ⟨q⁻¹, inv_pos.2 hq, ε, ?_⟩
  have h : finiteAdeleExtension (𝓞 ℚ) ℚ (𝓞 K) K a =
      finiteAdeleExtension ℤ ℚ (𝓞 K) K (algebraMap ℚ _ q * (ε : integralAdeles ℤ ℚ)) := by
    rw [← hb, ← finiteAdeleExtension_comp (𝓞 ℚ) ℚ ℤ ℚ (𝓞 K) K, Units.coe_map,
      RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, RingHom.comp_apply]
  rw [h, map_mul, finiteAdeleExtension_algebraMap, coe_zhatUnitsMap, ← mul_assoc,
    ← map_mul]
  simp [hq.ne']

/-- The scalar matrix of a unit of `Ô_ℚ`, read in `𝔸ᶠ[K]`, lies in `GL_n(Ô_K)`. -/
theorem scalar_zhatUnitsMap_mem_range_integralGL {n : Type*} [Fintype n] [DecidableEq n]
    (ε : (integralAdeles ℤ ℚ)ˣ) :
    Matrix.GeneralLinearGroup.scalar n (zhatUnitsMap K ε) ∈ (integralGL K n (R := 𝓞 K)).range := by
  refine mem_range_integralGL_iff.2 ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
  · rcases eq_or_ne i j with rfl | h
    · simpa [-coe_zhatUnitsMap, -mem_integralAdeles] using zhatUnitsMap_mem_integralAdeles ε
    · simp [h, zero_mem, -mem_integralAdeles]
  · rw [← map_inv, ← map_inv]
    rcases eq_or_ne i j with rfl | h
    · simpa [-coe_zhatUnitsMap, -map_inv, -mem_integralAdeles] using
        zhatUnitsMap_mem_integralAdeles (E := K) ε⁻¹
    · simp [h, zero_mem, -map_inv, -mem_integralAdeles]

end NumberField
