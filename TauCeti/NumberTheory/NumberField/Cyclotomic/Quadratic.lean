/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic

/-!
# Coordinates in quadratic cyclotomic fields

Let `K` be an `n`-th cyclotomic extension of `ℚ` and `ζ` a primitive `n`-th root of unity, so that
`𝓞 K = ℤ[ζ]` with integral power basis `1, ζ, …, ζ ^ (φ n - 1)`. When `φ n = 2`, that is for
`n ∈ {3, 4, 6}`, this file records the coordinates of `𝓞 K` in the basis `1, ζ`:

* `IsPrimitiveRoot.exists_intCast_add_intCast_mul_toInteger_eq`: if `φ n ≤ 2`, every element of
  `𝓞 K` is `a + b ζ` for integers `a` and `b`;
* `IsPrimitiveRoot.intCast_add_intCast_mul_toInteger_inj`: if `2 ≤ φ n`, the coordinates are unique;
* `IsPrimitiveRoot.intCast_dvd_intCast_add_intCast_mul_toInteger_iff`: if `2 ≤ φ n`, an integer
  divides `a + b ζ` exactly when it divides both `a` and `b`. This holds in the ring of integers
  of any field `K` of characteristic zero containing `ζ`, since `𝓞 K ∩ ℚ(ζ) = ℤ[ζ]`.
-/

public section

open NumberField IntermediateField

namespace IsPrimitiveRoot

variable {K : Type*} [Field K] [CharZero K] {n : ℕ} [NeZero n] {ζ : K} (hζ : IsPrimitiveRoot ζ n)

/-- If `φ n ≤ 2`, every element of `𝓞 K = ℤ[ζ]` is `a + b ζ` for integers `a` and `b`. -/
theorem exists_intCast_add_intCast_mul_toInteger_eq [IsCyclotomicExtension {n} ℚ K]
    (hn : n.totient ≤ 2) (x : 𝓞 K) : ∃ a b : ℤ, (a : 𝓞 K) + b * hζ.toInteger = x := by
  obtain ⟨p, hp, rfl⟩ := hζ.integralPowerBasis.exists_eq_aeval x
  rw [Polynomial.eq_X_add_C_of_natDegree_le_one (p := p) (by simp at hp; omega)]
  exact ⟨p.coeff 0, p.coeff 1, by simp [add_comm]⟩

/-- The forward direction of `intCast_dvd_intCast_add_intCast_mul_toInteger_iff` when `K` is the
cyclotomic field `ℚ(ζ)`, read off from the coordinates in the integral power basis of `𝓞 K`. -/
private theorem dvd_and_dvd_of_intCast_dvd [IsCyclotomicExtension {n} ℚ K] (hn : 2 ≤ n.totient)
    {m a b : ℤ} (h : (m : 𝓞 K) ∣ a + b * hζ.toInteger) : m ∣ a ∧ m ∣ b := by
  obtain ⟨y, hy⟩ := h
  have hdim : 2 ≤ hζ.integralPowerBasis.dim := hζ.integralPowerBasis_dim ▸ hn
  let B := hζ.integralPowerBasis.basis
  let i₀ : Fin hζ.integralPowerBasis.dim := ⟨0, by omega⟩
  let i₁ : Fin hζ.integralPowerBasis.dim := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  have hy' : m • y = a • B i₀ + b • B i₁ := by
    simpa [B, i₀, i₁, zsmul_eq_mul] using hy.symm
  have h₀ := B.dvd_coord_smul i₀ y m
  have h₁ := B.dvd_coord_smul i₁ y m
  rw [hy'] at h₀ h₁
  simpa [Finsupp.single_apply, hne, hne.symm, -zsmul_eq_mul] using And.intro h₀ h₁

/-- If `2 ≤ φ n`, an integer `m` divides `a + b ζ` in `𝓞 K` exactly when it divides both
coordinates. Here `K` is any field of characteristic zero containing `ζ`, not necessarily `ℚ(ζ)`. -/
theorem intCast_dvd_intCast_add_intCast_mul_toInteger_iff (hn : 2 ≤ n.totient) {m a b : ℤ} :
    (m : 𝓞 K) ∣ a + b * hζ.toInteger ↔ m ∣ a ∧ m ∣ b := by
  refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun ⟨ha, hb⟩ ↦ ?_⟩
  · -- Descend to the cyclotomic subfield `F = ℚ(ζ)`: `y = (a + b ζ) / m` lies in `𝓞 F`.
    let F := ℚ⟮ζ⟯
    have : IsCyclotomicExtension {n} ℚ F := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
    have hζF : IsPrimitiveRoot (AdjoinSimple.gen ℚ ζ) n :=
      hζ.of_map_of_injective (f := F.val) Subtype.val_injective
    have hζK : ((hζF.toInteger : F) : K) = ζ := by
      rw [hζF.coe_toInteger, AdjoinSimple.coe_gen]
    have hyK : (a + b * ζ : K) = m * y := by
      have := congrArg (algebraMap (𝓞 K) K) hy
      simp only [map_add, map_mul, map_intCast, ← RingOfIntegers.coe_eq_algebraMap] at this
      rwa [hζ.coe_toInteger] at this
    refine hζF.dvd_and_dvd_of_intCast_dvd hn ?_
    rcases eq_or_ne m 0 with rfl | hm
    · exact ⟨0, RingOfIntegers.ext <| Subtype.ext <| by simpa [hζK] using hyK⟩
    have hyF : (y : K) ∈ F := by
      rw [← mul_div_cancel_left₀ (y : K) (Int.cast_ne_zero.mpr hm), ← hyK]
      exact div_mem (add_mem (intCast_mem _ _)
        (mul_mem (intCast_mem _ _) (mem_adjoin_simple_self ℚ ζ))) (intCast_mem _ _)
    have hyI : IsIntegral ℤ (⟨y, hyF⟩ : F) := by
      rw [← isIntegral_algebraMap_iff (B := K), IntermediateField.algebraMap_apply,
        Subtype.coe_mk, RingOfIntegers.coe_eq_algebraMap]
      exact y.isIntegral_coe
    obtain ⟨y', hy'⟩ : ∃ y' : 𝓞 F, (algebraMap (𝓞 F) F y' : K) = y :=
      ⟨⟨⟨y, hyF⟩, (mem_integralClosure_iff ℤ F).mpr hyI⟩, by
        rw [RingOfIntegers.map_mk, Subtype.coe_mk]⟩
    rw [← hy'] at hyK
    exact Dvd.intro y' <| RingOfIntegers.ext <| Subtype.ext <| by simpa [hζK] using hyK.symm
  · exact dvd_add (Int.cast_dvd_cast _ _ ha) (dvd_mul_of_dvd_left (Int.cast_dvd_cast _ _ hb) _)

/-- The coordinates of an integral linear combination of `1` and `ζ` are unique if `2 ≤ φ n`. -/
theorem intCast_add_intCast_mul_toInteger_inj (hn : 2 ≤ n.totient) {a b c d : ℤ} :
    (a : 𝓞 K) + b * hζ.toInteger = c + d * hζ.toInteger ↔ a = c ∧ b = d := by
  have h := hζ.intCast_dvd_intCast_add_intCast_mul_toInteger_iff hn
    (m := 0) (a := a - c) (b := b - d)
  rw [Int.cast_zero, zero_dvd_iff, zero_dvd_iff, zero_dvd_iff, sub_eq_zero, sub_eq_zero,
    Int.cast_sub, Int.cast_sub, sub_mul, sub_add_sub_comm, sub_eq_zero] at h
  exact h

end IsPrimitiveRoot
