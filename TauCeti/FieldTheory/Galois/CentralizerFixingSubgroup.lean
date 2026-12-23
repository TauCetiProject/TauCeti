/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Int.TypeTags
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.GroupTheory.ResiduallyFinite
public import Mathlib.GroupTheory.Subgroup.Centralizer

import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import TauCeti.FieldTheory.ArtinSchreier.Basic
import TauCeti.FieldTheory.Kummer.Character
import TauCeti.GroupTheory.ResiduallyFinite

/-!
# Automorphisms commuting with the Galois group of an intermediate field

Let `Ω / K` be a Galois extension with `Ω` separably closed, `L` an intermediate field and
`σ ∈ Gal(Ω/K)` an automorphism commuting with every element of `Gal(Ω/L)`. Then `σ` acts trivially
on the abelian extensions of `L`, as far as roots of unity allow, and Kummer theory and
Artin–Schreier theory turn this into statements about `L` alone:

* if `σ` raises the `n`-th roots of unity to the power `m`, where `n` is invertible in `K`, then
  `σ a / a ^ m` is an `n`-th power in `L` for every `a ≠ 0` in `L`;
* in characteristic `p`, `σ a - a` has the form `c ^ p - c` with `c ∈ L` for every `a ∈ L`.

Both are proved by applying `σ` to a root `α` of `X ^ n - a` or of `X ^ p - X - a`: the element
`σ α / α ^ m` or `σ α - α` is fixed by `Gal(Ω/L)`, because `σ` commutes with that group.

If `Lˣ` carries a homomorphism to `ℤ` which is nonzero on some element of `K`, such as a discrete
valuation, then comparing valuations in the Kummer relation shows that `σ` fixes all roots of unity.
In characteristic zero `σ a / a` is then an `n`-th power in `L` for every `n`, so `σ` is trivial on
`L` when `Lˣ` is residually finite.

## Main results

* `IntermediateField.exists_pow_mul_zpow_eq_apply`: the Kummer relation
  `c ^ n * a ^ m = σ a`.
* `IntermediateField.exists_pow_sub_self_eq_apply_sub_self`: the Artin–Schreier relation
  `c ^ p - c = σ a - a`.
* `IntermediateField.apply_eq_self_of_pow_eq_one_of_mem_centralizer`: in the presence of a
  homomorphism `Lˣ → ℤ` which is nonzero on an element of `K`, `σ` fixes all roots of unity.
* `IntermediateField.mem_fixingSubgroup_of_mem_centralizer`: if moreover `K` has characteristic
  zero and `Lˣ` is residually finite, then `σ` is trivial on `L`.
-/

public section

namespace IntermediateField

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω] [IsSepClosed Ω]
  (L : IntermediateField K Ω) {σ : Gal(Ω/K)}

/-- **Kummer theory for a commuting automorphism.** Let `σ` commute with `Gal(Ω/L)` and raise the
`n`-th roots of unity of `Ω` to the power `m`, where `n` is invertible in `K`. Then `σ a` and
`a ^ m` differ by the `n`-th power of an element of `L`, for every `a` in `L`. -/
theorem exists_pow_mul_zpow_eq_apply {n : ℕ} {m : ℤ} (hn : (n : K) ≠ 0)
    (hσ : σ ∈ Subgroup.centralizer (L.fixingSubgroup : Set Gal(Ω/K)))
    (hm : ∀ ζ : Ω, ζ ^ n = 1 → σ ζ = ζ ^ m) (a : L) :
    ∃ c : L, (c : Ω) ^ n * (a : Ω) ^ m = σ a := by
  have : NeZero (n : Ω) := ⟨by simpa using (map_ne_zero (algebraMap K Ω)).2 hn⟩
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  obtain rfl | ha := eq_or_ne a 0
  · exact ⟨0, by simp [hn0]⟩
  have ha0 : (a : Ω) ≠ 0 := by simpa using ha
  obtain ⟨α, hα⟩ := IsSepClosed.exists_pow_nat_eq (a : Ω) n
  have hα0 : α ≠ 0 := by rintro rfl; exact ha0 (by rw [← hα, zero_pow hn0])
  refine ⟨⟨σ α / α ^ m, ?_⟩, ?_⟩
  · rw [← InfiniteGalois.fixedField_fixingSubgroup L, mem_fixedField_iff]
    intro τ hτ
    have hστ : τ (σ α) = σ (τ α) := by
      simpa using DFunLike.congr_fun (Subgroup.mem_centralizer_iff.1 hσ τ hτ) α
    have hζ : (τ α / α) ^ n = 1 := TauCeti.apply_div_pow_eq_one hα0 <| by
      rw [hα]
      exact (mem_fixingSubgroup_iff L τ).1 hτ a a.property
    have h : σ (τ α) / σ α = τ α ^ m / α ^ m := by simpa [div_zpow] using hm _ hζ
    have hτα0 : τ α ≠ 0 := (map_ne_zero τ).2 hα0
    have hσα0 : σ α ≠ 0 := (map_ne_zero σ).2 hα0
    rw [map_div₀, map_zpow₀, hστ]
    field_simp at h ⊢
    linear_combination h
  · have hσα : σ α ^ n = σ a := by rw [← map_pow, hα]
    have hαm : (α ^ m) ^ n = (a : Ω) ^ m := by rw [← hα, ← zpow_natCast, zpow_comm, zpow_natCast]
    have ham : (a : Ω) ^ m ≠ 0 := zpow_ne_zero m ha0
    simp [div_pow, hσα, hαm, ham]

/-- **Artin–Schreier theory for a commuting automorphism.** In characteristic `p`, if `σ` commutes
with `Gal(Ω/L)` then `σ a - a` has the form `c ^ p - c` with `c` in `L`, for every `a` in `L`. -/
theorem exists_pow_sub_self_eq_apply_sub_self {p : ℕ} [Fact p.Prime] [CharP K p]
    (hσ : σ ∈ Subgroup.centralizer (L.fixingSubgroup : Set Gal(Ω/K))) (a : L) :
    ∃ c : L, (c : Ω) ^ p - c = σ a - a := by
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  obtain ⟨α, hα⟩ := IsSepClosed.exists_root_C_mul_X_pow_add_C_mul_X_add_C' p p (1 : Ω) (-1)
    (-(a : Ω)) dvd_rfl (Fact.out : p.Prime).two_le (neg_ne_zero.mpr one_ne_zero)
  replace hα : α ^ p - α = a := by linear_combination hα
  -- An automorphism `τ` carries `α` to a root of `X ^ p - X - τ a`.
  have hmap (τ : Gal(Ω/K)) : (τ α) ^ p - τ α = τ a := by rw [← map_pow, ← map_sub, hα]
  refine ⟨⟨σ α - α, ?_⟩, ?_⟩
  · rw [← InfiniteGalois.fixedField_fixingSubgroup L, mem_fixedField_iff]
    intro τ hτ
    have hστ : τ (σ α) = σ (τ α) := by
      simpa using DFunLike.congr_fun (Subgroup.mem_centralizer_iff.1 hσ τ hτ) α
    have hτa : τ a = a := (mem_fixingSubgroup_iff L τ).1 hτ a a.property
    -- `τ α - α` lies in the prime field, so `σ` fixes it.
    have hσfix : σ (τ α - α) = τ α - α := by
      obtain ⟨i, hi⟩ := TauCeti.ArtinSchreier.exists_zmod_eq_of_pow_eq_self
        (ZMod.castHom (dvd_refl p) Ω) (τ α - α) (by
          rw [sub_pow_char]
          linear_combination hmap τ - hα + hτa)
      rw [← hi]
      exact RingHom.congr_fun (Subsingleton.elim
        ((σ : Ω →+* Ω).comp (ZMod.castHom (dvd_refl p) Ω)) _) i
    rw [map_sub] at hσfix
    rw [map_sub, hστ]
    linear_combination hσfix
  · dsimp only
    rw [sub_pow_char]
    linear_combination hmap σ - hα

/-- Comparing valuations in the Kummer relation for an element of `K`: if `σ` commutes with
`Gal(Ω/L)` and raises the `n`-th roots of unity to the power `m`, where `n` is invertible in `K`,
then `n` divides `(1 - m) * v x` for every homomorphism `v : Lˣ → ℤ` and every `x` in `K`. -/
private theorem natCast_dvd_one_sub_mul_toAdd {n : ℕ} {m : ℤ} (hn : (n : K) ≠ 0)
    (hσ : σ ∈ Subgroup.centralizer (L.fixingSubgroup : Set Gal(Ω/K)))
    (hm : ∀ ζ : Ω, ζ ^ n = 1 → σ ζ = ζ ^ m) (v : Lˣ →* Multiplicative ℤ) (x : Kˣ) :
    (n : ℤ) ∣ (1 - m) * (v (Units.map (algebraMap K L) x)).toAdd := by
  set u : Lˣ := Units.map (algebraMap K L) x
  -- As `σ` fixes `u`, the Kummer relation reads `c ^ n * u ^ m = u`.
  obtain ⟨c, hc⟩ := L.exists_pow_mul_zpow_eq_apply hn hσ hm u
  have hσu : σ (u : L) = (u : L) := by simp [u]
  replace hc : c ^ n * (u : L) ^ m = u := (algebraMap L Ω).injective (by
    rw [map_mul, map_pow, map_zpow₀]
    exact hc.trans hσu)
  have hc0 : c ≠ 0 := by
    rintro rfl
    have hn0 : n ≠ 0 := by rintro rfl; simp at hn
    exact u.ne_zero (by rw [← hc, zero_pow hn0, zero_mul])
  have h : Units.mk0 c hc0 ^ n * u ^ m = u := Units.ext (by simpa using hc)
  have hv : (n : ℤ) * (v (Units.mk0 c hc0)).toAdd + m * (v u).toAdd = (v u).toAdd := by
    simpa using congrArg (fun y ↦ (v y).toAdd) h
  exact ⟨(v (Units.mk0 c hc0)).toAdd, by linear_combination -hv⟩

/-- Let `σ` commute with `Gal(Ω/L)` and let `v : Lˣ → ℤ` be a homomorphism which is nonzero on an
element of `K`, for instance a discrete valuation. Then `σ` fixes all roots of unity. -/
theorem apply_eq_self_of_pow_eq_one_of_mem_centralizer
    (hσ : σ ∈ Subgroup.centralizer (L.fixingSubgroup : Set Gal(Ω/K)))
    (v : Lˣ →* Multiplicative ℤ) {x : Kˣ} (hx : v (Units.map (algebraMap K L) x) ≠ 1)
    {N : ℕ} (hN : N ≠ 0) {ζ : Ω} (hζ : ζ ^ N = 1) : σ ζ = ζ := by
  set e : ℤ := (v (Units.map (algebraMap K L) x)).toAdd
  have he : e ≠ 0 := toAdd_eq_zero.not.2 hx
  -- Let `n` be the largest divisor of `N * |e|` which is invertible in `K`.
  obtain ⟨q, _⟩ := ExpChar.exists K
  have : ExpChar Ω q := expChar_of_injective_algebraMap (algebraMap K Ω).injective q
  obtain ⟨k, n, hnK, hNe⟩ : ∃ k n : ℕ, (n : K) ≠ 0 ∧ N * e.natAbs = q ^ k * n := by
    have hNe0 : N * e.natAbs ≠ 0 := mul_ne_zero hN (Int.natAbs_ne_zero.2 he)
    cases ‹ExpChar K q› with
    | zero => exact ⟨0, _, Nat.cast_ne_zero.2 hNe0, by simp⟩
    | prime hq =>
      obtain ⟨k, n, hn, h⟩ := Nat.exists_eq_pow_mul_and_not_dvd hNe0 q hq.ne_one
      exact ⟨k, n, (CharP.cast_eq_zero_iff K q n).not.2 hn, h⟩
  have hn : n ≠ 0 := by rintro rfl; simp at hnK
  have : NeZero n := ⟨hn⟩
  obtain ⟨m, hm⟩ := rootsOfUnity.integer_power_of_ringEquiv' n (σ : Ω ≃+* Ω)
  replace hm (ξ : Ω) (hξ : ξ ^ n = 1) : σ ξ = ξ ^ m := by
    simpa using hm (Units.ofPowEqOne ξ n hξ hn) (Units.pow_ofPowEqOne hξ hn)
  -- Comparing valuations, `N` divides `(1 - m) * q ^ k`.
  obtain ⟨j, hj⟩ : (N : ℤ) ∣ (1 - m) * (q ^ k : ℕ) := by
    refine Int.dvd_of_mul_dvd_mul_right he ?_
    calc (N : ℤ) * e ∣ N * e.natAbs := mul_dvd_mul_left _ (Int.dvd_natAbs.2 dvd_rfl)
      _ = (q ^ k : ℕ) * n := by exact_mod_cast hNe
      _ ∣ (q ^ k : ℕ) * ((1 - m) * e) :=
        mul_dvd_mul_left _ (L.natCast_dvd_one_sub_mul_toAdd hnK hσ hm v x)
      _ = (1 - m) * (q ^ k : ℕ) * e := by ring
  -- As `Ω` has no nontrivial `q`-power roots of unity, `ζ ^ n = 1` and `ζ ^ (1 - m) = 1`.
  have hζn : ζ ^ n = 1 := by
    rw [← ExpChar.pow_prime_pow_mul_eq_one_iff q k n, ← hNe, pow_mul, hζ, one_pow]
  have hζm : ζ ^ (1 - m) = 1 := by
    have h : (ζ ^ (1 - m)) ^ q ^ k = 1 := by
      rw [← zpow_natCast, ← zpow_mul, hj]
      simp [zpow_mul, hζ]
    simpa [h] using ExpChar.pow_prime_pow_mul_eq_one_iff q k 1 (ζ ^ (1 - m))
  have hζ0 : ζ ≠ 0 := by rintro rfl; simp [hN] at hζ
  calc σ ζ = ζ ^ (1 - m) * ζ ^ m := by rw [hζm, one_mul, hm ζ hζn]
    _ = ζ := by rw [← zpow_add₀ hζ0, sub_add_cancel, zpow_one]

/-- Let `σ` commute with `Gal(Ω/L)`, in characteristic zero. If `Lˣ` is residually finite and has a
homomorphism `v : Lˣ → ℤ` which is nonzero on an element of `K`, for instance a discrete valuation,
then `σ` is trivial on `L`. -/
theorem mem_fixingSubgroup_of_mem_centralizer [CharZero K] [Group.ResiduallyFinite Lˣ]
    (hσ : σ ∈ Subgroup.centralizer (L.fixingSubgroup : Set Gal(Ω/K)))
    (v : Lˣ →* Multiplicative ℤ) {x : Kˣ} (hx : v (Units.map (algebraMap K L) x) ≠ 1) :
    σ ∈ L.fixingSubgroup := by
  -- `σ` fixes all roots of unity, so `σ a / a` has an `N`-th root in `L` for every `N`.
  have hroots (a : L) (N : ℕ+) : ∃ c : L, (c : Ω) ^ (N : ℕ) * a = σ a := by
    simpa using L.exists_pow_mul_zpow_eq_apply (m := 1) (Nat.cast_ne_zero.2 N.ne_zero) hσ
      (fun ζ hζ ↦ by
        rw [L.apply_eq_self_of_pow_eq_one_of_mem_centralizer hσ v hx N.ne_zero hζ, zpow_one]) a
  rw [mem_fixingSubgroup_iff]
  intro a ha
  obtain rfl | ha0 := eq_or_ne a 0
  · exact map_zero σ
  lift a to L using ha
  obtain ⟨b, hb⟩ := hroots a 1
  rw [PNat.one_coe, pow_one] at hb
  have hb0 : b ≠ 0 := by
    rintro rfl
    exact (map_ne_zero σ).2 ha0 (by rw [← hb, ZeroMemClass.coe_zero, zero_mul])
  have hb1 : Units.mk0 b hb0 = 1 := Group.ResiduallyFinite.eq_one_of_forall_exists_pow_eq fun N ↦ by
    obtain ⟨c, hc⟩ := hroots a N
    have hcb : c ^ (N : ℕ) = b :=
      Subtype.ext (mul_right_cancel₀ ha0 (by rw [hb, ← hc, SubmonoidClass.coe_pow]))
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact hb0 (by rw [← hcb, zero_pow N.ne_zero])
    exact ⟨Units.mk0 c hc0, Units.ext (by simpa using hcb)⟩
  have hb1' : b = 1 := by simpa using congrArg Units.val hb1
  simp [← hb, hb1']

end IntermediateField
