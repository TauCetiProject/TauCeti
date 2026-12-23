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

In characteristic zero this is enough to show that `σ` is trivial on `L` when `Lˣ` is residually
finite and carries a homomorphism to `ℤ` which is nonzero on some element of `K`, such as a
discrete valuation: comparing valuations shows that `σ` fixes all roots of unity, and then
`σ a / a` is an `n`-th power in `L` for every `n`.

## Main results

* `IntermediateField.exists_pow_mul_zpow_eq_apply`: the Kummer relation
  `c ^ n * a ^ m = σ a`.
* `IntermediateField.exists_pow_sub_self_eq_apply_sub_self`: the Artin–Schreier relation
  `c ^ p - c = σ a - a`.
* `IntermediateField.apply_eq_self_of_pow_eq_one_of_mem_centralizer`: in the presence of a
  homomorphism `Lˣ → ℤ` which is nonzero on an element of `K`, `σ` fixes all roots of unity.
* `IntermediateField.mem_fixingSubgroup_of_mem_centralizer`: if moreover `Lˣ` is residually finite,
  then `σ` is trivial on `L`.
-/

public section

namespace IntermediateField

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω] [IsSepClosed Ω]
  {L : IntermediateField K Ω} {σ : Gal(Ω/K)}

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
    have hστ : τ (σ α) = σ (τ α) := DFunLike.congr_fun (hσ τ hτ) α
    have hζ : (τ α / α) ^ n = 1 := TauCeti.apply_div_pow_eq_one hα0 <| by
      rw [hα]
      exact (mem_fixingSubgroup_iff L τ).1 hτ a a.property
    have h := hm _ hζ
    rw [map_div₀, div_zpow, div_eq_div_iff ((map_ne_zero σ).2 hα0) (zpow_ne_zero m hα0)] at h
    rw [map_div₀, hστ, map_zpow₀, div_eq_div_iff (zpow_ne_zero m ((map_ne_zero τ).2 hα0))
      (zpow_ne_zero m hα0), h, mul_comm]
  · dsimp only
    rw [div_pow, ← map_pow, hα, ← zpow_natCast (α ^ m), zpow_comm, zpow_natCast, hα,
      div_mul_cancel₀ _ (zpow_ne_zero m ha0)]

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
    have hστ : τ (σ α) = σ (τ α) := DFunLike.congr_fun (hσ τ hτ) α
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

/-- Let `σ` commute with `Gal(Ω/L)`, in characteristic zero, and let `v : Lˣ → ℤ` be a homomorphism
which is nonzero on an element of `K`, for instance a discrete valuation. Then `σ` fixes all roots
of unity. -/
theorem apply_eq_self_of_pow_eq_one_of_mem_centralizer [CharZero K]
    (hσ : σ ∈ Subgroup.centralizer (L.fixingSubgroup : Set Gal(Ω/K)))
    (v : Lˣ →* Multiplicative ℤ) {x : Kˣ} (hx : v (Units.map (algebraMap K L) x) ≠ 1)
    {N : ℕ} (hN : N ≠ 0) {ζ : Ω} (hζ : ζ ^ N = 1) : σ ζ = ζ := by
  set u : Lˣ := Units.map (algebraMap K L) x
  set e : ℤ := (v u).toAdd
  have he : e ≠ 0 := toAdd_eq_zero.not.2 hx
  set n : ℕ := N * e.natAbs
  have hn : n ≠ 0 := mul_ne_zero hN (Int.natAbs_ne_zero.2 he)
  have : NeZero n := ⟨hn⟩
  obtain ⟨m, hm⟩ := rootsOfUnity.integer_power_of_ringEquiv' n (σ : Ω ≃+* Ω)
  replace hm (ξ : Ω) (hξ : ξ ^ n = 1) : σ ξ = ξ ^ m := by
    simpa using hm (Units.ofPowEqOne ξ n hξ hn) (Units.pow_ofPowEqOne hξ hn)
  -- The Kummer relation for the element `u` of `K` reads `u = c ^ n * u ^ m`.
  obtain ⟨c, hc⟩ := exists_pow_mul_zpow_eq_apply (Nat.cast_ne_zero.2 hn) hσ hm u
  have hσu : σ (u : L) = (u : L) := σ.commutes x
  replace hc : c ^ n * (u : L) ^ m = u := (algebraMap L Ω).injective (by
    rw [map_mul, map_pow, map_zpow₀]
    exact hc.trans hσu)
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact u.ne_zero (by rw [← hc, zero_pow hn, zero_mul])
  have hval : (n : ℤ) * (v (Units.mk0 c hc0)).toAdd + m * e = e := by
    have h : Units.mk0 c hc0 ^ n * u ^ m = u := Units.ext (by simpa using hc)
    simpa [e] using congrArg (fun y ↦ (v y).toAdd) h
  -- Comparing valuations, `N * |e|` divides `(1 - m) * e`, so `N` divides `1 - m`.
  obtain ⟨k, hk⟩ : (N : ℤ) ∣ 1 - m := by
    refine Int.dvd_of_mul_dvd_mul_right he
      ((mul_dvd_mul_left (N : ℤ) (Int.dvd_natAbs.2 dvd_rfl)).trans
        ⟨(v (Units.mk0 c hc0)).toAdd, ?_⟩)
    rw [← Nat.cast_mul]
    linear_combination -hval
  have hζ0 : ζ ≠ 0 := by rintro rfl; simp [hN] at hζ
  rw [hm ζ (by rw [pow_mul, hζ, one_pow]), show m = 1 - N * k by linear_combination -hk,
    zpow_sub₀ hζ0, zpow_mul, zpow_natCast, hζ, one_zpow, div_one, zpow_one]

/-- Let `σ` commute with `Gal(Ω/L)`, in characteristic zero. If `Lˣ` is residually finite and has a
homomorphism `v : Lˣ → ℤ` which is nonzero on an element of `K`, for instance a discrete valuation,
then `σ` is trivial on `L`. -/
theorem mem_fixingSubgroup_of_mem_centralizer [CharZero K] [Group.ResiduallyFinite Lˣ]
    (hσ : σ ∈ Subgroup.centralizer (L.fixingSubgroup : Set Gal(Ω/K)))
    (v : Lˣ →* Multiplicative ℤ) {x : Kˣ} (hx : v (Units.map (algebraMap K L) x) ≠ 1) :
    σ ∈ L.fixingSubgroup := by
  -- `σ` fixes all roots of unity, so `σ a / a` has an `N`-th root in `L` for every `N`.
  have hroots (a : L) (N : ℕ+) : ∃ c : L, (c : Ω) ^ (N : ℕ) * a = σ a := by
    simpa using exists_pow_mul_zpow_eq_apply (m := 1) (Nat.cast_ne_zero.2 N.ne_zero) hσ
      (fun ζ hζ ↦ by
        rw [apply_eq_self_of_pow_eq_one_of_mem_centralizer hσ v hx N.ne_zero hζ, zpow_one]) a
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
  rw [← hb, show b = 1 from congrArg Units.val hb1, OneMemClass.coe_one, one_mul]

end IntermediateField
