/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Algebra.Exact.Basic
import Mathlib.RingTheory.DedekindDomain.PID
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Integral units with extended coefficients

For a field `K`, write `𝓞 K` for its ring of integers and `E = (𝓞 K)ˣ`. The quotient `Kˣ / E` is
torsion-free: if `x ^ n` is an integral unit for some `n ≠ 0`, then `x` and `x⁻¹` are integral
over `ℤ`, so `x` is itself an integral unit. A torsion-free abelian group is flat over `ℤ`, so for
every ring `O` the map

`O ⊗ E → O ⊗ Kˣ`

induced by the inclusion of units is injective, the groups being written additively. Thus `O ⊗ E`
is a submodule of `O ⊗ Kˣ`, and an element of `O ⊗ Kˣ` that comes from `O ⊗ E` does so in exactly
one way. This identifies Rubin's `E^χ = (E ⊗ O)^χ` with a submodule of `(Kˣ ⊗ O)^χ`.

## Main results

* `NumberField.RingOfIntegers.mem_range_unitsMap_of_pow_mem`: if `x ^ n` is an integral unit for
  some `n ≠ 0`, then so is `x`.
* `NumberField.RingOfIntegers.baseChange_unitsMap_injective`: the map `O ⊗ (𝓞 K)ˣ → O ⊗ Kˣ` is
  injective for every ring `O`.

## References

* K. Rubin, *Euler Systems*, Annals of Mathematics Studies 147 (2000), Chapter III, §2.4,
  Definition 2.2.
-/

public section

open TensorProduct

namespace NumberField.RingOfIntegers

variable {K : Type*} [Field K]

/-- **`Kˣ / (𝓞 K)ˣ` is torsion-free**: if `x ^ n` is an integral unit for some `n ≠ 0`, then `x`
is an integral unit. -/
theorem mem_range_unitsMap_of_pow_mem {x : Kˣ} {n : ℕ} (hn : n ≠ 0)
    (hx : x ^ n ∈ (Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K)).range) :
    x ∈ (Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K)).range := by
  obtain ⟨u, hu⟩ := hx
  have hpos := Nat.pos_of_ne_zero hn
  -- `x ^ n` and `x⁻¹ ^ n` are the values of the integral units `u` and `u⁻¹`
  have h₁ : IsIntegral ℤ (x : K) := IsIntegral.of_pow hpos <| by
    rw [← Units.val_pow_eq_pow_val, ← hu]
    exact (u : 𝓞 K).isIntegral_coe
  have h₂ : IsIntegral ℤ ((x⁻¹ : Kˣ) : K) := IsIntegral.of_pow hpos <| by
    rw [← Units.val_pow_eq_pow_val, inv_pow, ← hu, ← map_inv]
    exact ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K).isIntegral_coe
  -- so `x` and `x⁻¹` are the values of mutually inverse integers
  obtain ⟨a, ha⟩ : ∃ a : 𝓞 K, (a : K) = x := ⟨⟨x, h₁⟩, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : 𝓞 K, (b : K) = ((x⁻¹ : Kˣ) : K) := ⟨⟨_, h₂⟩, rfl⟩
  refine ⟨⟨a, b, ?_, ?_⟩, Units.ext ha⟩ <;> ext <;> simp [ha, hb]

/-- **Extending coefficients preserves the integral units.** For every ring `O`, the
map `O ⊗ (𝓞 K)ˣ → O ⊗ Kˣ` induced by the inclusion of units is injective, because `Kˣ / (𝓞 K)ˣ`
is torsion-free and hence flat over `ℤ`. -/
theorem baseChange_unitsMap_injective (O : Type*) [Ring O] :
    Function.Injective
      ((Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K)).toAdditive.toIntLinearMap.baseChange O) := by
  set g := (Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K)).toAdditive.toIntLinearMap
  have hg : Function.Injective g := fun u v h ↦
    Additive.toMul.injective <| Units.ext <| coe_injective <| congr(((Additive.toMul $h : Kˣ) : K))
  -- the cokernel of `g` is torsion-free, hence flat over the Dedekind domain `ℤ`
  have : Module.Flat ℤ (Additive Kˣ ⧸ LinearMap.range g) := by
    rw [IsDedekindDomain.flat_iff_torsion_eq_bot, Submodule.eq_bot_iff]
    intro y hy
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨⟨a, ha⟩, hay⟩ := (Submodule.mem_torsion_iff _).1 hy
    rw [Submonoid.mk_smul, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hay
    have ha0 : a.natAbs ≠ 0 := Int.natAbs_ne_zero.2 (nonZeroDivisors.ne_zero ha)
    rw [Submodule.Quotient.mk_eq_zero]
    obtain ⟨u, hu⟩ := mem_range_unitsMap_of_pow_mem ha0 (x := Additive.toMul y) <| by
      obtain ⟨v, hv⟩ := hay
      rcases Int.natAbs_eq a with h | h
      · exact ⟨Additive.toMul v, by rw [← zpow_natCast, ← h]; exact congr(Additive.toMul $hv)⟩
      · refine ⟨(Additive.toMul v)⁻¹, ?_⟩
        rw [← zpow_natCast, ← neg_neg (a.natAbs : ℤ), ← h, map_inv, zpow_neg, inv_inj]
        exact congr(Additive.toMul $hv)
    exact ⟨Additive.ofMul u, congr(Additive.ofMul $hu)⟩
  exact LinearMap.lTensor_injective_of_exact_of_flat _ (Submodule.mkQ_surjective _) g hg
    (LinearMap.exact_map_mkQ_range g) O

end NumberField.RingOfIntegers
