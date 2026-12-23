/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Basic

/-!
# The global units after a change of coefficients

Let `K` be a field and `E = (𝓞 K)ˣ` the units of its ring of integers, a subgroup of `Kˣ`. Euler
system arguments work in `O ⊗ Kˣ`, the multiplicative group written additively with coefficients
extended to a ring `O`, and they need the global units there as `O ⊗ E`. This file shows that
`O ⊗ E → O ⊗ Kˣ` is injective for every commutative ring `O`, so `O ⊗ E` is a submodule of
`O ⊗ Kˣ`, the range of this map, and an element of that range has a unique preimage in `O ⊗ E`.

The reason is that `E` is saturated in `Kˣ`: if `x ^ n` is a global unit for some `n ≠ 0`, then
`x` and `x⁻¹` are integral over `ℤ`, so `x` is itself a global unit. Hence `Kˣ / E` is a
torsion-free abelian group, so it is flat over `ℤ`, and tensoring `0 → E → Kˣ → Kˣ / E → 0` with
`O` keeps the first map injective. For `O` itself torsion-free (for instance `O = ℤ_p`) this holds
without the saturation, but for `O = ℤ / p` it does not: there `O ⊗ E = E / E^p`, and its map to
`Kˣ / (Kˣ)^p` is injective only because a global unit that is a `p`-th power in `K` is a `p`-th
power of a global unit.

## Main results

* `NumberField.RingOfIntegers.mem_range_unitsMap_algebraMap_of_pow_mem`: if `x ^ n` is a global
  unit for some `n ≠ 0`, then so is `x`.
* `NumberField.RingOfIntegers.baseChange_unitsMap_algebraMap_injective`: for every commutative
  ring `O`, the map `O ⊗ (𝓞 K)ˣ → O ⊗ Kˣ` is injective.
-/

public section

open TensorProduct

namespace NumberField.RingOfIntegers

variable {K : Type*} [Field K]

/-- **The global units are saturated in `Kˣ`.** If `x ^ n` is the image of a unit of `𝓞 K` for
some `n ≠ 0`, then so is `x`, since `x` and `x⁻¹` are then integral over `ℤ`. -/
theorem mem_range_unitsMap_algebraMap_of_pow_mem {x : Kˣ} {n : ℕ} (hn : n ≠ 0)
    (hx : x ^ n ∈ (Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K)).range) :
    x ∈ (Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K)).range := by
  rw [mem_range_unitsMap_algebraMap_iff] at hx ⊢
  simp only [Units.val_pow_eq_pow_val, ← inv_pow] at hx
  exact ⟨hx.1.of_pow (Nat.pos_of_ne_zero hn), hx.2.of_pow (Nat.pos_of_ne_zero hn)⟩

/-- **The global units stay a subgroup after a change of coefficients.** For every commutative
ring `O`, the map `O ⊗ (𝓞 K)ˣ → O ⊗ Kˣ` induced by the inclusion of the global units is injective.
The quotient `Kˣ / (𝓞 K)ˣ` is torsion-free (`mem_range_unitsMap_algebraMap_of_pow_mem`), hence flat
over `ℤ`. -/
theorem baseChange_unitsMap_algebraMap_injective (O : Type*) [CommRing O] :
    Function.Injective
      ((Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K)).toAdditive.toIntLinearMap.baseChange O) := by
  set g := (Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K)).toAdditive.toIntLinearMap
  have hg : Function.Injective g := fun u v h ↦
    Additive.toMul.injective (Units.map_injective (FaithfulSMul.algebraMap_injective (𝓞 K) K) h)
  have hmem (y : Additive Kˣ) : y ∈ LinearMap.range g ↔
      y.toMul ∈ (Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K)).range :=
    ⟨fun ⟨u, hu⟩ ↦ ⟨u.toMul, by rw [← hu]; rfl⟩,
      fun ⟨u, hu⟩ ↦ ⟨.ofMul u, by rw [← ofMul_toMul y, ← hu]; rfl⟩⟩
  -- `Kˣ / (𝓞 K)ˣ` is torsion-free, hence flat over `ℤ`
  have : Module.IsTorsionFree ℤ (Additive Kˣ ⧸ LinearMap.range g) := by
    refine ⟨fun r hr a b hab ↦ ?_⟩
    induction a using Submodule.Quotient.induction_on with | _ a =>
    induction b using Submodule.Quotient.induction_on with | _ b =>
    dsimp only at hab
    rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq,
      ← zsmul_sub, hmem, toMul_zsmul] at hab
    rw [Submodule.Quotient.eq, hmem]
    refine mem_range_unitsMap_algebraMap_of_pow_mem (n := r.natAbs)
      (by simpa [isRegular_iff_ne_zero] using hr) ?_
    rcases Int.natAbs_eq r with h | h <;> rw [h] at hab
    · rwa [zpow_natCast] at hab
    · rwa [zpow_neg, inv_mem_iff, zpow_natCast] at hab
  rw [LinearMap.baseChange_eq_lTensor]
  exact LinearMap.lTensor_injective_of_exact_of_flat _ (Submodule.mkQ_surjective _) g hg
    (LinearMap.exact_map_mkQ_range g) O

end NumberField.RingOfIntegers
