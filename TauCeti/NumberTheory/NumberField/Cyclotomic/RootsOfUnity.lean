/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity

/-!
# Roots of unity in the ring of integers of a number field

If `K` is an `n`-th cyclotomic extension of `ℚ`, then its ring of integers `𝓞 K` contains the
primitive `n`-th root of unity `IsCyclotomicExtension.zeta n ℚ K`, and, being a domain, has a cyclic
group of `n`-th roots of unity. So `𝓞 K` satisfies `HasEnoughRootsOfUnity (𝓞 K) n`, the hypothesis
under which the `n`-th power residue symbol `Ideal.powerResidueSymbol` is defined.

More generally, `n`-th roots of unity are integral, so `𝓞 K` contains the `n`-th roots of unity as
soon as the field `K` does.
-/

public section

open NumberField

namespace NumberField.RingOfIntegers

/-- The ring of integers of an `n`-th cyclotomic field over `ℚ` contains a primitive `n`-th root of
unity. -/
instance hasEnoughRootsOfUnity_of_isCyclotomicExtension {n : ℕ} [NeZero n] {K : Type*} [Field K]
    [CharZero K] [IsCyclotomicExtension {n} ℚ K] : HasEnoughRootsOfUnity (𝓞 K) n where
  prim := ⟨_, (IsCyclotomicExtension.zeta_spec n ℚ K).toInteger_isPrimitiveRoot⟩
  cyc := rootsOfUnity.isCyclic _ _

/-- If the field `K` contains the `n`-th roots of unity then so does its ring of integers, since
they are integral. -/
instance hasEnoughRootsOfUnity {n : ℕ} [NeZero n] {K : Type*} [Field K]
    [HasEnoughRootsOfUnity K n] : HasEnoughRootsOfUnity (𝓞 K) n where
  prim :=
    let ⟨_, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K n
    ⟨_, hζ.toInteger_isPrimitiveRoot⟩
  cyc := rootsOfUnity.isCyclic _ _

end NumberField.RingOfIntegers

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- A trace `ζ + ζ⁻¹` of a root of unity which descends to the base field already belongs
to its ring of integers. -/
theorem IsOfFinOrder.exists_integer_of_algebraMap_eq_add_inv {ζ : L} (hζ : IsOfFinOrder ζ)
    {t : K} (ht : algebraMap K L t = ζ + ζ⁻¹) : ∃ u : 𝓞 K, (u : K) = t := by
  have hi : IsIntegral ℤ t := by
    apply (isIntegral_algebraMap_iff (B := L)).mp
    rw [ht]
    have hz := IsPrimitiveRoot.orderOf ζ
    exact (hz.isIntegral hζ.orderOf_pos).add (hz.inv.isIntegral hζ.orderOf_pos)
  exact ⟨⟨t, hi⟩, RingOfIntegers.coe_mk hi⟩
