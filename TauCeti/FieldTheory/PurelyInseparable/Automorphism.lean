/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Fixed
public import Mathlib.FieldTheory.IsPerfectClosure

/-!
# Automorphisms of perfect purely inseparable extensions

Let `E` be a perfect field purely inseparable over `F`, for instance a perfect closure of `F`.
Then `E` is a perfect closure of `F`, and perfect closures are unique, so every `p`-radical
endomorphism of `F`, in particular every automorphism, extends to an automorphism of `E`.

Over a perfect field `k`, an element of `E` fixed by every `k`-automorphism of `E` has a `p`-power
fixed by every `k`-automorphism of `F`. So if the `k`-automorphisms of `F` fix only `k`, so do
those of `E`. Perfectness of `k` is needed: if `a ∈ k` is not a `p`-th power, every
`k`-automorphism of `E` fixes the `p`-th root of `a` in `E`.

## Main results

* `IsPurelyInseparable.exists_algEquiv_algebraMap`: a `p`-radical `k`-endomorphism of `F` extends
  to a `k`-automorphism of a perfect purely inseparable extension of `F`.
* `IntermediateField.fixedField_top_eq_bot_of_isPurelyInseparable`: over a perfect field `k`, if
  the `k`-automorphisms of `F` fix only `k`, so do those of a perfect purely inseparable extension
  of `F`.
-/

public section

variable {k F E : Type*} [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E] [Algebra F E]
  [IsScalarTower k F E] [PerfectField E] [IsPurelyInseparable F E]

namespace IsPurelyInseparable

/-- **Radical endomorphisms extend to perfect purely inseparable extensions**: let `E` be a
perfect field purely inseparable over `F`, and `q` the exponential characteristic of `F`. Every
`k`-algebra endomorphism `f` of `F` that is `q`-radical, for instance every `k`-automorphism of
`F`, extends to a `k`-automorphism `τ` of `E`. -/
theorem exists_algEquiv_algebraMap (q : ℕ) [ExpChar F q] (f : F →ₐ[k] F)
    [IsPRadical (f : F →+* F) q] :
    ∃ τ : E ≃ₐ[k] E, ∀ y, τ (algebraMap F E y) = algebraMap F E (f y) := by
  have : ExpChar E q := expChar_of_injective_algebraMap (algebraMap F E).injective q
  let i := algebraMap F E
  have := IsPRadical.trans (f : F →+* F) i q
  refine ⟨AlgEquiv.ofCommutes (IsPerfectClosure.equiv i (i.comp f) q) fun c ↦ ?_,
    IsPerfectClosure.equiv_comp_apply i (i.comp f) q⟩
  rw [IsScalarTower.algebraMap_apply k F E, IsPerfectClosure.equiv_comp_apply]
  simp [i]

end IsPurelyInseparable

namespace IntermediateField

/-- **Automorphisms with fixed field `k` pass to a perfect purely inseparable extension**: let
`k` be a perfect field and `E` a perfect field purely inseparable over `F`, for instance a perfect
closure of `F`. If the `k`-automorphisms of `F` fix only `k`, then so do the `k`-automorphisms
of `E`.

Perfectness of `k` cannot be dropped: if `a ∈ k` has no `p`-th root in `k`, then its `p`-th root
in `E` lies outside `k` and is fixed by every `k`-automorphism of `E`. -/
theorem fixedField_top_eq_bot_of_isPurelyInseparable [PerfectField k]
    (h : fixedField (⊤ : Subgroup (F ≃ₐ[k] F)) = ⊥) :
    fixedField (⊤ : Subgroup (E ≃ₐ[k] E)) = ⊥ := by
  let q := ringExpChar k
  have : ExpChar F q := expChar_of_injective_algebraMap (algebraMap k F).injective q
  have : ExpChar E q := expChar_of_injective_algebraMap (algebraMap k E).injective q
  let i := algebraMap F E
  -- Every `k`-automorphism of `F` is `q`-radical, so it extends to `E`.
  have hext (σ : F ≃ₐ[k] F) : ∃ τ : E ≃ₐ[k] E, ∀ y, τ (i y) = i (σ y) := by
    have : IsPRadical ((σ : F →ₐ[k] F) : F →+* F) q :=
      ⟨fun x ↦ ⟨0, σ.symm x, by simp⟩, by
        rw [(RingHom.injective_iff_ker_eq_bot _).1 σ.injective]
        exact bot_le⟩
    exact IsPurelyInseparable.exists_algEquiv_algebraMap q (σ : F →ₐ[k] F)
  refine eq_bot_iff.2 fun u hu ↦ ?_
  rw [mem_fixedField_iff] at hu
  -- A `q`-power of `u` comes from an element `y` of `F` fixed by every `k`-automorphism of `F`.
  obtain ⟨n, y, hy⟩ := IsPRadical.pow_mem i q u
  have hy' : y ∈ fixedField (⊤ : Subgroup (F ≃ₐ[k] F)) :=
    (mem_fixedField_iff _ _).2 fun σ _ ↦ by
      obtain ⟨τ, hτ⟩ := hext σ
      exact i.injective (by rw [← hτ, hy, map_pow, hu τ (Subgroup.mem_top τ)])
  rw [h, mem_bot] at hy'
  obtain ⟨c, rfl⟩ := hy'
  -- So `u ^ q ^ n ∈ k`, and `u ∈ k` because `k` is perfect.
  obtain ⟨d, rfl⟩ := (bijective_iterateFrobenius k q n).2 c
  refine ⟨d, (iterateFrobenius E q n).injective ?_⟩
  rw [iterateFrobenius_def, iterateFrobenius_def, ← hy, ← IsScalarTower.algebraMap_apply,
    iterateFrobenius_def, map_pow]
  simp

end IntermediateField
