/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Lattice.LengthIndex
import TauCeti.RingTheory.Length.Kernel

/-!
# The index of the preimage of a submodule under an endomorphism

Let `f` be an endomorphism of a module `M` and `A` a submodule commensurable with its preimage
`f⁻¹(A)`. The index `idx(f⁻¹(A), A)` measures how far `f` is from preserving the size of `A`. It
depends on `A`: if `A ≤ B` are commensurable, then `f` embeds `f⁻¹(B) ⧸ f⁻¹(A)` in `B ⧸ A`, so
`idx(f⁻¹(B), B) ≤ idx(f⁻¹(A), A)`, with equality exactly when `B ≤ A + f(M)`. In particular the
index takes one value on all submodules of `f(M)` in a commensurability class, and this is its
largest value.

These are the general facts behind the estimate of the relative dimension of `∇⁻¹(L)` and `L`,
for a lattice `L` in a differential module over the field of Laurent series.

## Main statements

* `Submodule.length_quotient_comap_comap_eq_iff`: `f⁻¹(B) ⧸ f⁻¹(A)` has the length of `B ⧸ A`
  exactly when `B ≤ A + f(M)`.
* `Submodule.Commensurable.comap_self`: if `f⁻¹(A)` is commensurable with `A`, the same holds for
  every submodule commensurable with `A`.
* `Submodule.lengthIndex_comap_self_le_of_le`: `idx(f⁻¹(B), B) ≤ idx(f⁻¹(A), A)` for `A ≤ B`.
* `Submodule.lengthIndex_comap_self_eq_iff_of_le`: equality holds exactly when `B ≤ A + f(M)`.
* `Submodule.lengthIndex_comap_self_eq_of_le_range`: the index is constant on commensurable
  submodules of the range.
-/

public section

open Module TauCeti

namespace Submodule

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- For `A ≤ B` with `B ⧸ A` of finite length, `f⁻¹(B) ⧸ f⁻¹(A)`, which embeds in `B ⧸ A`, has the
same length exactly when `B ≤ A + f(N)`. -/
theorem length_quotient_comap_comap_eq_iff (f : N →ₗ[R] M) {A B : Submodule R M} (hAB : A ≤ B)
    (h : A.Commensurable B) :
    length R (B.comap f ⧸ (A.comap f).comap (B.comap f).subtype) =
      length R (B ⧸ A.comap B.subtype) ↔ B ≤ A ⊔ LinearMap.range f := by
  let φ : B.comap f →ₗ[R] B ⧸ A.comap B.subtype := (A.comap B.subtype).mkQ ∘ₗ f.submoduleComap B
  have hker : LinearMap.ker φ = (A.comap f).comap (B.comap f).subtype := by
    ext x
    simp [φ]
  have hB : length R (B ⧸ A.comap B.subtype) ≠ ⊤ := (commensurable_iff_length_ne_top.1 h).2
  rw [← hker, φ.quotKerEquivRange.length_eq, ← length_top (R := R) (M := B ⧸ A.comap B.subtype)]
  trans LinearMap.range φ = ⊤
  · exact ⟨eq_of_le_of_length_eq le_top (ne_top_of_le_ne_top hB
      (length_le_of_injective _ (subtype_injective _))), fun h ↦ by rw [h]⟩
  rw [LinearMap.range_eq_top]
  constructor
  · intro hφ b hb
    obtain ⟨x, hx⟩ := hφ (Submodule.Quotient.mk ⟨b, hb⟩)
    have hx' : f x - b ∈ A := by simpa [φ, Submodule.Quotient.eq] using hx
    exact mem_sup.2 ⟨-(f x - b), A.neg_mem hx', f x, ⟨x, rfl⟩, by abel⟩
  · intro hle y
    obtain ⟨⟨b, hb⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨a, ha, _, ⟨x, rfl⟩, rfl⟩ := mem_sup.1 (hle hb)
    refine ⟨⟨x, by simpa using B.sub_mem hb (hAB ha)⟩, ?_⟩
    simpa [φ, Submodule.Quotient.eq] using ha

variable {f : M →ₗ[R] M} {A B : Submodule R M}

/-- If `f⁻¹(A)` is commensurable with `A`, then `f⁻¹(B)` is commensurable with `B` for every `B`
commensurable with `A`. -/
theorem Commensurable.comap_self (hA : (A.comap f).Commensurable A) (h : A.Commensurable B) :
    (B.comap f).Commensurable B :=
  ((h.comap f).symm.trans hA).trans h

/-- Enlarging `A` to a commensurable `B` changes the index `idx(f⁻¹(A), A)` by the difference of
the lengths of `f⁻¹(B) ⧸ f⁻¹(A)` and `B ⧸ A`. -/
private theorem lengthIndex_comap_self_eq_add_sub (hA : (A.comap f).Commensurable A) (hAB : A ≤ B)
    (h : A.Commensurable B) :
    lengthIndex (B.comap f) B = lengthIndex (A.comap f) A +
      ((length R (B.comap f ⧸ (A.comap f).comap (B.comap f).subtype)).toNat -
        (length R (B ⧸ A.comap B.subtype)).toNat) := by
  rw [← ((h.comap f).symm.trans hA).lengthIndex_add_lengthIndex h,
    ← (h.comap f).symm.lengthIndex_add_lengthIndex hA, ← neg_lengthIndex B A,
    lengthIndex_of_le hAB, lengthIndex_of_le (comap_mono hAB)]
  ring

/-- **The index `idx(f⁻¹(A), A)` decreases with `A`** in a commensurability class. -/
theorem lengthIndex_comap_self_le_of_le (hA : (A.comap f).Commensurable A) (hAB : A ≤ B)
    (h : A.Commensurable B) : lengthIndex (B.comap f) B ≤ lengthIndex (A.comap f) A := by
  have := ENat.toNat_le_toNat (length_quotient_comap_comap_le f A B)
    (commensurable_iff_length_ne_top.1 h).2
  rw [lengthIndex_comap_self_eq_add_sub hA hAB h]
  lia

/-- For commensurable `A ≤ B`, the indices `idx(f⁻¹(B), B)` and `idx(f⁻¹(A), A)` agree exactly
when `B ≤ A + f(M)`. -/
theorem lengthIndex_comap_self_eq_iff_of_le (hA : (A.comap f).Commensurable A) (hAB : A ≤ B)
    (h : A.Commensurable B) :
    lengthIndex (B.comap f) B = lengthIndex (A.comap f) A ↔ B ≤ A ⊔ LinearMap.range f := by
  have hB := (commensurable_iff_length_ne_top.1 h).2
  rw [lengthIndex_comap_self_eq_add_sub hA hAB h, add_eq_left, sub_eq_zero, Nat.cast_inj,
    ← length_quotient_comap_comap_eq_iff f hAB h, ← ENat.natCast_inj,
    ENat.natCast_toNat (ne_top_of_le_ne_top hB (length_quotient_comap_comap_le f A B)),
    ENat.natCast_toNat hB]

/-- The index `idx(f⁻¹(A), A)` takes the same value on any two commensurable submodules of the
range of `f`. -/
theorem lengthIndex_comap_self_eq_of_le_range (hA : (A.comap f).Commensurable A)
    (h : A.Commensurable B) (hAf : A ≤ LinearMap.range f) (hBf : B ≤ LinearMap.range f) :
    lengthIndex (B.comap f) B = lengthIndex (A.comap f) A := by
  have hDA := (Commensurable.refl A).inf_left h.symm
  have hDB := h.inf_left (.refl B)
  have hD := hA.comap_self hDA.symm
  rw [(lengthIndex_comap_self_eq_iff_of_le hD inf_le_right hDB).2
      (hBf.trans le_sup_right),
    (lengthIndex_comap_self_eq_iff_of_le hD inf_le_left hDA).2 (hAf.trans le_sup_right)]

/-- If the kernel of `f` has finite length and `f` maps `A` onto a submodule containing `B`, then
`idx(f⁻¹(B), B)` is at most `length (ker f) + idx(A, B)`. -/
theorem lengthIndex_comap_self_le_add_of_le_map (hB : (B.comap f).Commensurable B)
    (h : A.Commensurable B) (hBA : B ≤ A.map f) (hf : IsFiniteLength R (LinearMap.ker f)) :
    lengthIndex (B.comap f) B ≤ (length R (LinearMap.ker f)).toNat + lengthIndex A B := by
  have hA := commensurable_sup_of_isFiniteLength A hf
  have hle : B.comap f ≤ A ⊔ LinearMap.ker f := comap_map_eq f A ▸ comap_mono hBA
  have h₁ := lengthIndex_nonneg hle
  have h₂ : lengthIndex (A ⊔ LinearMap.ker f) A ≤ (length R (LinearMap.ker f)).toNat := by
    rw [lengthIndex_of_le le_sup_left]
    exact_mod_cast ENat.toNat_le_toNat (length_quotient_sup_comap_subtype_le A _)
      (length_ne_top_iff.2 hf)
  have h₃ := (hA.symm.trans h).lengthIndex_add_lengthIndex hB.symm
  have h₄ := hA.symm.lengthIndex_add_lengthIndex h
  have h₅ := neg_lengthIndex (B.comap f) B
  lia

end Submodule
