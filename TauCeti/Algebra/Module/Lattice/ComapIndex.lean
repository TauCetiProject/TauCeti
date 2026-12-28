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

In the comparisons of indices, `A` and `B` are commensurable, and so are `A` and `f⁻¹(A)`.

* `Submodule.lengthIndex_comap_self_le_of_le`: `idx(f⁻¹(B), B) ≤ idx(f⁻¹(A), A)` for `A ≤ B`.
* `Submodule.lengthIndex_comap_self_eq_iff_of_le`: equality holds exactly when `B ≤ A + f(M)`.
* `Submodule.lengthIndex_comap_self_le_of_le_range`: `idx(f⁻¹(B), B) ≤ idx(f⁻¹(A), A)` for
  `A ≤ f(M)`.
* `Submodule.lengthIndex_comap_self_eq_iff_of_le_range`: equality holds exactly when `B ≤ f(M)`.
-/

public section

open Module TauCeti

namespace Submodule

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] {f : M →ₗ[R] M} {A B : Submodule R M}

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

/-- **The index `idx(f⁻¹(A), A)` decreases with `A`** in a commensurability class: if `A ≤ B` are
commensurable and `f⁻¹(A)` is commensurable with `A`, then `idx(f⁻¹(B), B) ≤ idx(f⁻¹(A), A)`. -/
theorem lengthIndex_comap_self_le_of_le (hA : (A.comap f).Commensurable A) (hAB : A ≤ B)
    (h : A.Commensurable B) : lengthIndex (B.comap f) B ≤ lengthIndex (A.comap f) A := by
  have := ENat.toNat_le_toNat (length_quotient_comap_comap_le f A B)
    (commensurable_iff_length_ne_top.1 h).2
  rw [lengthIndex_comap_self_eq_add_sub hA hAB h]
  lia

/-- For commensurable `A ≤ B` with `f⁻¹(A)` commensurable with `A`, the indices `idx(f⁻¹(B), B)` and
`idx(f⁻¹(A), A)` agree exactly when `B ≤ A + f(M)`. -/
theorem lengthIndex_comap_self_eq_iff_of_le (hA : (A.comap f).Commensurable A) (hAB : A ≤ B)
    (h : A.Commensurable B) :
    lengthIndex (B.comap f) B = lengthIndex (A.comap f) A ↔ B ≤ A ⊔ LinearMap.range f := by
  have hB := (commensurable_iff_length_ne_top.1 h).2
  rw [lengthIndex_comap_self_eq_add_sub hA hAB h, add_eq_left, sub_eq_zero, Nat.cast_inj,
    ← length_quotient_comap_comap_eq_iff f hAB hB, ← ENat.natCast_inj,
    ENat.natCast_toNat (ne_top_of_le_ne_top hB (length_quotient_comap_comap_le f A B)),
    ENat.natCast_toNat hB]

/-- The index of `A ≤ f(M)` does not change on passing to `A ⊓ B`, for `B` commensurable with
`A`. -/
private theorem lengthIndex_comap_self_inf_eq (hA : (A.comap f).Commensurable A)
    (h : A.Commensurable B) (hAf : A ≤ LinearMap.range f) :
    lengthIndex ((A ⊓ B).comap f) (A ⊓ B) = lengthIndex (A.comap f) A := by
  have hD := (Commensurable.refl A).inf_left h.symm
  exact ((lengthIndex_comap_self_eq_iff_of_le (hA.comap_self hD.symm) inf_le_left hD).2
    (hAf.trans le_sup_right)).symm

/-- **The index is largest on submodules of the range.** If `A` is commensurable with `B`
and with `f⁻¹(A)`, and `A ≤ f(M)`, then `idx(f⁻¹(B), B) ≤ idx(f⁻¹(A), A)`. -/
theorem lengthIndex_comap_self_le_of_le_range (hA : (A.comap f).Commensurable A)
    (h : A.Commensurable B) (hAf : A ≤ LinearMap.range f) :
    lengthIndex (B.comap f) B ≤ lengthIndex (A.comap f) A := by
  rw [← lengthIndex_comap_self_inf_eq hA h hAf]
  exact lengthIndex_comap_self_le_of_le (hA.comap_self ((Commensurable.refl A).inf_right h))
    inf_le_right (h.inf_left (.refl B))

/-- If `A` is commensurable with `B` and with `f⁻¹(A)`, and `A ≤ f(M)`, then the indices
`idx(f⁻¹(B), B)` and `idx(f⁻¹(A), A)` agree exactly when `B ≤ f(M)`. -/
theorem lengthIndex_comap_self_eq_iff_of_le_range (hA : (A.comap f).Commensurable A)
    (h : A.Commensurable B) (hAf : A ≤ LinearMap.range f) :
    lengthIndex (B.comap f) B = lengthIndex (A.comap f) A ↔ B ≤ LinearMap.range f := by
  rw [← lengthIndex_comap_self_inf_eq hA h hAf, lengthIndex_comap_self_eq_iff_of_le
    (hA.comap_self ((Commensurable.refl A).inf_right h)) inf_le_right (h.inf_left (.refl B)),
    sup_eq_right.2 (inf_le_left.trans hAf)]

/-- Let `B` be commensurable with `A` and with `f⁻¹(B)`. If the kernel of `f` has finite length and
`B ≤ f(A)`, then `idx(f⁻¹(B), B)` is at most `length (ker f) + idx(A, B)`. -/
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
