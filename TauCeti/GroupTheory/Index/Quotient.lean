/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.QuotientGroup.Index
import TauCeti.GroupTheory.Index.Comap
import TauCeti.GroupTheory.Index.Map

/-!
# The image index before and after quotienting

For a homomorphism `f : A →* B` and a normal subgroup `S ≤ B`, the order-index formula
relates the image index to its index after quotienting the target by `S`:

`[B : f(A)] · #f⁻¹(S) = [B/S : image(f)] · #S · #ker(f)`.

In particular, when `f` reflects torsion and the source torsion is finite, this computes the
correction between the cokernel on the whole group and the cokernel modulo torsion. The latter
is the index of the image on the free quotients of finitely generated abelian groups.

The proof uses Tau Ceti's preimage count `Subgroup.natCard_comap`, which comes from Mathlib's
order-index formula `Subgroup.card_ker_mul_card_range`, and Tau Ceti's image-index factorization
`Subgroup.index_map_mul_relIndex_ker`.
-/

public section

namespace TauCeti

variable {A B : Type*} [Group A] [Group B]

/-- The order-index formula relating a homomorphism's image index to its image after quotienting
the target by a normal subgroup. No finiteness is required for this cross-multiplied identity:
infinite orders and indices are read as `0`. -/
@[to_additive TauCeti.index_range_mul_card_comap
  /-- The order-index formula relating an additive homomorphism's image index to its image after
  quotienting the target by a normal subgroup. No finiteness is required:
  infinite orders and indices are read as `0`. -/]
theorem index_range_mul_card_comap_mul {f : A →* B} {S : Subgroup B} [S.Normal] :
    f.range.index * Nat.card (S.comap f) =
      (f.range.map (QuotientGroup.mk' S)).index * Nat.card S * Nat.card f.ker := by
  let I := f.range ⊓ S
  have hSI : f.range.relIndex S * Nat.card I = Nat.card S := by
    rw [← Subgroup.inf_relIndex_right, Subgroup.relIndex]
    have hcard : Nat.card (I.subgroupOf S) = Nat.card I :=
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_right).toEquiv
    rw [← hcard]
    exact Subgroup.index_mul_card _
  have hidx := f.range.index_map_mul_relIndex_ker
    (QuotientGroup.mk' S) (QuotientGroup.mk'_surjective S)
  rw [QuotientGroup.ker_mk'] at hidx
  rw [← hidx, Subgroup.natCard_comap]
  calc
    (f.range.map (QuotientGroup.mk' S)).index * f.range.relIndex S *
        (Nat.card f.ker * Nat.card I) =
        (f.range.map (QuotientGroup.mk' S)).index *
          (f.range.relIndex S * Nat.card I) * Nat.card f.ker := by ac_rfl
    _ = (f.range.map (QuotientGroup.mk' S)).index * Nat.card S * Nat.card f.ker := by rw [hSI]

end TauCeti
