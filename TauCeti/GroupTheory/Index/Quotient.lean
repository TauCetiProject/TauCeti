/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Subgroup.Centralizer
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

For `N` normal in `G`, the image in `G ⧸ N` of the centralizer of `g` lies in the centralizer of
the image of `g`. The index is finite if `g` is conjugate to only finitely many elements of `N g`
(`Subgroup.isFiniteRelIndex_map_centralizer`).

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

open Subgroup in
/-- **Centralizers modulo a normal subgroup.** Let `N` be a normal subgroup of `G` such that only
finitely many of the products `n * g` with `n ∈ N` are conjugate to `g`. Then the image in `G ⧸ N`
of the centralizer of `g` has finite index in the centralizer of the image of `g`. -/
theorem Subgroup.isFiniteRelIndex_map_centralizer {G : Type*} [Group G] {N : Subgroup G} [N.Normal]
    {g : G} (h : {n ∈ N | IsConj g (n * g)}.Finite) :
    ((centralizer {g}).map (QuotientGroup.mk' N)).IsFiniteRelIndex
      (centralizer {(g : G ⧸ N)}) := by
  let P := (centralizer {(g : G ⧸ N)}).comap (QuotientGroup.mk' N)
  have hP (x : P) : (x : G) * g * (x : G)⁻¹ * g⁻¹ ∈ N := by
    have hx : ((x : G) : G ⧸ N) * g = g * (x : G) :=
      mem_centralizer_singleton_iff.1 (mem_comap.1 x.property)
    rw [← QuotientGroup.eq_one_iff]
    simp [hx]
  have : Finite {n ∈ N | IsConj g (n * g)} := h
  have : Finite (P ⧸ (centralizer {g}).subgroupOf P) := by
    refine .of_injective (β := {n ∈ N | IsConj g (n * g)})
      (fun q ↦ ⟨_, hP q.out, isConj_iff.2 ⟨q.out, by simp⟩⟩) fun q r hqr ↦ ?_
    have hqr : (q.out : G) * g * (q.out : G)⁻¹ = r.out * g * (r.out : G)⁻¹ :=
      mul_right_cancel (congrArg Subtype.val hqr)
    rw [← q.out_eq', ← r.out_eq', QuotientGroup.eq, mem_subgroupOf, mem_centralizer_singleton_iff]
    have h' := congrArg (fun y ↦ (q.out : G)⁻¹ * y * r.out) hqr
    simpa [mul_assoc, commute_iff_eq] using h'.symm
  have : ((centralizer {g}).subgroupOf P).FiniteIndex := finiteIndex_of_finite_quotient
  rw [← map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective N)
    (centralizer {(g : G ⧸ N)}), ← isFiniteRelIndex_comap_iff]
  have : (centralizer {g}).IsFiniteRelIndex P := isFiniteRelIndex_iff_finiteIndex.2 this
  exact isFiniteRelIndex_of_le_left P (le_comap_map _ _)
