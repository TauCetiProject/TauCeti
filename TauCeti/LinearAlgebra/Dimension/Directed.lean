/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Dimension.Submodule
import TauCeti.LinearAlgebra.Submodule.Quotient

/-!
# Recovering quotient images from directed unions

A directed union of finite-dimensional subspaces need not be finite-dimensional.
Nevertheless, its image modulo a fixed subspace is already the image of one stage
if that stage attains a uniform upper bound for the dimensions of the images.
In particular, a constant dimension drop on intersecting with the fixed subspace
allows every stage to compute the quotient image.
-/

public section

open Module

namespace Submodule

variable {K M ι : Type*} [DivisionRing K] [AddCommGroup M] [Module K M]
  {S : ι → Submodule K M}

/-- A member of a directed family of finite-dimensional subspaces that attains the
largest dimension contains every member. -/
theorem iSup_eq_of_finrank_le [∀ i, FiniteDimensional K (S i)]
    (hS : Directed (· ≤ ·) S) (i : ι) (h : ∀ j, finrank K (S j) ≤ finrank K (S i)) :
    ⨆ j, S j = S i := by
  refine le_antisymm (iSup_le fun j ↦ ?_) (le_iSup S i)
  obtain ⟨k, hik, hjk⟩ := hS i j
  exact hjk.trans_eq (eq_of_le_of_finrank_eq hik ((finrank_mono hik).antisymm (h k))).symm

/-- Dimension lost by intersecting with a subspace, measured in the ambient quotient.
Only the source of the restriction needs to be finite-dimensional. -/
theorem finrank_map_mkQ_add_finrank_inf (P Q : Submodule K M) [FiniteDimensional K P] :
    finrank K (P.map Q.mkQ) + finrank K ↥(Q ⊓ P) = finrank K P := by
  rw [← (P.quotientComapSubtypeEquivMapMkQ Q).finrank_eq, ← finrank_comap_subtype]
  exact (Q.comap P.subtype).finrank_quotient_add_finrank

/-- If every stage has the same dimension drop on intersection with `Q`, each stage
already realizes every class of the union modulo `Q`. -/
theorem map_mkQ_iSup_eq_of_finrank [∀ i, FiniteDimensional K (S i)]
    (hS : Directed (· ≤ ·) S) (Q : Submodule K M) {d : ℕ}
    (hd : ∀ i, finrank K (S i) = d + finrank K ↥(Q ⊓ S i)) (i : ι) :
    (⨆ j, S j).map Q.mkQ = (S i).map Q.mkQ := by
  have he (j : ι) : finrank K ((S j).map Q.mkQ) = d :=
    Nat.add_right_cancel ((finrank_map_mkQ_add_finrank_inf (S j) Q).trans (hd j))
  rw [map_iSup]
  refine iSup_eq_of_finrank_le (S := fun j ↦ (S j).map Q.mkQ) ?_ i
    (fun j ↦ (he j).trans_le (he i).ge)
  intro j k
  obtain ⟨l, hj, hk⟩ := hS j k
  exact ⟨l, map_mono hj, map_mono hk⟩

/-- The quotient image of the whole union has the common dimension drop.
This formula does not assume the ambient vector space is finite-dimensional. -/
theorem finrank_map_mkQ_iSup [Nonempty ι] [∀ i, FiniteDimensional K (S i)]
    (hS : Directed (· ≤ ·) S) (Q : Submodule K M) {d : ℕ}
    (hd : ∀ i, finrank K (S i) = d + finrank K ↥(Q ⊓ S i)) :
    finrank K ((⨆ i, S i).map Q.mkQ) = d := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  rw [map_mkQ_iSup_eq_of_finrank hS Q hd i]
  exact Nat.add_right_cancel ((finrank_map_mkQ_add_finrank_inf (S i) Q).trans (hd i))

/-- If the union contains the fixed subspace, a single stage and that subspace
together generate the whole union. -/
theorem sup_eq_iSup_of_finrank [∀ i, FiniteDimensional K (S i)]
    (hS : Directed (· ≤ ·) S) {Q : Submodule K M} (hQ : Q ≤ ⨆ j, S j) {d : ℕ}
    (hd : ∀ i, finrank K (S i) = d + finrank K ↥(Q ⊓ S i)) (i : ι) :
    Q ⊔ S i = ⨆ j, S j := by
  rw [← comap_map_mkQ, ← map_mkQ_iSup_eq_of_finrank hS Q hd, comap_map_mkQ, sup_eq_right.mpr hQ]

end Submodule
