/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.DynkinType

import TauCeti.LinearAlgebra.RootSystem.Flip
import TauCeti.LinearAlgebra.RootSystem.PairingInvariance
import TauCeti.LinearAlgebra.RootSystem.Positive

/-!
# Bases under pairing-preserving bijections of root indices

A bijection of root indices that preserves the integer root-coroot pairings preserves all integer
linear relations among roots and among coroots. So it carries a base of a finite crystallographic
root pairing to a base of the other root pairing. The two coefficient rings can be different domains
of characteristic zero. No linear map between the ambient modules is required, and neither the roots
nor the coroots need span them.

## Main definitions

* `RootPairing.Base.mapOfPairingIn`: the image of a base under such a bijection.

## Main results

* `RootPairing.Base.isPos_mapOfPairingIn_iff`: the bijection preserves positivity of roots.
* `TauCeti.HasCartanType.mapOfPairingIn`: the image has the same Cartan type.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4--6*, Ch. VI, §1.
-/

public section

namespace RootPairing

variable {ι R M N ι₂ S X Y : Type*} [CommRing R] [IsDomain R] [CharZero R]
  [CommRing S] [IsDomain S] [CharZero S]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup X] [Module S X] [AddCommGroup Y] [Module S Y]
  {P : RootPairing ι R M N} [Finite ι] [P.IsCrystallographic]
  {P₂ : RootPairing ι₂ S X Y} [P₂.IsCrystallographic]

variable (b : P.Base) (e : ι ≃ ι₂) (he : ∀ i j, P₂.pairingIn ℤ (e i) (e j) = P.pairingIn ℤ i j)

/-- The base of a crystallographic root pairing obtained from a base of a finite crystallographic
root pairing and a bijection of root indices preserving the integer root-coroot pairings. -/
noncomputable def Base.mapOfPairingIn : P₂.Base where
  support := b.support.map e.toEmbedding
  linearIndepOn_root := by
    simpa using (linearIndepOn_root_image_iff_of_pairingIn e he).mpr b.linearIndepOn_root
  linearIndepOn_coroot := by
    simpa using (linearIndepOn_root_image_iff_of_pairingIn (P := P.flip) (P₂ := P₂.flip) e
      fun i j ↦ by rw [pairingIn_flip, pairingIn_flip, he]).mpr b.linearIndepOn_coroot
  root_mem_or_neg_mem := by
    simpa using (root_mem_or_neg_mem_closure_iff_of_pairingIn e he).mpr b.root_mem_or_neg_mem
  coroot_mem_or_neg_mem := by
    simpa using (root_mem_or_neg_mem_closure_iff_of_pairingIn (P := P.flip) (P₂ := P₂.flip) e
      fun i j ↦ by rw [pairingIn_flip, pairingIn_flip, he]).mpr b.coroot_mem_or_neg_mem

@[simp]
theorem Base.support_mapOfPairingIn :
    (b.mapOfPairingIn e he).support = b.support.map e.toEmbedding :=
  (rfl)

/-- A pairing-preserving bijection preserves and reflects positivity of roots, for a base and its
image. -/
@[simp]
theorem Base.isPos_mapOfPairingIn_iff (i : ι) :
    (b.mapOfPairingIn e he).IsPos (e i) ↔ b.IsPos i := by
  rw [Base.isPos_iff_root_mem_closure, Base.isPos_iff_root_mem_closure,
    Base.support_mapOfPairingIn, Finset.coe_map, Equiv.coe_toEmbedding]
  simpa using linearCombination_root_mem_closure_iff_of_pairingIn e he (z := .single i 1)

/-- The image of a base under a pairing-preserving bijection has the same Cartan type. -/
theorem _root_.TauCeti.HasCartanType.mapOfPairingIn {b : P.Base} {t : TauCeti.DynkinType}
    (h : TauCeti.HasCartanType P b t) :
    TauCeti.HasCartanType P₂ (b.mapOfPairingIn e he) t := by
  obtain ⟨g, hg⟩ := (TauCeti.hasCartanType_iff _ _).mp h
  have hs (i : ι) : i ∈ b.support ↔ e i ∈ (b.mapOfPairingIn e he).support := by simp
  refine (TauCeti.hasCartanType_iff _ _).mpr ⟨(e.subtypeEquiv hs).symm.trans g, fun i j ↦ ?_⟩
  obtain ⟨i, rfl⟩ := (e.subtypeEquiv hs).surjective i
  obtain ⟨j, rfl⟩ := (e.subtypeEquiv hs).surjective j
  rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply, ← hg]
  simpa only [Base.cartanMatrixIn_def, Equiv.subtypeEquiv_apply] using he i j

end RootPairing
