/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.DynkinType

import TauCeti.LinearAlgebra.RootSystem.Flip
import TauCeti.LinearAlgebra.RootSystem.PairingInvariance

/-!
# Bases under pairing-preserving bijections of root indices

A bijection of root indices that preserves the integer root-coroot pairings preserves all integer
linear relations among roots and among coroots. So it carries a base of a finite crystallographic
root pairing to a base of an integral root pairing. No linear map between the ambient modules is
required, and neither the roots nor the coroots need span them.

## Main definitions

* `RootPairing.Base.mapOfPairingIn`: the image of a base under such a bijection.

## Main results

* `TauCeti.HasCartanType.mapOfPairingIn`: the image has the same Cartan type.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4--6*, Ch. VI, §1.
-/

public section

namespace RootPairing

variable {ι R M N ι₂ X Y : Type*} [CommRing R] [IsDomain R] [CharZero R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup X] [AddCommGroup Y]
  {P : RootPairing ι R M N} [Finite ι] [P.IsCrystallographic] {P₂ : RootPairing ι₂ ℤ X Y}

section Root

variable (e : ι ≃ ι₂) (he : ∀ i j, P₂.pairingIn ℤ (e i) (e j) = P.pairingIn ℤ i j)

include he

private theorem linearCombination_root_mem_closure {s : Set ι} {z : ι →₀ ℤ}
    (hz : Finsupp.linearCombination ℤ P.root z ∈ AddSubmonoid.closure (P.root '' s)) :
    Finsupp.linearCombination ℤ (P₂.root ∘ e) z ∈ AddSubmonoid.closure (P₂.root '' (e '' s)) := by
  -- An element of the first cone has a lift whose other image is in the second cone.
  obtain ⟨c, hcz, hc⟩ : ∃ c, Finsupp.linearCombination ℤ P.root c =
      Finsupp.linearCombination ℤ P.root z ∧ Finsupp.linearCombination ℤ (P₂.root ∘ e) c ∈
        AddSubmonoid.closure (P₂.root '' (e '' s)) := by
    generalize Finsupp.linearCombination ℤ P.root z = x at hz
    induction hz using AddSubmonoid.closure_induction with
    | mem _ hx =>
      obtain ⟨i, hi, rfl⟩ := hx
      refine ⟨.single i 1, by simp, ?_⟩
      have h := AddSubmonoid.subset_closure
        (Set.mem_image_of_mem P₂.root (Set.mem_image_of_mem e hi))
      simpa using h
    | zero => exact ⟨0, by simp, by simp⟩
    | add _ _ _ _ hx hy =>
      obtain ⟨a, rfl, ha⟩ := hx
      obtain ⟨b, rfl, hb⟩ := hy
      exact ⟨a + b, map_add _ _ _, by rw [map_add]; exact add_mem ha hb⟩
  have h := (linearCombination_root_eq_zero_iff_of_pairingIn e he (c - z)).mpr
    (by rw [map_sub, hcz, sub_self])
  rw [map_sub, sub_eq_zero] at h
  exact h ▸ hc

private theorem root_mem_or_neg_mem_closure {s : Set ι}
    (hs : ∀ i, P.root i ∈ AddSubmonoid.closure (P.root '' s) ∨
      -P.root i ∈ AddSubmonoid.closure (P.root '' s)) (i : ι₂) :
    P₂.root i ∈ AddSubmonoid.closure (P₂.root '' (e '' s)) ∨
      -P₂.root i ∈ AddSubmonoid.closure (P₂.root '' (e '' s)) := by
  obtain ⟨i, rfl⟩ := e.surjective i
  refine (hs i).imp (fun h ↦ ?_) fun h ↦ ?_
  · simpa using linearCombination_root_mem_closure e he (z := .single i 1) (by simpa using h)
  · simpa using linearCombination_root_mem_closure e he (z := .single i (-1)) (by simpa using h)

private theorem linearIndepOn_root_image {s : Set ι} (hs : LinearIndepOn R P.root s) :
    LinearIndepOn ℤ P₂.root (e '' s) := by
  refine LinearIndepOn.image_of_comp e P₂.root ?_
  rw [linearIndepOn_iff]
  exact fun z hz h0 ↦ linearIndepOn_iff.mp (hs.restrict_scalars' ℤ) z hz
    ((linearCombination_root_eq_zero_iff_of_pairingIn e he z).mp h0)

end Root

variable (b : P.Base) (e : ι ≃ ι₂) (he : ∀ i j, P₂.pairingIn ℤ (e i) (e j) = P.pairingIn ℤ i j)

/-- The base of an integral root pairing obtained from a base of a finite crystallographic root
pairing and a bijection of root indices preserving the integer root-coroot pairings. -/
noncomputable def Base.mapOfPairingIn : P₂.Base where
  support := b.support.map e.toEmbedding
  linearIndepOn_root := by
    simpa using linearIndepOn_root_image e he b.linearIndepOn_root
  linearIndepOn_coroot := by
    simpa using linearIndepOn_root_image (P := P.flip) (P₂ := P₂.flip) e
      (fun i j ↦ by rw [pairingIn_flip, pairingIn_flip, he]) b.linearIndepOn_coroot
  root_mem_or_neg_mem := by
    simpa using root_mem_or_neg_mem_closure e he b.root_mem_or_neg_mem
  coroot_mem_or_neg_mem := by
    simpa using root_mem_or_neg_mem_closure (P := P.flip) (P₂ := P₂.flip) e
      (fun i j ↦ by rw [pairingIn_flip, pairingIn_flip, he]) b.coroot_mem_or_neg_mem

@[simp]
theorem Base.support_mapOfPairingIn :
    (b.mapOfPairingIn e he).support = b.support.map e.toEmbedding :=
  (rfl)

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
