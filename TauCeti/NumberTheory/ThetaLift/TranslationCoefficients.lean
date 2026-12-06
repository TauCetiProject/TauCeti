/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Group.Finsupp
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Collecting the translation coefficients of glued theta data

Each gluing residue contributes a translate of the original finitely supported array of
coefficients. Several residues can contribute to the same translation. The collected array
acts on plain vacuum tensors by the original double sum, and its coefficient mass, after any
change of coefficients, grows by at most the number of gluing residues.

This is the coefficient collection in
`New.Data.IsChainDatum.exists_isWeakChainDatum_compositeLift_eq` in
`New/UpperBound/Divisibility/ChainDatumExpansion.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead1/grh).
-/

public section

namespace TauCeti.ThetaLift

open Finsupp

/-- Collect the coefficients of a glued datum. The residue `j` adds the shift `z j` to each
translation label of `c`. Repeated labels contribute additively. -/
noncomputable def gluedTranslationCoeffs {J X A : Type*} [Add X] [AddCommMonoid A]
    (s : Finset J) (z : J → X) (c : X →₀ A) : X →₀ A :=
  ∑ j ∈ s, c.mapDomain (fun x ↦ x + z j)

/-- The collected coefficients are the sum of the pushforwards under the residue shifts. -/
theorem gluedTranslationCoeffs_def {J X A : Type*} [Add X] [AddCommMonoid A]
    (s : Finset J) (z : J → X) (c : X →₀ A) :
    gluedTranslationCoeffs s z c = ∑ j ∈ s, c.mapDomain (fun x ↦ x + z j) := (rfl)

/-- The coefficient of a label is the sum of its shifted input coefficients over the residues. -/
@[simp] theorem gluedTranslationCoeffs_apply {J X A : Type*} [AddGroup X] [AddCommMonoid A]
    (s : Finset J) (z : J → X) (c : X →₀ A) (x : X) :
    gluedTranslationCoeffs s z c x = ∑ j ∈ s, c (x - z j) := by
  rw [gluedTranslationCoeffs, Finset.sum_apply']
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simpa only [sub_add_cancel] using
    mapDomain_apply_of_injective (f := fun t ↦ t + z j) (add_left_injective (z j)) c (x - z j)

/-- A label in the support of the collected coefficients comes from an original label and
one of the residue shifts. This allows support conditions to be checked before collection. -/
theorem exists_add_eq_of_mem_support_gluedTranslationCoeffs {J X A : Type*} [Add X]
    [AddCommMonoid A] {s : Finset J} {z : J → X} {c : X →₀ A} {x : X}
    (hx : x ∈ (gluedTranslationCoeffs s z c).support) :
    ∃ j ∈ s, ∃ t ∈ c.support, t + z j = x := by
  classical
  by_contra! h
  rw [mem_support_iff, gluedTranslationCoeffs, Finset.sum_apply'] at hx
  refine hx (Finset.sum_eq_zero fun j hj ↦ ?_)
  apply notMem_support_iff.mp
  intro hjx
  obtain ⟨t, ht, htx⟩ := Finset.mem_image.mp (mapDomain_support hjx)
  exact h j hj t ht htx

/-- Applying the collected coefficients to any family of vectors gives the sum of the shifted
linear combinations. In particular this applies to the family of plain vacuum tensors, without
requiring the residues or the shifted labels to be distinct. -/
theorem linearCombination_gluedTranslationCoeffs {J X A V : Type*} [Add X] [Semiring A]
    [AddCommMonoid V] [Module A V] (s : Finset J) (z : J → X) (c : X →₀ A) (v : X → V) :
    linearCombination A v (gluedTranslationCoeffs s z c) =
      ∑ j ∈ s, linearCombination A (fun x ↦ v (x + z j)) c := by
  simp [gluedTranslationCoeffs, map_sum, linearCombination_mapDomain, Function.comp_def]

/-- An additive change of coefficients commutes with collecting the gluing residues. -/
@[simp] theorem mapRange_gluedTranslationCoeffs {J X A B : Type*} [Add X] [AddCommMonoid A]
    [AddCommMonoid B] (s : Finset J) (z : J → X) (c : X →₀ A) (σ : A →+ B) :
    mapRange σ σ.map_zero (gluedTranslationCoeffs s z c) =
      gluedTranslationCoeffs s z (mapRange σ σ.map_zero c) := by
  rw [gluedTranslationCoeffs, gluedTranslationCoeffs]
  rw [← mapRange.addMonoidHom_apply (f := σ), map_sum]
  exact Finset.sum_congr rfl fun j _ ↦
    (mapDomain_mapRange _ _ _ _ σ.map_add).symm

/-- Collecting the residue shifts costs at most one copy of the input coefficient mass per
residue. Cancellations when different contributions meet can only reduce the mass. -/
theorem sum_norm_gluedTranslationCoeffs_le {J X A : Type*} [Add X] [SeminormedAddCommGroup A]
    (s : Finset J) (z : J → X) (c : X →₀ A) :
    ((gluedTranslationCoeffs s z c).sum fun _ a ↦ ‖a‖) ≤
      s.card * c.sum fun _ a ↦ ‖a‖ := by
  rw [gluedTranslationCoeffs_def]
  refine (Finset.le_sum_of_subadditive (fun g : X →₀ A ↦ g.sum fun _ a ↦ ‖a‖)
    (by simp) sum_norm_add_le s _).trans ?_
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun j _ ↦ sum_norm_mapDomain_le _ _

end TauCeti.ThetaLift
