/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Regular.IsSMulRegular
public import TauCeti.Algebra.Homology.ModuleCat.Decalage.Almost
public import TauCeti.Algebra.Homology.ModuleCat.Decalage.Single
public import TauCeti.RingTheory.Almost.BasicSetup

/-!
# Principal décalage for an almost setup

The comparison criterion of BMS1, Lemma 8.11, formulated with
`TauCeti.Almost.BasicSetup.IsAlmostIso`. The inclusion of the distinguished ideal in the
ring is an almost isomorphism, but for a proper ideal the reduction of the source has
nonzero almost zero elements, and décalage of the inclusion in any single degree fails
to be a quasi-isomorphism.
-/

public section

open CategoryTheory HomologicalComplex CochainComplex Submodule

universe v u

namespace TauCeti.Almost.BasicSetup

variable {R : Type u} [CommRing R] {S : BasicSetup R} {f : R}
  {C D : CochainComplex (ModuleCat.{v} R) ℤ}

theorem quasiIso_principalDecalageMap_of_isAlmostIso
    (hC : ∀ n, IsSMulRegular (C.X n) f) (hD : ∀ n, IsSMulRegular (D.X n) f)
    (φ : C ⟶ D) (hf : f ∈ S.ideal) (hφ : ∀ n, S.IsAlmostIso (homologyMap φ n).hom)
    (hM : ∀ n, torsionBySet R (C.homology n) S.ideal = ⊥)
    (hQ : ∀ n, torsionBySet R (QuotSMulTop f (C.homology n)) S.ideal = ⊥) :
    QuasiIso (principalDecalageMap hC hD φ) :=
  quasiIso_principalDecalageMap_of_isTorsionBySet hC hD φ hf
    (fun n ↦ isAlmostZero_iff_isTorsionBySet.mp (isAlmostIso_iff.mp (hφ n)).1)
    (fun n ↦ isAlmostZero_iff_isTorsionBySet.mp (isAlmostIso_iff.mp (hφ n)).2) hM hQ

variable (hS : S.ideal ≠ ⊤) (hf : IsSMulRegular R f)

include hf in
theorem torsionBySet_ideal_eq_bot (h : f ∈ S.ideal) :
    torsionBySet R S.ideal S.ideal = ⊥ := by
  refine eq_bot_iff.mpr fun x hx ↦ IsSMulRegular.submodule S.ideal f hf ?_
  exact ((mem_torsionBySet_iff _ _).mp hx ⟨f, h⟩).trans (smul_zero f).symm

include hS hf in
theorem torsionBySet_quotSMulTop_ideal_ne_bot (h : f ∈ S.ideal) :
    torsionBySet R (QuotSMulTop f S.ideal) S.ideal ≠ ⊥ := by
  intro hQ
  obtain ⟨x, hx⟩ := S.ideal.subtype.exists_smul_eq_of_coker_isTorsionBySet h
    Subtype.val_injective
    (isAlmostZero_iff_isTorsionBySet.mp (isAlmostIso_iff.mp S.isAlmostIso_subtype).2) hQ 1
  exact hS (S.ideal.eq_top_iff_one.mpr ((hf hx) ▸ x.property))

include hS in
theorem not_quasiIsoAt_principalDecalageMap_single_subtype (j : ℤ) :
    ¬ QuasiIsoAt (principalDecalageMap
      (isSMulRegular_single_X (A := ModuleCat.of R S.ideal) j
        (IsSMulRegular.submodule S.ideal f hf))
      (isSMulRegular_single_X (A := ModuleCat.of R R) j hf)
      ((single (ModuleCat R) (ComplexShape.up ℤ) j).map (ModuleCat.ofHom S.ideal.subtype))) j := by
  rw [quasiIsoAt_principalDecalageMap_single_iff j (IsSMulRegular.submodule S.ideal f hf) hf,
    ConcreteCategory.isIso_iff_bijective]
  intro h
  obtain ⟨x, hx⟩ := h.2 1
  change (x : R) = 1 at hx
  exact hS (S.ideal.eq_top_iff_one.mpr (hx ▸ x.property))

end TauCeti.Almost.BasicSetup
