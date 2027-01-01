/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.RingTheory.DiscreteValuationRing.Basic
import TauCeti.RingTheory.Henselian.Factorization

/-!
# Checks for lifting coprime factorizations along a Henselian pair

Over a complete discrete valuation ring, coprime monic factorizations over the residue field lift
uniquely, because the ring is Henselian for its maximal ideal, the kernel of the residue map.
-/

open Polynomial

/-- **Coprime factors over a complete DVR.** Over a discrete valuation ring `O` complete for its
maximal ideal, a factorization `g₀ h₀` of the reduction of a monic `f` into coprime factors over
the residue field, with `g₀` monic, lifts to exactly one monic factorization of `f`; the cofactor
`h₀` is then monic as well. -/
example (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (IsLocalRing.maximalIdeal O) O] {f : O[X]} (hf : f.Monic)
    {g₀ h₀ : (IsLocalRing.ResidueField O)[X]} (hg₀ : g₀.Monic) (hcop : IsCoprime g₀ h₀)
    (hfac : f.map (IsLocalRing.residue O) = g₀ * h₀) :
    ∃! gh : O[X] × O[X], gh.1.Monic ∧ gh.2.Monic ∧ gh.1 * gh.2 = f ∧
      gh.1.map (IsLocalRing.residue O) = g₀ ∧ gh.2.map (IsLocalRing.residue O) = h₀ := by
  have : HenselianRing O (RingHom.ker (IsLocalRing.residue O)) := by
    rw [IsLocalRing.ker_residue]; infer_instance
  exact (IsLocalRing.residue O).existsUnique_monic_mul_eq_of_surjective
    IsLocalRing.residue_surjective hf hg₀ hcop hfac

/-- **Pairwise coprime factors over a complete DVR.** Over a discrete valuation ring `O` complete
for its maximal ideal, a factorization of the reduction of a monic `f` into finitely many pairwise
coprime monic factors over the residue field lifts to exactly one monic factorization of `f`. -/
example (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (IsLocalRing.maximalIdeal O) O] {ι : Type*} [Fintype ι] {f : O[X]}
    (hf : f.Monic) {g₀ : ι → (IsLocalRing.ResidueField O)[X]} (hg₀ : ∀ i, (g₀ i).Monic)
    (hcop : Pairwise (Function.onFun IsCoprime g₀))
    (hfac : f.map (IsLocalRing.residue O) = ∏ i, g₀ i) :
    ∃! g : ι → O[X], (∀ i, (g i).Monic) ∧ ∏ i, g i = f ∧
      ∀ i, (g i).map (IsLocalRing.residue O) = g₀ i := by
  have : HenselianRing O (RingHom.ker (IsLocalRing.residue O)) := by
    rw [IsLocalRing.ker_residue]; infer_instance
  exact (IsLocalRing.residue O).existsUnique_monic_prod_eq_of_surjective
    IsLocalRing.residue_surjective hf hg₀ hcop hfac
