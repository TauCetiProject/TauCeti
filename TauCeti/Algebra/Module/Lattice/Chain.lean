/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Lattice.ValuationRing
import TauCeti.RingTheory.LocalRing.CovBy
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Order.Interval.Set.Nat

/-!
# Counting a chain in a lattice interval

For a full lattice `L` over a valuation ring, the count in `(𝔪 L, L]` bounds the period of a
periodic lattice chain over a discrete valuation ring.

## Main results

* `IsChain.finite_and_ncard_inter_Ioc_maximalIdeal_smul`: in a finite-dimensional vector space
  over the fraction field, the interval meets a chain of submodules in a finite set of size at
  most the dimension. The size is positive if the dimension is positive and the chain contains
  `L`.

## References

* F. Bruhat and J. Tits, *Schémas en groupes et immeubles des groupes classiques sur un corps
  local*, 1984, §1.9, p. 268.
* `Submodule.iccOrderIsoResidueSubmodule` and
  `Submodule.IsFullLattice.finrank_residueField_tensorProduct`
  give the subspace correspondence and dimension used here.
* OpenAI Codex (GPT-6.2 Sol) assisted with the formalization.
-/

public section

open IsLocalRing Module Submodule
open scoped TensorProduct

variable {R V : Type*} [CommRing R] [IsDomain R] [ValuationRing R] [AddCommGroup V] [Module R V]

/-- For a chain `C` of submodules and a full lattice `L` over a valuation ring in a
finite-dimensional vector space over its fraction field, the members strictly above
`maximalIdeal R • L` and contained in `L` form a finite set. Its cardinality is at most the
dimension, and is positive if the dimension is positive and `L` belongs to `C`. -/
theorem IsChain.finite_and_ncard_inter_Ioc_maximalIdeal_smul (K : Type*) [Field K] [Algebra R K]
    [IsFractionRing R K] [Module K V] [IsScalarTower R K V]
    {C : Set (Submodule R V)} (hC : IsChain (· ≤ ·) C) (L : Submodule R V) [L.IsFullLattice K] :
    (C ∩ Set.Ioc (maximalIdeal R • L) L).Finite ∧
      (C ∩ Set.Ioc (maximalIdeal R • L) L).ncard ≤ finrank K V ∧
      (L ∈ C → 0 < finrank K V → 0 < (C ∩ Set.Ioc (maximalIdeal R • L) L).ncard) := by
  -- The same dimension map gives finiteness and the bound, and its endpoints witness positivity.
  have := Module.Finite.of_fg (IsLattice.fg K L)
  let S := C ∩ Set.Ioc (maximalIdeal R • L) L
  let e := iccOrderIsoResidueSubmodule L
  let j (N : S) : Set.Icc (maximalIdeal R • L) L := ⟨N.val, N.property.2.1.le, N.property.2.2⟩
  let f (N : S) := finrank (ResidueField R) (e (j N))
  have hd := IsFullLattice.finrank_residueField_tensorProduct K L
  have hle : maximalIdeal R • L ≤ L := smul_le_right
  have hleft : e ⟨maximalIdeal R • L, le_rfl, hle⟩ = ⊥ := iccOrderIsoResidueSubmodule_left L _
  have hright : e ⟨L, hle, le_rfl⟩ = ⊤ := iccOrderIsoResidueSubmodule_right L _
  have hmaps : Set.MapsTo f Set.univ (Set.Ioc 0 (finrank K V)) := by
    intro N _
    refine ⟨?_, (Submodule.finrank_le _).trans_eq hd⟩
    rw [← finrank_bot (ResidueField R) (ResidueField R ⊗[R] L), ← hleft]
    have hlt : (⟨maximalIdeal R • L, le_rfl, hle⟩ : Set.Icc (maximalIdeal R • L) L) < j N :=
      N.property.2.1
    exact Submodule.finrank_strictMono (e.strictMono hlt)
  have hj : StrictMono j := fun _ _ h ↦ h
  have hmono : StrictMono f := Submodule.finrank_strictMono.comp (e.strictMono.comp hj)
  have hinj : Set.InjOn f Set.univ := by
    intro M _ N _ heq
    apply Subtype.ext
    rcases hC.total M.property.1 N.property.1 with h | h
    · exact (lt_or_eq_of_le h).resolve_left fun hlt ↦ (hmono hlt).ne heq
    · exact ((lt_or_eq_of_le h).resolve_left fun hlt ↦ (hmono hlt).ne heq.symm).symm
  have hfinite : S.Finite :=
    Set.finite_coe_iff.mp <| Set.finite_univ_iff.mp <|
      Set.Finite.of_injOn hmaps hinj (Set.finite_Ioc ..)
  refine ⟨hfinite, ?_, fun hL hn ↦ (Set.ncard_pos hfinite).mpr ⟨L, hL, ?_, le_rfl⟩⟩
  · rw [← Set.ncard_coe S]
    simpa only [Set.ncard_Ioc_nat, Nat.sub_zero] using
      Set.ncard_le_ncard_of_injOn f hmaps hinj (Set.finite_Ioc ..)
  · apply hle.lt_of_ne
    intro heq
    have h : e ⟨maximalIdeal R • L, le_rfl, hle⟩ = e ⟨L, hle, le_rfl⟩ :=
      congrArg e (Subtype.ext heq)
    rw [hleft, hright] at h
    rw [← hd, ← finrank_top (ResidueField R) (ResidueField R ⊗[R] L), ← h, finrank_bot] at hn
    exact lt_irrefl _ hn
