/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Lattice.ValuationRing
import TauCeti.Order.Chain
import Mathlib.RingTheory.Jacobson.Radical
import TauCeti.RingTheory.LocalRing.CovBy
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Order.Interval.Set.Nat

/-!
# Counting a chain in a lattice interval

For a member `L` of a periodic lattice chain over a discrete valuation ring in positive
dimension, the count in `(𝔪 L, L]` equals the period (the number of homothety classes, see
`IsChain.ncard_inter_Ioc_maximalIdeal_smul`). The bounds on this count give the period bounds.

## Main results

* `IsChain.finite_and_ncard_inter_Ioc_maximalIdeal_smul_residueField`: over a local ring with
  finite-dimensional reduction of `L`, the count is finite and at most the residue dimension.
  It is positive if the chain contains `L` and the residue dimension is positive.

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

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- For a chain `C` of submodules over a local ring and a submodule `L` with finite-dimensional
reduction, the members in `(maximalIdeal R • L, L]` form a finite set of size at most the
residue dimension. The size is positive if the dimension is positive and `L` belongs to `C`. -/
theorem IsChain.finite_and_ncard_inter_Ioc_maximalIdeal_smul_residueField
    [IsLocalRing R] {C : Set (Submodule R V)} (hC : IsChain (· ≤ ·) C) (L : Submodule R V)
    [FiniteDimensional (ResidueField R) (ResidueField R ⊗[R] L)] :
    (C ∩ Set.Ioc (maximalIdeal R • L) L).Finite ∧
      (C ∩ Set.Ioc (maximalIdeal R • L) L).ncard ≤
        finrank (ResidueField R) (ResidueField R ⊗[R] L) ∧
      (L ∈ C → 0 < finrank (ResidueField R) (ResidueField R ⊗[R] L) →
        0 < (C ∩ Set.Ioc (maximalIdeal R • L) L).ncard) := by
  -- One dimension map gives both counting assertions and the endpoint comparison.
  let S := C ∩ Set.Ioc (maximalIdeal R • L) L
  let e := iccOrderIsoResidueSubmodule L
  let j : S ↪o Set.Icc (maximalIdeal R • L) L :=
    Subtype.orderEmbedding fun _ h ↦ Set.Ioc_subset_Icc_self h.2
  let f (N : S) := finrank (ResidueField R) (e (j N))
  have hle : maximalIdeal R • L ≤ L := smul_le_right
  have hleft : e ⟨maximalIdeal R • L, le_rfl, hle⟩ = ⊥ := iccOrderIsoResidueSubmodule_left L _
  have hmaps : Set.MapsTo f Set.univ
      (Set.Ioc 0 (finrank (ResidueField R) (ResidueField R ⊗[R] L))) := by
    intro N _
    refine ⟨?_, Submodule.finrank_le _⟩
    rw [← finrank_bot (ResidueField R) (ResidueField R ⊗[R] L), ← hleft]
    have hlt : (⟨maximalIdeal R • L, le_rfl, hle⟩ : Set.Icc (maximalIdeal R • L) L) < j N :=
      N.property.2.1
    exact Submodule.finrank_strictMono (e.strictMono hlt)
  have hmono : StrictMono f := Submodule.finrank_strictMono.comp (e.strictMono.comp j.strictMono)
  have hs : IsChain (· ≤ ·) S := hC.mono Set.inter_subset_left
  have hinj := (isChain_coe_univ_iff.mpr hs).injOn_of_strictMonoOn (hmono.strictMonoOn _)
  have hfinite : S.Finite :=
    Set.finite_coe_iff.mp <| Set.finite_univ_iff.mp <|
      Set.Finite.of_injOn hmaps hinj (Set.finite_Ioc ..)
  refine ⟨hfinite, ?_, fun hL hn ↦ (Set.ncard_pos hfinite).mpr ⟨L, hL, ?_, le_rfl⟩⟩
  · rw [← Set.ncard_coe S]
    simpa only [Set.ncard_Ioc_nat, Nat.sub_zero] using
      Set.ncard_le_ncard_of_injOn f hmaps hinj (Set.finite_Ioc ..)
  · have := Module.nontrivial_of_finrank_pos hn
    have h : e ⟨maximalIdeal R • L, le_rfl, hle⟩ < e ⟨L, hle, le_rfl⟩ := by
      rw [hleft, iccOrderIsoResidueSubmodule_right]
      exact bot_lt_top
    exact e.lt_iff_lt.mp h

/-- For a chain `C` of submodules and a full lattice `L` over a valuation ring in a
finite-dimensional vector space over its fraction field, the members strictly above
`maximalIdeal R • L` and contained in `L` form a finite set. Its cardinality is at most the
dimension, and is positive if the dimension is positive and `L` belongs to `C`. -/
theorem IsChain.finite_and_ncard_inter_Ioc_maximalIdeal_smul
    [IsDomain R] [ValuationRing R] (K : Type*) [Field K] [Algebra R K]
    [IsFractionRing R K] [Module K V] [IsScalarTower R K V]
    {C : Set (Submodule R V)} (hC : IsChain (· ≤ ·) C) (L : Submodule R V) [L.IsFullLattice K] :
    (C ∩ Set.Ioc (maximalIdeal R • L) L).Finite ∧
      (C ∩ Set.Ioc (maximalIdeal R • L) L).ncard ≤ finrank K V ∧
      (L ∈ C → 0 < finrank K V → 0 < (C ∩ Set.Ioc (maximalIdeal R • L) L).ncard) := by
  have := IsLattice.finite K L
  obtain ⟨hf, hb, _⟩ := hC.finite_and_ncard_inter_Ioc_maximalIdeal_smul_residueField L
  rw [IsFullLattice.finrank_residueField_tensorProduct K L] at hb
  refine ⟨hf, hb, fun hL hn ↦ (Set.ncard_pos hf).mpr ⟨L, hL, ?_, le_rfl⟩⟩
  rw [← IsFullLattice.finrank_eq K L] at hn
  have hne := Submodule.nontrivial_iff_ne_bot.mp (Module.nontrivial_of_finrank_pos hn)
  rw [← ringJacobson_eq_maximalIdeal]
  exact Submodule.FG.jacobson_smul_lt hne (IsLattice.fg K L)
