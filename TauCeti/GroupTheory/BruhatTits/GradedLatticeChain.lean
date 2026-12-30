/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
public import TauCeti.GroupTheory.BruhatTits.LatticeClass
import Mathlib.Algebra.Pointwise.Stabilizer

/-!
# Graded periodic lattice chains

We describe the linear automorphisms preserving a graded chain by their action on a family
of lattices that meets every homothety class of the chain.

## Main definitions and results

* `TauCeti.GLBuilding.GradedLatticeChain` is a nonempty chain of full lattices over a discrete
  valuation ring, stable under nonzero scalars of its fraction field, with a strictly
  decreasing real grading shifted by the normalized additive valuation.
* `GradedLatticeChain.gradingGraph` pairs each chain member with its grade.
* `GradedLatticeChain.stabilizer_gradingGraph_eq_iInf` computes the graph stabilizer as the
  intersection of the stabilizers of any family in the chain whose scalar translates cover it.

## References

* F. Bruhat and J. Tits, *Schémas en groupes et immeubles des groupes classiques sur un corps
  local*, Bull. Soc. Math. France 112 (1984), §§1.4–1.5, 1.17(i).
-/

public section

open scoped Pointwise

namespace TauCeti.GLBuilding

/-- A nonempty chain of full lattices stable under homotheties, with a real grading.
The grading decreases strictly under inclusion, shifts by the additive valuation of a
nonzero scalar and vanishes outside the chain. -/
structure GradedLatticeChain (O K V : Type*) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Field K] [Algebra O K] [IsFractionRing O K]
    [AddCommGroup V] [Module O V] [Module K V] [IsScalarTower O K V] where
  /-- The full lattices of the chain. -/
  chain : Set (fullLattices O K V)
  nonempty : chain.Nonempty
  isChain : IsChain (· ≤ ·) chain
  smul_mem : ∀ (t : Kˣ) {L}, L ∈ chain → t • L ∈ chain
  /-- The grade of a lattice, extended by zero outside the chain. -/
  grade : fullLattices O K V → ℝ
  strictAntiOn : StrictAntiOn grade chain
  grade_smul : ∀ (t : Kˣ) {L}, L ∈ chain →
    grade (t • L) = grade L - ((WithZero.log
      ((IsDiscreteValuationRing.maximalIdeal O).valuation K (t : K)) : ℤ) : ℝ)
  grade_eq_zero : ∀ {L}, L ∉ chain → grade L = 0

namespace GradedLatticeChain

variable {O K V : Type*} [CommRing O] [Field K] [Algebra O K] [AddCommGroup V] [Module O V]
  [Module K V] [IsScalarTower O K V]

/-- A linear automorphism moves the lattice and leaves the grade coordinate unchanged. -/
scoped instance : MulAction (V ≃ₗ[K] V) (fullLattices O K V × ℝ) where
  smul g p := (g • p.1, p.2)
  one_smul p := Prod.ext (one_smul _ p.1) rfl
  mul_smul g h p := Prod.ext (mul_smul g h p.1) rfl

/-- The action on a lattice and a real number changes only the lattice. -/
@[simp]
theorem smul_pair (g : V ≃ₗ[K] V) (L : fullLattices O K V) (r : ℝ) :
    g • (L, r) = (g • L, r) :=
  (rfl)

variable [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O K]
  (C : GradedLatticeChain O K V)

/-- The graph of the grading restricted to the chain. -/
def gradingGraph : Set (fullLattices O K V × ℝ) :=
  {p | p.1 ∈ C.chain ∧ p.2 = C.grade p.1}

/-- A pair belongs to the grading graph exactly when its lattice is in the chain
and its second coordinate is the grade of that lattice. -/
@[simp]
theorem mem_gradingGraph {p : fullLattices O K V × ℝ} :
    p ∈ C.gradingGraph ↔ p.1 ∈ C.chain ∧ p.2 = C.grade p.1 :=
  Iff.rfl

/-- For a family of chain members whose scalar translates cover the chain, the stabilizer
of the grading graph is the intersection of the stabilizers of the family members. -/
theorem stabilizer_gradingGraph_eq_iInf {ι : Type*} (L : ι → fullLattices O K V)
    (hL : ∀ i, L i ∈ C.chain)
    (hcover : ∀ M ∈ C.chain, ∃ (i : ι) (t : Kˣ), M = t • L i) :
    MulAction.stabilizer (V ≃ₗ[K] V) C.gradingGraph =
      ⨅ i, MulAction.stabilizer (V ≃ₗ[K] V) (L i) := by
  ext g
  rw [Subgroup.mem_iInf, MulAction.mem_stabilizer_set]
  constructor
  · intro hg i
    rw [MulAction.mem_stabilizer_iff]
    have hp := (hg (L i, C.grade (L i))).mpr (C.mem_gradingGraph.mpr ⟨hL i, rfl⟩)
    rw [smul_pair] at hp
    obtain ⟨hm, he⟩ := C.mem_gradingGraph.mp hp
    by_contra hne
    rcases C.isChain.lt_of_le hm (hL i) hne with h | h
    · exact (C.strictAntiOn hm (hL i) h).ne he
    · exact (C.strictAntiOn (hL i) hm h).ne he.symm
  · intro hg
    have hfix : ∀ M ∈ C.chain, g • M = M := by
      intro M hM
      obtain ⟨i, t, rfl⟩ := hcover M hM
      rw [smul_comm, MulAction.mem_stabilizer_iff.mp (hg i)]
    rintro ⟨M, r⟩
    simp only [smul_pair, C.mem_gradingGraph]
    constructor
    · rintro ⟨hm, he⟩
      have e : g • M = M := by simpa only [inv_smul_smul] using congrArg (g⁻¹ • ·) (hfix _ hm)
      exact e ▸ ⟨hm, he⟩
    · rintro ⟨hm, he⟩
      exact (hfix M hm).symm ▸ ⟨hm, he⟩

end GradedLatticeChain
end TauCeti.GLBuilding
