/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
public import TauCeti.GroupTheory.BruhatTits.LatticeClass
import TauCeti.Order.Chain

/-!
# Graded periodic lattice chains

Over a complete discretely valued field, a point of the enlarged building of `GL(V)` for a
nonzero finite-dimensional space `V` corresponds to a splittable additive norm. Its closed
balls form a periodic lattice chain. The real grade of each ball is the least value of the
norm on it. This correspondence is background and is not proved here.

We compute the stabilizer of the graded chain, hence of the corresponding point under
this equivariant correspondence, using one lattice from each homothety class of the chain.

## Main definitions and results

* `TauCeti.GLBuilding.GradedLatticeChain` is a nonempty chain of full lattices over a discrete
  valuation ring, stable under nonzero scalars of its fraction field, with a strictly
  decreasing real grading shifted by the normalized additive valuation.
* Linear automorphisms act on graded chains by transporting lattices with their grades.
* `GradedLatticeChain.stabilizer_eq_iInf` computes the graded chain stabilizer as the intersection
  of the stabilizers of any family in the chain whose scalar translates cover it.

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

variable [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O K]

/-- Equality of graded chains can be checked on the common chain. -/
@[ext]
theorem ext {C D : GradedLatticeChain O K V} (hc : C.chain = D.chain)
    (hg : ∀ L ∈ C.chain, C.grade L = D.grade L) : C = D := by
  have he : C.grade = D.grade := by
    funext L
    by_cases h : L ∈ C.chain
    · exact hg L h
    · rw [C.grade_eq_zero h, D.grade_eq_zero (hc ▸ h)]
  cases C
  cases D
  congr

variable (C : GradedLatticeChain O K V)

attribute [simp] grade_smul grade_eq_zero

/-- Homotheties preserve and reflect membership in the chain. -/
@[simp]
theorem smul_mem_iff (t : Kˣ) {L : fullLattices O K V} : t • L ∈ C.chain ↔ L ∈ C.chain :=
  (⟨C.chain, C.smul_mem⟩ : SubMulAction Kˣ (fullLattices O K V)).smul_mem_iff' t (x := L)

/-- On the chain, the grade reverses the order of inclusion. -/
@[simp]
theorem grade_le_grade_iff {L M : fullLattices O K V} (hL : L ∈ C.chain) (hM : M ∈ C.chain) :
    C.grade L ≤ C.grade M ↔ M ≤ L := by
  simpa only [Function.comp_apply, OrderDual.toDual_le_toDual] using
    (C.isChain.le_iff_le_of_strictMonoOn C.strictAntiOn.dual_right hM hL).symm

/-- On the chain, grades detect strict inclusion in reverse order. -/
@[simp]
theorem grade_lt_grade_iff {L M : fullLattices O K V} (hL : L ∈ C.chain) (hM : M ∈ C.chain) :
    C.grade L < C.grade M ↔ M < L := by
  simp only [lt_iff_le_not_ge, C.grade_le_grade_iff hL hM, C.grade_le_grade_iff hM hL]

/-- A grade determines at most one member of the chain. -/
theorem grade_injOn : Set.InjOn C.grade C.chain :=
  (C.isChain.injOn_of_strictMonoOn C.strictAntiOn.dual_right).of_comp

/-- A linear automorphism transports the chain and pulls the grade back by its inverse. -/
instance : SMul (V ≃ₗ[K] V) (GradedLatticeChain O K V) where
  smul g D := {
    chain := g • D.chain
    nonempty := Set.smul_set_nonempty.mpr D.nonempty
    isChain := by
      rw [← Set.image_smul]
      refine IsChain.image_of_map_rel (· ≤ ·) (· ≤ ·) _ ?_ D.isChain
      intro L M h
      exact (fullLattices.linearEquiv_smul_le_smul_iff g).2 h
    smul_mem := by
      intro t L h
      rw [Set.mem_smul_set_iff_inv_smul_mem, smul_comm]
      exact D.smul_mem t (Set.mem_smul_set_iff_inv_smul_mem.mp h)
    grade := fun L => D.grade (g⁻¹ • L)
    strictAntiOn := by
      intro L hL M hM h
      apply D.strictAntiOn (Set.mem_smul_set_iff_inv_smul_mem.mp hL)
        (Set.mem_smul_set_iff_inv_smul_mem.mp hM)
      exact (fullLattices.linearEquiv_smul_lt_smul_iff g⁻¹).2 h
    grade_smul := by
      intro t L h
      rw [smul_comm, D.grade_smul t (Set.mem_smul_set_iff_inv_smul_mem.mp h)]
    grade_eq_zero := fun h => D.grade_eq_zero (mt Set.mem_smul_set_iff_inv_smul_mem.mpr h) }

/-- The underlying chain is the image under the linear automorphism. -/
@[simp]
theorem smul_chain (g : V ≃ₗ[K] V) : (g • C).chain = g • C.chain :=
  (rfl)

/-- Membership in the translated chain is tested on the inverse translate. -/
@[simp↓]
theorem mem_smul_chain (g : V ≃ₗ[K] V) {L : fullLattices O K V} :
    L ∈ (g • C).chain ↔ g⁻¹ • L ∈ C.chain := by
  rw [smul_chain, Set.mem_smul_set_iff_inv_smul_mem]

/-- The transported grade evaluates the original grade on the inverse translate. -/
@[simp]
theorem smul_grade (g : V ≃ₗ[K] V) (L : fullLattices O K V) :
    (g • C).grade L = C.grade (g⁻¹ • L) :=
  (rfl)

/-- Linear automorphisms act on graded periodic lattice chains. -/
instance : MulAction (V ≃ₗ[K] V) (GradedLatticeChain O K V) where
  one_smul D := by
    apply ext
    · rw [smul_chain, one_smul]
    · intro L _
      rw [smul_grade, inv_one, one_smul]
  mul_smul g h D := by
    apply ext
    · simp only [smul_chain, mul_smul]
    · intro L _
      simp only [smul_grade, mul_inv_rev, mul_smul]

/-- For a family of chain members whose scalar translates cover the chain, the stabilizer
of the graded chain is the intersection of the stabilizers of the family members. -/
theorem stabilizer_eq_iInf {ι : Type*} (L : ι → fullLattices O K V)
    (hL : ∀ i, L i ∈ C.chain)
    (hcover : ∀ M ∈ C.chain, ∃ (i : ι) (t : Kˣ), M = t • L i) :
    MulAction.stabilizer (V ≃ₗ[K] V) C =
      ⨅ i, MulAction.stabilizer (V ≃ₗ[K] V) (L i) := by
  ext g
  rw [Subgroup.mem_iInf, MulAction.mem_stabilizer_iff]
  constructor
  · intro hg i
    rw [MulAction.mem_stabilizer_iff]
    have hm : g • L i ∈ (g • C).chain := by simpa using hL i
    have he : (g • C).grade (g • L i) = C.grade (L i) := by simp
    rw [hg] at hm he
    exact C.grade_injOn hm (hL i) he
  · intro hg
    have hfix : Set.EqOn (g • ·) id C.chain := by
      intro M hM
      obtain ⟨i, t, rfl⟩ := hcover M hM
      rw [id_eq, ← MulAction.mem_stabilizer_iff, MulAction.stabilizer_smul_eq_right]
      exact hg i
    have hc : (g • C).chain = C.chain := by
      rw [smul_chain, ← Set.image_smul]
      exact hfix.image_eq_self
    apply ext hc
    intro M hM
    rw [hc] at hM
    have hm := hfix hM
    rw [id_eq] at hm
    rw [smul_grade, inv_smul_eq_iff.mpr hm.symm]

end GradedLatticeChain
end TauCeti.GLBuilding
