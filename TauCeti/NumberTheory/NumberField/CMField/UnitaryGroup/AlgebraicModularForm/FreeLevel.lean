/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm
public import TauCeti.GroupTheory.DoubleCoset.Mass
import TauCeti.RepresentationTheory.Coinduced.FreeLevel

/-!
# Dimension of algebraic modular forms at a free unitary level

At an open level with trivial character and trivial rational stabilizers, evaluation gives one
independent copy of the free coefficient module per double coset. The class count equals the
weighted mass, so the change-of-level formula computes the natural-valued rank using any
containing level of finite relative index, whose stabilizers need not be trivial. If there are
infinitely many classes, the natural-valued rank and class count are both zero by convention.

This is the free-level count of `New.finrank_levelSpace_smoothFormRep` and its use in
`New.Data.finrank_principalForms_spaceW` in lsernau/grh-lean (`72fead1`,
`grh/src/Lib/Adelic/AutomorphicForms/HeckeEigenforms.lean` and
`grh/src/New/Spanning/SecondMoment/SpanningTheorem.lean`).
-/

public section

open NumberField Representation

namespace TauCeti.FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {s : ι → ℤˣ} (V : FramedHermitianSpace E s)

variable {k W : Type*} [CommSemiring k] [StrongRankCondition k] [AddCommMonoid W] [Module k W]
  [Module.Free k W]
  (ρ : Representation k (infiniteAdelicUnitaryGroup E s) W)
  {K : Subgroup (finiteAdelicUnitaryGroup E ι)}

/-- At an open level with trivial class stabilizers and trivial character, the natural-valued rank
is the rational double coset count times the natural-valued rank of the free coefficient module.
No finiteness of the class set is assumed; for infinitely many classes both sides are zero. -/
theorem finrank_algebraicModularFormsOfLevel_eq_natCard_mul
    (hK : IsOpen (K : Set (finiteAdelicUnitaryGroup E ι)))
    (hfree : ∀ g, mackeySubgroup g K V.finiteRationalPoints = ⊥) :
    Module.finrank k (V.algebraicModularFormsOfLevel ρ K 1) =
      Nat.card (DoubleCoset.Quotient
        (V.finiteRationalPoints : Set (finiteAdelicUnitaryGroup E ι)) K) * Module.finrank k W := by
  classical
  rw [V.algebraicModularFormsOfLevel_one_of_isOpen ρ hK]
  rw [V.finiteRationalPoints_def] at hfree ⊢
  let Q := DoubleCoset.Quotient
    (V.finiteRationalEmbedding.range : Set (finiteAdelicUnitaryGroup E ι)) K
  let e := weightSpaceCoindEvalEquiv (V.coefficientRep ρ) V.finiteRationalEmbedding (1 : K →* k)
    (fun q : Q ↦ q.out) V.finiteRationalEmbedding_injective DoubleCoset.out_eq'
    (fun q ↦ hfree q.out)
  rw [e.finrank_eq]
  cases finite_or_infinite Q with
  | inl hfin =>
    let : Fintype Q := Fintype.ofFinite Q
    rw [Module.finrank, rank_fun_eq_lift_mul]
    simp only [Cardinal.toNat_mul, Cardinal.toNat_natCast, Cardinal.toNat_lift, Module.finrank,
      Nat.card_eq_fintype_card]
  | inr hinf =>
    rw [Nat.card_eq_zero_of_infinite, zero_mul]
    rcases subsingleton_or_nontrivial W with hW | hW
    · exact Module.finrank_zero_of_subsingleton
    let b := Module.Free.chooseBasis k W
    obtain ⟨i⟩ := b.index_nonempty
    have hi := Pi.linearIndependent_single (fun _ : Q ↦ b) (fun _ ↦ b.linearIndependent)
    -- Use the same basis vector in each coordinate to witness infinite rank.
    have hrank := (hi.comp (fun q : Q ↦ ⟨q, i⟩) (fun _ _ he ↦ congrArg Sigma.fst he)).aleph0_le_rank
    exact Cardinal.toNat_apply_of_aleph0_le hrank

/-- At a free open level `K` with trivial character, compute the natural-valued rank of the
forms using the mass of a containing level `J` of finite relative index, not necessarily free.
The mass is the sum of reciprocal stabilizer orders, with no class finiteness assumed. -/
theorem finrank_algebraicModularFormsOfLevel_eq_relIndex_mul_orbitMass_mul
    {J : Subgroup (finiteAdelicUnitaryGroup E ι)} (hKJ : K ≤ J) [K.IsFiniteRelIndex J]
    (hK : IsOpen (K : Set (finiteAdelicUnitaryGroup E ι)))
    (hfree : ∀ g, mackeySubgroup g K V.finiteRationalPoints = ⊥) :
    (Module.finrank k (V.algebraicModularFormsOfLevel ρ K 1) : ℚ) =
      K.relIndex J * orbitMass J (finiteAdelicUnitaryGroup E ι ⧸ V.finiteRationalPoints) *
        Module.finrank k W := by
  rw [V.finrank_algebraicModularFormsOfLevel_eq_natCard_mul ρ hK hfree, Nat.cast_mul,
    ← orbitMass_eq_natCard_of_mackeySubgroup_eq_bot hfree, orbitMass_eq_relIndex_mul_of_le hKJ]

end TauCeti.FramedHermitianSpace
