/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm
public import TauCeti.GroupTheory.DoubleCoset.Mass
import TauCeti.RepresentationTheory.Coinduced.FreeLevel
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Dimension of algebraic modular forms at a free unitary level

Evaluation gives one independent copy of the coefficient space per double coset when the
level has trivial rational stabilizers. At such a level the number of classes equals the
weighted mass. The change-of-level mass formula therefore computes the dimension using
any containing level of finite relative index, whose stabilizers need not be trivial.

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

variable {k W : Type*} [Field k] [AddCommGroup W] [Module k W]
  (ρ : Representation k (infiniteAdelicUnitaryGroup E s) W)
  {K : Subgroup (finiteAdelicUnitaryGroup E ι)}

/-- At an open level with trivial class stabilizers and trivial level character, the dimension
is the number of rational double cosets times the coefficient dimension. -/
theorem finrank_algebraicModularFormsOfLevel_eq_natCard_mul
    (hK : IsOpen (K : Set (finiteAdelicUnitaryGroup E ι)))
    (hfree : ∀ g, mackeySubgroup g K V.finiteRationalPoints = ⊥)
    [Finite (DoubleCoset.Quotient
      (V.finiteRationalPoints : Set (finiteAdelicUnitaryGroup E ι)) K)] :
    Module.finrank k (V.algebraicModularFormsOfLevel ρ K 1) =
      Nat.card (DoubleCoset.Quotient
        (V.finiteRationalPoints : Set (finiteAdelicUnitaryGroup E ι)) K) * Module.finrank k W := by
  classical
  rw [V.algebraicModularFormsOfLevel_one_of_isOpen ρ hK]
  let Q := DoubleCoset.Quotient
    (V.finiteRationalEmbedding.range : Set (finiteAdelicUnitaryGroup E ι)) K
  have : Finite Q := by
    simpa only [Q, ← V.finiteRationalPoints_def] using
      (inferInstance : Finite
        (DoubleCoset.Quotient (V.finiteRationalPoints : Set (finiteAdelicUnitaryGroup E ι)) K))
  let : Fintype Q := Fintype.ofFinite Q
  rw [V.finiteRationalPoints_def] at hfree ⊢
  let e := weightSpaceCoindEvalEquiv (V.coefficientRep ρ) V.finiteRationalEmbedding (1 : K →* k)
    (fun q : Q ↦ q.out) V.finiteRationalEmbedding_injective DoubleCoset.out_eq'
    (fun q ↦ hfree q.out)
  rw [e.finrank_eq, Module.finrank, rank_fun_eq_lift_mul]
  simp only [Cardinal.toNat_mul, Cardinal.toNat_natCast, Cardinal.toNat_lift, Module.finrank,
    Nat.card_eq_fintype_card]

/-- At a free open level `K`, count the algebraic modular forms using the mass of a containing
level `J`, not necessarily free. The mass is the sum of reciprocal stabilizer orders. -/
theorem finrank_algebraicModularFormsOfLevel_eq_relIndex_mul_orbitMass_mul
    {J : Subgroup (finiteAdelicUnitaryGroup E ι)} (hKJ : K ≤ J) [K.IsFiniteRelIndex J]
    (hK : IsOpen (K : Set (finiteAdelicUnitaryGroup E ι)))
    (hfree : ∀ g, mackeySubgroup g K V.finiteRationalPoints = ⊥)
    [Finite (DoubleCoset.Quotient
      (V.finiteRationalPoints : Set (finiteAdelicUnitaryGroup E ι)) K)] :
    (Module.finrank k (V.algebraicModularFormsOfLevel ρ K 1) : ℚ) =
      K.relIndex J * orbitMass J (finiteAdelicUnitaryGroup E ι ⧸ V.finiteRationalPoints) *
        Module.finrank k W := by
  rw [V.finrank_algebraicModularFormsOfLevel_eq_natCard_mul ρ hK hfree, Nat.cast_mul,
    ← orbitMass_eq_natCard_of_mackeySubgroup_eq_bot hfree, orbitMass_eq_relIndex_mul_of_le hKJ]

end TauCeti.FramedHermitianSpace
