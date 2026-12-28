/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.BoundedProduct.NoLifting
public import TauCeti.Analysis.CStarAlgebra.CompletelyPositiveMap.Lifting.Nuclear
public import TauCeti.Analysis.CStarAlgebra.CompletelyPositiveMap.Nuclear.Commutative
public import TauCeti.Analysis.CStarAlgebra.CompletelyPositiveMap.Nuclear.FiniteDimensional
public import TauCeti.Analysis.CStarAlgebra.Quotient
public import Mathlib.Topology.UnitInterval
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Checks for the Choi–Effros lifting theorem

The theorem is applied to the quotient map `B → B ⧸ J` by a closed ideal, to a nuclear domain in
place of a nuclear map, in particular to a finite-dimensional domain, and to surjections onto
`C[0,1]`, which is separable and nuclear. The quotient map `ℓ^∞ → ℓ^∞/c₀` shows that separability
cannot be dropped.
-/

public section

open scoped CStarAlgebra ComplexOrder ENNReal

namespace TauCeti.LiftingExample

/-- A nuclear contraction from a separable C⋆-algebra into `B ⧸ J` lifts to a completely positive
contraction into `B`. -/
example {A B : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [TopologicalSpace.SeparableSpace A] [NonUnitalCStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] (J : TwoSidedIdeal B) [IsClosed (J : Set B)] [PartialOrder (B ⧸ J)]
    [StarOrderedRing (B ⧸ J)] (φ : A →CP B ⧸ J) (hφ : φ.IsNuclearContraction) :
    ∃ ψ : A →CP B, (∀ a, ‖ψ a‖ ≤ ‖a‖) ∧ ∀ a, TwoSidedIdeal.Quotient.mk J (ψ a) = φ a := by
  simpa using hφ.exists_lift (TwoSidedIdeal.Quotient.mkStarAlgHom J)
    (TwoSidedIdeal.Quotient.mkStarAlgHom_surjective J)

/-- Every completely positive contraction out of a separable nuclear C⋆-algebra lifts. -/
example {A B C : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [TopologicalSpace.SeparableSpace A] [TauCeti.CStarAlgebra.IsNuclear A]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
    (φ : A →CP C) (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖) (q : B →⋆ₙₐ[ℂ] C) (hq : Function.Surjective q) :
    ∃ ψ : A →CP B, (∀ a, ‖ψ a‖ ≤ ‖a‖) ∧ ∀ a, q (ψ a) = φ a :=
  (φ.isNuclearContraction_of_isNuclear_domain hφ).exists_lift q hq

/-- Every completely positive contraction out of a finite-dimensional C⋆-algebra lifts. -/
example {A B C : Type*} [NonUnitalCStarAlgebra A] [FiniteDimensional ℂ A] [PartialOrder A]
    [StarOrderedRing A] [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
    (φ : A →CP C) (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖) (q : B →⋆ₙₐ[ℂ] C) (hq : Function.Surjective q) :
    ∃ ψ : A →CP B, (∀ a, ‖ψ a‖ ≤ ‖a‖) ∧ ∀ a, q (ψ a) = φ a :=
  have := FiniteDimensional.proper_rclike ℂ A
  (φ.isNuclearContraction_of_isNuclear_domain hφ).exists_lift q hq

/-- Every surjection of unital C⋆-algebras onto `C[0,1]` has a unital completely positive right
inverse. -/
example {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (q : B →⋆ₐ[ℂ] C(unitInterval, ℂ)) (hq : Function.Surjective q) :
    ∃ ψ : C(unitInterval, ℂ) →CP B, ψ 1 = 1 ∧ Function.RightInverse ψ q :=
  TauCeti.CStarAlgebra.IsNuclear.exists_unital_rightInverse q hq

/-- Separability cannot be dropped: the identity of `ℓ^∞/c₀` is a nuclear contraction, but it has no
completely positive lifting to `ℓ^∞`. -/
example {_ : PartialOrder (lp (fun _ : ℕ => ℂ) ∞)} {_ : StarOrderedRing (lp (fun _ : ℕ => ℂ) ∞)}
    {_ : PartialOrder (lp.QuotientC0 fun _ : ℕ => ℂ)}
    {_ : StarOrderedRing (lp.QuotientC0 fun _ : ℕ => ℂ)} :
    (CompletelyPositiveMap.id (lp.QuotientC0 fun _ : ℕ => ℂ)).IsNuclearContraction ∧
      ¬ ∃ ψ : lp.QuotientC0 (fun _ : ℕ => ℂ) →CP lp (fun _ : ℕ => ℂ) ∞,
        ∀ x, lp.QuotientC0.mk (fun _ : ℕ => ℂ) (ψ x) = CompletelyPositiveMap.id _ x :=
  ⟨TauCeti.CStarAlgebra.IsNuclear.isNuclearContraction_id, by
    simpa [Function.RightInverse, Function.LeftInverse] using
      lp.QuotientC0.not_exists_completelyPositiveMap_rightInverse_mk⟩

end TauCeti.LiftingExample
