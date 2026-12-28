/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.CompletelyPositiveMap.Nuclear
import TauCeti.Analysis.CStarAlgebra.CompletelyPositiveMap.Lifting.Approximation
import TauCeti.Analysis.CStarAlgebra.CompletelyPositiveMap.Lifting.Basic
import TauCeti.Analysis.CStarAlgebra.CompletelyPositiveMap.Lifting.Matrix

/-!
# The Choi–Effros lifting theorem

Let `q : B → C` be a surjective `⋆`-homomorphism of C⋆-algebras, for instance the quotient map
`B → B ⧸ J` by a closed ideal. A nuclear completely positive contraction `φ : A → C` factors
approximately through matrix algebras, from which completely positive contractions lift to `B`. So
`φ` has approximate completely positive contractive liftings on finite sets. If `A` is separable,
these can be corrected to an exact lifting.

In particular, if `C` is separable and nuclear, then `q` has a completely positive contractive
right inverse: extensions with separable nuclear quotient are semisplit.

## Main statements

* `CompletelyPositiveMap.IsNuclearContraction.exists_approx_lift`: approximate liftings on finite
  sets, without separability.
* `CompletelyPositiveMap.IsNuclearContraction.exists_lift`: the **Choi–Effros lifting theorem**.
* `CompletelyPositiveMap.IsNuclearContraction.exists_unital_lift`: the unital version.
* `TauCeti.CStarAlgebra.IsNuclear.exists_approx_rightInverse`: surjections onto nuclear
  C⋆-algebras have approximate completely positive contractive right inverses on finite sets.
* `TauCeti.CStarAlgebra.IsNuclear.exists_rightInverse`: surjections onto separable nuclear
  C⋆-algebras have completely positive contractive right inverses.
* `TauCeti.CStarAlgebra.IsNuclear.exists_unital_rightInverse`: the unital version.

## References

* B. Blackadar, *Operator Algebras: Theory of C⋆-Algebras and von Neumann Algebras*,
  Encyclopaedia of Mathematical Sciences 122, Springer (2006), IV.3.2.3–IV.3.2.5 and IV.3.2.10.
-/

public section

open scoped CStarAlgebra ComplexOrder

namespace CompletelyPositiveMap.IsNuclearContraction

section NonUnital

variable {A B C F : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
  [FunLike F B C] [NonUnitalAlgHomClass F ℂ B C] [StarHomClass F B C]

/-- A nuclear contraction into the image of a surjective `⋆`-homomorphism has approximate
completely positive contractive liftings on finite sets. The domain need not be separable. -/
theorem exists_approx_lift {φ : A →CP C} (hφ : φ.IsNuclearContraction) (q : F)
    (hq : Function.Surjective q) (s : Finset A) {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : A →CP B, (∀ a, ‖ψ a‖ ≤ ‖a‖) ∧ ∀ a ∈ s, ‖q (ψ a) - φ a‖ < ε := by
  obtain ⟨n, α, β, hα, hβ, h⟩ := isNuclearContraction_iff.mp hφ s ε hε
  obtain ⟨β', hβ', hqβ⟩ := β.exists_lift_of_cstarMatrix hβ q hq
  exact ⟨β'.comp α, fun a => by simpa using (hβ' _).trans (hα a),
    fun a ha => by simpa [hqβ] using h a ha⟩

/-- **The Choi–Effros lifting theorem.** A nuclear completely positive contraction `φ : A → C` from
a separable C⋆-algebra lifts through every surjective `⋆`-homomorphism `q : B → C` to a completely
positive contraction `ψ : A → B`. -/
theorem exists_lift [TopologicalSpace.SeparableSpace A] {φ : A →CP C}
    (hφ : φ.IsNuclearContraction) (q : F) (hq : Function.Surjective q) :
    ∃ ψ : A →CP B, (∀ a, ‖ψ a‖ ≤ ‖a‖) ∧ ∀ a, q (ψ a) = φ a :=
  exists_lift_of_forall_finset fun s _ hε => hφ.exists_approx_lift q hq s hε

end NonUnital

/-- **The Choi–Effros lifting theorem, unital form.** A unital nuclear completely positive
contraction from a nonzero separable unital C⋆-algebra lifts through every surjective
`⋆`-homomorphism of unital C⋆-algebras to a unital completely positive map.

The domain must be nonzero: no map from the zero algebra to a nonzero `B` is unital, even
when `C = 0`. -/
theorem exists_unital_lift {A B C F : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [CStarAlgebra C] [PartialOrder C]
    [StarOrderedRing C] [FunLike F B C] [NonUnitalAlgHomClass F ℂ B C] [StarHomClass F B C]
    [Nontrivial A] [TopologicalSpace.SeparableSpace A] {φ : A →CP C}
    (hφ : φ.IsNuclearContraction) (h1 : φ 1 = 1) (q : F) (hq : Function.Surjective q) :
    ∃ ψ : A →CP B, ψ 1 = 1 ∧ ∀ a, q (ψ a) = φ a := by
  obtain ⟨ψ, -, hψ⟩ := hφ.exists_lift q hq
  obtain ⟨ψ', h, hψ'⟩ := CompletelyPositiveMap.exists_unital_lift ψ q ((hψ 1).trans h1)
  exact ⟨ψ', h, fun a => (hψ' a).trans (hψ a)⟩

end CompletelyPositiveMap.IsNuclearContraction

namespace TauCeti.CStarAlgebra.IsNuclear

section NonUnital

variable {B C F : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C] [IsNuclear C]
  [FunLike F B C] [NonUnitalAlgHomClass F ℂ B C] [StarHomClass F B C]

/-- A surjective `⋆`-homomorphism onto a nuclear C⋆-algebra, separable or not, has approximate
completely positive contractive right inverses on finite sets. -/
theorem exists_approx_rightInverse (q : F) (hq : Function.Surjective q) (s : Finset C) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ ψ : C →CP B, (∀ c, ‖ψ c‖ ≤ ‖c‖) ∧ ∀ c ∈ s, ‖q (ψ c) - c‖ < ε := by
  simpa using (isNuclearContraction_id (A := C)).exists_approx_lift q hq s hε

/-- **Extensions with separable nuclear quotient are semisplit.** A surjective `⋆`-homomorphism onto
a separable nuclear C⋆-algebra has a completely positive contractive right inverse. -/
theorem exists_rightInverse [TopologicalSpace.SeparableSpace C] (q : F)
    (hq : Function.Surjective q) :
    ∃ ψ : C →CP B, (∀ c, ‖ψ c‖ ≤ ‖c‖) ∧ Function.RightInverse ψ q := by
  simpa [Function.RightInverse, Function.LeftInverse] using
    (isNuclearContraction_id (A := C)).exists_lift q hq

end NonUnital

/-- A surjective `⋆`-homomorphism of unital C⋆-algebras onto a nonzero separable nuclear C⋆-algebra
has a unital completely positive right inverse. -/
theorem exists_unital_rightInverse {B C F : Type*} [CStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C] [IsNuclear C]
    [FunLike F B C] [NonUnitalAlgHomClass F ℂ B C] [StarHomClass F B C] [Nontrivial C]
    [TopologicalSpace.SeparableSpace C] (q : F) (hq : Function.Surjective q) :
    ∃ ψ : C →CP B, ψ 1 = 1 ∧ Function.RightInverse ψ q := by
  simpa [Function.RightInverse, Function.LeftInverse] using
    (isNuclearContraction_id (A := C)).exists_unital_lift
      (CompletelyPositiveMap.id_apply 1) q hq

end TauCeti.CStarAlgebra.IsNuclear
