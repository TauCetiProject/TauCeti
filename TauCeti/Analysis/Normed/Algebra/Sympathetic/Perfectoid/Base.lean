/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Algebra.Sympathetic.Perfectoid.Basic
public import TauCeti.Analysis.Normed.Algebra.Sympathetic.VectorSpace

/-!
# Reduction to a perfectoid base field

Let `C` be a normed extension of `ℚ_p`. If there is no sympathetic algebra over `C`, then every
sympathetic Vector Space over `C` is zero. If there is one, then `C` is complete and perfectoid
(`TauCeti.SympatheticAlgebra.isPerfectoidTateRing_base`). Results on sympathetic Vector Spaces over
`C` can therefore be proved for complete perfectoid `C` and stated for all `C`.

## Main results

* `TauCeti.SympatheticVectorSpace.prop_of_perfectoid`: a property of Vector Spaces which contains
  zero and is closed under isomorphisms may be proved under the assumption that `C` is complete and
  perfectoid.
-/

public section

universe u v

open CategoryTheory TauCeti.Huber TauCeti.Perfectoid

namespace TauCeti.SympatheticVectorSpace

variable {p : ℕ} [Fact p.Prime] {C : Type u} [NormedField C] [NormedAlgebra ℚ_[p] C]

/-- Let `P` be a property of Vector Spaces over `C` which contains zero and is closed under
isomorphisms. To show that a Vector Space over `C` satisfies `P`, one may assume that there is a
sympathetic algebra over `C`, and hence that `C` is complete and perfectoid. -/
theorem prop_of_perfectoid {P : ObjectProperty (SympatheticVectorSpace.{u, v} p C)}
    [P.ContainsZero] [P.IsClosedUnderIsomorphisms] {W : SympatheticVectorSpace.{u, v} p C}
    (h : ∀ (_ : SympatheticAlgebra.{u, v} p C) [CharZero C] [CompleteSpace C] [IsTateRing C]
      [IsPerfectoidTateRing p C], P W) : P W := by
  rcases isEmpty_or_nonempty (SympatheticAlgebra.{u, v} p C) with _ | ⟨⟨Λ⟩⟩
  · exact P.prop_of_isZero (Functor.isZero _ isEmptyElim)
  obtain ⟨_, _, _⟩ := Λ.isPerfectoidTateRing_base
  have : CharZero C := charZero_of_injective_algebraMap (algebraMap ℚ_[p] C).injective
  exact h Λ

end TauCeti.SympatheticVectorSpace
