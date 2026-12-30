/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Sha.Comparison

/-!
# Examples: the two descriptions of the Tate–Shafarevich group

* `A.sha` is finite exactly when `A.classicalSha` is.
* The comparison covers the infinite places: a class of `A.sha` is trivial in `H¹(K_w, A(K_wˢ))` for
  an infinite place `w`, and conversely triviality there can be tested with the coefficients `A(Kˢ)`.
-/

public section

open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.AbelianVariety
open TauCeti.ContCohomology TauCeti.GlobalNumberFields

universe u

namespace TauCeti.Examples.AbelianVarietyShaComparison

variable {K : Type u} [Field K] [NumberField K] (A : AbelianVariety K)

/-- Finiteness of the two groups is the same statement. -/
example : Finite A.sha ↔ Finite A.classicalSha :=
  A.shaEquivClassicalSha.toEquiv.finite_iff

/-- A class with nonzero restriction to an infinite place is not in `Sha(A/K)`. -/
example (w : NumberField.InfinitePlace K)
    (τ : SeparableClosure K →ₐ[K] SeparableClosure (Place.Completion (.inr w : Place K)))
    {x : H1 (AbsoluteGaloisGroup K) (A.PointCoeff K)} (hx : A.pointRes τ x ≠ 0) :
    A.pointRepH1Equiv x ∉ A.sha :=
  fun h ↦ hx ((pointRes_completion_eq_zero_iff _ τ).2 (mem_sha_iff.1 h _))

end TauCeti.Examples.AbelianVarietyShaComparison
