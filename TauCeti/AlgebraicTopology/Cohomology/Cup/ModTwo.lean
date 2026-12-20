/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
import TauCeti.AlgebraicTopology.Cohomology.Cup.SquareModTwo

/-!
# Mod `2` cup squares of degree-one classes

For a class `w ∈ H¹(X; 𝔽₂)` the cup square `w ⌣ w ∈ H²(X; 𝔽₂)` is the obstruction to lifting `w`
to a class with coefficients in `ℤ/4`: it is the Bockstein image `Sq¹ w` of `w` for the extension
`0 ⟶ ℤ/2 ⟶ ℤ/4 ⟶ ℤ/2 ⟶ 0`. If every class of `H₁(X; ℤ)` has order at most `2`, the reduction
`H¹(X; ℤ/4) ⟶ H¹(X; ℤ/2)` is zero, so on such a space a class `w ∈ H¹(X; 𝔽₂)` with `w ⌣ w = 0`
vanishes (`TopCat.eq_zero_of_singularCup_self_eq_zero`). For real projective space `RPᴺ`, `N ≥ 2`,
where `H₁(RPᴺ; ℤ) = ℤ/2`, this says that the generator of `H¹(RPᴺ; 𝔽₂)` has nonzero square.

This is the forward direction of `TopCat.singularCup_self_eq_zero_iff_of_two_smul_eq_zero`, which
carries out the cochain-level `ℤ/4` lifting argument, with the hypothesis on `H₁(X; ℤ)` stated for
the natural-number action of `2`.

## Main results

* `TopCat.eq_zero_of_singularCup_self_eq_zero`: if every class of `H₁(X; ℤ)` is killed by `2`, a
  class of `H¹(X; 𝔽₂)` with zero square is zero.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.E (the Bockstein homomorphism) and Section 4.L, the identity `Sq¹ = β` and
  `Sq¹ w = w²` for `w` of degree one.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicTopology

namespace TopCat

/-- **A mod `2` class of degree one with zero square vanishes when `H₁(X; ℤ)` is `2`-torsion.**
If every class of `H₁(X; ℤ)` is killed by `2`, then every class `w ∈ H¹(X; 𝔽₂)` with
`w ⌣ w = 0` is zero. For instance, on real projective space `RPᴺ`, `N ≥ 2`, the nonzero class of
`H¹(RPᴺ; 𝔽₂)` has nonzero square. -/
theorem eq_zero_of_singularCup_self_eq_zero (X : TopCat.{0})
    (h2 : ∀ x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj X,
      2 • x = 0)
    {w : X.singularCohomology (𝟙_ (ModuleCat.{0} (ZMod 2))) (ZMod 2) (𝟙_ (ModuleCat (ZMod 2))) 1}
    (hw : X.singularCup (ZMod 2) (λ_ _).inv (λ_ _).hom 1 1 2 rfl w w = 0) : w = 0 :=
  (singularCup_self_eq_zero_iff_of_two_smul_eq_zero X fun c ↦ by
    rw [two_zsmul, ← two_nsmul]; exact h2 c).1 hw

end TopCat
