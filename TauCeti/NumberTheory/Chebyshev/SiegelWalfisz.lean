/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Chebyshev.ResidueClass

/-!
# The Siegel–Walfisz proposition

`TauCeti.SiegelWalfiszBound` states the uniform bound for the Chebyshev function in reduced
residue classes, with logarithmically growing moduli. The constant depends only on the two
exponents, not on the modulus or the residue class. This quantifier order is needed in
applications to major arcs. The classical proof uses Siegel's theorem and does not compute
the constant; consumers take the proposition as a hypothesis.

## References

* H. Davenport, *Multiplicative Number Theory*, 3rd ed., GTM 74, Springer, 2000, Chapter 22.
-/

public section

noncomputable section

open Chebyshev
open scoped Real

namespace TauCeti

/-- The Siegel–Walfisz theorem with a logarithmic saving, as a proposition: for all `A, B > 0`
there is `C` such that `|ψ(x; q, a) - x / φ(q)| ≤ C x / (log x)^A` for all real `x ≥ 2`, all
`1 ≤ q ≤ (log x)^B` and all units `a` of `ZMod q`. The constant depends only on `A` and `B`. -/
def SiegelWalfiszBound : Prop :=
  ∀ A B : ℝ, 0 < A → 0 < B → ∃ C : ℝ, ∀ (x : ℝ) (q : ℕ) (a : ZMod q),
    2 ≤ x → 1 ≤ q → (q : ℝ) ≤ Real.log x ^ B → IsUnit a →
      |psiAP q a x - x / q.totient| ≤ C * x / Real.log x ^ A

/-- The uniform residue-class bound characterizing `SiegelWalfiszBound`. -/
theorem siegelWalfiszBound_def :
    SiegelWalfiszBound ↔
      ∀ A B : ℝ, 0 < A → 0 < B → ∃ C : ℝ, ∀ (x : ℝ) (q : ℕ) (a : ZMod q),
        2 ≤ x → 1 ≤ q → (q : ℝ) ≤ Real.log x ^ B → IsUnit a →
          |psiAP q a x - x / q.totient| ≤ C * x / Real.log x ^ A := (Iff.rfl)

end TauCeti
