/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.BirchSwinnertonDyer.Quotient
public import TauCeti.AlgebraicGeometry.EllipticCurve.LFunction.Basic

/-!
# The statement of the Birch–Swinnerton-Dyer conjecture over `ℚ`

For an elliptic curve `E` over `ℚ` with `L`-series `L(E, s) = ∑ aₙ n⁻ˢ` (Mathlib's
`WeierstrassCurve.LSeries`, the Dirichlet series of the Euler product `WeierstrassCurve.LFunction`
of the local factors at all primes), the Birch–Swinnerton-Dyer conjecture comes in two strengths.

* The *weak* conjecture: `L(E, s)` has an analytic continuation to a neighbourhood of `s = 1`, and
  its order of vanishing there is the rank of the Mordell–Weil group `E(ℚ)`.
* The *strong* conjecture: the weak conjecture holds, `Sha(E/ℚ)` is finite, and the leading Taylor
  coefficient `L^{(r)}(E, 1) / r!` is the Birch–Swinnerton-Dyer quotient
  `Ω(E) · Reg(E/ℚ) · #Sha(E/ℚ) · ∏_p c_p / #E(ℚ)_tors²` (`WeierstrassCurve.bsdQuotient`).

The series converges absolutely only on a right half-plane not containing `s = 1`, so the values at
`s = 1` are those of an analytic continuation. Both the existence of a continuation and the
finiteness of `Sha(E/ℚ)` are part of what is conjectured: they are asserted, not assumed, so
neither statement can hold vacuously. A continuation is a function analytic on a connected open
set containing `s = 1` which agrees with the actual Dirichlet series on the part of the half-plane
of absolute convergence that the set meets (`LSeries.IsContinuationOn`). The order of vanishing and
the leading coefficient are then required of every such continuation, so the statements do not
depend on a choice of one; each has finite order of vanishing at `s = 1`
(`WeierstrassCurve.analyticOrderAt_ne_top_of_isContinuationOn`). By the modularity theorem
`L(E, s)` extends to an entire function, with which every continuation agrees on its domain
(`LSeries.IsContinuationOn.eqOn_of_subset`), so over `ℚ` the existence clause is a theorem and the
statements are the classical conjectures. Neither modularity nor the conjectures are proved here.

Asserting the continuation and the finiteness of `Sha(E/ℚ)`, and separating the weak from the
strong form in this way, follows an objection David Loeffler raised to an earlier version of this
file, which only assumed them (Lean Zulip, Tau Ceti channel, 30 November 2026).

## Main definitions

* `WeierstrassCurve.WeakBirchSwinnertonDyer E`: the weak Birch–Swinnerton-Dyer conjecture for `E`.
* `WeierstrassCurve.BirchSwinnertonDyer E`: the strong Birch–Swinnerton-Dyer conjecture for `E`.
* `TauCeti.BirchSwinnertonDyerConjecture`: the strong conjecture for every elliptic curve over `ℚ`.

## Main results

* `WeierstrassCurve.WeakBirchSwinnertonDyer.apply_one_ne_zero_iff`: the `L`-function does not
  vanish at `s = 1` exactly when `E(ℚ)` has rank zero.
* `WeierstrassCurve.BirchSwinnertonDyer.iteratedDeriv_finrank_div_factorial`: the leading
  coefficient identity, with the order of vanishing replaced by the rank.
* `WeierstrassCurve.BirchSwinnertonDyer.apply_one_eq_bsdQuotient`: in rank zero, `L(E, 1)` is the
  Birch–Swinnerton-Dyer quotient.

## References

* B. J. Birch and H. P. F. Swinnerton-Dyer, *Notes on elliptic curves. II*, J. Reine Angew. Math.
  218 (1965), 79–108.
* J. Tate, *On the conjectures of Birch and Swinnerton-Dyer and a geometric analog*, Séminaire
  Bourbaki 306 (1966).
* A. Wiles, *The Birch and Swinnerton-Dyer conjecture*, in *The Millennium Prize Problems*, Clay
  Mathematics Institute, 2006.
* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], Appendix C, §16.
* D. Loeffler, discussion on the Lean Zulip (Tau Ceti channel), 30 November 2026: the weak and
  strong formulations used here.
-/

public section

namespace WeierstrassCurve

/-- **The weak Birch–Swinnerton-Dyer conjecture** for an elliptic curve `E` over `ℚ`: the
`L`-series `∑ aₙ n⁻ˢ` of `E` has an analytic continuation to a connected open set containing
`s = 1` (`LSeries.IsContinuationOn`), and the order of vanishing at `s = 1` of every such
continuation is the rank of `E(ℚ)`. The curve is required to be elliptic although the two fields
elaborate without it: for a singular equation the Euler factors of `WeierstrassCurve.LFunction`
depend on a choice of minimal model, so the statement would not be about `E` alone. -/
structure WeakBirchSwinnertonDyer (E : WeierstrassCurve ℚ) [E.IsElliptic] : Prop where
  /-- The `L`-series has an analytic continuation to a connected open set containing `s = 1`. -/
  exists_isContinuationOn : ∃ (F : ℂ → ℂ) (U : Set ℂ),
    LSeries.IsContinuationOn ((↑) ∘ E.LFunction) F U ∧ 1 ∈ U
  /-- The order of vanishing of the `L`-function at `s = 1` is the rank of `E(ℚ)`. -/
  analyticOrderAt_eq_finrank : ∀ ⦃F : ℂ → ℂ⦄ ⦃U : Set ℂ⦄,
    LSeries.IsContinuationOn ((↑) ∘ E.LFunction) F U → 1 ∈ U →
      analyticOrderAt F 1 = Module.finrank ℤ E.toAffine.Point

variable (E : WeierstrassCurve ℚ) [E.IsElliptic]

namespace WeakBirchSwinnertonDyer

variable {E} {F : ℂ → ℂ} {U : Set ℂ}

/-- Under the weak Birch–Swinnerton-Dyer conjecture, the order of vanishing at `s = 1`, as a
natural number, is the rank of `E(ℚ)`. -/
theorem analyticOrderNatAt_eq_finrank (h : E.WeakBirchSwinnertonDyer)
    (hF : LSeries.IsContinuationOn ((↑) ∘ E.LFunction) F U) (h₁ : 1 ∈ U) :
    analyticOrderNatAt F 1 = Module.finrank ℤ E.toAffine.Point := by
  rw [analyticOrderNatAt, h.analyticOrderAt_eq_finrank hF h₁, ENat.toNat_natCast]

/-- Under the weak Birch–Swinnerton-Dyer conjecture, the `L`-function does not vanish at `s = 1`
exactly when `E(ℚ)` has rank zero. -/
theorem apply_one_ne_zero_iff (h : E.WeakBirchSwinnertonDyer)
    (hF : LSeries.IsContinuationOn ((↑) ∘ E.LFunction) F U) (h₁ : 1 ∈ U) :
    F 1 ≠ 0 ↔ Module.finrank ℤ E.toAffine.Point = 0 := by
  rw [← Nat.cast_eq_zero (R := ℕ∞), ← h.analyticOrderAt_eq_finrank hF h₁,
    (hF.analyticOnNhd 1 h₁).analyticOrderAt_eq_zero]

end WeakBirchSwinnertonDyer

/-- **The Birch–Swinnerton-Dyer conjecture** for an elliptic curve `E` over `ℚ`, in its strong
form: the weak conjecture `WeierstrassCurve.WeakBirchSwinnertonDyer E` holds, `Sha(E/ℚ)` is finite,
and for every analytic continuation `F` of the `L`-series of `E` to a connected open set containing
`s = 1` the leading Taylor coefficient `F^{(r)}(1) / r!` at `s = 1`, `r` being the order of
vanishing there, is the Birch–Swinnerton-Dyer quotient `WeierstrassCurve.bsdQuotient E`. -/
structure BirchSwinnertonDyer : Prop extends E.WeakBirchSwinnertonDyer where
  /-- The Shafarevich–Tate group `Sha(E/ℚ)` is finite. -/
  [finite_sha : Finite E.sha]
  /-- The leading Taylor coefficient of the `L`-function at `s = 1` is the
  Birch–Swinnerton-Dyer quotient. -/
  leadingCoeff_eq_bsdQuotient : ∀ ⦃F : ℂ → ℂ⦄ ⦃U : Set ℂ⦄,
    LSeries.IsContinuationOn ((↑) ∘ E.LFunction) F U → 1 ∈ U →
      iteratedDeriv (analyticOrderNatAt F 1) F 1 / (analyticOrderNatAt F 1).factorial =
        E.bsdQuotient

namespace BirchSwinnertonDyer

variable {E} {F : ℂ → ℂ} {U : Set ℂ}

/-- **The leading coefficient identity at the rank**: under the Birch–Swinnerton-Dyer conjecture,
`F^{(r)}(1) / r! = Ω(E) · Reg(E/ℚ) · #Sha(E/ℚ) · ∏_p c_p / #E(ℚ)_tors²` with `r` the rank of
`E(ℚ)`. The instance argument only names the finiteness of `Sha(E/ℚ)` that the right-hand side
needs; it is supplied by `WeierstrassCurve.BirchSwinnertonDyer.finite_sha`. -/
theorem iteratedDeriv_finrank_div_factorial (h : E.BirchSwinnertonDyer) [Finite E.sha]
    (hF : LSeries.IsContinuationOn ((↑) ∘ E.LFunction) F U) (h₁ : 1 ∈ U) :
    iteratedDeriv (Module.finrank ℤ E.toAffine.Point) F 1 /
        (Module.finrank ℤ E.toAffine.Point).factorial = E.bsdQuotient := by
  rw [← h.toWeakBirchSwinnertonDyer.analyticOrderNatAt_eq_finrank hF h₁]
  exact h.leadingCoeff_eq_bsdQuotient hF h₁

/-- **The rank-zero case**: under the Birch–Swinnerton-Dyer conjecture, if `E(ℚ)` has rank zero
then `L(E, 1)` is the Birch–Swinnerton-Dyer quotient. The instance argument only names the
finiteness of `Sha(E/ℚ)` that the right-hand side needs. -/
theorem apply_one_eq_bsdQuotient (h : E.BirchSwinnertonDyer) [Finite E.sha]
    (hF : LSeries.IsContinuationOn ((↑) ∘ E.LFunction) F U) (h₁ : 1 ∈ U)
    (h₀ : Module.finrank ℤ E.toAffine.Point = 0) : F 1 = E.bsdQuotient := by
  simpa [h₀] using h.iteratedDeriv_finrank_div_factorial hF h₁

end BirchSwinnertonDyer

end WeierstrassCurve

namespace TauCeti

/-- **The Birch–Swinnerton-Dyer conjecture over `ℚ`**, in its strong form: every elliptic curve
over `ℚ` satisfies `WeierstrassCurve.BirchSwinnertonDyer`. -/
def BirchSwinnertonDyerConjecture : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], E.BirchSwinnertonDyer

/-- The defining characterization of `TauCeti.BirchSwinnertonDyerConjecture`. This is the
interface to it outside its defining module. -/
theorem birchSwinnertonDyerConjecture_iff :
    BirchSwinnertonDyerConjecture ↔ ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic],
      E.BirchSwinnertonDyer :=
  Iff.rfl

end TauCeti
