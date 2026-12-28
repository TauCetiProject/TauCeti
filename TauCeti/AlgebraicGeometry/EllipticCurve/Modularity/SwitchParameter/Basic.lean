/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.QuadraticTwist.MarkedPoint
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic
import TauCeti.Algebra.Group.NodupMultiples

/-!
# The parameters of the elliptic prime switch

Let `E` be a Weierstrass curve over a field `K` of characteristic other than `2` and `n` a natural
number. For `t ∈ K` with `Ψ₂Sq(t) ≠ 0` let `B_t = E.quadraticTwistAt t` be the quadratic twist of
`E` on which the abscissa `t` is rational, with its marked point `R_t`
(`E.quadraticTwistAtPoint`), and put `S_t = n R_t`. For `E : y² = h(x)` this is the twist
`h(t) y² = h(x)` with `R_t = (t, 1)`.

The *switch parameters* are the `t` with `Ψ₂Sq(t) ≠ 0` at which the five points
`O, R_t, -R_t, S_t, -S_t` of `B_t` are pairwise distinct (`WeierstrassCurve.switchParameterSet`).
These are the `K`-points of the open subset of the affine line over which the cyclic covers
`Y^m = f_t` of `B_t`, with `f_t` the function of divisor `(S_t) - (-S_t) - n(R_t) + n(-R_t)`, are
built. The distinctness conditions say exactly that `R_t` is killed by none of `2n`, `n - 1` and
`n + 1` (`mem_switchParameterSet_iff_nsmul_ne_zero`). The conditions
do not change under field extension (`algebraMap_mem_switchParameterSet_iff`), so for `F ⊇ K` the
switch parameters of `E⁄F` lying in `K` are those of `E`.

For `E` elliptic and `n ≥ 2` all but finitely many `t` are switch parameters. This is proved in
`TauCeti.AlgebraicGeometry.EllipticCurve.Modularity.SwitchParameter.Open`, where the switch
parameters are described as the nonzeros of a polynomial.

## Main definitions and results

* `WeierstrassCurve.switchParameterSet`: the switch parameters of `E` and `n`.
* `WeierstrassCurve.mem_switchParameterSet_iff_nsmul_ne_zero`: membership through the torsion of
  `R_t`.
* `WeierstrassCurve.algebraMap_mem_switchParameterSet_iff`: stability under field extension.

## References

* OpenAI, *Modularity of elliptic curves over imaginary quadratic fields*, 4 October 2026, §3,
  before Lemma 3.1, p. 5.
* B. V. Le Hung, *A geometric prime switch for elliptic curves over totally real and CM fields*,
  7 October 2026, §3.2, p. 6.
-/

public section

open Polynomial

namespace WeierstrassCurve

variable {K : Type*} [Field K] [DecidableEq K] [NeZero (2 : K)] (E : WeierstrassCurve K) (n : ℕ)

/-- **The switch parameters** of `E` and `n`: the `t ∈ K` with `Ψ₂Sq(t) ≠ 0` such that the five
points `O, R_t, -R_t, n R_t, -(n R_t)` of the twist `E.quadraticTwistAt t` are pairwise distinct,
where `R_t` is its marked point `E.quadraticTwistAtPoint`. For `E : y² = h(x)` the twist is
`h(t) y² = h(x)` and `R_t = (t, 1)`. -/
def switchParameterSet : Set K :=
  {t | ∃ ht : E.Ψ₂Sq.eval t ≠ 0,
    [0, E.quadraticTwistAtPoint ht, -E.quadraticTwistAtPoint ht, n • E.quadraticTwistAtPoint ht,
      -(n • E.quadraticTwistAtPoint ht)].Nodup}

variable {E n}

/-- Unfolding `switchParameterSet`. -/
theorem mem_switchParameterSet_iff {t : K} :
    t ∈ E.switchParameterSet n ↔ ∃ ht : E.Ψ₂Sq.eval t ≠ 0,
      [0, E.quadraticTwistAtPoint ht, -E.quadraticTwistAtPoint ht, n • E.quadraticTwistAtPoint ht,
        -(n • E.quadraticTwistAtPoint ht)].Nodup :=
  Iff.rfl

/-- **Membership through torsion**: `t` is a switch parameter exactly when `Ψ₂Sq(t) ≠ 0` and the
marked point `R_t` of the twist is killed by none of `2n`, `n - 1` and `n + 1`. -/
theorem mem_switchParameterSet_iff_nsmul_ne_zero {t : K} :
    t ∈ E.switchParameterSet n ↔ ∃ ht : E.Ψ₂Sq.eval t ≠ 0,
      (2 * n) • E.quadraticTwistAtPoint ht ≠ 0 ∧ (n - 1) • E.quadraticTwistAtPoint ht ≠ 0 ∧
        (n + 1) • E.quadraticTwistAtPoint ht ≠ 0 := by
  rw [mem_switchParameterSet_iff]
  exact exists_congr fun _ ↦ TauCeti.nodup_zero_self_neg_nsmul_neg_nsmul_iff n

section BaseChange

variable {F : Type*} [Field F] [DecidableEq F] [Algebra K F]

/-- **Switch parameters are stable under field extension**: for a field `F` over `K`, the image of
`t` is a switch parameter of `E⁄F` exactly when `t` is one of `E`. -/
theorem algebraMap_mem_switchParameterSet_iff [NeZero (2 : F)] {t : K} :
    algebraMap K F t ∈ (E.baseChange F).switchParameterSet n ↔ t ∈ E.switchParameterSet n := by
  have hψ : (E.baseChange F).Ψ₂Sq.eval (algebraMap K F t) ≠ 0 ↔ E.Ψ₂Sq.eval t ≠ 0 := by
    rw [eval_baseChange_Ψ₂Sq, ne_eq, map_eq_zero]
  have hR (ht : E.Ψ₂Sq.eval t ≠ 0) (ht' : (E.baseChange F).Ψ₂Sq.eval (algebraMap K F t) ≠ 0)
      (m : ℕ) :
      m • (E.baseChange F).quadraticTwistAtPoint ht' ≠ 0 ↔ m • E.quadraticTwistAtPoint ht ≠ 0 := by
    rw [← quadraticTwistAtBaseChangeHom_quadraticTwistAtPoint ht ht', ← map_nsmul,
      map_ne_zero_iff _ quadraticTwistAtBaseChangeHom_injective]
  simp only [mem_switchParameterSet_iff_nsmul_ne_zero]
  exact ⟨fun ⟨ht', h⟩ ↦ ⟨hψ.mp ht', by simpa only [hR (hψ.mp ht') ht'] using h⟩,
    fun ⟨ht, h⟩ ↦ ⟨hψ.mpr ht, by simpa only [hR ht (hψ.mpr ht)] using h⟩⟩

end BaseChange

end WeierstrassCurve
