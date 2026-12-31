/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Frobenius.FiniteField
public import TauCeti.GroupTheory.FixedSubgroup.InnerTwist

/-!
# Twisted stabilizers of the Frobenius are finite

Let `K` be a finite field with `q` elements, `H` a Hopf algebra of finite type over `K`, the
coordinate ring of an affine group scheme `G₀` of finite type over `𝔽_q`, and `A` a domain
algebraic over `K`, for instance an algebraic closure of `K`. Write `F` for the `q ^ n`-Frobenius
`TauCeti.FiniteField.frobeniusPoints K n` on the group `G₀(A)` of `A`-valued points, with `n ≠ 0`.

The group `G₀(A)` acts on itself by `F`-twisted conjugation, `g • x = g * x * (F g)⁻¹`. This
file proves that the stabilizer of every point `x` is finite, equivalently that the inner twist
`g ↦ x * F g * x⁻¹` of `F` has finitely many fixed points, and that the orbit map
`g ↦ g⁻¹ * x * F g` has finite fibres. The reason is that `x` is fixed by a positive power of
`F`, because its finitely many coordinates are algebraic over `K`, and that each positive power
of `F` has finitely many fixed points.

This is the input to the step of the orbit proof of Lang's theorem which shows that every orbit
of twisted conjugation has the dimension of the group; the orbit map of `x = 1` is the Lang map
`g ↦ g⁻¹ * F g`. No smoothness or connectedness of `G₀` is needed for it.

## Main results

* `TauCeti.FiniteField.finite_fixedSubgroup_conj_comp_frobeniusPoints`: the inner twist
  `g ↦ x * F g * x⁻¹` of the Frobenius has finitely many fixed points.
* `TauCeti.FiniteField.finite_stabilizer_twistedConjAction_frobeniusPoints`: the stabilizer of
  `x` under `F`-twisted conjugation is finite.
* `TauCeti.FiniteField.finite_preimage_twistedConjugate_frobeniusPoints`: the orbit map
  `g ↦ g⁻¹ * x * F g` has finite fibres.
* `TauCeti.FiniteField.finite_setOf_inv_mul_frobeniusPoints_eq`: the Lang map `g ↦ g⁻¹ * F g` has
  finite fibres on the points over any domain, algebraic over `K` or not.

## References

* J. S. Milne, *Algebraic Groups*, Theorem 17.96.
* R. Steinberg, *Endomorphisms of Linear Algebraic Groups*, Memoirs AMS 80 (1968).
-/

public section

namespace TauCeti.FiniteField

variable {K : Type*} [Field K] [Fintype K]
variable {H : Type*} [Semiring H] [_root_.HopfAlgebra K H] [Algebra.FiniteType K H]
variable {A : Type*} [CommRing A] [IsDomain A] [Algebra K A] [Algebra.IsAlgebraic K A]

/-- **The inner twists of the Frobenius have finitely many fixed points.** For a Hopf algebra
`H` of finite type over a finite field `K`, a domain `A` algebraic over `K` and a point
`x : H →ₐ[K] A`, only finitely many points `g` satisfy `x * F g * x⁻¹ = g`, where `F` is the
`q ^ n`-Frobenius with `n ≠ 0`. -/
theorem finite_fixedSubgroup_conj_comp_frobeniusPoints {n : ℕ} (hn : n ≠ 0)
    (x : WithConv (H →ₐ[K] A)) :
    Finite (fixedSubgroup
      ((MulAut.conj x : WithConv (H →ₐ[K] A) →* _).comp (frobeniusPoints K n))) := by
  let F : Monoid.End (WithConv (H →ₐ[K] A)) := frobeniusPoints K n
  -- The powers of the `q ^ n`-Frobenius are the `q ^ (n * k)`-Frobenius maps.
  have hpow (k : ℕ) : F ^ k = frobeniusPoints K (n * k) :=
    DFunLike.coe_injective ((Monoid.End.coe_pow _ F k).trans (coe_frobeniusPoints_iterate K n k))
  obtain ⟨m, hm, hx⟩ := exists_frobeniusPoints_eq_self x
  refine F.finite_fixedSubgroup_conj_comp (fun k hk ↦ ?_) hm (x := x) ?_
  · rw [hpow]
    exact finite_fixedSubgroup_frobeniusPoints (mul_ne_zero hn hk)
  · -- A point fixed by the `q ^ m`-Frobenius is fixed by its `n`-th iterate.
    rw [hpow, mul_comm]
    exact (congrFun (coe_frobeniusPoints_iterate K m n) x).symm.trans
      (Function.iterate_fixed hx n)

/-- **Twisted stabilizers of the Frobenius are finite.** For a Hopf algebra `H` of finite type
over a finite field `K` and a domain `A` algebraic over `K`, the stabilizer of every point
`x : H →ₐ[K] A` under twisted conjugation `g • x = g * x * (F g)⁻¹` by the `q ^ n`-Frobenius `F`,
`n ≠ 0`, is finite. -/
theorem finite_stabilizer_twistedConjAction_frobeniusPoints {n : ℕ} (hn : n ≠ 0)
    (x : WithConv (H →ₐ[K] A)) :
    Finite (@MulAction.stabilizer _ _ _ (frobeniusPoints K n).twistedConjAction x) := by
  rw [MonoidHom.stabilizer_twistedConjAction]
  exact finite_fixedSubgroup_conj_comp_frobeniusPoints hn x

/-- **The orbit maps of twisted conjugation by the Frobenius have finite fibres.** For a Hopf
algebra `H` of finite type over a finite field `K`, a domain `A` algebraic over `K` and points
`x z : H →ₐ[K] A`, only finitely many points `g` satisfy `g⁻¹ * x * F g = z`, where `F` is the
`q ^ n`-Frobenius with `n ≠ 0`. For `x = 1` this is the Lang map `g ↦ g⁻¹ * F g`. -/
theorem finite_preimage_twistedConjugate_frobeniusPoints {n : ℕ} (hn : n ≠ 0)
    (x z : WithConv (H →ₐ[K] A)) :
    ((frobeniusPoints K n).twistedConjugate x ⁻¹' {z}).Finite :=
  have := finite_fixedSubgroup_conj_comp_frobeniusPoints hn x
  (frobeniusPoints K n).finite_preimage_twistedConjugate x z

omit [Algebra.IsAlgebraic K A] in
/-- **The Lang map has finite fibres.** For a Hopf algebra `H` of finite type over a finite field
`K`, a domain `A` over `K`, which need not be algebraic, and a point `z : H →ₐ[K] A`, only finitely
many points `g` satisfy `g⁻¹ * F g = z`, where `F` is the `q ^ n`-Frobenius with `n ≠ 0`. -/
theorem finite_setOf_inv_mul_frobeniusPoints_eq {n : ℕ} (hn : n ≠ 0) (z : WithConv (H →ₐ[K] A)) :
    {g : WithConv (H →ₐ[K] A) | g⁻¹ * frobeniusPoints K n g = z}.Finite := by
  have : Finite (fixedSubgroup ((MulAut.conj (1 : WithConv (H →ₐ[K] A)) :
      WithConv (H →ₐ[K] A) →* _).comp (frobeniusPoints K n))) := by
    simpa using finite_fixedSubgroup_frobeniusPoints (K := K) (H := H) (A := A) hn
  simpa [Set.preimage] using (frobeniusPoints K n).finite_preimage_twistedConjugate 1 z

end TauCeti.FiniteField
