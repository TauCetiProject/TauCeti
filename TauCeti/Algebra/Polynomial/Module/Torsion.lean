/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.PID
public import Mathlib.RingTheory.EuclideanDomain
public import TauCeti.RingTheory.Polynomial.Monic.Irreducible
import TauCeti.Algebra.DirectSum.FiniteSupport

/-!
# Torsion modules over the polynomial ring of a field

Let `K` be a field. A finitely generated torsion module over `K[X]` is a finite product of
modules `K[X] ⧸ (p ^ e)` with `p` monic irreducible and `e` positive
(`Module.exists_linearEquiv_pi_monicIrreducible`). This is Mathlib's structure theorem
`Module.equiv_directSum_of_isTorsion` with the generators normalised to be monic, so that they are
determined by the ideals they generate, and with the trivial factors removed.

The multiplicities in such a decomposition are read off from the dimensions of torsion submodules.
The `b`-torsion of `K[X] ⧸ (a)` has dimension `natDegree (gcd a b)`
(`Polynomial.finrank_torsionBy_quotient_span_singleton`). For monic irreducible `p` and `f`, the
`f ^ i`-torsion of `K[X] ⧸ (p ^ e)` therefore has dimension `natDegree f * min i e` when `p = f`,
and is zero otherwise (`Polynomial.finrank_torsionBy_quotient_span_pow`).

For an endomorphism `g` of `V`, the kernel of `q(g)` corresponds to the `q`-torsion of the
`K[X]`-module `Module.AEval' g` (`Module.End.finrank_ker_aeval_eq_finrank_torsionBy`, in
`TauCeti.Algebra.Polynomial.Module.AEval`), so these formulas compute the dimensions of the kernels
of polynomials in `g`.

## References

* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Chapter IV, §2.
-/

public section

open Module Polynomial TauCeti.Polynomial

variable {K : Type*} [Field K]

namespace Polynomial

/-- The `b`-torsion of `K[X] ⧸ (a)`, for `a ≠ 0`, has dimension the degree of `gcd a b`. -/
theorem finrank_torsionBy_quotient_span_singleton [DecidableEq K] {a : K[X]} (ha : a ≠ 0)
    (b : K[X]) :
    finrank K (Submodule.torsionBy K[X] (K[X] ⧸ Ideal.span {a}) b) =
      (EuclideanDomain.gcd a b).natDegree := by
  let M := K[X] ⧸ Ideal.span {a}
  have : FiniteDimensional K M := by
    have := (monic_normalize ha).finite_quotient
    rwa [Ideal.span_singleton_eq_span_singleton.2 (normalize_associated a)] at this
  -- The torsion is the kernel of multiplication by `b`, whose cokernel is `K[X] ⧸ (a, b)`.
  let T : End K M := Algebra.lsmul K K M b
  let J := (Ideal.span {b}).map (Ideal.Quotient.mk (Ideal.span {a}))
  have hrange : LinearMap.range T = J.restrictScalars K := by
    ext x
    simp only [J, T, Ideal.map_span, Set.image_singleton, Submodule.restrictScalars_mem,
      Ideal.mem_span_singleton', LinearMap.mem_range]
    refine exists_congr fun y ↦ ?_
    rw [Algebra.lsmul_coe, mul_comm]
    -- Scalar multiplication by `b` on the quotient ring is multiplication by the class of `b`.
    exact Iff.rfl
  have hquot : finrank K (M ⧸ J.restrictScalars K) = (EuclideanDomain.gcd a b).natDegree := by
    rw [(Submodule.Quotient.restrictScalarsEquiv K J).finrank_eq,
      (DoubleQuot.quotQuotEquivQuotSupₐ K (Ideal.span {a})
        (Ideal.span {b})).toLinearEquiv.finrank_eq,
      ← Ideal.span_union, Set.singleton_union, ← EuclideanDomain.span_gcd,
      finrank_quotient_span_eq_natDegree]
  rw [← hrange] at hquot
  have h₁ := T.finrank_range_add_finrank_ker
  have h₂ := (LinearMap.range T).finrank_quotient_add_finrank
  have h₃ : finrank K (LinearMap.ker T) = finrank K (M ⧸ LinearMap.range T) := by omega
  -- The kernel of `T` and the `b`-torsion have the same elements by definition.
  exact h₃.trans hquot

/-- For monic irreducible `p` and `f`, the `f ^ i`-torsion of `K[X] ⧸ (p ^ e)` has dimension
`natDegree f * min i e` if `p = f`, and is zero otherwise. -/
theorem finrank_torsionBy_quotient_span_pow (p f : MonicIrreducible K) [Decidable (p = f)]
    (e i : ℕ) :
    finrank K (Submodule.torsionBy K[X] (K[X] ⧸ Ideal.span {p.val ^ e}) (f.val ^ i)) =
      if p = f then f.val.natDegree * min i e else 0 := by
  classical
  rw [finrank_torsionBy_quotient_span_singleton (pow_ne_zero e p.property.1.ne_zero)]
  split_ifs with h
  · subst h
    have hgcd : Associated (EuclideanDomain.gcd (p.val ^ e) (p.val ^ i)) (p.val ^ min i e) := by
      refine associated_of_dvd_dvd ?_ (EuclideanDomain.dvd_gcd
        (pow_dvd_pow _ (min_le_right i e)) (pow_dvd_pow _ (min_le_left i e)))
      rcases min_choice i e with h | h <;> rw [h]
      exacts [EuclideanDomain.gcd_dvd_right _ _, EuclideanDomain.gcd_dvd_left _ _]
    rw [natDegree_eq_of_degree_eq (degree_eq_degree_of_associated hgcd), natDegree_pow, mul_comm]
  · exact natDegree_eq_zero_of_isUnit
      (EuclideanDomain.gcd_isUnit_iff.2 (isCoprime_of_monicIrreducible_ne h).pow)

end Polynomial

/-- **Elementary divisors over `K[X]`.** A finitely generated torsion module over `K[X]` is a
finite product of modules `K[X] ⧸ (p ^ e)` with `p` monic irreducible and `e` positive. -/
theorem Module.exists_linearEquiv_pi_monicIrreducible {M : Type*} [AddCommGroup M]
    [Module K[X] M] [Module.Finite K[X] M] (hM : IsTorsion K[X] M) :
    ∃ (n : ℕ) (p : Fin n → MonicIrreducible K) (e : Fin n → ℕ), (∀ j, 0 < e j) ∧
      Nonempty (M ≃ₗ[K[X]] ∀ j, K[X] ⧸ Ideal.span {(p j).val ^ e j}) := by
  classical
  obtain ⟨ι, _, p, hp, e, ⟨φ⟩⟩ := equiv_directSum_of_isTorsion hM
  let q (j : ι) : MonicIrreducible K :=
    ⟨normalize (p j), monic_normalize (hp j).ne_zero, (associated_normalize _).irreducible (hp j)⟩
  have hq (j : ι) : Ideal.span {p j ^ e j} = Ideal.span {(q j).val ^ e j} :=
    Ideal.span_singleton_eq_span_singleton.2 (associated_normalize _).pow_pow
  -- The summands with exponent `0` are trivial.
  have h0 (j : ι) (hj : ¬0 < e j) : Subsingleton (K[X] ⧸ Ideal.span {p j ^ e j}) := by
    simp [Nat.eq_zero_of_not_pos hj]
  let σ := Fintype.equivFin {j // 0 < e j}
  exact ⟨_, fun j ↦ q (σ.symm j), fun j ↦ e (σ.symm j), fun j ↦ (σ.symm j).property,
    ⟨φ ≪≫ₗ TauCeti.DirectSum.restrictSubtypeLinearEquiv _ (0 < e ·) h0 ≪≫ₗ
      DirectSum.lequivCongrLeft K[X] σ ≪≫ₗ DirectSum.linearEquivFunOnFintype K[X] _ _ ≪≫ₗ
      LinearEquiv.piCongrRight fun j ↦ Submodule.quotEquivOfEq _ _ (hq (σ.symm j))⟩⟩
