/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.PID
public import Mathlib.Algebra.Polynomial.Module.AEval
public import TauCeti.RingTheory.Polynomial.Monic.Irreducible
import Mathlib.Algebra.Polynomial.Module.FiniteDimensional
import TauCeti.Algebra.DirectSum.FiniteSupport
import TauCeti.Algebra.Module.Torsion.Basic
import TauCeti.Algebra.Polynomial.Module.AEval
import TauCeti.LinearAlgebra.Dimension.Submodule
import TauCeti.LinearAlgebra.Pi

/-!
# Torsion modules over the polynomial ring of a field

Let `K` be a field. A finitely generated torsion module over `K[X]` is a finite product of
modules `K[X] ⧸ (p ^ e)` with `p` monic irreducible and `e` positive
(`Module.exists_linearEquiv_pi_monicIrreducible`). This is Mathlib's structure theorem
`Module.equiv_directSum_of_isTorsion` with the generators normalised to be monic, so that they are
determined by the ideals they generate, and with the trivial factors removed.

The multiplicities in such a decomposition are read off from the dimensions of torsion submodules.
For `a ≠ 0`, the `b`-torsion of `K[X] ⧸ (a)` has dimension `natDegree (gcd a b)`
(`Polynomial.finrank_torsionBy_quotient_span_singleton`). For monic irreducible `p` and `f`, the
`f ^ i`-torsion of `K[X] ⧸ (p ^ e)` therefore has dimension `natDegree f * min i e` when `p = f`,
and is zero otherwise (`Polynomial.finrank_torsionBy_quotient_span_pow`).

For an endomorphism `g` of a finite-dimensional space `V`, the kernel of `q(g)` has the dimension of
the `q`-torsion of the `K[X]`-module `Module.AEval' g`
(`Module.End.finrank_ker_aeval_eq_finrank_torsionBy`, in
`TauCeti.Algebra.Polynomial.Module.AEval`), so these formulas compute the dimensions of the kernels
of polynomials in `g`. The module `Module.AEval' g` is a finite product of modules `K[X] ⧸ (p ^ e)`
with `p` monic irreducible and `e` positive (`Module.End.exists_linearEquiv_pi_monicIrreducible`),
and any finite decomposition of this kind gives the dimension of the kernel of `f(g) ^ i`, for `f`
monic irreducible (`Module.End.finrank_ker_aeval_pow_of_linearEquiv`).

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
  have : FiniteDimensional K (K[X] ⧸ Ideal.span {a}) := by
    have := (monic_normalize ha).finite_quotient
    rwa [Ideal.span_singleton_eq_span_singleton.2 (normalize_associated a)] at this
  -- The torsion is the kernel of multiplication by `b`, whose cokernel is `K[X] ⧸ (a, b)`.
  let T : End K (K[X] ⧸ Ideal.span {a}) := Algebra.lsmul K K _ b
  have hker : LinearMap.ker T =
      (Submodule.torsionBy K[X] (K[X] ⧸ Ideal.span {a}) b).restrictScalars K := by
    ext x
    simp only [T, LinearMap.mem_ker, Algebra.lsmul_apply, Submodule.restrictScalars_mem,
      Submodule.mem_torsionBy_iff]
  let J := (Ideal.span {b}).map (Ideal.Quotient.mk (Ideal.span {a}))
  have hrange : LinearMap.range T = J.restrictScalars K := by
    ext x
    simp only [J, T, Ideal.map_span, Set.image_singleton, Submodule.restrictScalars_mem,
      Ideal.mem_span_singleton', LinearMap.mem_range]
    refine exists_congr fun y ↦ ?_
    rw [Algebra.lsmul_apply]
    exact Eq.congr_left ((Algebra.smul_def b y).trans (by
      rw [Ideal.Quotient.algebraMap_eq, mul_comm]))
  have hquot : finrank K ((K[X] ⧸ Ideal.span {a}) ⧸ J.restrictScalars K) =
      (EuclideanDomain.gcd a b).natDegree := by
    rw [(Submodule.Quotient.restrictScalarsEquiv K J).finrank_eq,
      (DoubleQuot.quotQuotEquivQuotSupₐ K (Ideal.span {a})
        (Ideal.span {b})).toLinearEquiv.finrank_eq,
      ← Ideal.span_union, Set.singleton_union, ← EuclideanDomain.span_gcd,
      finrank_quotient_span_eq_natDegree]
  have htors := ((Submodule.restrictScalarsEquiv K K[X] (K[X] ⧸ Ideal.span {a})
    (Submodule.torsionBy K[X] _ b)).restrictScalars K).finrank_eq
  rw [← hker, ← T.finrank_quotient_range_eq_finrank_ker, hrange, hquot] at htors
  exact htors.symm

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

namespace Module.End

variable {V : Type*} [AddCommGroup V] [Module K V]

/-- If `V`, as a `K[X]`-module through `g`, is a finite product of modules `K[X] ⧸ (p j ^ e j)` with
`p j` monic irreducible, then the kernel of `f(g) ^ i` has dimension `natDegree f * ∑ min i (e j)`,
summed over the `j` with `p j = f`. The exponents `e j` may be zero. -/
theorem finrank_ker_aeval_pow_of_linearEquiv [DecidableEq (MonicIrreducible K)] {ι : Type*}
    [Fintype ι] {g : End K V} {p : ι → MonicIrreducible K} {e : ι → ℕ}
    (φ : AEval' g ≃ₗ[K[X]] ∀ j, K[X] ⧸ Ideal.span {(p j).val ^ e j})
    (f : MonicIrreducible K) (i : ℕ) :
    finrank K (LinearMap.ker (aeval g f.val ^ i)) =
      f.val.natDegree * ∑ j with p j = f, min i (e j) := by
  have (j : ι) : FiniteDimensional K (K[X] ⧸ Ideal.span {(p j).val ^ e j}) :=
    ((p j).property.1.pow (e j)).finite_quotient
  have (j : ι) : FiniteDimensional K
      (Submodule.torsionBy K[X] (K[X] ⧸ Ideal.span {(p j).val ^ e j}) (f.val ^ i)) :=
    .of_injective ((Submodule.torsionBy K[X] _ _).subtype.restrictScalars K) Subtype.val_injective
  have (j : ι) : Module.Free K
      (Submodule.torsionBy K[X] (K[X] ⧸ Ideal.span {(p j).val ^ e j}) (f.val ^ i)) :=
    .of_divisionRing K _
  rw [← map_pow, finrank_ker_aeval_eq_finrank_torsionBy φ, Submodule.torsionBy_pi,
    ((Submodule.piEquiv _).restrictScalars K).finrank_eq, finrank_pi_fintype, Finset.mul_sum,
    Finset.sum_filter]
  exact Finset.sum_congr rfl fun j _ ↦ finrank_torsionBy_quotient_span_pow _ _ _ _

/-- The `K[X]`-module defined by an endomorphism of a finite-dimensional space is a finite product
of modules `K[X] ⧸ (p ^ e)` with `p` monic irreducible and `e` positive. -/
theorem exists_linearEquiv_pi_monicIrreducible [FiniteDimensional K V] (g : End K V) :
    ∃ (n : ℕ) (p : Fin n → MonicIrreducible K) (e : Fin n → ℕ), (∀ j, 0 < e j) ∧
      Nonempty (AEval' g ≃ₗ[K[X]] ∀ j, K[X] ⧸ Ideal.span {(p j).val ^ e j}) :=
  Module.exists_linearEquiv_pi_monicIrreducible (AEval.isTorsion_of_finiteDimensional K V g)

end Module.End
