/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.PID
public import Mathlib.Algebra.Polynomial.Module.AEval
public import Mathlib.RingTheory.EuclideanDomain
public import TauCeti.Algebra.Module.Torsion.Basic
public import TauCeti.RingTheory.Polynomial.Monic.Irreducible
import TauCeti.LinearAlgebra.Pi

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
`K[X]`-module `Module.AEval' g` (`Module.End.finrank_ker_aeval_eq_finrank_torsionBy`), so these
formulas compute the dimensions of the kernels of polynomials in `g`.

## References

* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Chapter IV, §2.
-/

public section

open Module Polynomial TauCeti.Polynomial

variable {K : Type*} [Field K]

/-- The dimension of the `a`-torsion of a finite product is the sum of the dimensions of the
`a`-torsion of the factors. -/
theorem Submodule.finrank_torsionBy_pi {A ι : Type*} [CommRing A] [Algebra K A] [Fintype ι]
    {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)] [∀ i, Module A (M i)]
    [∀ i, IsScalarTower K A (M i)] [∀ i, FiniteDimensional K (M i)] (a : A) :
    finrank K (torsionBy A (∀ i, M i) a) = ∑ i, finrank K (torsionBy A (M i) a) := by
  have (i : ι) : FiniteDimensional K (torsionBy A (M i) a) :=
    inferInstanceAs (FiniteDimensional K ((torsionBy A (M i) a).restrictScalars K))
  rw [torsionBy_pi, ((piEquiv _).restrictScalars K).finrank_eq, finrank_pi_fintype]

namespace Polynomial

/-- The `b`-torsion of `K[X] ⧸ (a)`, for `a ≠ 0`, has dimension the degree of `gcd a b`. -/
theorem finrank_torsionBy_quotient_span_singleton [DecidableEq K] {a : K[X]} (ha : a ≠ 0)
    (b : K[X]) :
    finrank K (Submodule.torsionBy K[X] (K[X] ⧸ Ideal.span {a}) b) =
      (EuclideanDomain.gcd a b).natDegree := by
  let M := K[X] ⧸ Ideal.span {a}
  have : FiniteDimensional K M := (AdjoinRoot.powerBasis ha).finite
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

/-- If `V`, as an `R[X]`-module through its endomorphism `g`, is isomorphic to `M`, then the kernel
of `q(g)` has the rank of the `q`-torsion of `M`. -/
theorem Module.End.finrank_ker_aeval_eq_finrank_torsionBy {R V M : Type*} [CommSemiring R]
    [AddCommMonoid V] [Module R V] [AddCommMonoid M] [Module R M] [Module R[X] M]
    [IsScalarTower R R[X] M] {g : End R V} (φ : AEval' g ≃ₗ[R[X]] M) (q : R[X]) :
    finrank R (LinearMap.ker (aeval g q)) = finrank R (Submodule.torsionBy R[X] M q) := by
  let E : V ≃ₗ[R] M := AEval'.of g ≪≫ₗ φ.restrictScalars R
  have hE (x : V) : q • E x = E (aeval g q x) :=
    (map_smul φ q _).symm.trans (congrArg φ (AEval.of_aeval_smul g q x).symm)
  have h : (LinearMap.ker (aeval g q)).map E.toLinearMap =
      (Submodule.torsionBy R[X] M q).restrictScalars R := by
    ext y
    obtain ⟨x, rfl⟩ := E.surjective y
    simp [hE]
  rw [(E.submoduleMap _).finrank_eq, h]
  -- Restricting scalars does not change the underlying `R`-module.
  rfl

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
  let N (j : ι) := K[X] ⧸ Ideal.span {(q j).val ^ e j}
  have hq (j : ι) : Ideal.span {p j ^ e j} = Ideal.span {(q j).val ^ e j} :=
    Ideal.span_singleton_eq_span_singleton.2 (associated_normalize _).pow_pow
  -- The factors with exponent `0` are trivial.
  have (j : {j // ¬0 < e j}) : Unique (N j) := by
    have : Subsingleton (N j) := by simp [N, Nat.eq_zero_of_not_pos j.property]
    exact uniqueOfSubsingleton 0
  let σ := (Fintype.equivFin {j // 0 < e j}).symm
  exact ⟨_, fun j ↦ q (σ j), fun j ↦ e (σ j), fun j ↦ (σ j).property,
    ⟨φ ≪≫ₗ DirectSum.linearEquivFunOnFintype K[X] ι _ ≪≫ₗ
      LinearEquiv.piCongrRight (fun j ↦ Submodule.quotEquivOfEq _ _ (hq j)) ≪≫ₗ
      LinearEquiv.piEquivPiSubtypeProd K[X] (0 < e ·) N ≪≫ₗ LinearEquiv.prodUnique ≪≫ₗ
      (LinearEquiv.piCongrLeft K[X] (fun j : {j // 0 < e j} ↦ N j) σ).symm⟩⟩
