/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.NilHecke.Cyclotomic.Basic
public import TauCeti.Algebra.NilHecke.Polynomial
public import TauCeti.Algebra.NilHecke.Spanning
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Finite generation of cyclotomic nilHecke algebras

The level `ℓ` cyclotomic nilHecke algebra on `n` strands is spanned over its coefficient
ring by dot monomials with every exponent less than `ℓ`, followed by a reduced crossing
product. In particular it is a finite module over every commutative coefficient ring.
Over a field, or any ring with the strong rank condition, its rank is at most
`ℓ ^ n * n!`.

The spanning family is not asserted to be independent: the cyclotomic ideal also imposes
relations between bounded monomials. The argument uses the reduced-crossing spanning theorem
in the presented algebra and dot nilpotence in its quotient, without requiring the nilHecke
basis theorem or the matrix-algebra description. Zero strands and level zero are included.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §4, for finiteness of cyclotomic quotients.
* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.2, for the nilHecke spanning family.
-/

public section

noncomputable section

namespace TauCeti.CyclotomicNilHeckeAlgebra

open MvPolynomial NilHeckeAlgebra

variable {R : Type*} [CommRing R] {n ℓ : ℕ}

variable (R n ℓ) in
/-- The bounded spanning family of the cyclotomic quotient. For `aw = (a, w)` it is the image
of the dot monomial with exponent `a i < ℓ` on strand `i`, followed by the reduced crossing
product `dPerm w`. -/
def boundedMonomialMulDPerm (aw : (Fin n → Fin ℓ) × Equiv.Perm (Fin n)) :
    CyclotomicNilHeckeAlgebra R n ℓ :=
  mkAlgHom (polynomialMap R n (∏ i, X i ^ (aw.1 i).val) * dPerm aw.2)

/-- A member of the bounded spanning family is the image of its dot monomial and crossings. -/
@[simp] theorem boundedMonomialMulDPerm_apply (aw : (Fin n → Fin ℓ) × Equiv.Perm (Fin n)) :
    boundedMonomialMulDPerm R n ℓ aw =
      mkAlgHom (polynomialMap R n (∏ i, X i ^ (aw.1 i).val) * dPerm aw.2) := (rfl)

private def boundedSpan : Submodule R (CyclotomicNilHeckeAlgebra R n ℓ) :=
  Submodule.span R (Set.range (boundedMonomialMulDPerm R n ℓ))

private theorem monomial_mul_dPerm_mem (a : Fin n → ℕ) (w : Equiv.Perm (Fin n)) :
    mkAlgHom (polynomialMap R n (∏ i, X i ^ a i) * dPerm w) ∈
      boundedSpan (R := R) (ℓ := ℓ) := by
  classical
  by_cases ha : ∀ i, a i < ℓ
  · exact Submodule.subset_span ⟨⟨fun i ↦ ⟨a i, ha i⟩, w⟩, rfl⟩
  · obtain ⟨i, hi⟩ := not_forall.mp ha
    have hzero : mkAlgHom (ℓ := ℓ) (polynomialMap R n (X i ^ a i)) = 0 := by
      simp only [map_pow, polynomialMap_X]
      exact pow_eq_zero_of_le (Nat.le_of_not_gt hi) (mkAlgHom_x_pow i)
    rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ (X j : MvPolynomial (Fin n) R) ^ a j)
      (Finset.mem_univ i), map_mul, map_mul, map_mul, hzero, zero_mul, zero_mul]
    exact Submodule.zero_mem _

private theorem polynomial_mul_dPerm_mem (p : MvPolynomial (Fin n) R)
    (w : Equiv.Perm (Fin n)) :
    mkAlgHom (polynomialMap R n p * dPerm w) ∈ boundedSpan (R := R) (ℓ := ℓ) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial a r =>
    have he : monomial a r = r • ∏ i : Fin n, X i ^ a i := by
      rw [smul_eq_C_mul, monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
    rw [he, map_smul, smul_mul_assoc, map_smul]
    exact (boundedSpan (R := R)).smul_mem r (monomial_mul_dPerm_mem _ w)
  | add p q hp hq =>
    simpa only [map_add, add_mul] using (boundedSpan (R := R)).add_mem hp hq

/-- Bounded dot monomials followed by reduced crossings span the cyclotomic quotient.
The exponents are indexed by `Fin ℓ` independently at every strand, including the empty
tuple when there are no strands. No independence of this family is claimed. -/
theorem span_range_boundedMonomialMulDPerm :
    Submodule.span R (Set.range (boundedMonomialMulDPerm R n ℓ)) = ⊤ := by
  suffices h : ∀ a : NilHeckeAlgebra R n, mkAlgHom a ∈ boundedSpan (ℓ := ℓ) by
    apply top_unique
    intro z _
    obtain ⟨a, rfl⟩ := mkAlgHom_surjective z
    exact h a
  intro a
  have ha : a ∈ Submodule.span (Algebra.adjoin R (Set.range (x (R := R) (n := n))))
      (Set.range (dPerm (R := R) (n := n))) := by
    rw [span_range_dPerm]
    trivial
  induction ha using Submodule.closure_induction with
  | zero => simp
  | add a b _ _ ha hb =>
    simpa only [map_add] using (boundedSpan (R := R)).add_mem ha hb
  | smul_mem c a ha =>
    obtain ⟨w, rfl⟩ := ha
    have hc : c.val ∈ (polynomialMap R n).range := by
      rw [range_polynomialMap]
      exact c.property
    obtain ⟨p, hp⟩ := (AlgHom.mem_range (polynomialMap R n)).mp hc
    simpa only [Subalgebra.smul_def, smul_eq_mul, ← hp] using
      polynomial_mul_dPerm_mem (ℓ := ℓ) p w

/-- Every cyclotomic nilHecke algebra is finite over its coefficient ring. -/
instance : Module.Finite R (CyclotomicNilHeckeAlgebra R n ℓ) :=
  .of_fg_top (span_range_boundedMonomialMulDPerm (R := R) (n := n) (ℓ := ℓ) ▸
    Submodule.fg_span (Set.finite_range _))

variable (R n ℓ) in
/-- The bounded spanning family gives a uniform rank bound over every coefficient ring
satisfying the strong rank condition, in particular over every field and over `ℤ`. -/
theorem finrank_le [StrongRankCondition R] :
    Module.finrank R (CyclotomicNilHeckeAlgebra R n ℓ) ≤ ℓ ^ n * Nat.factorial n := by
  have h := finrank_le_of_span_eq_top
    (span_range_boundedMonomialMulDPerm (R := R) (n := n) (ℓ := ℓ))
  simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_perm] using h

end TauCeti.CyclotomicNilHeckeAlgebra
