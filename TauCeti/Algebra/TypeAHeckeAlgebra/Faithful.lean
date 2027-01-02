/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.Polynomial
public import TauCeti.Algebra.TypeAHeckeAlgebra.ReducedWord
public import TauCeti.GroupTheory.Perm.Coxeter
import TauCeti.Algebra.MvPolynomial.Laurent.IndependentRenaming
import TauCeti.LinearAlgebra.LinearIndependent.RegularSpan
import TauCeti.RingTheory.MvPolynomial.Demazure.Laurent.Permutations
import TauCeti.LinearAlgebra.Span.Basic

/-!
# Faithfulness of the type-A Hecke action on Laurent polynomials

The finite Hecke basis operators are linearly independent even with Laurent polynomial
coefficients acting on the output. Composing each operator with multiplication by each
Laurent monomial gives an independent family over the coefficient ring. This is the
family corresponding to the Bernstein basis for the affine Hecke algebra of GLₙ.
It also follows that the finite Hecke action is faithful on ordinary polynomials, since
one can clear Laurent denominators by a symmetric monomial.

With recovery parameter `q²`,
`TauCeti.LaurentRing.exists_isRegular_and_smul_rename_mem_span_range` puts a regular Laurent
multiple of each permutation operator in the Laurent span of the finite Hecke action at `q`.
Dedekind independence of renamings and
`LinearIndependent.of_exists_isRightRegular_smul_mem_span_range` give the required
lower bound on the rank of the Laurent span of the Hecke basis operators.
Combining this with the Laurent monomial basis gives independence of the monomial multiples
over `R`.

## References

* I. G. Macdonald, *Affine Hecke Algebras and Orthogonal Polynomials*, Cambridge Tracts
  in Mathematics 157, 2003, §4.3, for the Demazure–Lusztig action and the use of
  permutation operators to prove faithfulness.
-/

public section

namespace TauCeti.TypeAHeckeAlgebra

open BraidGroup LaurentRing

variable {R : Type*} [CommRing R] {q : Rˣ} {n : ℕ}

variable (q) in
/-- Over a commutative ring with unit parameter `q`, a regular Laurent multiple of each
permutation operator belongs to the Laurent span of the rank-`n` finite Hecke action.
This recovers all permutation operators after extending the Laurent coefficients of the
operators to the total quotient ring. -/
theorem exists_isRegular_smul_rename_mem_span_laurentRepresentation (w : Equiv.Perm (Fin n)) :
    ∃ d : LaurentRing R (Fin n), IsRegular d ∧
      d • (rename (R := R) w).toLinearMap ∈
        Submodule.span (LaurentRing R (Fin n)) (Set.range (laurentRepresentation R q n)) := by
  refine LaurentRing.exists_isRegular_and_smul_rename_mem_span_range ((q : R) ^ 2)
    (laurentRepresentation R q n).toMonoidHom ?_ w
  intro i
  refine ⟨(q : R) • T q i, ?_⟩
  calc
    _ = laurentRepresentation R q n ((q : R) • T q i) :=
      congrFun (AlgHom.coe_toMonoidHom (laurentRepresentation R q n)) _
    _ = _ := by
      simp only [map_smul, laurentRepresentation_T, smul_smul, Units.mul_inv, one_smul]

variable (q n)

/-- For a unit parameter `q` over the commutative ring `R`, the images of the finite
Hecke reduced-word elements indexed by the permutation Coxeter system on `Fin n` are linearly
independent over the Laurent polynomial ring. Laurent scalars act by multiplication on the
output of the operators. -/
theorem linearIndependent_laurentRepresentation_Tw :
    LinearIndependent (LaurentRing R (Fin n))
      (laurentRepresentation R q n ∘ Tw q (permCoxeterSystem n)) := by
  refine LinearIndependent.of_exists_isRightRegular_smul_mem_span_range
    ((LaurentRing.linearIndependent_rename_toLinearMap R (Fin n) (Fin n)).comp
      (fun w : Equiv.Perm (Fin n) ↦ (w : Fin n → Fin n)) Equiv.coe_fn_injective) ?_
  intro w
  have he := Submodule.span_range_eq_span_range_comp_of_span_eq_top
    (S := LaurentRing R (Fin n)) (span_range_Tw (q := q) (permCoxeterSystem n))
    (laurentRepresentation R q n).toLinearMap
  rw [AlgHom.coe_toLinearMap] at he
  rw [← he]
  obtain ⟨d, hd, hmem⟩ := exists_isRegular_smul_rename_mem_span_laurentRepresentation q w
  exact ⟨d, hd.right, hmem⟩

/-- The Laurent monomial multiples of the Hecke operators are independent over `R`.
The factor `q ^ ℓ(w)` changes the finite Hecke basis to the normalization in which
each simple generator acts by the Demazure–Lusztig operator at `t = q²`. -/
theorem linearIndependent_single_smul_laurentRepresentation_smul_Tw :
    LinearIndependent R fun p : (Fin n →₀ ℤ) × Equiv.Perm (Fin n) ↦
      (AddMonoidAlgebra.single p.1 1 : LaurentRing R (Fin n)) •
        laurentRepresentation R q n
          ((q : R) ^ (permCoxeterSystem n).length p.2 • Tw q (permCoxeterSystem n) p.2) := by
  have h := linearIndependent_smul (AddMonoidAlgebra.basis (Fin n →₀ ℤ) R).linearIndependent
    (linearIndependent_laurentRepresentation_Tw q n)
  convert h.units_smul (fun p ↦ q ^ (permCoxeterSystem n).length p.2) using 1
  funext p
  simp only [Pi.smul_apply', Units.smul_def, Units.val_pow_eq_pow_val, map_smul,
    AddMonoidAlgebra.basis_apply, Function.comp_apply]
  exact smul_comm _ _ _

/-- The Laurent representation of the finite Hecke algebra is faithful. -/
theorem laurentRepresentation_injective : Function.Injective (laurentRepresentation R q n) :=
  LinearMap.injective_of_linearIndependent (f := (laurentRepresentation R q n).toLinearMap)
    (span_range_Tw (permCoxeterSystem n))
    ((linearIndependent_laurentRepresentation_Tw q n).restrict_scalars' R)

/-- The polynomial representation of the finite Hecke algebra is faithful. -/
theorem polynomialRepresentation_injective :
    Function.Injective (polynomialRepresentation R q n) := by
  intro a b hab
  have hmul (x : TypeAHeckeAlgebra R q n) (m : Fin n →₀ ℕ)
      (hm : ∀ i ∈ Finset.univ, ∀ j ∈ Finset.univ, m i = m j) :=
    laurentRepresentation_mul_of_rename_eq x (p := (MvPolynomial.monomial m 1).toLaurent)
      (fun i ↦ by
        rw [transposition_eq_swap]
        exact rename_swap_toLaurent_monomial_of_eq m 1
          (hm _ (Finset.mem_univ _) _ (Finset.mem_univ _)))
  apply laurentRepresentation_injective q n
  refine linearMap_ext_toLaurent Finset.univ (hmul a) (hmul b) fun p ↦ ?_
  rw [laurentRepresentation_toLaurent, laurentRepresentation_toLaurent, hab]

end TauCeti.TypeAHeckeAlgebra
