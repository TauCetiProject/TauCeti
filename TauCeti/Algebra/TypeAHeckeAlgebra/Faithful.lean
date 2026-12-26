/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.Polynomial
public import TauCeti.Algebra.TypeAHeckeAlgebra.ReducedWord
public import TauCeti.GroupTheory.Perm.Coxeter
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import TauCeti.Algebra.MvPolynomial.Laurent.Regular
import TauCeti.Algebra.MvPolynomial.Laurent.Scale
import TauCeti.Algebra.Regular.SMul
import TauCeti.LinearAlgebra.Span.Basic

/-!
# Faithfulness of the type-A Hecke action on Laurent polynomials

The finite Hecke basis operators are linearly independent even with Laurent polynomial
coefficients acting on the output. Composing each operator with multiplication by each
Laurent monomial gives an independent family over the coefficient ring. This is the
family corresponding to the Bernstein basis for the affine Hecke algebra of GLₙ.
It also follows that the finite Hecke action is faithful on ordinary polynomials, since
one can clear Laurent denominators by a symmetric monomial.

We run the change of generators backwards. After clearing the factor `q² Xᵢ - Xⱼ`, the
transposition of two adjacent variables is a Laurent combination of the identity and the
Hecke generator. This factor is regular even over rings with zero divisors, by scaling a
variable in `Xᵢ - Xⱼ`. Right composition therefore puts a regular multiple of every
permutation operator in the Laurent span of the Hecke action. Dedekind independence of
renamings gives the required lower bound on the rank of that span. As in
`TauCeti.LaurentRing.linearIndependent_latticePermRep` at parameter one, the last step
uses `linearIndependent_smul` with the monomial basis.

## References

* I. G. Macdonald, *Affine Hecke Algebras and Orthogonal Polynomials*, Cambridge Tracts
  in Mathematics 157, 2003, §4.3, for the Demazure–Lusztig action and the use of
  permutation operators to prove faithfulness.
-/

public section

namespace TauCeti.TypeAHeckeAlgebra

open BraidGroup LaurentRing

variable {R : Type*} [CommRing R] {q : Rˣ} {n : ℕ}

private theorem mul_demazureLusztig_mem_span_laurentRepresentation
    {A : Module.End R (LaurentRing R (Fin n))}
    (hA : A ∈ Submodule.span (LaurentRing R (Fin n)) (Set.range (laurentRepresentation R q n)))
    (i : Fin (n - 1)) :
    A * LaurentRing.demazureLusztig ((q : R) ^ 2) (strand_ne_strandSucc i) ∈
      Submodule.span (LaurentRing R (Fin n)) (Set.range (laurentRepresentation R q n)) := by
  induction hA using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    refine Submodule.subset_span ⟨a * ((q : R) • T q i), ?_⟩
    rw [map_mul, map_smul, laurentRepresentation_T, smul_smul, Units.mul_inv, one_smul]
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add _ _ _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
  | smul r _ _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hx

variable (q) in
/-- A regular Laurent multiple of each permutation operator belongs to the Laurent span of
the finite Hecke action. Thus one recovers all permutation operators after extending
the coefficients of the operators to the total quotient ring. -/
theorem exists_isRegular_smul_rename_mem_span_laurentRepresentation (w : Equiv.Perm (Fin n)) :
    ∃ d : LaurentRing R (Fin n), IsRegular d ∧
      d • (rename (R := R) w).toLinearMap ∈
        Submodule.span (LaurentRing R (Fin n)) (Set.range (laurentRepresentation R q n)) := by
  induction w using (permCoxeterSystem n).simple_induction_right with
  | one =>
    refine ⟨1, isRegular_one, Submodule.subset_span ⟨1, ?_⟩⟩
    exact LinearMap.ext fun f ↦ by simp
  | mul_simple_right w i ih =>
    obtain ⟨d, hd, hmem⟩ := ih
    let x : LaurentRing R (Fin n) := X (strand i)
    let y : LaurentRing R (Fin n) := X (strandSucc i)
    let t := algebraMap R (LaurentRing R (Fin n)) ((q : R) ^ 2)
    have hreg : IsRegular (t * x - y) := by
      have h := (isRegular_map_iff (qShift (q ^ 2) (strand i)) (x - y)).mpr
        (LaurentRing.isRegular_X_sub_X (strand_ne_strandSucc i))
      simpa only [x, y, map_sub, qShift_X_self, qShift_X_of_ne _ (strand_ne_strandSucc i).symm,
        Units.val_pow_eq_pow_val, Algebra.smul_def] using h
    refine ⟨d * rename w (t * x - y), hd.mul ((isRegular_rename_iff w.injective).mpr hreg), ?_⟩
    have hmul := mul_demazureLusztig_mem_span_laurentRepresentation hmem i
    have hsum := Submodule.add_mem _
      (Submodule.smul_mem _ (rename w (x - y)) hmul)
      (Submodule.smul_mem _ (rename w ((t - 1) * y)) hmem)
    convert hsum using 1
    refine LinearMap.ext fun f ↦ ?_
    rw [permCoxeterSystem_simple, transposition_eq_swap]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, mul_apply_eq_comp,
      AlgHom.toLinearMap_apply, smul_eq_mul, Equiv.Perm.coe_mul, ← rename_rename]
    have h := congrArg (rename w) (LaurentRing.X_sub_X_mul_demazureLusztig ((q : R) ^ 2)
      (strand_ne_strandSucc i) f)
    dsimp only [x, y, t]
    simp only [map_mul, map_sub, map_add, map_one] at h ⊢
    linear_combination -d * h

variable (q n)

/-- The Hecke basis operators are linearly independent over the Laurent ring acting by
multiplication on the output. The parameter can be any unit of any commutative ring. -/
theorem linearIndependent_laurentRepresentation_Tw :
    LinearIndependent (LaurentRing R (Fin n))
      (laurentRepresentation R q n ∘ Tw q (permCoxeterSystem n)) := by
  cases subsingleton_or_nontrivial R with
  | inl h => exact fun _ _ _ ↦ Subsingleton.elim _ _
  | inr h =>
    choose d hd hmem using exists_isRegular_smul_rename_mem_span_laurentRepresentation
      (n := n) q
    have hli : LinearIndependent (LaurentRing R (Fin n))
        (fun w : Equiv.Perm (Fin n) ↦ (rename (R := R) w).toLinearMap) :=
      .of_comp (LinearMap.ltoFun R (LaurentRing R (Fin n)) _ _)
        ((LaurentRing.linearIndependent_rename R (Fin n) (Fin n)).comp
          (fun w : Equiv.Perm (Fin n) ↦ (w : Fin n → Fin n)) Equiv.coe_fn_injective)
    rw [linearIndependent_iff_card_le_finrank_span]
    have := Module.Finite.span_of_finite (LaurentRing R (Fin n))
      (Set.finite_range (laurentRepresentation R q n ∘ Tw q (permCoxeterSystem n)))
    refine (finrank_span_eq_card (hli.smul_of_isRightRegular
      (w := d) fun w ↦ (hd w).right)).symm.le.trans (Submodule.finrank_mono ?_)
    have he := Submodule.span_range_eq_span_range_comp_of_span_eq_top
      (S := LaurentRing R (Fin n)) (span_range_Tw (q := q) (permCoxeterSystem n))
      (laurentRepresentation R q n).toLinearMap
    rw [AlgHom.coe_toLinearMap] at he
    rw [← he]
    exact Submodule.span_le.mpr (Set.range_subset_iff.mpr hmem)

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
