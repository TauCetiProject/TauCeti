/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.DegenerateAffineHeckeAlgebra.Basis

import Mathlib.GroupTheory.Coxeter.Length
import TauCeti.RingTheory.MvPolynomial.Prime
import TauCeti.RingTheory.MvPolynomial.Symmetric.Adjacent

/-!
# The center of the degenerate affine Hecke algebra

The center is the image of the symmetric polynomials under the polynomial map. In the PBW
basis over the polynomial ring, compare a maximal-length coefficient against multiplication
by a variable. For a permutation that moves the variable, the resulting variable difference
is regular over any commutative ring.

## Main result

* `center_eq_map_symmetricSubalgebra` identifies the center as a subalgebra.

## References

* Brundan, *Centers of degenerate cyclotomic Hecke algebras*, introduction, for the
  affine center theorem attributed there to Lusztig.
-/

public section

noncomputable section

namespace TauCeti.DegenerateAffineHeckeAlgebra

open BraidGroup MvPolynomial
open scoped BigOperators

variable {k : Type*} [CommRing k] {n : ℕ}

private theorem repr_s_mul (i : Fin (n - 1)) (z : DegenerateAffineHeckeAlgebra k n)
    (v : Equiv.Perm (Fin n)) :
    (polynomialBasis k n).repr (s i * z) v =
      rename (transposition i) ((polynomialBasis k n).repr z (transposition i * v)) +
        demazure k (strand_ne_strandSucc i).symm ((polynomialBasis k n).repr z v) := by
  classical
  let B := polynomialBasis k n
  let t := transposition i
  have hinv : t⁻¹ = t := inv_eq_of_mul_eq_one_left (transposition_mul_self i)
  suffices ∀ F, B.repr (s i * B.repr.symm F) v =
      rename t (F (t * v)) + demazure k (strand_ne_strandSucc i).symm (F v) by
    simpa using this (B.repr z)
  intro F
  induction F using Finsupp.induction_linear with
  | zero => simp
  | add F G hF hG =>
    simp only [map_add, mul_add, add_apply, hF, hG]
    abel
  | single w g =>
    have hcross : s i * B.repr.symm (Finsupp.single w g) =
        rename t g • B (t * w) + demazure k (strand_ne_strandSucc i).symm g • B w := by
      rw [B.repr_symm_single, polynomial_smul_def, ← mul_assoc, s_mul_polynomialMap, add_mul]
      simp [B, t, polynomialBasis_apply, polynomial_smul_def, map_mul, mul_assoc]
    rw [hcross]
    simp only [map_add, map_smul, B.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one]
    have hiff : t * v = w ↔ v = t * w := by rw [← eq_inv_mul_iff_mul_eq, hinv]
    simp only [add_apply, Finsupp.single_apply, hiff]
    split_ifs <;> simp

private theorem repr_ofPerm_wordProd_mul_x (word : List (Fin (n - 1))) (j : Fin n)
    (v : Equiv.Perm (Fin n)) (hv : word.length ≤ (permCoxeterSystem n).length v) :
    (polynomialBasis k n).repr (ofPerm k n ((permCoxeterSystem n).wordProd word) * x j) v =
      if v = (permCoxeterSystem n).wordProd word then X (v j) else 0 := by
  classical
  let cs := permCoxeterSystem n
  induction word generalizing v with
  | nil =>
    simp [polynomialBasis_repr, polynomialPermRepresentation_x, Finsupp.smul_single,
      Finsupp.single_apply, smul_eq_mul]
    split_ifs with h <;> simp_all
  | cons i word ih =>
    let t := transposition i
    let w := cs.wordProd word
    have hcancel (u : Equiv.Perm (Fin n)) : t * (t * u) = u := by
      rw [← mul_assoc, transposition_mul_self, one_mul]
    have ht : cs.length t = 1 := by
      simpa [cs, t, permCoxeterSystem_simple] using cs.length_simple i
    have hvlen : word.length + 1 ≤ cs.length v := hv
    have hv' : word.length ≤ cs.length (t * v) := by
      have h := cs.length_mul_le t (t * v)
      rw [hcancel, ht] at h
      omega
    have hne : v ≠ w := by
      intro h
      have hlen : cs.length w ≤ word.length := cs.length_wordProd_le word
      rw [← h] at hlen
      omega
    have hword : cs.wordProd (i :: word) = t * w := by
      simp [cs, t, w, CoxeterSystem.wordProd_cons, permCoxeterSystem_simple]
    rw [hword, map_mul (ofPerm k n), ofPerm_transposition, mul_assoc, repr_s_mul,
      ih _ hv', ih _ (Nat.le_of_succ_le hvlen), ite_eq_right hne]
    have hinv : t⁻¹ = t := inv_eq_of_mul_eq_one_left (transposition_mul_self i)
    have hiff : t * v = (permCoxeterSystem n).wordProd word ↔ v = t * w := by
      rw [← eq_inv_mul_iff_mul_eq, hinv]
    simp only [hiff]
    split_ifs
    · simp only [map_zero, add_zero, rename_X]
      have hpoint := congrArg (fun u : Equiv.Perm (Fin n) => u j) (hcancel v)
      simpa only [Equiv.Perm.mul_apply] using congrArg (X (R := k)) hpoint
    · simp

private theorem repr_ofPerm_mul_x (w v : Equiv.Perm (Fin n)) (j : Fin n)
    (h : (permCoxeterSystem n).length w ≤ (permCoxeterSystem n).length v) :
    (polynomialBasis k n).repr (ofPerm k n w * x j) v = if v = w then X (v j) else 0 := by
  obtain ⟨word, hword, rfl⟩ := (permCoxeterSystem n).exists_isReduced w
  exact repr_ofPerm_wordProd_mul_x word j v (hword.eq ▸ h)

private theorem repr_eq_zero_of_commute_x {z : DegenerateAffineHeckeAlgebra k n}
    (hz : ∀ j : Fin n, x j * z = z * x j)
    {v : Equiv.Perm (Fin n)} (hv : v ≠ 1) :
    (polynomialBasis k n).repr z v = 0 := by
  classical
  let B := polynomialBasis k n
  let f := B.repr z
  let cs := permCoxeterSystem n
  by_contra hv0
  have hvs : v ∈ f.support := Finsupp.mem_support_iff.mpr hv0
  obtain ⟨w, hw, hmax⟩ := f.support.exists_max_image cs.length ⟨v, hvs⟩
  have hw1 : w ≠ 1 := by
    intro he
    apply hv ∘ cs.length_eq_zero_iff.mp
    simpa [he] using hmax v hvs
  obtain ⟨j, hj⟩ : ∃ j, w j ≠ j := by
    by_contra! h
    exact hw1 (Equiv.ext h)
  let c := B.coord w
  have hright : z * x j = ∑ u, f u • (ofPerm k n u * x j) := by
    calc
      z * x j = (∑ u, f u • ofPerm k n u) * x j := by
        congr 1
        simpa [f, B, polynomialBasis_apply] using (B.sum_repr z).symm
      _ = _ := by
        rw [Finset.sum_mul]
        simp only [polynomial_smul_def, mul_assoc]
  have hcoeff : c (z * x j) = f w * X (w j) := by
    rw [hright, map_sum]
    simp only [map_smul, smul_eq_mul]
    rw [Finset.sum_eq_single w]
    · simp [c, B, Module.Basis.coord_apply, repr_ofPerm_mul_x w w j le_rfl]
    · intro u _ hu
      by_cases hfu : f u = 0
      · rw [hfu, zero_mul]
      · have h := repr_ofPerm_mul_x (k := k) u w j (hmax u (Finsupp.mem_support_iff.mpr hfu))
        simp [c, B, Module.Basis.coord_apply, h, Ne.symm hu]
    · simp
  have hmul := congrArg c (hz j)
  rw [hcoeff, ← polynomialMap_X, ← polynomial_smul_def, map_smul] at hmul
  have hzero : (X (w j) - X j) * f w = 0 := by
    rw [sub_mul, sub_eq_zero, mul_comm (X (w j))]
    simpa [c, f, Module.Basis.coord_apply, smul_eq_mul] using hmul.symm
  exact (Finsupp.mem_support_iff.mp hw) ((isRegular_X_sub_X (R := k) hj).left
    (by simpa using hzero : (X (w j) - X j) * f w = (X (w j) - X j) * 0))

private theorem exists_polynomialMap_eq_of_mem_center {z : DegenerateAffineHeckeAlgebra k n}
    (hz : z ∈ Subalgebra.center k (DegenerateAffineHeckeAlgebra k n)) :
    ∃ f, polynomialMap k n f = z := by
  classical
  refine ⟨(polynomialBasis k n).repr z 1, (polynomialBasis k n).repr.injective ?_⟩
  rw [polynomialBasis_repr_polynomialMap]
  ext w
  by_cases hw : w = 1
  · subst w
    simp
  · have hx (j : Fin n) := Subalgebra.mem_center_iff.mp hz (x j)
    simp [Ne.symm hw, repr_eq_zero_of_commute_x hx hw]

private theorem isSymmetric_of_polynomialMap_mem_center (f : MvPolynomial (Fin n) k)
    (hf : polynomialMap k n f ∈ Subalgebra.center k (DegenerateAffineHeckeAlgebra k n)) :
    f.IsSymmetric := by
  classical
  have hs (i : Fin (n - 1)) : rename (transposition i) f = f := by
    let t := transposition i
    let B := polynomialBasis k n
    let c := B.coord t
    have ht : t ≠ 1 := transposition_ne_one i
    have hcoeff (g : MvPolynomial (Fin n) k) : c (polynomialMap k n g * s i) = g := by
      have htcoord : c (B t) = 1 := by
        simp only [c, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]
      have hterm : c (polynomialBasis k n (transposition i)) = 1 := htcoord
      rw [← polynomial_smul_def, ← ofPerm_transposition, ← polynomialBasis_apply, map_smul,
        hterm, smul_eq_mul, mul_one]
    have h := congrArg c (Subalgebra.mem_center_iff.mp hf (s i))
    rw [s_mul_polynomialMap, map_add, hcoeff, hcoeff] at h
    simpa [c, B, Module.Basis.coord_apply, Finsupp.single_apply, Ne.symm ht] using h
  refine (isSymmetric_iff_rename_adjacent_swap_eq f).2 fun i ↦ ?_
  have hi : strand i = (⟨i, by omega⟩ : Fin n) := Fin.ext (val_strand i)
  have his : strandSucc i = (⟨i + 1, by omega⟩ : Fin n) := Fin.ext (val_strandSucc i)
  simpa only [transposition_eq_swap, hi, his] using hs i

/-- The center consists exactly of the images of symmetric polynomials under the polynomial map. -/
theorem center_eq_map_symmetricSubalgebra (k : Type*) [CommRing k] (n : ℕ) :
    Subalgebra.center k (DegenerateAffineHeckeAlgebra k n) =
      (symmetricSubalgebra (Fin n) k).map (polynomialMap k n) := by
  ext z
  rw [Subalgebra.mem_map]
  constructor
  · intro hz
    obtain ⟨f, rfl⟩ := exists_polynomialMap_eq_of_mem_center hz
    exact ⟨f, (mem_symmetricSubalgebra f).mpr (isSymmetric_of_polynomialMap_mem_center f hz), rfl⟩
  · rintro ⟨f, hf, rfl⟩
    exact polynomialMap_mem_center ((mem_symmetricSubalgebra f).mp hf)

end TauCeti.DegenerateAffineHeckeAlgebra
