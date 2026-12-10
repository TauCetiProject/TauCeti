/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.HalfAlgebra.InverseBraiding
public import TauCeti.RingTheory.GradedAlgebra.Generators

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Basis.SMul
import TauCeti.Algebra.Star.BigOperators
import TauCeti.Algebra.Star.Free
import TauCeti.Data.List.OfFn
import TauCeti.LinearAlgebra.FreeAlgebra

/-!
# Braided reversal on Lusztig's half

The antipode formula on a word reverses its order, negates each letter, and multiplies by
the product of the braiding units over pairs of positions. For a symmetric braiding, its
adjoint identity pairs the reversed element using the inverse braiding. This shows directly
that the formula preserves the radical and defines a linear equivalence of the half algebra.

For the braided antimultiplicative rule in a tensor algebra, see M. Graña and I. Heckenberger,
*On a factorization of graded Hopf algebras using Lyndon words*, Remark 3.10.
The pairing is that of G. Lusztig, *Introduction to Quantum Groups*, §1.2.
-/

public section

noncomputable section

namespace TauCeti

open FreeAlgebra Finset

variable {R I : Type*} [CommRing R] (χ : I → I → Rˣ)

local notation "χ₊" => fun i j => (χ i j : R)
local notation "χ₋" => fun i j => Units.val ((χ i j)⁻¹)
local notation "word(" w ")" => List.prod (List.map (ι R) w)
local notation "signs" => fun _ : I => (-1 : R)

/-- The product of the braiding units for the increasing pairs of positions in a word. -/
def halfWordBraidWeight (w : List I) : Rˣ :=
  ∏ p ∈ (univ.filter fun p : Fin w.length × Fin w.length => p.1 < p.2), χ w[p.1] w[p.2]

/-- The empty word has braiding weight one. -/
@[simp]
theorem halfWordBraidWeight_nil : halfWordBraidWeight χ [] = 1 := by
  simp [halfWordBraidWeight]

/-- A single letter has no pairs of positions. -/
@[simp]
theorem halfWordBraidWeight_singleton (i : I) : halfWordBraidWeight χ [i] = 1 := by
  apply Finset.prod_eq_one
  intro p hp
  have h := (Finset.mem_filter.mp hp).2
  have hbound := p.2.isLt
  simp only [List.length_cons, List.length_nil, Nat.zero_add] at hbound
  omega

private theorem halfWordBraidWeight_eq_doubleProd (w : List I) :
    halfWordBraidWeight χ w =
      ∏ i : Fin w.length, ∏ j : Fin w.length, if i < j then χ w[i] w[j] else 1 := by
  rw [halfWordBraidWeight, Finset.prod_filter, Fintype.prod_prod_type]

/-- The weight of a concatenation includes one crossing for each pair of letters from
different words. -/
theorem halfWordBraidWeight_append (u v : List I) :
    halfWordBraidWeight χ (u ++ v) = halfWordBraidWeight χ u * halfWordBraidWeight χ v *
      ∏ i : Fin u.length, ∏ j : Fin v.length, χ u[i] v[j] := by
  simp only [halfWordBraidWeight_eq_doubleProd]
  let e : Fin (u ++ v).length ≃ Fin (u.length + v.length) := finCongr List.length_append
  let f (i j : Fin (u.length + v.length)) : Rˣ :=
    if i < j then χ (u ++ v)[e.symm i] (u ++ v)[e.symm j] else 1
  have he : (∏ i : Fin (u ++ v).length, ∏ j : Fin (u ++ v).length,
      if i < j then χ (u ++ v)[i] (u ++ v)[j] else 1) = ∏ i, ∏ j, f i j := by
    refine Fintype.prod_equiv e _ _ fun i => Fintype.prod_equiv e _ _ fun j => ?_
    simp [f, e]
  -- Of the two mixed blocks, only positions from the first word followed by the second contribute.
  rw [he, Fin.prod_univ_add]
  simp_rw [Fin.prod_univ_add (a := u.length) (b := v.length)]
  simp only [f, e, Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd, finCongr_symm,
    finCongr_apply, Fin.getElem_fin, Fin.val_cast, Nat.add_lt_add_iff_left]
  simp only [List.getElem_append_left, List.getElem_append_right, Fin.isLt,
    Nat.le_add_right, Nat.add_sub_cancel_left]
  have hlt (i : Fin u.length) (j : Fin v.length) : i.val < u.length + j.val :=
    i.isLt.trans_le (Nat.le_add_right _ _)
  simp only [hlt, ite_true, not_lt_of_gt (hlt _ _), ite_false, prod_const_one, one_mul,
    prod_mul_distrib]
  ac_rfl

private theorem freeHalfScale_signs_word (w : List I) :
    freeHalfScale signs (word(w)) = (-1 : R) ^ w.length • word(w) := by
  simpa only [List.map_const', List.prod_replicate] using freeHalfScale_list_prod signs w

private theorem freeHalfScale_signs_involutive :
    Function.Involutive (freeHalfScale (R := R) signs) := by
  have h : signs * signs = (1 : I → R) := by ext i; simp
  intro x
  rw [freeHalfScale_freeHalfScale, h, freeHalfScale_one, AlgHom.id_apply]

/-- The free braided reversal with a minus sign on every letter, as a linear equivalence. -/
def freeHalfBraidedReverse : FreeAlgebra R I ≃ₗ[R] FreeAlgebra R I :=
  let b := basisFreeMonoid R I
  let scaled := b.unitsSMul fun w => (-1 : Rˣ) ^ w.toList.length * halfWordBraidWeight χ w.toList
  let reverse := FreeAlgebra.starHom.toLinearEquiv.trans (MulOpposite.opLinearEquiv R).symm
  (b.equiv scaled (Equiv.refl _)).trans reverse

/-- Braided reversal reverses a word and multiplies it by its signed braiding weight. -/
theorem freeHalfBraidedReverse_word (w : List I) :
    freeHalfBraidedReverse χ (word(w)) =
      ((-1 : R) ^ w.length * (halfWordBraidWeight χ w : R)) • word(w.reverse) := by
  have hw : word(w) = basisFreeMonoid R I (FreeMonoid.ofList w) := by
    rw [basisFreeMonoid_apply, FreeMonoid.toList_ofList]
  rw [hw, freeHalfBraidedReverse, LinearEquiv.trans_apply, Module.Basis.equiv_apply]
  simp [Module.Basis.unitsSMul_apply, Units.smul_def, star_list_prod, Function.comp_def,
    List.map_reverse]

/-- Free braided reversal fixes the unit. -/
@[simp]
theorem freeHalfBraidedReverse_one : freeHalfBraidedReverse χ (1 : FreeAlgebra R I) = 1 := by
  simpa using freeHalfBraidedReverse_word χ []

/-- Free braided reversal negates a simple generator. -/
@[simp]
theorem freeHalfBraidedReverse_ι (i : I) : freeHalfBraidedReverse χ (ι R i) = -ι R i := by
  simpa using freeHalfBraidedReverse_word χ [i]

section Pairing

variable [DecidableEq I] (hχ : ∀ i j, χ i j = χ j i)

local notation "symm₊" => fun i j => congrArg ((↑) : Rˣ → R) (hχ i j)
local notation "symm₋" => fun i j => congrArg (fun u : Rˣ => Units.val u⁻¹) (hχ i j)
local notation "H" => Half χ₊ symm₊

include hχ in
/-- Pairing the braided reversal against the inverse braiding is adjoint to changing the
sign of each simple generator in the other argument. -/
theorem freePairing_inv_freeHalfBraidedReverse (x y : FreeAlgebra R I) :
    freePairing χ₋ (freeHalfBraidedReverse χ x) y = freePairing χ₊ x (freeHalfScale signs y) := by
  suffices h : LinearMap.comp (freePairing χ₋) (freeHalfBraidedReverse χ).toLinearMap =
      (freePairing χ₊).compl₂ (freeHalfScale signs).toLinearMap by
    exact LinearMap.congr_fun (LinearMap.congr_fun h x) y
  apply (basisFreeMonoid R I).ext
  intro w
  ext y
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.compl₂_apply,
    AlgHom.toLinearMap_apply, basisFreeMonoid_apply, freeHalfBraidedReverse_word,
    LinearMap.map_smul₂, smul_eq_mul]
  have hpair := freePairing_prod_ofFn_eq_mul_freePairing_inv_star χ
    (fun p : Fin w.toList.length => w.toList[p]) y
  simp only [Fin.getElem_fin, List.ofFn_getElem_eq_map] at hpair
  have hstar : freePairing χ₋ (star (word(w.toList))) y =
      freePairing χ₋ (word(w.toList)) (star y) := by
    simpa using freePairing_star_star χ₋ symm₋ (word(w.toList)) (star y)
  rw [← hstar] at hpair
  rw [← freePairing_freeHalfScale_left, freeHalfScale_signs_word, LinearMap.map_smul₂,
    smul_eq_mul, hpair, mul_assoc]
  simp [halfWordBraidWeight, star_list_prod, List.map_reverse, Function.comp_def]

include hχ in
/-- An element is in the radical exactly when its free braided reversal is in the radical.
This uses equality of the radicals for the two inverse braidings. -/
theorem freeHalfBraidedReverse_mem_halfRadical_iff {x : FreeAlgebra R I} :
    freeHalfBraidedReverse χ x ∈ halfRadical χ₊ ↔ x ∈ halfRadical χ₊ := by
  have hrad := halfRadical_inv χ hχ
  conv_lhs => rw [← hrad]
  simp only [mem_halfRadical, freePairing_inv_freeHalfBraidedReverse χ hχ]
  refine ⟨fun h y => ?_, fun h y => h _⟩
  simpa only [freeHalfScale_signs_involutive y] using h (freeHalfScale signs y)

private theorem halfIdeal_map_reversal :
    ((halfIdeal χ₊ symm₊).restrictScalars R).map (freeHalfBraidedReverse χ).toLinearMap =
      (halfIdeal χ₊ symm₊).restrictScalars R := by
  ext x
  obtain ⟨y, rfl⟩ := (freeHalfBraidedReverse χ).surjective x
  rw [Submodule.map_equiv_eq_comap_symm, Submodule.mem_comap,
    LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
  simpa only [Submodule.restrictScalars_mem, mem_halfIdeal] using
    (freeHalfBraidedReverse_mem_halfRadical_iff χ hχ (x := y)).symm

/-- The signed braided reversal on the radical quotient. This is the word formula for the
braided antipode, and it is invertible for every symmetric matrix of braiding units. -/
def halfBraidedReverse : H ≃ₗ[R] H :=
  let J := (halfIdeal χ₊ symm₊).restrictScalars R
  Submodule.Quotient.equiv J J (freeHalfBraidedReverse χ) (halfIdeal_map_reversal χ hχ)

/-- Braided reversal computes on any free-algebra representative. -/
@[simp]
theorem halfBraidedReverse_halfMk (x : FreeAlgebra R I) :
    halfBraidedReverse χ hχ (halfMk χ₊ symm₊ x) =
      halfMk χ₊ symm₊ (freeHalfBraidedReverse χ x) := by
  simp only [halfMk_def, Ideal.Quotient.mkₐ_eq_mk, halfBraidedReverse]
  rfl

/-- Braided reversal fixes the unit of the half algebra. -/
@[simp]
theorem halfBraidedReverse_one : halfBraidedReverse χ hχ (1 : H) = 1 := by
  simpa using halfBraidedReverse_halfMk χ hχ 1

/-- Braided reversal negates a simple generator of the half algebra. -/
@[simp]
theorem halfBraidedReverse_generator (i : I) :
    halfBraidedReverse χ hχ (halfGenerator χ₊ symm₊ i) = -halfGenerator χ₊ symm₊ i := by
  simpa using halfBraidedReverse_halfMk χ hχ (ι R i)

/-- The reversal on a product of simple generators is the signed and weighted product
in reverse order. -/
theorem halfBraidedReverse_word (w : List I) :
    halfBraidedReverse χ hχ (w.map (halfGenerator χ₊ symm₊)).prod =
      ((-1 : R) ^ w.length * (halfWordBraidWeight χ w : R)) •
        (w.reverse.map (halfGenerator χ₊ symm₊)).prod := by
  simpa only [freeHalfBraidedReverse_word, map_smul, halfMk_list_prod_map_ι] using
    halfBraidedReverse_halfMk χ hχ (word(w))

/-- On products of words, the reversal exchanges the two words with the product of all
braiding factors between them. -/
theorem halfBraidedReverse_mul_words (u v : List I) :
    halfBraidedReverse χ hχ
        ((u.map (halfGenerator χ₊ symm₊)).prod * (v.map (halfGenerator χ₊ symm₊)).prod) =
      (∏ i : Fin u.length, ∏ j : Fin v.length, (χ u[(i : ℕ)] v[(j : ℕ)] : R)) •
        (halfBraidedReverse χ hχ (v.map (halfGenerator χ₊ symm₊)).prod *
          halfBraidedReverse χ hχ (u.map (halfGenerator χ₊ symm₊)).prod) := by
  rw [← List.prod_append, ← List.map_append, halfBraidedReverse_word,
    halfBraidedReverse_word χ hχ u, halfBraidedReverse_word χ hχ v]
  simp only [List.reverse_append, List.map_append, List.prod_append, List.length_append, pow_add,
    halfWordBraidWeight_append, Units.val_mul, Units.coe_prod, smul_mul_smul_comm, smul_smul,
    Fin.getElem_fin]
  congr 1
  ac_rfl

section Homogeneous

variable {Γ : Type*} [AddCommMonoid Γ] (deg : I → Γ)
variable (ψ : AddChar Γ (AddChar Γ R))

omit [DecidableEq I] in
private theorem bicharacter_word_degrees
    (hψ : ∀ i j, ψ (deg i) (deg j) = (χ i j : R)) (u v : List I) :
    ψ (u.map deg).sum (v.map deg).sum =
      ∏ i : Fin u.length, ∏ j : Fin v.length, (χ u[(i : ℕ)] v[(j : ℕ)] : R) := by
  rw [← List.ofFn_getElem_eq_map u deg, List.sum_ofFn,
    ← List.ofFn_getElem_eq_map v deg, List.sum_ofFn]
  have hleft := congrArg (fun f : Additive (AddChar Γ R) =>
    f.toMul (∑ j : Fin v.length, deg v[(j : ℕ)]))
    (map_sum ψ.toAddMonoidHom (fun i : Fin u.length => deg u[(i : ℕ)]) univ)
  simp only [AddChar.toAddMonoidHom_apply, toMul_sum, toMul_ofMul,
    prod_apply] at hleft
  rw [hleft]
  refine Finset.prod_congr rfl fun i _ => ?_
  simpa only [AddChar.toAddMonoidHom_apply, toMul_sum, toMul_ofMul, hψ] using
    congrArg Additive.toMul (map_sum (ψ (deg u[(i : ℕ)])).toAddMonoidHom
      (fun j : Fin v.length => deg v[(j : ℕ)]) univ)

/-- On homogeneous products the braided reversal is antimultiplicative with the braiding
coefficient of the two degrees. The components are specified as homogeneous word spans. -/
theorem halfBraidedReverse_mul_of_mem_wordSpan
    (hψ : ∀ i j, ψ (deg i) (deg j) = (χ i j : R)) {m n : Γ} {x y : H}
    (hx : x ∈ GradedAlgebra.wordSpan R (halfGenerator χ₊ symm₊) deg m)
    (hy : y ∈ GradedAlgebra.wordSpan R (halfGenerator χ₊ symm₊) deg n) :
    halfBraidedReverse χ hχ (x * y) =
      ψ m n • (halfBraidedReverse χ hχ y * halfBraidedReverse χ hχ x) := by
  induction hx using GradedAlgebra.wordSpan_induction with
  | word u hu =>
    induction hy using GradedAlgebra.wordSpan_induction with
    | word v hv =>
      rw [halfBraidedReverse_mul_words, ← bicharacter_word_degrees χ deg ψ hψ u v, hu, hv]
    | zero => simp
    | add y z _ _ hy hz => simp [mul_add, add_mul, smul_add, hy, hz]
    | smul r y _ hy =>
      simp [hy, smul_smul, mul_comm]
  | zero => simp
  | add x z _ _ hx hz => simp [add_mul, mul_add, smul_add, hx, hz]
  | smul r x _ hx =>
    simp [hx, smul_smul, mul_comm]

/-- Reversal preserves every homogeneous span of generator words. -/
theorem halfBraidedReverse_mem_wordSpan {n : Γ} {x : H}
    (hx : x ∈ GradedAlgebra.wordSpan R (halfGenerator χ₊ symm₊) deg n) :
    halfBraidedReverse χ hχ x ∈ GradedAlgebra.wordSpan R (halfGenerator χ₊ symm₊) deg n := by
  induction hx using GradedAlgebra.wordSpan_induction with
  | word u hu =>
    rw [halfBraidedReverse_word]
    exact Submodule.smul_mem _ _ (GradedAlgebra.prod_mem_wordSpan_of_eq (by simpa using hu))
  | zero => simp
  | add _ _ _ _ hx hy => simpa only [map_add] using Submodule.add_mem _ hx hy
  | smul r _ _ hx => simpa only [map_smul] using Submodule.smul_mem _ r hx

end Homogeneous

end Pairing

end TauCeti
