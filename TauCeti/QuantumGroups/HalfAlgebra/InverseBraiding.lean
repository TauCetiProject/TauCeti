/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.BigOperators.Group.List
public import TauCeti.QuantumGroups.HalfAlgebra.Grading

import TauCeti.Algebra.Star.BigOperators
import TauCeti.Algebra.Star.Free
import TauCeti.Data.List.OfFn
import TauCeti.LinearAlgebra.FreeAlgebra
import TauCeti.QuantumGroups.HalfAlgebra.WordPairing

/-!
# Inverting the braiding on Lusztig's half

For a matrix `χ` of units in the coefficient ring, reversing the second word in Lusztig's
pairing and inverting `χ` changes the pairing by a unit depending only on the first word.
In the word formula, reversing the target positions interchanges inversions and noninversions,
so the factor relating the two forms is the product of `χ` over the increasing pairs of positions
of the first word. For symmetric `χ`, the forms have the same radical. Thus the halves for the two
braidings have a canonical algebra equivalence carrying each generator to itself. It preserves
the multidegree, so it is also a homomorphism of graded algebras (`TauCeti.halfEquivInvGraded`).
It exchanges the kernels of the left and the right skew derivatives, and the derivatives themselves
up to a scaling (`TauCeti.halfRemove_halfEquivInv`, `TauCeti.halfRemoveRight_halfEquivInv`).
This allows both braidings to be used on the same quotient in the pairing of the positive and
negative halves.

The form is that of G. Lusztig, *Introduction to Quantum Groups*, §1.2. The comparison uses
the permutation formula `TauCeti.freePairing_prod_ofFn_prod_ofFn`.
-/

public section

noncomputable section

namespace TauCeti

open FreeAlgebra Finset

section Semiring

variable {R I : Type*} [CommSemiring R] [DecidableEq I] (χ : I → I → Rˣ)

private theorem freePairing_prod_ofFn_inv_rev {n : ℕ} (i j : Fin n → I) :
    freePairing (fun a b => (χ a b : R)) (List.ofFn fun a => ι R (i a)).prod
        (List.ofFn fun b => ι R (j b)).prod =
      (↑(∏ p ∈ (univ.filter fun p : Fin n × Fin n => p.1 < p.2), χ (i p.1) (i p.2)) : R) *
        freePairing (fun a b => (↑((χ a b)⁻¹) : R)) (List.ofFn fun a => ι R (i a)).prod
          (List.ofFn fun b => ι R (j b.rev)).prod := by
  simp only [freePairing_prod_ofFn_prod_ofFn, sum_filter, mul_sum, mul_ite, mul_zero]
  conv_rhs => rw [← Equiv.sum_comp (Equiv.mulLeft (Fin.revPerm : Equiv.Perm (Fin n)))]
  apply sum_congr rfl
  intro w _
  simp only [Equiv.coe_mulLeft, Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.rev_rev]
  congr 1
  simp only [← Units.coe_prod, ← Units.val_mul]
  apply congrArg ((↑) : Rˣ → R)
  have hw : univ.inversions (Fin.revPerm * w : Equiv.Perm (Fin n)) =
      (univ.filter fun p : Fin n × Fin n => p.1 < p.2) \ univ.inversions w := by
    have hrev : ((Fin.revPerm * w : Equiv.Perm (Fin n)) : Fin n → Fin n) = Fin.rev ∘ w :=
      funext fun a => by simp only [Equiv.Perm.mul_apply, Fin.revPerm_apply, Function.comp_apply]
    rw [hrev, inversions_comp_strictAnti w.injective.injOn (fun _ _ h => Fin.rev_lt_rev.mpr h),
      univ_product_univ]
  have hsub : univ.inversions w ⊆ (univ.filter fun p : Fin n × Fin n => p.1 < p.2) := by
    simpa only [univ_product_univ] using univ.inversions_subset_filter_lt (w : Fin n → Fin n)
  rw [hw, prod_inv_distrib, ← div_eq_mul_inv, prod_sdiff_eq_div hsub, div_div_cancel]

/-- Inverting the braiding and reversing the second argument relates the two forms by the
product of the original braiding coefficients over the increasing pairs of positions of the
first word. -/
theorem freePairing_prod_ofFn_eq_mul_freePairing_inv_star {n : ℕ}
    (i : Fin n → I) (z : FreeAlgebra R I) :
    freePairing (fun a b => (χ a b : R)) (List.ofFn fun a => ι R (i a)).prod z =
      (↑(∏ p ∈ (univ.filter fun p : Fin n × Fin n => p.1 < p.2), χ (i p.1) (i p.2)) : R) *
        freePairing (fun a b => (↑((χ a b)⁻¹) : R)) (List.ofFn fun a => ι R (i a)).prod
          (star z) := by
  let word := (List.ofFn fun a => ι R (i a)).prod
  let reversal := (MulOpposite.opLinearEquiv R).symm.toLinearMap ∘ₗ
    (FreeAlgebra.starHom (R := R) (X := I)).toLinearMap
  have reversal_apply (x : FreeAlgebra R I) : reversal x = star x := by simp [reversal]
  let weight : R := ↑(∏ p ∈ (univ.filter fun p : Fin n × Fin n => p.1 < p.2), χ (i p.1) (i p.2))
  suffices h : freePairing (fun a b => (χ a b : R)) word =
      weight • (freePairing (fun a b => (↑((χ a b)⁻¹) : R)) word).comp reversal by
    simpa only [word, weight, LinearMap.smul_apply, LinearMap.comp_apply, reversal_apply,
      smul_eq_mul] using LinearMap.congr_fun h z
  apply (FreeAlgebra.basisFreeMonoid R I).ext
  intro w
  simp only [basisFreeMonoid_apply, LinearMap.smul_apply, LinearMap.comp_apply, reversal_apply,
    smul_eq_mul, word, weight]
  rw [← List.ofFn_getElem_eq_map]
  simp only [star_list_prod, List.map_ofFn, star_ι, List.reverse_ofFn, Function.comp_def]
  let j : Fin w.toList.length → I := fun b => w.toList[(b : ℕ)]
  by_cases hn : n = w.toList.length
  · subst n
    exact freePairing_prod_ofFn_inv_rev χ i j
  · rw [freePairing_prod_ofFn_prod_ofFn_eq_zero_of_ne_length _ hn,
      freePairing_prod_ofFn_prod_ofFn_eq_zero_of_ne_length _ hn, mul_zero]

/-- Inverting the braiding and reversing the second argument relates the two forms, with the first
argument a word given as a list, by the braiding weight `List.pairProd` of the word. -/
theorem freePairing_list_prod_eq_mul_freePairing_inv_star (w : List I) (z : FreeAlgebra R I) :
    freePairing (fun a b => (χ a b : R)) (w.map (ι R)).prod z =
      ↑(w.pairProd χ) *
        freePairing (fun a b => (↑((χ a b)⁻¹) : R)) (w.map (ι R)).prod (star z) := by
  have h := freePairing_prod_ofFn_eq_mul_freePairing_inv_star χ (fun a : Fin w.length => w[a]) z
  simp only [Fin.getElem_fin, List.ofFn_getElem_eq_map] at h
  rw [h, List.pairProd_eq_prod_prod_Ioi, Finset.prod_filter, Fintype.prod_prod_type]
  simp only [← Finset.prod_filter, Finset.filter_lt_eq_Ioi, Fin.getElem_fin]

omit χ in
/-- The forms for a braiding and for its pointwise inverse on a word, with the second argument
reversed. This is `TauCeti.freePairing_list_prod_eq_mul_freePairing_inv_star` for a braiding with
values in the ring. -/
theorem freePairing_list_prod_eq_mul_freePairing_star {χ χ' : I → I → R}
    (hinv : ∀ i j, χ' i j * χ i j = 1) (w : List I) (y : FreeAlgebra R I) :
    freePairing χ (w.map (ι R)).prod y =
      w.pairProd χ * freePairing χ' (w.map (ι R)).prod (star y) := by
  -- `χ` consists of units with inverses `χ'`.
  obtain ⟨u, rfl, rfl⟩ : ∃ u : I → I → Rˣ, (fun i j => ↑(u i j)) = χ ∧
      (fun i j => ↑(u i j)⁻¹) = χ' :=
    ⟨fun i j => ⟨χ i j, χ' i j, by rw [mul_comm, hinv], hinv i j⟩, rfl, rfl⟩
  rw [freePairing_list_prod_eq_mul_freePairing_inv_star]
  -- `Units.coeHom R` is the coercion `Rˣ → R`, by definition
  exact congrArg (· * _) (map_list_pairProd (Units.coeHom R) u w)

private theorem halfRadical_inv_le (hχ : ∀ i j, χ i j = χ j i) :
    halfRadical (fun i j => (↑((χ i j)⁻¹) : R)) ≤ halfRadical (fun i j => (χ i j : R)) := by
  have hχ' : ∀ i j, (↑((χ i j)⁻¹) : R) = ↑((χ j i)⁻¹) := fun i j => by rw [hχ i j]
  intro x hx
  have hx' := (star_mem_halfRadical_iff hχ').2 hx
  rw [mem_halfRadical_iff_right hχ'] at hx'
  rw [mem_halfRadical_iff_right fun i j => congrArg ((↑) : Rˣ → R) (hχ i j)]
  suffices h : LinearMap.flip (freePairing (fun i j => (χ i j : R))) x = 0 by
    intro z
    exact LinearMap.congr_fun h z
  apply (FreeAlgebra.basisFreeMonoid R I).ext
  intro w
  simp only [basisFreeMonoid_apply, LinearMap.flip_apply, LinearMap.zero_apply]
  rw [← List.ofFn_getElem_eq_map, freePairing_prod_ofFn_eq_mul_freePairing_inv_star, hx', mul_zero]

/-- Inverting a symmetric matrix of braiding units leaves the radical of Lusztig's form
unchanged. -/
theorem halfRadical_inv (hχ : ∀ i j, χ i j = χ j i) :
    halfRadical (fun i j => (↑((χ i j)⁻¹) : R)) = halfRadical (fun i j => (χ i j : R)) := by
  refine le_antisymm (halfRadical_inv_le χ hχ) ?_
  simpa only [inv_inv] using halfRadical_inv_le (fun i j => (χ i j)⁻¹)
    (fun i j => congrArg Inv.inv (hχ i j))

/-- The radical of Lusztig's form is unchanged when a symmetric braiding is replaced by its
pointwise inverse, given as a second matrix `χ'` with `χ' i j * χ i j = 1`. -/
theorem halfRadical_eq_of_mul_eq_one {χ χ' : I → I → R} (hχ : ∀ i j, χ i j = χ j i)
    (hinv : ∀ i j, χ' i j * χ i j = 1) : halfRadical χ' = halfRadical χ :=
  halfRadical_inv (fun i j => ⟨χ i j, χ' i j, by rw [mul_comm, hinv], hinv i j⟩)
    fun i j => Units.ext (hχ i j)

end Semiring

variable {K I : Type*} [CommRing K] [DecidableEq I] {χ χ' : I → I → K}
  (hχ : ∀ i j, χ i j = χ j i) (hχ' : ∀ i j, χ' i j = χ' j i) (hinv : ∀ i j, χ' i j * χ i j = 1)

/-- The canonical equivalence between the halves for a symmetric braiding `χ` and its pointwise
inverse `χ'`, acting as the identity on free-algebra representatives. -/
def halfEquivInv : Half χ hχ ≃ₐ[K] Half χ' hχ' :=
  Ideal.quotientEquivAlgOfEq K <| Ideal.ext fun x => by
    simp only [mem_halfIdeal, halfRadical_eq_of_mul_eq_one hχ hinv]

/-- The equivalence carries the class of each free-algebra element to its class for the inverse
braiding. -/
@[simp]
theorem halfEquivInv_halfMk (x : FreeAlgebra K I) :
    halfEquivInv hχ hχ' hinv (halfMk χ hχ x) = halfMk χ' hχ' x := by
  simp only [halfEquivInv, halfMk_def, Ideal.Quotient.mkₐ_eq_mk, Ideal.quotientEquivAlgOfEq_mk]

/-- The comparison identifies the two sets of simple generators. -/
@[simp]
theorem halfEquivInv_generator (i : I) :
    halfEquivInv hχ hχ' hinv (halfGenerator χ hχ i) = halfGenerator χ' hχ' i := by
  simpa only [halfMk_ι] using halfEquivInv_halfMk hχ hχ' hinv (ι K i)

/-- The inverse comparison also carries each representative to its own class. -/
@[simp]
theorem halfEquivInv_symm_halfMk (x : FreeAlgebra K I) :
    (halfEquivInv hχ hχ' hinv).symm (halfMk χ' hχ' x) = halfMk χ hχ x := by
  rw [AlgEquiv.symm_apply_eq, halfEquivInv_halfMk]

/-- The inverse comparison fixes the simple generators. -/
@[simp]
theorem halfEquivInv_symm_generator (i : I) :
    (halfEquivInv hχ hχ' hinv).symm (halfGenerator χ' hχ' i) = halfGenerator χ hχ i := by
  simpa only [halfMk_ι] using halfEquivInv_symm_halfMk hχ hχ' hinv (ι K i)

/-- The comparison of the halves for `χ` and its inverse preserves the multidegree. -/
theorem halfEquivInv_mem_halfGradedPiece {ν : I →₀ ℕ} {x : Half χ hχ}
    (hx : x ∈ halfGradedPiece χ hχ ν) : halfEquivInv hχ hχ' hinv x ∈ halfGradedPiece χ' hχ' ν := by
  obtain ⟨a, ha, rfl⟩ := (mem_halfGradedPiece_iff _ _).mp hx
  exact (mem_halfGradedPiece_iff _ _).mpr ⟨a, ha, (halfEquivInv_halfMk hχ hχ' hinv a).symm⟩

/-- The inverse comparison of the halves also preserves the multidegree. -/
theorem halfEquivInv_symm_mem_halfGradedPiece {ν : I →₀ ℕ} {x : Half χ' hχ'}
    (hx : x ∈ halfGradedPiece χ' hχ' ν) :
    (halfEquivInv hχ hχ' hinv).symm x ∈ halfGradedPiece χ hχ ν := by
  obtain ⟨a, ha, rfl⟩ := (mem_halfGradedPiece_iff _ _).mp hx
  exact (mem_halfGradedPiece_iff _ _).mpr ⟨a, ha, (halfEquivInv_symm_halfMk hχ hχ' hinv a).symm⟩

/-- The comparison of the halves for `χ` and its inverse, as a homomorphism of graded algebras. -/
def halfEquivInvGraded : halfGradedPiece χ hχ →ₐᵍ[K] halfGradedPiece χ' hχ' where
  toAlgHom := (halfEquivInv hχ hχ' hinv).toAlgHom
  map_mem := halfEquivInv_mem_halfGradedPiece hχ hχ' hinv

/-- The graded comparison of the halves is the comparison `halfEquivInv`. -/
@[simp]
theorem halfEquivInvGraded_apply (x : Half χ hχ) :
    halfEquivInvGraded hχ hχ' hinv x = halfEquivInv hχ hχ' hinv x := (rfl)

/-- **The comparison of the halves exchanges the two skew derivatives**, up to a scaling: with `e`
the comparison and `L'ᵢ`, `R'ᵢ` the skew derivatives for `χ'`, one has `R'ᵢ (e x) = S'ᵢ (e (Lᵢ x))`
for the scaling `S'ᵢ : θⱼ ↦ χ' i j θⱼ`. -/
theorem halfRemoveRight_halfEquivInv (i : I) (x : Half χ hχ) :
    halfRemoveRight χ' hχ' i (halfEquivInv hχ hχ' hinv x) =
      halfScale χ' hχ' (χ' i) (halfEquivInv hχ hχ' hinv (halfRemove χ hχ i x)) := by
  obtain ⟨x, rfl⟩ := halfMk_surjective χ hχ x
  rw [halfEquivInv_halfMk, halfRemoveRight_halfMk, halfRemove_halfMk, halfEquivInv_halfMk,
    halfScale_halfMk,
    freeRemoveRight_eq_diagScale_freeRemove fun j => (mul_comm _ _).trans (hinv i j)]

/-- **The comparison of the halves exchanges the two skew derivatives**, up to a scaling: with `e`
the comparison and `L'ᵢ`, `R'ᵢ` the skew derivatives for `χ'`, one has `L'ᵢ (e x) = S'ᵢ (e (Rᵢ x))`
for the scaling `S'ᵢ : θⱼ ↦ χ' i j θⱼ`. -/
theorem halfRemove_halfEquivInv (i : I) (x : Half χ hχ) :
    halfRemove χ' hχ' i (halfEquivInv hχ hχ' hinv x) =
      halfScale χ' hχ' (χ' i) (halfEquivInv hχ hχ' hinv (halfRemoveRight χ hχ i x)) := by
  obtain ⟨x, rfl⟩ := halfMk_surjective χ hχ x
  rw [halfEquivInv_halfMk, halfRemove_halfMk, halfRemoveRight_halfMk, halfEquivInv_halfMk,
    halfScale_halfMk,
    freeRemove_eq_diagScale_freeRemoveRight fun j => (mul_comm _ _).trans (hinv i j)]

private theorem halfScale_halfEquivInv_eq_zero_iff (i : I) (x : Half χ hχ) :
    halfScale χ' hχ' (χ' i) (halfEquivInv hχ hχ' hinv x) = 0 ↔ x = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, map_zero, map_zero]⟩
  have h' := congrArg (halfScale χ' hχ' (χ i)) h
  rw [← AlgHom.comp_apply, halfScale_comp_halfScale, mul_comm,
    show χ' i * χ i = 1 from funext (hinv i), halfScale_one, AlgHom.id_apply, map_zero] at h'
  exact (map_eq_zero_iff _ (halfEquivInv hχ hχ' hinv).injective).1 h'

/-- The comparison of the halves carries the kernel of the left skew derivative for `χ` onto the
kernel of the right skew derivative for `χ'`. -/
@[simp]
theorem halfRemoveRight_halfEquivInv_eq_zero_iff (i : I) (x : Half χ hχ) :
    halfRemoveRight χ' hχ' i (halfEquivInv hχ hχ' hinv x) = 0 ↔ halfRemove χ hχ i x = 0 := by
  rw [halfRemoveRight_halfEquivInv, halfScale_halfEquivInv_eq_zero_iff]

/-- The comparison of the halves carries the kernel of the right skew derivative for `χ` onto the
kernel of the left skew derivative for `χ'`. -/
@[simp]
theorem halfRemove_halfEquivInv_eq_zero_iff (i : I) (x : Half χ hχ) :
    halfRemove χ' hχ' i (halfEquivInv hχ hχ' hinv x) = 0 ↔ halfRemoveRight χ hχ i x = 0 := by
  rw [halfRemove_halfEquivInv, halfScale_halfEquivInv_eq_zero_iff]

/-- The comparison of the halves preserves the augmentation. -/
@[simp]
theorem halfAugmentation_halfEquivInv (x : Half χ hχ) :
    halfAugmentation χ' hχ' (halfEquivInv hχ hχ' hinv x) = halfAugmentation χ hχ x := by
  obtain ⟨x, rfl⟩ := halfMk_surjective χ hχ x
  simp [halfAugmentation_halfMk]

end TauCeti
