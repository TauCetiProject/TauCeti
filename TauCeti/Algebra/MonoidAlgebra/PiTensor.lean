/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RingTheory.Idempotents
public import TauCeti.Algebra.MonoidAlgebra.Augmentation.Basic
public import TauCeti.Algebra.MonoidAlgebra.Center

import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Fintype.BigOperators
import TauCeti.RepresentationTheory.AsAlgebraHom

/-!
# External tensor products in monoid algebras of finite products

For a finite family of monoids `G : ι → Type*` and a commutative semiring `R`,
`MonoidAlgebra.piTensor` sends `x : (i : ι) → MonoidAlgebra R (G i)` to the element of
`MonoidAlgebra R ((i : ι) → G i)` with coefficient `∏ i, (x i).coeff (g i)` at `g`, without
requiring the monoids `G i` to be finite.

## Main declarations
* `MonoidAlgebra.piTensor`, `MonoidAlgebra.coeff_piTensor`, `MonoidAlgebra.piTensor_single`,
  `MonoidAlgebra.piTensor_mul_eq_zero`, `MonoidAlgebra.coeff_piTensor_mulSingle`,
  `MonoidAlgebra.piTensor_mulSingle`, `MonoidAlgebra.augmentation_piTensor`,
  `MonoidAlgebra.piTensor_mem_center`,
  `MonoidAlgebra.mapRingHom_piTensor`, `MonoidAlgebra.centerMapRingHom_piTensor`,
  `MonoidAlgebra.orthogonalIdempotents_piTensor`.
* `Representation.asAlgebraHom_piTensor_mulSingle`,
  `Representation.asAlgebraHom_piTensor_apply_eq_zero`.

## References
* Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
  `647eeedb4f0aad9f7b0068b7d46818b5e505f4fe`, Apache 2.0, Copyright 2026 Anthropic, PBC),
  `src/Lib/General/Groups/CharacterTheory.lean` (`New.piTensorElem`,
  `New.IsCentralProj.piTensorElem`, `New.asAlgebraHom_piTensorElem_mulSingle`,
  `New.piTensorElem_apply_eq_zero`) and `src/Lib/LocalGL/Green/LabelCharacters.lean`
  (`New.tupleIdem`, `New.tupleIdem_orthogonal`).
-/
public section
open scoped BigOperators
namespace MonoidAlgebra
variable {ι R : Type*} [Finite ι] [CommSemiring R] {G : ι → Type*} [∀ i, Monoid (G i)]

/-- The external tensor product sending `x : (i : ι) → R[G i]` to the element of `R[∀ i, G i]`
whose coefficient at `g` is `∏ i, (x i).coeff (g i)`. -/
noncomputable def piTensor :
    ((i : ι) → MonoidAlgebra R (G i)) →* MonoidAlgebra R ((i : ι) → G i) where
  toFun x :=
    let _ := Fintype.ofFinite ι; let _ := Classical.decEq ι
    ofCoeff <| Finsupp.onFinset (Fintype.piFinset fun i ↦ (x i).coeff.support)
      (fun g ↦ ∏ i, (x i).coeff (g i))
      fun g hg ↦ Fintype.mem_piFinset.mpr fun i ↦ Finsupp.mem_support_iff.mpr fun h0 ↦
        hg (Finset.prod_eq_zero (Finset.mem_univ i) h0)
  map_one' := by
    have := Fintype.ofFinite ι; classical
    ext g; simp [MonoidAlgebra.one_def, Finsupp.single_apply, Finset.prod_boole, funext_iff]
  map_mul' x y := by
    let _ : Fintype ι := Fintype.ofFinite ι; classical
    ext g
    simp only [Pi.mul_apply, Finsupp.onFinset_apply, coeff_mul]
    rw [Finsupp.sum_onFinset _ _ _ _ (by simp),
      Finset.sum_congr rfl fun a _ ↦ Finsupp.sum_onFinset _ _ _ _ (by simp)]
    simp only [Finsupp.sum, Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases h : a * b = g
    · subst h; simp [Finset.prod_mul_distrib]
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
      simp only [h, ↓reduceIte]; exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

/-- The coefficient of `piTensor x` at `g` is `∏ i, (x i).coeff (g i)`. -/
@[simp]
theorem coeff_piTensor [Fintype ι] (x : (i : ι) → MonoidAlgebra R (G i)) (g : (i : ι) → G i) :
    (piTensor x).coeff g = ∏ i, (x i).coeff (g i) := by
  simp only [piTensor, MonoidHom.coe_mk, OneHom.coe_mk, coeff_ofCoeff, Finsupp.onFinset_apply]
  exact Finset.prod_congr (by rw [Subsingleton.elim (Fintype.ofFinite ι) ‹Fintype ι›]) fun _ _ ↦ rfl

/-- The external tensor product of single monomials is the single monomial of their product. -/
@[simp]
theorem piTensor_single [Fintype ι] (g : (i : ι) → G i) (r : ι → R) :
    piTensor (fun i ↦ single (g i) (r i)) = single g (∏ i, r i) := by
  classical
  ext h; by_cases hgh : g = h
  · subst hgh; simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hgh
    simp only [coeff_piTensor, coeff_single, Finsupp.single_apply, Ne.symm hgh, ↓reduceIte]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right (Ne.symm hi))

/-- Two external tensor products multiply to zero as soon as one factor product vanishes. -/
theorem piTensor_mul_eq_zero {x y : (i : ι) → MonoidAlgebra R (G i)} (i : ι)
    (h : x i * y i = 0) : piTensor x * piTensor y = 0 := by
  have := Fintype.ofFinite ι; ext g
  rw [← map_mul, coeff_piTensor, coeff_zero]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h])

/-- The coefficient of `piTensor (Pi.mulSingle i a)` at `g` is `a.coeff (g i)` if `g j = 1`
for all `j ≠ i`, and `0` otherwise. -/
theorem coeff_piTensor_mulSingle [DecidableEq ι] (i : ι) (a : MonoidAlgebra R (G i))
    (g : (j : ι) → G j) [Decidable (∀ j, j ≠ i → g j = 1)] :
    (piTensor (Pi.mulSingle i a)).coeff g = if ∀ j, j ≠ i → g j = 1 then a.coeff (g i) else 0 := by
  have := Fintype.ofFinite ι; classical
  rw [coeff_piTensor, Fintype.prod_eq_mul_prod_compl i, Pi.mulSingle_eq_same]
  by_cases h : ∀ j, j ≠ i → g j = 1
  · rw [ite_eq_left h, Finset.prod_eq_one fun j hj ↦ ?_, mul_one]
    have hji : j ≠ i := Finset.notMem_singleton.mp (Finset.mem_compl.mp hj)
    simp [Pi.mulSingle_eq_of_ne hji, h j hji, one_def]
  · rw [ite_eq_right h]
    push Not at h
    rcases h with ⟨j, hji, hgj⟩
    rw [Finset.prod_eq_zero (Finset.mem_compl.mpr (Finset.notMem_singleton.mpr hji)), mul_zero]
    simp [Pi.mulSingle_eq_of_ne hji, hgj, one_def]

/-- Inserting `a ∈ R[G i]` into slot `i` of `piTensor` equals `mapDomain (Pi.mulSingle i) a`. -/
theorem piTensor_mulSingle [DecidableEq ι] (i : ι) (a : MonoidAlgebra R (G i)) :
    piTensor (Pi.mulSingle i a) = mapDomain (Pi.mulSingle i) a := by
  classical
  ext g
  rw [coeff_piTensor_mulSingle, coeff_mapDomain]
  by_cases h : ∀ j, j ≠ i → g j = 1
  · rw [ite_eq_left h]
    have hg : Pi.mulSingle i (g i) = g := funext fun j ↦ by
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji, h j hji]
    rw [← hg, Finsupp.mapDomain_apply_of_injective (Pi.mulSingle_injective i),
      Pi.mulSingle_eq_same]
  · rw [ite_eq_right h, Finsupp.mapDomain_of_notMem_range]
    rintro ⟨s, rfl⟩
    exact h fun j hji ↦ Pi.mulSingle_eq_of_ne hji s

/-- The augmentation of an external tensor product is the product of the augmentations. -/
@[simp]
theorem augmentation_piTensor [Fintype ι] (x : (i : ι) → MonoidAlgebra R (G i)) :
    augmentation R ((i : ι) → G i) (piTensor x) = ∏ i, augmentation R (G i) (x i) := by
  classical
  simp only [augmentation_eq_sum_coeff, Finset.prod_univ_sum]
  refine (Finset.sum_subset (fun g hg ↦ ?_) fun g _ hg ↦ Finsupp.notMem_support_iff.1 hg).trans
    (Finset.sum_congr rfl fun g _ ↦ coeff_piTensor x g)
  refine Fintype.mem_piFinset.2 fun i ↦ Finsupp.mem_support_iff.2 fun h0 ↦ ?_
  refine Finsupp.mem_support_iff.1 hg ?_
  rw [coeff_piTensor]
  exact Finset.prod_eq_zero (Finset.mem_univ i) h0

/-- The external tensor product of central elements is central in `R[∀ i, G i]`. -/
theorem piTensor_mem_center {x : (i : ι) → MonoidAlgebra R (G i)}
    (hx : ∀ i, x i ∈ Subalgebra.center R (MonoidAlgebra R (G i))) :
    piTensor x ∈ Subalgebra.center R (MonoidAlgebra R ((i : ι) → G i)) := by
  have := Fintype.ofFinite ι; rw [Subalgebra.mem_center_iff]; intro y
  induction y using MonoidAlgebra.induction_linear with
  | zero => simp
  | add y z hy hz => rw [add_mul, mul_add, hy, hz]
  | single g r =>
    have hsingle : single g r = r • piTensor (fun i ↦ single (g i) (1 : R)) := by
      simp [piTensor_single, smul_single]
    rw [hsingle, smul_mul_assoc, mul_smul_comm, ← map_mul, ← map_mul]
    congr 2; funext i; exact (Subalgebra.mem_center_iff.mp (hx i)) (single (g i) 1)

/-- Coefficient base change (`mapRingHom`) commutes with `piTensor`. -/
theorem mapRingHom_piTensor {S : Type*} [CommSemiring S] (f : R →+* S)
    (x : (i : ι) → MonoidAlgebra R (G i)) :
    mapRingHom ((i : ι) → G i) f (piTensor x) =
      piTensor fun i ↦ mapRingHom (G i) f (x i) := by
  have := Fintype.ofFinite ι; ext g; simp [map_prod]

/-- Coefficient base change on centers (`centerMapRingHom`) commutes with `piTensor`. -/
theorem centerMapRingHom_piTensor {S : Type*} [CommSemiring S] (f : R →+* S)
    (x : (i : ι) → Subalgebra.center R (MonoidAlgebra R (G i))) :
    (centerMapRingHom ((i : ι) → G i) f ⟨piTensor fun i ↦ (x i : MonoidAlgebra R (G i)),
      piTensor_mem_center fun i ↦ (x i).property⟩ : MonoidAlgebra S ((i : ι) → G i)) =
      piTensor fun i ↦ (centerMapRingHom (G i) f (x i) : MonoidAlgebra S (G i)) := by
  simpa using mapRingHom_piTensor f fun i ↦ (x i : MonoidAlgebra R (G i))

/-- External tensor products of orthogonal idempotent families are orthogonal idempotents. -/
theorem orthogonalIdempotents_piTensor {κ : ι → Type*}
    {e : ∀ i, κ i → MonoidAlgebra R (G i)} (he : ∀ i, OrthogonalIdempotents (e i)) :
    OrthogonalIdempotents (fun c : (i : ι) → κ i ↦ piTensor (fun i ↦ e i (c i))) where
  idem c := IsIdempotentElem.map (f := piTensor) (e := fun i ↦ e i (c i))
    (funext fun i ↦ (he i).idem (c i))
  ortho {c d} hcd := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hcd
    exact piTensor_mul_eq_zero i ((he i).ortho hi)

end MonoidAlgebra
namespace Representation

variable {ι R : Type*} [Finite ι] [DecidableEq ι] [CommSemiring R]
  {G : ι → Type*} [∀ i, Monoid (G i)] {V : Type*} [AddCommMonoid V] [Module R V]

/-- `piTensor (Pi.mulSingle i a)` acts in `ρ` as `a` acts in `ρ` restricted to `G i`. -/
theorem asAlgebraHom_piTensor_mulSingle (ρ : Representation R ((i : ι) → G i) V) (i : ι)
    (a : MonoidAlgebra R (G i)) :
    ρ.asAlgebraHom (MonoidAlgebra.piTensor (Pi.mulSingle i a)) =
      Representation.asAlgebraHom (ρ.comp (MonoidHom.mulSingle G i)) a := by
  rw [MonoidAlgebra.piTensor_mulSingle]
  exact Representation.asAlgebraHom_mapDomain ρ (MonoidHom.mulSingle G i) a

/-- If `x i` annihilates `v` in `ρ` restricted to `G i`, then `piTensor x` annihilates `v`. -/
theorem asAlgebraHom_piTensor_apply_eq_zero (ρ : Representation R ((i : ι) → G i) V)
    {x : (i : ι) → MonoidAlgebra R (G i)} {v : V} (i : ι)
    (hv : Representation.asAlgebraHom (ρ.comp (MonoidHom.mulSingle G i)) (x i) v = 0) :
    ρ.asAlgebraHom (MonoidAlgebra.piTensor x) v = 0 := by
  have hsplit : x = Function.update x i 1 * Pi.mulSingle i (x i) := funext fun j ↦ by
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]
  rw [hsplit, map_mul, map_mul, mul_apply_eq_comp, asAlgebraHom_piTensor_mulSingle, hv, map_zero]

end Representation
