/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.DedekindDomain.SInteger

import Mathlib.LinearAlgebra.Matrix.Dual
import TauCeti.NumberTheory.DiophantineApproximation.Subspace.AffineProd
import TauCeti.NumberTheory.DiophantineApproximation.Subspace.Vojta

/-!
# A proper-subspace cover for S-unit equations

The coordinate projections together with the weighted equation form are in general position
when every coefficient is nonzero. At a solution of the equation with right-hand side one,
the extra approximation factor at a place is the reciprocal of the local sup norm. The product
of these sup norms at the infinite places and at the finite places in S is the projective height.
The coordinate numerators cancel by the S-unit product formula. Vojta's Subspace Theorem then
gives a proper-subspace cover, which supplies linear relations for the induction on the number
of variables in the S-unit equation.

## References

* E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Theorems 7.2.9 and 7.4.2.
-/

public section

open Finset Height IsDedekindDomain Module _root_.NumberField

namespace TauCeti.NumberField

variable {K ι : Type*} [Field K] [Fintype ι]

private theorem isGeneralPosition_weightedEquationForms [DecidableEq ι]
    (a : ι → K) (ha : ∀ i, a i ≠ 0) :
    Dual.IsGeneralPosition
      (fun o : Option ι ↦ o.elim (dotProductEquiv K ι a) LinearMap.proj) := by
  classical
  rw [Dual.isGeneralPosition_iff]
  intro B hB
  rw [linearIndepOn_iff'']
  intro t g ht hg hsum i hi
  -- A missing projection gives a coordinate where only the sum form can contribute.
  have hcard : #t < #(univ : Finset (Option ι)) :=
    ((card_le_card (coe_subset.mp ht)).trans hB).trans_lt (by simp [Fintype.card_option])
  obtain ⟨o, -, ho⟩ := exists_mem_notMem_of_card_lt_card hcard
  have hrel (j : ι) : g none * a j + g (some j) = 0 := by
    have hall : ∑ k : Option ι, g k • k.elim (dotProductEquiv K ι a) LinearMap.proj = 0 := by
      rwa [← sum_subset (subset_univ t) (fun k _ hk ↦ by rw [hg k hk, zero_smul])]
    have h := congrArg (fun l : Dual K (ι → K) ↦ l (Pi.single j 1)) hall
    simpa [Fintype.sum_option, LinearMap.sum_apply, dotProduct, Pi.single_apply, mul_ite] using h
  have hnone : g none = 0 := by
    cases o with
    | none => exact hg none ho
    | some j =>
        have h := hrel j
        rw [hg _ ho, add_zero] at h
        exact (mul_eq_zero.mp h).resolve_right (ha j)
  cases i with
  | none => exact hnone
  | some j => simpa [hnone] using hrel j

variable [NumberField K]

-- The added form has value one, so it contributes one additional power of the height.
private theorem generalProd_eq_approxProd_div_of_eq_one [DecidableEq (FinitePlace K)]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (l : Dual K (ι → K)) {x : ι → K}
    (hx : (S : Set (HeightOneSpectrum (𝓞 K))).IsPrimitive x) (hl : l x = 1) :
    generalProd univ (S.image FinitePlace.mk) id (fun _ ↦ univ)
        (fun _ (o : Option ι) ↦ o.elim l LinearMap.proj) x =
      approxProd univ (S.image FinitePlace.mk) id (fun _ ↦ LinearMap.proj) x / mulHeight x := by
  rw [mulHeight_eq_prod_of_isPrimitive S hx]
  simp only [generalProd_def, approxProd_def, id_eq, Algebra.algebraMap_self_apply,
    Fintype.prod_option, Option.elim_none, Option.elim_some, hl, map_one,
    FinitePlace.coe_apply, InfinitePlace.coe_apply, mul_pow, div_pow, one_pow, prod_mul_distrib,
    prod_div_distrib, prod_const_one, prod_image FinitePlace.mk_injective.injOn]
  ring

/-- Over a number field, the solutions of a weighted equation with right-hand side one in S-units
lie in finitely many proper linear subspaces when there are at least two variables and all
coefficients are nonzero. The set `S` consists of the allowed finite places. -/
theorem exists_finset_submodule_of_sum_mul_unit_eq_one [Nontrivial ι]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (a : ι → K) (ha : ∀ i, a i ≠ 0) :
    ∃ T : Finset (Submodule K (ι → K)), (∀ W ∈ T, W ≠ ⊤) ∧
      ∀ x : ι → Kˣ, (∀ i, x i ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K) →
        ∑ i, a i * (x i : K) = 1 → ∃ W ∈ T, (fun i ↦ (x i : K)) ∈ W := by
  classical
  let l := dotProductEquiv K ι a
  have hgeneral : Dual.IsGeneralPosition
      (fun o : (univ : Finset (Option ι)) ↦ o.val.elim l LinearMap.proj) :=
    Dual.isGeneralPosition_subtype_iff.mpr fun B _ hB ↦
      (isGeneralPosition_weightedEquationForms a ha).linearIndepOn hB
  have hid {v : AbsoluteValue K ℝ} : (id v).LiesOver v := ⟨by ext; simp⟩
  obtain ⟨T, hT, hcover⟩ :=
    exists_finset_submodule_of_generalProd_le univ (S.image FinitePlace.mk) id
      (fun _ _ ↦ hid) (fun _ _ ↦ hid) (fun _ ↦ univ)
      (fun _ (o : Option ι) ↦ o.elim l LinearMap.proj) (fun _ _ ↦ hgeneral) (fun _ _ ↦ hgeneral)
      (zero_lt_one (α := ℝ))
  refine ⟨T, hT, fun x hx hsum ↦ ?_⟩
  let y : ι → K := fun i ↦ x i
  obtain ⟨i⟩ := (inferInstance : Nonempty ι)
  have hy : y ≠ 0 := fun h ↦ (x i).ne_zero (congrFun h i)
  have hprim : (S : Set (HeightOneSpectrum (𝓞 K))).IsPrimitive y :=
    (Set.isPrimitive_iff_finitePlace _ hy).mpr fun v hv ↦ by
      have hval (j : ι) : FinitePlace.mk v (y j) = 1 :=
        (Set.mem_unit_iff_finitePlace _ _).mp (hx j) v hv
      simp only [hval, ciSup_const]
  have hunit : ∏ i, x i ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K :=
    Subgroup.prod_mem _ fun i _ ↦ hx i
  have haffine : affineProd S id (fun _ ↦ LinearMap.proj) y = 1 := by
    simpa only [affineProd_def, id_eq, Algebra.algebraMap_self_apply, LinearMap.proj_apply,
      Units.coe_prod, y, InfinitePlace.coe_apply, FinitePlace.coe_apply, map_prod] using
      prod_abs_eq_one_of_mem_unit S hunit
  have hheight := mulHeight_pos y
  have hcoord : approxProd univ (S.image FinitePlace.mk) id (fun _ ↦ LinearMap.proj) y =
      (mulHeight y ^ Fintype.card ι)⁻¹ := by
    have h := affineProd_eq_approxProd_mul_mulHeight_pow S id (fun _ ↦ LinearMap.proj) hprim
    exact eq_inv_of_mul_eq_one_left (h.symm.trans haffine)
  refine hcover y hy ?_
  rw [generalProd_eq_approxProd_div_of_eq_one S l hprim (by simpa [l, y, dotProduct] using hsum),
    hcoord, sub_eq_add_neg, Real.rpow_add hheight, Real.rpow_neg_one, Real.rpow_neg hheight.le,
    Real.rpow_natCast, div_eq_mul_inv]

end TauCeti.NumberField
