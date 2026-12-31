/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Algebra.FiniteSupport.Basic
public import TauCeti.FieldTheory.FunctionField.Place.Map
public import TauCeti.FieldTheory.FunctionField.Place.Zeros
import TauCeti.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Gauge transformations of determinant orders

A change of frame for a difference system over a field with automorphism `e` modifies
the determinant order by the difference of the gauge orders at the transported and
original places. On a function field these differences sum to zero over every stable
set of places.

## References

* A. Knizel, *Moduli spaces of q-connections and gap probabilities*, IMRN **2016**,
  6921–6954, Definition 1.7 and Remark 1.8 in arXiv:1506.06718v2.
-/

public section

namespace TauCeti.Place

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
  {n : Type*} [Fintype n] [DecidableEq n]

/-- The order of the gauge determinant contributes a discrete difference. -/
theorem ord_det_mapMatrix_mul_mul_nonsing_inv (P : Place K F) (e : F ≃ₐ[K] F)
    (A G : Matrix n n F) (hA : A.det ≠ 0) (hG : G.det ≠ 0) :
    P.ord (e.toRingEquiv.toRingHom.mapMatrix G * A * G⁻¹).det =
      (P.map e.symm).ord G.det + P.ord A.det - P.ord G.det := by
  have hs := (map_ne_zero e).mpr hG
  rw [Matrix.det_mapMatrix_mul_mul_nonsing_inv,
    RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, AlgEquiv.coe_toRingEquiv,
    ord_div _ (mul_ne_zero hs hA) hG, ord_mul _ hs hA,
    ord_map, AlgEquiv.symm_symm]

/-- Gauge invariance for a family of distinct places permuted by transport. -/
theorem finsum_ord_det_mapMatrix_mul_mul_nonsing_inv_of_equiv
    (hF : IsFunctionField K F) (e : F ≃ₐ[K] F)
    {ι : Type*} (p : ι → Place K F) (hp : Function.Injective p) (r : ι ≃ ι)
    (hr : ∀ i, (p i).map e.symm = p (r i)) (A G : Matrix n n F) (hG : G.det ≠ 0) :
    ∑ᶠ i, (p i).ord (e.toRingEquiv.toRingHom.mapMatrix G * A * G⁻¹).det =
      ∑ᶠ i, (p i).ord A.det := by
  by_cases hA : A.det = 0
  · simp [hA]
  have hf (f : F) : Function.HasFiniteSupport fun i ↦ (p i).ord f :=
    (finite_setOf_ord_ne_zero hF f).preimage hp.injOn
  have ht : Function.HasFiniteSupport fun i ↦ (p (r i)).ord G.det :=
    (hf G.det).preimage r.injective.injOn
  simp_rw [ord_det_mapMatrix_mul_mul_nonsing_inv _ e A G hA hG, hr]
  have ha : Function.HasFiniteSupport (fun i ↦ (p (r i)).ord G.det + (p i).ord A.det) :=
    ht.add (hf A.det)
  rw [finsum_sub_distrib ha (hf G.det),
    finsum_add_distrib ht (hf A.det), finsum_comp_equiv r (f := fun i ↦ (p i).ord G.det),
    add_sub_cancel_left]

/-- On any transport-stable set of places the determinant order sum is gauge invariant. -/
theorem finsum_ord_det_mapMatrix_mul_mul_nonsing_inv (hF : IsFunctionField K F) (e : F ≃ₐ[K] F)
    (s : Set (Place K F)) (hs : ∀ P, P ∈ s ↔ P.map e.symm ∈ s)
    (A G : Matrix n n F) (hG : G.det ≠ 0) :
    ∑ᶠ P : s, P.val.ord (e.toRingEquiv.toRingHom.mapMatrix G * A * G⁻¹).det =
      ∑ᶠ P : s, P.val.ord A.det :=
  finsum_ord_det_mapMatrix_mul_mul_nonsing_inv_of_equiv hF e Subtype.val Subtype.val_injective
    ((mapEquiv e.symm).subtypeEquiv (fun P ↦ by rw [mapEquiv_apply, hs P]))
    (fun _ ↦ (mapEquiv_apply _ _).symm) A G hG

end TauCeti.Place
