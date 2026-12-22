/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Place.Gauge
public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
public import TauCeti.FieldTheory.RatFunc.Mobius

/-!
# Determinant orders along dilation orbits

At a rational point `a`, changing frame by a rational matrix `G` adds the order of
its determinant at `q * a` and subtracts the order at `a`. Over any union of orbits
the two contributions cancel, since only finitely many points have nonzero order.

## References

* A. Knizel, *Moduli spaces of q-connections and gap probabilities*, IMRN **2016**,
  6921–6954, Definition 1.7 and Remark 1.8 in arXiv:1506.06718v2.
-/

public section

open TauCeti Polynomial

namespace TauCeti.Place

variable {K : Type*} [Field K]

local notation "P" => fun a : K ↦ adicOfIrreducible (irreducible_X_sub_C a)

/-- The inverse dilation transports the place at `a` to the place at `q * a`. -/
@[simp]
theorem map_adicOfIrreducible_X_sub_C_rescale_symm (q : Kˣ) (a : K) :
    (P a).map (RatFunc.rescale q).symm = P (q * a) := by
  refine ord_X_sub_C_pos_iff.mp ?_
  rw [ord_map, AlgEquiv.symm_symm, map_sub, RatFunc.rescale_X, RatFunc.rescale_C,
    map_mul, ← mul_sub]
  rw [ord_mul _ (by simp) (RatFunc.X_sub_C_ne_zero a), ← RatFunc.algebraMap_eq_C,
    ord_algebraMap, RatFunc.algebraMap_eq_C, ord_adicOfIrreducible_X_sub_C_self]
  norm_num

/-- Substitution by a dilation pulls back the order at a finite rational point. -/
@[simp]
theorem ord_adicOfIrreducible_X_sub_C_rescale (q : Kˣ) (a : K) (f : RatFunc K) :
    (P a).ord (RatFunc.rescale q f) = (P (q * a)).ord f := by
  rw [← map_adicOfIrreducible_X_sub_C_rescale_symm, ord_map, AlgEquiv.symm_symm]

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A rational gauge adds a discrete difference to the order of the determinant. -/
theorem ord_adicOfIrreducible_X_sub_C_det_rescale_gauge (q : Kˣ) (a : K)
    (A G : Matrix n n (RatFunc K)) (hA : A.det ≠ 0) (hG : G.det ≠ 0) :
    (P a).ord ((RatFunc.rescale q).toRingEquiv.toRingHom.mapMatrix G * A * G⁻¹).det =
      (P (q * a)).ord G.det + (P a).ord A.det - (P a).ord G.det := by
  rw [ord_det_mapMatrix_gauge _ _ _ _ hA hG, map_adicOfIrreducible_X_sub_C_rescale_symm]

/-- On any dilation-stable set, in particular on a single orbit, the total determinant
order is unchanged by a rational gauge. -/
theorem finsum_ord_adicOfIrreducible_X_sub_C_det_rescale_gauge (q : Kˣ)
    (s : Set K) (hs : ∀ a : K, a ∈ s ↔ (q : K) * a ∈ s)
    (A G : Matrix n n (RatFunc K)) (hG : G.det ≠ 0) :
    ∑ᶠ a : s, (P a).ord ((RatFunc.rescale q).toRingEquiv.toRingHom.mapMatrix G * A * G⁻¹).det =
      ∑ᶠ a : s, (P a).ord A.det := by
  exact finsum_ord_det_mapMatrix_gauge_of_equiv (IsFunctionField.ratFunc K) (RatFunc.rescale q)
    (fun a : s ↦ P a) (adicOfIrreducible_X_sub_C_injective.comp Subtype.val_injective)
    ((Equiv.mulLeft₀ (q : K) q.ne_zero).subtypeEquiv hs)
    (fun a ↦ map_adicOfIrreducible_X_sub_C_rescale_symm q a) A G hG

end TauCeti.Place
