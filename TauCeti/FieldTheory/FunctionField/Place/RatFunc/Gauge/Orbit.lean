/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Place.Gauge
public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Rescale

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

local notation "P" a => adicOfIrreducible (irreducible_X_sub_C a)

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A rational gauge adds a discrete difference to the order of the determinant. -/
theorem ord_adicOfIrreducible_X_sub_C_det_rescale_mul_mul_nonsing_inv (q : Kˣ) (a : K)
    (A G : Matrix n n (RatFunc K)) (hA : A.det ≠ 0) (hG : G.det ≠ 0) :
    (P (a : K)).ord ((RatFunc.rescale q).toRingEquiv.toRingHom.mapMatrix G * A * G⁻¹).det =
      (P (q * a)).ord G.det + (P (a : K)).ord A.det - (P (a : K)).ord G.det := by
  rw [ord_det_mapMatrix_mul_mul_nonsing_inv _ _ _ _ hA hG,
    map_adicOfIrreducible_X_sub_C_rescale_symm]

/-- On any dilation-stable set, in particular on a single orbit, the total determinant
order is unchanged by a rational gauge. -/
theorem finsum_ord_adicOfIrreducible_X_sub_C_det_rescale_mul_mul_nonsing_inv (q : Kˣ)
    (s : Set K) (hs : ∀ a : K, a ∈ s ↔ (q : K) * a ∈ s)
    (A G : Matrix n n (RatFunc K)) (hG : G.det ≠ 0) :
    ∑ᶠ a : s, (P (a : K)).ord
      ((RatFunc.rescale q).toRingEquiv.toRingHom.mapMatrix G * A * G⁻¹).det =
      ∑ᶠ a : s, (P (a : K)).ord A.det := by
  exact finsum_ord_det_mapMatrix_mul_mul_nonsing_inv_of_equiv
    (IsFunctionField.ratFunc K) (RatFunc.rescale q)
    (fun a : s ↦ P (a : K)) (adicOfIrreducible_X_sub_C_injective.comp Subtype.val_injective)
    ((Equiv.mulLeft₀ (q : K) q.ne_zero).subtypeEquiv hs)
    (fun a ↦ map_adicOfIrreducible_X_sub_C_rescale_symm q a) A G hG

end TauCeti.Place
