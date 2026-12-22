/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Algebra.FiniteSupport.Basic
public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
public import TauCeti.FieldTheory.RatFunc.Mobius
import TauCeti.FieldTheory.FunctionField.Place.Map
import TauCeti.FieldTheory.FunctionField.Place.Zeros
import TauCeti.FieldTheory.FunctionField.Basic
import TauCeti.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Determinant orders along dilation orbits

At a rational point `a`, changing frame by a rational matrix `G` adds the order of
its determinant at `q * a` and subtracts the order at `a`. Over any union of orbits
the two contributions cancel, since only finitely many points have nonzero order.
-/

public section

open TauCeti Polynomial

namespace TauCeti.Place

variable {K : Type*} [Field K]

local notation "P" => fun a : K ↦ adicOfIrreducible (irreducible_X_sub_C a)

/-- Substitution by a dilation pulls back the order at a finite rational point. -/
theorem ord_adicOfIrreducible_X_sub_C_rescale (q : Kˣ) (a : K) (f : RatFunc K) :
    (P a).ord (RatFunc.rescale q f) = (P (q * a)).ord f := by
  have he : (P a).map (RatFunc.rescale q).symm = P (q * a) := by
    refine ord_X_sub_C_pos_iff.mp ?_
    rw [ord_map, AlgEquiv.symm_symm, map_sub, RatFunc.rescale_X, RatFunc.rescale_C,
      map_mul, ← mul_sub]
    rw [ord_mul _ (by simp) (RatFunc.X_sub_C_ne_zero a), ← RatFunc.algebraMap_eq_C,
      ord_algebraMap, RatFunc.algebraMap_eq_C, ord_adicOfIrreducible_X_sub_C_self]
    norm_num
  rw [← he, ord_map, AlgEquiv.symm_symm]

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A rational gauge adds a discrete difference to the order of the determinant. -/
theorem ord_adicOfIrreducible_X_sub_C_det_rescale_gauge (q : Kˣ) (a : K)
    (A G : Matrix n n (RatFunc K)) (hA : A.det ≠ 0) (hG : G.det ≠ 0) :
    (P a).ord ((RatFunc.rescale q).toRingEquiv.toRingHom.mapMatrix G * A * G⁻¹).det =
      (P (q * a)).ord G.det + (P a).ord A.det - (P a).ord G.det := by
  rw [Matrix.det_mapMatrix_mul_mul_nonsing_inv]
  change (P a).ord (RatFunc.rescale q G.det * A.det / G.det) = _
  have hs := (map_ne_zero (RatFunc.rescale q)).mpr hG
  rw [ord_div _ (mul_ne_zero hs hA) hG, ord_mul _ hs hA, ord_adicOfIrreducible_X_sub_C_rescale]

/-- On any dilation-stable set, in particular on a single orbit, the total determinant
order is unchanged by a rational gauge. -/
theorem finsum_ord_adicOfIrreducible_X_sub_C_det_rescale_gauge (q : Kˣ)
    (s : Set K) (hs : ∀ a : K, a ∈ s ↔ (q : K) * a ∈ s)
    (A G : Matrix n n (RatFunc K)) (hG : G.det ≠ 0) :
    ∑ᶠ a : s, (P a).ord ((RatFunc.rescale q).toRingEquiv.toRingHom.mapMatrix G * A * G⁻¹).det =
      ∑ᶠ a : s, (P a).ord A.det := by
  by_cases hA : A.det = 0
  · simp [hA]
  let e : s ≃ s := (Equiv.mulLeft₀ (q : K) q.ne_zero).subtypeEquiv hs
  have hf (f : RatFunc K) (r : s ≃ s) :
      Function.HasFiniteSupport fun a : s ↦ (P (r a)).ord f :=
    (finite_setOf_ord_ne_zero (IsFunctionField.ratFunc K) f).preimage
      (adicOfIrreducible_X_sub_C_injective.comp (Subtype.val_injective.comp r.injective)).injOn
  simp_rw [ord_adicOfIrreducible_X_sub_C_det_rescale_gauge q _ A G hA hG]
  refine (finsum_sub_distrib ((hf G.det e).add (hf A.det (.refl s))) (hf G.det (.refl s))).trans ?_
  simp only [Pi.add_apply, Equiv.refl_apply]
  refine (congrArg (· - ∑ᶠ a : s, (P a).ord G.det)
    (finsum_add_distrib (hf G.det e) (hf A.det (.refl s)))).trans ?_
  rw [finsum_comp_equiv e (f := fun a : s ↦ (P a).ord G.det), add_sub_cancel_left]
  rfl

end TauCeti.Place
