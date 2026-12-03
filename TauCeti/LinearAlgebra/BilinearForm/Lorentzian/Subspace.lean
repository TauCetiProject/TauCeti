/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.Lorentzian.Basic
public import TauCeti.LinearAlgebra.BilinearForm.PosSemidef
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-!
# Degenerate subspaces of Lorentzian bilinear forms

Using positivity on timelike orthogonal complements from `Lorentzian.Basic`,
``IsLorentzian.isPosSemidef_restrict_and_finrank_ker_eq_one_of_not_nondegenerate`` shows that
a degenerate restriction is positive semidefinite and has a one-dimensional radical.
-/

public section

namespace LinearMap.BilinForm.IsLorentzian

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {b : LinearMap.BilinForm ℝ V}

/-- If the restriction of a Lorentzian form `b` to `W` is degenerate, it is positive
semidefinite and its radical `LinearMap.ker (b.restrict W)` is one-dimensional. -/
theorem isPosSemidef_restrict_and_finrank_ker_eq_one_of_not_nondegenerate
    (hb : b.IsLorentzian) {W : Submodule ℝ V} (hW : ¬ (b.restrict W).Nondegenerate) :
    (b.restrict W).IsPosSemidef ∧ Module.finrank ℝ (LinearMap.ker (b.restrict W)) = 1 := by
  have := hb.finiteDimensional
  let rad : Submodule ℝ W := LinearMap.ker (b.restrict W)
  have hrad : rad ≠ ⊥ := mt nondegenerate_iff_ker_eq_bot.mpr hW
  have horth (z x : W) (hz : z ∈ rad) : b (z : V) (x : V) = 0 :=
    LinearMap.congr_fun (LinearMap.mem_ker.mp hz) x
  constructor
  · obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hrad
    have hzV : (z : V) ≠ 0 := fun h ↦ hz0 (Subtype.ext h)
    refine (isPosSemidef_iff_forall_nonneg _ (hb.isSymm.restrict W)).mpr fun x ↦ ?_
    have hzx : b (x : V) (z : V) = 0 := (hb.isSymm.eq _ _).trans (horth z x hz)
    exact not_lt.mp fun hx ↦
      (hb.apply_self_pos_of_apply_eq_zero hx hzx hzV).ne' (horth z z hz)
  · obtain ⟨t, ht⟩ := hb.exists_apply_self_neg
    -- Pairing with a timelike vector is injective on the radical.
    let f : rad →ₗ[ℝ] ℝ := ((b t).domRestrict W).domRestrict rad
    have hf : Function.Injective f := LinearMap.ker_eq_bot.mp <|
      LinearMap.ker_eq_bot'.mpr fun z hz ↦ by
        have htz : b t ((z : W) : V) = 0 := by
          simpa only [f, LinearMap.domRestrict_apply] using hz
        have hzz : b ((z : W) : V) ((z : W) : V) = 0 := horth z z z.property
        exact Subtype.ext <| Subtype.ext <|
          hb.eq_zero_of_apply_eq_zero_of_apply_self_nonpos ht htz hzz.le
    have hle : Module.finrank ℝ rad ≤ 1 :=
      (LinearMap.finrank_le_finrank_of_injective hf).trans_eq (Module.finrank_self ℝ)
    have hpos : 0 < Module.finrank ℝ rad :=
      Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.mp hrad)
    exact le_antisymm hle hpos

end LinearMap.BilinForm.IsLorentzian
