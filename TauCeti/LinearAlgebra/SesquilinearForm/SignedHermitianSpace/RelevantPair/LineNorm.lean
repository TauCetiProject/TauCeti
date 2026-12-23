/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.RelevantPair.Basic
import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.Determinant

/-!
# The line norm of a relevant pair

The line vectors in two frames of one relevant pair have the same norm up to a factor
`σ a * a` for a unit `a`. Thus one can match the norms required by
`RelevantFrame.isometryEquivOfFormEq` even when the two lines in the complement are different.
The invariant is the Gram determinant of the orthogonal complement, which is finite free
regardless of the smaller space. This also works over the split quadratic algebra.

## References

* W. T. Gan, B. H. Gross and D. Prasad, *Symplectic local root numbers, central critical
  L-values, and restriction problems in the representation theory of classical groups*, §2.
-/

public section

open Module

namespace TauCeti.SignedHermitianSpace

variable {K W V : Type*} [CommRing K] {σ : K →+* K} [RingHomInvPair σ σ]
  [AddCommGroup W] [Module K W] [AddCommGroup V] [Module K V]
  {HW : SignedHermitianSpace K W σ 1} {HV : SignedHermitianSpace K V σ 1}
  {i : W →ₗ[K] V} {r : ℕ}

namespace RelevantFrame

variable (f f' : RelevantFrame HW HV i r)

/-- Two frames identify their model complements isometrically via the common submodule
orthogonal to the smaller space. -/
theorem equivalent_relevantComplement :
    Equivalent (relevantComplement K σ r (HV.form f.e f.e) f.apply_form_self f.isUnit_form_self)
      (relevantComplement K σ r (HV.form f'.e f'.e) f'.apply_form_self f'.isUnit_form_self) := by
  let e := (LinearEquiv.ofInjective _ f.injective_relevantComplementMap).trans
    ((LinearEquiv.ofEq _ _ (f.range_relevantComplementMap.trans
      f'.range_relevantComplementMap.symm)).trans
        (LinearEquiv.ofInjective _ f'.injective_relevantComplementMap).symm)
  have he (p) : relevantComplementMap K f'.x f'.y f'.e (e p) =
      relevantComplementMap K f.x f.y f.e p := by
    simp only [e, LinearEquiv.trans_apply, LinearEquiv.ofInjective_symm_apply,
      LinearEquiv.coe_ofEq_apply, LinearEquiv.ofInjective_apply]
  refine IsometryEquiv.equivalent { e with map_app' := fun p q ↦ ?_ }
  simp only [LinearMap.toFun_eq_coe, LinearEquiv.coe_toLinearMap,
    ← f'.form_relevantComplementMap, he, f.form_relevantComplementMap]

/-- **Independence of the line norm class.** The line vector in the second frame can be
multiplied by a unit to have the same norm as the line vector in the first frame. -/
theorem exists_form_self_eq_form_smul :
    ∃ a : Kˣ, HV.form f.e f.e = HV.form (a • f'.e) (a • f'.e) := by
  let b := ((Pi.basisFun K (Fin r)).prod (Pi.basisFun K (Fin r))).prod (Pi.basisFun K (Fin 1))
  obtain ⟨a, ha⟩ := (f'.equivalent_relevantComplement f).exists_det_eq b b
  have h (z : K) (hz : σ z = z) (hu : IsUnit z) :
      (relevantComplement K σ r z hz hu).form =
        ((hyperbolic K σ 1 (Fin r)).prod (diagonal σ 1 (fun _ : Fin 1 ↦ z)
          (fun _ ↦ by simp [hz]) fun _ ↦ hu.mem_nonZeroDivisors)).form := by
    refine LinearMap.ext fun p ↦ LinearMap.ext fun q ↦ ?_
    simp
  have hdet : (-1) ^ r * HV.form f.e f.e =
      σ a * a * ((-1) ^ r * HV.form f'.e f'.e) := by
    simpa [b, h, det_toMatrix₂_prod, det_toMatrix₂_hyperbolic] using ha
  refine ⟨a, ((isUnit_one.neg.pow r : IsUnit ((-1 : K) ^ r)).mul_right_inj).mp ?_⟩
  rw [Units.smul_def, HV.form_smul_smul, hdet]
  ac_rfl

end RelevantFrame

end TauCeti.SignedHermitianSpace
