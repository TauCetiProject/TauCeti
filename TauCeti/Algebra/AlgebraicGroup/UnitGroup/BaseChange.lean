/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.UnitGroup.Points
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-!
# Scalar extension of the coordinate ring of units

The principal open of the generic norm commutes with arbitrary scalar extension.
On polynomial functions the comparison acts coefficientwise.
-/

public section

open scoped TensorProduct
open MvPolynomial

namespace TauCeti.UnitGroup

variable {R A ι : Type*} [CommRing R] [Ring A] [Algebra R A] [Finite ι]
    (b : Module.Basis ι R A) (S : Type*) [CommRing S] [Algebra R S]

omit [Finite ι] in
private theorem map_one_tmul (p : MvPolynomial ι R) :
    MvPolynomial.algebraTensorAlgEquiv R S (1 ⊗ₜ[R] p) =
      MvPolynomial.map (algebraMap R S) p := by
  rw [algebraTensorAlgEquiv_tmul, one_smul]

/-- The principal open of units commutes with arbitrary extension of scalars. -/
noncomputable def baseChangeEquiv :
    S ⊗[R] CoordinateRing b ≃ₐ[S] CoordinateRing (Algebra.TensorProduct.basis S b) := by
  refine (IsLocalization.Away.tensorProductEquivTMulRight R S b.normForm
    (CoordinateRing b)).trans (IsLocalization.algEquivOfAlgEquiv
      (M := Submonoid.powers ((1 : S) ⊗ₜ[R] b.normForm))
      (T := Submonoid.powers (Algebra.TensorProduct.basis S b).normForm)
      _ _ (MvPolynomial.algebraTensorAlgEquiv R S) ?_)
  rw [Submonoid.map_powers, map_one_tmul, b.normForm_baseChange]

/-- On polynomial functions the base change is coefficientwise. -/
@[simp]
theorem baseChangeEquiv_one_tmul_algebraMap (p : MvPolynomial ι R) :
    baseChangeEquiv b S (1 ⊗ₜ[R] algebraMap _ (CoordinateRing b) p) =
      algebraMap _ (CoordinateRing (Algebra.TensorProduct.basis S b))
        (MvPolynomial.map (algebraMap R S) p) := by
  rw [baseChangeEquiv, AlgEquiv.trans_apply, IsLocalization.Away.tensorProductEquivTMulRight_tmul,
    IsLocalization.algEquivOfAlgEquiv_eq, map_one_tmul]

end TauCeti.UnitGroup
