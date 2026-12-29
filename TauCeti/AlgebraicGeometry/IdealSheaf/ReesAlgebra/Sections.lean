/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.ReesAlgebra.Basic
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.Sections

/-!
# Sections of the total Rees algebra

Over an affine open, the sections of the direct sum of the powers of an ideal sheaf form the
ordinary Rees algebra of the ideal of sections. The inclusions of the homogeneous summands
correspond to monomials.
-/

public section

open CategoryTheory TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.IdealSheafData

universe u

noncomputable section

variable {X : Scheme.{u}} (I : X.IdealSheafData) {U : X.Opens} (hU : IsAffineOpen U)

/-- Over an affine open, the sections of the total Rees sheaf algebra form the ordinary Rees
algebra of the ideal of sections. -/
def reesAlgebraTotalSectionsEquiv :
    Γ((GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj I.reesAlgebra).obj.X, U)
      ≃ₐ[Γ(X, U)] _root_.reesAlgebra (I.ideal ⟨U, hU⟩) :=
  (GradedQuasicoherentAlgebra.gradedSectionsEquiv I.reesAlgebra U hU).symm.trans
    (I.reesAlgebraSectionsEquiv hU)

/-- The affine section comparison sends the degree-`n` summand to the monomials of degree `n`. -/
@[simp]
theorem coe_reesAlgebraTotalSectionsEquiv_ιTotal_app (n : ℕ) (x : Γ(I.reesAlgebra.obj.X n, U)) :
    (I.reesAlgebraTotalSectionsEquiv hU
      ((GradedQuasicoherentAlgebra.ιTotal I.reesAlgebra n).app U x) : Polynomial Γ(X, U)) =
      Polynomial.monomial (R := Γ(X, U)) n
        ((I ^ n).sheafι.app U ((eqToHom (congrFun I.reesAlgebra_obj_X n)).app U x)) := by
  simp only [reesAlgebraTotalSectionsEquiv, AlgEquiv.trans_apply,
    GradedQuasicoherentAlgebra.gradedSectionsEquiv_symm_ιTotal_app]
  exact I.coe_reesAlgebraSectionsEquiv_of hU n x

end

end AlgebraicGeometry.Scheme.IdealSheafData
