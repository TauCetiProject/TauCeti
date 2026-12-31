/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
public import TauCeti.AlgebraicGeometry.IdealSheaf.ReesAlgebra.Basic
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.Sections
public import TauCeti.RingTheory.ReesAlgebra.Map

/-!
# Sections of the total Rees algebra

Over an affine open, the sections of the direct sum of the powers of an ideal sheaf form the
ordinary Rees algebra of the ideal of sections. The inclusions of the homogeneous summands
correspond to monomials, and the identifications are compatible with restriction to a smaller affine
open. Over `Spec R`, the global sections identify with the Rees algebra over
`R` via the global functions isomorphism.
-/

public section

open CategoryTheory TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

noncomputable section

variable {X : Scheme.{u}} (I : X.IdealSheafData) {U : X.Opens} (hU : IsAffineOpen U)

/-- Over an affine open, the sections of the total Rees sheaf algebra form the ordinary Rees
algebra of the ideal of sections. -/
def reesAlgebraTotalSectionsEquiv :
    Γ((GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj I.reesAlgebra).obj.X, U)
      ≃ₐ[Γ(X, U)] _root_.reesAlgebra (I.ideal ⟨U, hU⟩) :=
  (GradedQuasicoherentAlgebra.gradedSectionsEquiv I.reesAlgebra U hU).symm.trans
    (I.reesAlgebraSectionsEquiv hU)

/-- The affine section comparisons are compatible with restriction to a smaller affine open. -/
theorem reesAlgebraTotalSectionsEquiv_restrictSections {V : X.Opens} (hV : IsAffineOpen V)
    (h : U ≤ V)
    (x : Γ((GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj I.reesAlgebra).obj.X, V)) :
    I.reesAlgebraTotalSectionsEquiv hU
        ((GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj I.reesAlgebra).obj.restrictSections
          (homOfLE h) x) =
      reesAlgebra.map (X.presheaf.map (homOfLE h).op).hom
        (I.ideal_le_comap_ideal (U := ⟨U, hU⟩) (V := ⟨V, hV⟩) h)
        (I.reesAlgebraTotalSectionsEquiv hV x) := by
  let e {W : X.Opens} (hW : IsAffineOpen W) :=
    GradedQuasicoherentAlgebra.gradedSectionsEquiv I.reesAlgebra W hW
  obtain ⟨y, rfl⟩ := (e hV).surjective x
  have h₁ : (e hU).symm
      ((GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj I.reesAlgebra).obj.restrictSections
        (homOfLE h) (e hV y)) = I.reesAlgebra.obj.restrictGradedSections (homOfLE h) y :=
    (e hU).symm_apply_eq.mpr <|
      (congrArg _ (GradedQuasicoherentAlgebra.gradedSectionsEquiv_apply _ _ hV y)).trans <|
        (GradedQuasicoherentAlgebra.restrictSections_gradedSectionsHom I.reesAlgebra V
          (homOfLE h) y).trans
            (GradedQuasicoherentAlgebra.gradedSectionsEquiv_apply _ _ hU _).symm
  have h₂ : (e hV).symm (e hV y) = y := (e hV).symm_apply_apply y
  rw [reesAlgebraTotalSectionsEquiv, reesAlgebraTotalSectionsEquiv, AlgEquiv.trans_apply,
    AlgEquiv.trans_apply]
  exact (congrArg (I.reesAlgebraSectionsEquiv hU) h₁).trans
    ((I.reesAlgebraSectionsEquiv_restrictGradedSections hU hV h y).trans (congrArg
      (fun z ↦ reesAlgebra.map _ (I.ideal_le_comap_ideal (U := ⟨U, hU⟩) (V := ⟨V, hV⟩) h)
        (I.reesAlgebraSectionsEquiv hV z)) h₂.symm))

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

section Comparison

variable {I} {J : X.IdealSheafData} (h : I ≤ J)

local notation "total" => GradedQuasicoherentAlgebra.toQuasicoherentAlgebra

/-- In affine polynomial coordinates the comparison keeps the underlying polynomial. -/
@[simp]
theorem coe_reesAlgebraTotalSectionsEquiv_homOfLE {U : X.Opens} (hU : IsAffineOpen U)
    (x : Γ(((total).obj I.reesAlgebra).obj.X, U)) :
    (J.reesAlgebraTotalSectionsEquiv hU
      (((total).map (reesAlgebraHomOfLE h)).hom.hom.hom.app U x) :
        Polynomial Γ(X, U)) =
      (I.reesAlgebraTotalSectionsEquiv hU x : Polynomial Γ(X, U)) := by
  erw [← CommMon.sectionsAlgHom_apply]
  let e := GradedQuasicoherentAlgebra.gradedSectionsEquiv I.reesAlgebra U hU
  obtain ⟨y, rfl⟩ := e.surjective x
  induction y using DirectSum.induction_on with
  | zero => simp only [map_zero, ZeroMemClass.coe_zero]
  | of n s =>
    simp only [e, GradedQuasicoherentAlgebra.gradedSectionsEquiv_apply,
      GradedQuasicoherentAlgebra.gradedSectionsHom_of, CommMon.sectionsAlgHom_apply]
    have hmap := Scheme.Modules.Hom.app_app_eq_of_comp_eq (U := U)
      (GradedQuasicoherentAlgebra.ιTotal_toQuasicoherentAlgebra_map (reesAlgebraHomOfLE h) n) s
    refine (congrArg (fun t ↦ (J.reesAlgebraTotalSectionsEquiv hU t : Polynomial Γ(X, U)))
      hmap).trans ?_
    erw [coe_reesAlgebraTotalSectionsEquiv_ιTotal_app, coe_reesAlgebraTotalSectionsEquiv_ιTotal_app]
    congr 1
    erw [reesAlgebraHomOfLE_hom_hom_hom, Scheme.Modules.Hom.comp_app_apply,
      Scheme.Modules.Hom.comp_app_apply, Scheme.Modules.eqToHom_app_eqToHom_symm_app,
      sheafι_app_sheafHomOfLE_app]
    rfl
  | add y z hy hz => simp only [map_add, Subalgebra.coe_add, hy, hz]

end Comparison

end

end AlgebraicGeometry.Scheme.IdealSheafData

namespace Ideal

open AlgebraicGeometry Scheme Scheme.IdealSheafData

noncomputable section

variable {R : Type u} [CommRing R] (J : Ideal R)

local notation "Jsh" => ofIdealSpec (R := CommRingCat.of R) J
local notation "B" =>
  Functor.obj GradedQuasicoherentAlgebra.toQuasicoherentAlgebra
    (Scheme.IdealSheafData.reesAlgebra (ofIdealSpec (R := CommRingCat.of R) J))

private def reesSpecCoeffEquiv :
    _root_.reesAlgebra ((Jsh).ideal ⟨⊤, isAffineOpen_top (Spec (CommRingCat.of R))⟩) ≃+*
      _root_.reesAlgebra J := by
  let e := Scheme.ΓSpecIso (CommRingCat.of R)
  have h : (Jsh).ideal ⟨⊤, isAffineOpen_top (Spec (CommRingCat.of R))⟩ = J.map e.inv.hom :=
    equivOfIsAffine.apply_symm_apply _
  exact e.commRingCatIsoToRingEquiv.reesAlgebraMapEquiv (by
    rw [h]
    exact Ideal.map_of_equiv (I := J) e.commRingCatIsoToRingEquiv.symm)

/-- Over `Spec R`, the sections of the direct-sum Rees sheaf algebra identify with the
ordinary Rees algebra of the base ideal. -/
def reesSpecGlobalSectionsEquiv :
    Γ((B).obj.X, ⊤) ≃+* _root_.reesAlgebra J :=
  ((Jsh).reesAlgebraTotalSectionsEquiv (isAffineOpen_top _)).toRingEquiv.trans
    (reesSpecCoeffEquiv J)

/-- The coordinate comparison applies the coefficient isomorphism of `Spec R` to the polynomial
obtained from the affine section comparison. -/
theorem coe_reesSpecGlobalSectionsEquiv
    (x : Γ((B).obj.X, ⊤)) :
    (J.reesSpecGlobalSectionsEquiv x : Polynomial R) =
      ((Jsh).reesAlgebraTotalSectionsEquiv (isAffineOpen_top _) x :
        Polynomial Γ(Spec (CommRingCat.of R), ⊤)).map
        (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom := by
  simp only [reesSpecGlobalSectionsEquiv, RingEquiv.trans_apply, AlgEquiv.coe_toRingEquiv,
    reesSpecCoeffEquiv, RingEquiv.coe_reesAlgebraMapEquiv]
  exact congrArg (Polynomial.map · _) (Iso.commRingCatIsoToRingEquiv_toRingHom _)

/-- The global section comparison sends scalars through the global functions isomorphism for
`Spec R`. -/
@[simp]
theorem reesSpecGlobalSectionsEquiv_algebraMap (r : Γ(Spec (CommRingCat.of R), ⊤)) :
    J.reesSpecGlobalSectionsEquiv (algebraMap Γ(Spec (CommRingCat.of R), ⊤) Γ((B).obj.X, ⊤) r) =
      algebraMap R (_root_.reesAlgebra J) ((Scheme.ΓSpecIso (CommRingCat.of R)).hom r) := by
  exact (congrArg (reesSpecCoeffEquiv J)
    (((Jsh).reesAlgebraTotalSectionsEquiv (isAffineOpen_top _)).commutes r)).trans
      (RingEquiv.reesAlgebraMapEquiv_algebraMap _ _ _)

end

end Ideal
