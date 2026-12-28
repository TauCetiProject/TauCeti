/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Section.LineBundle
public import TauCeti.AlgebraicGeometry.PicardFunctor.Mumford.Represented
public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.Jacobian
import TauCeti.AlgebraicGeometry.AbelianVariety.Dimension.Genus
import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Iso
import TauCeti.AlgebraicGeometry.Curves.Picard.AbelJacobiBaseChange
import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.GenusOne.Represented
import TauCeti.AlgebraicGeometry.PicardFunctor.Mumford.OriginDivisor
import TauCeti.AlgebraicGeometry.Rigidity.GroupScheme

/-!
# The represented Mumford isomorphism of a genus-one abelian variety

The normalized Mumford family of `𝒪([0])` classifies the Abel–Jacobi image of the inverse
point. A one-dimensional abelian variety has genus one, so this identifies it with every
representative of its degree-zero Picard sheaf, and with its Jacobian as an abelian variety.
-/

public section

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace TauCeti.AlgebraicGeometry.AbelianVariety

open _root_.AlgebraicGeometry TauCeti.GroupScheme

universe u

noncomputable section

variable {k : Type u} [Field k] (A : AbelianVariety k)
  [SmoothOfRelativeDimension 1 A.toOver.hom]

local notation "f" => (Over.hom (AbelianVariety.toOver A))
local notation "h₀" => (AbelianVariety.zeroSection_comp_toOver_hom A)

section Represented

variable {P : Over (Spec (.of k))}

private theorem isIso_abelJacobi_left
    (hPic : ((relativePicardDegreeZeroFppfSheaf f).obj ⋙ forget AddCommGrpCat).RepresentableBy P) :
    IsIso (abelJacobi f h₀ hPic).left := by
  let : A.toScheme.Over (Spec (.of k)) := ⟨f⟩
  have : IsProper (A.toScheme ↘ Spec (.of k)) := A.isProper
  have : SmoothOfRelativeDimension 1 (A.toScheme ↘ Spec (.of k)) :=
    inferInstanceAs (SmoothOfRelativeDimension 1 f)
  have : GeometricallyConnected (A.toScheme ↘ Spec (.of k)) := A.geometricallyConnected
  have := locallyOfFiniteType_picardRepresentative f hPic
  have hA : A.dim = 1 := topologicalKrullDim_eq_of_smoothOfRelativeDimension (n := 1) f
  have hg := (Scheme.genus_def k A.toScheme).symm.trans (A.genus_eq_one_of_dim_eq_one hA)
  exact isIso_abelJacobi_of_genus_eq_one_of_locallyOfFiniteType A.toScheme h₀ hPic hg

/-- The line bundle of the zero section identifies a genus-one abelian variety with a supplied
representative of its degree-zero Picard sheaf. -/
def zeroSectionMumfordIso
    (hPic : letI : IsProper f := A.isProper
      letI : GeometricallyConnected f := A.geometricallyConnected
      ((relativePicardDegreeZeroFppfSheaf f).obj ⋙ forget AddCommGrpCat).RepresentableBy P) :
    A.toOver ≅ P :=
  letI := A.isIso_abelJacobi_left hPic
  letI := Over.isIso_of_isIso_left (abelJacobi f h₀ hPic)
  asIso ι[A.toOver] ≪≫ asIso (abelJacobi f h₀ hPic)

/-- The zero-section Mumford isomorphism is inversion followed by pointed Abel–Jacobi. -/
@[simp]
theorem zeroSectionMumfordIso_hom
    (hPic : letI : IsProper f := A.isProper
      letI : GeometricallyConnected f := A.geometricallyConnected
      ((relativePicardDegreeZeroFppfSheaf f).obj ⋙ forget AddCommGrpCat).RepresentableBy P) :
    letI : IsProper f := A.isProper
    letI : GeometricallyConnected f := A.geometricallyConnected
    (A.zeroSectionMumfordIso hPic).hom = ι[A.toOver] ≫ abelJacobi f h₀ hPic := by
  rw [zeroSectionMumfordIso, Iso.trans_hom, asIso_hom, asIso_hom]

/-- On every test scheme the isomorphism for `𝒪([0])` represents its normalized Mumford class. -/
theorem relativePicardDegreeZeroFppfSheafι_hom_app_homEquiv_comp_zeroSectionMumfordIso_hom
    {T : Over (Spec (.of k))}
    (hPic : letI : IsProper f := A.isProper
      letI : GeometricallyConnected f := A.geometricallyConnected
      ((relativePicardDegreeZeroFppfSheaf f).obj ⋙ forget AddCommGrpCat).RepresentableBy P)
    (a : T ⟶ A.toOver) :
    letI : IsProper f := A.isProper
    letI : GeometricallyConnected f := A.geometricallyConnected
    (relativePicardDegreeZeroFppfSheafι f).hom.app (op T)
      (hPic.homEquiv (a ≫ (A.zeroSectionMumfordIso hPic).hom)) =
    (TauCeti.GroupScheme.mumfordPicardSheafMap (sectionDivisorLineBundle h₀ 1)).app
      (op T) ⟨a⟩ := by
  have : IsProper f := A.isProper
  have : GeometricallyConnected f := A.geometricallyConnected
  calc
    _ = (relativePicardDegreeZeroFppfSheafι f).hom.app (op T)
          ((abelJacobiMapToPicZeroFppf f h₀).app (op T) ⟨(a⁻¹ : T ⟶ A.toOver)⟩) := by
        rw [zeroSectionMumfordIso_hom, ← Category.assoc, ← Hom.inv_def, homEquiv_comp_abelJacobi]
    _ = (relativePicardToFppfSheafOfMul f).app (op T)
          ((abelJacobiMap f h₀).app (op T) ⟨(a⁻¹ : T ⟶ A.toOver)⟩) := by
        rw [abelJacobiMapToPicZeroFppf_app_apply,
          relativePicardDegreeZeroFppfSheafι_hom_app_toFppfSheaf_mk,
          abelJacobiMapToPicZero_app_apply_val]
    _ = _ := by
        rw [TauCeti.GroupScheme.mumfordPicardSheafMap_app]
        simpa only [pow_one] using congrArg
          ((relativePicardToFppfSheafOfMul f).app (op T))
          (rigidifiedPicardFunctorIso_hom_app_mumfordPicardMap_sectionDivisorLineBundle_one_left
            a 1).symm

end Represented

/-- The zero-section Mumford isomorphism onto the Jacobian is a homomorphism of group schemes. -/
private theorem isMonHom_zeroSectionMumfordIso_hom :
    letI : IsProper f := A.isProper
    letI : GeometricallyConnected f := A.geometricallyConnected
    IsMonHom (A.zeroSectionMumfordIso (jacobianRepresentableBy f)).hom := by
  let : IsProper f := A.isProper
  let : GeometricallyConnected f := A.geometricallyConnected
  let e : A.toOver ≅ (jacobian f).toOver := A.zeroSectionMumfordIso (jacobianRepresentableBy f)
  have hη : η[A.toOver] = basePoint h₀ (𝟙_ (Over (Spec (.of k)))) := by
    rw [MonObj.one_eq_one, one_eq_basePoint]
  have he : η[A.toOver] ≫ e.hom = η[(jacobian f).toOver] := by
    rw [zeroSectionMumfordIso_hom, ← Category.assoc, GrpObj.one_inv, hη]
    exact (isAlbanese_abelJacobi_jacobian f h₀).comp_eq_one
  exact isMonHom_of_one_hom e.hom he

/-- For the canonical representative the zero-section Mumford isomorphism preserves the
abelian variety structures. -/
def zeroSectionMumfordAbelianIso :
    letI : IsProper f := A.isProper
    letI : GeometricallyConnected f := A.geometricallyConnected
    A ≅ jacobian f := by
  letI : IsProper f := A.isProper
  letI : GeometricallyConnected f := A.geometricallyConnected
  have := A.isMonHom_zeroSectionMumfordIso_hom
  exact InducedCategory.isoMk (CommGrp.mkIso' (A.zeroSectionMumfordIso (jacobianRepresentableBy f)))

/-- The canonical abelian variety isomorphism has the represented Mumford morphism underneath. -/
@[simp]
theorem toOverHom_zeroSectionMumfordAbelianIso_hom :
    letI : IsProper f := A.isProper
    letI : GeometricallyConnected f := A.geometricallyConnected
    AbelianVariety.Hom.toOverHom A.zeroSectionMumfordAbelianIso.hom =
      (A.zeroSectionMumfordIso (jacobianRepresentableBy f)).hom := by
  have := A.isMonHom_zeroSectionMumfordIso_hom
  rw [zeroSectionMumfordAbelianIso, toOverHom_isoMk_hom]

end

end TauCeti.AlgebraicGeometry.AbelianVariety
