/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Functor
public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Plucker
public import TauCeti.AlgebraicGeometry.NashModification.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.ExteriorPower.Pullback

/-!
# The Plücker form of the Nash modification

Let `F` be a quasi-coherent module on a scheme `X`, finite locally free of rank `r` on an
open `U`. Taking the determinant of the varying quotient identifies the Nash modification
of `F` along `U` with the rank-one Nash modification of `⋀ʳ F` along the same open. This
reduces the study of Nash modifications to that of invertible quotients, in particular for
the description of Nash blowups as blowups of ideals.

The relative Plücker closed immersion `grassmannianPlucker` carries the identity-quotient
section on `U` to the corresponding section for the exterior power. The equality of the
defining ideals of the images gives `nashModificationPluckerIso` over `X`. This works for
arbitrary `X` and `U`, including nonreduced schemes. We express the universal quotients
as the quotients classified by the two closed immersions into the Grassmannians.
`nashModificationPluckerQuotientIso` identifies the pullback of the universal line
with the top exterior power of the universal quotient, and
`pullback_map_grassmannianClassifiedQuotientπ_nashModificationPluckerQuotientIso_hom`
identifies their projections.

## References

* G. González-Sprinberg, *Résolution de Nash des points doubles rationnels*, Ann. Inst. Fourier
  32 (1982), 111–178, §1.3.
* A. Nobile, *Notes on Nash modification*, arXiv:2404.09102, §3.
-/

public noncomputable section

open CategoryTheory TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

universe u

variable {X : Scheme.{u}} (F : X.Modules) [F.IsQuasicoherent] (r : ℕ) (U : X.Opens)
  (hF : isFiniteLocallyFree U ((pullback U.ι).obj F))
  (hr : ∀ x, FiniteLocallyFreeSheaf.rank ⟨(pullback U.ι).obj F, hF⟩ x = r)

-- Keep the two proof arguments of the rank-one modification uniform throughout the comparison.
local notation "hDet" => U.toScheme.isInvertible_le_isFiniteLocallyFree _
  (F.isInvertible_pullback_exteriorPower_of_rank_eq U.ι hF hr)
local notation "hOne" => InvertibleSheaf.rank_toFiniteLocallyFree_apply
  (ObjectProperty.FullSubcategory.mk _
    (F.isInvertible_pullback_exteriorPower_of_rank_eq U.ι hF hr))

/-- On the locally free open the Plücker morphism sends the section classifying the
identity quotient to the section classifying the identity quotient of the top exterior power. -/
@[reassoc (attr := simp)]
theorem nashModificationSection_grassmannianPlucker :
    nashModificationSection F r U hF hr ≫ grassmannianPlucker F r =
      nashModificationSection ((exteriorPower r).obj F) 1 U hDet hOne := by
  apply eq_nashModificationSection
  rw [Category.assoc, grassmannianPlucker_toBase, nashModificationSection_toBase]

/-- The two closed subschemes of the rank-one Grassmannian have the same defining ideal. -/
theorem ker_nashModificationι_comp_grassmannianPlucker :
    (nashModificationι F r U hF hr ≫ grassmannianPlucker F r).ker =
      (nashModificationι ((exteriorPower r).obj F) 1 U hDet hOne).ker := by
  rw [Scheme.Hom.ker_imageι_comp, nashModificationSection_grassmannianPlucker,
    IdealSheafData.ker_subschemeι]

/-- **The Plücker form of the Nash modification.** The relative Plücker closed immersion
induces an isomorphism from the Nash modification of `F` to the rank-one Nash modification
of `⋀ʳ F` along the same open. -/
def nashModificationPluckerIso :
    nashModification F r U hF hr ≅
      nashModification ((exteriorPower r).obj F) 1 U hDet hOne := by
  have h := (ker_nashModificationι_comp_grassmannianPlucker F r U hF hr).symm
  have := IsClosedImmersion.isIso_lift _ _ h
  exact asIso (IsClosedImmersion.lift _ _ h.le)

/-- The isomorphism is induced by the Plücker immersion on the ambient Grassmannians. -/
@[reassoc (attr := simp)]
theorem nashModificationPluckerIso_hom_ι :
    (nashModificationPluckerIso F r U hF hr).hom ≫
        nashModificationι ((exteriorPower r).obj F) 1 U hDet hOne =
      nashModificationι F r U hF hr ≫ grassmannianPlucker F r := by
  dsimp only [nashModificationPluckerIso, asIso]
  exact IsClosedImmersion.lift_fac _ _ _

/-- The Plücker isomorphism is over the base scheme. -/
@[reassoc (attr := simp)]
theorem nashModificationPluckerIso_hom_toBase :
    (nashModificationPluckerIso F r U hF hr).hom ≫
        nashModificationToBase ((exteriorPower r).obj F) 1 U hDet hOne =
      nashModificationToBase F r U hF hr := by
  rw [← nashModificationι_grassmannianToBase, nashModificationPluckerIso_hom_ι_assoc,
    grassmannianPlucker_toBase, nashModificationι_grassmannianToBase]

/-- The Plücker isomorphism identifies the maps from the locally free open. -/
@[reassoc (attr := simp)]
theorem toNashModification_nashModificationPluckerIso_hom :
    toNashModification F r U hF hr ≫ (nashModificationPluckerIso F r U hF hr).hom =
      toNashModification ((exteriorPower r).obj F) 1 U hDet hOne := by
  apply (cancel_mono (nashModificationι ((exteriorPower r).obj F) 1 U hDet hOne)).mp
  simp [toNashModification, nashModificationι]

/-- The inverse comparison recovers the rank-one inclusion after the Plücker immersion. -/
@[reassoc (attr := simp)]
theorem nashModificationPluckerIso_inv_ι_grassmannianPlucker :
    (nashModificationPluckerIso F r U hF hr).inv ≫
        nashModificationι F r U hF hr ≫ grassmannianPlucker F r =
      nashModificationι ((exteriorPower r).obj F) 1 U hDet hOne := by
  rw [Iso.inv_comp_eq, nashModificationPluckerIso_hom_ι]

/-- The inverse comparison also lies over the base scheme. -/
@[reassoc (attr := simp)]
theorem nashModificationPluckerIso_inv_toBase :
    (nashModificationPluckerIso F r U hF hr).inv ≫ nashModificationToBase F r U hF hr =
      nashModificationToBase ((exteriorPower r).obj F) 1 U hDet hOne := by
  rw [Iso.inv_comp_eq, nashModificationPluckerIso_hom_toBase]

/-- The inverse Plücker isomorphism identifies the maps from the locally free open. -/
@[reassoc (attr := simp)]
theorem toNashModification_nashModificationPluckerIso_inv :
    toNashModification ((exteriorPower r).obj F) 1 U hDet hOne ≫
        (nashModificationPluckerIso F r U hF hr).inv =
      toNashModification F r U hF hr := by
  rw [Iso.comp_inv_eq, toNashModification_nashModificationPluckerIso_hom]

section Quotient

-- The two universal projections are classified by the inclusions into the Grassmannians.
local notation "πᵣ" => nashModificationToBase F r U hF hr
local notation "π₁" => nashModificationToBase (Functor.obj (exteriorPower r) F) 1 U hDet hOne
local notation "iᵣ" => nashModificationι F r U hF hr
local notation "i₁" => nashModificationι (Functor.obj (exteriorPower r) F) 1 U hDet hOne
local notation "hiᵣ" => nashModificationι_grassmannianToBase F r U hF hr
local notation "hi₁" =>
  nashModificationι_grassmannianToBase (Functor.obj (exteriorPower r) F) 1 U hDet hOne

/-- On the Nash modification the determinant of the universal rank-`r` quotient is
classified by the Plücker isomorphism followed by the rank-one inclusion. -/
theorem nashModificationPluckerIso_hom_ι_eq_grassmannianClassifyingHom :
    (nashModificationPluckerIso F r U hF hr).hom ≫ i₁ =
      ((F.pullbackExteriorPowerIso πᵣ r).hom ≫
        ((πᵣ).grassmannianClassifiedQuotientπ iᵣ hiᵣ).exteriorPowerFiniteLocallyFree
          r).grassmannianClassifyingHom
        (FiniteLocallyFreeSheaf.rank_exteriorPower_eq_one
          ((πᵣ).rank_grassmannianClassifiedQuotient iᵣ hiᵣ)) := by
  rw [nashModificationPluckerIso_hom_ι,
    ← Hom.grassmannianClassifyingHom_grassmannianPlucker _
      ((πᵣ).rank_grassmannianClassifiedQuotient iᵣ hiᵣ),
    Hom.grassmannianClassifyingHom_grassmannianClassifiedQuotientπ]

/-- Under the Plücker isomorphism, the universal line on the rank-one modification
pulls back to the determinant of the universal quotient on the original modification. -/
def nashModificationPluckerQuotientIso :
    (pullback (nashModificationPluckerIso F r U hF hr).hom).obj
        ((π₁).grassmannianClassifiedQuotient i₁ hi₁).obj ≅
      ((FiniteLocallyFreeSheaf.exteriorPower _ r).obj
        ((πᵣ).grassmannianClassifiedQuotient iᵣ hiᵣ)).obj :=
  (Scheme.Hom.grassmannianClassifiedQuotientPullbackIso _
    (nashModificationPluckerIso_hom_toBase F r U hF hr) i₁ hi₁
    (Hom.grassmannianClassifyingHom_toBase _ _)
    (nashModificationPluckerIso_hom_ι_eq_grassmannianClassifyingHom F r U hF hr)).symm ≪≫
    Hom.grassmannianClassifiedQuotientIso _ _

/-- The comparison of the universal lines intertwines the quotient projections, using
the canonical identifications of pullbacks and exterior powers. -/
@[reassoc (attr := simp)]
theorem pullback_map_grassmannianClassifiedQuotientπ_nashModificationPluckerQuotientIso_hom :
    (pullbackCongr (nashModificationPluckerIso_hom_toBase F r U hF hr).symm).hom.app
        ((exteriorPower r).obj F) ≫
      (pullbackComp (nashModificationPluckerIso F r U hF hr).hom π₁).inv.app
        ((exteriorPower r).obj F) ≫
      (pullback (nashModificationPluckerIso F r U hF hr).hom).map
        ((π₁).grassmannianClassifiedQuotientπ i₁ hi₁) ≫
      (nashModificationPluckerQuotientIso F r U hF hr).hom =
      (F.pullbackExteriorPowerIso πᵣ r).hom ≫
        ((πᵣ).grassmannianClassifiedQuotientπ iᵣ hiᵣ).exteriorPowerFiniteLocallyFree r := by
  rw [nashModificationPluckerQuotientIso, Iso.trans_hom, Iso.symm_hom,
    ← Scheme.Hom.grassmannianClassifiedQuotientπ_grassmannianClassifiedQuotientPullbackIso_hom_assoc
      _ (nashModificationPluckerIso_hom_toBase F r U hF hr) i₁ hi₁
      (Hom.grassmannianClassifyingHom_toBase _ _)
      (nashModificationPluckerIso_hom_ι_eq_grassmannianClassifyingHom F r U hF hr)]
  simp only [Iso.hom_inv_id_assoc,
    Hom.grassmannianClassifiedQuotientπ_grassmannianClassifiedQuotientIso_hom]

end Quotient

end AlgebraicGeometry.Scheme.Modules
