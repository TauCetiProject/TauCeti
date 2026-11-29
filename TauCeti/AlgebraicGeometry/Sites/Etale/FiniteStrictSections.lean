/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import TauCeti.AlgebraicGeometry.Sites.Etale.DisjointCover
public import TauCeti.AlgebraicGeometry.Sites.Etale.Pullback
public import TauCeti.AlgebraicGeometry.Sites.Etale.StrictlyHenselian
public import TauCeti.RingTheory.Henselian.FiniteDecomposition
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import TauCeti.AlgebraicGeometry.Sites.Etale.BaseChange

/-!
# Exact sections over a strictly henselian local base

A finite algebra over a strictly henselian local ring is a finite product of
strictly henselian local rings. Sections over its spectrum are a finite product
of closed geometric stalks on the components. Finite products preserve
exactness in abelian groups. Evaluating direct image at the identity neighbourhood
identifies these sections with the closed geometric stalk of direct image.

See [Stacks Project, Proposition 59.55.2](https://stacks.math.columbia.edu/tag/03QP).
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite

namespace AlgebraicGeometry.Scheme.Etale

universe u v

private abbrev terminalSections (S : Scheme.{u}) (A : Type*) [Category* A] :=
  (sheafSections (smallEtaleTopology S) A).obj (op (Etale.mk (𝟙 S)))

private theorem preservesFiniteColimitsOfLimit {B D I : Type*}
    [Category* B] [Category* D] [Category* I]
    [HasLimitsOfShape I D] [HasExactLimitsOfShape I D]
    {K : I ⥤ B ⥤ D} {t : Cone K} (ht : IsLimit t)
    (h : ∀ i, PreservesFiniteColimits (K.obj i)) : PreservesFiniteColimits t.pt := by
  have : PreservesFiniteColimits K.flip := preservesFiniteColimits_of_evaluation _ h
  let e := ht.conePointUniqueUpToIso (limit.isLimit K) ≪≫ limitIsoFlipCompLim K
  exact preservesFiniteColimits_of_natIso e.symm

private theorem preservesFiniteColimits_terminalSections_of_iso {S T : Scheme.{u}}
    (j : T ⟶ S) [IsIso j] (A : Type*) [Category* A]
    [PreservesFiniteColimits (terminalSections T A)] :
    PreservesFiniteColimits (terminalSections S A) := by
  let e : Etale.mk j ≅ Etale.mk (𝟙 S) :=
    MorphismProperty.Over.isoMk (show T ≅ S from asIso j) (Category.comp_id j)
  exact preservesFiniteColimits_of_natIso
    (j.smallEtalePullbackCompSectionsIso A ≪≫ (sheafSections _ A).mapIso e.symm.op)

private theorem preservesFiniteColimits_terminalSections_specPi
    {ι : Type u} [Finite ι] (R : ι → CommRingCat.{u})
    [∀ i, TauCeti.IsStrictlyHenselianLocalRing (R i)] :
    PreservesFiniteColimits (terminalSections (Spec (.of (∀ i, R i))) AddCommGrpCat.{max u v}) := by
  refine preservesFiniteColimitsOfLimit (isLimitSheafSectionsSpecPi R) ?_
  intro i
  let j := Spec.map (CommRingCat.ofHom (Pi.evalRingHom (R ·) i.as))
  have : Etale j := (Etale.mk (Spec.map (CommRingCat.ofHom (Pi.evalRingHom (R ·) i.as)))).prop
  have : PreservesFiniteColimits (terminalSections (Spec (R i.as)) AddCommGrpCat.{max u v}) :=
    preservesFiniteColimits_of_natIso
      ((R i.as).localClosedPointSheafFiberIso AddCommGrpCat.{max u v}).symm
  exact preservesFiniteColimits_of_natIso (j.smallEtalePullbackCompSectionsIso _)

/-- On the small étale site of the spectrum of a finite algebra over a strictly henselian
local ring, evaluation at the identity neighbourhood preserves finite colimits. -/
theorem preservesFiniteColimits_terminalSections_of_finite
    (R S : CommRingCat.{u}) [TauCeti.IsStrictlyHenselianLocalRing R] [Algebra R S]
    [Module.Finite R S] :
    PreservesFiniteColimits ((sheafSections (smallEtaleTopology (Spec S))
      AddCommGrpCat.{max u v}).obj (op (Etale.mk (𝟙 (Spec S))))) := by
  obtain ⟨ι, _, J, hJ, ⟨e⟩⟩ :=
    TauCeti.HenselianLocalRing.exists_algEquiv_pi_strictlyHenselianLocalRing (R := R) S
  let Q (i : ι) := CommRingCat.of (S ⧸ J i)
  let k : Spec (.of (∀ i, Q i)) ≅ Spec S := Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.op
  have (i : ι) : TauCeti.IsStrictlyHenselianLocalRing (Q i) := hJ i
  have : PreservesFiniteColimits
      (terminalSections (Spec (.of (∀ i, Q i))) AddCommGrpCat.{max u v}) :=
    preservesFiniteColimits_terminalSections_specPi Q
  exact preservesFiniteColimits_terminalSections_of_iso k.hom (AddCommGrpCat.{max u v})

/-- Global sections on a finite scheme over a strictly henselian local spectrum
preserve finite colimits of small étale abelian sheaves. -/
theorem preservesFiniteColimits_terminalSections_of_finite_toSpec
    (R : CommRingCat.{u}) [TauCeti.IsStrictlyHenselianLocalRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec R) [IsFinite f] :
    PreservesFiniteColimits ((sheafSections (smallEtaleTopology X)
      AddCommGrpCat.{max u v}).obj (op (Etale.mk (𝟙 X)))) := by
  have : IsAffine X := isAffine_of_isAffineHom f
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (X.isoSpec.inv ≫ f)
  have h : IsFinite (Spec.map φ) := hφ ▸ inferInstance
  let : Algebra R Γ(X, ⊤) := φ.hom.toAlgebra
  have : Module.Finite R Γ(X, ⊤) :=
    RingHom.finite_algebraMap.mp ((IsFinite.SpecMap_iff φ).mp h)
  have exactSections : PreservesFiniteColimits (terminalSections (Spec Γ(X, ⊤))
      AddCommGrpCat.{max u v}) :=
    preservesFiniteColimits_terminalSections_of_finite R Γ(X, ⊤)
  exact preservesFiniteColimits_terminalSections_of_iso X.isoSpec.inv _

end AlgebraicGeometry.Scheme.Etale

namespace AlgebraicGeometry.Scheme.Hom

/-- At the geometric closed point of a strictly henselian local base, the stalk of
small étale direct image is naturally isomorphic to global sections on the source. -/
def smallEtalePushforwardLocalClosedPointStalkIso (R : CommRingCat.{u})
    [TauCeti.IsStrictlyHenselianLocalRing R] {X : Scheme.{u}} (f : X ⟶ Spec R)
    (A : Type*) [Category* A] [HasColimitsOfSize.{u, u} A] :
    f.smallEtalePushforward A ⋙ (R.localClosedPointEtalePoint).sheafFiber ≅
      (sheafSections (smallEtaleTopology X) A).obj (op (Etale.mk (𝟙 X))) := by
  let V := Etale.mk (𝟙 (Spec R))
  have : IsIso V.hom := (inferInstance : IsIso (𝟙 (Spec R)))
  have hIso : IsIso (f.smallEtaleBaseChange.obj V).hom :=
    (f.isPullback_smallEtaleBaseChange_obj V).isIso_snd_of_isIso
  let e : f.smallEtaleBaseChange.obj V ≅ Etale.mk (𝟙 X) :=
    MorphismProperty.Over.isoMk (@asIso _ _ _ _ (f.smallEtaleBaseChange.obj V).hom hIso)
      (Category.comp_id _)
  let h : f.smallEtalePushforward A ⋙
      (sheafSections (smallEtaleTopology (Spec R)) A).obj (op (Etale.mk (𝟙 (Spec R)))) ≅
      (sheafSections (smallEtaleTopology X) A).obj
        (op (f.smallEtaleBaseChange.obj (Etale.mk (𝟙 (Spec R))))) := Iso.refl _
  exact Functor.isoWhiskerLeft _ (R.localClosedPointSheafFiberIso A).symm ≪≫
    h ≪≫ (sheafSections (smallEtaleTopology X) A).mapIso e.symm.op

/-- For a finite map to a strictly henselian local spectrum, the closed geometric stalk
of small étale direct image preserves finite colimits of abelian sheaves. -/
theorem preservesFiniteColimits_smallEtalePushforwardLocalClosedPointStalk
    (R : CommRingCat.{u}) [TauCeti.IsStrictlyHenselianLocalRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec R) [IsFinite f] :
    PreservesFiniteColimits (f.smallEtalePushforward AddCommGrpCat.{max u v} ⋙
      (R.localClosedPointEtalePoint).sheafFiber) := by
  let := Etale.preservesFiniteColimits_terminalSections_of_finite_toSpec.{u, v} R f
  exact preservesFiniteColimits_of_natIso
    (smallEtalePushforwardLocalClosedPointStalkIso R f AddCommGrpCat.{max u v}).symm

end AlgebraicGeometry.Scheme.Hom
