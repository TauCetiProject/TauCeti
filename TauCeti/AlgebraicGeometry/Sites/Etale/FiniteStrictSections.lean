/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import TauCeti.AlgebraicGeometry.Sites.Etale.DisjointCover
public import TauCeti.AlgebraicGeometry.Sites.Etale.StrictlyHenselian
public import TauCeti.RingTheory.Henselian.FiniteDecomposition
import TauCeti.CategoryTheory.Limits.Preserves.FunctorCategory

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

open AlgebraicGeometry Scheme CategoryTheory Limits Opposite

namespace CommRingCat

universe u v

private abbrev terminalSections (S : Scheme.{u}) (A : Type*) [Category* A] :=
  (sheafSections (smallEtaleTopology S) A).obj (op (Etale.mk (𝟙 S)))

section Product

variable {ι : Type u} [Finite ι] (R : ι → CommRingCat.{u})
variable [∀ i, TauCeti.IsStrictlyHenselianLocalRing (R i)]
variable (A : Type*) [Category* A] [HasProducts.{u} A] [HasColimitsOfSize.{u, u} A]

local notation "component" i => Spec.map (CommRingCat.ofHom (Pi.evalRingHom (R ·) i))

local instance (i : ι) : IsSepClosed (IsLocalRing.ResidueField (R i)) :=
  TauCeti.IsStrictlyHenselianLocalRing.isSepClosed_residueField

/-- Restricting to a component of the spectrum of a product of strictly henselian local rings
and taking the germ identifies the section functor on that component with its closed stalk. -/
def specPiComponentSectionsIsoClosedStalk (i : ι) :
    (sheafSections (smallEtaleTopology (Spec (.of (∀ i, R i)))) A).obj
      (op (Etale.mk (component i))) ≅
      (pointSmallEtale ((R i).localClosedPoint ≫ component i)).sheafFiber := by
  refine ((component i).smallEtalePullbackCompSectionsIso A).symm ≪≫
    Functor.isoWhiskerLeft _ ((R i).localClosedPointSheafFiberIso A) ≪≫ ?_
  rw [localClosedPointEtalePoint_eq]
  exact (component i).smallEtalePullbackCompSheafFiberIso A (R i).localClosedPoint

/-- The global sections functor on a finite product of strictly henselian local spectra is
the product of the stalks at the closed points of its components. -/
def isLimitTerminalSectionsSpecPiClosedStalks :
    IsLimit (Fan.mk ((sheafSections (smallEtaleTopology (Spec (.of (∀ i, R i)))) A).obj
      (op (Etale.mk (𝟙 _)))) fun i ↦
      (sheafSections (smallEtaleTopology (Spec (.of (∀ i, R i)))) A).map
      (Scheme.Etale.specPiInclusion R i).op ≫
        (specPiComponentSectionsIsoClosedStalk R A i).hom) := by
  let c := Fan.mk (terminalSections (Spec (.of (∀ i, R i))) A) fun i ↦
    (sheafSections (smallEtaleTopology (Spec (.of (∀ i, R i)))) A).map
      (Scheme.Etale.specPiInclusion R i).op
  let d := Fan.mk (terminalSections (Spec (.of (∀ i, R i))) A) fun i ↦
    c.proj i ≫ (specPiComponentSectionsIsoClosedStalk R A i).hom
  let sections (i : ι) :=
    (sheafSections (smallEtaleTopology (Spec (.of (∀ b, R b)))) A).obj (op (Etale.mk (component i)))
  let stalks (i : ι) := (pointSmallEtale ((R i).localClosedPoint ≫ component i)).sheafFiber (A := A)
  let e : Discrete.functor sections ≅ Discrete.functor stalks :=
    Discrete.natIso fun i ↦ specPiComponentSectionsIsoClosedStalk R A i.as
  refine IsLimit.equivOfNatIsoOfIso e c d ?_ (Scheme.Etale.isLimitSheafSectionsSpecPi R)
  exact Cone.ext (Iso.refl _)

end Product

private theorem preservesFiniteColimits_terminalSections_specPi
    {ι : Type u} [Finite ι] (R : ι → CommRingCat.{u})
    [∀ i, TauCeti.IsStrictlyHenselianLocalRing (R i)] :
    PreservesFiniteColimits (terminalSections (Spec (.of (∀ i, R i))) AddCommGrpCat.{max u v}) := by
  let h := isLimitTerminalSectionsSpecPiClosedStalks R AddCommGrpCat.{max u v}
  refine h.preservesFiniteColimits ?_
  intro i
  let q := Spec.map (CommRingCat.ofHom (Pi.evalRingHom (R ·) i.as))
  let : IsSepClosed (IsLocalRing.ResidueField (R i.as)) :=
    TauCeti.IsStrictlyHenselianLocalRing.isSepClosed_residueField
  exact inferInstanceAs (PreservesFiniteColimits
    ((pointSmallEtale ((R i.as).localClosedPoint ≫ q)).sheafFiber (A := AddCommGrpCat.{max u v})))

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
  exact k.hom.preservesFiniteColimits_terminalSections_of_iso (AddCommGrpCat.{max u v})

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
  exact X.isoSpec.inv.preservesFiniteColimits_terminalSections_of_iso _

end CommRingCat

namespace AlgebraicGeometry.Scheme.Hom

/-- For a finite map to a strictly henselian local spectrum, the closed geometric stalk
of small étale direct image preserves finite colimits of abelian sheaves. -/
theorem preservesFiniteColimits_smallEtalePushforwardLocalClosedPointStalk
    {R : CommRingCat.{u}} [TauCeti.IsStrictlyHenselianLocalRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec R) [IsFinite f] :
    PreservesFiniteColimits (f.smallEtalePushforward AddCommGrpCat.{max u v} ⋙
      (R.localClosedPointEtalePoint).sheafFiber) := by
  let := CommRingCat.preservesFiniteColimits_terminalSections_of_finite_toSpec.{u, v} R f
  exact preservesFiniteColimits_of_natIso
    (R.smallEtalePushforwardLocalClosedPointStalkIso AddCommGrpCat.{max u v} f).symm

end AlgebraicGeometry.Scheme.Hom
