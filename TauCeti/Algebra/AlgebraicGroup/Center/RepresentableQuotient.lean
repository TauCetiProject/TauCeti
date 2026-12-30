/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.RingTheory.Smooth.Basic
public import TauCeti.Algebra.AlgebraicGroup.Center.Quotient
public import TauCeti.Algebra.AlgebraicGroup.Fppf.Quotient.Coinvariants
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.ShortExact
import TauCeti.Algebra.AlgebraicGroup.Center.Functoriality
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Takeuchi.Kernel
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Kernel
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Preimage
import TauCeti.Algebra.AlgebraicGroup.Smooth.GeometricallyReduced

/-!
# The represented center quotient of an affine group of finite type

The quotient of a finite-type affine group over a field by its full scheme-theoretic center is
represented by the finite-type Hopf algebra of center-coinvariant functions. The coordinate
inclusion is faithfully flat and has the center as its scheme-theoretic kernel, including any
nonreduced structure. The group need not be reduced.

This file names the quotient and projection and gives their universal property: a homomorphism
whose kernel contains the center factors uniquely through the quotient. Conversely, a faithfully
flat homomorphism with kernel exactly the center identifies its target with the represented
quotient. In particular, the target of a central isogeny onto a group with trivial center is
canonically the represented quotient; the comparison commutes with the quotient projection and
is unique with that property.

The functor of points of the represented quotient is identified with the fppf center quotient of
`TauCeti.CommHopfAlgCat.centerQuotientFppfSheaf`, compatibly with the quotient projections.

## Main declarations

* `TauCeti.FiniteTypeCommHopfAlgCat.centerQuotient`: the finite-type coordinate Hopf
  algebra of the quotient by the center.
* `TauCeti.FiniteTypeCommHopfAlgCat.centerQuotientι`: the coordinate inclusion representing
  the center-quotient projection.
* `TauCeti.FiniteTypeCommHopfAlgCat.algebraSmooth_centerQuotient`: the center quotient of a smooth
  group is smooth.
* `TauCeti.FiniteTypeCommHopfAlgCat.kernelHopfIdeal_centerQuotientι_eq`: the kernel of the
  center-quotient projection is the scheme-theoretic center.
* `TauCeti.FiniteTypeCommHopfAlgCat.mapDomain_centerQuotientι_eq_one_iff`: the points killed by the
  projection are the central points.
* `TauCeti.FiniteTypeCommHopfAlgCat.isCentralIsogeny_centerQuotientι_of_moduleFinite`: the
  projection is a central isogeny when the center is finite.
* `TauCeti.FiniteTypeCommHopfAlgCat.liftCenterQuotient`: the universal factorization through
  the represented center quotient.
* `TauCeti.FiniteTypeCommHopfAlgCat.isIso_liftCenterQuotient_of_faithfullyFlat`: recognition
  of the quotient by its kernel and faithful flatness.
* `TauCeti.FiniteTypeCommHopfAlgCat.centerQuotientIsoOfIsCentralIsogeny`: the target of a
  central isogeny onto a group with trivial center is the represented center quotient.
* `TauCeti.FiniteTypeCommHopfAlgCat.isIso_centerQuotientι_iff`: the projection is an
  isomorphism exactly when the center is trivial.
* `TauCeti.FiniteTypeCommHopfAlgCat.centerQuotientFppfIso`: representability of the fppf
  center quotient by `centerQuotient`.

## References

* J. S. Milne, *Algebraic Groups* (2017), §§5.c and 21.
* W. C. Waterhouse, *Introduction to Affine Group Schemes*, §§15–16.
-/

public section

open CategoryTheory

namespace TauCeti

universe u

noncomputable section

namespace FiniteTypeCommHopfAlgCat

variable {k : Type u} [Field k] (H : FiniteTypeCommHopfAlgCat.{u, u} k)

/-- The finite-type coordinate Hopf algebra of the quotient of a finite-type affine group by its
scheme-theoretic center. It consists of the functions invariant under the center. -/
noncomputable def centerQuotient : FiniteTypeCommHopfAlgCat.{u, u} k :=
  let hnormal := (CommHopfAlgCat.isCentral_centerDefiningIdeal H.obj).isNormal
  ⟨CommHopfAlgCat.coinvariants hnormal, hnormal.finiteType_coinvariants⟩

/-- The inclusion of center-coinvariant functions. Contravariantly, this is the quotient
projection from a finite-type affine group to its represented center quotient. -/
noncomputable def centerQuotientι : H.centerQuotient.obj ⟶ H.obj :=
  CommHopfAlgCat.coinvariantsι (CommHopfAlgCat.isCentral_centerDefiningIdeal H.obj).isNormal

/-- The functions pulled back from the center quotient are the center-coinvariant functions. -/
theorem mem_range_centerQuotientι_iff {x : H.obj} :
    x ∈ Set.range H.centerQuotientι.hom ↔
      x ∈ (CommHopfAlgCat.centerDefiningIdeal H.obj).coinvariants :=
  SetLike.ext_iff.1 (CommHopfAlgCat.range_hopfSubalgebraι
    (CommHopfAlgCat.isCentral_centerDefiningIdeal H.obj).isNormal.isHopfSubalgebra_coinvariants) x

/-- The represented center-quotient projection is faithfully flat. -/
theorem faithfullyFlat_centerQuotientι :
    H.centerQuotientι.hom.toAlgHom.toRingHom.FaithfullyFlat :=
  CommHopfAlgCat.faithfullyFlat_coinvariantsι
    (CommHopfAlgCat.isCentral_centerDefiningIdeal H.obj).isNormal

/-- The represented center-quotient projection is finitely presented. -/
theorem finitePresentation_centerQuotientι :
    H.centerQuotientι.hom.toAlgHom.toRingHom.FinitePresentation := by
  let _ := H.finiteType
  exact CommHopfAlgCat.finitePresentation_coinvariantsι
    (CommHopfAlgCat.isCentral_centerDefiningIdeal H.obj).isNormal

/-- **The center quotient of a smooth affine group of finite type is smooth**, even if the center is
not smooth. -/
instance algebraSmooth_centerQuotient [Algebra.Smooth k H.obj] :
    Algebra.Smooth k H.centerQuotient.obj :=
  (smoothCommHopfAlgProperty_iff _).1 <|
    AlgHom.smoothCommHopfAlgProperty_of_injective H.centerQuotientι.hom.toAlgHom
      H.faithfullyFlat_centerQuotientι.injective

/-- The represented center-quotient projection has the full scheme-theoretic center as its
kernel, including any nonreduced structure. -/
@[simp]
theorem kernelHopfIdeal_centerQuotientι_eq :
    CommHopfAlgCat.kernelHopfIdeal H.centerQuotientι =
      CommHopfAlgCat.centerDefiningIdeal H.obj :=
  CommHopfAlgCat.kernelHopfIdeal_coinvariantsι
    (CommHopfAlgCat.isCentral_centerDefiningIdeal H.obj).isNormal

/-- A point is killed by the represented center-quotient projection exactly when it is central. -/
theorem mapDomain_centerQuotientι_eq_one_iff {A : Type*} [CommRing A] [Algebra k A]
    {g : WithConv (H.obj →ₐ[k] A)} :
    BialgHom.mapDomain H.centerQuotientι.hom g = 1 ↔ HopfAlgebra.IsCentralPoint g := by
  rw [BialgHom.mapDomain_apply]
  refine (CommHopfAlgCat.mapPointsFunctor_app_eq_one_iff H.centerQuotientι
    (CommAlgCat.of k A) g).trans ?_
  rw [H.kernelHopfIdeal_centerQuotientι_eq]
  exact CommHopfAlgCat.mem_centerPointsSubgroup_iff ..

/-- The center quotient of a commutative affine group of finite type is trivial. -/
theorem augmentation_centerQuotient_eq_bot_of_isCocomm [Coalgebra.IsCocomm k H.obj] :
    HopfIdeal.augmentation k H.centerQuotient.obj = ⊥ :=
  CommHopfAlgCat.augmentation_eq_bot_of_kernelHopfIdeal_eq_bot H.centerQuotientι
    H.faithfullyFlat_centerQuotientι
    (H.kernelHopfIdeal_centerQuotientι_eq.trans
      ((CommHopfAlgCat.centerDefiningIdeal_eq_bot_iff_isCocomm H.obj).mpr inferInstance))

/-- The represented center-quotient projection is a central isogeny when the scheme-theoretic
center is finite. -/
theorem isCentralIsogeny_centerQuotientι_of_moduleFinite
    (hfin : Module.Finite k (CommHopfAlgCat.centerCoordinateHopfAlgebra H.obj)) :
    CommHopfAlgCat.IsCentralIsogeny H.centerQuotientι :=
  CommHopfAlgCat.isCentralIsogeny_coinvariantsι
    (CommHopfAlgCat.isCentral_centerDefiningIdeal H.obj) hfin

/-- The fppf quotient of a finite-type affine group over a field by its center is represented by
`centerQuotient`. The group need not be reduced. -/
noncomputable def centerQuotientFppfIso :
    CommHopfAlgCat.centerQuotientFppfSheaf H.obj ≅
      CommHopfAlgCat.pointsFppfGroupObject H.centerQuotient.obj :=
  CommHopfAlgCat.coinvariantsFppfQuotientIso
    (CommHopfAlgCat.isCentral_centerDefiningIdeal H.obj).isNormal

/-- Under representability, the fppf center-quotient projection is the affine group morphism
induced by the inclusion of center-coinvariant functions. -/
@[reassoc (attr := simp), simp]
theorem centerQuotientFppfProjection_comp_centerQuotientFppfIso_hom :
    CommHopfAlgCat.centerQuotientFppfProjection H.obj ≫ H.centerQuotientFppfIso.hom =
      CommHopfAlgCat.pointsFppfGroupObjectMap H.centerQuotientι := by
  simpa only [CommHopfAlgCat.centerQuotientFppfProjection_def, centerQuotientFppfIso,
    FiniteTypeCommHopfAlgCat.centerQuotientι, FiniteTypeCommHopfAlgCat.centerQuotient] using
      (CommHopfAlgCat.fppfQuotientProjection_comp_coinvariantsFppfQuotientIso_hom
        (CommHopfAlgCat.isCentral_centerDefiningIdeal H.obj).isNormal)

variable {H}

/-- A homomorphism whose kernel contains the center factors through the represented center
quotient. -/
noncomputable def liftCenterQuotient {K : _root_.CommHopfAlgCat.{u} k} (f : K ⟶ H.obj)
    (hf : CommHopfAlgCat.kernelHopfIdeal f ≤ CommHopfAlgCat.centerDefiningIdeal H.obj) :
    K ⟶ H.centerQuotient.obj :=
  CommHopfAlgCat.liftCoinvariants
    (CommHopfAlgCat.isCentral_centerDefiningIdeal H.obj).isNormal f hf

/-- The factorization through the represented center quotient recovers the original
homomorphism. -/
@[reassoc (attr := simp)]
theorem liftCenterQuotient_comp_centerQuotientι {K : _root_.CommHopfAlgCat.{u} k}
    (f : K ⟶ H.obj)
    (hf : CommHopfAlgCat.kernelHopfIdeal f ≤ CommHopfAlgCat.centerDefiningIdeal H.obj) :
    liftCenterQuotient f hf ≫ H.centerQuotientι = f :=
  CommHopfAlgCat.liftCoinvariants_comp_coinvariantsι
    (CommHopfAlgCat.isCentral_centerDefiningIdeal H.obj).isNormal f hf

/-- The factorization through the represented center quotient is unique. -/
theorem liftCenterQuotient_unique {K : _root_.CommHopfAlgCat.{u} k} (f : K ⟶ H.obj)
    (hf : CommHopfAlgCat.kernelHopfIdeal f ≤ CommHopfAlgCat.centerDefiningIdeal H.obj)
    (g : K ⟶ H.centerQuotient.obj) (hg : g ≫ H.centerQuotientι = f) :
    g = liftCenterQuotient f hf :=
  CommHopfAlgCat.liftCoinvariants_unique
    (CommHopfAlgCat.isCentral_centerDefiningIdeal H.obj).isNormal f hf g hg

/-- A homomorphism factors through the represented center quotient exactly when its kernel
contains the scheme-theoretic center. -/
theorem exists_comp_centerQuotientι_iff {K : _root_.CommHopfAlgCat.{u} k} (f : K ⟶ H.obj) :
    (∃ g : K ⟶ H.centerQuotient.obj, g ≫ H.centerQuotientι = f) ↔
      CommHopfAlgCat.kernelHopfIdeal f ≤ CommHopfAlgCat.centerDefiningIdeal H.obj :=
  CommHopfAlgCat.exists_comp_coinvariantsι_iff
    (CommHopfAlgCat.isCentral_centerDefiningIdeal H.obj).isNormal f

/-- A faithfully flat map with kernel the source center identifies its target with the
represented center quotient on coordinate algebras. -/
theorem isIso_liftCenterQuotient_of_faithfullyFlat
    {K : _root_.CommHopfAlgCat.{u} k} (f : K ⟶ H.obj)
    (hf : (f.hom.toAlgHom : K →+* H).FaithfullyFlat)
    (hker : CommHopfAlgCat.kernelHopfIdeal f = CommHopfAlgCat.centerDefiningIdeal H.obj) :
    IsIso (liftCenterQuotient f hker.le) := by
  have hbij := CommHopfAlgCat.bijective_liftCoinvariants_of_faithfullyFlat
    (CommHopfAlgCat.isCentral_centerDefiningIdeal H.obj).isNormal f hf hker
  exact (CommHopfAlgCat.isIsogeny_of_bijective _ hbij).isIso_iff_surjective.mpr hbij.2

/-- The target of a central isogeny from a finite-type affine group to a centerless group is
canonically isomorphic to its represented center quotient. The coordinate arrow goes from
the target's coordinate algebra to the quotient's coordinate algebra. -/
noncomputable def centerQuotientIsoOfIsCentralIsogeny {K : _root_.CommHopfAlgCat.{u} k}
    (f : K ⟶ H.obj) (hf : CommHopfAlgCat.IsCentralIsogeny f)
    (hK : CommHopfAlgCat.centerDefiningIdeal K = HopfIdeal.augmentation k K) :
    K ≅ H.centerQuotient.obj := by
  let _ := isIso_liftCenterQuotient_of_faithfullyFlat f hf.faithfullyFlat
    (CommHopfAlgCat.kernelHopfIdeal_eq_centerDefiningIdeal_of_injective f hf.injective
      hf.isCentral_kernelHopfIdeal hK)
  exact asIso (liftCenterQuotient f
    (CommHopfAlgCat.kernelHopfIdeal_eq_centerDefiningIdeal_of_injective f hf.injective
      hf.isCentral_kernelHopfIdeal hK).le)

/-- The canonical comparison recovers the given central isogeny after the center-quotient
projection. This equation characterizes it uniquely. -/
@[reassoc (attr := simp)]
theorem centerQuotientIsoOfIsCentralIsogeny_hom_comp {K : _root_.CommHopfAlgCat.{u} k}
    (f : K ⟶ H.obj) (hf : CommHopfAlgCat.IsCentralIsogeny f)
    (hK : CommHopfAlgCat.centerDefiningIdeal K = HopfIdeal.augmentation k K) :
    (centerQuotientIsoOfIsCentralIsogeny f hf hK).hom ≫ H.centerQuotientι = f := by
  simp [centerQuotientIsoOfIsCentralIsogeny]

/-- The inverse comparison intertwines the center quotient with the given isogeny. -/
@[reassoc (attr := simp)]
theorem centerQuotientIsoOfIsCentralIsogeny_inv_comp {K : _root_.CommHopfAlgCat.{u} k}
    (f : K ⟶ H.obj) (hf : CommHopfAlgCat.IsCentralIsogeny f)
    (hK : CommHopfAlgCat.centerDefiningIdeal K = HopfIdeal.augmentation k K) :
    (centerQuotientIsoOfIsCentralIsogeny f hf hK).inv ≫ f = H.centerQuotientι :=
  (centerQuotientIsoOfIsCentralIsogeny f hf hK).inv_comp_eq.mpr
    (centerQuotientIsoOfIsCentralIsogeny_hom_comp f hf hK).symm

/-- The comparison with the represented center quotient is the unique coordinate morphism
compatible with the two quotient projections. -/
theorem centerQuotientIsoOfIsCentralIsogeny_hom_unique {K : _root_.CommHopfAlgCat.{u} k}
    (f : K ⟶ H.obj) (hf : CommHopfAlgCat.IsCentralIsogeny f)
    (hK : CommHopfAlgCat.centerDefiningIdeal K = HopfIdeal.augmentation k K)
    (g : K ⟶ H.centerQuotient.obj) (hg : g ≫ H.centerQuotientι = f) :
    g = (centerQuotientIsoOfIsCentralIsogeny f hf hK).hom := by
  simpa only [centerQuotientIsoOfIsCentralIsogeny, asIso_hom] using
    liftCenterQuotient_unique f
      (CommHopfAlgCat.kernelHopfIdeal_eq_centerDefiningIdeal_of_injective f hf.injective
        hf.isCentral_kernelHopfIdeal hK).le g hg

/-- The projection to the represented center quotient is an isomorphism exactly when the
scheme-theoretic center is trivial. -/
theorem isIso_centerQuotientι_iff :
    IsIso H.centerQuotientι ↔
      CommHopfAlgCat.centerDefiningIdeal H.obj = HopfIdeal.augmentation k H.obj := by
  refine ⟨fun _ ↦ ?_, fun hH ↦ ?_⟩
  · rw [← kernelHopfIdeal_centerQuotientι_eq]
    exact CommHopfAlgCat.kernelHopfIdeal_eq_augmentation_of_surjective _
      (ConcreteCategory.bijective_of_isIso H.centerQuotientι).2
  · rw [← centerQuotientIsoOfIsCentralIsogeny_inv_comp (𝟙 H.obj)
      (CommHopfAlgCat.isCentralIsogeny_of_bijective _ Function.bijective_id) hH]
    infer_instance

end FiniteTypeCommHopfAlgCat

end

end TauCeti
