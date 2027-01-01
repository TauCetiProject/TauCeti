/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.RingTheory.Smooth.Basic
public import TauCeti.Algebra.AlgebraicGroup.Center.Quotient
public import TauCeti.Algebra.AlgebraicGroup.Fppf.Quotient.Coinvariants
import TauCeti.Algebra.AlgebraicGroup.Center.FaithfullyFlat
import TauCeti.Algebra.AlgebraicGroup.Center.Functoriality
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.FaithfullyFlatPoints
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Takeuchi.Kernel
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Order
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
* `TauCeti.FiniteTypeCommHopfAlgCat.mapDomain_centerQuotientι_surjective`: the projection is
  surjective on points over algebraically closed fields.
* `TauCeti.FiniteTypeCommHopfAlgCat.isCentralIsogeny_centerQuotientι_of_moduleFinite`: the
  projection is a central isogeny when the center is finite.
* `TauCeti.FiniteTypeCommHopfAlgCat.liftCenterQuotient`: the universal factorization through
  the represented center quotient.
* `TauCeti.FiniteTypeCommHopfAlgCat.isIso_liftCenterQuotient_of_faithfullyFlat`: recognition
  of the quotient by its kernel and faithful flatness.
* `TauCeti.FiniteTypeCommHopfAlgCat.centerQuotientIsoOfIsCentralIsogeny`: the target of a
  central isogeny onto a group with trivial center is the represented center quotient.
* `TauCeti.FiniteTypeCommHopfAlgCat.centerQuotientIsoOfFaithfullyFlat`: a homomorphism `G → H` for
  which `G → H/Z(H)` is a quotient homomorphism with central kernel induces an isomorphism of
  center quotients.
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

/-- The composite `G → H → H/Z(H)` of a quotient homomorphism with the center-quotient projection
is a quotient homomorphism. -/
theorem faithfullyFlat_centerQuotientι_comp {K : _root_.CommHopfAlgCat.{u} k} (f : H.obj ⟶ K)
    (hf : Function.Injective f.hom) :
    (H.centerQuotientι ≫ f).hom.toAlgHom.toRingHom.FaithfullyFlat :=
  RingHom.FaithfullyFlat.stableUnderComposition _ _ H.faithfullyFlat_centerQuotientι
    ((CommHopfAlgCat.Hom.faithfullyFlat_iff_injective f).mpr hf)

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

/-- The kernel of the represented center-quotient projection is central. -/
theorem isCentral_kernelHopfIdeal_centerQuotientι :
    (CommHopfAlgCat.kernelHopfIdeal H.centerQuotientι).IsCentral :=
  H.kernelHopfIdeal_centerQuotientι_eq ▸ CommHopfAlgCat.isCentral_centerDefiningIdeal H.obj

/-- A point is killed by the represented center-quotient projection exactly when it is central. -/
theorem mapDomain_centerQuotientι_eq_one_iff {A : Type*} [CommRing A] [Algebra k A]
    {g : WithConv (H.obj →ₐ[k] A)} :
    BialgHom.mapDomain H.centerQuotientι.hom g = 1 ↔ HopfAlgebra.IsCentralPoint g := by
  rw [BialgHom.mapDomain_apply]
  refine (CommHopfAlgCat.mapPointsFunctor_app_eq_one_iff H.centerQuotientι
    (CommAlgCat.of k A) g).trans ?_
  rw [H.kernelHopfIdeal_centerQuotientι_eq]
  exact CommHopfAlgCat.mem_centerPointsSubgroup_iff ..

/-- Every point of the represented center quotient over an algebraically closed field `L` lifts to a
point of the group over `L`. -/
theorem mapDomain_centerQuotientι_surjective (L : Type*) [Field L] [IsAlgClosed L] [Algebra k L] :
    Function.Surjective (BialgHom.mapDomain (A := L) H.centerQuotientι.hom) := fun x ↦ by
  obtain ⟨g, hg⟩ := CommHopfAlgCat.mapPointsFunctor_app_surjective_of_faithfullyFlat L
    H.centerQuotientι
    (RingHom.FiniteType.of_finitePresentation H.finitePresentation_centerQuotientι)
    H.faithfullyFlat_centerQuotientι x
  exact ⟨g, (BialgHom.mapDomain_apply _ g).trans
    ((_root_.CommHopfAlgCat.Hom.mapPointsFunctor_app_apply _ _ g).symm.trans hg)⟩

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
  -- The coordinate algebra of the center is the quotient of `H` by its defining ideal.
  haveI : Module.Finite k (H.obj ⧸ (CommHopfAlgCat.centerDefiningIdeal H.obj).toIdeal) := hfin
  CommHopfAlgCat.isCentralIsogeny_coinvariantsι_of_finite
    (CommHopfAlgCat.isCentral_centerDefiningIdeal H.obj)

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
  have hbij := f.bijective_liftCoinvariants_of_faithfullyFlat hf hker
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

/-- If `G → H → H/Z(H)` is a quotient homomorphism, then its kernel contains the center of `G`. -/
theorem kernelHopfIdeal_centerQuotientι_comp_le {H : _root_.CommHopfAlgCat.{u} k}
    {K : FiniteTypeCommHopfAlgCat.{u, u} k} (f : K.obj ⟶ H)
    (hf : (K.centerQuotientι ≫ f).hom.toAlgHom.toRingHom.FaithfullyFlat) :
    CommHopfAlgCat.kernelHopfIdeal (K.centerQuotientι ≫ f) ≤
      CommHopfAlgCat.centerDefiningIdeal H := by
  rw [HopfIdeal.le_iff_forall_quotientPointsSubgroup_le]
  intro A z hz
  refine (CommHopfAlgCat.mapPointsFunctor_app_eq_one_iff _ A z).mp ?_
  rw [← BialgHom.mapDomain_apply, _root_.CommHopfAlgCat.hom_comp, BialgHom.mapDomain_comp,
    MonoidHom.comp_apply, mapDomain_centerQuotientι_eq_one_iff]
  exact CommHopfAlgCat.isCentralPoint_mapDomain_of_faithfullyFlat_comp
    K.isCentral_kernelHopfIdeal_centerQuotientι hf
    ((CommHopfAlgCat.mem_centerPointsSubgroup_iff _ _ _).mp hz)

/-- If `G → H → H/Z(H)` and `H → L → L/Z(L)` are quotient homomorphisms, then so is
`G → L → L/Z(L)`. -/
theorem faithfullyFlat_centerQuotientι_comp_comp {H : _root_.CommHopfAlgCat.{u} k}
    {K L : FiniteTypeCommHopfAlgCat.{u, u} k} (f : K.obj ⟶ H)
    (hf : (K.centerQuotientι ≫ f).hom.toAlgHom.toRingHom.FaithfullyFlat) (g : L.obj ⟶ K.obj)
    (hg : (L.centerQuotientι ≫ g).hom.toAlgHom.toRingHom.FaithfullyFlat) :
    (L.centerQuotientι ≫ g ≫ f).hom.toAlgHom.toRingHom.FaithfullyFlat := by
  -- The center of `H` is killed in `L/Z(L)`, so `H → L/Z(L)` factors through `H/Z(H)`.
  have hle := kernelHopfIdeal_centerQuotientι_comp_le g hg
  rw [← Category.assoc, ← liftCenterQuotient_comp_centerQuotientι _ hle, Category.assoc]
  refine (CommHopfAlgCat.Hom.faithfullyFlat_iff_injective _).mpr (hf.injective.comp ?_)
  refine Function.Injective.of_comp (f := K.centerQuotientι.hom) ?_
  have h := hg.injective
  rwa [← liftCenterQuotient_comp_centerQuotientι _ hle] at h

/-- If `G → H → H/Z(H)` and `H → L → L/Z(L)` have central kernel, then so has `G → L → L/Z(L)`. -/
theorem isCentral_kernelHopfIdeal_centerQuotientι_comp_comp {H : _root_.CommHopfAlgCat.{u} k}
    {K L : FiniteTypeCommHopfAlgCat.{u, u} k} (f : K.obj ⟶ H)
    (hker : (CommHopfAlgCat.kernelHopfIdeal (K.centerQuotientι ≫ f)).IsCentral)
    (g : L.obj ⟶ K.obj)
    (hker' : (CommHopfAlgCat.kernelHopfIdeal (L.centerQuotientι ≫ g)).IsCentral) :
    (CommHopfAlgCat.kernelHopfIdeal (L.centerQuotientι ≫ g ≫ f)).IsCentral := by
  rw [← CommHopfAlgCat.centerDefiningIdeal_le_iff, CommHopfAlgCat.kernelHopfIdeal_comp,
    kernelHopfIdeal_centerQuotientι_eq] at hker
  rw [← Category.assoc]
  exact CommHopfAlgCat.isCentral_kernelHopfIdeal_comp _ hker' f hker

/-- A homomorphism `G → H` such that the composite `G → H → H/Z(H)` is a quotient homomorphism with
central kernel induces an isomorphism `G/Z(G) ≅ H/Z(H)`. The homomorphism itself need not be a
quotient homomorphism: the inclusion `SL₂ → GL₂` is an example. The coordinate arrow goes from the
functions on `H/Z(H)` to the functions on `G/Z(G)`. -/
noncomputable def centerQuotientIsoOfFaithfullyFlat {K : FiniteTypeCommHopfAlgCat.{u, u} k}
    (f : K.obj ⟶ H.obj)
    (hf : (K.centerQuotientι ≫ f).hom.toAlgHom.toRingHom.FaithfullyFlat)
    (hker : (CommHopfAlgCat.kernelHopfIdeal (K.centerQuotientι ≫ f)).IsCentral) :
    K.centerQuotient.obj ≅ H.centerQuotient.obj :=
  let _ := isIso_liftCenterQuotient_of_faithfullyFlat (K.centerQuotientι ≫ f) hf
    (le_antisymm (kernelHopfIdeal_centerQuotientι_comp_le f hf)
      ((CommHopfAlgCat.centerDefiningIdeal_le_iff _ _).mpr hker))
  asIso (liftCenterQuotient (K.centerQuotientι ≫ f) (kernelHopfIdeal_centerQuotientι_comp_le f hf))

section centerQuotientIsoOfFaithfullyFlat

variable {K : FiniteTypeCommHopfAlgCat.{u, u} k} (f : K.obj ⟶ H.obj)
  (hf : (K.centerQuotientι ≫ f).hom.toAlgHom.toRingHom.FaithfullyFlat)
  (hker : (CommHopfAlgCat.kernelHopfIdeal (K.centerQuotientι ≫ f)).IsCentral)

/-- The induced isomorphism of center quotients commutes with the projections. -/
@[reassoc (attr := simp)]
theorem centerQuotientIsoOfFaithfullyFlat_hom_comp_centerQuotientι :
    (centerQuotientIsoOfFaithfullyFlat f hf hker).hom ≫ H.centerQuotientι = K.centerQuotientι ≫ f :=
  liftCenterQuotient_comp_centerQuotientι _ (kernelHopfIdeal_centerQuotientι_comp_le f hf)

/-- The inverse of the induced isomorphism of center quotients commutes with the projections. -/
@[reassoc (attr := simp)]
theorem centerQuotientIsoOfFaithfullyFlat_inv_comp_centerQuotientι_comp :
    (centerQuotientIsoOfFaithfullyFlat f hf hker).inv ≫ K.centerQuotientι ≫ f = H.centerQuotientι :=
  (Iso.inv_comp_eq _).mpr
    (centerQuotientIsoOfFaithfullyFlat_hom_comp_centerQuotientι f hf hker).symm

/-- The induced isomorphism of center quotients is the only homomorphism commuting with the
projections. -/
theorem centerQuotientIsoOfFaithfullyFlat_hom_unique
    {g : K.centerQuotient.obj ⟶ H.centerQuotient.obj}
    (hg : g ≫ H.centerQuotientι = K.centerQuotientι ≫ f) :
    g = (centerQuotientIsoOfFaithfullyFlat f hf hker).hom :=
  liftCenterQuotient_unique _ (kernelHopfIdeal_centerQuotientι_comp_le f hf) g hg

/-- The identity induces the identity of the center quotient. -/
@[simp]
theorem centerQuotientIsoOfFaithfullyFlat_id :
    centerQuotientIsoOfFaithfullyFlat (𝟙 H.obj)
      ((Category.comp_id H.centerQuotientι).symm ▸ H.faithfullyFlat_centerQuotientι)
      ((Category.comp_id H.centerQuotientι).symm ▸ H.isCentral_kernelHopfIdeal_centerQuotientι) =
        Iso.refl _ :=
  Iso.ext (centerQuotientIsoOfFaithfullyFlat_hom_unique _ _ _ (by simp)).symm

section comp

variable {L : FiniteTypeCommHopfAlgCat.{u, u} k} (g : L.obj ⟶ K.obj)
  (hg : (L.centerQuotientι ≫ g).hom.toAlgHom.toRingHom.FaithfullyFlat)
  (hker' : (CommHopfAlgCat.kernelHopfIdeal (L.centerQuotientι ≫ g)).IsCentral)

/-- The isomorphisms of center quotients induced by homomorphisms respect composition. -/
@[simp]
theorem centerQuotientIsoOfFaithfullyFlat_trans :
    centerQuotientIsoOfFaithfullyFlat g hg hker' ≪≫ centerQuotientIsoOfFaithfullyFlat f hf hker =
      centerQuotientIsoOfFaithfullyFlat (g ≫ f) (faithfullyFlat_centerQuotientι_comp_comp f hf g hg)
        (isCentral_kernelHopfIdeal_centerQuotientι_comp_comp f hker g hker') :=
  Iso.ext (centerQuotientIsoOfFaithfullyFlat_hom_unique _ _ _ (by simp))

/-- Composing the isomorphisms of center quotients induced by two homomorphisms gives the
isomorphism induced by the composite. -/
@[reassoc (attr := simp)]
theorem centerQuotientIsoOfFaithfullyFlat_hom_comp_hom :
    (centerQuotientIsoOfFaithfullyFlat g hg hker').hom ≫
        (centerQuotientIsoOfFaithfullyFlat f hf hker).hom =
      (centerQuotientIsoOfFaithfullyFlat (g ≫ f)
        (faithfullyFlat_centerQuotientι_comp_comp f hf g hg)
        (isCentral_kernelHopfIdeal_centerQuotientι_comp_comp f hker g hker')).hom :=
  congrArg Iso.hom (centerQuotientIsoOfFaithfullyFlat_trans f hf hker g hg hker')

/-- Composing the inverses of the isomorphisms of center quotients induced by two homomorphisms
gives the inverse of the isomorphism induced by the composite. -/
@[reassoc (attr := simp)]
theorem centerQuotientIsoOfFaithfullyFlat_inv_comp_inv :
    (centerQuotientIsoOfFaithfullyFlat f hf hker).inv ≫
        (centerQuotientIsoOfFaithfullyFlat g hg hker').inv =
      (centerQuotientIsoOfFaithfullyFlat (g ≫ f)
        (faithfullyFlat_centerQuotientι_comp_comp f hf g hg)
        (isCentral_kernelHopfIdeal_centerQuotientι_comp_comp f hker g hker')).inv :=
  congrArg Iso.inv (centerQuotientIsoOfFaithfullyFlat_trans f hf hker g hg hker')

end comp

end centerQuotientIsoOfFaithfullyFlat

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
