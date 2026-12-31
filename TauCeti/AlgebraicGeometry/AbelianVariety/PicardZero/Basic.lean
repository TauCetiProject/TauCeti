/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Dimension.Basic
public import TauCeti.AlgebraicGeometry.AbelianVariety.NeronSeveri
public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.Curve.AlgebraicEquivalence
public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.MonoidScheme.AlgebraicEquivalence
import TauCeti.AlgebraicGeometry.AbelianVariety.Projectivity
import TauCeti.AlgebraicGeometry.Curves.Degree.Criterion
import TauCeti.AlgebraicGeometry.GroupScheme.Mumford.Surjective

/-!
# Picard zero on abelian varieties

The normalized Mumford family identifies translation-invariant and algebraically trivial
classes on each geometric fibre of an abelian variety. This comparison on rigidified classes
holds over every test scheme. For abelian curves these classes can also be detected by Euler
degree: a nonzero degree would make the class or its inverse ample.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite
open TauCeti.GroupScheme TauCeti.AlgebraicGeometry.LineBundleClass
open scoped CategoryTheory.MonObj

universe u

namespace TauCeti.AlgebraicGeometry.AbelianVariety

variable {k : Type u} [Field k] (A : AbelianVariety k)

private theorem eulerDegree_nonpos_of_mem_picZero (hA : A.dim = 1)
    {a : LineBundleClass A.toScheme} (ha : a ∈ A.picZero) :
    letI : A.toScheme.Over (Spec (.of k)) := OverClass.fromOver A.toOver
    eulerDegree k a ≤ 0 := by
  let : A.toScheme.Over (Spec (.of k)) := OverClass.fromOver A.toOver
  have : A.toScheme.IsProjectiveOver k := A.isProjectiveOver
  have : RelativeDimensionLE 1 (A.toScheme ↘ Spec (.of k)) :=
    (relativeDimensionLE_iff_of_field _).mpr hA.le
  exact le_of_not_gt fun h ↦ one_ne_zero (hA.symm.trans
    (dim_eq_zero_of_isAmple_of_mem_picZero (isAmple_of_eulerDegree_pos k h) ha))

/-- A translation-invariant line bundle on an abelian curve has degree zero. -/
theorem eulerDegree_eq_zero_of_mem_picZero (hA : A.dim = 1)
    {a : LineBundleClass A.toScheme} (ha : a ∈ A.picZero) :
    letI : A.toScheme.Over (Spec (.of k)) := OverClass.fromOver A.toOver
    eulerDegree k a = 0 := by
  let : A.toScheme.Over (Spec (.of k)) := OverClass.fromOver A.toOver
  have : IsProper (A.toScheme ↘ Spec (.of k)) := A.isProper
  have : SmoothOfRelativeDimension 1 (A.toScheme ↘ Spec (.of k)) :=
    A.smoothOfRelativeDimension_of_dim_eq hA
  have h := A.eulerDegree_nonpos_of_mem_picZero hA (A.picZero.inv_mem ha)
  rw [eulerDegree_inv_of_isIntegral] at h
  exact le_antisymm (A.eulerDegree_nonpos_of_mem_picZero hA ha) (neg_nonpos.mp h)

/-- On an abelian curve, the Mumford kernel is the subgroup of algebraically trivial classes. -/
theorem picZero_eq_algebraicallyTrivial (hA : A.dim = 1) :
    A.picZero = A.toOver.hom.algebraicallyTrivial := by
  have := A.smoothOfRelativeDimension_of_dim_eq hA
  refine le_antisymm ?_ A.algebraicallyTrivial_le_picZero
  intro a ha
  exact (mem_algebraicallyTrivial_iff_eulerDegree_eq_zero A.toOver.hom A.zeroSection
    A.zeroSection_comp_toOver_hom a).mpr (A.eulerDegree_eq_zero_of_mem_picZero hA ha)

/-- On an abelian curve, the Mumford kernel is detected by Euler degree. -/
theorem mem_picZero_iff_eulerDegree_eq_zero (hA : A.dim = 1) (a : LineBundleClass A.toScheme) :
    a ∈ A.picZero ↔
      letI : A.toScheme.Over (Spec (.of k)) := OverClass.fromOver A.toOver
      eulerDegree k a = 0 := by
  have := A.smoothOfRelativeDimension_of_dim_eq hA
  rw [A.picZero_eq_algebraicallyTrivial hA]
  exact mem_algebraicallyTrivial_iff_eulerDegree_eq_zero A.toOver.hom A.zeroSection
    A.zeroSection_comp_toOver_hom a

attribute [local instance] baseChangeMonObj

private theorem mumfordClass_fieldBaseChange_eq_one_iff
    {K : Type u} [Field K] [Algebra k K]
    (c : LineBundleClass (pullback (Spec.map (CommRingCat.ofHom (algebraMap k K)))
      A.toOver.hom)) :
    mumfordClass (Over.mk (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k K)))
      A.toOver.hom)) c = 1 ↔ (pullback (A.fieldBaseChangeSymmetry K).hom.left c) ∈
        (A.baseChange K).picZero := by
  let e := A.fieldBaseChangeSymmetry K
  have : IsMonHom e.hom := A.isMonHom_fieldBaseChangeSymmetry K
  rw [picZero, MonoidHom.mem_ker]
  exact (mumfordClass_pullback_eq_one_iff_of_isIso e.hom.left
    ((Category.comp_id _).trans (Over.w e.hom).symm)
    ((Over.one_hom_left e.hom).trans (Category.id_comp _).symm) (Over.mul_hom_left e.hom) c).symm

private theorem algebraicallyTrivial_of_mumfordClass_eq_one [IsAlgClosed k]
    {d : LineBundleClass A.toScheme} (hd : mumfordClass A.toOver d = 1) :
    d ∈ A.toOver.hom.algebraicallyTrivial := by
  let G := A.toOver
  obtain ⟨c, hc⟩ := A.exists_isAmple
  obtain ⟨a, ha⟩ := exists_pairing_eq_of_mem_ker_mumfordClass hc (MonoidHom.mem_ker.mpr hd)
  let z : 𝟙_ (Over (Spec (.of k))) ⟶ G := 1
  have h := G.hom.algebraicallyEquivalent_of_family G.hom a.left z.left
    (a.w.trans Over.tensorUnit_hom) (z.w.trans Over.tensorUnit_hom)
    (pairing c (snd G G) (fst G G))
  have hpoint (x : 𝟙_ (Over (Spec (.of k))) ⟶ G) :
      pullback (baseChangeSection G.hom x.left (x.w.trans Over.tensorUnit_hom) G)
        (pairing c (snd G G) (fst G G)) = pairing c (toUnit G ≫ x) (𝟙 G) := by
    rw [baseChangeSection_eq_lift_left, pullback_pairing, lift_snd, lift_fst]
  change G.hom.AlgebraicallyEquivalent
    (pullback (baseChangeSection G.hom a.left (a.w.trans Over.tensorUnit_hom) G) _)
    (pullback (baseChangeSection G.hom z.left (z.w.trans Over.tensorUnit_hom) G) _) at h
  rw [hpoint a, hpoint z, ha] at h
  refine (G.hom.mem_algebraicallyTrivial d).mpr ?_
  simpa only [z, MonObj.comp_one, pairing_one_left] using h

/-- Over an algebraically closed field, the Mumford kernel is the subgroup of algebraically
trivial classes. -/
theorem picZero_eq_algebraicallyTrivial_of_isAlgClosed [IsAlgClosed k] :
    A.picZero = A.toOver.hom.algebraicallyTrivial :=
  le_antisymm (fun _ h ↦ A.algebraicallyTrivial_of_mumfordClass_eq_one (MonoidHom.mem_ker.mp h))
    A.algebraicallyTrivial_le_picZero

/-- A rigidified class on an abelian variety lies in `Pic⁰` exactly when it is algebraically
trivial on every geometric fibre. -/
theorem rigidifiedPicardZeroSubgroup_eq_algebraicallyTrivial (T : Over (Spec (.of k))) :
    rigidifiedPicardZeroSubgroup A.toOver T = rigidifiedAlgebraicallyTrivialSubgroup
      A.toOver.hom A.zeroSection A.zeroSection_comp_toOver_hom T := by
  refine le_antisymm ?_ (rigidifiedAlgebraicallyTrivialSubgroup_le_rigidifiedPicardZeroSubgroup _ T)
  intro a ha
  rw [mem_rigidifiedAlgebraicallyTrivialSubgroup_iff]
  rw [mem_rigidifiedPicardZeroSubgroup_iff] at ha
  intro Ω _ _ t
  let g := t ≫ T.hom
  obtain ⟨alg, hg⟩ : ∃ alg : Algebra k Ω,
      Spec.map (CommRingCat.ofHom alg.algebraMap) = g := by
    refine ⟨(Spec.preimage g).hom.toAlgebra, ?_⟩
    rw [RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom, Spec.map_preimage]
  let : Algebra k Ω := alg
  change Spec.map (CommRingCat.ofHom (algebraMap k Ω)) = t ≫ T.hom at hg
  -- Abstract over the class before transporting along the equality of fibre maps.
  suffices ∀ c : LineBundleClass (pullback (t ≫ T.hom) A.toOver.hom),
      mumfordClass (Over.mk (pullback.fst (t ≫ T.hom) A.toOver.hom)) c = 1 →
      c ∈ (pullback.fst (t ≫ T.hom) A.toOver.hom).algebraicallyTrivial from
    this _ (ha Ω t)
  rw [← hg]
  intro c hm
  let e := A.fieldBaseChangeSymmetry Ω
  have ht := (A.mumfordClass_fieldBaseChange_eq_one_iff c).mp hm
  rw [(A.baseChange Ω).picZero_eq_algebraicallyTrivial_of_isAlgClosed] at ht
  let p := pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k Ω))) A.toOver.hom
  have hw : e.inv.left ≫ (A.baseChange Ω).toOver.hom = p ≫ 𝟙 _ :=
    (Over.w e.inv).trans ((Over.mk_hom p).trans (Category.comp_id p).symm)
  have ht' := AlgebraicGeometry.Scheme.Hom.pullback_mem_algebraicallyTrivial_of_mem e.inv.left
    (g := p) (q := 𝟙 _) hw ht
  rwa [LineBundleClass.pullback_comp, ← Over.comp_left, Iso.inv_hom_id, Over.id_left,
    LineBundleClass.pullback_id] at ht'

variable (hA : A.dim = 1)

include hA

/-- Membership in the translation-invariant and the degree-zero rigidified subgroups agrees
on all tests, including nonreduced ones. -/
theorem mem_rigidifiedPicardZeroSubgroup_iff_degreeZero {T : Over (Spec (.of k))}
    (a : RigidifiedLineBundleClass
      (baseChangeSection A.toOver.hom A.zeroSection A.zeroSection_comp_toOver_hom T)) :
    letI := A.smoothOfRelativeDimension_of_dim_eq hA
    a ∈ rigidifiedPicardZeroSubgroup A.toOver T ↔
      (a : (rigidifiedPicardFunctor A.toOver.hom A.zeroSection
        A.zeroSection_comp_toOver_hom).obj (op T)) ∈
        rigidifiedPicardDegreeZeroSubgroup A.toOver.hom A.zeroSection
        A.zeroSection_comp_toOver_hom (op T) := by
  let := A.smoothOfRelativeDimension_of_dim_eq hA
  rw [A.rigidifiedPicardZeroSubgroup_eq_algebraicallyTrivial T]
  exact mem_rigidifiedAlgebraicallyTrivialSubgroup_iff_degreeZero _ _ _ a

section Comparison

variable [SmoothOfRelativeDimension 1 A.toOver.hom]

private theorem rigidifiedPicardZero_mem_relativePicardDegreeZero
    (T : (Over (Spec (.of k)))ᵒᵖ) (a : (rigidifiedPicardZeroFunctor A.toOver).obj T) :
    (rigidifiedPicardZeroFunctorι A.toOver ≫ (rigidifiedPicardFunctorIso A.toOver.hom
      A.zeroSection A.zeroSection_comp_toOver_hom).hom).app T a ∈
      (relativePicardDegreeZeroSubfunctor A.toOver.hom).obj T := by
  rw [NatTrans.comp_app, CommGrpCat.comp_apply,
    ← mem_relativePicardDegreeZeroSubgroup_iff, ← mem_rigidifiedPicardDegreeZeroSubgroup_iff]
  exact (A.mem_rigidifiedPicardZeroSubgroup_iff_degreeZero hA (T := T.unop) _).mp
    (rigidifiedPicardZeroFunctorι_app_mem A.toOver a)

private def rigidifiedPicardZeroToDegreeZero :
    rigidifiedPicardZeroFunctor A.toOver ⟶
      rigidifiedPicardDegreeZeroFunctor A.toOver.hom A.zeroSection
        A.zeroSection_comp_toOver_hom :=
  relativePicardDegreeZeroFunctor.lift A.toOver.hom (H := 𝟭 _)
      (rigidifiedPicardZeroFunctorι A.toOver ≫ (rigidifiedPicardFunctorIso A.toOver.hom
        A.zeroSection A.zeroSection_comp_toOver_hom).hom)
      (A.rigidifiedPicardZero_mem_relativePicardDegreeZero hA) ≫
    relativePicardDegreeZeroToRigidified A.toOver.hom A.zeroSection
      A.zeroSection_comp_toOver_hom

private theorem rigidifiedPicardZeroToDegreeZero_comp_ι :
    A.rigidifiedPicardZeroToDegreeZero hA ≫ rigidifiedPicardDegreeZeroFunctorι
      A.toOver.hom A.zeroSection A.zeroSection_comp_toOver_hom =
        rigidifiedPicardZeroFunctorι A.toOver := by
  simp only [rigidifiedPicardZeroToDegreeZero, Category.assoc,
    relativePicardDegreeZeroToRigidified_comp_rigidifiedPicardDegreeZeroFunctorι,
    relativePicardDegreeZeroFunctor.lift_comp_ι'_assoc, Iso.hom_inv_id, Category.comp_id]

private def rigidifiedPicardDegreeZeroToPicardZero :
    rigidifiedPicardDegreeZeroFunctor A.toOver.hom A.zeroSection A.zeroSection_comp_toOver_hom ⟶
      rigidifiedPicardZeroFunctor A.toOver :=
  rigidifiedPicardZeroFunctor.lift A.toOver (H := 𝟭 _)
    (rigidifiedPicardDegreeZeroFunctorι A.toOver.hom A.zeroSection A.zeroSection_comp_toOver_hom)
    fun _ a ↦ (A.mem_rigidifiedPicardZeroSubgroup_iff_degreeZero hA _).mpr <|
      rigidifiedPicardDegreeZeroFunctorι_app_mem A.toOver.hom A.zeroSection
        A.zeroSection_comp_toOver_hom a

private theorem rigidifiedPicardDegreeZeroToPicardZero_comp_ι :
    A.rigidifiedPicardDegreeZeroToPicardZero hA ≫ rigidifiedPicardZeroFunctorι A.toOver =
      rigidifiedPicardDegreeZeroFunctorι A.toOver.hom A.zeroSection A.zeroSection_comp_toOver_hom :=
  rigidifiedPicardZeroFunctor.lift_comp_ι A.toOver (H := 𝟭 _) _ _

end Comparison

/-- The rigidified Picard-zero functor of an abelian curve is naturally isomorphic to its
rigidified degree-zero functor, by the identity on underlying rigidified classes. -/
def rigidifiedPicardZeroIsoDegreeZero :
    letI := A.smoothOfRelativeDimension_of_dim_eq hA
    rigidifiedPicardZeroFunctor A.toOver ≅
      rigidifiedPicardDegreeZeroFunctor A.toOver.hom A.zeroSection
        A.zeroSection_comp_toOver_hom := by
  letI := A.smoothOfRelativeDimension_of_dim_eq hA
  refine ⟨A.rigidifiedPicardZeroToDegreeZero hA,
    A.rigidifiedPicardDegreeZeroToPicardZero hA, ?_, ?_⟩
  · apply (cancel_mono (rigidifiedPicardZeroFunctorι A.toOver)).mp
    rw [Category.assoc, rigidifiedPicardDegreeZeroToPicardZero_comp_ι,
      rigidifiedPicardZeroToDegreeZero_comp_ι, Category.id_comp]
  · let incl := rigidifiedPicardDegreeZeroFunctorι A.toOver.hom A.zeroSection
      A.zeroSection_comp_toOver_hom
    have : ∀ T, Mono (incl.app T) := fun T ↦ ConcreteCategory.mono_of_injective _
      (rigidifiedPicardDegreeZeroFunctorι_app_injective A.toOver.hom A.zeroSection
        A.zeroSection_comp_toOver_hom T)
    have : Mono incl := NatTrans.mono_of_mono_app incl
    apply (cancel_mono incl).mp
    dsimp only [incl]
    rw [Category.assoc, rigidifiedPicardZeroToDegreeZero_comp_ι,
      rigidifiedPicardDegreeZeroToPicardZero_comp_ι, Category.id_comp]

/-- The comparison commutes with inclusion into the full rigidified Picard functor. -/
@[reassoc (attr := simp)]
theorem rigidifiedPicardZeroIsoDegreeZero_hom_comp_ι :
    letI := A.smoothOfRelativeDimension_of_dim_eq hA
    (A.rigidifiedPicardZeroIsoDegreeZero hA).hom ≫ rigidifiedPicardDegreeZeroFunctorι
      A.toOver.hom A.zeroSection A.zeroSection_comp_toOver_hom =
        rigidifiedPicardZeroFunctorι A.toOver := by
  let := A.smoothOfRelativeDimension_of_dim_eq hA
  exact A.rigidifiedPicardZeroToDegreeZero_comp_ι hA

/-- The inverse comparison also preserves the full rigidified class. -/
@[reassoc (attr := simp)]
theorem rigidifiedPicardZeroIsoDegreeZero_inv_comp_ι :
    letI := A.smoothOfRelativeDimension_of_dim_eq hA
    (A.rigidifiedPicardZeroIsoDegreeZero hA).inv ≫ rigidifiedPicardZeroFunctorι A.toOver =
      rigidifiedPicardDegreeZeroFunctorι A.toOver.hom A.zeroSection
        A.zeroSection_comp_toOver_hom := by
  let := A.smoothOfRelativeDimension_of_dim_eq hA
  exact A.rigidifiedPicardDegreeZeroToPicardZero_comp_ι hA

end TauCeti.AlgebraicGeometry.AbelianVariety
