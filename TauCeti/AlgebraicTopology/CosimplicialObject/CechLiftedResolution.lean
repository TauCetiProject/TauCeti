/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import TauCeti.CategoryTheory.Abelian.Projective.Ext
public import TauCeti.AlgebraicTopology.CosimplicialObject.CechResolution
public import TauCeti.CategoryTheory.Linear.LiftedFreeCoyoneda
import TauCeti.AlgebraicTopology.AlternatingCofaceMapComplex

/-!
# Čech resolutions with large coefficient modules

Lifting the free representables to the universe of the objects permits computing
Ext in a functor category with enough injectives. In particular the comparison to
the alternating-coface complex now lands in the original coefficient category.
-/

public noncomputable section

open CategoryTheory Opposite SimplicialObject AlgebraicTopology HomologicalComplex

universe u v

namespace CategoryTheory.CechCoproduct

variable {C : Type u} [Category.{v} C] {U : C} (X : CechCoproduct U)
  (R : Type v) [CommRing R]

/-- The augmented simplicial object of free modules on the Čech nerve. -/
abbrev largeFreeNerve : SimplicialObject.Augmented (C ⥤ ModuleCat.{max u v} R) :=
  ((Augmented.whiskering _ _).obj
    ((Functor.whiskeringRight C _ _).obj (freeCoyoneda.liftedFree R))).obj X.representableNerve

/-- The augmentation point is the constant rank-one module. -/
@[expose] def largePointIso :
    (X.largeFreeNerve R).right ≅ (Functor.const C).obj (ModuleCat.of R (ULift.{u} R)) :=
  NatIso.ofComponents (fun _ ↦ (ModuleCat.uliftFunctor.{u} R).mapIso
    (Functor.Monoidal.εIso (ModuleCat.free R)).symm)
    (fun {Y Z} g ↦ by
      change (freeCoyoneda.liftedFree.{v, u} R).map (𝟙 _) ≫ _ = _ ≫ 𝟙 _
      erw [Functor.map_id, Category.id_comp])

/-- The linearized Čech nerve resolves the constant rank-one module. -/
@[expose] def largeResolution (h : ∀ T : C, Nonempty (U ⟶ T)) :
    ProjectiveResolution ((Functor.const C).obj (ModuleCat.of R (ULift.{u} R))) where
  complex := (alternatingFaceMapComplex _).obj (X.largeFreeNerve R).left
  projective n := freeCoyoneda.projective_lifted (R := R) (X.obj n)
  π := AlternatingFaceMapComplex.ε.app (X.largeFreeNerve R) ≫
    (ChainComplex.single₀ _).map (X.largePointIso R).hom
  quasiIso := by
    apply (quasiIso_iff_comp_right _ ((ChainComplex.single₀ _).map (X.largePointIso R).hom)).mpr
    apply (HomologicalComplex.quasiIso_iff_evaluation _).mpr
    intro T
    obtain ⟨f⟩ := h T
    exact (X.extraDegeneracy f).map (freeCoyoneda.liftedFree.{v, u} R) |>.quasiIso_map_ε
      (X.largeFreeNerve R) ((evaluation C (ModuleCat R)).obj T)

variable {R} (h : ∀ T : C, Nonempty (U ⟶ T)) (F : C ⥤ ModuleCat.{max u v} R)

/-- Evaluation transforms precomposition with the alternating sum of the faces into
the alternating sum of the cofaces of the coefficient diagram. -/
theorem largeHomEquiv_d (n : ℕ)
    (φ : (freeCoyoneda.lifted.{u, v, u} R C).obj (op (X.obj n)) ⟶ F) :
    freeCoyoneda.liftedHomEquiv (X.obj (n + 1)) F
      ((X.largeResolution R h).complex.d (n + 1) n ≫ φ) =
    ((X.complex.obj F).d n (n + 1)).hom (freeCoyoneda.liftedHomEquiv (X.obj n) F φ) := by
  erw [AlternatingFaceMapComplex.obj_d_eq (X.largeFreeNerve R).left,
    AlternatingCofaceMapComplex.obj_d_eq (X.cosimplicial ⋙ F)]
  erw [Preadditive.sum_comp, map_sum, ModuleCat.hom_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  erw [Preadditive.zsmul_comp, map_zsmul, ModuleCat.hom_zsmul, LinearMap.smul_apply]
  exact congrArg ((-1 : ℤ) ^ i.val • ·)
    (freeCoyoneda.liftedHomEquiv_map_comp (X.cosimplicial.δ i) φ)

/-- The evaluation isomorphism for the lifted resolution. -/
@[expose] def largeLinearYonedaIso :
    (X.largeResolution R h).linearYonedaComplex R F ≅ X.complex.obj F :=
  HomologicalComplex.Hom.isoOfComponents (fun n ↦
    (freeCoyoneda.liftedHomEquiv (X.obj n) F).toModuleIso)
    (fun i j hij ↦ by
      obtain rfl : i + 1 = j := hij
      refine ModuleCat.hom_ext (LinearMap.ext fun φ ↦ ?_)
      exact (X.largeHomEquiv_d h F i φ).symm)

variable {F} {G : C ⥤ ModuleCat.{max u v} R}

/-- Evaluation in the lifted resolution commutes with changing the coefficients. -/
theorem largeLinearYonedaIso_naturality (g : F ⟶ G) :
    X.complex.map g ≫ (X.largeLinearYonedaIso h G).inv =
    (X.largeLinearYonedaIso h F).inv ≫
      (NatTrans.mapHomologicalComplex ((linearYoneda R _).map g) _).app
        (X.largeResolution R h).complex.op := by
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
  ext n : 1
  refine ModuleCat.hom_ext (LinearMap.ext fun φ ↦ ?_)
  rfl

variable [HasExt.{max u v} (C ⥤ ModuleCat.{max u v} R)]

/-- Ext from the constant lifted rank-one module computes Čech cohomology,
naturally in the coefficients. -/
def largeExtNatIso (n : ℕ) :
    X.complex ⋙ homologyFunctor (ModuleCat.{max u v} R) _ n ≅
      (Abelian.linearExtFunctor R (C ⥤ ModuleCat.{max u v} R) n).obj
        (op ((Functor.const C).obj (ModuleCat.of R (ULift.{u} R)))) :=
  NatIso.ofComponents (fun F ↦
    homologyMapIso (X.largeLinearYonedaIso h F).symm n ≪≫
      ((X.largeResolution R h).homologyLinearYonedaEquiv (k := R) (Y := F) n).toModuleIso)
    (fun {F G} g ↦ by
      simp only [Functor.comp_map, homologyFunctor_map, Iso.trans_hom, homologyMapIso_hom,
        Iso.symm_hom]
      rw [← Category.assoc, ← homologyMap_comp, X.largeLinearYonedaIso_naturality h g,
        homologyMap_comp, Category.assoc, Category.assoc]
      refine congrArg (_ ≫ ·) ?_
      exact ModuleCat.hom_ext (LinearMap.ext fun x ↦
        (X.largeResolution R h).homologyLinearYonedaEquiv_naturality_right g n x))

/-- Ext from the constant lifted rank-one module computes Čech cohomology. -/
def largeExtIso (F : C ⥤ ModuleCat.{max u v} R) (n : ℕ) :
    ModuleCat.of R (Abelian.Ext ((Functor.const C).obj (ModuleCat.of R (ULift.{u} R))) F n) ≅
      (X.complex.obj F).homology n :=
  ((X.largeExtNatIso (R := R) h n).app F).symm

end CategoryTheory.CechCoproduct
