/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Algebra.Homology.Single.Shift
public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.LongExactSequence
public import TauCeti.Algebra.Homology.DerivedCategory.Ext.Plus
import TauCeti.Algebra.Homology.CochainComplex.Plus.Functor
import TauCeti.Algebra.Homology.DerivedCategory.Plus.ShiftSequence
import TauCeti.CategoryTheory.Abelian.Injective.Ext

/-!
# The action of Ext classes on right derived functors

Let `F : C ⥤ D` be an additive functor of abelian categories, where `C` has enough injectives
and small Ext groups. An Ext class from `P` to `A` in degree `n` induces a morphism
`F(P) ⟶ RⁿF(A)` (`CategoryTheory.Functor.rightDerivedMapExt`). The action is additive
and natural in both variables and in `F`. Composing the class with
the class of a short exact sequence acts by the connecting morphism `Functor.rightDerivedδ`.
For a cocycle in an injective resolution `I`, the action of `InjectiveResolution.extMk`
is represented by the image of the cocycle.
If `F` is left exact, the action `F(P) ⟶ RⁿF(A)` of some class is an epimorphism
(`CategoryTheory.Functor.exists_epi_rightDerivedMapExt`), so the actions determine the maps out of
`RⁿF(A)`.
In degree zero the action is the image of the map followed by the comparison to the zeroth
right derived functor.

## References

* [Stacks Project, Tag 0152](https://stacks.math.columbia.edu/tag/0152), for the boundary of a
  short exact sequence in the derived category.
* [A. Grothendieck, *Cohomologie locale des faisceaux cohérents et théorèmes de Lefschetz locaux et
  globaux* (SGA 2)](https://arxiv.org/abs/math/0511279), Exposé V, §1, (1.4) and (1.5), for the
  composition of Ext classes as a homomorphism of `δ`-functors.
-/

public section

noncomputable section

open CategoryTheory Category DerivedCategory Abelian

universe w v v' u u'

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type u'} [Category.{v'} D] [Abelian D] {P A : C} {n : ℕ} [HasExt.{w} C]

namespace Functor

attribute [local instance] HasDerivedCategory.standard

variable [EnoughInjectives C] (F : C ⥤ D) [F.Additive]

section

variable [HasDerivedCategory C] [HasDerivedCategory D]

/-- The map on cohomology induced by the bounded below derived functor applied to the
shifted morphism representing `α`. -/
private def rightDerivedMapExtPlus (α : Ext P A n) :
    (Plus.homologyFunctor D 0).obj
        (F.rightDerivedFunctorPlus.obj ((Plus.singleFunctor C 0).obj P)) ⟶
      (Plus.homologyFunctor D n).obj
        (F.rightDerivedFunctorPlus.obj ((Plus.singleFunctor C 0).obj A)) :=
  (Plus.homologyFunctor D 0).shiftMap (α.plusHom.map F.rightDerivedFunctorPlus) 0 n (add_zero _)

/-! The next lemmas close with general lemmas on `shiftMap`, since
`(Plus.homologyFunctor D 0).shift n` is `Plus.homologyFunctor D n` by definition. -/

private lemma rightDerivedMapExtPlus_zero :
    F.rightDerivedMapExtPlus (0 : Ext P A n) = 0 := by
  rw [rightDerivedMapExtPlus, Ext.zero_plusHom, ShiftedHom.map_zero]
  exact (Plus.homologyFunctor D 0).shiftMap_zero _ _ _ _ _ _

private lemma rightDerivedMapExtPlus_add (α β : Ext P A n) :
    F.rightDerivedMapExtPlus (α + β) =
      F.rightDerivedMapExtPlus α + F.rightDerivedMapExtPlus β := by
  rw [rightDerivedMapExtPlus, Ext.add_plusHom, ShiftedHom.map_add]
  exact shiftMap_add _ _ _ _ _ _

private lemma rightDerivedMapExtPlus_mk₀_comp {Q : C} (g : Q ⟶ P) (α : Ext P A n) :
    F.rightDerivedMapExtPlus ((Ext.mk₀ g).comp α (zero_add n)) =
      (Plus.homologyFunctor D 0).map
          (F.rightDerivedFunctorPlus.map ((Plus.singleFunctor C 0).map g)) ≫
        F.rightDerivedMapExtPlus α := by
  have h : ((ShiftedHom.mk₀ (0 : ℤ) rfl ((Plus.singleFunctor C 0).map g)).comp α.plusHom
      (add_zero _)).map F.rightDerivedFunctorPlus =
      F.rightDerivedFunctorPlus.map ((Plus.singleFunctor C 0).map g) ≫
        α.plusHom.map F.rightDerivedFunctorPlus := by
    rw [ShiftedHom.map_comp, ShiftedHom.map_mk₀, ShiftedHom.mk₀_comp]
  rw [rightDerivedMapExtPlus, Ext.comp_plusHom, Ext.mk₀_plusHom, h]
  exact shiftMap_comp' _ _ _ _ _ _

omit [HasExt.{w} C] in
private lemma map_comp_mk₀_rightDerivedFunctorPlus {X Y Z : Plus C}
    (f : ShiftedHom X Y (n : ℤ)) (g : Y ⟶ Z) :
    (f.comp (ShiftedHom.mk₀ (0 : ℤ) rfl g) (zero_add _)).map F.rightDerivedFunctorPlus =
      f.map F.rightDerivedFunctorPlus ≫ (F.rightDerivedFunctorPlus.map g)⟦(n : ℤ)⟧' := by
  rw [ShiftedHom.map_comp, ShiftedHom.map_mk₀, ShiftedHom.comp_mk₀]

private lemma rightDerivedMapExtPlus_comp_mk₀ {B : C} (α : Ext P A n) (g : A ⟶ B) :
    F.rightDerivedMapExtPlus (α.comp (Ext.mk₀ g) (add_zero n)) =
      F.rightDerivedMapExtPlus α ≫ (Plus.homologyFunctor D n).map
        (F.rightDerivedFunctorPlus.map ((Plus.singleFunctor C 0).map g)) := by
  rw [rightDerivedMapExtPlus, Ext.comp_plusHom, Ext.mk₀_plusHom,
    map_comp_mk₀_rightDerivedFunctorPlus]
  exact shiftMap_comp _ _ _ _ _ _

private lemma rightDerivedMapExtPlus_comp_extClass {S : ShortComplex C} (α : Ext P S.X₃ n)
    (hS : S.ShortExact) (m : ℕ) (hm : n + 1 = m) :
    F.rightDerivedMapExtPlus (α.comp hS.extClass hm) =
      F.rightDerivedMapExtPlus α ≫
        (Plus.homologyFunctor D 0).homologySequenceδ
          (F.rightDerivedFunctorPlus.mapTriangle.obj hS.plusSingleTriangle) n m (by lia) := by
  rw [rightDerivedMapExtPlus, Ext.comp_plusHom, hS.extClass_plusHom]
  -- The third arrow of the image triangle defines the homology boundary.
  exact (congrArg (fun f ↦ (Plus.homologyFunctor D 0).shiftMap f 0 (m : ℤ) (add_zero _))
    (ShiftedHom.map_comp _ _ _ F.rightDerivedFunctorPlus)).trans
      (shiftMap_shiftedHom_comp (Plus.homologyFunctor D 0)
        (α.plusHom.map F.rightDerivedFunctorPlus)
        (ShiftedHom.map hS.plusSingleTriangle.mor₃ F.rightDerivedFunctorPlus)
        (k := (m : ℤ)) (by lia) 0 n m (add_zero _) (by lia))

open CochainComplex.HomComplex

private lemma rightDerivedMapExtPlus_comp_plusAugmentation (I : InjectiveResolution A)
    (z : Cocycle ((CochainComplex.singleFunctor C 0).obj P) I.cochainComplex (n : ℤ)) :
    F.rightDerivedMapExtPlus (I.extEquivCohomologyClass.symm (.mk z)) ≫
      (Plus.homologyFunctor D n).map (F.rightDerivedFunctorPlus.map I.plusAugmentation) =
    (Plus.homologyFunctor D 0).shiftMap
      ((CochainComplex.Plus.homOfCocycle (CochainComplex.Plus.single P 0)
        I.cochainComplexPlus z).map (Plus.Q ⋙ F.rightDerivedFunctorPlus)) 0 n (add_zero _) := by
  rw [ShiftedHom.comp_map]
  -- `(Plus.homologyFunctor D 0).shift n` is `Plus.homologyFunctor D n`.
  exact (shiftMap_comp _ _ _ _ _ _).symm.trans
    (congrArg (fun g ↦ (Plus.homologyFunctor D 0).shiftMap g 0 (n : ℤ) (add_zero _))
      ((F.map_comp_mk₀_rightDerivedFunctorPlus _ _).symm.trans
        (congrArg (ShiftedHom.map · F.rightDerivedFunctorPlus)
          (I.extEquivCohomologyClass_symm_mk_plusHom_comp z))))

private lemma toRightDerivedPlusZero_comp_rightDerivedMapExtPlus_comp (I : InjectiveResolution A)
    (z : Cocycle ((CochainComplex.singleFunctor C 0).obj P) I.cochainComplex (n : ℤ)) :
    (F.toRightDerivedPlusZero P ≫
        F.rightDerivedMapExtPlus (I.extEquivCohomologyClass.symm (.mk z))) ≫
      (Plus.homologyFunctor D n).map (F.rightDerivedFunctorPlus.map I.plusAugmentation) =
    (((HomologicalComplex.singleObjHomologySelfIso (.up ℤ) 0 (F.obj P)).inv ≫
        HomologicalComplex.homologyMap
          ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).inv.app P) 0) ≫
      (homologyFunctorFactors D 0).inv.app
        (F.mapCochainComplexPlus.obj (CochainComplex.Plus.single P 0)).obj ≫
      (Plus.homologyFunctor D 0).shiftMap
        (((CochainComplex.Plus.homOfCocycle (CochainComplex.Plus.single P 0)
          I.cochainComplexPlus z).map F.mapCochainComplexPlus).map Plus.Q) 0 n (add_zero _)) ≫
      (Plus.homologyFunctor D n).map
        (F.rightDerivedFunctorPlusUnit.app I.cochainComplexPlus) := by
  let y := CochainComplex.Plus.homOfCocycle (CochainComplex.Plus.single P 0) I.cochainComplexPlus z
  have sq := y.map_naturality F.rightDerivedFunctorPlusUnit
  rw [ShiftedHom.comp_mk₀, ShiftedHom.mk₀_comp, ShiftedHom.comp_map] at sq
  have hu : (Plus.homologyFunctor D 0).map
        (F.rightDerivedFunctorPlusUnit.app (CochainComplex.Plus.single P 0)) ≫
      (Plus.homologyFunctor D 0).shiftMap
        (y.map (Plus.Q ⋙ F.rightDerivedFunctorPlus)) 0 (n : ℤ) (add_zero _) =
      (Plus.homologyFunctor D 0).shiftMap
        ((y.map F.mapCochainComplexPlus).map Plus.Q) 0 (n : ℤ) (add_zero _) ≫
      (Plus.homologyFunctor D n).map
        (F.rightDerivedFunctorPlusUnit.app I.cochainComplexPlus) :=
    -- `(Plus.homologyFunctor D 0).shift n` is `Plus.homologyFunctor D n`.
    (Plus.homologyFunctor D 0).shift_map_comp_shiftMap_of_map_eq 0 (n : ℤ) (add_zero _)
      (congrArg ((Plus.homologyFunctor D 0).shift (0 : ℤ)).map sq.symm)
  exact (assoc _ _ _).trans ((congrArg (F.toRightDerivedPlusZero P ≫ ·)
    (F.rightDerivedMapExtPlus_comp_plusAugmentation I z)).trans
      (F.toRightDerivedPlusZero_comp_eq_of_map_unit_comp_eq hu))

private lemma rightDerivedMapExt_mk (z : Cocycle ((CochainComplex.singleFunctor C 0).obj P)
    (injectiveResolution A).cochainComplex (n : ℤ)) :
    F.toRightDerivedPlusZero P ≫
      F.rightDerivedMapExtPlus ((injectiveResolution A).extEquivCohomologyClass.symm (.mk z)) ≫
      (F.rightDerivedFunctorPlusHomologyIso n).hom.app A =
    (HomologicalComplex.singleObjHomologySelfIso (.up ℤ) 0 (F.obj P)).inv ≫
    HomologicalComplex.homologyMap
      ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).inv.app P) 0 ≫
    (HomologicalComplex.homologyFunctor D (.up ℤ) 0).shiftMap
      (ShiftedHom.map (Cocycle.equivHomShift.symm z) (F.mapHomologicalComplex _))
      0 n (add_zero _) ≫
    (HomologicalComplex.mapExtendHomologyIso F (injectiveResolution A).cocomplex
      ComplexShape.embeddingUpNat (j := n) (j' := (n : ℤ)) rfl).hom ≫
    (HomotopyCategory.homologyFunctorFactors D (.up ℕ) n).inv.app
      ((F.mapHomologicalComplex _).obj (injectiveResolution A).cocomplex) := by
  let I := injectiveResolution A
  let K := CochainComplex.Plus.single P 0
  let y := CochainComplex.Plus.homOfCocycle K I.cochainComplexPlus z
  let s := (HomologicalComplex.singleObjHomologySelfIso (.up ℤ) 0 (F.obj P)).inv ≫
    HomologicalComplex.homologyMap
      ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).inv.app P) 0
  -- `(Plus.homologyFunctor D i).obj (Plus.Q.obj L)` is `(homologyFunctor D i).obj (Q.obj L.obj)`.
  let w (i : ℤ) (L : CochainComplex.Plus D) :
      (Plus.homologyFunctor D i).obj (Plus.Q.obj L) ≅ L.obj.homology i :=
    (homologyFunctorFactors D i).app L.obj
  let m : (Plus.homologyFunctor D 0).obj (Plus.Q.obj (F.mapCochainComplexPlus.obj K)) ⟶
      (Plus.homologyFunctor D n).obj
        (Plus.Q.obj (F.mapCochainComplexPlus.obj I.cochainComplexPlus)) :=
    (Plus.homologyFunctor D 0).shiftMap ((y.map F.mapCochainComplexPlus).map Plus.Q)
      0 (n : ℤ) (add_zero _)
  have h := F.toRightDerivedPlusZero_comp_rightDerivedMapExtPlus_comp I z
  have hm : m ≫ (w n (F.mapCochainComplexPlus.obj I.cochainComplexPlus)).hom =
      (w 0 (F.mapCochainComplexPlus.obj K)).hom ≫
        (HomologicalComplex.homologyFunctor D (.up ℤ) 0).shiftMap
          (ShiftedHom.map (Cocycle.equivHomShift.symm z) (F.mapHomologicalComplex _))
          0 n (add_zero _) := by
    have hy : (y.map F.mapCochainComplexPlus).map (CochainComplex.Plus.ι D) =
        ShiftedHom.map (Cocycle.equivHomShift.symm z) (F.mapHomologicalComplex _) := by
      rw [shiftedHom_map_mapCochainComplexPlus_map_ι, CochainComplex.Plus.homOfCocycle_map_ι]
    have h' : m = (w 0 _).hom ≫ (HomologicalComplex.homologyFunctor D (.up ℤ) 0).shiftMap
        ((y.map F.mapCochainComplexPlus).map (CochainComplex.Plus.ι D)) 0 (n : ℤ) (add_zero _) ≫
        (w n _).inv :=
      -- By definition of `m` and `w`.
      ShiftedHom.shiftMap_homologyFunctor_map_plusQ (y.map F.mapCochainComplexPlus) 0 (n : ℤ)
        (add_zero _)
    rw [hy] at h'
    exact (Iso.eq_comp_inv _).mp (h'.trans (assoc _ _ _).symm)
  have hf : (s ≫ (w 0 (F.mapCochainComplexPlus.obj K)).inv ≫ m) ≫
      (w n (F.mapCochainComplexPlus.obj I.cochainComplexPlus)).hom =
      s ≫ (HomologicalComplex.homologyFunctor D (.up ℤ) 0).shiftMap
          (ShiftedHom.map (Cocycle.equivHomShift.symm z) (F.mapHomologicalComplex _))
          0 n (add_zero _) := by
    simp only [assoc, hm, Iso.inv_hom_id_assoc]
  -- `(F.mapCochainComplexPlus.obj I.cochainComplexPlus).obj`, used in `hf`, is
  -- `(F.mapHomologicalComplex _).obj I.cochainComplex` by definition.
  refine (assoc _ _ _).symm.trans
    ((F.comp_rightDerivedFunctorPlusHomologyIso_hom_app _ _ h).trans
      ((assoc _ _ _).symm.trans ((congrArg (· ≫ _) hf).trans ?_)))
  simp only [s, assoc]

end

/-- The additive action of Ext classes from `P` to `A` on the right derived functors of
an additive functor out of an abelian category with enough injectives and small Ext groups. -/
def rightDerivedMapExt : Ext.{w} P A n →+ (F.obj P ⟶ (F.rightDerived n).obj A) where
  toFun α := F.toRightDerivedPlusZero P ≫ F.rightDerivedMapExtPlus α ≫
    (F.rightDerivedFunctorPlusHomologyIso n).hom.app A
  map_zero' := by
    rw [rightDerivedMapExtPlus_zero, Limits.zero_comp, Limits.comp_zero]
  map_add' α β := by
    rw [rightDerivedMapExtPlus_add, Preadditive.add_comp, Preadditive.comp_add]

/-- The action of an Ext class is computed by the shifted homology map of its bounded
below representative, for any choice of the two derived categories. -/
lemma rightDerivedMapExt_def [HasDerivedCategory C] [HasDerivedCategory D] (α : Ext P A n) :
    F.rightDerivedMapExt α = F.toRightDerivedPlusZero P ≫
      (Plus.homologyFunctor D 0).shiftMap
        (α.plusHom.map F.rightDerivedFunctorPlus) 0 n (add_zero _) ≫
      (F.rightDerivedFunctorPlusHomologyIso n).hom.app A := by
  obtain ⟨x, hx, rfl⟩ := (injectiveResolution A).extMk_surjective α (n + 1) rfl
  rw [InjectiveResolution.extMk]
  -- On a cocycle both choices give the same map of complexes.
  unfold rightDerivedMapExt
  dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [rightDerivedMapExt_mk]
  -- `rightDerivedMapExtPlus` is the shifted homology map on the right.
  exact (F.rightDerivedMapExt_mk _).symm

/-- `rightDerivedMapExt_def` in terms of `rightDerivedMapExtPlus`. -/
private lemma rightDerivedMapExt_eq [HasDerivedCategory C] [HasDerivedCategory D]
    (α : Ext P A n) :
    F.rightDerivedMapExt α = F.toRightDerivedPlusZero P ≫ F.rightDerivedMapExtPlus α ≫
      (F.rightDerivedFunctorPlusHomologyIso n).hom.app A :=
  F.rightDerivedMapExt_def α

/-- Acting by `α.comp hS.extClass` for a short exact sequence `hS` equals acting by `α` and
then applying the derived connecting morphism. -/
@[simp, reassoc]
lemma rightDerivedMapExt_comp_extClass {S : ShortComplex C} (α : Ext P S.X₃ n)
    (hS : S.ShortExact) (m : ℕ) (hm : n + 1 = m) :
    F.rightDerivedMapExt (α.comp hS.extClass hm) =
      F.rightDerivedMapExt α ≫ F.rightDerivedδ hS n m hm := by
  rw [rightDerivedMapExt_eq, rightDerivedMapExt_eq, assoc, assoc,
    rightDerivedFunctorPlusHomologyIso_hom_app_comp_rightDerivedδ,
    rightDerivedMapExtPlus_comp_extClass]
  -- The third object of the image of `hS.plusSingleTriangle`, where the boundary starts, is the
  -- image of the single complex of `S.X₃` by definition.
  exact congrArg (F.toRightDerivedPlusZero P ≫ ·) (assoc _ _ _)

open HomologicalComplex

/-- For any injective resolution `I`, applying the functor to a cocycle represents the
action of `InjectiveResolution.extMk`. For `I.cocomplex.extMk` the representative acquires
the factor `(-1)^(n(n+1)/2)`. -/
@[reassoc (attr := simp)]
lemma rightDerivedMapExt_extMk_comp_isoRightDerivedObj_hom (I : InjectiveResolution A)
    (x : P ⟶ I.cocomplex.X n) (m : ℕ) (hm : n + 1 = m) (hx : x ≫ I.cocomplex.d n m = 0) :
    F.rightDerivedMapExt (I.extMk x m hm hx) ≫ (I.isoRightDerivedObj F n).hom =
      ((F.mapHomologicalComplex _).obj I.cocomplex).liftCycles
        (F.map x) m (by simp [hm]) (F.map_comp_mapHomologicalComplex_d hx) ≫
      ((F.mapHomologicalComplex _).obj I.cocomplex).homologyπ n := by
  subst m
  let J := injectiveResolution A
  let φ : I.Hom J (𝟙 A) := ⟨InjectiveResolution.desc (𝟙 A) J I, by simp⟩
  have hext := InjectiveResolution.extMk_comp_mk₀ x (n + 1) rfl hx φ
  rw [Ext.comp_mk₀_id] at hext
  have hinv : homologyMap ((F.mapHomologicalComplex _).map φ.hom) n ≫
      (HomotopyCategory.homologyFunctorFactors D (.up ℕ) n).inv.app _ =
      (I.isoRightDerivedObj F n).inv := by
    rw [I.isoRightDerivedObj_eq_mapIso, Iso.trans_inv, mapIso_inv, mapIso_inv]
    -- `I.iso.inv` is by definition the class of `φ.hom` in the homotopy category, and `F` acts on
    -- such a class through the representing map of complexes.
    exact (HomotopyCategory.homologyFunctorFactors D (.up ℕ) n).inv.naturality
      ((F.mapHomologicalComplex _).map φ.hom)
  have hx' : (x ≫ φ.hom.f n) ≫ J.cocomplex.d n (n + 1) = 0 := by
    rw [assoc, φ.hom.comm, reassoc_of% hx, Limits.zero_comp]
  have hl : ((F.mapHomologicalComplex _).obj J.cocomplex).liftCycles (F.map (x ≫ φ.hom.f n))
        (n + 1) (by simp) (F.map_comp_mapHomologicalComplex_d hx') ≫
      ((F.mapHomologicalComplex _).obj J.cocomplex).homologyπ n =
      (((F.mapHomologicalComplex _).obj I.cocomplex).liftCycles (F.map x) (n + 1)
        (by simp) (F.map_comp_mapHomologicalComplex_d hx) ≫
        ((F.mapHomologicalComplex _).obj I.cocomplex).homologyπ n) ≫
      homologyMap ((F.mapHomologicalComplex _).map φ.hom) n := by
    -- `rw [assoc]` would also rewrite inside the proofs that `liftCycles` takes as arguments.
    refine Eq.trans ?_ (assoc _ _ _).symm
    rw [homologyπ_naturality, liftCycles_comp_cyclesMap_assoc]
    simp only [Functor.mapHomologicalComplex_map_f, Functor.map_comp]
  apply (Iso.eq_comp_inv _).mp
  rw [hext, InjectiveResolution.extMk, rightDerivedMapExt_eq, ← hinv]
  -- `J.cochainComplexXIso` is the extension by zero `J.cocomplex.extendXIso` by definition, and
  -- `(HomologicalComplex.homologyFunctor D _ n).obj L` is `L.homology n`.
  exact ((F.rightDerivedMapExt_mk _).trans
    (shiftMap_map_fromSingleMk_assoc F J.cocomplex (x ≫ φ.hom.f n) hx' _)).trans
      ((assoc _ _ _).symm.trans ((congrArg (· ≫ _) hl).trans (assoc _ _ _)))

/-- The action of a degree-zero class is the image of the morphism followed by the
canonical comparison to the zeroth right derived functor. -/
@[simp, reassoc]
lemma rightDerivedMapExt_mk₀ (g : P ⟶ A) :
    F.rightDerivedMapExt (Ext.mk₀.{w} g) = F.map g ≫ F.toRightDerivedZero.app A := by
  let I := injectiveResolution A
  rw [← Ext.comp_mk₀_id (Ext.mk₀ g), ← I.extMk_ι_f_zero, I.mk₀_comp_extMk]
  apply (cancel_mono (I.isoRightDerivedObj F 0).hom).mp
  rw [rightDerivedMapExt_extMk_comp_isoRightDerivedObj_hom, I.toRightDerivedZero_eq]
  simp only [isoHomologyπ_hom, assoc, Iso.inv_hom_id, comp_id]
  rw [← assoc]
  congr 1
  apply (cancel_mono (iCycles _ _)).mp
  rw [liftCycles_i, assoc, InjectiveResolution.toRightDerivedZero'_comp_iCycles, F.map_comp]

/-- Precomposition of an Ext class by a morphism acts by precomposition by its image. -/
@[simp, reassoc]
lemma rightDerivedMapExt_mk₀_comp {Q : C} (g : Q ⟶ P) (α : Ext P A n) :
    F.rightDerivedMapExt ((Ext.mk₀ g).comp α (zero_add n)) =
      F.map g ≫ F.rightDerivedMapExt α := by
  rw [rightDerivedMapExt_eq, rightDerivedMapExt_eq, rightDerivedMapExtPlus_mk₀_comp, assoc,
    toRightDerivedPlusZero_naturality_assoc]

/-- Postcomposition of an Ext class by a morphism acts by postcomposition by its image
under the corresponding right derived functor. -/
@[simp, reassoc]
lemma rightDerivedMapExt_comp_mk₀ {B : C} (α : Ext P A n) (g : A ⟶ B) :
    F.rightDerivedMapExt (α.comp (Ext.mk₀ g) (add_zero n)) =
      F.rightDerivedMapExt α ≫ (F.rightDerived n).map g := by
  have h : (Plus.homologyFunctor D n).map
        (F.rightDerivedFunctorPlus.map ((Plus.singleFunctor C 0).map g)) ≫
      (F.rightDerivedFunctorPlusHomologyIso n).hom.app B =
      (F.rightDerivedFunctorPlusHomologyIso n).hom.app A ≫ (F.rightDerived n).map g := by
    simpa only [comp_map] using (F.rightDerivedFunctorPlusHomologyIso n).hom.naturality g
  rw [rightDerivedMapExt_eq, rightDerivedMapExt_eq, rightDerivedMapExtPlus_comp_mk₀, assoc, assoc,
    assoc, h]

/-- The action of Ext classes on right derived functors is natural in the additive functor. -/
@[reassoc]
lemma rightDerivedMapExt_naturality_functor {F₁ F₂ : C ⥤ D} [F₁.Additive] [F₂.Additive]
    (τ : F₁ ⟶ F₂) (α : Ext P A n) :
    F₁.rightDerivedMapExt α ≫ (τ.rightDerived n).app A = τ.app P ≫ F₂.rightDerivedMapExt α := by
  let I := injectiveResolution A
  obtain ⟨x, hx, rfl⟩ := I.extMk_surjective α (n + 1) rfl
  apply (cancel_mono (I.isoRightDerivedObj F₂ n).hom).mp
  simp only [assoc, I.rightDerived_app_eq, Iso.inv_hom_id, comp_id, homologyFunctor_map,
    rightDerivedMapExt_extMk_comp_isoRightDerivedObj_hom_assoc, homologyπ_naturality,
    rightDerivedMapExt_extMk_comp_isoRightDerivedObj_hom, liftCycles_comp_cyclesMap_assoc,
    comp_liftCycles_assoc, NatTrans.mapHomologicalComplex_app_f, τ.naturality]

open Limits in
variable (A n) in
/-- For a left exact functor `F`, the action `F(P) ⟶ RⁿF(A)` of some Ext class from some object `P`
to `A` is an epimorphism. -/
lemma exists_epi_rightDerivedMapExt [PreservesFiniteLimits F] :
    ∃ (P : C) (α : Ext.{w} P A n), Epi (F.rightDerivedMapExt α) := by
  -- Take the class of the inclusion of the cocycles in degree `n` of an injective resolution.
  let I := injectiveResolution A
  let d := I.cocomplex.d n (n + 1)
  let K := (F.mapHomologicalComplex (.up ℕ)).obj I.cocomplex
  refine ⟨Limits.kernel d, I.extMk (Limits.kernel.ι d) (n + 1) rfl (Limits.kernel.condition d), ?_⟩
  have hz : F.map (Limits.kernel.ι d) ≫ K.d n (n + 1) = 0 :=
    F.map_comp_mapHomologicalComplex_d (Limits.kernel.condition d)
  let hk : IsLimit (KernelFork.ofι (F.map (Limits.kernel.ι d)) hz) :=
    isLimitOfHasKernelOfPreservesLimit F d
  -- Both `F (ker d)` and the cycles of `F (I)` are kernels of `F (d)`.
  have hl : K.liftCycles (F.map (Limits.kernel.ι d)) (n + 1) (by simp) hz =
      (hk.conePointUniqueUpToIso (K.cyclesIsKernel n (n + 1) (by simp))).hom := by
    rw [← cancel_mono (K.iCycles n), K.liftCycles_i]
    -- At `zero` the legs of the two kernel cones are `F (kernel.ι d)` and `K.iCycles n`.
    exact (hk.conePointUniqueUpToIso_hom_comp _ WalkingParallelPair.zero).symm
  rw [← epi_comp_iff_of_isIso _ (I.isoRightDerivedObj F n).hom,
    rightDerivedMapExt_extMk_comp_isoRightDerivedObj_hom]
  have : Epi (K.liftCycles (F.map (Limits.kernel.ι d)) (n + 1) (by simp) hz) := by
    rw [hl]
    infer_instance
  -- `K` is the complex in the goal.
  exact epi_comp (K.liftCycles _ _ _ hz) (K.homologyπ n)

end Functor

end CategoryTheory
