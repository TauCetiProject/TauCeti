/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.ZModuleEquivalence
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Products
public import TauCeti.AlgebraicTopology.GeneralizedCohomology.Reduced.CohomologyTheory

/-!
# Reduced homology theories on pointed CW complexes

A reduced homology theory has covariant functors in all integer degrees. The suspension
isomorphism raises degree by one, and the inclusions into a wedge exhibit its homology as
a coproduct. In particular, a class in the homology of an infinite wedge with values in
abelian groups has finite support among the summands. No dimension axiom is imposed.

The interface follows `TauCeti.ReducedCohomologyTheory` and the morphisms of Mathlib's
`TopPair.HomologyPretheory`. Passing to the opposite target turns the coproduct into a
product and reverses the cofiber sequence. Using the *inverse* suspension isomorphism
then gives a reduced cohomology theory with the same grading. This lets us use the
cohomological vanishing results also for homology.

* `TauCeti.ReducedHomologyTheory.opEquiv` gives the equivalence of categories, following
  the variance conventions of Mathlib's `CategoryTheory.ShortComplex.opEquiv`.
* `TauCeti.ReducedHomologyTheory.wedgeIsoDirectSum` and
  `TauCeti.ReducedHomologyTheory.wedgeIsoDirectSumModule` give the direct-sum formula
  using Mathlib's `ModuleCat.coproductCoconeIsColimit`.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, §2.3, pp. 160–161
  (reduced homology axioms).
-/

public section

noncomputable section

universe u v

open CategoryTheory Limits Set Topology Topology.RelCWComplex

namespace TauCeti

open PointedCWHomotopyCat

/-- An integer-graded reduced homology theory on pointed CW complexes, with values in a
category with zero morphisms. For abelian groups and modules the wedge axiom gives direct sums. -/
structure ReducedHomologyTheory (C : Type*) [Category* C] [HasZeroMorphisms C] where
  /-- The covariant functor in degree `n`, defined on pointed homotopy classes. -/
  E (n : ℤ) : PointedCWHomotopyCat.{u} ⥤ C
  /-- The natural suspension isomorphism `Eₙ(X) ≅ Eₙ₊₁(ΣX)`. -/
  suspensionIso (n : ℤ) : E n ≅ reducedSuspension ⋙ E (n + 1)
  /-- Exactness at `Eₙ(X)` of the sequence induced by `A → X → X/A`. -/
  exact_pairQuotient (n : ℤ) (X : BasedTopologicalSpace.{u}) [T2Space X.carrier]
    [CWComplex (univ : Set X.carrier)] [Fact (X.basepoint ∈ skeletonLT (univ : Set X.carrier) 1)]
    (A : CWComplex.Subcomplex (univ : Set X.carrier)) (hA : X.basepoint ∈ A) :
    (ComposableArrows.mk₂ ((E n).map (ofSubcomplexι X A hA))
      ((E n).map (pairQuotientπ X A hA))).Exact
  /-- The maps from the summands exhibit `Eₙ(⋁ᵢ Xᵢ)` as the coproduct of the `Eₙ(Xᵢ)`. -/
  wedgeIsColimit (n : ℤ) {ι : Type u} (X : ι → PointedCWHomotopyCat.{u}) :
    IsColimit (Cofan.mk ((E n).obj (wedge X)) fun i ↦ (E n).map (wedgeι X i))

namespace ReducedHomologyTheory

variable {C : Type*} [Category* C] [HasZeroMorphisms C]

/-- A map of reduced homology theories is natural in each degree and respects suspension. -/
@[ext]
structure Hom (E F : ReducedHomologyTheory.{u} C) where
  /-- The natural transformation in degree `n`. -/
  hom (n : ℤ) : E.E n ⟶ F.E n
  /-- The suspension square commutes in each degree. -/
  comm (n : ℤ) : (E.suspensionIso n).hom ≫ reducedSuspension.whiskerLeft (hom (n + 1)) =
    hom n ≫ (F.suspensionIso n).hom := by cat_disch

attribute [reassoc (attr := simp)] Hom.comm

@[simps]
instance : Category (ReducedHomologyTheory.{u} C) where
  Hom := Hom
  id _ := { hom _ := 𝟙 _ }
  comp f g := { hom n := f.hom n ≫ g.hom n }

variable {E F : ReducedHomologyTheory.{u} C}

@[ext]
lemma hom_ext {f g : E ⟶ F} (h : ∀ n, f.hom n = g.hom n) : f = g :=
  Hom.ext (funext h)

/-- The suspension square for a map of theories, evaluated at a pointed CW complex. -/
@[reassoc (attr := simp)]
lemma Hom.comm_app (f : E ⟶ F) (n : ℤ) (X : PointedCWHomotopyCat.{u}) :
    (E.suspensionIso n).hom.app X ≫ (f.hom (n + 1)).app (reducedSuspension.obj X) =
      (f.hom n).app X ≫ (F.suspensionIso n).hom.app X :=
  congr($(f.comm n).app X)

/-- Evaluation of theories and their morphisms in a single degree. -/
@[expose, simps]
def eval (C : Type*) [Category* C] [HasZeroMorphisms C] (n : ℤ) :
    ReducedHomologyTheory.{u} C ⥤ PointedCWHomotopyCat.{u} ⥤ C where
  obj E := E.E n
  map f := f.hom n

instance (f : E ⟶ F) [IsIso f] (n : ℤ) : IsIso (f.hom n) :=
  (eval C n).map_isIso f

/-- A map of reduced homology theories is invertible precisely when it is invertible
on every pointed CW complex in every degree. -/
lemma isIso_iff_isIso_app (f : E ⟶ F) :
    IsIso f ↔ ∀ n X, IsIso ((f.hom n).app X) := by
  refine ⟨fun _ _ _ ↦ inferInstance, fun h ↦ ?_⟩
  have : ∀ n, IsIso (f.hom n) := fun n ↦ (NatTrans.isIso_iff_isIso_app _).2 (h n)
  let g : F ⟶ E :=
    { hom n := inv (f.hom n)
      comm n := by
        ext X
        simp [← cancel_epi ((f.hom n).app X), ← Hom.comm_app_assoc, -Hom.comm_app] }
  exact ⟨g, by ext n; simp [g], by ext n; simp [g]⟩

/-! ### Duality with cohomology in the opposite category -/

/-- A homology theory with values in `C` gives a cohomology theory with values in `Cᵒᵖ`,
without changing the degree. -/
@[expose, simps E suspensionIso]
def op (E : ReducedHomologyTheory.{u} C) : ReducedCohomologyTheory.{u} Cᵒᵖ where
  E n := (E.E n).op
  suspensionIso n := NatIso.op (E.suspensionIso n).symm
  exact_pairQuotient n X _ _ _ A hA :=
    ((E.exact_pairQuotient n X A hA).exact 0).op.exact_toComposableArrows
  wedgeIsLimit n _ X := Cofan.IsColimit.op (E.wedgeIsColimit n X)

/-- A morphism of theories reverses direction when the target category is reversed. -/
def opMap (f : E ⟶ F) : F.op ⟶ E.op where
  hom n := NatTrans.op (f.hom n)
  comm n := by
    refine NatTrans.ext (funext fun X ↦ ?_)
    dsimp [op]
    apply Quiver.Hom.unop_inj
    simp [← cancel_epi ((E.suspensionIso n).hom.app X.unop)]

@[simp]
lemma opMap_hom (f : E ⟶ F) (n : ℤ) : (opMap f).hom n = NatTrans.op (f.hom n) :=
  (rfl)

@[simp]
lemma opMap_id (E : ReducedHomologyTheory.{u} C) : opMap (𝟙 E) = 𝟙 E.op :=
  (rfl)

@[simp]
lemma opMap_comp {G : ReducedHomologyTheory.{u} C} (f : E ⟶ F) (g : F ⟶ G) :
    opMap (f ≫ g) = opMap g ≫ opMap f :=
  (rfl)

end ReducedHomologyTheory

namespace ReducedCohomologyTheory

variable {C : Type*} [Category* C] [HasZeroMorphisms C]

/-- Recover a covariant homology theory from a cohomology theory in the opposite category. -/
@[expose, simps E suspensionIso]
def unop (E : ReducedCohomologyTheory.{u} Cᵒᵖ) : ReducedHomologyTheory.{u} C where
  E n := (E.E n).unop
  suspensionIso n := NatIso.unop (E.suspensionIso n).symm
  exact_pairQuotient n X _ _ _ A hA :=
    ((E.exact_pairQuotient n X A hA).exact 0).unop.exact_toComposableArrows
  wedgeIsColimit n _ X :=
    isColimitOfIsColimitCofanMkObj (opOp C) _ _ (Fan.IsLimit.op (E.wedgeIsLimit n X))

/-- The covariant map of homology theories underlying a map in the opposite target. -/
def unopMap {E F : ReducedCohomologyTheory.{u} Cᵒᵖ} (f : E ⟶ F) : F.unop ⟶ E.unop where
  hom n := NatTrans.unop (f.hom n)
  comm n := by
    refine NatTrans.ext (funext fun X ↦ ?_)
    dsimp [unop]
    apply Quiver.Hom.op_inj
    simp [← cancel_epi ((E.suspensionIso n).hom.app (Opposite.op X)),
      Hom.comm_app_assoc f n (Opposite.op X)]

@[simp]
lemma unopMap_hom {E F : ReducedCohomologyTheory.{u} Cᵒᵖ} (f : E ⟶ F) (n : ℤ) :
    (unopMap f).hom n = NatTrans.unop (f.hom n) :=
  (rfl)

@[simp]
lemma unopMap_id (E : ReducedCohomologyTheory.{u} Cᵒᵖ) : unopMap (𝟙 E) = 𝟙 E.unop :=
  (rfl)

@[simp]
lemma unopMap_comp {E F G : ReducedCohomologyTheory.{u} Cᵒᵖ} (f : E ⟶ F) (g : F ⟶ G) :
    unopMap (f ≫ g) = unopMap g ≫ unopMap f :=
  (rfl)

end ReducedCohomologyTheory

namespace ReducedHomologyTheory

variable (C : Type*) [Category* C] [HasZeroMorphisms C]

/-- Passing to the opposite target is contravariantly functorial in the theory. -/
@[expose, simps]
def opFunctor : (ReducedHomologyTheory.{u} C)ᵒᵖ ⥤ ReducedCohomologyTheory.{u} Cᵒᵖ where
  obj E := E.unop.op
  map f := opMap f.unop

/-- The inverse functor from cohomology in the opposite category to homology. -/
@[expose, simps]
def unopFunctor : ReducedCohomologyTheory.{u} Cᵒᵖ ⥤ (ReducedHomologyTheory.{u} C)ᵒᵖ where
  obj E := Opposite.op E.unop
  map f := (ReducedCohomologyTheory.unopMap f).op

/-- Reduced homology theories are dual to reduced cohomology theories in the opposite
category. The unit and counit act by identities in each degree. -/
-- The component formulas below use the degree functors on both sides definitionally.
@[expose, simps functor inverse]
def opEquiv : (ReducedHomologyTheory.{u} C)ᵒᵖ ≌ ReducedCohomologyTheory.{u} Cᵒᵖ where
  functor := opFunctor C
  inverse := unopFunctor C
  -- The wedge universal properties are data, so the round trips need not be definitionally
  -- equal to the original theories. Their degree functors and suspension maps agree.
  unitIso := NatIso.ofComponents (fun _ ↦ Iso.op
    { hom := { hom _ := 𝟙 _, comm _ := by ext; simp [opFunctor, op, ReducedCohomologyTheory.unop] }
      inv := { hom _ := 𝟙 _, comm _ := by ext; simp [opFunctor, op, ReducedCohomologyTheory.unop] }
      hom_inv_id := hom_ext fun _ ↦ Category.id_comp _
      inv_hom_id := hom_ext fun _ ↦ Category.id_comp _ }) (by
    intros
    apply Quiver.Hom.unop_inj
    exact hom_ext fun _ ↦ (Category.id_comp _).trans (Category.comp_id _).symm)
  counitIso := NatIso.ofComponents (fun _ ↦
    { hom := { hom _ := 𝟙 _, comm _ := by ext; simp [unopFunctor, opFunctor,
                  op, ReducedCohomologyTheory.unop] }
      inv := { hom _ := 𝟙 _, comm _ := by ext; simp [unopFunctor, opFunctor,
                  op, ReducedCohomologyTheory.unop] }
      hom_inv_id := ReducedCohomologyTheory.hom_ext fun _ ↦ Category.id_comp _
      inv_hom_id := ReducedCohomologyTheory.hom_ext fun _ ↦ Category.id_comp _ }) (by
    intros
    exact ReducedCohomologyTheory.hom_ext fun _ ↦
      (Category.comp_id _).trans (Category.id_comp _).symm)
  functor_unitIso_comp _ := by
    refine ReducedCohomologyTheory.hom_ext fun n ↦ ?_
    dsimp [opFunctor]
    rw [opMap_hom]
    exact Category.id_comp _

@[simp]
lemma opEquiv_unitIso_hom_app_unop_hom (E : (ReducedHomologyTheory.{u} C)ᵒᵖ) (n : ℤ) :
    ((opEquiv C).unitIso.hom.app E).unop.hom n = 𝟙 (E.unop.E n) :=
  (rfl)

@[simp]
lemma opEquiv_unitIso_inv_app_unop_hom (E : (ReducedHomologyTheory.{u} C)ᵒᵖ) (n : ℤ) :
    ((opEquiv C).unitIso.inv.app E).unop.hom n = 𝟙 (E.unop.E n) :=
  (rfl)

@[simp]
lemma opEquiv_counitIso_hom_app_hom (E : ReducedCohomologyTheory.{u} Cᵒᵖ) (n : ℤ) :
    ((opEquiv C).counitIso.hom.app E).hom n = 𝟙 (E.E n) :=
  (rfl)

@[simp]
lemma opEquiv_counitIso_inv_app_hom (E : ReducedCohomologyTheory.{u} Cᵒᵖ) (n : ℤ) :
    ((opEquiv C).counitIso.inv.app E).hom n = 𝟙 (E.E n) :=
  (rfl)

variable {C} (E : ReducedHomologyTheory.{u} C)

/-- Pointed-homotopic maps give the same map on reduced homology. -/
lemma map_homMk_eq_of_homotopicRel (n : ℤ) {X Y : BasedTopologicalSpace.{u}}
    {hX : BasedTopologicalSpace.isPointedCW X} {hY : BasedTopologicalSpace.isPointedCW Y}
    {f g : X ⟶ Y} (h : f.toContinuousMap.HomotopicRel g.toContinuousMap {X.basepoint}) :
    (E.E n).map (homMk (hX := hX) (hY := hY) f) = (E.E n).map (homMk g) := by
  rw [(homMk_eq_homMk_iff f g).2 h]

/-- The empty wedge has zero reduced homology in all degrees. -/
lemma isZero_obj_wedge_of_isEmpty (n : ℤ) {ι : Type u} [IsEmpty ι]
    (X : ι → PointedCWHomotopyCat.{u}) : IsZero ((E.E n).obj (wedge X)) :=
  (E.op.isZero_obj_wedge_of_isEmpty n X).unop

/-- A map constant at the basepoint induces the zero morphism in reduced homology. -/
lemma map_homMk_eq_zero_of_forall_eq_basepoint (n : ℤ) {X Y : BasedTopologicalSpace.{u}}
    {hX : BasedTopologicalSpace.isPointedCW X} {hY : BasedTopologicalSpace.isPointedCW Y}
    (f : X ⟶ Y) (hf : ∀ x, f.toContinuousMap x = Y.basepoint) :
    (E.E n).map (homMk (hX := hX) (hY := hY) f) = 0 :=
  Quiver.Hom.op_inj (E.op.map_homMk_eq_zero_of_forall_eq_basepoint n f hf)

/-- The reduced homology of a point vanishes in all degrees. -/
lemma isZero_obj_of_subsingleton (n : ℤ) (X : BasedTopologicalSpace.{u})
    (hX : BasedTopologicalSpace.isPointedCW X) [Subsingleton X.carrier] :
    IsZero ((E.E n).obj (of X hX)) :=
  (E.op.isZero_obj_of_subsingleton n X hX).unop

/-- Each degree preserves arbitrary small coproducts, independently of the choice of
coproduct cocone. -/
instance (n : ℤ) {ι : Type u} : PreservesColimitsOfShape (Discrete ι) (E.E n) := by
  have (X : ι → PointedCWHomotopyCat.{u}) : PreservesColimit (Discrete.functor X) (E.E n) :=
    preservesColimit_of_preserves_colimit_cocone (PointedCWHomotopyCat.wedgeIsColimit X)
      ((isColimitMapCoconeCofanMkEquiv _ _ _).symm (E.wedgeIsColimit n X))
  exact preservesColimitsOfShape_of_discrete _

/-! ### The direct-sum formula -/

open DirectSum

section Modules

variable {R : Type*} [Ring R] (H : ReducedHomologyTheory.{u} (ModuleCat.{max u v} R))
  (n : ℤ) {ι : Type u} (X : ι → PointedCWHomotopyCat.{u})

open Classical in
/-- The reduced homology of a wedge with module coefficients is the direct sum of the
homologies of the summands. -/
def wedgeIsoDirectSumModule :
    (H.E n).obj (wedge X) ≅ ModuleCat.of R (⨁ i, (H.E n).obj (X i)) :=
  (H.wedgeIsColimit n X).coconePointUniqueUpToIso
    (ModuleCat.coproductCoconeIsColimit fun i ↦ (H.E n).obj (X i))

@[reassoc (attr := simp)]
lemma map_wedgeι_wedgeIsoDirectSumModule_hom [d : DecidableEq ι] (i : ι) :
    (H.E n).map (wedgeι X i) ≫ (H.wedgeIsoDirectSumModule n X).hom =
      ModuleCat.ofHom (DirectSum.lof R ι (fun j ↦ (H.E n).obj (X j)) i) := by
  cases Subsingleton.elim (Classical.typeDecidableEq ι) d
  unfold wedgeIsoDirectSumModule
  exact (H.wedgeIsColimit n X).comp_coconePointUniqueUpToIso_hom _ ⟨i⟩

@[reassoc (attr := simp)]
lemma lof_wedgeIsoDirectSumModule_inv [DecidableEq ι] (i : ι) :
    ModuleCat.ofHom (DirectSum.lof R ι (fun j ↦ (H.E n).obj (X j)) i) ≫
      (H.wedgeIsoDirectSumModule n X).inv = (H.E n).map (wedgeι X i) :=
  (Iso.comp_inv_eq _).2 (H.map_wedgeι_wedgeIsoDirectSumModule_hom n X i).symm

/-- The direct-sum identification is natural in transformations of the degree functors. -/
@[reassoc]
lemma wedgeIsoDirectSumModule_hom_naturality
    {K : ReducedHomologyTheory.{u} (ModuleCat.{max u v} R)} {m : ℤ}
    (α : H.E n ⟶ K.E m) :
    α.app (wedge X) ≫ (K.wedgeIsoDirectSumModule m X).hom =
      (H.wedgeIsoDirectSumModule n X).hom ≫
        ModuleCat.ofHom (DirectSum.lmap fun i ↦ (α.app (X i)).hom) := by
  classical
  refine (H.wedgeIsColimit n X).hom_ext fun ⟨i⟩ ↦ ?_
  simp only [Cofan.mk_ι_app, α.naturality_assoc, map_wedgeι_wedgeIsoDirectSumModule_hom,
    map_wedgeι_wedgeIsoDirectSumModule_hom_assoc]
  ext x
  simp

end Modules

section Groups

variable (H : ReducedHomologyTheory.{u} AddCommGrpCat.{max u v})
  (n : ℤ) {ι : Type u} (X : ι → PointedCWHomotopyCat.{u})

open Classical in
/-- The reduced homology of a wedge is the direct sum of the reduced homology groups.
The isomorphism uses the concrete coproduct of ℤ-modules, transported along the
forgetful equivalence to abelian groups. -/
def wedgeIsoDirectSum :
    (H.E n).obj (wedge X) ≅ AddCommGrpCat.of (⨁ i, (H.E n).obj (X i)) :=
  (H.wedgeIsColimit n X).coconePointUniqueUpToIso
    (isColimitCofanMkObjOfIsColimit (forget₂ (ModuleCat ℤ) AddCommGrpCat)
      (fun i ↦ ModuleCat.of ℤ ((H.E n).obj (X i))) _
      (ModuleCat.coproductCoconeIsColimit _))

@[reassoc (attr := simp)]
lemma map_wedgeι_wedgeIsoDirectSum_hom [d : DecidableEq ι] (i : ι) :
    (H.E n).map (wedgeι X i) ≫ (H.wedgeIsoDirectSum n X).hom =
      AddCommGrpCat.ofHom (DirectSum.of (fun j ↦ (H.E n).obj (X j)) i) := by
  cases Subsingleton.elim (Classical.typeDecidableEq ι) d
  unfold wedgeIsoDirectSum
  exact (H.wedgeIsColimit n X).comp_coconePointUniqueUpToIso_hom _ ⟨i⟩

@[reassoc (attr := simp)]
lemma of_wedgeIsoDirectSum_inv [DecidableEq ι] (i : ι) :
    AddCommGrpCat.ofHom (DirectSum.of (fun j ↦ (H.E n).obj (X j)) i) ≫
      (H.wedgeIsoDirectSum n X).inv = (H.E n).map (wedgeι X i) :=
  (Iso.comp_inv_eq _).2 (H.map_wedgeι_wedgeIsoDirectSum_hom n X i).symm

/-- The direct-sum identification is natural in transformations of the degree functors. -/
@[reassoc]
lemma wedgeIsoDirectSum_hom_naturality
    {K : ReducedHomologyTheory.{u} AddCommGrpCat.{max u v}} {m : ℤ}
    (α : H.E n ⟶ K.E m) :
    α.app (wedge X) ≫ (K.wedgeIsoDirectSum m X).hom =
      (H.wedgeIsoDirectSum n X).hom ≫
        AddCommGrpCat.ofHom (DirectSum.map fun i ↦ (α.app (X i)).hom) := by
  classical
  refine (H.wedgeIsColimit n X).hom_ext fun ⟨i⟩ ↦ ?_
  simp only [Cofan.mk_ι_app, α.naturality_assoc, map_wedgeι_wedgeIsoDirectSum_hom,
    map_wedgeι_wedgeIsoDirectSum_hom_assoc]
  ext x
  simp

end Groups

end ReducedHomologyTheory

end TauCeti
