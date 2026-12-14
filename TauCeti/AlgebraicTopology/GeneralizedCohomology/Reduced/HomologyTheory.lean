/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Products
public import TauCeti.Algebra.Category.Grp.Colimits
public import TauCeti.Algebra.Category.ModuleCat.Products
public import TauCeti.AlgebraicTopology.GeneralizedCohomology.Reduced.CohomologyTheory

/-!
# Reduced homology theories on pointed CW complexes

A reduced homology theory has covariant functors in all integer degrees. The suspension
isomorphism raises degree by one. For any family indexed by a type in the CW carrier
universe `u`, the inclusions into its wedge exhibit the homology of the wedge as a
coproduct. In particular, a class in the homology of an infinite wedge with values in
abelian groups has finite support among the summands. No dimension axiom is imposed.

For a Hausdorff CW complex `X` based at a 0-cell and a subcomplex `A` containing that
point, the inclusion and quotient induce a sequence `Eₙ(A) → Eₙ(X) → Eₙ(X/A)` exact at
`Eₙ(X)`. Passing to the opposite target reverses the images of these two maps.

The interface follows `TauCeti.ReducedCohomologyTheory` and the morphisms of Mathlib's
`TopPair.HomologyPretheory`. In the opposite target the coproduct becomes a product.
Using the *inverse* suspension isomorphism then gives a reduced cohomology theory with the
same grading. This lets us use the cohomological vanishing results also for homology.

* `TauCeti.ReducedHomologyTheory.opEquiv` gives the equivalence of categories, following
  the variance conventions of Mathlib's `CategoryTheory.ShortComplex.opEquiv`.
* `TauCeti.ReducedHomologyTheory.wedgeIsoDirectSum` and
  `TauCeti.ReducedHomologyTheory.wedgeIsoDirectSumModule` give the direct-sum formula
  for abelian groups and modules, respectively. The group formula uses
  `AddCommGrpCat.directSumCofanIsColimit`. The module formula uses
  Mathlib's `ModuleCat.coprodIsoDirectSum` and its inclusion formulas
  `ModuleCat.ι_coprodIsoDirectSum_hom` and `ModuleCat.lof_coprodIsoDirectSum_inv`.
  Module naturality uses Tau Ceti's `ModuleCat.coprodIsoDirectSum_hom_naturality`.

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
  /-- For `ι : Type u` in the CW carrier universe, the inclusions of summands exhibit
  `Eₙ(⋁ᵢ Xᵢ)` as the coproduct of the `Eₙ(Xᵢ)`. -/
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

/-- Desuspension commutes with a map of theories at each pointed CW complex. -/
@[reassoc (attr := simp)]
lemma Hom.comm_inv_app (f : E ⟶ F) (n : ℤ) (X : PointedCWHomotopyCat.{u}) :
    (f.hom (n + 1)).app (reducedSuspension.obj X) ≫ (F.suspensionIso n).inv.app X =
      (E.suspensionIso n).inv.app X ≫ (f.hom n).app X :=
  (CommSq.horiz_inv (f := (E.suspensionIso n).app X) (i := (F.suspensionIso n).app X)
    ⟨f.comm_app n X⟩).w.symm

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
        simp only [NatTrans.comp_app, Functor.whiskerLeft_app, NatIso.isIso_inv_app]
        exact (CommSq.vert_inv (g := asIso ((f.hom n).app X))
          (h := asIso ((f.hom (n + 1)).app (reducedSuspension.obj X))) ⟨f.comm_app n X⟩).w }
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

private lemma unopOp_suspensionIso_hom (E : ReducedCohomologyTheory.{u} Cᵒᵖ) (n : ℤ) :
    (E.unop.op.suspensionIso n).hom = (E.suspensionIso n).hom := by
  ext
  simp [ReducedHomologyTheory.op, ReducedCohomologyTheory.unop]

/-- Passing to the opposite target and back preserves each degree and suspension map. -/
def unopOpIso (E : ReducedCohomologyTheory.{u} Cᵒᵖ) : E.unop.op ≅ E where
  hom :=
    { hom _ := 𝟙 _
      comm n := (Category.comp_id _).trans
        ((unopOp_suspensionIso_hom E n).trans (Category.id_comp _).symm) }
  inv :=
    { hom _ := 𝟙 _
      comm n := (Category.comp_id _).trans
        ((unopOp_suspensionIso_hom E n).symm.trans (Category.id_comp _).symm) }
  hom_inv_id := hom_ext fun _ ↦ Category.id_comp _
  inv_hom_id := hom_ext fun _ ↦ Category.id_comp _

@[simp]
lemma unopOpIso_hom_hom (E : ReducedCohomologyTheory.{u} Cᵒᵖ) (n : ℤ) :
    E.unopOpIso.hom.hom n = 𝟙 (E.E n) :=
  (rfl)

@[simp]
lemma unopOpIso_inv_hom (E : ReducedCohomologyTheory.{u} Cᵒᵖ) (n : ℤ) :
    E.unopOpIso.inv.hom n = 𝟙 (E.E n) :=
  (rfl)

end ReducedCohomologyTheory

namespace ReducedHomologyTheory

variable (C : Type*) [Category* C] [HasZeroMorphisms C]

/-- Passing to the opposite target is contravariantly functorial in the theory. -/
@[expose, simps obj]
def opFunctor : (ReducedHomologyTheory.{u} C)ᵒᵖ ⥤ ReducedCohomologyTheory.{u} Cᵒᵖ where
  obj E := E.unop.op
  map f :=
    { hom n := NatTrans.op (f.unop.hom n)
      comm n := by
        refine NatTrans.ext (funext fun X ↦ ?_)
        exact (CommSq.op ⟨(f.unop.comm_inv_app n X.unop).symm⟩).w }
  map_id E := by
    refine ReducedCohomologyTheory.hom_ext fun n ↦ ?_
    simp only [unop_id, id_hom, ReducedCohomologyTheory.id_hom]
    exact NatTrans.op_id _
  map_comp f g := by
    refine ReducedCohomologyTheory.hom_ext fun n ↦ ?_
    simp only [unop_comp, comp_hom, ReducedCohomologyTheory.comp_hom]
    exact NatTrans.op_comp _ _

@[simp]
lemma opFunctor_map_hom {E F : (ReducedHomologyTheory.{u} C)ᵒᵖ} (f : E ⟶ F) (n : ℤ) :
    ((opFunctor C).map f).hom n = NatTrans.op (f.unop.hom n) :=
  (rfl)

/-- A cohomology-theory map `E ⟶ F` induces a homology-theory map `F.unop ⟶ E.unop`. -/
@[expose, simps obj]
def unopFunctor : ReducedCohomologyTheory.{u} Cᵒᵖ ⥤ (ReducedHomologyTheory.{u} C)ᵒᵖ where
  obj E := Opposite.op E.unop
  map f := Quiver.Hom.op
    { hom n := NatTrans.unop (f.hom n)
      comm n := by
        refine NatTrans.ext (funext fun X ↦ ?_)
        exact (CommSq.unop ⟨(f.comm_inv_app n (Opposite.op X)).symm⟩).w }
  map_id E := by
    refine Quiver.Hom.unop_inj (hom_ext fun n ↦ ?_)
    simp only [Quiver.Hom.unop_op, unop_id, ReducedCohomologyTheory.id_hom, id_hom]
    exact NatTrans.unop_id _
  map_comp f g := by
    refine Quiver.Hom.unop_inj (hom_ext fun n ↦ ?_)
    simp only [unop_comp, Quiver.Hom.unop_op, ReducedCohomologyTheory.comp_hom, comp_hom]
    exact NatTrans.unop_comp _ _

@[simp]
lemma unopFunctor_map_unop_hom {E F : ReducedCohomologyTheory.{u} Cᵒᵖ} (f : E ⟶ F) (n : ℤ) :
    ((unopFunctor C).map f).unop.hom n = NatTrans.unop (f.hom n) :=
  (rfl)

variable {C}

private lemma opUnop_suspensionIso_hom (E : ReducedHomologyTheory.{u} C) (n : ℤ) :
    (E.op.unop.suspensionIso n).hom = (E.suspensionIso n).hom := by
  ext
  simp [ReducedHomologyTheory.op, ReducedCohomologyTheory.unop]

/-- Passing to the opposite target and back preserves each degree and suspension map. -/
def opUnopIso (E : ReducedHomologyTheory.{u} C) : E.op.unop ≅ E where
  hom :=
    { hom _ := 𝟙 _
      comm n := (Category.comp_id _).trans
        ((opUnop_suspensionIso_hom E n).trans (Category.id_comp _).symm) }
  inv :=
    { hom _ := 𝟙 _
      comm n := (Category.comp_id _).trans
        ((opUnop_suspensionIso_hom E n).symm.trans (Category.id_comp _).symm) }
  hom_inv_id := hom_ext fun _ ↦ Category.id_comp _
  inv_hom_id := hom_ext fun _ ↦ Category.id_comp _

@[simp]
lemma opUnopIso_hom_hom (E : ReducedHomologyTheory.{u} C) (n : ℤ) :
    E.opUnopIso.hom.hom n = 𝟙 (E.E n) :=
  (rfl)

@[simp]
lemma opUnopIso_inv_hom (E : ReducedHomologyTheory.{u} C) (n : ℤ) :
    E.opUnopIso.inv.hom n = 𝟙 (E.E n) :=
  (rfl)

-- The endpoints of the composite maps involve the object projections of both functors.
-- Use `erw` to match these with the corresponding opposite functors in the component laws.
private lemma unopFunctor_map_opFunctor_map_unop_hom {E F : (ReducedHomologyTheory.{u} C)ᵒᵖ}
    (f : E ⟶ F) (n : ℤ) :
    ((unopFunctor C).map ((opFunctor C).map f)).unop.hom n = f.unop.hom n := by
  rw [unopFunctor_map_unop_hom, opFunctor_map_hom]
  refine NatTrans.ext (funext fun X ↦ ?_)
  erw [NatTrans.unop_app, NatTrans.op_app, Quiver.Hom.unop_op]

private lemma opFunctor_map_unopFunctor_map_hom {E F : ReducedCohomologyTheory.{u} Cᵒᵖ}
    (f : E ⟶ F) (n : ℤ) :
    ((opFunctor C).map ((unopFunctor C).map f)).hom n = f.hom n := by
  rw [opFunctor_map_hom, unopFunctor_map_unop_hom]
  refine NatTrans.ext (funext fun X ↦ ?_)
  erw [NatTrans.op_app, NatTrans.unop_app, Quiver.Hom.op_unop]

variable (C)

/-- Reduced homology theories are dual to reduced cohomology theories in the opposite
category. The unit and counit act by identities in each degree. -/
def opEquiv : (ReducedHomologyTheory.{u} C)ᵒᵖ ≌ ReducedCohomologyTheory.{u} Cᵒᵖ where
  functor := opFunctor C
  inverse := unopFunctor C
  unitIso := NatIso.ofComponents (fun E ↦ E.unop.opUnopIso.op) (by
    intro E F f
    apply Quiver.Hom.unop_inj
    simp only [Functor.id_map, Functor.comp_map, Iso.op_hom]
    erw [unop_comp, unop_comp, Quiver.Hom.unop_op, Quiver.Hom.unop_op]
    refine hom_ext fun n ↦ ?_
    erw [comp_hom, comp_hom, opUnopIso_hom_hom, opUnopIso_hom_hom,
      unopFunctor_map_opFunctor_map_unop_hom]
    exact (Category.id_comp _).trans (Category.comp_id _).symm)
  counitIso := NatIso.ofComponents (fun E ↦ E.unopOpIso) (by
    intro E F f
    refine ReducedCohomologyTheory.hom_ext fun n ↦ ?_
    simp only [Functor.comp_map, Functor.id_map, ReducedCohomologyTheory.comp_hom,
      ReducedCohomologyTheory.unopOpIso_hom_hom, opFunctor_map_unopFunctor_map_hom]
    exact (Category.comp_id _).trans (Category.id_comp _).symm)
  functor_unitIso_comp _ := by
    dsimp only [NatIso.ofComponents]
    refine ReducedCohomologyTheory.hom_ext fun n ↦ ?_
    rw [ReducedCohomologyTheory.comp_hom, ReducedCohomologyTheory.id_hom,
      ReducedCohomologyTheory.unopOpIso_hom_hom, opFunctor_map_hom]
    erw [Iso.op_hom, Quiver.Hom.unop_op, opUnopIso_hom_hom, NatTrans.op_id]
    exact Category.id_comp _

@[simp]
lemma opEquiv_functor : (opEquiv.{u} C).functor = opFunctor C :=
  (rfl)

@[simp]
lemma opEquiv_inverse : (opEquiv.{u} C).inverse = unopFunctor C :=
  (rfl)

-- At the abstract equivalence's endpoints the degreewise identities are transports.
@[simp]
lemma opEquiv_unitIso_hom_app_unop_hom (E : (ReducedHomologyTheory.{u} C)ᵒᵖ) (n : ℤ) :
    ((opEquiv C).unitIso.hom.app E).unop.hom n =
      eqToHom (by rw [Functor.comp_obj, opEquiv_functor, opEquiv_inverse]; rfl) :=
  E.unop.opUnopIso_hom_hom n

@[simp]
lemma opEquiv_unitIso_inv_app_unop_hom (E : (ReducedHomologyTheory.{u} C)ᵒᵖ) (n : ℤ) :
    ((opEquiv C).unitIso.inv.app E).unop.hom n =
      eqToHom (by rw [Functor.comp_obj, opEquiv_functor, opEquiv_inverse]; rfl) :=
  E.unop.opUnopIso_inv_hom n

@[simp]
lemma opEquiv_counitIso_hom_app_hom (E : ReducedCohomologyTheory.{u} Cᵒᵖ) (n : ℤ) :
    ((opEquiv C).counitIso.hom.app E).hom n =
      eqToHom (by rw [Functor.comp_obj, opEquiv_functor, opEquiv_inverse]; rfl) :=
  E.unopOpIso_hom_hom n

@[simp]
lemma opEquiv_counitIso_inv_app_hom (E : ReducedCohomologyTheory.{u} Cᵒᵖ) (n : ℤ) :
    ((opEquiv C).counitIso.inv.app E).hom n =
      eqToHom (by rw [Functor.comp_obj, opEquiv_functor, opEquiv_inverse]; rfl) :=
  E.unopOpIso_inv_hom n

variable {C} (E : ReducedHomologyTheory.{u} C)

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

/-- Each degree preserves coproducts indexed by types in the CW carrier universe `u`,
independently of the choice of coproduct cocone. -/
instance (n : ℤ) {ι : Type u} : PreservesColimitsOfShape (Discrete ι) (E.E n) := by
  have (X : ι → PointedCWHomotopyCat.{u}) : PreservesColimit (Discrete.functor X) (E.E n) :=
    preservesColimit_of_preserves_colimit_cocone (PointedCWHomotopyCat.wedgeIsColimit X)
      ((isColimitMapCoconeCofanMkEquiv _ _ _).symm (E.wedgeIsColimit n X))
  exact preservesColimitsOfShape_of_discrete _

/-! ### Comparison with any coproduct -/

section Cofan

variable (n : ℤ) {ι : Type u} (X : ι → PointedCWHomotopyCat.{u})
  {c : Cofan (fun i ↦ (E.E n).obj (X i))} (hc : IsColimit c)

/-- Identify the homology of a wedge with any coproduct of the homologies of its summands. -/
def wedgeIsoCofan : (E.E n).obj (wedge X) ≅ c.pt :=
  (E.wedgeIsColimit n X).coconePointUniqueUpToIso hc

/-- The comparison sends the map from each summand to the corresponding coproduct injection. -/
@[reassoc (attr := simp)]
lemma map_wedgeι_wedgeIsoCofan_hom (i : ι) :
    (E.E n).map (wedgeι X i) ≫ (E.wedgeIsoCofan n X hc).hom = c.inj i :=
  (E.wedgeIsColimit n X).comp_coconePointUniqueUpToIso_hom hc ⟨i⟩

/-- The inverse comparison sends each coproduct injection to the map from that summand. -/
@[reassoc (attr := simp)]
lemma inj_wedgeIsoCofan_inv (i : ι) :
    c.inj i ≫ (E.wedgeIsoCofan n X hc).inv = (E.E n).map (wedgeι X i) :=
  (E.wedgeIsColimit n X).comp_coconePointUniqueUpToIso_inv hc ⟨i⟩

variable {F : ReducedHomologyTheory.{u} C} {m : ℤ} {Y : ι → PointedCWHomotopyCat.{u}}
  {d : Cofan (fun i ↦ (F.E m).obj (Y i))}

/-- A morphism that acts on the wedge inclusions by `φ` corresponds to the coproduct of `φ`.
This applies both to transformations of degree functors and to maps of wedges. -/
@[reassoc]
lemma wedgeIsoCofan_hom_naturality (hd : IsColimit d)
    (g : (E.E n).obj (wedge X) ⟶ (F.E m).obj (wedge Y))
    (φ : ∀ i, (E.E n).obj (X i) ⟶ (F.E m).obj (Y i))
    (hg : ∀ i, (E.E n).map (wedgeι X i) ≫ g = φ i ≫ (F.E m).map (wedgeι Y i)) :
    g ≫ (F.wedgeIsoCofan m Y hd).hom =
      (E.wedgeIsoCofan n X hc).hom ≫ hc.map d (Discrete.natTrans fun i ↦ φ i.as) := by
  refine (E.wedgeIsColimit n X).hom_ext fun ⟨i⟩ ↦ ?_
  simp only [Cofan.mk_ι_app, reassoc_of% hg, map_wedgeι_wedgeIsoCofan_hom,
    map_wedgeι_wedgeIsoCofan_hom_assoc]
  exact (hc.ι_map d (Discrete.natTrans fun j ↦ φ j.as) ⟨i⟩).symm

end Cofan

/-! ### The direct-sum formula -/

open DirectSum

section Modules

variable {R : Type*} [Ring R] (H : ReducedHomologyTheory.{u} (ModuleCat.{max u v} R))
  (n : ℤ) {ι : Type u} (X : ι → PointedCWHomotopyCat.{u})

open Classical in
/-- The homology of a wedge is the direct sum of the homology modules of its summands.
The maps induced by the wedge inclusions correspond to the linear inclusions `DirectSum.lof`. -/
def wedgeIsoDirectSumModule :
    (H.E n).obj (wedge X) ≅ ModuleCat.of R (⨁ i, (H.E n).obj (X i)) :=
  H.wedgeIsoCofan n X (coproductIsCoproduct _) ≪≫ ModuleCat.coprodIsoDirectSum _

/-- The map from the `i`-th summand becomes the `i`-th linear inclusion. -/
@[reassoc (attr := simp)]
lemma map_wedgeι_wedgeIsoDirectSumModule_hom [d : DecidableEq ι] (i : ι) :
    (H.E n).map (wedgeι X i) ≫ (H.wedgeIsoDirectSumModule n X).hom =
      ModuleCat.ofHom (DirectSum.lof R ι (fun j ↦ (H.E n).obj (X j)) i) := by
  cases Subsingleton.elim (Classical.typeDecidableEq ι) d
  rw [wedgeIsoDirectSumModule, Iso.trans_hom, map_wedgeι_wedgeIsoCofan_hom_assoc]
  classical
  exact ModuleCat.ι_coprodIsoDirectSum_hom _ i

/-- The inverse comparison carries each linear inclusion back to the map of the wedge summand. -/
@[reassoc (attr := simp)]
lemma lof_wedgeIsoDirectSumModule_inv [DecidableEq ι] (i : ι) :
    ModuleCat.ofHom (DirectSum.lof R ι (fun j ↦ (H.E n).obj (X j)) i) ≫
      (H.wedgeIsoDirectSumModule n X).inv = (H.E n).map (wedgeι X i) :=
  (Iso.comp_inv_eq _).2 (H.map_wedgeι_wedgeIsoDirectSumModule_hom n X i).symm

private lemma wedgeIsoDirectSumModule_hom_comm
    {K : ReducedHomologyTheory.{u} (ModuleCat.{max u v} R)} {m : ℤ}
    {Y : ι → PointedCWHomotopyCat.{u}} (g : (H.E n).obj (wedge X) ⟶ (K.E m).obj (wedge Y))
    (φ : ∀ i, (H.E n).obj (X i) ⟶ (K.E m).obj (Y i))
    (hg : ∀ i, (H.E n).map (wedgeι X i) ≫ g = φ i ≫ (K.E m).map (wedgeι Y i)) :
    g ≫ (K.wedgeIsoDirectSumModule m Y).hom = (H.wedgeIsoDirectSumModule n X).hom ≫
      ModuleCat.ofHom (DirectSum.lmap fun i ↦ (φ i).hom) := by
  classical
  unfold wedgeIsoDirectSumModule
  simp only [Iso.trans_hom, Category.assoc]
  rw [H.wedgeIsoCofan_hom_naturality_assoc n X _ _ g φ hg]
  congr 1
  exact ModuleCat.coprodIsoDirectSum_hom_naturality φ

/-- The direct-sum identification is natural in transformations of the degree functors. -/
@[reassoc]
lemma wedgeIsoDirectSumModule_hom_naturality
    {K : ReducedHomologyTheory.{u} (ModuleCat.{max u v} R)} {m : ℤ}
    (α : H.E n ⟶ K.E m) :
    α.app (wedge X) ≫ (K.wedgeIsoDirectSumModule m X).hom =
      (H.wedgeIsoDirectSumModule n X).hom ≫
        ModuleCat.ofHom (DirectSum.lmap fun i ↦ (α.app (X i)).hom) :=
  H.wedgeIsoDirectSumModule_hom_comm n X _ _ fun i ↦ α.naturality (wedgeι X i)

/-- A family of pointed maps acts on wedge homology by the direct sum of the induced maps. -/
@[reassoc]
lemma map_wedgeMap_wedgeIsoDirectSumModule_hom {Y : ι → PointedCWHomotopyCat.{u}}
    (f : ∀ i, X i ⟶ Y i) :
    (H.E n).map (wedgeMap f) ≫ (H.wedgeIsoDirectSumModule n Y).hom =
      (H.wedgeIsoDirectSumModule n X).hom ≫
        ModuleCat.ofHom (DirectSum.lmap fun i ↦ ((H.E n).map (f i)).hom) :=
  H.wedgeIsoDirectSumModule_hom_comm n X _ (fun i ↦ (H.E n).map (f i)) fun i ↦ by
    rw [← Functor.map_comp, wedgeι_wedgeMap, Functor.map_comp]

end Modules

section Groups

variable (H : ReducedHomologyTheory.{u} AddCommGrpCat.{max u v})
  (n : ℤ) {ι : Type u} (X : ι → PointedCWHomotopyCat.{u})

open Classical in
/-- The homology of a wedge is the direct sum of the homology groups of its summands.
The maps induced by the wedge inclusions correspond to the additive inclusions `DirectSum.of`. -/
def wedgeIsoDirectSum :
    (H.E n).obj (wedge X) ≅ AddCommGrpCat.of (⨁ i, (H.E n).obj (X i)) :=
  H.wedgeIsoCofan n X (AddCommGrpCat.directSumCofanIsColimit _)

/-- The map from the `i`-th summand becomes the `i`-th additive inclusion. -/
@[reassoc (attr := simp)]
lemma map_wedgeι_wedgeIsoDirectSum_hom [d : DecidableEq ι] (i : ι) :
    (H.E n).map (wedgeι X i) ≫ (H.wedgeIsoDirectSum n X).hom =
      AddCommGrpCat.ofHom (DirectSum.of (fun j ↦ (H.E n).obj (X j)) i) := by
  cases Subsingleton.elim (Classical.typeDecidableEq ι) d
  classical
  exact H.map_wedgeι_wedgeIsoCofan_hom n X (AddCommGrpCat.directSumCofanIsColimit _) i

/-- The inverse comparison carries each additive inclusion back to the map of the wedge summand. -/
@[reassoc (attr := simp)]
lemma of_wedgeIsoDirectSum_inv [DecidableEq ι] (i : ι) :
    AddCommGrpCat.ofHom (DirectSum.of (fun j ↦ (H.E n).obj (X j)) i) ≫
      (H.wedgeIsoDirectSum n X).inv = (H.E n).map (wedgeι X i) :=
  (Iso.comp_inv_eq _).2 (H.map_wedgeι_wedgeIsoDirectSum_hom n X i).symm

private lemma wedgeIsoDirectSum_hom_comm
    {K : ReducedHomologyTheory.{u} AddCommGrpCat.{max u v}} {m : ℤ}
    {Y : ι → PointedCWHomotopyCat.{u}} (g : (H.E n).obj (wedge X) ⟶ (K.E m).obj (wedge Y))
    (φ : ∀ i, (H.E n).obj (X i) ⟶ (K.E m).obj (Y i))
    (hg : ∀ i, (H.E n).map (wedgeι X i) ≫ g = φ i ≫ (K.E m).map (wedgeι Y i)) :
    g ≫ (K.wedgeIsoDirectSum m Y).hom = (H.wedgeIsoDirectSum n X).hom ≫
      AddCommGrpCat.ofHom (DirectSum.map fun i ↦ (φ i).hom) := by
  classical
  unfold wedgeIsoDirectSum
  rw [H.wedgeIsoCofan_hom_naturality n X _ _ g φ hg, AddCommGrpCat.directSumCofanIsColimit_map]

/-- The direct-sum identification is natural in transformations of the degree functors. -/
@[reassoc]
lemma wedgeIsoDirectSum_hom_naturality
    {K : ReducedHomologyTheory.{u} AddCommGrpCat.{max u v}} {m : ℤ}
    (α : H.E n ⟶ K.E m) :
    α.app (wedge X) ≫ (K.wedgeIsoDirectSum m X).hom =
      (H.wedgeIsoDirectSum n X).hom ≫
        AddCommGrpCat.ofHom (DirectSum.map fun i ↦ (α.app (X i)).hom) :=
  H.wedgeIsoDirectSum_hom_comm n X _ _ fun i ↦ α.naturality (wedgeι X i)

/-- A family of pointed maps acts on wedge homology by the direct sum of the induced maps. -/
@[reassoc]
lemma map_wedgeMap_wedgeIsoDirectSum_hom {Y : ι → PointedCWHomotopyCat.{u}} (f : ∀ i, X i ⟶ Y i) :
    (H.E n).map (wedgeMap f) ≫ (H.wedgeIsoDirectSum n Y).hom =
      (H.wedgeIsoDirectSum n X).hom ≫
        AddCommGrpCat.ofHom (DirectSum.map fun i ↦ ((H.E n).map (f i)).hom) :=
  H.wedgeIsoDirectSum_hom_comm n X _ (fun i ↦ (H.E n).map (f i)) fun i ↦ by
    rw [← Functor.map_comp, wedgeι_wedgeMap, Functor.map_comp]

end Groups

end ReducedHomologyTheory

end TauCeti
