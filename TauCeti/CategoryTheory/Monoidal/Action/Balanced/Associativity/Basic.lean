/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module
/- AI assistance: aided by Muse Spark, Codex, Claude -/

public import Mathlib.CategoryTheory.Functor.Currying
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Finite
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import TauCeti.CategoryTheory.Monoidal.Action.Product.Restrictions

/-!
# Associativity of relative balanced tensor products

This file isolates the universal-property proof of associativity. Binary relative products are
inputs: no construction of a relative product or regular unit is assumed. The common target of
the two iterated universal properties is the category of trifunctors carrying two adjacent
balances and Greenough's consistency pentagon.

The first section also records the coefficient category used while one parameter is held fixed.
Scalar-linear right-exact functors are closed under finite colimits: right exactness uses the
native `ObjectProperty.preservesFiniteColimits` closure, while linearity is checked on the
pointwise colimit injections.

## References

* J. Greenough, *Monoidal 2-structure of bimodule categories*, Definition 3.4, Lemmas 4.1 and
  4.3, Propositions 4.4, 4.6 and 4.9.
* P. Etingof, D. Nikshych and V. Ostrik, *Fusion categories and homotopy theory*, Remark 3.6(ii).
* C. Douglas, C. Schommer-Pries and N. Snyder, *The balanced tensor product of module
  categories*, Definitions 3.1--3.2.

Author: jcguu95@gmail.com; aided by Muse Spark, Codex, and Claude.
-/

public section

noncomputable section

namespace TauCeti.RelativeBalancedTensor

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalRightAction
open CategoryTheory.Limits

universe w v₁ v₂ v₃ v₄ v₅ v₆ u₁ u₂ u₃ u₄ u₅ u₆

/-! ## The right-exact linear coefficient category -/

section Coefficients

variable (k : Type w) [Semiring k]
  (A : Type u₁) [Category.{v₁} A] [Preadditive A] [CategoryTheory.Linear k A]
  (B : Type u₂) [Category.{v₂} B] [Preadditive B] [CategoryTheory.Linear k B]

/-- Scalar-linearity, regarded as an object property of the functor category. -/
def linearFunctor : ObjectProperty (A ⥤ B) := fun F ↦ F.Linear k

instance (F : (linearFunctor k A B).FullSubcategory) : F.obj.Linear k := F.property

/-- Scalar-linear functors are closed under pointwise colimits. The proof checks the scalar law
after each colimit injection; naturality of the injection and linearity of each diagram object
give the two routes. -/
instance linearFunctor_isClosedUnderColimitsOfShape
    (J : Type u₃) [Category.{v₃} J] [HasColimitsOfShape J B] :
    (linearFunctor k A B).IsClosedUnderColimitsOfShape J where
  colimitsOfShape_le := by
    rintro F ⟨p⟩
    refine ⟨fun {X Y} f r ↦ ?_⟩
    apply (isColimitOfPreserves ((evaluation A B).obj X) p.isColimit).hom_ext
    intro j
    let _ : (p.diag.obj j).Linear k := p.prop_diag_obj j
    calc
      (p.ι.app j).app X ≫ F.map (r • f) =
          (p.diag.obj j).map (r • f) ≫ (p.ι.app j).app Y := by
            simpa using ((p.ι.app j).naturality (r • f)).symm
      _ = (r • (p.diag.obj j).map f) ≫ (p.ι.app j).app Y := by
            rw [Functor.map_smul]
      _ = r • ((p.diag.obj j).map f ≫ (p.ι.app j).app Y) := by
            rw [Linear.smul_comp]
      _ = r • ((p.ι.app j).app X ≫ F.map f) := by
            congr 1
            simp
      _ = (p.ι.app j).app X ≫ (r • F.map f) := by
            rw [Linear.comp_smul]

/-- The property defining scalar-linear right-exact coefficient functors. -/
def linearRightExactFunctor : ObjectProperty (A ⥤ B) :=
  ObjectProperty.preservesFiniteColimits ⊓ linearFunctor k A B

/-- The category of scalar-linear right-exact functors. -/
abbrev LinearRightExactFunctor := (linearRightExactFunctor k A B).FullSubcategory

instance (F : LinearRightExactFunctor k A B) : PreservesFiniteColimits F.obj := F.property.1
instance (F : LinearRightExactFunctor k A B) : F.obj.Linear k := F.property.2

/-- Forgetting both properties is fully faithful. -/
def linearRightExactForget : LinearRightExactFunctor k A B ⥤ (A ⥤ B) := ObjectProperty.ι _

/-- Precomposition detects all transformations between scalar-linear right-exact functors. -/
def linearRightExactForget_fullyFaithful :
    (linearRightExactForget k A B).FullyFaithful := ObjectProperty.fullyFaithfulι _

instance linearFunctor_isClosedUnderFiniteColimits [HasFiniteColimits B] :
    (linearFunctor k A B).IsClosedUnderFiniteColimits where
  isClosedUnderColimitsOfShape _J _ _ := inferInstance

instance preservesFiniteColimits_isClosedUnderFiniteColimits [HasFiniteColimits B] :
    (ObjectProperty.preservesFiniteColimits (J := A) (C := B)).IsClosedUnderFiniteColimits where
  isClosedUnderColimitsOfShape _J _ _ := by
    rw [ObjectProperty.preservesFiniteColimits_eq_iInf]
    infer_instance

instance linearRightExactFunctor_isClosedUnderFiniteColimits [HasFiniteColimits B] :
    (linearRightExactFunctor k A B).IsClosedUnderFiniteColimits where
  isClosedUnderColimitsOfShape _J _ _ :=
    { colimitsOfShape_le := by
        rintro F ⟨p⟩
        exact ⟨(p.ofLE inf_le_left).prop, (p.ofLE inf_le_right).prop⟩ }

/-- The coefficient category has finite colimits whenever its target does. Both defining
properties are closed under those colimits; the right-exact half uses Mathlib's Fubini proof for
finite colimits of finite-colimit-preserving functors. -/
instance [HasFiniteColimits B] : HasFiniteColimits (LinearRightExactFunctor k A B) := by
  infer_instance

/-- The inclusion of the coefficient category preserves its finite colimits. -/
instance [HasFiniteColimits B] : PreservesFiniteColimits (linearRightExactForget k A B) := by
  change PreservesFiniteColimits (ObjectProperty.ι (linearRightExactFunctor k A B))
  infer_instance

end Coefficients

/-! ## Two adjacent balances -/

section AdjacentBalances

variable
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  {M : Type u₃} [Category.{v₃} M] [MonoidalRightAction C M]
  {N : Type u₄} [Category.{v₄} N] [MonoidalLeftAction (C × Dᴹᵒᵖ) N]
  {K : Type u₅} [Category.{v₅} K] [MonoidalLeftAction D K]
  {P : Type u₆} [Category.{v₆} P]

/-- A trifunctor, represented as a functor from the left-associated product. -/
abbrev Trifunctor := ((M × N) × K) ⥤ P

/-- The left middle action, kept as the actual first restriction of the product action. -/
abbrev leftMiddleObj (c : C) (n : N) : N := (actionLeft N (c, 𝟙_ Dᴹᵒᵖ)).obj n

/-- The right middle action, kept as the actual opposite second restriction. -/
abbrev rightMiddleObj (n : N) (d : D) : N :=
  (actionLeft N (𝟙_ C, MonoidalOpposite.mop d)).obj n

/-- The inverse mixed-action comparison in the direction used by Greenough's pentagon. -/
abbrev middleCommuteInv (c : C) (n : N) (d : D) :
    leftMiddleObj (D := D) c (rightMiddleObj (C := C) n d) ⟶
      rightMiddleObj (C := C) (leftMiddleObj (D := D) c n) d :=
  (MonoidalLeftAction.productActionCommute N c (MonoidalOpposite.mop d)).inv.app n

/-- Tensor comparison for the restricted C-action on the middle category. -/
abbrev leftMiddleTensorHom (c c' : C) (n : N) :
    leftMiddleObj (D := D) (c ⊗ c') n ⟶
      leftMiddleObj (D := D) c (leftMiddleObj (D := D) c' n) :=
  (MonoidalLeftAction.productRestrictedCActionTensor C Dᴹᵒᵖ N c c').hom.app n

/-- Unit comparison for the restricted C-action on the middle category. -/
abbrev leftMiddleUnitHom (n : N) : leftMiddleObj (D := D) (𝟙_ C) n ⟶ n :=
  (MonoidalLeftAction.productRestrictedCUnit C Dᴹᵒᵖ N).hom.app n

/-- Tensor comparison for the restricted right D-action on the middle category. -/
abbrev rightMiddleTensorHom (n : N) (d d' : D) :
    rightMiddleObj (C := C) n (d ⊗ d') ⟶
      rightMiddleObj (C := C) (rightMiddleObj (C := C) n d) d' :=
  (MonoidalLeftAction.productRestrictedDActionTensor C D N d d').hom.app n

/-- Unit comparison for the restricted right D-action on the middle category. -/
abbrev rightMiddleUnitHom (n : N) : rightMiddleObj (C := C) n (𝟙_ D) ⟶ n :=
  (MonoidalLeftAction.productRestrictedDUnit C D N).hom.app n

/-- Joint morphisms for the explicit left middle action. -/
abbrev leftMiddleHom {c c' : C} (fc : c ⟶ c') {n n' : N} (fn : n ⟶ n') :
    leftMiddleObj (D := D) c n ⟶ leftMiddleObj (D := D) c' n' :=
  Prod.mkHom fc (𝟙 (𝟙_ Dᴹᵒᵖ)) ⊙ₗₘ fn

/-- Joint morphisms for the explicit right middle action. -/
abbrev rightMiddleHom {n n' : N} (fn : n ⟶ n') {d d' : D} (fd : d ⟶ d') :
    rightMiddleObj (C := C) n d ⟶ rightMiddleObj (C := C) n' d' :=
  Prod.mkHom (𝟙 (𝟙_ C)) fd.mop ⊙ₗₘ fn

/-- Greenough's two adjacent balancing isomorphisms and consistency pentagon. The middle map in
the first route is the inverse of the native mixed-action comparison
`(c ▷ n) ◁ d ≅ c ▷ (n ◁ d)`, exactly matching Definition 3.4. -/
structure AdjacentBalances (T : Trifunctor (M := M) (N := N) (K := K) (P := P)) where
  /-- Move the C-actor from the first input to the middle input. -/
  balanceC (m : M) (c : C) (n : N) (q : K) :
    T.obj ((m ⊙ᵣ c, n), q) ≅ T.obj ((m, leftMiddleObj (D := D) c n), q)
  /-- Move the D-actor from the middle input to the last input. -/
  balanceD (m : M) (n : N) (d : D) (q : K) :
    T.obj ((m, rightMiddleObj (C := C) n d), q) ≅ T.obj ((m, n), d ⊙ₗ q)
  /-- Naturality of the C-balance in all four variables. -/
  balanceC_naturality {m m' : M} {c c' : C} {n n' : N} {q q' : K}
    (fm : m ⟶ m') (fc : c ⟶ c') (fn : n ⟶ n') (fq : q ⟶ q') :
    T.map ((fm ⊙ᵣₘ fc, fn), fq) ≫ (balanceC m' c' n' q').hom =
      (balanceC m c n q).hom ≫ T.map ((fm, leftMiddleHom (D := D) fc fn), fq)
  /-- Naturality of the D-balance in all four variables. -/
  balanceD_naturality {m m' : M} {n n' : N} {d d' : D} {q q' : K}
    (fm : m ⟶ m') (fn : n ⟶ n') (fd : d ⟶ d') (fq : q ⟶ q') :
    T.map ((fm, rightMiddleHom (C := C) fn fd), fq) ≫ (balanceD m' n' d' q').hom =
      (balanceD m n d q).hom ≫ T.map ((fm, fn), fd ⊙ₗₘ fq)
  /-- Tensor coherence for the C-balance. -/
  balanceC_tensor (m : M) (c c' : C) (n : N) (q : K) :
    T.map (Prod.mkHom (Prod.mkHom ((αᵣ m c c').hom) (𝟙 n)) (𝟙 q)) ≫
        (balanceC (m ⊙ᵣ c) c' n q).hom ≫
        (balanceC m c (leftMiddleObj (D := D) c' n) q).hom =
      (balanceC m (c ⊗ c') n q).hom ≫
        T.map (Prod.mkHom (Prod.mkHom (𝟙 m) (leftMiddleTensorHom c c' n))
          (𝟙 q))
  /-- Unit coherence for the C-balance. -/
  balanceC_unit (m : M) (n : N) (q : K) :
    T.map (Prod.mkHom (Prod.mkHom ((ρᵣ[C] m).hom) (𝟙 n)) (𝟙 q)) =
      (balanceC m (𝟙_ C) n q).hom ≫
        T.map (Prod.mkHom (Prod.mkHom (𝟙 m) (leftMiddleUnitHom n)) (𝟙 q))
  /-- Tensor coherence for the D-balance. -/
  balanceD_tensor (m : M) (n : N) (d d' : D) (q : K) :
    T.map (Prod.mkHom (Prod.mkHom (𝟙 m) (rightMiddleTensorHom n d d')) (𝟙 q)) ≫
        (balanceD m (rightMiddleObj (C := C) n d) d' q).hom ≫
        (balanceD m n d (d' ⊙ₗ q)).hom =
      (balanceD m n (d ⊗ d') q).hom ≫
        T.map (Prod.mkHom (Prod.mkHom (𝟙 m) (𝟙 n)) ((αₗ d d' q).hom))
  /-- Unit coherence for the D-balance. -/
  balanceD_unit (m : M) (n : N) (q : K) :
    (balanceD m n (𝟙_ D) q).hom ≫
        T.map (Prod.mkHom (Prod.mkHom (𝟙 m) (𝟙 n)) ((λₗ[D] q).hom)) =
      T.map (Prod.mkHom (Prod.mkHom (𝟙 m) (rightMiddleUnitHom n)) (𝟙 q))
  /-- The two adjacent balances commute through the inverse middle bimodule comparison. -/
  consistency (m : M) (c : C) (n : N) (d : D) (q : K) :
    (balanceC m c (rightMiddleObj (C := C) n d) q).hom ≫
        T.map (Prod.mkHom
          (Prod.mkHom (𝟙 m) (middleCommuteInv c n d))
          (𝟙 q)) ≫
        (balanceD m (leftMiddleObj (D := D) c n) d q).hom =
      (balanceD (m ⊙ᵣ c) n d q).hom ≫
        (balanceC m c n (d ⊙ₗ q)).hom

/-- A transformation of doubly balanced trifunctors commutes with both balances. -/
structure AdjacentBalancedTransformation
    {T U : Trifunctor (M := M) (N := N) (K := K) (P := P)}
    (bT : AdjacentBalances (C := C) (D := D) T)
    (bU : AdjacentBalances (C := C) (D := D) U) where
  /-- The underlying transformation. -/
  hom : T ⟶ U
  /-- Compatibility with the C-balance. -/
  balanceC (m : M) (c : C) (n : N) (q : K) :
    (bT.balanceC m c n q).hom ≫
        hom.app ((m, leftMiddleObj (D := D) c n), q) =
      hom.app ((m ⊙ᵣ c, n), q) ≫ (bU.balanceC m c n q).hom
  /-- Compatibility with the D-balance. -/
  balanceD (m : M) (n : N) (d : D) (q : K) :
    (bT.balanceD m n d q).hom ≫ hom.app ((m, n), d ⊙ₗ q) =
      hom.app ((m, rightMiddleObj (C := C) n d), q) ≫ (bU.balanceD m n d q).hom

attribute [reassoc] AdjacentBalancedTransformation.balanceC
  AdjacentBalancedTransformation.balanceD

/-- A balanced transformation is determined by its underlying transformation. -/
@[ext]
theorem AdjacentBalancedTransformation.ext
    {T U : Trifunctor (M := M) (N := N) (K := K) (P := P)}
    {bT : AdjacentBalances (C := C) (D := D) T}
    {bU : AdjacentBalances (C := C) (D := D) U}
    {f g : AdjacentBalancedTransformation bT bU} (h : f.hom = g.hom) : f = g := by
  cases f
  cases g
  simp_all

/-- A trifunctor with two compatible adjacent balances. Linearity and finite-colimit preservation
are supplied by the binary universal records below, at every coefficient universe where currying
is used. -/
structure DoublyBalancedTrifunctor where
  /-- The underlying three-variable functor. -/
  toTrifunctor : Trifunctor (M := M) (N := N) (K := K) (P := P)
  /-- The two balances and their consistency pentagon. -/
  balances : AdjacentBalances (C := C) (D := D) toTrifunctor

namespace DoublyBalancedTrifunctor

/-- Morphisms are precisely transformations compatible with both adjacent balances. -/
abbrev Hom (T U : DoublyBalancedTrifunctor (C := C) (D := D)
    (M := M) (N := N) (K := K) (P := P)) :=
  AdjacentBalancedTransformation T.balances U.balances

/-- Doubly balanced trifunctors and balanced transformations form a category. -/
instance : Category (DoublyBalancedTrifunctor (C := C) (D := D)
    (M := M) (N := N) (K := K) (P := P)) where
  Hom := Hom
  id T :=
    { hom := 𝟙 T.toTrifunctor
      balanceC := fun _ _ _ _ ↦ by simp
      balanceD := fun _ _ _ _ ↦ by simp }
  comp f g :=
    { hom := f.hom ≫ g.hom
      balanceC := fun m c n q ↦ by
        simp only [NatTrans.comp_app, Category.assoc]
        rw [f.balanceC_assoc, g.balanceC]
      balanceD := fun m n d q ↦ by
        simp only [NatTrans.comp_app, Category.assoc]
        rw [f.balanceD_assoc, g.balanceD] }
  id_comp f := by
    apply AdjacentBalancedTransformation.ext
    simp
  comp_id f := by
    apply AdjacentBalancedTransformation.ext
    simp
  assoc f g h := by
    apply AdjacentBalancedTransformation.ext
    simp

/-- Forget the balances and exactness data. -/
def forget : DoublyBalancedTrifunctor (C := C) (D := D)
    (M := M) (N := N) (K := K) (P := P) ⥤
    (((M × N) × K) ⥤ P) where
  obj T := T.toTrifunctor
  map f := f.hom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Balanced transformations are determined by their underlying natural transformation. -/
@[ext]
theorem hom_ext {T U : DoublyBalancedTrifunctor (C := C) (D := D)
    (M := M) (N := N) (K := K) (P := P)}
    {f g : T ⟶ U} (h : f.hom = g.hom) : f = g :=
  AdjacentBalancedTransformation.ext h

/-- The forgetful functor is faithful. -/
theorem forget_faithful : (forget (C := C) (D := D)
    (M := M) (N := N) (K := K) (P := P)).Faithful :=
  ⟨fun h ↦ hom_ext h⟩

end DoublyBalancedTrifunctor

end AdjacentBalances

/-! ## The canonical comparison from a common representing category -/

section RepresentationComparison

variable
  {L : Type u₁} [Category.{v₁} L]
  {R : Type u₂} [Category.{v₂} R]
  {Q : Type u₃} [Category.{v₃} Q]

/-- One order of iteration of two supplied binary universal properties. The first equivalence is
the outer binary factorization. The second is the parameterized factorization obtained by
currying into the right-exact coefficient category and lifting the remaining adjacent balance by
full faithfulness. Keeping these stages separate prevents the doubly balanced conclusion from
being smuggled in as a single assumption. -/
structure BinaryIteratedRepresentation (L : Type u₁) [Category.{v₁} L]
    (Q : Type u₃) [Category.{v₃} Q] where
  /-- The category after applying the first binary universal property. -/
  Intermediate : Type u₂
  /-- Its category structure. -/
  [categoryIntermediate : Category.{v₂} Intermediate]
  /-- Precomposition equivalence supplied by the first binary product. -/
  firstUniversal : L ≌ Intermediate
  /-- The second adjacent balance, including naturality and tensor/unit coherence, lifted through
  fully faithful precomposition into the coefficient universe. -/
  liftAdjacentBalance : Intermediate ≌ Q

attribute [instance] BinaryIteratedRepresentation.categoryIntermediate

namespace BinaryIteratedRepresentation

/-- Two binary universal equivalences compose to the common doubly balanced representation. -/
@[expose] def toCommon (E : BinaryIteratedRepresentation L Q) : L ≌ Q :=
  E.firstUniversal.trans E.liftAdjacentBalance

/-- The comparison with the common category remembers the two binary stages definitionally. -/
theorem toCommon_functor (E : BinaryIteratedRepresentation L Q) :
    E.toCommon.functor = E.firstUniversal.functor ⋙ E.liftAdjacentBalance.functor := rfl

end BinaryIteratedRepresentation

/-- If the two iterated universal properties identify their functor categories with the same
category of doubly balanced trifunctors, their canonical comparison is obtained by passing through
that common category. This is the abstract universal-property core of Greenough's associator. -/
@[expose] def associativityEquivalence (left : L ≌ Q) (right : R ≌ Q) : L ≌ R :=
  left.trans right.symm

/-- Canonical associativity derived from the two binary stages in each parenthesization. -/
def associativityEquivalenceOfBinary
    (left : BinaryIteratedRepresentation L Q)
    (right : BinaryIteratedRepresentation R Q) : L ≌ R :=
  associativityEquivalence left.toCommon right.toCommon

/-- The associativity functor, exposed separately for lineator and naturality statements. -/
abbrev associativityFunctor (left : L ≌ Q) (right : R ≌ Q) : L ⥤ R :=
  (associativityEquivalence left right).functor

/-- The inverse functor carried by the canonical equivalence. -/
abbrev associativityInverseFunctor (left : L ≌ Q) (right : R ≌ Q) : R ⥤ L :=
  (associativityEquivalence left right).inverse

/-- The inverse associativity functor is the comparison obtained in the opposite order. -/
def associativityInverseIso (left : L ≌ Q) (right : R ≌ Q) :
    associativityInverseFunctor left right ≅ associativityFunctor right left := by
  rfl

/-- On an elementary represented object, applying the right representation after the comparison
recovers the left representation. This is the counit characterization of the associator. -/
@[expose] def associativityComparison (left : L ≌ Q) (right : R ≌ Q) :
    associativityFunctor left right ⋙ right.functor ≅ left.functor :=
  Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft left.functor right.counitIso

/-- Its elementary comparison is the counit of the right two-stage representation. -/
def associativityComparisonOfBinary
    (left : BinaryIteratedRepresentation L Q)
    (right : BinaryIteratedRepresentation R Q) :
    (associativityEquivalenceOfBinary left right).functor ⋙ right.toCommon.functor ≅
      left.toCommon.functor :=
  associativityComparison left.toCommon right.toCommon

/-- The corresponding comparison for the inverse associator. -/
def associativityInverseComparison (left : L ≌ Q) (right : R ≌ Q) :
    associativityFunctor right left ⋙ left.functor ≅ right.functor :=
  associativityComparison right left

/-- Naturality of the elementary comparison on arbitrary balanced maps. -/
@[reassoc]
theorem associativityComparison_naturality (left : L ≌ Q) (right : R ≌ Q)
    {X Y : L} (f : X ⟶ Y) :
    (associativityFunctor left right ⋙ right.functor).map f ≫
        (associativityComparison left right).hom.app Y =
      (associativityComparison left right).hom.app X ≫ left.functor.map f :=
  (associativityComparison left right).hom.naturality f

/-- The unit on the left iterated representation. -/
abbrev associativityUnit (left : L ≌ Q) (right : R ≌ Q) :
    𝟭 L ≅ associativityFunctor left right ⋙
      associativityInverseFunctor left right :=
  (associativityEquivalence left right).unitIso

/-- The counit on the right iterated representation. -/
abbrev associativityCounit (left : L ≌ Q) (right : R ≌ Q) :
    associativityInverseFunctor left right ⋙ associativityFunctor left right ≅ 𝟭 R :=
  (associativityEquivalence left right).counitIso

/-- The unit and counit satisfy the first triangle identity. -/
theorem associativity_triangle (left : L ≌ Q) (right : R ≌ Q) (X : L) :
    (associativityFunctor left right).map
          ((associativityUnit left right).hom.app X) ≫
        (associativityCounit left right).hom.app
          ((associativityFunctor left right).obj X) =
      𝟙 ((associativityFunctor left right).obj X) :=
  (associativityEquivalence left right).functor_unitIso_comp X

/-! The next two declarations are the mechanism used for exterior lineators and comparisons
between independently chosen products: construct the comparison after precomposition with a
universal functor, then descend it through full faithfulness. -/

/-- Descend an isomorphism through a fully faithful universal precomposition functor. -/
noncomputable def descendIso {A : Type u₄} [Category.{v₄} A]
    {B : Type u₅} [Category.{v₅} B] (F : A ⥤ B) (hF : F.FullyFaithful)
    {X Y : A} (e : F.obj X ≅ F.obj Y) : X ≅ Y :=
  hF.preimageIso e

/-- Descent has exactly the prescribed image; this is what reflects lineator tensor/unit diagrams
and naturality from the doubly balanced side. -/
@[simp]
theorem map_descendIso_hom {A : Type u₄} [Category.{v₄} A]
    {B : Type u₅} [Category.{v₅} B] (F : A ⥤ B) (hF : F.FullyFaithful)
    {X Y : A} (e : F.obj X ≅ F.obj Y) :
    F.map (descendIso F hF e).hom = e.hom := by
  simp [descendIso]

@[simp]
theorem map_descendIso_inv {A : Type u₄} [Category.{v₄} A]
    {B : Type u₅} [Category.{v₅} B] (F : A ⥤ B) (hF : F.FullyFaithful)
    {X Y : A} (e : F.obj X ≅ F.obj Y) :
    F.map (descendIso F hF e).inv = e.inv := by
  simp [descendIso]

/-- Two independently chosen descended comparisons agree once their images under universal
precomposition agree. -/
theorem descendIso_eq_of_map_eq {A : Type u₄} [Category.{v₄} A]
    {B : Type u₅} [Category.{v₅} B] (F : A ⥤ B) (hF : F.FullyFaithful)
    {X Y : A} (e e' : X ≅ Y) (h : F.map e.hom = F.map e'.hom) : e = e' := by
  apply Iso.ext
  exact hF.map_injective h

end RepresentationComparison

/-! ## Specialization to the doubly balanced representing category -/

section RelativeAssociativity

variable
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  {M : Type u₃} [Category.{v₃} M] [MonoidalRightAction C M]
  {N : Type u₄} [Category.{v₄} N] [MonoidalLeftAction (C × Dᴹᵒᵖ) N]
  {K : Type u₅} [Category.{v₅} K] [MonoidalLeftAction D K]
  {P : Type u₆} [Category.{v₆} P]
  {L : Type u₁} [Category.{v₁} L]
  {R : Type u₂} [Category.{v₂} R]

/-- The common category represented by either order of the two supplied binary universal
properties. Its objects include both balance tensor/unit diagrams and Greenough's mixed pentagon. -/
abbrev DoublyBalancedCategory :=
  DoublyBalancedTrifunctor (C := C) (D := D) (M := M) (N := N) (K := K) (P := P)

/-- The relative associativity equivalence obtained once the two iterated binary universal
properties have been identified with the common doubly balanced category. -/
def relativeAssociativityEquivalence
    (left : L ≌ DoublyBalancedCategory (C := C) (D := D) (M := M) (N := N) (K := K) (P := P))
    (right : R ≌ DoublyBalancedCategory (C := C) (D := D) (M := M) (N := N) (K := K) (P := P)) :
    L ≌ R :=
  associativityEquivalence left right

/-- Characterization of relative associativity on elementary doubly balanced trifunctors. -/
def relativeAssociativityComparison
    (left : L ≌ DoublyBalancedCategory (C := C) (D := D) (M := M) (N := N) (K := K) (P := P))
    (right : R ≌ DoublyBalancedCategory (C := C) (D := D) (M := M) (N := N) (K := K) (P := P)) :
    (relativeAssociativityEquivalence left right).functor ⋙ right.functor ≅ left.functor :=
  associativityComparison left right

/-- Map naturality of the relative associativity comparison. -/
@[reassoc]
theorem relativeAssociativityComparison_naturality
    (left : L ≌ DoublyBalancedCategory (C := C) (D := D) (M := M) (N := N) (K := K) (P := P))
    (right : R ≌ DoublyBalancedCategory (C := C) (D := D) (M := M) (N := N) (K := K) (P := P))
    {X Y : L} (f : X ⟶ Y) :
    ((relativeAssociativityEquivalence left right).functor ⋙ right.functor).map f ≫
        (relativeAssociativityComparison left right).hom.app Y =
      (relativeAssociativityComparison left right).hom.app X ≫ left.functor.map f :=
  (relativeAssociativityComparison left right).hom.naturality f

/-- Exterior lineators and comparisons between independent product choices are obtained by this
same fully faithful descent; tensor, unit and map equations are reflected by `map_descendIso_hom`. -/
noncomputable def relativeAssociativityDescendIso
    {A : Type u₃} [Category.{v₃} A]
    {B : Type u₄} [Category.{v₄} B] (F : A ⥤ B) (hF : F.FullyFaithful)
    {X Y : A} (e : F.obj X ≅ F.obj Y) : X ≅ Y :=
  descendIso F hF e

end RelativeAssociativity

end TauCeti.RelativeBalancedTensor

