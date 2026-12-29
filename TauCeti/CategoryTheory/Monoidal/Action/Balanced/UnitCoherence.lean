/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu (jcguu95@gmail.com)
-/
module
/- AI assistance: aided by Muse Spark, Codex, and Claude -/

public import TauCeti.CategoryTheory.Monoidal.Action.Product.Restrictions
public import TauCeti.CategoryTheory.Monoidal.Action.Preadditive
public import TauCeti.CategoryTheory.Monoidal.Action.LinearFunctor
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.Functor.FullyFaithful
public import Mathlib.CategoryTheory.Products.Associator
public import Mathlib.CategoryTheory.Limits.Preserves.Finite

/-!
# Unit coherence for chosen relative balanced products

The middle comparison on generators is the given binary balance. Its two
balance squares follow from binary multiplicativity in the two actor orders.
The right-action associator is used in the inverse native orientation.
Chosen representing products, their action-defined unit equivalences and their
associator are inputs with the prescribed balanced generator comparisons.

The source is J. Greenough, *Monoidal 2-structure of bimodule categories*,
arXiv:0911.4979v4, Definitions 3.1 and 3.4, Section 3.2, and Proposition 4.11,
equation (12), printed pp. 10–13 and 24–25.

Actual outer units and their native generator transports are in `OuterUnitCoherence`.
Pair-functor naturality of all three units is in `UnitNaturality`.
-/

public section
namespace CategoryTheory.RelativeBalancedTensor
open MonoidalCategory Limits
open scoped MonoidalLeftAction MonoidalRightAction
universe v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ u₁ u₂ u₃ u₄ u₅ u₆ u₇ u₈

section MiddleBalances

variable {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D]
  {M : Type u₂} [Category.{v₂} M] [MonoidalRightAction D M]
  {N : Type u₃} [Category.{v₃} N] [MonoidalLeftAction D N]
  {P : Type u₄} [Category.{v₄} P]
  (U : M × N ⥤ P)
  (b : ∀ (m : M) (d : D) (n : N), U.obj (m ⊙ᵣ d, n) ≅ U.obj (m, d ⊙ₗ n))
  (multiplicativity : ∀ (m : M) (e d : D) (n : N),
    b (m ⊙ᵣ e) d n ≪≫ b m e (d ⊙ₗ n) =
      U.mapIso (Iso.prod (αᵣ m e d).symm (Iso.refl n)) ≪≫
        b m (e ⊗ d) n ≪≫ U.mapIso (Iso.prod (Iso.refl m) (αₗ e d n)))

include multiplicativity

/-- The first middle-actor balance square, transferring `e` from `M` to `D`.
Binary multiplicativity is applied in the order `(e, d)`. -/
theorem middleUnit_firstBalance (m : M) (e d : D) (n : N) :
    U.mapIso (Iso.prod (αᵣ m e d).symm (Iso.refl n)) ≪≫ b m (e ⊗ d) n =
      b (m ⊙ᵣ e) d n ≪≫ b m e (d ⊙ₗ n) ≪≫
        (U.mapIso (Iso.prod (Iso.refl m) (αₗ e d n))).symm := by
  apply Iso.ext
  apply (cancel_mono (U.mapIso (Iso.prod (Iso.refl m) (αₗ e d n))).hom).1
  simpa only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id,
    Category.comp_id] using congrArg Iso.hom (multiplicativity m e d n).symm

/-- The second middle-actor balance square, transferring `e` from `D` to `N`.
Binary multiplicativity is applied in the order `(d, e)`. -/
theorem middleUnit_secondBalance (m : M) (d e : D) (n : N) :
    b m (d ⊗ e) n ≪≫ U.mapIso (Iso.prod (Iso.refl m) (αₗ d e n)) =
      (U.mapIso (Iso.prod (αᵣ m d e).symm (Iso.refl n))).symm ≪≫
        b (m ⊙ᵣ d) e n ≪≫ b m d (e ⊙ₗ n) := by
  apply Iso.ext
  apply (cancel_epi (U.mapIso (Iso.prod (αᵣ m d e).symm (Iso.refl n))).hom).1
  simpa only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc]
    using congrArg Iso.hom (multiplicativity m d e n).symm

end MiddleBalances

section Universal
variable (k : Type*) [Semiring k]
  {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] [Preadditive D] [Linear k D]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M]
  [MonoidalRightAction D M]
  {N : Type u₃} [Category.{v₃} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction D N]
  {Q : Type u₄} [Category.{v₄} Q] [Preadditive Q] [Linear k Q]
  {P : Type u₅} [Category.{v₅} P] [Preadditive P] [Linear k P]

/-- Local statement data of a chosen coherent regular-middle triple generator.
The two balances include tensor, unit and mixed consistency, and the generator
is separately scalar-linear and right-exact, rather than linear on a raw product. -/
structure UnitGeneratorBalance (q : (M × D) × N ⥤ Q) where
  first (m : M) (e d : D) (n : N) :
    q.obj ((m ⊙ᵣ e, d), n) ≅ q.obj ((m, e ⊗ d), n)
  second (m : M) (d e : D) (n : N) :
    q.obj ((m, d ⊗ e), n) ≅ q.obj ((m, d), e ⊙ₗ n)
  first_naturality {m m' : M} {e e' d d' : D} {n n' : N}
      (f : m ⟶ m') (g : e ⟶ e') (h : d ⟶ d') (s : n ⟶ n') :
    q.map (Prod.mkHom (Prod.mkHom (f ⊙ᵣₘ g) h) s) ≫ (first m' e' d' n').hom =
      (first m e d n).hom ≫ q.map (Prod.mkHom (Prod.mkHom f (g ⊗ₘ h)) s)
  second_naturality {m m' : M} {d d' e e' : D} {n n' : N}
      (f : m ⟶ m') (g : d ⟶ d') (h : e ⟶ e') (s : n ⟶ n') :
    q.map (Prod.mkHom (Prod.mkHom f (g ⊗ₘ h)) s) ≫ (second m' d' e' n').hom =
      (second m d e n).hom ≫ q.map (Prod.mkHom (Prod.mkHom f g) (h ⊙ₗₘ s))
  first_tensor (m : M) (a b d : D) (n : N) :
    first (m ⊙ᵣ a) b d n ≪≫ first m a (b ⊗ d) n =
      q.mapIso (Iso.prod (Iso.prod (αᵣ m a b).symm (Iso.refl d)) (Iso.refl n)) ≪≫
        first m (a ⊗ b) d n ≪≫
          q.mapIso (Iso.prod (Iso.prod (Iso.refl m) (α_ a b d)) (Iso.refl n))
  second_tensor (m : M) (d a b : D) (n : N) :
    second m (d ⊗ a) b n ≪≫ second m d a (b ⊙ₗ n) =
      q.mapIso (Iso.prod (Iso.prod (Iso.refl m) (α_ d a b)) (Iso.refl n)) ≪≫
        second m d (a ⊗ b) n ≪≫
          q.mapIso (Iso.prod (Iso.prod (Iso.refl m) (Iso.refl d)) (αₗ a b n))
  first_unit (m : M) (d : D) (n : N) :
    first m (𝟙_ D) d n ≪≫
        q.mapIso (Iso.prod (Iso.prod (Iso.refl m) (λ_ d)) (Iso.refl n)) =
      q.mapIso (Iso.prod (Iso.prod (ρᵣ m) (Iso.refl d)) (Iso.refl n))
  second_unit (m : M) (d : D) (n : N) :
    second m d (𝟙_ D) n ≪≫
        q.mapIso (Iso.prod (Iso.prod (Iso.refl m) (Iso.refl d)) (λₗ n)) =
      q.mapIso (Iso.prod (Iso.prod (Iso.refl m) (ρ_ d)) (Iso.refl n))
  mixed (m : M) (a d b : D) (n : N) :
    second (m ⊙ᵣ a) d b n ≪≫ first m a d (b ⊙ₗ n) =
      first m a (d ⊗ b) n ≪≫
        q.mapIso (Iso.prod (Iso.prod (Iso.refl m) (α_ a d b).symm) (Iso.refl n)) ≪≫
          second m (a ⊗ d) b n
  linear_first (d : D) (n : N) :
    (Prod.sectL M d ⋙ Prod.sectL (M × D) n ⋙ q).Linear k
  linear_middle (m : M) (n : N) :
    (Prod.sectR m D ⋙ Prod.sectL (M × D) n ⋙ q).Linear k
  linear_last (m : M) (d : D) : (Prod.sectR (m, d) N ⋙ q).Linear k
  rex_first (d : D) (n : N) :
    PreservesFiniteColimits (Prod.sectL M d ⋙ Prod.sectL (M × D) n ⋙ q)
  rex_middle (m : M) (n : N) :
    PreservesFiniteColimits (Prod.sectR m D ⋙ Prod.sectL (M × D) n ⋙ q)
  rex_last (m : M) (d : D) : PreservesFiniteColimits (Prod.sectR (m, d) N ⋙ q)

variable {k}
/-- The image object of a right-exact scalar-linear functor under balanced restriction. -/
structure UnitRestrictionObject (q : (M × D) × N ⥤ Q) (β : UnitGeneratorBalance k q) where
  obj : (ObjectProperty.FullSubcategory (fun H : Q ⥤ P ↦ H.Linear k ∧ PreservesFiniteColimits H))

variable (q : (M × D) × N ⥤ Q) (β : UnitGeneratorBalance k q)

/-- Transformations between actual images of the chosen coherent generator,
with both balance squares retained. -/
@[ext] structure UnitRestrictionHom (F G : UnitRestrictionObject (k := k) (P := P) q β) where
  val : q ⋙ F.obj.obj ⟶ q ⋙ G.obj.obj
  first (m : M) (e d : D) (n : N) :
    F.obj.obj.map (β.first m e d n).hom ≫ val.app ((m, e ⊗ d), n) =
      val.app ((m ⊙ᵣ e, d), n) ≫ G.obj.obj.map (β.first m e d n).hom
  second (m : M) (d e : D) (n : N) :
    F.obj.obj.map (β.second m d e n).hom ≫ val.app ((m, d), e ⊙ₗ n) =
      val.app ((m, d ⊗ e), n) ≫ G.obj.obj.map (β.second m d e n).hom

namespace UnitRestrictionHom
variable {q β} {F G H : UnitRestrictionObject (k := k) (P := P) q β}

/-- Identity is compatible with both balances. -/
def id (F : UnitRestrictionObject (k := k) (P := P) q β) :
    UnitRestrictionHom q β F F where
  val := 𝟙 _
  first _ _ _ _ := by simp
  second _ _ _ _ := by simp

/-- Composition is compatible with both balances. -/
def comp (f : UnitRestrictionHom q β F G) (g : UnitRestrictionHom q β G H) :
    UnitRestrictionHom q β F H where
  val := f.val ≫ g.val
  first m e d n := by
    simp only [NatTrans.comp_app]
    rw [← Category.assoc, f.first, Category.assoc, g.first, ← Category.assoc]
  second m d e n := by
    simp only [NatTrans.comp_app]
    rw [← Category.assoc, f.second, Category.assoc, g.second, ← Category.assoc]

end UnitRestrictionHom

/-- The true category of compatible transformations between these restricted images. -/
instance unitRestrictionCategory :
    Category (UnitRestrictionObject (k := k) (P := P) q β) where
  Hom F G := UnitRestrictionHom q β F G
  id := UnitRestrictionHom.id
  comp := UnitRestrictionHom.comp
  id_comp f := by apply UnitRestrictionHom.ext; simp [UnitRestrictionHom.comp,
    UnitRestrictionHom.id]
  comp_id f := by apply UnitRestrictionHom.ext; simp [UnitRestrictionHom.comp,
    UnitRestrictionHom.id]
  assoc f g h := by apply UnitRestrictionHom.ext; simp [UnitRestrictionHom.comp]

/-- The chosen generator restricted on right-exact scalar-linear functors and transformations.
Its full faithfulness is precisely the transformation part of the supplied representing property. -/
@[expose] def unitRestriction : (ObjectProperty.FullSubcategory (fun H : Q ⥤ P ↦ H.Linear k ∧ PreservesFiniteColimits H)) ⥤ UnitRestrictionObject (k := k) (P := P) q β where
  obj F := ⟨F⟩
  map f :=
    { val := Functor.whiskerLeft q f.hom
      first m e d n := f.hom.naturality (β.first m e d n).hom
      second m d e n := f.hom.naturality (β.second m d e n).hom }
  map_id F := by apply UnitRestrictionHom.ext; rfl
  map_comp f g := by apply UnitRestrictionHom.ext; rfl

/-- The underlying transformation of restriction is ordinary whiskering. -/
@[simp] theorem unitRestriction_map_val
    {F G : (ObjectProperty.FullSubcategory (fun H : Q ⥤ P ↦ H.Linear k ∧ PreservesFiniteColimits H))} (f : F ⟶ G) :
    ((unitRestriction (P := P) q β).map f).val = Functor.whiskerLeft q f.hom := by
  rfl

namespace UnitRestrictionHom

variable {q β} {F G : UnitRestrictionObject (k := k) (P := P) q β}

/-- A generator isomorphism compatible with both balances has a compatible inverse.
The inverse balance squares are consequences, rather than extra input data. -/
def isoMk (η : q ⋙ F.obj.obj ≅ q ⋙ G.obj.obj)
    (first : ∀ (m : M) (e d : D) (n : N),
      F.obj.obj.map (β.first m e d n).hom ≫ η.hom.app ((m, e ⊗ d), n) =
        η.hom.app ((m ⊙ᵣ e, d), n) ≫ G.obj.obj.map (β.first m e d n).hom)
    (second : ∀ (m : M) (d e : D) (n : N),
      F.obj.obj.map (β.second m d e n).hom ≫ η.hom.app ((m, d), e ⊙ₗ n) =
        η.hom.app ((m, d ⊗ e), n) ≫ G.obj.obj.map (β.second m d e n).hom) :
    F ≅ G where
  hom := ⟨η.hom, first, second⟩
  inv :=
    { val := η.inv
      first m e d n := by
        apply (cancel_epi (η.hom.app ((m ⊙ᵣ e, d), n))).1
        calc
          η.hom.app ((m ⊙ᵣ e, d), n) ≫
              (G.obj.obj.map (β.first m e d n).hom ≫
                η.inv.app ((m, e ⊗ d), n)) =
            (F.obj.obj.map (β.first m e d n).hom ≫
              η.hom.app ((m, e ⊗ d), n)) ≫
                η.inv.app ((m, e ⊗ d), n) := by
                  rw [← Category.assoc, ← first]
          _ = F.obj.obj.map (β.first m e d n).hom := by simp [Category.assoc]
          _ = η.hom.app ((m ⊙ᵣ e, d), n) ≫
              (η.inv.app ((m ⊙ᵣ e, d), n) ≫
                F.obj.obj.map (β.first m e d n).hom) := by
                  simp [← Category.assoc]
      second m d e n := by
        apply (cancel_epi (η.hom.app ((m, d ⊗ e), n))).1
        calc
          η.hom.app ((m, d ⊗ e), n) ≫
              (G.obj.obj.map (β.second m d e n).hom ≫
                η.inv.app ((m, d), e ⊙ₗ n)) =
            (F.obj.obj.map (β.second m d e n).hom ≫
              η.hom.app ((m, d), e ⊙ₗ n)) ≫
                η.inv.app ((m, d), e ⊙ₗ n) := by
                  rw [← Category.assoc, ← second]
          _ = F.obj.obj.map (β.second m d e n).hom := by simp [Category.assoc]
          _ = η.hom.app ((m, d ⊗ e), n) ≫
              (η.inv.app ((m, d ⊗ e), n) ≫
                F.obj.obj.map (β.second m d e n).hom) := by
                  simp [← Category.assoc] }
  hom_inv_id := by
    apply UnitRestrictionHom.ext
    change η.hom ≫ η.inv = 𝟙 _
    exact η.hom_inv_id
  inv_hom_id := by
    apply UnitRestrictionHom.ext
    change η.inv ≫ η.hom = 𝟙 _
    exact η.inv_hom_id

end UnitRestrictionHom


end Universal

section UnitComposites
variable {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D]
  {M : Type u₂} [Category.{v₂} M] [MonoidalRightAction D M]
  {N : Type u₃} [Category.{v₃} N] [MonoidalLeftAction D N]
  {P : Type u₄} [Category.{v₄} P]
  {MD : Type u₅} [Category.{v₅} MD]
  {DN : Type u₆} [Category.{v₆} DN]
  {QL : Type u₇} [Category.{v₇} QL]
  {QR : Type u₈} [Category.{v₈} QR]

variable (U : M × N ⥤ P) (qMD : M × D ⥤ MD) (qDN : D × N ⥤ DN)
  (qL : MD × N ⥤ QL) (qR : M × DN ⥤ QR)

/-- Prescribed unit and associator data for the chosen representing products.
The contractions are tied to the action-defined units by their generator
comparisons. No sought middle-unit isomorphism or balance square is a field. -/
structure UnitCompositeData where
  rightUnit : MD ≌ M
  leftUnit : DN ≌ N
  associator : QL ≌ QR
  contractRight : QL ⥤ P
  contractLeft : QR ⥤ P
  rightUnitComparison : qMD ⋙ rightUnit.functor ≅
    Functor.uncurry.obj (MonoidalRightAction.curriedAction D M).flip
  leftUnitComparison : qDN ⋙ leftUnit.functor ≅
    Functor.uncurry.obj (MonoidalLeftAction.curriedAction D N)
  rightContractionComparison : qL ⋙ contractRight ≅
    rightUnit.functor.prod (𝟭 N) ⋙ U
  leftContractionComparison : qR ⋙ contractLeft ≅
    (𝟭 M).prod leftUnit.functor ⋙ U
  associatorComparison : (qMD.prod (𝟭 N) ⋙ qL) ⋙ associator.functor ≅
    (prod.associator M D N ⋙ (𝟭 M).prod qDN ⋙ qR)

namespace UnitCompositeData

variable {U qMD qDN qL qR}
  (c : UnitCompositeData U qMD qDN qL qR)

/-- The first contraction is the actual right-unit contraction. -/
abbrev firstFunctor : QL ⥤ P := c.contractRight

/-- The second contraction first applies the supplied relative associator. -/
abbrev secondFunctor : QL ⥤ P := c.associator.functor ⋙ c.contractLeft

/-- Natural coordinates for the first contraction, computed from the prescribed
right-unit and contraction comparisons by ordinary whiskering. -/
@[expose] def firstComparison : (qMD.prod (𝟭 N) ⋙ qL) ⋙ c.firstFunctor ≅
    (Functor.uncurry.obj (MonoidalRightAction.curriedAction D M).flip).prod
      (𝟭 N) ⋙ U :=
  Functor.associator (qMD.prod (𝟭 N)) qL c.contractRight ≪≫
    Functor.isoWhiskerLeft (qMD.prod (𝟭 N)) c.rightContractionComparison ≪≫
      (Functor.associator (qMD.prod (𝟭 N))
        (c.rightUnit.functor.prod (𝟭 N)) U).symm ≪≫
          Functor.isoWhiskerRight (NatIso.prod c.rightUnitComparison (Iso.refl (𝟭 N))) U

/-- Natural coordinates for rebracketing and then contracting the left unit.
The associator generator comparison is whiskered by the actual contraction. -/
@[expose] def secondComparison : (qMD.prod (𝟭 N) ⋙ qL) ⋙ c.secondFunctor ≅
    (prod.associator M D N) ⋙ (𝟭 M).prod
      (Functor.uncurry.obj (MonoidalLeftAction.curriedAction D N)) ⋙ U :=
  (Functor.associator ((qMD.prod (𝟭 N) ⋙ qL)) c.associator.functor
    c.contractLeft).symm ≪≫
    Functor.isoWhiskerRight c.associatorComparison c.contractLeft ≪≫
      Functor.associator ((prod.associator M D N) ⋙ (𝟭 M).prod qDN) qR c.contractLeft ≪≫
        Functor.isoWhiskerLeft ((prod.associator M D N) ⋙ (𝟭 M).prod qDN)
          c.leftContractionComparison ≪≫
          (Functor.associator ((prod.associator M D N) ⋙ (𝟭 M).prod qDN)
            ((𝟭 M).prod c.leftUnit.functor) U).symm ≪≫
            Functor.isoWhiskerRight (Functor.isoWhiskerLeft (prod.associator M D N)
              (NatIso.prod (Iso.refl (𝟭 M)) c.leftUnitComparison)) U

/-- The chosen binary balance in the actual coordinates of the triple input
gives a natural isomorphism between the two restricted unit composites.
Its compatibility with both triple balances is proved below before lifting. -/
@[expose] def middleGeneratorIso
    (b : (Functor.uncurry.obj (MonoidalRightAction.curriedAction D M).flip).prod
      (𝟭 N) ⋙ U ≅ (prod.associator M D N) ⋙ (𝟭 M).prod
        (Functor.uncurry.obj (MonoidalLeftAction.curriedAction D N)) ⋙ U) :
    (qMD.prod (𝟭 N) ⋙ qL) ⋙ c.firstFunctor ≅ (qMD.prod (𝟭 N) ⋙ qL) ⋙ c.secondFunctor :=
  c.firstComparison ≪≫ b ≪≫ c.secondComparison.symm

/-- The generator component is exactly the binary balance after the prescribed
unit and associator identifications; these coordinates are not arbitrary. -/
theorem middleGeneratorIso_app
    (b : (Functor.uncurry.obj (MonoidalRightAction.curriedAction D M).flip).prod
      (𝟭 N) ⋙ U ≅ (prod.associator M D N) ⋙ (𝟭 M).prod
        (Functor.uncurry.obj (MonoidalLeftAction.curriedAction D N)) ⋙ U)
    (m : M) (d : D) (n : N) :
    (c.middleGeneratorIso b).app ((m, d), n) =
      c.firstComparison.app ((m, d), n) ≪≫ b.app ((m, d), n) ≪≫
        (c.secondComparison.app ((m, d), n)).symm := by
  rfl

section BalancedComparisons
variable
  (b : (Functor.uncurry.obj (MonoidalRightAction.curriedAction D M).flip).prod
    (𝟭 N) ⋙ U ≅ (prod.associator M D N) ⋙ (𝟭 M).prod
      (Functor.uncurry.obj (MonoidalLeftAction.curriedAction D N)) ⋙ U)
  (β₁ : ∀ (m : M) (e d : D) (n : N),
    (qMD.prod (𝟭 N) ⋙ qL).obj ((m ⊙ᵣ e, d), n) ≅
      (qMD.prod (𝟭 N) ⋙ qL).obj ((m, e ⊗ d), n))
  (β₂ : ∀ (m : M) (d e : D) (n : N),
    (qMD.prod (𝟭 N) ⋙ qL).obj ((m, d ⊗ e), n) ≅
      (qMD.prod (𝟭 N) ⋙ qL).obj ((m, d), e ⊙ₗ n))

/-- The prescribed balanced coordinates of the action-defined unit and
associator comparisons. These four transports describe the two actual
contractions separately, without assuming the sought middle comparison balanced. -/
structure BalancedComparisonData : Prop where
  first_right (m : M) (e d : D) (n : N) :
    c.firstFunctor.mapIso (β₁ m e d n) ≪≫ c.firstComparison.app ((m, e ⊗ d), n) =
      c.firstComparison.app ((m ⊙ᵣ e, d), n) ≪≫
        U.mapIso (Iso.prod (αᵣ m e d).symm (Iso.refl n))
  first_left (m : M) (e d : D) (n : N) :
    c.secondFunctor.mapIso (β₁ m e d n) ≪≫ c.secondComparison.app ((m, e ⊗ d), n) =
      c.secondComparison.app ((m ⊙ᵣ e, d), n) ≪≫
        b.app ((m, e), d ⊙ₗ n) ≪≫
          (U.mapIso (Iso.prod (Iso.refl m) (αₗ e d n))).symm
  second_right (m : M) (d e : D) (n : N) :
    c.firstFunctor.mapIso (β₂ m d e n) ≪≫ c.firstComparison.app ((m, d), e ⊙ₗ n) =
      c.firstComparison.app ((m, d ⊗ e), n) ≪≫
        (U.mapIso (Iso.prod (αᵣ m d e).symm (Iso.refl n))).symm ≪≫
          b.app ((m ⊙ᵣ d, e), n)
  second_left (m : M) (d e : D) (n : N) :
    c.secondFunctor.mapIso (β₂ m d e n) ≪≫ c.secondComparison.app ((m, d), e ⊙ₗ n) =
      c.secondComparison.app ((m, d ⊗ e), n) ≪≫
        U.mapIso (Iso.prod (Iso.refl m) (αₗ d e n))

variable (h : c.BalancedComparisonData b β₁ β₂)
  (multiplicativity : ∀ (m : M) (e d : D) (n : N),
    b.app ((m ⊙ᵣ e, d), n) ≪≫ b.app ((m, e), d ⊙ₗ n) =
      U.mapIso (Iso.prod (αᵣ m e d).symm (Iso.refl n)) ≪≫
        b.app ((m, e ⊗ d), n) ≪≫ U.mapIso (Iso.prod (Iso.refl m) (αₗ e d n)))

include h multiplicativity

/-- The middle generator comparison respects the first balance, by binary
multiplicativity in the actor order `(e, d)`. -/
theorem middleGeneratorIso_first (m : M) (e d : D) (n : N) :
    c.firstFunctor.map (β₁ m e d n).hom ≫
        (c.middleGeneratorIso b).hom.app ((m, e ⊗ d), n) =
      (c.middleGeneratorIso b).hom.app ((m ⊙ᵣ e, d), n) ≫
        c.secondFunctor.map (β₁ m e d n).hom := by
  have hr := congrArg Iso.hom (h.first_right m e d n)
  have hl := congrArg Iso.hom (h.first_left m e d n)
  have hb := congrArg Iso.hom
    (middleUnit_firstBalance U (fun m d n ↦ b.app ((m, d), n)) multiplicativity m e d n)
  dsimp only [Iso.trans, Iso.symm, Iso.app, Functor.mapIso] at hr hl hb
  apply (cancel_mono (c.secondComparison.hom.app ((m, e ⊗ d), n))).1
  simp only [middleGeneratorIso, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  erw [← Category.assoc, hr, Category.assoc, hb, hl]
  erw [Iso.inv_hom_id_app_assoc]
  rfl

/-- The middle generator comparison respects the second balance, by binary
multiplicativity in the actor order `(d, e)`. -/
theorem middleGeneratorIso_second (m : M) (d e : D) (n : N) :
    c.firstFunctor.map (β₂ m d e n).hom ≫
        (c.middleGeneratorIso b).hom.app ((m, d), e ⊙ₗ n) =
      (c.middleGeneratorIso b).hom.app ((m, d ⊗ e), n) ≫
        c.secondFunctor.map (β₂ m d e n).hom := by
  have hr := congrArg Iso.hom (h.second_right m d e n)
  have hl := congrArg Iso.hom (h.second_left m d e n)
  have hb := congrArg Iso.hom
    (middleUnit_secondBalance U (fun m d n ↦ b.app ((m, d), n)) multiplicativity m d e n)
  dsimp only [Iso.trans, Iso.symm, Iso.app, Functor.mapIso] at hr hl hb
  apply (cancel_mono (c.secondComparison.hom.app ((m, d), e ⊙ₗ n))).1
  simp only [middleGeneratorIso, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  erw [← Category.assoc, hr, Category.assoc]
  erw [Category.assoc
    (U.mapIso (Iso.prod (αᵣ m d e).symm (Iso.refl n))).inv
    (b.hom.app ((m ⊙ᵣ d, e), n)) (b.hom.app ((m, d), e ⊙ₗ n))]
  erw [← hb, hl]
  erw [Iso.inv_hom_id_app_assoc]
  rfl

end BalancedComparisons

section GeneratorExteriorLeft
variable (b : (Functor.uncurry.obj (MonoidalRightAction.curriedAction D M).flip).prod
    (𝟭 N) ⋙ U ≅ prod.associator M D N ⋙ (𝟭 M).prod
      (Functor.uncurry.obj (MonoidalLeftAction.curriedAction D N)) ⋙ U)
variable (C : Type*) [Category* C] [MonoidalCategory C]
  [MonoidalLeftAction C ((M × D) × N)] [MonoidalLeftAction C QL]
  [MonoidalLeftAction C P]
  [(qMD.prod (𝟭 N) ⋙ qL).LeftLinear C]
  [c.firstFunctor.LeftLinear C] [c.secondFunctor.LeftLinear C]
  [((Functor.uncurry.obj (MonoidalRightAction.curriedAction D M).flip).prod
    (𝟭 N) ⋙ U).LeftLinear C]
  [(prod.associator M D N ⋙ (𝟭 M).prod
    (Functor.uncurry.obj (MonoidalLeftAction.curriedAction D N)) ⋙ U).LeftLinear C]
  [NatTrans.IsLeftLinear c.firstComparison.hom C]
  [NatTrans.IsLeftLinear c.secondComparison.hom C]
  [NatTrans.IsLeftLinear b.hom C]

/-- The computed generator comparison is equivariant for the supplied coherent
lineators of the actual unit/associator comparisons and the binary balance. -/
theorem middleGeneratorIso_isLeftLinear :
    NatTrans.IsLeftLinear (c.middleGeneratorIso b).hom C := by
  change NatTrans.IsLeftLinear
    (c.firstComparison.hom ≫ b.hom ≫ c.secondComparison.inv) C
  infer_instance

end GeneratorExteriorLeft

section MonoidalOppositeLineators
open MonoidalOpposite
variable (C : Type*) [Category* C] [MonoidalCategory C]
  {T V : Type*} [Category* T] [Category* V]
  [MonoidalRightAction C T] [MonoidalRightAction C V]

attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction

/-- Local transport of the supplied right lineators; no category is replaced by its opposite. -/
@[instance_reducible] private def unitMonoidalOppositeLeftLinear (F : T ⥤ V) [F.RightLinear C] :
    F.LeftLinear Cᴹᵒᵖ where
  μₗ a x := Functor.LaxRightLinear.μᵣ F x (unmop a)
  μₗ_naturality_left f x := Functor.LaxRightLinear.μᵣ_naturality_right F x f.unmop
  μₗ_naturality_right a {_x _y} f := Functor.LaxRightLinear.μᵣ_naturality_left F f (unmop a)
  μₗ_associativity a b x :=
    Functor.LaxRightLinear.μᵣ_associativity F x (unmop b) (unmop a)
  μₗ_unitality x := Functor.LaxRightLinear.μᵣ_unitality F x
  δₗ a x := Functor.OplaxRightLinear.δᵣ F x (unmop a)
  δₗ_naturality_left f x := Functor.OplaxRightLinear.δᵣ_naturality_right F x f.unmop
  δₗ_naturality_right a {_x _y} f := Functor.OplaxRightLinear.δᵣ_naturality_left F f (unmop a)
  δₗ_associativity a b x :=
    Functor.OplaxRightLinear.δᵣ_associativity F x (unmop b) (unmop a)
  δₗ_unitality_inv x := Functor.OplaxRightLinear.δᵣ_unitality_inv F x
  μₗ_comp_δₗ a x := Functor.RightLinear.μᵣ_comp_δᵣ F x (unmop a)
  δₗ_comp_μₗ a x := Functor.RightLinear.δᵣ_comp_μᵣ F x (unmop a)

end MonoidalOppositeLineators

section UniversalLift
variable (k : Type*) [Semiring k]
  [Preadditive D] [Linear k D] [Preadditive M] [Linear k M]
  [Preadditive N] [Linear k N] [Preadditive QL] [Linear k QL]
  [Preadditive P] [Linear k P]
  [c.firstFunctor.Linear k] [PreservesFiniteColimits c.firstFunctor]
  [c.secondFunctor.Linear k] [PreservesFiniteColimits c.secondFunctor]
  (b : (Functor.uncurry.obj (MonoidalRightAction.curriedAction D M).flip).prod
    (𝟭 N) ⋙ U ≅ (prod.associator M D N) ⋙ (𝟭 M).prod
      (Functor.uncurry.obj (MonoidalLeftAction.curriedAction D N)) ⋙ U)
  (β : UnitGeneratorBalance k (qMD.prod (𝟭 N) ⋙ qL))
  (h : c.BalancedComparisonData b β.first β.second)
  (multiplicativity : ∀ (m : M) (e d : D) (n : N),
    b.app ((m ⊙ᵣ e, d), n) ≪≫ b.app ((m, e), d ⊙ₗ n) =
      U.mapIso (Iso.prod (αᵣ m e d).symm (Iso.refl n)) ≪≫
        b.app ((m, e ⊗ d), n) ≪≫ U.mapIso (Iso.prod (Iso.refl m) (αₗ e d n)))

/-- The computed middle comparison, with both balance squares and its inverse,
as an isomorphism between actual restricted right-exact linear composites. -/
def middleCompatibleIso :
    (unitRestriction (P := P) (qMD.prod (𝟭 N) ⋙ qL) β).obj
      ⟨c.firstFunctor, ⟨inferInstance, inferInstance⟩⟩ ≅
    (unitRestriction (P := P) (qMD.prod (𝟭 N) ⋙ qL) β).obj
      ⟨c.secondFunctor, ⟨inferInstance, inferInstance⟩⟩ :=
  UnitRestrictionHom.isoMk (c.middleGeneratorIso b)
    (c.middleGeneratorIso_first b β.first β.second h multiplicativity)
    (c.middleGeneratorIso_second b β.first β.second h multiplicativity)

variable (hF : (unitRestriction (P := P) (qMD.prod (𝟭 N) ⋙ qL) β).FullyFaithful)

/-- The middle-unit comparison between the two actual contraction functors.
The representing property is used only on the true linear right-exact source
and transformations compatible with both balances. -/
noncomputable def middleUnitIso : c.firstFunctor ≅ c.secondFunctor :=
  (ObjectProperty.ι (fun F : QL ⥤ P ↦ F.Linear k ∧ PreservesFiniteColimits F)).mapIso
    (hF.preimageIso (c.middleCompatibleIso k b β h multiplicativity))

/-- Pulling back the middle-unit homomorphism gives the computed generator comparison. -/
theorem middleUnitIso_hom_restrict :
    Functor.whiskerLeft (qMD.prod (𝟭 N) ⋙ qL)
      (c.middleUnitIso k b β h multiplicativity hF).hom =
        (c.middleGeneratorIso b).hom := by
  have hh := hF.map_preimage (c.middleCompatibleIso k b β h multiplicativity).hom
  exact congrArg UnitRestrictionHom.val hh

/-- Pulling back the inverse gives the inverse computed generator comparison. -/
theorem middleUnitIso_inv_restrict :
    Functor.whiskerLeft (qMD.prod (𝟭 N) ⋙ qL)
      (c.middleUnitIso k b β h multiplicativity hF).inv =
        (c.middleGeneratorIso b).inv := by
  have hh := hF.map_preimage (c.middleCompatibleIso k b β h multiplicativity).inv
  exact congrArg UnitRestrictionHom.val hh

/-- The generator component is the binary balance in the prescribed unit and
associator coordinates. -/
theorem middleUnitIso_app (m : M) (d : D) (n : N) :
    c.firstComparison.inv.app ((m, d), n) ≫
        (c.middleUnitIso k b β h multiplicativity hF).hom.app
          ((qMD.prod (𝟭 N) ⋙ qL).obj ((m, d), n)) ≫
            c.secondComparison.hom.app ((m, d), n) = b.hom.app ((m, d), n) := by
  have hh := congrArg (fun τ ↦ τ.app ((m, d), n))
    (c.middleUnitIso_hom_restrict k b β h multiplicativity hF)
  change (c.middleUnitIso k b β h multiplicativity hF).hom.app
    ((qMD.prod (𝟭 N) ⋙ qL).obj ((m, d), n)) =
      (c.middleGeneratorIso b).hom.app ((m, d), n) at hh
  rw [hh]
  simp only [middleGeneratorIso, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    Category.assoc, Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app, Category.comp_id]

/-- The inverse middle-unit component is the inverse binary balance in the
same prescribed unit and associator coordinates. -/
theorem middleUnitIso_inv_app (m : M) (d : D) (n : N) :
    c.secondComparison.inv.app ((m, d), n) ≫
        (c.middleUnitIso k b β h multiplicativity hF).inv.app
          ((qMD.prod (𝟭 N) ⋙ qL).obj ((m, d), n)) ≫
            c.firstComparison.hom.app ((m, d), n) = b.inv.app ((m, d), n) := by
  have hh := congrArg (fun τ ↦ τ.app ((m, d), n))
    (c.middleUnitIso_inv_restrict k b β h multiplicativity hF)
  change (c.middleUnitIso k b β h multiplicativity hF).inv.app
    ((qMD.prod (𝟭 N) ⋙ qL).obj ((m, d), n)) =
      (c.middleGeneratorIso b).inv.app ((m, d), n) at hh
  rw [hh]
  simp only [middleGeneratorIso, Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app,
    Category.assoc, Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app, Category.comp_id]

include hF in
/-- The representing property determines a middle-unit isomorphism uniquely
from its generator homomorphism. -/
theorem middleUnitIso_unique (η : c.firstFunctor ≅ c.secondFunctor)
    (hη : Functor.whiskerLeft (qMD.prod (𝟭 N) ⋙ qL) η.hom =
      (c.middleGeneratorIso b).hom) :
    η = c.middleUnitIso k b β h multiplicativity hF := by
  apply Iso.ext
  let F : (ObjectProperty.FullSubcategory (fun H : QL ⥤ P ↦ H.Linear k ∧ PreservesFiniteColimits H)) :=
    ⟨c.firstFunctor, ⟨inferInstance, inferInstance⟩⟩
  let G : (ObjectProperty.FullSubcategory (fun H : QL ⥤ P ↦ H.Linear k ∧ PreservesFiniteColimits H)) :=
    ⟨c.secondFunctor, ⟨inferInstance, inferInstance⟩⟩
  have hh : (unitRestriction (P := P) (qMD.prod (𝟭 N) ⋙ qL) β).map
      (ObjectProperty.homMk (X := F) (Y := G) η.hom) =
    (unitRestriction (P := P) (qMD.prod (𝟭 N) ⋙ qL) β).map
      (ObjectProperty.homMk (X := F) (Y := G)
        (c.middleUnitIso k b β h multiplicativity hF).hom) := by
    apply UnitRestrictionHom.ext
    exact hη.trans (c.middleUnitIso_hom_restrict k b β h multiplicativity hF).symm
  exact congrArg (fun f ↦ f.hom) (hF.map_injective hh)

section ExteriorLeft
variable (C : Type*) [Category* C] [MonoidalCategory C]
  [MonoidalLeftAction C ((M × D) × N)] [MonoidalLeftAction C QL]
  [MonoidalLeftAction C P]
  [(qMD.prod (𝟭 N) ⋙ qL).LeftLinear C]
  [c.firstFunctor.LeftLinear C] [c.secondFunctor.LeftLinear C]
  [((Functor.uncurry.obj (MonoidalRightAction.curriedAction D M).flip).prod
    (𝟭 N) ⋙ U).LeftLinear C]
  [(prod.associator M D N ⋙ (𝟭 M).prod
    (Functor.uncurry.obj (MonoidalLeftAction.curriedAction D N)) ⋙ U).LeftLinear C]
  [NatTrans.IsLeftLinear c.firstComparison.hom C]
  [NatTrans.IsLeftLinear c.secondComparison.hom C]
  [NatTrans.IsLeftLinear b.hom C]
  [∀ a : C, (MonoidalLeftAction.actionLeft P a).Linear k]
  [∀ a : C, PreservesFiniteColimits (MonoidalLeftAction.actionLeft P a)]

/-- The middle unit lift is equivariant for supplied coherent exterior lineators.
Equivariance is assumed only for the underlying generator comparisons and binary
balance, then reflected through the actual linear right-exact restriction. -/
theorem middleUnitIso_isLeftLinear :
    NatTrans.IsLeftLinear (c.middleUnitIso k b β h multiplicativity hF).hom C := by
  let η := c.middleUnitIso k b β h multiplicativity hF
  have hq : NatTrans.IsLeftLinear
      (Functor.whiskerLeft (qMD.prod (𝟭 N) ⋙ qL) η.hom) C := by
    rw [c.middleUnitIso_hom_restrict k b β h multiplicativity hF]
    exact c.middleGeneratorIso_isLeftLinear b C
  constructor
  intro a x
  let F : (ObjectProperty.FullSubcategory (fun H : QL ⥤ P ↦ H.Linear k ∧ PreservesFiniteColimits H)) :=
    ⟨c.firstFunctor ⋙ MonoidalLeftAction.actionLeft P a,
      ⟨inferInstance, inferInstance⟩⟩
  let i : c.secondFunctor ⋙ MonoidalLeftAction.actionLeft P a ≅ MonoidalLeftAction.actionLeft QL a ⋙ c.secondFunctor :=
    NatIso.ofComponents (Functor.LeftLinear.μₗIso c.secondFunctor a) (fun f ↦ Functor.LaxLeftLinear.μₗ_naturality_right c.secondFunctor a f)
  let G : (ObjectProperty.FullSubcategory (fun H : QL ⥤ P ↦ H.Linear k ∧ PreservesFiniteColimits H)) :=
    ⟨MonoidalLeftAction.actionLeft QL a ⋙ c.secondFunctor, ⟨Functor.linear_of_iso k i,
      preservesFiniteColimits_of_natIso i⟩⟩
  let τ₁ : F.obj ⟶ G.obj := Functor.LaxLeftLinear.lineator c.firstFunctor a ≫
    Functor.whiskerLeft (MonoidalLeftAction.actionLeft QL a) η.hom
  let τ₂ : F.obj ⟶ G.obj :=
    Functor.whiskerRight η.hom (MonoidalLeftAction.actionLeft P a) ≫
      Functor.LaxLeftLinear.lineator c.secondFunctor a
  have he : (unitRestriction (P := P) (qMD.prod (𝟭 N) ⋙ qL) β).map
      (ObjectProperty.homMk (X := F) (Y := G) τ₁) =
    (unitRestriction (P := P) (qMD.prod (𝟭 N) ⋙ qL) β).map
      (ObjectProperty.homMk (X := F) (Y := G) τ₂) := by
    apply UnitRestrictionHom.ext
    rw [unitRestriction_map_val, unitRestriction_map_val]
    dsimp only [ObjectProperty.homMk]
    ext z
    simp only [τ₁, τ₂, NatTrans.comp_app, Functor.whiskerLeft_app,
      Functor.whiskerRight_app, Functor.LaxLeftLinear.lineator_app]
    change Functor.LaxLeftLinear.μₗ c.firstFunctor a ((qMD.prod (𝟭 N) ⋙ qL).obj z) ≫
      η.hom.app (a ⊙ₗ (qMD.prod (𝟭 N) ⋙ qL).obj z) =
        a ⊴ₗ η.hom.app ((qMD.prod (𝟭 N) ⋙ qL).obj z) ≫
          Functor.LaxLeftLinear.μₗ c.secondFunctor a ((qMD.prod (𝟭 N) ⋙ qL).obj z)
    apply (cancel_mono (c.secondFunctor.map
      (Functor.LaxLeftLinear.μₗ (qMD.prod (𝟭 N) ⋙ qL) a z))).1
    have hh := NatTrans.IsLeftLinear.μₗ_comp_app
      (Functor.whiskerLeft (qMD.prod (𝟭 N) ⋙ qL) η.hom) a z
    simp only [Functor.LaxLeftLinear.comp_μₗ, Functor.whiskerLeft_app] at hh
    erw [Category.assoc, ← η.hom.naturality]
    simpa only [Category.assoc] using hh
  have hs := congrArg (fun f ↦ f.hom) (hF.map_injective he)
  have hx := congrArg (fun τ ↦ τ.app x) hs
  dsimp only [ObjectProperty.homMk] at hx
  simp only [τ₁, τ₂, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, Functor.LaxLeftLinear.lineator_app] at hx
  change Functor.LaxLeftLinear.μₗ c.firstFunctor a x ≫ η.hom.app (a ⊙ₗ x) =
    a ⊴ₗ η.hom.app x ≫ Functor.LaxLeftLinear.μₗ c.secondFunctor a x at hx
  exact hx

end ExteriorLeft

section ExteriorRight
open MonoidalOpposite
variable (C : Type*) [Category* C] [MonoidalCategory C]
  [MonoidalRightAction C ((M × D) × N)] [MonoidalRightAction C QL]
  [MonoidalRightAction C P]
  [(qMD.prod (𝟭 N) ⋙ qL).RightLinear C]
  [c.firstFunctor.RightLinear C] [c.secondFunctor.RightLinear C]
  [((Functor.uncurry.obj (MonoidalRightAction.curriedAction D M).flip).prod
    (𝟭 N) ⋙ U).RightLinear C]
  [(prod.associator M D N ⋙ (𝟭 M).prod
    (Functor.uncurry.obj (MonoidalLeftAction.curriedAction D N)) ⋙ U).RightLinear C]
  [∀ a : C, (MonoidalRightAction.actionRight P a).Linear k]
  [∀ a : C, PreservesFiniteColimits (MonoidalRightAction.actionRight P a)]

/-- The right-equivariant middle comparison for the supplied coherent universal lineators. -/
theorem middleUnitIso_right_equivariance
    (hr : ∀ (z : (M × D) × N) (a : C),
      Functor.LaxRightLinear.μᵣ c.firstFunctor ((qMD.prod (𝟭 N) ⋙ qL).obj z) a ≫
        c.firstFunctor.map (Functor.LaxRightLinear.μᵣ (qMD.prod (𝟭 N) ⋙ qL) z a) ≫
          c.firstComparison.hom.app (z ⊙ᵣ a) =
        c.firstComparison.hom.app z ⊵ᵣ a ≫
          Functor.LaxRightLinear.μᵣ
            ((Functor.uncurry.obj (MonoidalRightAction.curriedAction D M).flip).prod
              (𝟭 N) ⋙ U) z a)
    (hl : ∀ (z : (M × D) × N) (a : C),
      Functor.LaxRightLinear.μᵣ c.secondFunctor ((qMD.prod (𝟭 N) ⋙ qL).obj z) a ≫
        c.secondFunctor.map (Functor.LaxRightLinear.μᵣ (qMD.prod (𝟭 N) ⋙ qL) z a) ≫
          c.secondComparison.hom.app (z ⊙ᵣ a) =
        c.secondComparison.hom.app z ⊵ᵣ a ≫
          Functor.LaxRightLinear.μᵣ (prod.associator M D N ⋙ (𝟭 M).prod
            (Functor.uncurry.obj (MonoidalLeftAction.curriedAction D N)) ⋙ U) z a)
    (hb : ∀ (z : (M × D) × N) (a : C),
      Functor.LaxRightLinear.μᵣ
          ((Functor.uncurry.obj (MonoidalRightAction.curriedAction D M).flip).prod
            (𝟭 N) ⋙ U) z a ≫ b.hom.app (z ⊙ᵣ a) =
        b.hom.app z ⊵ᵣ a ≫
          Functor.LaxRightLinear.μᵣ (prod.associator M D N ⋙ (𝟭 M).prod
            (Functor.uncurry.obj (MonoidalLeftAction.curriedAction D N)) ⋙ U) z a)
    (x : QL) (a : C) :
    Functor.LaxRightLinear.μᵣ c.firstFunctor x a ≫
        (c.middleUnitIso k b β h multiplicativity hF).hom.app (x ⊙ᵣ a) =
      (c.middleUnitIso k b β h multiplicativity hF).hom.app x ⊵ᵣ a ≫
        Functor.LaxRightLinear.μᵣ c.secondFunctor x a := by
  let := MonoidalLeftAction.monoidalOppositeLeftAction C ((M × D) × N)
  let := MonoidalLeftAction.monoidalOppositeLeftAction C QL
  let := MonoidalLeftAction.monoidalOppositeLeftAction C P
  let := unitMonoidalOppositeLeftLinear C (qMD.prod (𝟭 N) ⋙ qL)
  let := unitMonoidalOppositeLeftLinear C c.firstFunctor
  let := unitMonoidalOppositeLeftLinear C c.secondFunctor
  let := unitMonoidalOppositeLeftLinear C
    ((Functor.uncurry.obj (MonoidalRightAction.curriedAction D M).flip).prod (𝟭 N) ⋙ U)
  let := unitMonoidalOppositeLeftLinear C
    (prod.associator M D N ⋙ (𝟭 M).prod
      (Functor.uncurry.obj (MonoidalLeftAction.curriedAction D N)) ⋙ U)
  let : ∀ a : Cᴹᵒᵖ, (MonoidalLeftAction.actionLeft P a).Linear k := fun a ↦ by
    change (MonoidalRightAction.actionRight P (unmop a)).Linear k
    infer_instance
  let : ∀ a : Cᴹᵒᵖ, PreservesFiniteColimits (MonoidalLeftAction.actionLeft P a) :=
    fun a ↦ by
      change PreservesFiniteColimits (MonoidalRightAction.actionRight P (unmop a))
      infer_instance
  let : NatTrans.IsLeftLinear c.firstComparison.hom Cᴹᵒᵖ := by
    constructor
    intro a z
    dsimp only [Functor.LaxLeftLinear.comp_μₗ, unitMonoidalOppositeLeftLinear]
    erw [Category.assoc]
    exact hr z (unmop a)
  let : NatTrans.IsLeftLinear c.secondComparison.hom Cᴹᵒᵖ := by
    constructor
    intro a z
    dsimp only [Functor.LaxLeftLinear.comp_μₗ, unitMonoidalOppositeLeftLinear]
    erw [Category.assoc]
    exact hl z (unmop a)
  let : NatTrans.IsLeftLinear b.hom Cᴹᵒᵖ := by
    constructor
    intro a z
    exact hb z (unmop a)
  let : NatTrans.IsLeftLinear (c.middleUnitIso k b β h multiplicativity hF).hom Cᴹᵒᵖ :=
    c.middleUnitIso_isLeftLinear k b β h multiplicativity hF Cᴹᵒᵖ
  have hh := NatTrans.IsLeftLinear.μₗ_comp_app
    (c.middleUnitIso k b β h multiplicativity hF).hom (mop a) x
  exact hh


end ExteriorRight

end UniversalLift

end UnitCompositeData


end UnitComposites

section Triple
variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  {A : Type u₃} [Category.{v₃} A] [MonoidalRightAction C A]
  {M : Type u₄} [Category.{v₄} M] [MonoidalLeftAction C M] [MonoidalRightAction D M]
  {N : Type u₅} [Category.{v₅} N] [MonoidalLeftAction D N]
  {Q : Type u₆} [Category.{v₆} Q]

/-- Coherent exchange for the two supplied native actions on the middle module. -/
structure UnitBimoduleExchange where
  iso (c : C) (m : M) (d : D) : c ⊙ₗ (m ⊙ᵣ d) ≅ (c ⊙ₗ m) ⊙ᵣ d
  naturality {c c' : C} {m m' : M} {d d' : D}
      (f : c ⟶ c') (g : m ⟶ m') (h : d ⟶ d') :
    (f ⊙ₗₘ (g ⊙ᵣₘ h)) ≫ (iso c' m' d').hom =
      (iso c m d).hom ≫ ((f ⊙ₗₘ g) ⊙ᵣₘ h)
  tensor_left (c e : C) (m : M) (d : D) :
    iso (c ⊗ e) m d ≪≫ (MonoidalRightAction.actionRight M d).mapIso (αₗ c e m) =
      αₗ c e (m ⊙ᵣ d) ≪≫ (MonoidalLeftAction.actionLeft M c).mapIso (iso e m d) ≪≫
        iso c (e ⊙ₗ m) d
  tensor_right (c : C) (m : M) (d e : D) :
    iso c m (d ⊗ e) ≪≫ αᵣ (c ⊙ₗ m) d e =
      (MonoidalLeftAction.actionLeft M c).mapIso (αᵣ m d e) ≪≫
        iso c (m ⊙ᵣ d) e ≪≫ (MonoidalRightAction.actionRight M e).mapIso (iso c m d)
  unit_left (m : M) (d : D) :
    iso (𝟙_ C) m d ≪≫ (MonoidalRightAction.actionRight M d).mapIso (λₗ m) =
      λₗ (m ⊙ᵣ d)
  unit_right (c : C) (m : M) :
    iso c m (𝟙_ D) ≪≫ ρᵣ (c ⊙ₗ m) =
      (MonoidalLeftAction.actionLeft M c).mapIso (ρᵣ m)

variable (k : Type*) [Semiring k]
  [Preadditive C] [Linear k C] [Preadditive D] [Linear k D]
  [Preadditive A] [Linear k A] [Preadditive M] [Linear k M]
  [Preadditive N] [Linear k N] [Preadditive Q] [Linear k Q]

/-- Separate scalar linearity and right exactness of every underlying native action. -/
structure OuterActionRegularity : Prop where
  linear_A_actor (a : A) : (MonoidalRightAction.actionLeft C a).Linear k
  rex_A_actor (a : A) : PreservesFiniteColimits (MonoidalRightAction.actionLeft C a)
  linear_A_module (c : C) : (MonoidalRightAction.actionRight A c).Linear k
  rex_A_module (c : C) : PreservesFiniteColimits (MonoidalRightAction.actionRight A c)
  linear_M_left_actor (m : M) : (MonoidalLeftAction.actionRight C m).Linear k
  rex_M_left_actor (m : M) : PreservesFiniteColimits (MonoidalLeftAction.actionRight C m)
  linear_M_left_module (c : C) : (MonoidalLeftAction.actionLeft M c).Linear k
  rex_M_left_module (c : C) : PreservesFiniteColimits (MonoidalLeftAction.actionLeft M c)
  linear_M_right_actor (m : M) : (MonoidalRightAction.actionLeft D m).Linear k
  rex_M_right_actor (m : M) : PreservesFiniteColimits (MonoidalRightAction.actionLeft D m)
  linear_M_right_module (d : D) : (MonoidalRightAction.actionRight M d).Linear k
  rex_M_right_module (d : D) : PreservesFiniteColimits (MonoidalRightAction.actionRight M d)
  linear_N_actor (n : N) : (MonoidalLeftAction.actionRight D n).Linear k
  rex_N_actor (n : N) : PreservesFiniteColimits (MonoidalLeftAction.actionRight D n)
  linear_N_module (d : D) : (MonoidalLeftAction.actionLeft N d).Linear k
  rex_N_module (d : D) : PreservesFiniteColimits (MonoidalLeftAction.actionLeft N d)

/-- The coherent generator of `A ⊠_C M ⊠_D N`, with both independent actors. -/
structure OuterGeneratorBalance (q : (A × M) × N ⥤ Q) where
  actions : OuterActionRegularity (C := C) (D := D) (A := A) (M := M) (N := N) k
  exchange : UnitBimoduleExchange (C := C) (D := D) (M := M)
  first (a : A) (c : C) (m : M) (n : N) :
    q.obj ((a ⊙ᵣ c, m), n) ≅ q.obj ((a, c ⊙ₗ m), n)
  second (a : A) (m : M) (d : D) (n : N) :
    q.obj ((a, m ⊙ᵣ d), n) ≅ q.obj ((a, m), d ⊙ₗ n)
  first_naturality {a a' : A} {c c' : C} {m m' : M} {n n' : N}
      (f : a ⟶ a') (g : c ⟶ c') (h : m ⟶ m') (s : n ⟶ n') :
    q.map (Prod.mkHom (Prod.mkHom (f ⊙ᵣₘ g) h) s) ≫ (first a' c' m' n').hom =
      (first a c m n).hom ≫ q.map (Prod.mkHom (Prod.mkHom f (g ⊙ₗₘ h)) s)
  second_naturality {a a' : A} {m m' : M} {d d' : D} {n n' : N}
      (f : a ⟶ a') (g : m ⟶ m') (h : d ⟶ d') (s : n ⟶ n') :
    q.map (Prod.mkHom (Prod.mkHom f (g ⊙ᵣₘ h)) s) ≫ (second a' m' d' n').hom =
      (second a m d n).hom ≫ q.map (Prod.mkHom (Prod.mkHom f g) (h ⊙ₗₘ s))
  first_tensor (a : A) (c e : C) (m : M) (n : N) :
    first (a ⊙ᵣ c) e m n ≪≫ first a c (e ⊙ₗ m) n =
      q.mapIso (Iso.prod (Iso.prod (αᵣ a c e).symm (Iso.refl m)) (Iso.refl n)) ≪≫
        first a (c ⊗ e) m n ≪≫
          q.mapIso (Iso.prod (Iso.prod (Iso.refl a) (αₗ c e m)) (Iso.refl n))
  second_tensor (a : A) (m : M) (d e : D) (n : N) :
    second a (m ⊙ᵣ d) e n ≪≫ second a m d (e ⊙ₗ n) =
      q.mapIso (Iso.prod (Iso.prod (Iso.refl a) (αᵣ m d e).symm) (Iso.refl n)) ≪≫
        second a m (d ⊗ e) n ≪≫
          q.mapIso (Iso.prod (Iso.prod (Iso.refl a) (Iso.refl m)) (αₗ d e n))
  first_unit (a : A) (m : M) (n : N) :
    first a (𝟙_ C) m n ≪≫
        q.mapIso (Iso.prod (Iso.prod (Iso.refl a) (λₗ m)) (Iso.refl n)) =
      q.mapIso (Iso.prod (Iso.prod (ρᵣ a) (Iso.refl m)) (Iso.refl n))
  second_unit (a : A) (m : M) (n : N) :
    second a m (𝟙_ D) n ≪≫
        q.mapIso (Iso.prod (Iso.prod (Iso.refl a) (Iso.refl m)) (λₗ n)) =
      q.mapIso (Iso.prod (Iso.prod (Iso.refl a) (ρᵣ m)) (Iso.refl n))
  mixed (a : A) (c : C) (m : M) (d : D) (n : N) :
    second (a ⊙ᵣ c) m d n ≪≫ first a c m (d ⊙ₗ n) =
      first a c (m ⊙ᵣ d) n ≪≫
        q.mapIso (Iso.prod (Iso.prod (Iso.refl a) (exchange.iso c m d)) (Iso.refl n)) ≪≫
          second a (c ⊙ₗ m) d n
  linear_first (m : M) (n : N) :
    (Prod.sectL A m ⋙ Prod.sectL (A × M) n ⋙ q).Linear k
  linear_middle (a : A) (n : N) :
    (Prod.sectR a M ⋙ Prod.sectL (A × M) n ⋙ q).Linear k
  linear_last (a : A) (m : M) : (Prod.sectR (a, m) N ⋙ q).Linear k
  rex_first (m : M) (n : N) :
    PreservesFiniteColimits (Prod.sectL A m ⋙ Prod.sectL (A × M) n ⋙ q)
  rex_middle (a : A) (n : N) :
    PreservesFiniteColimits (Prod.sectR a M ⋙ Prod.sectL (A × M) n ⋙ q)
  rex_last (a : A) (m : M) : PreservesFiniteColimits (Prod.sectR (a, m) N ⋙ q)

variable {k} {P : Type u₇} [Category.{v₇} P] [Preadditive P] [Linear k P]

/-- The image object of a right-exact scalar-linear functor under balanced restriction. -/
structure OuterRestrictionObject (q : (A × M) × N ⥤ Q) (β : OuterGeneratorBalance (C := C) (D := D) k q) where
  obj : (ObjectProperty.FullSubcategory (fun H : Q ⥤ P ↦ H.Linear k ∧ PreservesFiniteColimits H))

variable (q : (A × M) × N ⥤ Q) (β : OuterGeneratorBalance (C := C) (D := D) k q)

/-- Transformations between actual images of the chosen coherent generator,
with both balance squares retained. -/
@[ext] structure OuterRestrictionHom (F G : OuterRestrictionObject (k := k) (P := P) q β) where
  val : q ⋙ F.obj.obj ⟶ q ⋙ G.obj.obj
  first (a : A) (c : C) (m : M) (n : N) :
    F.obj.obj.map (β.first a c m n).hom ≫ val.app ((a, c ⊙ₗ m), n) =
      val.app ((a ⊙ᵣ c, m), n) ≫ G.obj.obj.map (β.first a c m n).hom
  second (a : A) (m : M) (d : D) (n : N) :
    F.obj.obj.map (β.second a m d n).hom ≫ val.app ((a, m), d ⊙ₗ n) =
      val.app ((a, m ⊙ᵣ d), n) ≫ G.obj.obj.map (β.second a m d n).hom

namespace OuterRestrictionHom
variable {q β} {F G H : OuterRestrictionObject (k := k) (P := P) q β}

/-- Identity is compatible with both balances. -/
def id (F : OuterRestrictionObject (k := k) (P := P) q β) :
    OuterRestrictionHom q β F F where
  val := 𝟙 _
  first _ _ _ _ := by simp
  second _ _ _ _ := by simp

/-- Composition is compatible with both balances. -/
def comp (f : OuterRestrictionHom q β F G) (g : OuterRestrictionHom q β G H) :
    OuterRestrictionHom q β F H where
  val := f.val ≫ g.val
  first a c m n := by
    simp only [NatTrans.comp_app]
    rw [← Category.assoc, f.first, Category.assoc, g.first, ← Category.assoc]
  second a m d n := by
    simp only [NatTrans.comp_app]
    rw [← Category.assoc, f.second, Category.assoc, g.second, ← Category.assoc]

end OuterRestrictionHom

/-- The true category of compatible transformations between these restricted images. -/
instance outerRestrictionCategory :
    Category (OuterRestrictionObject (k := k) (P := P) q β) where
  Hom F G := OuterRestrictionHom q β F G
  id := OuterRestrictionHom.id
  comp := OuterRestrictionHom.comp
  id_comp f := by apply OuterRestrictionHom.ext; simp [OuterRestrictionHom.comp,
    OuterRestrictionHom.id]
  comp_id f := by apply OuterRestrictionHom.ext; simp [OuterRestrictionHom.comp,
    OuterRestrictionHom.id]
  assoc f g h := by apply OuterRestrictionHom.ext; simp [OuterRestrictionHom.comp]

/-- The chosen generator restricted on right-exact scalar-linear functors and transformations.
Its full faithfulness is precisely the transformation part of the supplied representing property. -/
@[expose] def outerRestriction : (ObjectProperty.FullSubcategory (fun H : Q ⥤ P ↦ H.Linear k ∧ PreservesFiniteColimits H)) ⥤ OuterRestrictionObject (k := k) (P := P) q β where
  obj F := ⟨F⟩
  map f :=
    { val := Functor.whiskerLeft q f.hom
      first a c m n := f.hom.naturality (β.first a c m n).hom
      second a m d n := f.hom.naturality (β.second a m d n).hom }
  map_id F := by apply OuterRestrictionHom.ext; rfl
  map_comp f g := by apply OuterRestrictionHom.ext; rfl

/-- The underlying transformation of restriction is ordinary whiskering. -/
@[simp] theorem outerRestriction_map_val
    {F G : (ObjectProperty.FullSubcategory (fun H : Q ⥤ P ↦ H.Linear k ∧ PreservesFiniteColimits H))} (f : F ⟶ G) :
    ((outerRestriction (P := P) q β).map f).val = Functor.whiskerLeft q f.hom := by
  rfl

namespace OuterRestrictionHom

variable {q β} {F G : OuterRestrictionObject (k := k) (P := P) q β}

/-- A generator isomorphism compatible with both balances has a compatible inverse.
The inverse balance squares are consequences, rather than extra input data. -/
def isoMk (η : q ⋙ F.obj.obj ≅ q ⋙ G.obj.obj)
    (first : ∀ (a : A) (c : C) (m : M) (n : N),
      F.obj.obj.map (β.first a c m n).hom ≫ η.hom.app ((a, c ⊙ₗ m), n) =
        η.hom.app ((a ⊙ᵣ c, m), n) ≫ G.obj.obj.map (β.first a c m n).hom)
    (second : ∀ (a : A) (m : M) (d : D) (n : N),
      F.obj.obj.map (β.second a m d n).hom ≫ η.hom.app ((a, m), d ⊙ₗ n) =
        η.hom.app ((a, m ⊙ᵣ d), n) ≫ G.obj.obj.map (β.second a m d n).hom) :
    F ≅ G where
  hom := ⟨η.hom, first, second⟩
  inv :=
    { val := η.inv
      first a c m n := by
        apply (cancel_epi (η.hom.app ((a ⊙ᵣ c, m), n))).1
        calc
          η.hom.app ((a ⊙ᵣ c, m), n) ≫
              (G.obj.obj.map (β.first a c m n).hom ≫
                η.inv.app ((a, c ⊙ₗ m), n)) =
            (F.obj.obj.map (β.first a c m n).hom ≫
              η.hom.app ((a, c ⊙ₗ m), n)) ≫
                η.inv.app ((a, c ⊙ₗ m), n) := by
                  rw [← Category.assoc, ← first]
          _ = F.obj.obj.map (β.first a c m n).hom := by simp [Category.assoc]
          _ = η.hom.app ((a ⊙ᵣ c, m), n) ≫
              (η.inv.app ((a ⊙ᵣ c, m), n) ≫
                F.obj.obj.map (β.first a c m n).hom) := by
                  simp [← Category.assoc]
      second a m d n := by
        apply (cancel_epi (η.hom.app ((a, m ⊙ᵣ d), n))).1
        calc
          η.hom.app ((a, m ⊙ᵣ d), n) ≫
              (G.obj.obj.map (β.second a m d n).hom ≫
                η.inv.app ((a, m), d ⊙ₗ n)) =
            (F.obj.obj.map (β.second a m d n).hom ≫
              η.hom.app ((a, m), d ⊙ₗ n)) ≫
                η.inv.app ((a, m), d ⊙ₗ n) := by
                  rw [← Category.assoc, ← second]
          _ = F.obj.obj.map (β.second a m d n).hom := by simp [Category.assoc]
          _ = η.hom.app ((a, m ⊙ᵣ d), n) ≫
              (η.inv.app ((a, m ⊙ᵣ d), n) ≫
                F.obj.obj.map (β.second a m d n).hom) := by
                  simp [← Category.assoc] }
  hom_inv_id := by
    apply OuterRestrictionHom.ext
    change η.hom ≫ η.inv = 𝟙 _
    exact η.hom_inv_id
  inv_hom_id := by
    apply OuterRestrictionHom.ext
    change η.inv ≫ η.hom = 𝟙 _
    exact η.inv_hom_id

end OuterRestrictionHom


section OuterLift
variable {F G : Q ⥤ P} {W : (A × M) × N ⥤ P}
  (r : q ⋙ F ≅ W) (l : q ⋙ G ≅ W)

/-- Independent transports of the two actual composites into common coordinates.
The common transports belong to the underlying balanced comparisons; no final
outer-unit isomorphism or its compatibility is assumed. -/
structure OuterComparisonData where
  first (a : A) (c : C) (m : M) (n : N) :
    W.obj ((a ⊙ᵣ c, m), n) ≅ W.obj ((a, c ⊙ₗ m), n)
  second (a : A) (m : M) (d : D) (n : N) :
    W.obj ((a, m ⊙ᵣ d), n) ≅ W.obj ((a, m), d ⊙ₗ n)
  first_F (a : A) (c : C) (m : M) (n : N) :
    F.mapIso (β.first a c m n) ≪≫ r.app ((a, c ⊙ₗ m), n) =
      r.app ((a ⊙ᵣ c, m), n) ≪≫ first a c m n
  first_G (a : A) (c : C) (m : M) (n : N) :
    G.mapIso (β.first a c m n) ≪≫ l.app ((a, c ⊙ₗ m), n) =
      l.app ((a ⊙ᵣ c, m), n) ≪≫ first a c m n
  second_F (a : A) (m : M) (d : D) (n : N) :
    F.mapIso (β.second a m d n) ≪≫ r.app ((a, m), d ⊙ₗ n) =
      r.app ((a, m ⊙ᵣ d), n) ≪≫ second a m d n
  second_G (a : A) (m : M) (d : D) (n : N) :
    G.mapIso (β.second a m d n) ≪≫ l.app ((a, m), d ⊙ₗ n) =
      l.app ((a, m ⊙ᵣ d), n) ≪≫ second a m d n

variable (h : OuterComparisonData q β r l)
include h

omit [Preadditive P] [Linear k P] in
/-- The canonical identity in common coordinates respects the first balance. -/
theorem outerGenerator_first (a : A) (c : C) (m : M) (n : N) :
    F.map (β.first a c m n).hom ≫ (r ≪≫ l.symm).hom.app ((a, c ⊙ₗ m), n) =
      (r ≪≫ l.symm).hom.app ((a ⊙ᵣ c, m), n) ≫ G.map (β.first a c m n).hom := by
  have hr := congrArg Iso.hom (h.first_F a c m n)
  have hl := congrArg Iso.hom (h.first_G a c m n)
  dsimp only [Iso.trans, Iso.app, Functor.mapIso] at hr hl
  apply (cancel_mono (l.hom.app ((a, c ⊙ₗ m), n))).1
  simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Category.assoc,
    Iso.inv_hom_id_app, Category.comp_id]
  erw [← Category.assoc, hr, hl]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc]

omit [Preadditive P] [Linear k P] in
/-- The same canonical identity respects the independent second balance. -/
theorem outerGenerator_second (a : A) (m : M) (d : D) (n : N) :
    F.map (β.second a m d n).hom ≫ (r ≪≫ l.symm).hom.app ((a, m), d ⊙ₗ n) =
      (r ≪≫ l.symm).hom.app ((a, m ⊙ᵣ d), n) ≫ G.map (β.second a m d n).hom := by
  have hr := congrArg Iso.hom (h.second_F a m d n)
  have hl := congrArg Iso.hom (h.second_G a m d n)
  dsimp only [Iso.trans, Iso.app, Functor.mapIso] at hr hl
  apply (cancel_mono (l.hom.app ((a, m), d ⊙ₗ n))).1
  simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Category.assoc,
    Iso.inv_hom_id_app, Category.comp_id]
  erw [← Category.assoc, hr, hl]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc]

variable [F.Linear k] [PreservesFiniteColimits F] [G.Linear k] [PreservesFiniteColimits G]

/-- Both balanced compatibility equations and the inverse of the identity comparison. -/
def outerCompatibleIso :
    (outerRestriction (P := P) q β).obj ⟨F, ⟨inferInstance, inferInstance⟩⟩ ≅
      (outerRestriction (P := P) q β).obj ⟨G, ⟨inferInstance, inferInstance⟩⟩ :=
  OuterRestrictionHom.isoMk (r ≪≫ l.symm)
    (outerGenerator_first q β r l h) (outerGenerator_second q β r l h)

variable (hF : (outerRestriction (P := P) q β).FullyFaithful)

/-- Lift the canonical identity using the true linear right-exact transformation source. -/
noncomputable def canonicalOuterIso : F ≅ G :=
  (ObjectProperty.ι (fun H : Q ⥤ P ↦ H.Linear k ∧ PreservesFiniteColimits H)).mapIso
    (hF.preimageIso (outerCompatibleIso q β r l h))

/-- The forward lift has the prescribed generator comparison. -/
theorem canonicalOuterIso_hom_restrict :
    Functor.whiskerLeft q (canonicalOuterIso q β r l h hF).hom = (r ≪≫ l.symm).hom := by
  exact congrArg OuterRestrictionHom.val
    (hF.map_preimage (outerCompatibleIso q β r l h).hom)

/-- The inverse lift has the inverse generator comparison. -/
theorem canonicalOuterIso_inv_restrict :
    Functor.whiskerLeft q (canonicalOuterIso q β r l h hF).inv = (r ≪≫ l.symm).inv := by
  exact congrArg OuterRestrictionHom.val
    (hF.map_preimage (outerCompatibleIso q β r l h).inv)

/-- In the given common coordinates the outer generator component is identity. -/
theorem canonicalOuterIso_app (z : (A × M) × N) :
    r.inv.app z ≫ (canonicalOuterIso q β r l h hF).hom.app (q.obj z) ≫ l.hom.app z =
      𝟙 (W.obj z) := by
  have hh := congrArg (fun τ ↦ τ.app z) (canonicalOuterIso_hom_restrict q β r l h hF)
  change (canonicalOuterIso q β r l h hF).hom.app (q.obj z) = (r ≪≫ l.symm).hom.app z at hh
  rw [hh]
  simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Category.assoc,
    Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app]

/-- Inverse generator components are identity in the same common coordinates. -/
theorem canonicalOuterIso_inv_app (z : (A × M) × N) :
    l.inv.app z ≫ (canonicalOuterIso q β r l h hF).inv.app (q.obj z) ≫ r.hom.app z =
      𝟙 (W.obj z) := by
  have hh := congrArg (fun τ ↦ τ.app z) (canonicalOuterIso_inv_restrict q β r l h hF)
  change (canonicalOuterIso q β r l h hF).inv.app (q.obj z) = (r ≪≫ l.symm).inv.app z at hh
  rw [hh]
  simp only [Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app, Category.assoc,
    Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app]

/-- The identity generator comparison determines the lift uniquely. -/
theorem canonicalOuterIso_unique (η : F ⟶ G)
    (hη : Functor.whiskerLeft q η = (r ≪≫ l.symm).hom) :
    η = (canonicalOuterIso q β r l h hF).hom := by
  have hi : (⟨η⟩ : (⟨F, ⟨inferInstance, inferInstance⟩⟩ :
      (ObjectProperty.FullSubcategory (fun H : Q ⥤ P ↦ H.Linear k ∧ PreservesFiniteColimits H))) ⟶
        ⟨G, ⟨inferInstance, inferInstance⟩⟩) =
      ⟨(canonicalOuterIso q β r l h hF).hom⟩ := by
    apply hF.map_injective
    apply OuterRestrictionHom.ext
    exact hη.trans (canonicalOuterIso_hom_restrict q β r l h hF).symm
  exact congrArg (fun τ ↦ τ.hom) hi

section Exterior
variable (E : Type*) [Category* E] [MonoidalCategory E]
  [MonoidalLeftAction E ((A × M) × N)] [MonoidalLeftAction E Q]
  [MonoidalLeftAction E P]
  [q.LeftLinear E] [F.LeftLinear E] [G.LeftLinear E] [W.LeftLinear E]
  [NatTrans.IsLeftLinear r.hom E] [NatTrans.IsLeftLinear l.hom E]
  [∀ a : E, (MonoidalLeftAction.actionLeft P a).Linear k]
  [∀ a : E, PreservesFiniteColimits (MonoidalLeftAction.actionLeft P a)]

/-- Reflect left equivariance from the supplied coherent common-coordinate lineators.
This applies to each actual outer-unit lift and uses the qualified transformation source. -/
theorem canonicalOuterIso_isLeftLinear :
    NatTrans.IsLeftLinear (canonicalOuterIso q β r l h hF).hom E := by
  let η := canonicalOuterIso q β r l h hF
  have hq : NatTrans.IsLeftLinear
      (Functor.whiskerLeft q η.hom) E := by
    rw [canonicalOuterIso_hom_restrict q β r l h hF]
    change NatTrans.IsLeftLinear (r.hom ≫ l.inv) E
    infer_instance
  constructor
  intro a x
  let FF : (ObjectProperty.FullSubcategory (fun H : Q ⥤ P ↦ H.Linear k ∧ PreservesFiniteColimits H)) :=
    ⟨F ⋙ MonoidalLeftAction.actionLeft P a,
      ⟨inferInstance, inferInstance⟩⟩
  let i : G ⋙ MonoidalLeftAction.actionLeft P a ≅ MonoidalLeftAction.actionLeft Q a ⋙ G :=
    NatIso.ofComponents (Functor.LeftLinear.μₗIso G a) (fun f ↦ Functor.LaxLeftLinear.μₗ_naturality_right G a f)
  let GG : (ObjectProperty.FullSubcategory (fun H : Q ⥤ P ↦ H.Linear k ∧ PreservesFiniteColimits H)) :=
    ⟨MonoidalLeftAction.actionLeft Q a ⋙ G, ⟨Functor.linear_of_iso k i,
      preservesFiniteColimits_of_natIso i⟩⟩
  let τ₁ : FF.obj ⟶ GG.obj := Functor.LaxLeftLinear.lineator F a ≫
    Functor.whiskerLeft (MonoidalLeftAction.actionLeft Q a) η.hom
  let τ₂ : FF.obj ⟶ GG.obj :=
    Functor.whiskerRight η.hom (MonoidalLeftAction.actionLeft P a) ≫
      Functor.LaxLeftLinear.lineator G a
  have he : (outerRestriction (P := P) q β).map
      (ObjectProperty.homMk (X := FF) (Y := GG) τ₁) =
    (outerRestriction (P := P) q β).map
      (ObjectProperty.homMk (X := FF) (Y := GG) τ₂) := by
    apply OuterRestrictionHom.ext
    rw [outerRestriction_map_val, outerRestriction_map_val]
    dsimp only [ObjectProperty.homMk]
    ext z
    simp only [τ₁, τ₂, NatTrans.comp_app, Functor.whiskerLeft_app,
      Functor.whiskerRight_app, Functor.LaxLeftLinear.lineator_app]
    change Functor.LaxLeftLinear.μₗ F a (q.obj z) ≫
      η.hom.app (a ⊙ₗ q.obj z) =
        a ⊴ₗ η.hom.app (q.obj z) ≫
          Functor.LaxLeftLinear.μₗ G a (q.obj z)
    apply (cancel_mono (G.map
      (Functor.LaxLeftLinear.μₗ q a z))).1
    have hh := NatTrans.IsLeftLinear.μₗ_comp_app
      (Functor.whiskerLeft q η.hom) a z
    simp only [Functor.LaxLeftLinear.comp_μₗ, Functor.whiskerLeft_app] at hh
    erw [Category.assoc, ← η.hom.naturality]
    simpa only [Category.assoc] using hh
  have hs := congrArg (fun f ↦ f.hom) (hF.map_injective he)
  have hx := congrArg (fun τ ↦ τ.app x) hs
  dsimp only [ObjectProperty.homMk] at hx
  simp only [τ₁, τ₂, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, Functor.LaxLeftLinear.lineator_app] at hx
  change Functor.LaxLeftLinear.μₗ F a x ≫ η.hom.app (a ⊙ₗ x) =
    a ⊴ₗ η.hom.app x ≫ Functor.LaxLeftLinear.μₗ G a x at hx
  exact hx

end Exterior

section ExteriorRight
open MonoidalOpposite
variable (E : Type*) [Category* E] [MonoidalCategory E]
  [MonoidalRightAction E ((A × M) × N)] [MonoidalRightAction E Q]
  [MonoidalRightAction E P]
  [q.RightLinear E] [F.RightLinear E] [G.RightLinear E] [W.RightLinear E]
  [∀ a : E, (MonoidalRightAction.actionRight P a).Linear k]
  [∀ a : E, PreservesFiniteColimits (MonoidalRightAction.actionRight P a)]

/-- Right equivariance of the canonical outer lift, reflected from the two
underlying coherent comparisons. Only the actor is replaced by its monoidal opposite. -/
theorem canonicalOuterIso_right_equivariance
    (hr : ∀ (z : (A × M) × N) (a : E),
      Functor.LaxRightLinear.μᵣ F (q.obj z) a ≫
        F.map (Functor.LaxRightLinear.μᵣ q z a) ≫ r.hom.app (z ⊙ᵣ a) =
          r.hom.app z ⊵ᵣ a ≫ Functor.LaxRightLinear.μᵣ W z a)
    (hl : ∀ (z : (A × M) × N) (a : E),
      Functor.LaxRightLinear.μᵣ G (q.obj z) a ≫
        G.map (Functor.LaxRightLinear.μᵣ q z a) ≫ l.hom.app (z ⊙ᵣ a) =
          l.hom.app z ⊵ᵣ a ≫ Functor.LaxRightLinear.μᵣ W z a)
    (a : E) (x : Q) :
    Functor.LaxRightLinear.μᵣ F x a ≫
        (canonicalOuterIso q β r l h hF).hom.app (x ⊙ᵣ a) =
      (canonicalOuterIso q β r l h hF).hom.app x ⊵ᵣ a ≫
        Functor.LaxRightLinear.μᵣ G x a := by
  let := MonoidalLeftAction.monoidalOppositeLeftAction E ((A × M) × N)
  let := MonoidalLeftAction.monoidalOppositeLeftAction E Q
  let := MonoidalLeftAction.monoidalOppositeLeftAction E P
  let := UnitCompositeData.unitMonoidalOppositeLeftLinear E q
  let := UnitCompositeData.unitMonoidalOppositeLeftLinear E F
  let := UnitCompositeData.unitMonoidalOppositeLeftLinear E G
  let := UnitCompositeData.unitMonoidalOppositeLeftLinear E W
  let : ∀ a : Eᴹᵒᵖ, (MonoidalLeftAction.actionLeft P a).Linear k :=
    fun a ↦ by change (MonoidalRightAction.actionRight P (unmop a)).Linear k; infer_instance
  let : ∀ a : Eᴹᵒᵖ, PreservesFiniteColimits (MonoidalLeftAction.actionLeft P a) :=
    fun a ↦ by change PreservesFiniteColimits (MonoidalRightAction.actionRight P (unmop a)); infer_instance
  let : NatTrans.IsLeftLinear r.hom Eᴹᵒᵖ := ⟨by
    intro a z
    dsimp only [Functor.LaxLeftLinear.comp_μₗ,
      UnitCompositeData.unitMonoidalOppositeLeftLinear]
    erw [Category.assoc]
    exact hr z (unmop a)⟩
  let : NatTrans.IsLeftLinear l.hom Eᴹᵒᵖ := ⟨by
    intro a z
    dsimp only [Functor.LaxLeftLinear.comp_μₗ,
      UnitCompositeData.unitMonoidalOppositeLeftLinear]
    erw [Category.assoc]
    exact hl z (unmop a)⟩
  let := canonicalOuterIso_isLeftLinear q β r l h hF Eᴹᵒᵖ
  exact NatTrans.IsLeftLinear.μₗ_comp_app (canonicalOuterIso q β r l h hF).hom (mop a) x

end ExteriorRight

end OuterLift

end Triple
section LeftOuterComposites
variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [MonoidalLeftAction C M]
  {N : Type u₃} [Category.{v₃} N]
  {P : Type u₄} [Category.{v₄} P] [MonoidalLeftAction C P]
  {CM : Type u₅} [Category.{v₅} CM]
  {QL : Type u₆} [Category.{v₆} QL]
  {QR : Type u₇} [Category.{v₇} QR]
  (U : M × N ⥤ P) (qCM : C × M ⥤ CM)
  (qL : CM × N ⥤ QL) (qR : C × P ⥤ QR)

/-- The actual left outer unit, action-defined units and associator comparisons.
The exterior comparison is the supplied coherent binary left lineator in
uncurried coordinates, rather than a comparison between the sought composites. -/
structure LeftOuterCompositeData where
  moduleUnit : CM ≌ M
  outerUnit : QR ≌ P
  associator : QL ≌ QR
  contract : QL ⥤ P
  moduleComparison : qCM ⋙ moduleUnit.functor ≅
    Functor.uncurry.obj (MonoidalLeftAction.curriedAction C M)
  contractionComparison : qL ⋙ contract ≅ moduleUnit.functor.prod (𝟭 N) ⋙ U
  outerComparison : qR ⋙ outerUnit.functor ≅
    Functor.uncurry.obj (MonoidalLeftAction.curriedAction C P)
  associatorComparison : (qCM.prod (𝟭 N) ⋙ qL) ⋙ associator.functor ≅
    prod.associator C M N ⋙ (𝟭 C).prod U ⋙ qR
  exteriorComparison :
    (Functor.uncurry.obj (MonoidalLeftAction.curriedAction C M)).prod (𝟭 N) ⋙ U ≅
      prod.associator C M N ⋙ (𝟭 C).prod U ⋙
        Functor.uncurry.obj (MonoidalLeftAction.curriedAction C P)

  exterior_tensor (a b : C) (m : M) (n : N) :
    exteriorComparison.app ((a ⊗ b, m), n) ≪≫ αₗ a b (U.obj (m, n)) =
      U.mapIso (Iso.prod (αₗ a b m) (Iso.refl n)) ≪≫
        exteriorComparison.app ((a, b ⊙ₗ m), n) ≪≫
          (MonoidalLeftAction.actionLeft P a).mapIso (exteriorComparison.app ((b, m), n))
  exterior_unit (m : M) (n : N) :
    exteriorComparison.app ((𝟙_ C, m), n) ≪≫ λₗ (U.obj (m, n)) =
      U.mapIso (Iso.prod (λₗ m) (Iso.refl n))

namespace LeftOuterCompositeData
variable {U qCM qL qR} (c : LeftOuterCompositeData U qCM qL qR)

/-- Contract the actual regular left outer factor before rebracketing. -/
abbrev firstFunctor : QL ⥤ P := c.contract

/-- Rebracket, then use the actual action-defined left unit of the binary product. -/
abbrev secondFunctor : QL ⥤ P := c.associator.functor ⋙ c.outerUnit.functor

/-- The first composite in the common coordinates `c ▷ U(m,n)`. -/
@[expose] def firstComparison : (qCM.prod (𝟭 N) ⋙ qL) ⋙ c.firstFunctor ≅
    prod.associator C M N ⋙ (𝟭 C).prod U ⋙
      Functor.uncurry.obj (MonoidalLeftAction.curriedAction C P) :=
  Functor.associator (qCM.prod (𝟭 N)) qL c.contract ≪≫
    Functor.isoWhiskerLeft (qCM.prod (𝟭 N)) c.contractionComparison ≪≫
      (Functor.associator (qCM.prod (𝟭 N)) (c.moduleUnit.functor.prod (𝟭 N)) U).symm ≪≫
        Functor.isoWhiskerRight (NatIso.prod c.moduleComparison (Iso.refl (𝟭 N))) U ≪≫
          c.exteriorComparison

/-- The second composite in the same coordinates, using the actual associator. -/
@[expose] def secondComparison : (qCM.prod (𝟭 N) ⋙ qL) ⋙ c.secondFunctor ≅
    prod.associator C M N ⋙ (𝟭 C).prod U ⋙
      Functor.uncurry.obj (MonoidalLeftAction.curriedAction C P) :=
  (Functor.associator (qCM.prod (𝟭 N) ⋙ qL) c.associator.functor
    c.outerUnit.functor).symm ≪≫
    Functor.isoWhiskerRight c.associatorComparison c.outerUnit.functor ≪≫
      Functor.associator (prod.associator C M N ⋙ (𝟭 C).prod U) qR
        c.outerUnit.functor ≪≫
        Functor.isoWhiskerLeft (prod.associator C M N ⋙ (𝟭 C).prod U) c.outerComparison


end LeftOuterCompositeData
end LeftOuterComposites

section RightOuterComposites
variable {E : Type u₁} [Category.{v₁} E] [MonoidalCategory E]
  {M : Type u₂} [Category.{v₂} M]
  {N : Type u₃} [Category.{v₃} N] [MonoidalRightAction E N]
  {P : Type u₄} [Category.{v₄} P] [MonoidalRightAction E P]
  {NE : Type u₅} [Category.{v₅} NE]
  {QL : Type u₆} [Category.{v₆} QL]
  {QR : Type u₇} [Category.{v₇} QR]
  (U : M × N ⥤ P) (qNE : N × E ⥤ NE)
  (qL : P × E ⥤ QL) (qR : M × NE ⥤ QR)

/-- Actual right outer unit and associator data with the supplied coherent
binary right lineator in uncurried coordinates. -/
structure RightOuterCompositeData where
  moduleUnit : NE ≌ N
  outerUnit : QL ≌ P
  associator : QL ≌ QR
  contract : QR ⥤ P
  moduleComparison : qNE ⋙ moduleUnit.functor ≅
    Functor.uncurry.obj (MonoidalRightAction.curriedAction E N).flip
  contractionComparison : qR ⋙ contract ≅ (𝟭 M).prod moduleUnit.functor ⋙ U
  outerComparison : qL ⋙ outerUnit.functor ≅
    Functor.uncurry.obj (MonoidalRightAction.curriedAction E P).flip
  associatorComparison : (U.prod (𝟭 E) ⋙ qL) ⋙ associator.functor ≅
    prod.associator M N E ⋙ (𝟭 M).prod qNE ⋙ qR
  exteriorComparison : prod.associator M N E ⋙ (𝟭 M).prod
      (Functor.uncurry.obj (MonoidalRightAction.curriedAction E N).flip) ⋙ U ≅
    U.prod (𝟭 E) ⋙ Functor.uncurry.obj (MonoidalRightAction.curriedAction E P).flip

  exterior_tensor (m : M) (n : N) (a b : E) :
    exteriorComparison.app ((m, n), a ⊗ b) ≪≫ αᵣ (U.obj (m, n)) a b =
      U.mapIso (Iso.prod (Iso.refl m) (αᵣ n a b)) ≪≫
        exteriorComparison.app ((m, n ⊙ᵣ a), b) ≪≫
          (MonoidalRightAction.actionRight P b).mapIso (exteriorComparison.app ((m, n), a))
  exterior_unit (m : M) (n : N) :
    exteriorComparison.app ((m, n), 𝟙_ E) ≪≫ ρᵣ (U.obj (m, n)) =
      U.mapIso (Iso.prod (Iso.refl m) (ρᵣ n))

namespace RightOuterCompositeData
variable {U qNE qL qR} (c : RightOuterCompositeData U qNE qL qR)

/-- Use the actual regular right outer unit before rebracketing. -/
abbrev firstFunctor : QL ⥤ P := c.outerUnit.functor

/-- Rebracket, then contract the regular right factor in `N ⊠ E`. -/
abbrev secondFunctor : QL ⥤ P := c.associator.functor ⋙ c.contract

/-- The actual right outer contraction in the coordinates `U(m,n) ◁ e`. -/
@[expose] def firstComparison : (U.prod (𝟭 E) ⋙ qL) ⋙ c.firstFunctor ≅
    U.prod (𝟭 E) ⋙ Functor.uncurry.obj (MonoidalRightAction.curriedAction E P).flip :=
  Functor.associator (U.prod (𝟭 E)) qL c.outerUnit.functor ≪≫
    Functor.isoWhiskerLeft (U.prod (𝟭 E)) c.outerComparison

/-- Rebracketing and the action-defined module unit in the same coordinates. -/
@[expose] def secondComparison : (U.prod (𝟭 E) ⋙ qL) ⋙ c.secondFunctor ≅
    U.prod (𝟭 E) ⋙ Functor.uncurry.obj (MonoidalRightAction.curriedAction E P).flip :=
  (Functor.associator (U.prod (𝟭 E) ⋙ qL) c.associator.functor c.contract).symm ≪≫
    Functor.isoWhiskerRight c.associatorComparison c.contract ≪≫
      Functor.associator (prod.associator M N E ⋙ (𝟭 M).prod qNE) qR c.contract ≪≫
        Functor.isoWhiskerLeft (prod.associator M N E ⋙ (𝟭 M).prod qNE)
          c.contractionComparison ≪≫
          (Functor.associator (prod.associator M N E ⋙ (𝟭 M).prod qNE)
            ((𝟭 M).prod c.moduleUnit.functor) U).symm ≪≫
            Functor.isoWhiskerRight (Functor.isoWhiskerLeft (prod.associator M N E)
              (NatIso.prod (Iso.refl (𝟭 M)) c.moduleComparison)) U ≪≫
                c.exteriorComparison


end RightOuterCompositeData
end RightOuterComposites

end CategoryTheory.RelativeBalancedTensor
