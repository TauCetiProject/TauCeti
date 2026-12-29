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
# Middle-unit coherence for chosen relative balanced products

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
  /-- The first prescribed balance, transferring the first acting object. -/
  first (m : M) (e d : D) (n : N) :
    q.obj ((m ⊙ᵣ e, d), n) ≅ q.obj ((m, e ⊗ d), n)
  /-- The independent second prescribed balance, transferring the second acting object. -/
  second (m : M) (d e : D) (n : N) :
    q.obj ((m, d ⊗ e), n) ≅ q.obj ((m, d), e ⊙ₗ n)
  /-- Naturality of this prescribed comparison in all indicated variables. -/
  first_naturality {m m' : M} {e e' d d' : D} {n n' : N}
      (f : m ⟶ m') (g : e ⟶ e') (h : d ⟶ d') (s : n ⟶ n') :
    q.map (Prod.mkHom (Prod.mkHom (f ⊙ᵣₘ g) h) s) ≫ (first m' e' d' n').hom =
      (first m e d n).hom ≫ q.map (Prod.mkHom (Prod.mkHom f (g ⊗ₘ h)) s)
  /-- Naturality of this prescribed comparison in all indicated variables. -/
  second_naturality {m m' : M} {d d' e e' : D} {n n' : N}
      (f : m ⟶ m') (g : d ⟶ d') (h : e ⟶ e') (s : n ⟶ n') :
    q.map (Prod.mkHom (Prod.mkHom f (g ⊗ₘ h)) s) ≫ (second m' d' e' n').hom =
      (second m d e n).hom ≫ q.map (Prod.mkHom (Prod.mkHom f g) (h ⊙ₗₘ s))
  /-- Compatibility with the displayed native tensor associators. -/
  first_tensor (m : M) (a b d : D) (n : N) :
    first (m ⊙ᵣ a) b d n ≪≫ first m a (b ⊗ d) n =
      q.mapIso (Iso.prod (Iso.prod (αᵣ m a b).symm (Iso.refl d)) (Iso.refl n)) ≪≫
        first m (a ⊗ b) d n ≪≫
          q.mapIso (Iso.prod (Iso.prod (Iso.refl m) (α_ a b d)) (Iso.refl n))
  /-- Compatibility with the displayed native tensor associators. -/
  second_tensor (m : M) (d a b : D) (n : N) :
    second m (d ⊗ a) b n ≪≫ second m d a (b ⊙ₗ n) =
      q.mapIso (Iso.prod (Iso.prod (Iso.refl m) (α_ d a b)) (Iso.refl n)) ≪≫
        second m d (a ⊗ b) n ≪≫
          q.mapIso (Iso.prod (Iso.prod (Iso.refl m) (Iso.refl d)) (αₗ a b n))
  /-- Compatibility with the displayed native action unitors. -/
  first_unit (m : M) (d : D) (n : N) :
    first m (𝟙_ D) d n ≪≫
        q.mapIso (Iso.prod (Iso.prod (Iso.refl m) (λ_ d)) (Iso.refl n)) =
      q.mapIso (Iso.prod (Iso.prod (ρᵣ m) (Iso.refl d)) (Iso.refl n))
  /-- Compatibility with the displayed native action unitors. -/
  second_unit (m : M) (d : D) (n : N) :
    second m d (𝟙_ D) n ≪≫
        q.mapIso (Iso.prod (Iso.prod (Iso.refl m) (Iso.refl d)) (λₗ n)) =
      q.mapIso (Iso.prod (Iso.prod (Iso.refl m) (ρ_ d)) (Iso.refl n))
  /-- Compatibility of the two indicated balances or bimodule lineators. -/
  mixed (m : M) (a d b : D) (n : N) :
    second (m ⊙ᵣ a) d b n ≪≫ first m a d (b ⊙ₗ n) =
      first m a (d ⊗ b) n ≪≫
        q.mapIso (Iso.prod (Iso.prod (Iso.refl m) (α_ a d b).symm) (Iso.refl n)) ≪≫
          second m (a ⊗ d) b n
  /-- Separate scalar linearity of the indicated generator or action functor. -/
  linear_first (d : D) (n : N) :
    (Prod.sectL M d ⋙ Prod.sectL (M × D) n ⋙ q).Linear k
  /-- Separate scalar linearity of the indicated generator or action functor. -/
  linear_middle (m : M) (n : N) :
    (Prod.sectR m D ⋙ Prod.sectL (M × D) n ⋙ q).Linear k
  /-- Separate scalar linearity of the indicated generator or action functor. -/
  linear_last (m : M) (d : D) : (Prod.sectR (m, d) N ⋙ q).Linear k
  /-- Finite-colimit preservation of the indicated generator or action functor. -/
  rex_first (d : D) (n : N) :
    PreservesFiniteColimits (Prod.sectL M d ⋙ Prod.sectL (M × D) n ⋙ q)
  /-- Finite-colimit preservation of the indicated generator or action functor. -/
  rex_middle (m : M) (n : N) :
    PreservesFiniteColimits (Prod.sectR m D ⋙ Prod.sectL (M × D) n ⋙ q)
  /-- Finite-colimit preservation of the indicated generator or action functor. -/
  rex_last (m : M) (d : D) : PreservesFiniteColimits (Prod.sectR (m, d) N ⋙ q)

variable {k}
/-- The image object of a right-exact scalar-linear functor under balanced restriction. -/
structure UnitRestrictionObject (q : (M × D) × N ⥤ Q) (β : UnitGeneratorBalance k q) where
  /-- The underlying object of the true scalar-linear right-exact functor source. -/
  obj : (ObjectProperty.FullSubcategory (fun H : Q ⥤ P ↦ H.Linear k ∧ PreservesFiniteColimits H))

variable (q : (M × D) × N ⥤ Q) (β : UnitGeneratorBalance k q)

/-- Transformations between actual images of the chosen coherent generator,
with both balance squares retained. -/
@[ext] structure UnitRestrictionHom (F G : UnitRestrictionObject (k := k) (P := P) q β) where
  /-- The underlying natural transformation of the restricted generators. -/
  val : q ⋙ F.obj.obj ⟶ q ⋙ G.obj.obj
  /-- The first prescribed balance, transferring the first acting object. -/
  first (m : M) (e d : D) (n : N) :
    F.obj.obj.map (β.first m e d n).hom ≫ val.app ((m, e ⊗ d), n) =
      val.app ((m ⊙ᵣ e, d), n) ≫ G.obj.obj.map (β.first m e d n).hom
  /-- The independent second prescribed balance, transferring the second acting object. -/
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
  /-- The chosen action-defined equivalence contracting the right module with the regular actor. -/
  rightUnit : MD ≌ M
  /-- The chosen action-defined equivalence contracting the regular actor with the left module. -/
  leftUnit : DN ≌ N
  /-- The chosen equivalence rebracketing the two relative triple products. -/
  associator : QL ≌ QR
  /-- The first chosen unit contraction on the left-bracketed product. -/
  contractRight : QL ⥤ P
  /-- The second chosen unit contraction on the right-bracketed product. -/
  contractLeft : QR ⥤ P
  /-- The prescribed generator comparison identifying the right unit with the native right action. -/
  rightUnitComparison : qMD ⋙ rightUnit.functor ≅
    Functor.uncurry.obj (MonoidalRightAction.curriedAction D M).flip
  /-- The prescribed generator comparison identifying the left unit with the native left action. -/
  leftUnitComparison : qDN ⋙ leftUnit.functor ≅
    Functor.uncurry.obj (MonoidalLeftAction.curriedAction D N)
  /-- The independent generator comparison for the first actual contraction. -/
  rightContractionComparison : qL ⋙ contractRight ≅
    rightUnit.functor.prod (𝟭 N) ⋙ U
  /-- The independent generator comparison for the second actual contraction. -/
  leftContractionComparison : qR ⋙ contractLeft ≅
    (𝟭 M).prod leftUnit.functor ⋙ U
  /-- The prescribed comparison of the two universal trifunctors under the chosen associator. -/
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
  /-- The independently prescribed transport for this actual composite and balance. -/
  first_right (m : M) (e d : D) (n : N) :
    c.firstFunctor.mapIso (β₁ m e d n) ≪≫ c.firstComparison.app ((m, e ⊗ d), n) =
      c.firstComparison.app ((m ⊙ᵣ e, d), n) ≪≫
        U.mapIso (Iso.prod (αᵣ m e d).symm (Iso.refl n))
  /-- The independently prescribed transport for this actual composite and balance. -/
  first_left (m : M) (e d : D) (n : N) :
    c.secondFunctor.mapIso (β₁ m e d n) ≪≫ c.secondComparison.app ((m, e ⊗ d), n) =
      c.secondComparison.app ((m ⊙ᵣ e, d), n) ≪≫
        b.app ((m, e), d ⊙ₗ n) ≪≫
          (U.mapIso (Iso.prod (Iso.refl m) (αₗ e d n))).symm
  /-- The independently prescribed transport for this actual composite and balance. -/
  second_right (m : M) (d e : D) (n : N) :
    c.firstFunctor.mapIso (β₂ m d e n) ≪≫ c.firstComparison.app ((m, d), e ⊙ₗ n) =
      c.firstComparison.app ((m, d ⊗ e), n) ≪≫
        (U.mapIso (Iso.prod (αᵣ m d e).symm (Iso.refl n))).symm ≪≫
          b.app ((m ⊙ᵣ d, e), n)
  /-- The independently prescribed transport for this actual composite and balance. -/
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
  [(qMD.prod (𝟭 N) ⋙ qL).LaxLeftLinear C]
  [c.firstFunctor.LaxLeftLinear C] [c.secondFunctor.LaxLeftLinear C]
  [((Functor.uncurry.obj (MonoidalRightAction.curriedAction D M).flip).prod
    (𝟭 N) ⋙ U).LaxLeftLinear C]
  [(prod.associator M D N ⋙ (𝟭 M).prod
    (Functor.uncurry.obj (MonoidalLeftAction.curriedAction D N)) ⋙ U).LaxLeftLinear C]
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
open MonoidalLeftAction
variable (C : Type*) [Category* C] [MonoidalCategory C]
  [MonoidalLeftAction C ((M × D) × N)] [MonoidalLeftAction C QL]
  [MonoidalLeftAction C P]
  [(qMD.prod (𝟭 N) ⋙ qL).LaxLeftLinear C]
  [c.firstFunctor.LaxLeftLinear C] [c.secondFunctor.LaxLeftLinear C]
  [((Functor.uncurry.obj (MonoidalRightAction.curriedAction D M).flip).prod
    (𝟭 N) ⋙ U).LaxLeftLinear C]
  [(prod.associator M D N ⋙ (𝟭 M).prod
    (Functor.uncurry.obj (MonoidalLeftAction.curriedAction D N)) ⋙ U).LaxLeftLinear C]
  [NatTrans.IsLeftLinear c.firstComparison.hom C]
  [NatTrans.IsLeftLinear c.secondComparison.hom C]
  [NatTrans.IsLeftLinear b.hom C]
  (hA : ∀ a : C,
    ((c.firstFunctor ⋙ actionLeft P a).Linear k ∧ PreservesFiniteColimits (c.firstFunctor ⋙ actionLeft P a)) ∧
    ((actionLeft QL a ⋙ c.secondFunctor).Linear k ∧ PreservesFiniteColimits (actionLeft QL a ⋙ c.secondFunctor)))
  (hQ : ∀ (a : C) (z : ((M × D) × N)), Mono (c.secondFunctor.map (Functor.LaxLeftLinear.μₗ (qMD.prod (𝟭 N) ⋙ qL) a z)))

include hA hQ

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
    ⟨c.firstFunctor ⋙ actionLeft P a, (hA a).1⟩
  let G : (ObjectProperty.FullSubcategory (fun H : QL ⥤ P ↦ H.Linear k ∧ PreservesFiniteColimits H)) :=
    ⟨actionLeft QL a ⋙ c.secondFunctor, (hA a).2⟩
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
    let : Mono (c.secondFunctor.map (Functor.LaxLeftLinear.μₗ (qMD.prod (𝟭 N) ⋙ qL) a z)) := hQ a z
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
open MonoidalRightAction
open MonoidalOpposite
variable (C : Type*) [Category* C] [MonoidalCategory C]
  [MonoidalRightAction C ((M × D) × N)] [MonoidalRightAction C QL]
  [MonoidalRightAction C P]
  [(qMD.prod (𝟭 N) ⋙ qL).LaxRightLinear C]
  [c.firstFunctor.LaxRightLinear C] [c.secondFunctor.LaxRightLinear C]
  [((Functor.uncurry.obj (MonoidalRightAction.curriedAction D M).flip).prod
    (𝟭 N) ⋙ U).LaxRightLinear C]
  [(prod.associator M D N ⋙ (𝟭 M).prod
    (Functor.uncurry.obj (MonoidalLeftAction.curriedAction D N)) ⋙ U).LaxRightLinear C]
  (hA : ∀ a : C,
    ((c.firstFunctor ⋙ actionRight P a).Linear k ∧ PreservesFiniteColimits (c.firstFunctor ⋙ actionRight P a)) ∧
    ((actionRight QL a ⋙ c.secondFunctor).Linear k ∧ PreservesFiniteColimits (actionRight QL a ⋙ c.secondFunctor)))
  (hQ : ∀ (a : C) (z : ((M × D) × N)), Mono (c.secondFunctor.map (Functor.LaxRightLinear.μᵣ (qMD.prod (𝟭 N) ⋙ qL) z a)))

include hA hQ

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
  let := Functor.LaxRightLinear.monoidalOppositeLaxLeftLinear C (qMD.prod (𝟭 N) ⋙ qL)
  let := Functor.LaxRightLinear.monoidalOppositeLaxLeftLinear C c.firstFunctor
  let := Functor.LaxRightLinear.monoidalOppositeLaxLeftLinear C c.secondFunctor
  let := Functor.LaxRightLinear.monoidalOppositeLaxLeftLinear C
    ((Functor.uncurry.obj (MonoidalRightAction.curriedAction D M).flip).prod (𝟭 N) ⋙ U)
  let := Functor.LaxRightLinear.monoidalOppositeLaxLeftLinear C
    (prod.associator M D N ⋙ (𝟭 M).prod
      (Functor.uncurry.obj (MonoidalLeftAction.curriedAction D N)) ⋙ U)
  let : NatTrans.IsLeftLinear c.firstComparison.hom Cᴹᵒᵖ := by
    constructor
    intro a z
    dsimp only [Functor.LaxLeftLinear.comp_μₗ, Functor.LaxRightLinear.monoidalOppositeLaxLeftLinear]
    erw [Category.assoc]
    exact hr z (unmop a)
  let : NatTrans.IsLeftLinear c.secondComparison.hom Cᴹᵒᵖ := by
    constructor
    intro a z
    dsimp only [Functor.LaxLeftLinear.comp_μₗ, Functor.LaxRightLinear.monoidalOppositeLaxLeftLinear]
    erw [Category.assoc]
    exact hl z (unmop a)
  let : NatTrans.IsLeftLinear b.hom Cᴹᵒᵖ := by
    constructor
    intro a z
    exact hb z (unmop a)
  let : NatTrans.IsLeftLinear (c.middleUnitIso k b β h multiplicativity hF).hom Cᴹᵒᵖ :=
    c.middleUnitIso_isLeftLinear k b β h multiplicativity hF Cᴹᵒᵖ (fun a ↦ hA (unmop a)) (fun a z ↦ hQ (unmop a) z)
  have hh := NatTrans.IsLeftLinear.μₗ_comp_app
    (c.middleUnitIso k b β h multiplicativity hF).hom (mop a) x
  exact hh

end ExteriorRight

end UniversalLift

end UnitCompositeData

end UnitComposites


end CategoryTheory.RelativeBalancedTensor
