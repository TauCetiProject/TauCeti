/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu (jcguu95@gmail.com)
-/
module
/- AI assistance: aided by Muse Spark, Codex, and Claude -/
public import TauCeti.CategoryTheory.Monoidal.Action.Balanced.MiddleUnitCoherence

/-!
# Coherent outer generators and the unit comparison lift

Both independently balanced generator squares determine the canonical identity in
common coordinates. The true scalar-linear right-exact transformation source supplies
invertibility and uniqueness; supplied coherent exterior lineators give equivariance.

Reference: Greenough, arXiv:0911.4979v4, Definitions 3.3–3.4 and Proposition 4.11,
printed pp. 11 and 24–25. Actual unit composites and their native generator transports
are in `OuterUnitCoherence`, and paired-functor naturality is in `UnitNaturality`.
-/

public section
namespace CategoryTheory.RelativeBalancedTensor
open MonoidalCategory Limits
open scoped MonoidalLeftAction MonoidalRightAction
universe v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ u₁ u₂ u₃ u₄ u₅ u₆ u₇ u₈

section Triple
variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  {A : Type u₃} [Category.{v₃} A] [MonoidalRightAction C A]
  {M : Type u₄} [Category.{v₄} M] [MonoidalLeftAction C M] [MonoidalRightAction D M]
  {N : Type u₅} [Category.{v₅} N] [MonoidalLeftAction D N]
  {Q : Type u₆} [Category.{v₆} Q]

/-- Coherent exchange for the two supplied native actions on the middle module. -/
structure UnitBimoduleExchange where
  /-- The natural exchange between the supplied left and right module actions. -/
  iso (c : C) (m : M) (d : D) : c ⊙ₗ (m ⊙ᵣ d) ≅ (c ⊙ₗ m) ⊙ᵣ d
  /-- Naturality of this prescribed comparison in all indicated variables. -/
  naturality {c c' : C} {m m' : M} {d d' : D}
      (f : c ⟶ c') (g : m ⟶ m') (h : d ⟶ d') :
    (f ⊙ₗₘ (g ⊙ᵣₘ h)) ≫ (iso c' m' d').hom =
      (iso c m d).hom ≫ ((f ⊙ₗₘ g) ⊙ᵣₘ h)
  /-- Compatibility with the displayed native tensor associators. -/
  tensor_left (c e : C) (m : M) (d : D) :
    iso (c ⊗ e) m d ≪≫ (MonoidalRightAction.actionRight M d).mapIso (αₗ c e m) =
      αₗ c e (m ⊙ᵣ d) ≪≫ (MonoidalLeftAction.actionLeft M c).mapIso (iso e m d) ≪≫
        iso c (e ⊙ₗ m) d
  /-- Compatibility with the displayed native tensor associators. -/
  tensor_right (c : C) (m : M) (d e : D) :
    iso c m (d ⊗ e) ≪≫ αᵣ (c ⊙ₗ m) d e =
      (MonoidalLeftAction.actionLeft M c).mapIso (αᵣ m d e) ≪≫
        iso c (m ⊙ᵣ d) e ≪≫ (MonoidalRightAction.actionRight M e).mapIso (iso c m d)
  /-- Compatibility with the displayed native action unitors. -/
  unit_left (m : M) (d : D) :
    iso (𝟙_ C) m d ≪≫ (MonoidalRightAction.actionRight M d).mapIso (λₗ m) =
      λₗ (m ⊙ᵣ d)
  /-- Compatibility with the displayed native action unitors. -/
  unit_right (c : C) (m : M) :
    iso c m (𝟙_ D) ≪≫ ρᵣ (c ⊙ₗ m) =
      (MonoidalLeftAction.actionLeft M c).mapIso (ρᵣ m)

variable (k : Type*) [Semiring k]
  [Preadditive C] [Linear k C] [Preadditive D] [Linear k D]
  [Preadditive A] [Linear k A] [Preadditive M] [Linear k M]
  [Preadditive N] [Linear k N] [Preadditive Q] [Linear k Q]

/-- Separate scalar linearity and right exactness of every underlying native action. -/
structure OuterActionRegularity : Prop where
  /-- Separate scalar linearity of the indicated generator or action functor. -/
  linear_A_actor (a : A) : (MonoidalRightAction.actionLeft C a).Linear k
  /-- Finite-colimit preservation of the indicated generator or action functor. -/
  rex_A_actor (a : A) : PreservesFiniteColimits (MonoidalRightAction.actionLeft C a)
  /-- Separate scalar linearity of the indicated generator or action functor. -/
  linear_A_module (c : C) : (MonoidalRightAction.actionRight A c).Linear k
  /-- Finite-colimit preservation of the indicated generator or action functor. -/
  rex_A_module (c : C) : PreservesFiniteColimits (MonoidalRightAction.actionRight A c)
  /-- Separate scalar linearity of the indicated generator or action functor. -/
  linear_M_left_actor (m : M) : (MonoidalLeftAction.actionRight C m).Linear k
  /-- Finite-colimit preservation of the indicated generator or action functor. -/
  rex_M_left_actor (m : M) : PreservesFiniteColimits (MonoidalLeftAction.actionRight C m)
  /-- Separate scalar linearity of the indicated generator or action functor. -/
  linear_M_left_module (c : C) : (MonoidalLeftAction.actionLeft M c).Linear k
  /-- Finite-colimit preservation of the indicated generator or action functor. -/
  rex_M_left_module (c : C) : PreservesFiniteColimits (MonoidalLeftAction.actionLeft M c)
  /-- Separate scalar linearity of the indicated generator or action functor. -/
  linear_M_right_actor (m : M) : (MonoidalRightAction.actionLeft D m).Linear k
  /-- Finite-colimit preservation of the indicated generator or action functor. -/
  rex_M_right_actor (m : M) : PreservesFiniteColimits (MonoidalRightAction.actionLeft D m)
  /-- Separate scalar linearity of the indicated generator or action functor. -/
  linear_M_right_module (d : D) : (MonoidalRightAction.actionRight M d).Linear k
  /-- Finite-colimit preservation of the indicated generator or action functor. -/
  rex_M_right_module (d : D) : PreservesFiniteColimits (MonoidalRightAction.actionRight M d)
  /-- Separate scalar linearity of the indicated generator or action functor. -/
  linear_N_actor (n : N) : (MonoidalLeftAction.actionRight D n).Linear k
  /-- Finite-colimit preservation of the indicated generator or action functor. -/
  rex_N_actor (n : N) : PreservesFiniteColimits (MonoidalLeftAction.actionRight D n)
  /-- Separate scalar linearity of the indicated generator or action functor. -/
  linear_N_module (d : D) : (MonoidalLeftAction.actionLeft N d).Linear k
  /-- Finite-colimit preservation of the indicated generator or action functor. -/
  rex_N_module (d : D) : PreservesFiniteColimits (MonoidalLeftAction.actionLeft N d)

/-- The coherent generator of `A ⊠_C M ⊠_D N`, with both independent actors. -/
structure OuterGeneratorBalance (q : (A × M) × N ⥤ Q) where
  /-- The independently prescribed transport for this actual composite and balance. -/
  actions : OuterActionRegularity (C := C) (D := D) (A := A) (M := M) (N := N) k
  /-- The coherent native exchange on the middle bimodule. -/
  exchange : UnitBimoduleExchange (C := C) (D := D) (M := M)
  /-- The first prescribed balance, transferring the first acting object. -/
  first (a : A) (c : C) (m : M) (n : N) :
    q.obj ((a ⊙ᵣ c, m), n) ≅ q.obj ((a, c ⊙ₗ m), n)
  /-- The independent second prescribed balance, transferring the second acting object. -/
  second (a : A) (m : M) (d : D) (n : N) :
    q.obj ((a, m ⊙ᵣ d), n) ≅ q.obj ((a, m), d ⊙ₗ n)
  /-- Naturality of this prescribed comparison in all indicated variables. -/
  first_naturality {a a' : A} {c c' : C} {m m' : M} {n n' : N}
      (f : a ⟶ a') (g : c ⟶ c') (h : m ⟶ m') (s : n ⟶ n') :
    q.map (Prod.mkHom (Prod.mkHom (f ⊙ᵣₘ g) h) s) ≫ (first a' c' m' n').hom =
      (first a c m n).hom ≫ q.map (Prod.mkHom (Prod.mkHom f (g ⊙ₗₘ h)) s)
  /-- Naturality of this prescribed comparison in all indicated variables. -/
  second_naturality {a a' : A} {m m' : M} {d d' : D} {n n' : N}
      (f : a ⟶ a') (g : m ⟶ m') (h : d ⟶ d') (s : n ⟶ n') :
    q.map (Prod.mkHom (Prod.mkHom f (g ⊙ᵣₘ h)) s) ≫ (second a' m' d' n').hom =
      (second a m d n).hom ≫ q.map (Prod.mkHom (Prod.mkHom f g) (h ⊙ₗₘ s))
  /-- Compatibility with the displayed native tensor associators. -/
  first_tensor (a : A) (c e : C) (m : M) (n : N) :
    first (a ⊙ᵣ c) e m n ≪≫ first a c (e ⊙ₗ m) n =
      q.mapIso (Iso.prod (Iso.prod (αᵣ a c e).symm (Iso.refl m)) (Iso.refl n)) ≪≫
        first a (c ⊗ e) m n ≪≫
          q.mapIso (Iso.prod (Iso.prod (Iso.refl a) (αₗ c e m)) (Iso.refl n))
  /-- Compatibility with the displayed native tensor associators. -/
  second_tensor (a : A) (m : M) (d e : D) (n : N) :
    second a (m ⊙ᵣ d) e n ≪≫ second a m d (e ⊙ₗ n) =
      q.mapIso (Iso.prod (Iso.prod (Iso.refl a) (αᵣ m d e).symm) (Iso.refl n)) ≪≫
        second a m (d ⊗ e) n ≪≫
          q.mapIso (Iso.prod (Iso.prod (Iso.refl a) (Iso.refl m)) (αₗ d e n))
  /-- Compatibility with the displayed native action unitors. -/
  first_unit (a : A) (m : M) (n : N) :
    first a (𝟙_ C) m n ≪≫
        q.mapIso (Iso.prod (Iso.prod (Iso.refl a) (λₗ m)) (Iso.refl n)) =
      q.mapIso (Iso.prod (Iso.prod (ρᵣ a) (Iso.refl m)) (Iso.refl n))
  /-- Compatibility with the displayed native action unitors. -/
  second_unit (a : A) (m : M) (n : N) :
    second a m (𝟙_ D) n ≪≫
        q.mapIso (Iso.prod (Iso.prod (Iso.refl a) (Iso.refl m)) (λₗ n)) =
      q.mapIso (Iso.prod (Iso.prod (Iso.refl a) (ρᵣ m)) (Iso.refl n))
  /-- Compatibility of the two indicated balances or bimodule lineators. -/
  mixed (a : A) (c : C) (m : M) (d : D) (n : N) :
    second (a ⊙ᵣ c) m d n ≪≫ first a c m (d ⊙ₗ n) =
      first a c (m ⊙ᵣ d) n ≪≫
        q.mapIso (Iso.prod (Iso.prod (Iso.refl a) (exchange.iso c m d)) (Iso.refl n)) ≪≫
          second a (c ⊙ₗ m) d n
  /-- Separate scalar linearity of the indicated generator or action functor. -/
  linear_first (m : M) (n : N) :
    (Prod.sectL A m ⋙ Prod.sectL (A × M) n ⋙ q).Linear k
  /-- Separate scalar linearity of the indicated generator or action functor. -/
  linear_middle (a : A) (n : N) :
    (Prod.sectR a M ⋙ Prod.sectL (A × M) n ⋙ q).Linear k
  /-- Separate scalar linearity of the indicated generator or action functor. -/
  linear_last (a : A) (m : M) : (Prod.sectR (a, m) N ⋙ q).Linear k
  /-- Finite-colimit preservation of the indicated generator or action functor. -/
  rex_first (m : M) (n : N) :
    PreservesFiniteColimits (Prod.sectL A m ⋙ Prod.sectL (A × M) n ⋙ q)
  /-- Finite-colimit preservation of the indicated generator or action functor. -/
  rex_middle (a : A) (n : N) :
    PreservesFiniteColimits (Prod.sectR a M ⋙ Prod.sectL (A × M) n ⋙ q)
  /-- Finite-colimit preservation of the indicated generator or action functor. -/
  rex_last (a : A) (m : M) : PreservesFiniteColimits (Prod.sectR (a, m) N ⋙ q)

variable {k} {P : Type u₇} [Category.{v₇} P] [Preadditive P] [Linear k P]

/-- The image object of a right-exact scalar-linear functor under balanced restriction. -/
structure OuterRestrictionObject (q : (A × M) × N ⥤ Q) (β : OuterGeneratorBalance (C := C) (D := D) k q) where
  /-- The underlying object of the true scalar-linear right-exact functor source. -/
  obj : (ObjectProperty.FullSubcategory (fun H : Q ⥤ P ↦ H.Linear k ∧ PreservesFiniteColimits H))

variable (q : (A × M) × N ⥤ Q) (β : OuterGeneratorBalance (C := C) (D := D) k q)

/-- Transformations between actual images of the chosen coherent generator,
with both balance squares retained. -/
@[ext] structure OuterRestrictionHom (F G : OuterRestrictionObject (k := k) (P := P) q β) where
  /-- The underlying natural transformation of the restricted generators. -/
  val : q ⋙ F.obj.obj ⟶ q ⋙ G.obj.obj
  /-- The first prescribed balance, transferring the first acting object. -/
  first (a : A) (c : C) (m : M) (n : N) :
    F.obj.obj.map (β.first a c m n).hom ≫ val.app ((a, c ⊙ₗ m), n) =
      val.app ((a ⊙ᵣ c, m), n) ≫ G.obj.obj.map (β.first a c m n).hom
  /-- The independent second prescribed balance, transferring the second acting object. -/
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
  /-- The first prescribed balance, transferring the first acting object. -/
  first (a : A) (c : C) (m : M) (n : N) :
    W.obj ((a ⊙ᵣ c, m), n) ≅ W.obj ((a, c ⊙ₗ m), n)
  /-- The independent second prescribed balance, transferring the second acting object. -/
  second (a : A) (m : M) (d : D) (n : N) :
    W.obj ((a, m ⊙ᵣ d), n) ≅ W.obj ((a, m), d ⊙ₗ n)
  /-- The independently prescribed transport for this actual composite and balance. -/
  first_F (a : A) (c : C) (m : M) (n : N) :
    F.mapIso (β.first a c m n) ≪≫ r.app ((a, c ⊙ₗ m), n) =
      r.app ((a ⊙ᵣ c, m), n) ≪≫ first a c m n
  /-- The independently prescribed transport for this actual composite and balance. -/
  first_G (a : A) (c : C) (m : M) (n : N) :
    G.mapIso (β.first a c m n) ≪≫ l.app ((a, c ⊙ₗ m), n) =
      l.app ((a ⊙ᵣ c, m), n) ≪≫ first a c m n
  /-- The independently prescribed transport for this actual composite and balance. -/
  second_F (a : A) (m : M) (d : D) (n : N) :
    F.mapIso (β.second a m d n) ≪≫ r.app ((a, m), d ⊙ₗ n) =
      r.app ((a, m ⊙ᵣ d), n) ≪≫ second a m d n
  /-- The independently prescribed transport for this actual composite and balance. -/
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
open MonoidalLeftAction
variable (E : Type*) [Category* E] [MonoidalCategory E]
  [MonoidalLeftAction E ((A × M) × N)] [MonoidalLeftAction E Q]
  [MonoidalLeftAction E P]
  [q.LeftLinear E] [F.LeftLinear E] [G.LeftLinear E] [W.LeftLinear E]
  [NatTrans.IsLeftLinear r.hom E] [NatTrans.IsLeftLinear l.hom E]
  (hA : ∀ a : E,
    ((F ⋙ actionLeft P a).Linear k ∧ PreservesFiniteColimits (F ⋙ actionLeft P a)) ∧
    ((G ⋙ actionLeft P a).Linear k ∧ PreservesFiniteColimits (G ⋙ actionLeft P a)))

include hA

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
    ⟨F ⋙ actionLeft P a, (hA a).1⟩
  let : (G ⋙ actionLeft P a).Linear k := (hA a).2.1
  let : PreservesFiniteColimits (G ⋙ actionLeft P a) := (hA a).2.2
  let i : G ⋙ MonoidalLeftAction.actionLeft P a ≅ MonoidalLeftAction.actionLeft Q a ⋙ G :=
    NatIso.ofComponents (Functor.LeftLinear.μₗIso G a) (fun f ↦ Functor.LaxLeftLinear.μₗ_naturality_right G a f)
  let GG : (ObjectProperty.FullSubcategory (fun H : Q ⥤ P ↦ H.Linear k ∧ PreservesFiniteColimits H)) :=
    ⟨actionLeft Q a ⋙ G, ⟨Functor.linear_of_iso k i, preservesFiniteColimits_of_natIso i⟩⟩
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
open MonoidalRightAction
open MonoidalOpposite
variable (E : Type*) [Category* E] [MonoidalCategory E]
  [MonoidalRightAction E ((A × M) × N)] [MonoidalRightAction E Q]
  [MonoidalRightAction E P]
  [q.RightLinear E] [F.RightLinear E] [G.RightLinear E] [W.RightLinear E]
  (hA : ∀ a : E,
    ((F ⋙ actionRight P a).Linear k ∧ PreservesFiniteColimits (F ⋙ actionRight P a)) ∧
    ((G ⋙ actionRight P a).Linear k ∧ PreservesFiniteColimits (G ⋙ actionRight P a)))

include hA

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
  let := Functor.RightLinear.monoidalOppositeLeftLinear E q
  let := Functor.RightLinear.monoidalOppositeLeftLinear E F
  let := Functor.RightLinear.monoidalOppositeLeftLinear E G
  let := Functor.RightLinear.monoidalOppositeLeftLinear E W
  let : NatTrans.IsLeftLinear r.hom Eᴹᵒᵖ := ⟨by
    intro a z
    dsimp only [Functor.LaxLeftLinear.comp_μₗ,
      Functor.RightLinear.monoidalOppositeLeftLinear]
    erw [Category.assoc]
    exact hr z (unmop a)⟩
  let : NatTrans.IsLeftLinear l.hom Eᴹᵒᵖ := ⟨by
    intro a z
    dsimp only [Functor.LaxLeftLinear.comp_μₗ,
      Functor.RightLinear.monoidalOppositeLeftLinear]
    erw [Category.assoc]
    exact hl z (unmop a)⟩
  let := canonicalOuterIso_isLeftLinear q β r l h hF Eᴹᵒᵖ (fun a ↦ hA (unmop a))
  exact NatTrans.IsLeftLinear.μₗ_comp_app (canonicalOuterIso q β r l h hF).hom (mop a) x

end ExteriorRight

end OuterLift

end Triple

end CategoryTheory.RelativeBalancedTensor
