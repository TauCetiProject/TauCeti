/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Monoidal.Center.Action
public import TauCeti.CategoryTheory.Monoidal.Action.Product.Restrictions
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.Whiskering
public import TauCeti.CategoryTheory.Monoidal.Action.ModuleFunctor.Basic

/-!
# Native balance and exterior equations

The original single slide and native bimodule equivariance imply all three equations.
-/

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite
namespace CategoryTheory.Center.MoritaWitnessComposition.Internal

namespace Rex

variable {K : Type*} [Semiring K]
  {C D E : Type*} [Category C] [Category D] [Category E]
  [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
  {M N P : Type*} [Category M] [Category N] [Category P]
  [Preadditive M] [Preadditive N] [Preadditive P]
  [Linear K M] [Linear K N] [Linear K P]
  [MonoidalLeftAction (C × Dᴹᵒᵖ) M]
  [MonoidalLeftAction (D × Eᴹᵒᵖ) N]
  [MonoidalLeftAction (C × Eᴹᵒᵖ) P]
  {T : Type*} [Category T]

/-- The chosen scalar-linear bimodule functors that preserve finite colimits. -/
@[expose]
public def rexModuleFunctors (K B X Y : Type*) [Semiring K] [Category B]
    [MonoidalCategory B] [Category X] [Category Y]
    [Preadditive X] [Preadditive Y] [Linear K X] [Linear K Y]
    [MonoidalLeftAction B X] [MonoidalLeftAction B Y] :
    ObjectProperty (TauCeti.ModuleFunctor K B X Y) :=
  fun F => Limits.PreservesFiniteColimits F.toFunctor

/-- The chosen endofunctors of the left bimodule. -/
public abbrev SM := (rexModuleFunctors K (C × Dᴹᵒᵖ) M M).FullSubcategory
/-- The chosen endofunctors of the right bimodule. -/
public abbrev SN := (rexModuleFunctors K (D × Eᴹᵒᵖ) N N).FullSubcategory
/-- The chosen endofunctors of the representing product. -/
public abbrev SP := (rexModuleFunctors K (C × Eᴹᵒᵖ) P P).FullSubcategory

-- The direct native map construction retains independent functor-category universes.
/-- Apply the chosen left endofunctor before the original representing bifunctor. -/
@[expose]
public def leftGenerator (q : M × N ⥤ P) :
    SM (K := K) (C := C) (D := D) (M := M) ⥤ (M × N ⥤ P) where
  obj F := F.obj.toFunctor.prod (𝟭 N) ⋙ q
  map θ := Functor.whiskerRight (NatTrans.prod θ.hom.val (𝟙 (𝟭 N))) q
  map_id F := by
    ext x
    change q.map (𝟙 ((F.obj.toFunctor.obj x.1, x.2) : M × N)) = 𝟙 _
    exact q.map_id _
  map_comp {F G H} θ σ := by
    ext x
    change q.map (Prod.mkHom (θ.hom.val.app x.1 ≫ σ.hom.val.app x.1) (𝟙 x.2)) =
      q.map (Prod.mkHom (θ.hom.val.app x.1) (𝟙 x.2)) ≫ q.map (Prod.mkHom (σ.hom.val.app x.1) (𝟙
        x.2))
    rw [← q.map_comp]
    congr 1
    apply Prod.ext
    · rfl
    · exact (Category.id_comp _).symm

/-- Apply the chosen right endofunctor before the original representing bifunctor. -/
@[expose]
public def rightGenerator (q : M × N ⥤ P) :
    SN (K := K) (D := D) (E := E) (N := N) ⥤ (M × N ⥤ P) where
  obj F := (𝟭 M).prod F.obj.toFunctor ⋙ q
  map η := Functor.whiskerRight (NatTrans.prod (𝟙 (𝟭 M)) η.hom.val) q
  map_id F := by
    ext x
    change q.map (𝟙 ((x.1, F.obj.toFunctor.obj x.2) : M × N)) = 𝟙 _
    exact q.map_id _
  map_comp {F G H} η ζ := by
    ext x
    change q.map (Prod.mkHom (𝟙 x.1) (η.hom.val.app x.2 ≫ ζ.hom.val.app x.2)) =
      q.map (Prod.mkHom (𝟙 x.1) (η.hom.val.app x.2)) ≫ q.map (Prod.mkHom (𝟙 x.1) (ζ.hom.val.app
        x.2))
    rw [← q.map_comp]
    congr 1
    apply Prod.ext
    · exact (Category.id_comp _).symm
    · rfl

/-- Restrict chosen product endofunctors along the actual representing bifunctor. -/
@[expose]
public def nativeRestriction (q : M × N ⥤ P) :
    SP (K := K) (C := C) (E := E) (P := P) ⥤ (M × N ⥤ P) :=
  (rexModuleFunctors K (C × Eᴹᵒᵖ) P P).ι ⋙ TauCeti.ModuleFunctor.forget ⋙ (Functor.whiskeringLeft
    (M × N) P P).obj q

end Rex

namespace Balance

variable {K : Type*} [Semiring K]
  {C D E : Type*} [Category C] [Category D] [Category E]
  [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
  {M N P : Type*} [Category M] [Category N] [Category P]
  [Preadditive M] [Preadditive N] [Linear K M] [Linear K N]
  [MonoidalLeftAction (C × Dᴹᵒᵖ) M]
  [MonoidalLeftAction (D × Eᴹᵒᵖ) N]

section Left

variable (q : M × N ⥤ P)
  (b : ∀ (m : M) (d : D) (n : N),
    q.obj ((𝟙_ C, MonoidalOpposite.mop d) ⊙ₗ m, n) ≅
      q.obj (m, (d, 𝟙_ Eᴹᵒᵖ) ⊙ₗ n))
  {F G : TauCeti.ModuleFunctor K (C × Dᴹᵒᵖ) M M}
  (θ : F ⟶ G) (m : M) (d : D) (n : N)

-- The assumption below is only the original balance's naturality in m.
-- Equivariance of θ is obtained from the native ModuleFunctor morphism.
omit [Preadditive N] [Linear K N] in
private theorem left_balance
    (first_naturality :
      q.map (Prod.mkHom ((𝟙_ C, MonoidalOpposite.mop d) ⊴ₗ θ.val.app m) (𝟙 n)) ≫
          (b (G.toFunctor.obj m) d n).hom =
        (b (F.toFunctor.obj m) d n).hom ≫
          q.map (Prod.mkHom (θ.val.app m) (𝟙 ((d, 𝟙_ Eᴹᵒᵖ) ⊙ₗ n)))) :
    q.map (Prod.mkHom (Functor.OplaxLeftLinear.δₗ F.toFunctor
        (𝟙_ C, MonoidalOpposite.mop d) m) (𝟙 n)) ≫
      (b (F.toFunctor.obj m) d n).hom ≫
      q.map (Prod.mkHom (θ.val.app m) (𝟙 ((d, 𝟙_ Eᴹᵒᵖ) ⊙ₗ n))) =
    q.map (Prod.mkHom (θ.val.app ((𝟙_ C, MonoidalOpposite.mop d) ⊙ₗ m)) (𝟙 n)) ≫
      q.map (Prod.mkHom (Functor.OplaxLeftLinear.δₗ G.toFunctor
        (𝟙_ C, MonoidalOpposite.mop d) m) (𝟙 n)) ≫
      (b (G.toFunctor.obj m) d n).hom := by
  erw [← first_naturality, ← Category.assoc, ← (Prod.sectL M _ ⋙ q).map_comp, ← Category.assoc, ←
    (Prod.sectL M _ ⋙ q).map_comp]
  rw [← NatTrans.IsLeftLinear.app_comp_δₗ θ.val]

end Left

section Right

variable (q : M × N ⥤ P)
  (b : ∀ (m : M) (d : D) (n : N),
    q.obj ((𝟙_ C, MonoidalOpposite.mop d) ⊙ₗ m, n) ≅
      q.obj (m, (d, 𝟙_ Eᴹᵒᵖ) ⊙ₗ n))
  {F G : TauCeti.ModuleFunctor K (D × Eᴹᵒᵖ) N N}
  (η : F ⟶ G) (m : M) (d : D) (n : N)

omit [Preadditive M] [Linear K M] in
private theorem right_balance
    (last_naturality :
      q.map (Prod.mkHom (𝟙 ((𝟙_ C, MonoidalOpposite.mop d) ⊙ₗ m)) (η.val.app n)) ≫
          (b m d (G.toFunctor.obj n)).hom =
        (b m d (F.toFunctor.obj n)).hom ≫
          q.map (Prod.mkHom (𝟙 m) ((d, 𝟙_ Eᴹᵒᵖ) ⊴ₗ η.val.app n))) :
    (b m d (F.toFunctor.obj n)).hom ≫
      q.map (Prod.mkHom (𝟙 m) (Functor.LaxLeftLinear.μₗ F.toFunctor (d, 𝟙_ Eᴹᵒᵖ) n)) ≫
      q.map (Prod.mkHom (𝟙 m) (η.val.app ((d, 𝟙_ Eᴹᵒᵖ) ⊙ₗ n))) =
    q.map (Prod.mkHom (𝟙 ((𝟙_ C, MonoidalOpposite.mop d) ⊙ₗ m)) (η.val.app n)) ≫
      (b m d (G.toFunctor.obj n)).hom ≫
      q.map (Prod.mkHom (𝟙 m) (Functor.LaxLeftLinear.μₗ G.toFunctor (d, 𝟙_ Eᴹᵒᵖ) n)) := by
  erw [← (Prod.sectR _ N ⋙ q).map_comp, NatTrans.IsLeftLinear.μₗ_comp_app η.val, (Prod.sectR _ N ⋙
    q).map_comp,
    ← Category.assoc, ← last_naturality, Category.assoc]
  rfl

end Right

section Pasting

variable (q : M × N ⥤ P)
  (b : ∀ (m : M) (d : D) (n : N),
    q.obj ((𝟙_ C, MonoidalOpposite.mop d) ⊙ₗ m, n) ≅
      q.obj (m, (d, 𝟙_ Eᴹᵒᵖ) ⊙ₗ n))

/-- The original balance after the native left endofunctor lineator. -/
@[expose]
public def leftBalance (F : TauCeti.ModuleFunctor K (C × Dᴹᵒᵖ) M M)
    (m : M) (d : D) (n : N) :
    q.obj (F.toFunctor.obj ((𝟙_ C, MonoidalOpposite.mop d) ⊙ₗ m), n) ⟶
      q.obj (F.toFunctor.obj m, (d, 𝟙_ Eᴹᵒᵖ) ⊙ₗ n) :=
  q.map (Prod.mkHom (Functor.OplaxLeftLinear.δₗ F.toFunctor
    (𝟙_ C, MonoidalOpposite.mop d) m) (𝟙 n)) ≫
    (b (F.toFunctor.obj m) d n).hom

/-- The original balance before the native right endofunctor lineator. -/
@[expose]
public def rightBalance (F : TauCeti.ModuleFunctor K (D × Eᴹᵒᵖ) N N)
    (m : M) (d : D) (n : N) :
    q.obj ((𝟙_ C, MonoidalOpposite.mop d) ⊙ₗ m, F.toFunctor.obj n) ⟶
      q.obj (m, F.toFunctor.obj ((d, 𝟙_ Eᴹᵒᵖ) ⊙ₗ n)) :=
  (b m d (F.toFunctor.obj n)).hom ≫
    q.map (Prod.mkHom (𝟙 m) (Functor.LaxLeftLinear.μₗ F.toFunctor (d, 𝟙_ Eᴹᵒᵖ) n))

/-- The two native comparisons preserve the original balance via its single middle slide. -/
public theorem pasted_balance
    (first_naturality : ∀ {m m' : M} (f : m ⟶ m') (d : D) (n : N),
      q.map (Prod.mkHom ((𝟙_ C, MonoidalOpposite.mop d) ⊴ₗ f) (𝟙 n)) ≫ (b m' d n).hom =
        (b m d n).hom ≫ q.map (Prod.mkHom (f) (𝟙 ((d, 𝟙_ Eᴹᵒᵖ) ⊙ₗ n))))
    (last_naturality : ∀ (m : M) (d : D) {n n' : N} (f : n ⟶ n'),
      q.map (Prod.mkHom (𝟙 ((𝟙_ C, MonoidalOpposite.mop d) ⊙ₗ m)) (f)) ≫ (b m d n').hom =
        (b m d n).hom ≫ q.map (Prod.mkHom (𝟙 m) ((d, 𝟙_ Eᴹᵒᵖ) ⊴ₗ f)))
    {F G : TauCeti.ModuleFunctor K (C × Dᴹᵒᵖ) M M}
    {H I : TauCeti.ModuleFunctor K (D × Eᴹᵒᵖ) N N}
    (θ : F ⟶ G) (η : H ⟶ I)
    (slide : G.toFunctor.prod (𝟭 N) ⋙ q ≅ (𝟭 M).prod H.toFunctor ⋙ q)
    (slide_balance : ∀ (m : M) (d : D) (n : N),
      leftBalance q b G m d n ≫ slide.hom.app (m, (d, 𝟙_ Eᴹᵒᵖ) ⊙ₗ n) =
        slide.hom.app ((𝟙_ C, MonoidalOpposite.mop d) ⊙ₗ m, n) ≫
          rightBalance q b H m d n) (m : M) (d : D) (n : N) :
    leftBalance q b F m d n ≫
      q.map (Prod.mkHom (θ.val.app m) (𝟙 ((d, 𝟙_ Eᴹᵒᵖ) ⊙ₗ n))) ≫
      slide.hom.app (m, (d, 𝟙_ Eᴹᵒᵖ) ⊙ₗ n) ≫
      q.map (Prod.mkHom (𝟙 m) (η.val.app ((d, 𝟙_ Eᴹᵒᵖ) ⊙ₗ n))) =
    q.map (Prod.mkHom (θ.val.app ((𝟙_ C, MonoidalOpposite.mop d) ⊙ₗ m)) (𝟙 n)) ≫
      slide.hom.app ((𝟙_ C, MonoidalOpposite.mop d) ⊙ₗ m, n) ≫
      q.map (Prod.mkHom (𝟙 ((𝟙_ C, MonoidalOpposite.mop d) ⊙ₗ m)) (η.val.app n)) ≫
      rightBalance q b I m d n := by
  have hθ := left_balance q b θ m d n (first_naturality (θ.val.app m) d n)
  have hη := right_balance q b η m d n (last_naturality m d (η.val.app n))
  rw [← Category.assoc] at hθ hη
  change leftBalance q b F m d n ≫ _ = _ ≫ leftBalance q b G m d n at hθ
  change rightBalance q b H m d n ≫ _ = _ ≫ rightBalance q b I m d n at hη
  calc
    _ = (q.map (Prod.mkHom (θ.val.app ((𝟙_ C, MonoidalOpposite.mop d) ⊙ₗ m)) (𝟙 n)) ≫
        leftBalance q b G m d n) ≫
        slide.hom.app (m, (d, 𝟙_ Eᴹᵒᵖ) ⊙ₗ n) ≫
        q.map (Prod.mkHom (𝟙 m) (η.val.app ((d, 𝟙_ Eᴹᵒᵖ) ⊙ₗ n))) := by
      rw [← hθ]
      simp only [Category.assoc]
    _ = _ := by
      simp only [Category.assoc]
      rw [reassoc_of% (slide_balance m d n), hη]

end Pasting

section ExteriorLineators

variable [MonoidalLeftAction (C × Eᴹᵒᵖ) P]
  (q : M × N ⥤ P)

omit [Preadditive N] [Linear K N] [MonoidalLeftAction (D × Eᴹᵒᵖ) N] in
private theorem theta_left_lineator
    (c : C)
    (lineator : q ⋙ actionLeft P (c, 𝟙_ Eᴹᵒᵖ) ≅
      (actionLeft M (c, 𝟙_ Dᴹᵒᵖ)).prod (𝟭 N) ⋙ q)
    {F G : TauCeti.ModuleFunctor K (C × Dᴹᵒᵖ) M M}
    (θ : F ⟶ G) (m : M) (n : N) :
    (c, 𝟙_ Eᴹᵒᵖ) ⊴ₗ q.map (Prod.mkHom (θ.val.app m) (𝟙 n)) ≫
      lineator.hom.app (G.toFunctor.obj m, n) ≫
      q.map (Prod.mkHom (Functor.LaxLeftLinear.μₗ G.toFunctor (c, 𝟙_ Dᴹᵒᵖ) m) (𝟙 n)) =
    lineator.hom.app (F.toFunctor.obj m, n) ≫
      q.map (Prod.mkHom (Functor.LaxLeftLinear.μₗ F.toFunctor (c, 𝟙_ Dᴹᵒᵖ) m) (𝟙 n)) ≫
      q.map (Prod.mkHom (θ.val.app ((c, 𝟙_ Dᴹᵒᵖ) ⊙ₗ m)) (𝟙 n)) := by
  have h := lineator.hom.naturality
    (Prod.mkHom (θ.val.app m) (𝟙 n))
  change (c, 𝟙_ Eᴹᵒᵖ) ⊴ₗ q.map (Prod.mkHom (θ.val.app m) (𝟙 n)) ≫
      lineator.hom.app (G.toFunctor.obj m, n) =
    lineator.hom.app (F.toFunctor.obj m, n) ≫
      q.map (Prod.mkHom ((c, 𝟙_ Dᴹᵒᵖ) ⊴ₗ θ.val.app m) (𝟙 n)) at h
  dsimp only [Functor.comp_obj, Functor.prod_obj, Functor.id_obj, actionLeft, curriedAction] at h ⊢
  erw [← Category.assoc, h, Category.assoc, ← (Prod.sectL M _ ⋙ q).map_comp, ←
    NatTrans.IsLeftLinear.μₗ_comp_app θ.val,
    (Prod.sectL M _ ⋙ q).map_comp]
  rfl

omit [Preadditive M] [Linear K M] [MonoidalLeftAction (C × Dᴹᵒᵖ) M] in
private theorem eta_right_lineator
    (e : E)
    (lineator : q ⋙ actionLeft P (𝟙_ C, MonoidalOpposite.mop e) ≅
      (𝟭 M).prod (actionLeft N (𝟙_ D, MonoidalOpposite.mop e)) ⋙ q)
    {F G : TauCeti.ModuleFunctor K (D × Eᴹᵒᵖ) N N}
    (η : F ⟶ G) (m : M) (n : N) :
    (𝟙_ C, MonoidalOpposite.mop e) ⊴ₗ q.map (Prod.mkHom (𝟙 m) (η.val.app n)) ≫
      lineator.hom.app (m, G.toFunctor.obj n) ≫
      q.map (Prod.mkHom (𝟙 m) (Functor.LaxLeftLinear.μₗ G.toFunctor (𝟙_ D, MonoidalOpposite.mop e)
        n)) =
    lineator.hom.app (m, F.toFunctor.obj n) ≫
      q.map (Prod.mkHom (𝟙 m) (Functor.LaxLeftLinear.μₗ F.toFunctor (𝟙_ D, MonoidalOpposite.mop e)
        n)) ≫
      q.map (Prod.mkHom (𝟙 m) (η.val.app ((𝟙_ D, MonoidalOpposite.mop e) ⊙ₗ n))) := by
  have h := lineator.hom.naturality
    (Prod.mkHom (𝟙 m) (η.val.app n))
  change (𝟙_ C, MonoidalOpposite.mop e) ⊴ₗ q.map (Prod.mkHom (𝟙 m) (η.val.app n)) ≫
      lineator.hom.app (m, G.toFunctor.obj n) =
    lineator.hom.app (m, F.toFunctor.obj n) ≫
      q.map (Prod.mkHom (𝟙 m) ((𝟙_ D, MonoidalOpposite.mop e) ⊴ₗ η.val.app n)) at h
  dsimp only [Functor.comp_obj, Functor.prod_obj, Functor.id_obj, actionLeft, curriedAction] at h ⊢
  erw [← Category.assoc, h, Category.assoc, ← (Prod.sectR _ N ⋙ q).map_comp, ←
    NatTrans.IsLeftLinear.μₗ_comp_app η.val,
    (Prod.sectR _ N ⋙ q).map_comp]
  rfl

omit [Preadditive N] [Linear K N] in
private theorem theta_right_lineator
    (e : E)
    (lineator : q ⋙ actionLeft P (𝟙_ C, MonoidalOpposite.mop e) ≅
      (𝟭 M).prod (actionLeft N (𝟙_ D, MonoidalOpposite.mop e)) ⋙ q)
    {F G : TauCeti.ModuleFunctor K (C × Dᴹᵒᵖ) M M}
    (θ : F ⟶ G) (m : M) (n : N) :
    (𝟙_ C, MonoidalOpposite.mop e) ⊴ₗ q.map (Prod.mkHom (θ.val.app m) (𝟙 n)) ≫
      lineator.hom.app (G.toFunctor.obj m, n) =
    lineator.hom.app (F.toFunctor.obj m, n) ≫
      q.map (Prod.mkHom (θ.val.app m) (𝟙 ((𝟙_ D, MonoidalOpposite.mop e) ⊙ₗ n))) := by
  have h := lineator.hom.naturality
    (Prod.mkHom (θ.val.app m) (𝟙 n))
  dsimp only [Functor.comp_map, Functor.prod_map, Functor.id_map] at h
  rw [(actionLeft N (𝟙_ D, MonoidalOpposite.mop e)).map_id n] at h
  exact h

omit [Preadditive M] [Linear K M] in
private theorem eta_left_lineator
    (c : C)
    (lineator : q ⋙ actionLeft P (c, 𝟙_ Eᴹᵒᵖ) ≅
      (actionLeft M (c, 𝟙_ Dᴹᵒᵖ)).prod (𝟭 N) ⋙ q)
    {F G : TauCeti.ModuleFunctor K (D × Eᴹᵒᵖ) N N}
    (η : F ⟶ G) (m : M) (n : N) :
    (c, 𝟙_ Eᴹᵒᵖ) ⊴ₗ q.map (Prod.mkHom (𝟙 m) (η.val.app n)) ≫
      lineator.hom.app (m, G.toFunctor.obj n) =
    lineator.hom.app (m, F.toFunctor.obj n) ≫
      q.map (Prod.mkHom (𝟙 ((c, 𝟙_ Dᴹᵒᵖ) ⊙ₗ m)) (η.val.app n)) := by
  have h := lineator.hom.naturality
    (Prod.mkHom (𝟙 m) (η.val.app n))
  dsimp only [Functor.comp_map, Functor.prod_map, Functor.id_map] at h
  rw [(actionLeft M (c, 𝟙_ Dᴹᵒᵖ)).map_id m] at h
  exact h

/-- The original left exterior lineator composed with native bimodule equivariance. -/
@[expose]
public def firstExterior (c : C)
    (lineator : q ⋙ actionLeft P (c, 𝟙_ Eᴹᵒᵖ) ≅
      (actionLeft M (c, 𝟙_ Dᴹᵒᵖ)).prod (𝟭 N) ⋙ q)
    (F : TauCeti.ModuleFunctor K (C × Dᴹᵒᵖ) M M) (m : M) (n : N) :
    (c, 𝟙_ Eᴹᵒᵖ) ⊙ₗ q.obj (F.toFunctor.obj m, n) ⟶
      q.obj (F.toFunctor.obj ((c, 𝟙_ Dᴹᵒᵖ) ⊙ₗ m), n) :=
  lineator.hom.app (F.toFunctor.obj m, n) ≫
    q.map (Prod.mkHom (Functor.LaxLeftLinear.μₗ F.toFunctor (c, 𝟙_ Dᴹᵒᵖ) m) (𝟙 n))

/-- The original right exterior lineator composed with native bimodule equivariance. -/
@[expose]
public def lastExterior (e : E)
    (lineator : q ⋙ actionLeft P (𝟙_ C, mop e) ≅
      (𝟭 M).prod (actionLeft N (𝟙_ D, mop e)) ⋙ q)
    (H : TauCeti.ModuleFunctor K (D × Eᴹᵒᵖ) N N) (m : M) (n : N) :
    (𝟙_ C, mop e) ⊙ₗ q.obj (m, H.toFunctor.obj n) ⟶
      q.obj (m, H.toFunctor.obj ((𝟙_ D, mop e) ⊙ₗ n)) :=
  lineator.hom.app (m, H.toFunctor.obj n) ≫
    q.map (Prod.mkHom (𝟙 m) (Functor.LaxLeftLinear.μₗ H.toFunctor (𝟙_ D, mop e) n))

/-- The two native comparison components separated by one original middle slide. -/
@[expose]
public def comparisonWord
    {F G : TauCeti.ModuleFunctor K (C × Dᴹᵒᵖ) M M}
    {H I : TauCeti.ModuleFunctor K (D × Eᴹᵒᵖ) N N}
    (θ : F ⟶ G) (η : H ⟶ I)
    (slide : G.toFunctor.prod (𝟭 N) ⋙ q ≅ (𝟭 M).prod H.toFunctor ⋙ q)
    (m : M) (n : N) : q.obj (F.toFunctor.obj m, n) ⟶ q.obj (m, I.toFunctor.obj n) :=
  q.map (Prod.mkHom (θ.val.app m) (𝟙 n)) ≫ slide.hom.app (m, n) ≫
    q.map (Prod.mkHom (𝟙 m) (η.val.app n))

/-- The pasted native comparisons preserve the original left exterior lineator. -/
public theorem comparisonWord_left_lineator
    (c : C)
    (lineator : q ⋙ actionLeft P (c, 𝟙_ Eᴹᵒᵖ) ≅
      (actionLeft M (c, 𝟙_ Dᴹᵒᵖ)).prod (𝟭 N) ⋙ q)
    {F G : TauCeti.ModuleFunctor K (C × Dᴹᵒᵖ) M M}
    {H I : TauCeti.ModuleFunctor K (D × Eᴹᵒᵖ) N N}
    (θ : F ⟶ G) (η : H ⟶ I)
    (slide : G.toFunctor.prod (𝟭 N) ⋙ q ≅ (𝟭 M).prod H.toFunctor ⋙ q)
    (slide_lineator : ∀ (m : M) (n : N),
      (c, 𝟙_ Eᴹᵒᵖ) ⊴ₗ slide.hom.app (m, n) ≫
        lineator.hom.app (m, H.toFunctor.obj n) =
      firstExterior q c lineator G m n ≫ slide.hom.app ((c, 𝟙_ Dᴹᵒᵖ) ⊙ₗ m, n))
    (m : M) (n : N) :
    (c, 𝟙_ Eᴹᵒᵖ) ⊴ₗ comparisonWord q θ η slide m n ≫
      lineator.hom.app (m, I.toFunctor.obj n) =
    firstExterior q c lineator F m n ≫
      comparisonWord q θ η slide ((c, 𝟙_ Dᴹᵒᵖ) ⊙ₗ m) n := by
  have hθ := theta_left_lineator q c lineator θ m n
  have hη := eta_left_lineator q c lineator η m n
  have hs := slide_lineator m n
  dsimp only [firstExterior, comparisonWord] at hs ⊢
  have hs' := hs =≫ q.map (Prod.mkHom (𝟙 ((c, 𝟙_ Dᴹᵒᵖ) ⊙ₗ m)) (η.val.app n))
  have hθ' := hθ =≫ (slide.hom.app ((c, 𝟙_ Dᴹᵒᵖ) ⊙ₗ m, n) ≫
    q.map (Prod.mkHom (𝟙 ((c, 𝟙_ Dᴹᵒᵖ) ⊙ₗ m)) (η.val.app n)))
  dsimp only [Functor.comp_obj, Functor.prod_obj, Functor.id_obj, actionLeft, curriedAction,
    Prod.mkHom] at hη hs' hθ' ⊢
  simp only [actionHomRight_comp]
  simp only [Category.assoc] at hη hs' hθ' ⊢
  rw [hη, hs', hθ']

/-- The pasted native comparisons preserve the original right exterior lineator. -/
public theorem comparisonWord_right_lineator
    (e : E)
    (lineator : q ⋙ actionLeft P (𝟙_ C, mop e) ≅
      (𝟭 M).prod (actionLeft N (𝟙_ D, mop e)) ⋙ q)
    {F G : TauCeti.ModuleFunctor K (C × Dᴹᵒᵖ) M M}
    {H I : TauCeti.ModuleFunctor K (D × Eᴹᵒᵖ) N N}
    (θ : F ⟶ G) (η : H ⟶ I)
    (slide : G.toFunctor.prod (𝟭 N) ⋙ q ≅ (𝟭 M).prod H.toFunctor ⋙ q)
    (slide_lineator : ∀ (m : M) (n : N),
      (𝟙_ C, mop e) ⊴ₗ slide.hom.app (m, n) ≫ lastExterior q e lineator H m n =
      lineator.hom.app (G.toFunctor.obj m, n) ≫
        slide.hom.app (m, (𝟙_ D, mop e) ⊙ₗ n)) (m : M) (n : N) :
    (𝟙_ C, mop e) ⊴ₗ comparisonWord q θ η slide m n ≫
      lastExterior q e lineator I m n =
    lineator.hom.app (F.toFunctor.obj m, n) ≫
      comparisonWord q θ η slide m ((𝟙_ D, mop e) ⊙ₗ n) := by
  have hθ := theta_right_lineator q e lineator θ m n
  have hη := eta_right_lineator q e lineator η m n
  have hs := slide_lineator m n
  dsimp only [lastExterior, comparisonWord] at hs ⊢
  have hs' := hs =≫ q.map (Prod.mkHom (𝟙 m) (η.val.app ((𝟙_ D, mop e) ⊙ₗ n)))
  have hθ' := hθ =≫ (slide.hom.app (m, (𝟙_ D, mop e) ⊙ₗ n) ≫
    q.map (Prod.mkHom (𝟙 m) (η.val.app ((𝟙_ D, mop e) ⊙ₗ n))))
  dsimp only [Functor.comp_obj, Functor.prod_obj, Functor.id_obj, actionLeft, curriedAction,
    Prod.mkHom] at hη hs' hθ' ⊢
  simp only [actionHomRight_comp]
  simp only [Category.assoc] at hη hs' hθ' ⊢
  rw [hη, hs', hθ']

end ExteriorLineators

end Balance

end CategoryTheory.Center.MoritaWitnessComposition.Internal
