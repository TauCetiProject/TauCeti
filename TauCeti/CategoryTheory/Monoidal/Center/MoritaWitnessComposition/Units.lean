/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Monoidal.Center.MoritaWitnessComposition.Basic
import all TauCeti.CategoryTheory.Monoidal.Center.MoritaWitnessComposition.Basic
public import TauCeti.CategoryTheory.Monoidal.Center.MoritaWitnessComposition.Coherence
import all TauCeti.CategoryTheory.Monoidal.Center.MoritaWitnessComposition.Coherence

/-!
# Both relative-unit comparisons

The genuine unit equivalences and canonical native lineators determine both unit equations.
-/

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite
public section

namespace CategoryTheory.Center.MoritaWitnessComposition.UnitTransport

variable {M N P S : Type*} [Category M] [Category N] [Category P] [Category S]

/-- The original binary generator word, with exactly one balance. -/
@[expose]
def word (q : M × N ⥤ P) {F G : M ⥤ M} {H I : N ⥤ N}
    (θ : F ≅ G) (η : H ≅ I)
    (b : ∀ (m : M) (n : N), q.obj (G.obj m, n) ≅ q.obj (m, H.obj n))
    (m : M) (n : N) : q.obj (F.obj m, n) ⟶ q.obj (m, I.obj n) :=
  q.map (Prod.mkHom (θ.hom.app m) (𝟙 n)) ≫ (b m n).hom ≫
    q.map (Prod.mkHom (𝟙 m) (η.hom.app n))

theorem word_transport
    (q : M × N ⥤ P) (Q : M × N ⥤ S) (L : P ⥤ S) (a : q ⋙ L ≅ Q)
    {F G : M ⥤ M} {H I : N ⥤ N} (θ : F ≅ G) (η : H ≅ I)
    (b : ∀ (m : M) (n : N), q.obj (G.obj m, n) ≅ q.obj (m, H.obj n))
    (B : ∀ (m : M) (n : N), Q.obj (G.obj m, n) ≅ Q.obj (m, H.obj n))
    (original_balance : ∀ (m : M) (n : N),
      L.map (b m n).hom ≫ a.hom.app (m, H.obj n) =
        a.hom.app (G.obj m, n) ≫ (B m n).hom) (m : M) (n : N) :
    L.map (word q θ η b m n) ≫ a.hom.app (m, I.obj n) =
      a.hom.app (F.obj m, n) ≫ word Q θ η B m n := by
  have hθ := a.hom.naturality (Prod.mkHom (θ.hom.app m) (𝟙 n))
  have hη := a.hom.naturality (Prod.mkHom (𝟙 m) (η.hom.app n))
  dsimp only [Functor.comp_map] at hθ hη
  have hB := original_balance m n =≫ Q.map (Prod.mkHom (𝟙 m) (η.hom.app n))
  have hθ' := hθ =≫ ((B m n).hom ≫ Q.map (Prod.mkHom (𝟙 m) (η.hom.app n)))
  dsimp only [word]
  rw [Functor.map_comp, Functor.map_comp]
  repeat' rw [Category.assoc] at hB hθ' ⊢
  rw [hη, hB, hθ']

end CategoryTheory.Center.MoritaWitnessComposition.UnitTransport

section NativeUnits

variable {K C D M : Type*} [Semiring K] [Category C] [Category D]
  [MonoidalCategory C] [MonoidalCategory D] [Category M] [Preadditive M] [Linear K M]
  [MonoidalLeftAction (C × Dᴹᵒᵖ) M]

namespace CategoryTheory.Center.MoritaWitnessComposition.UnitActions

/-- The native left centre endofunctor retaining the full bimodule action. -/
@[expose]
def leftModule (z : Center C)
    [(actionLeft M (z.1, 𝟙_ Dᴹᵒᵖ)).Additive] [(actionLeft M (z.1, 𝟙_ Dᴹᵒᵖ)).Linear K]
    (lineators : (actionLeft M (z.1, 𝟙_ Dᴹᵒᵖ)).LeftLinear (C × Dᴹᵒᵖ)) :
    TauCeti.ModuleFunctor K (C × Dᴹᵒᵖ) M M where
  toFunctor := actionLeft M (z.1, 𝟙_ Dᴹᵒᵖ)
  isAdditive := inferInstance
  isLinear := inferInstance
  leftLinear := lineators

/-- The native right centre endofunctor retaining the full bimodule action. -/
@[expose]
def rightModule (w : Center D)
    [(actionLeft M (𝟙_ C, mop w.1)).Additive] [(actionLeft M (𝟙_ C, mop w.1)).Linear K]
    (lineators : (actionLeft M (𝟙_ C, mop w.1)).LeftLinear (C × Dᴹᵒᵖ)) :
    TauCeti.ModuleFunctor K (C × Dᴹᵒᵖ) M M where
  toFunctor := actionLeft M (𝟙_ C, mop w.1)
  isAdditive := inferInstance
  isLinear := inferInstance
  leftLinear := lineators

end CategoryTheory.Center.MoritaWitnessComposition.UnitActions

open CategoryTheory.Center.MoritaWitnessComposition.UnitActions

namespace CategoryTheory.Center.MoritaWitnessComposition.UnitGenerators

/-- The canonical left relative-unit generator bifunctor. -/
@[expose]
def leftUnit : C × M ⥤ M :=
  (CategoryTheory.Prod.snd C M).prod'
    (CategoryTheory.Prod.fst C M ⋙ Prod.sectL C (𝟙_ Dᴹᵒᵖ) ⋙ curriedAction (C × Dᴹᵒᵖ) M) ⋙
      evaluationUncurried M M

/-- The canonical right relative-unit generator bifunctor. -/
@[expose]
def rightUnit : M × D ⥤ M :=
  (CategoryTheory.Prod.fst M D).prod'
    (CategoryTheory.Prod.snd M D ⋙ mopFunctor D ⋙ Prod.sectR (𝟙_ C) Dᴹᵒᵖ ⋙
      curriedAction (C × Dᴹᵒᵖ) M) ⋙ evaluationUncurried M M

section GeneratorMaps

omit [Preadditive M] [Linear K M]

theorem leftUnit_map_first {c c' : C} (f : c ⟶ c') (m : M) :
    (leftUnit (D := D)).map (Prod.mkHom f (𝟙 m)) =
      (Prod.mkHom f (𝟙 (𝟙_ Dᴹᵒᵖ))) ⊵ₗ m := by
  change (c, 𝟙_ Dᴹᵒᵖ) ⊴ₗ (𝟙 m) ≫
    (Prod.mkHom f (𝟙 (𝟙_ Dᴹᵒᵖ))) ⊵ₗ m = _
  rw [actionHomRight_id, Category.id_comp]

theorem leftUnit_map_second (c : C) {m m' : M} (f : m ⟶ m') :
    (leftUnit (D := D)).map (Prod.mkHom (𝟙 c) f) = (c, 𝟙_ Dᴹᵒᵖ) ⊴ₗ f := by
  change (c, 𝟙_ Dᴹᵒᵖ) ⊴ₗ f ≫ (𝟙 (c, 𝟙_ Dᴹᵒᵖ)) ⊵ₗ m' = _
  rw [id_actionHomLeft, Category.comp_id]

theorem rightUnit_map_first {m m' : M} (f : m ⟶ m') (d : D) :
    (rightUnit (C := C)).map (Prod.mkHom f (𝟙 d)) = (𝟙_ C, mop d) ⊴ₗ f := by
  change (𝟙_ C, mop d) ⊴ₗ f ≫ (𝟙 (𝟙_ C, mop d)) ⊵ₗ m' = _
  rw [id_actionHomLeft, Category.comp_id]

theorem rightUnit_map_second (m : M) {d d' : D} (f : d ⟶ d') :
    (rightUnit (C := C)).map (Prod.mkHom (𝟙 m) f) =
      (Prod.mkHom (𝟙 (𝟙_ C)) f.mop) ⊵ₗ m := by
  change (𝟙_ C, mop d) ⊴ₗ (𝟙 m) ≫
    (Prod.mkHom (𝟙 (𝟙_ C)) f.mop) ⊵ₗ m = _
  rw [actionHomRight_id, Category.id_comp]

end GeneratorMaps

theorem left_canonical_word (z : Center C)
    [(actionLeft M (z.1, 𝟙_ Dᴹᵒᵖ)).Additive] [(actionLeft M (z.1, 𝟙_ Dᴹᵒᵖ)).Linear K]
    (lineators : (actionLeft M (z.1, 𝟙_ Dᴹᵒᵖ)).LeftLinear (C × Dᴹᵒᵖ))
    (original_lineator : ∀ (c : C) (m : M),
      Functor.OplaxLeftLinear.δₗ (leftModule (K := K) z lineators).toFunctor (c, 𝟙_ Dᴹᵒᵖ) m =
        (productRestrictedCActionTensor C Dᴹᵒᵖ M z.1 c).inv.app m ≫
          (Prod.mkHom (z.2.β c).hom (𝟙 (𝟙_ Dᴹᵒᵖ))) ⊵ₗ m ≫
          (productRestrictedCActionTensor C Dᴹᵒᵖ M c z.1).hom.app m)
    {G : TauCeti.ModuleFunctor K (C × Dᴹᵒᵖ) M M}
    (η : leftModule (K := K) z lineators ≅ G) (c : C) (m : M) :
    (productRestrictedCActionTensor C Dᴹᵒᵖ M z.1 c).inv.app m ≫
      (leftUnit (D := D)).map (Prod.mkHom (z.2.β c).hom (𝟙 m)) ≫
      (productRestrictedCActionTensor C Dᴹᵒᵖ M c z.1).hom.app m ≫
      (leftUnit (D := D)).map (Prod.mkHom (𝟙 c) (η.hom.val.app m)) ≫
      Functor.LaxLeftLinear.μₗ G.toFunctor (c, 𝟙_ Dᴹᵒᵖ) m =
      η.hom.val.app ((leftUnit (D := D)).obj (c, m)) := by
  rw [leftUnit_map_first, leftUnit_map_second]
  have h := Functor.OplaxLeftLinear.δₗ (leftModule (K := K) z lineators).toFunctor
      (c, 𝟙_ Dᴹᵒᵖ) m ≫=
    NatTrans.IsLeftLinear.μₗ_comp_app η.hom.val (c, 𝟙_ Dᴹᵒᵖ) m
  simp only [← Category.assoc, Functor.LeftLinear.δₗ_comp_μₗ, Category.id_comp] at h
  rw [original_lineator] at h
  repeat' erw [Category.assoc] at h
  exact h.symm

theorem right_canonical_word (w : Center D)
    [(actionLeft M (𝟙_ C, mop w.1)).Additive] [(actionLeft M (𝟙_ C, mop w.1)).Linear K]
    (lineators : (actionLeft M (𝟙_ C, mop w.1)).LeftLinear (C × Dᴹᵒᵖ))
    (original_lineator : ∀ (d : D) (m : M),
      Functor.LaxLeftLinear.μₗ (rightModule (K := K) w lineators).toFunctor (𝟙_ C, mop d) m =
        (productRestrictedDActionTensor C D M w.1 d).inv.app m ≫
          (Prod.mkHom (𝟙 (𝟙_ C)) (w.2.β d).hom.mop) ⊵ₗ m ≫
          (productRestrictedDActionTensor C D M d w.1).hom.app m)
    {F : TauCeti.ModuleFunctor K (C × Dᴹᵒᵖ) M M}
    (θ : F ≅ rightModule (K := K) w lineators) (m : M) (d : D) :
    Functor.OplaxLeftLinear.δₗ F.toFunctor (𝟙_ C, mop d) m ≫
      (rightUnit (C := C)).map (Prod.mkHom (θ.hom.val.app m) (𝟙 d)) ≫
      (productRestrictedDActionTensor C D M w.1 d).inv.app m ≫
      (rightUnit (C := C)).map (Prod.mkHom (𝟙 m) (w.2.β d).hom) ≫
      (productRestrictedDActionTensor C D M d w.1).hom.app m =
      θ.hom.val.app ((rightUnit (C := C)).obj (m, d)) := by
  rw [rightUnit_map_first, rightUnit_map_second]
  have h := Functor.OplaxLeftLinear.δₗ F.toFunctor (𝟙_ C, mop d) m ≫=
    NatTrans.IsLeftLinear.μₗ_comp_app θ.hom.val (𝟙_ C, mop d) m
  simp only [← Category.assoc, Functor.LeftLinear.δₗ_comp_μₗ, Category.id_comp] at h
  rw [original_lineator] at h
  repeat' erw [Category.assoc] at h
  exact h.symm

end CategoryTheory.Center.MoritaWitnessComposition.UnitGenerators

namespace CategoryTheory.Center.MoritaWitnessComposition.UnitEndpoints

variable {C D : Type*} [Category C] [Category D]

theorem cancel_original_endpoints (Q : C ⥤ D)
    {f f' g g' : C} (l : f ≅ f') (r : g ≅ g') (crossing : f' ⟶ g')
    {s t : D} (α : s ⟶ Q.obj f') (b : Q.obj g' ⟶ t) :
    α ≫ Q.map l.inv ≫ Q.map (l.hom ≫ crossing ≫ r.inv) ≫ Q.map r.hom ≫ b =
      α ≫ Q.map crossing ≫ b := by
  simp only [Functor.map_comp, Category.assoc]
  rw [← Q.map_comp_assoc, l.inv_hom_id, Q.map_id, Category.id_comp]
  rw [← Q.map_comp_assoc r.inv r.hom b, r.inv_hom_id, Q.map_id, Category.id_comp]

end CategoryTheory.Center.MoritaWitnessComposition.UnitEndpoints

open CategoryTheory.Center.MoritaWitnessComposition.UnitActions
open CategoryTheory.Center.MoritaWitnessComposition.UnitGenerators
open CategoryTheory.Center.MoritaWitnessComposition.UnitEndpoints

namespace CategoryTheory.Center.MoritaWitnessComposition.CanonicalUnits

/-- The actual half-braiding between the regular tensor endofunctors. -/
@[expose]
def betaComparison {A : Type*} [Category A] [MonoidalCategory A] (z : Center A) :
    tensorLeft z.1 ≅ tensorRight z.1 :=
  NatIso.ofComponents (fun c => z.2.β c) (fun f => z.2.naturality f)

/-- Identify a regular comparison with the actual half-braiding. -/
@[expose]
def regularComparison {A : Type*} [Category A] [MonoidalCategory A]
    (z : Center A) {F G : A ⥤ A} (l : F ≅ tensorLeft z.1) (r : G ≅ tensorRight z.1) :
    F ≅ G := l ≪≫ (betaComparison z ≪≫ r.symm)

theorem left_original_endpoint_word (z : Center C)
    [(actionLeft M (z.1, 𝟙_ Dᴹᵒᵖ)).Additive] [(actionLeft M (z.1, 𝟙_ Dᴹᵒᵖ)).Linear K]
    (lineators : (actionLeft M (z.1, 𝟙_ Dᴹᵒᵖ)).LeftLinear (C × Dᴹᵒᵖ))
    (original_lineator : ∀ (c : C) (m : M),
      Functor.OplaxLeftLinear.δₗ (leftModule (K := K) z lineators).toFunctor (c, 𝟙_ Dᴹᵒᵖ) m =
        (productRestrictedCActionTensor C Dᴹᵒᵖ M z.1 c).inv.app m ≫
          (Prod.mkHom (z.2.β c).hom (𝟙 (𝟙_ Dᴹᵒᵖ))) ⊵ₗ m ≫
          (productRestrictedCActionTensor C Dᴹᵒᵖ M c z.1).hom.app m)
    {G : TauCeti.ModuleFunctor K (C × Dᴹᵒᵖ) M M}
    (η : leftModule (K := K) z lineators ≅ G)
    {F₀ G₀ : C ⥤ C} (l : F₀ ≅ tensorLeft z.1) (r : G₀ ≅ tensorRight z.1)
    (θ : F₀ ≅ G₀) (original_regular : θ = regularComparison z l r) (c : C) (m : M) :
    (productRestrictedCActionTensor C Dᴹᵒᵖ M z.1 c).inv.app m ≫
      (leftUnit (D := D)).map (Prod.mkHom (l.inv.app c) (𝟙 m)) ≫
      (leftUnit (D := D)).map (Prod.mkHom (θ.hom.app c) (𝟙 m)) ≫
      (leftUnit (D := D)).map (Prod.mkHom (r.hom.app c) (𝟙 m)) ≫
      (productRestrictedCActionTensor C Dᴹᵒᵖ M c z.1).hom.app m ≫
      (leftUnit (D := D)).map (Prod.mkHom (𝟙 c) (η.hom.val.app m)) ≫
      Functor.LaxLeftLinear.μₗ G.toFunctor (c, 𝟙_ Dᴹᵒᵖ) m =
      η.hom.val.app ((leftUnit (D := D)).obj (c, m)) := by
  rw [original_regular]
  have h := cancel_original_endpoints (Prod.sectL C m ⋙ leftUnit (D := D))
    (l.app c) (r.app c) (z.2.β c).hom
    ((productRestrictedCActionTensor C Dᴹᵒᵖ M z.1 c).inv.app m)
    ((productRestrictedCActionTensor C Dᴹᵒᵖ M c z.1).hom.app m ≫
      (leftUnit (D := D)).map (Prod.mkHom (𝟙 c) (η.hom.val.app m)) ≫
      Functor.LaxLeftLinear.μₗ G.toFunctor (c, 𝟙_ Dᴹᵒᵖ) m)
  exact h.trans (left_canonical_word z lineators original_lineator η c m)

theorem right_original_endpoint_word (w : Center D)
    [(actionLeft M (𝟙_ C, mop w.1)).Additive] [(actionLeft M (𝟙_ C, mop w.1)).Linear K]
    (lineators : (actionLeft M (𝟙_ C, mop w.1)).LeftLinear (C × Dᴹᵒᵖ))
    (original_lineator : ∀ (d : D) (m : M),
      Functor.LaxLeftLinear.μₗ (rightModule (K := K) w lineators).toFunctor (𝟙_ C, mop d) m =
        (productRestrictedDActionTensor C D M w.1 d).inv.app m ≫
          (Prod.mkHom (𝟙 (𝟙_ C)) (w.2.β d).hom.mop) ⊵ₗ m ≫
          (productRestrictedDActionTensor C D M d w.1).hom.app m)
    {F : TauCeti.ModuleFunctor K (C × Dᴹᵒᵖ) M M}
    (θ : F ≅ rightModule (K := K) w lineators)
    {F₀ G₀ : D ⥤ D} (l : F₀ ≅ tensorLeft w.1) (r : G₀ ≅ tensorRight w.1)
    (η : F₀ ≅ G₀) (original_regular : η = regularComparison w l r) (m : M) (d : D) :
    Functor.OplaxLeftLinear.δₗ F.toFunctor (𝟙_ C, mop d) m ≫
      (rightUnit (C := C)).map (Prod.mkHom (θ.hom.val.app m) (𝟙 d)) ≫
      (productRestrictedDActionTensor C D M w.1 d).inv.app m ≫
      (rightUnit (C := C)).map (Prod.mkHom (𝟙 m) (l.inv.app d)) ≫
      (rightUnit (C := C)).map (Prod.mkHom (𝟙 m) (η.hom.app d)) ≫
      (rightUnit (C := C)).map (Prod.mkHom (𝟙 m) (r.hom.app d)) ≫
      (productRestrictedDActionTensor C D M d w.1).hom.app m =
      θ.hom.val.app ((rightUnit (C := C)).obj (m, d)) := by
  rw [original_regular]
  have h := cancel_original_endpoints (Prod.sectR m D ⋙ rightUnit (C := C))
    (l.app d) (r.app d) (w.2.β d).hom
    (Functor.OplaxLeftLinear.δₗ F.toFunctor (𝟙_ C, mop d) m ≫
      (rightUnit (C := C)).map (Prod.mkHom (θ.hom.val.app m) (𝟙 d)) ≫
      (productRestrictedDActionTensor C D M w.1 d).inv.app m)
    ((productRestrictedDActionTensor C D M d w.1).hom.app m)
  conv at h => lhs; erw [Category.assoc, Category.assoc]
  conv at h => rhs; erw [Category.assoc, Category.assoc]
  exact h.trans (right_canonical_word w lineators original_lineator θ m d)

end CategoryTheory.Center.MoritaWitnessComposition.CanonicalUnits

open CategoryTheory.Center.MoritaWitnessComposition.UnitActions
open CategoryTheory.Center.MoritaWitnessComposition.UnitGenerators
open CategoryTheory.Center.MoritaWitnessComposition.CanonicalUnits
open CategoryTheory.Center.MoritaWitnessComposition.UnitTransport

namespace CategoryTheory.Center.MoritaWitnessComposition.UnitData

/-- The original left-unit balance and exteriors, with the canonical native lineator. -/
structure LeftData (z : Center C)
    [(actionLeft M (z.1, 𝟙_ Dᴹᵒᵖ)).Additive] [(actionLeft M (z.1, 𝟙_ Dᴹᵒᵖ)).Linear K]
    (FS G : TauCeti.ModuleFunctor K (C × Dᴹᵒᵖ) M M)
    {F₀ G₀ : C ⥤ C} (θ : F₀ ≅ G₀) where
  /-- The canonical full native bimodule lineators. -/
  lineators : (actionLeft M (z.1, 𝟙_ Dᴹᵒᵖ)).LeftLinear (C × Dᴹᵒᵖ)
  canonical_left : FS = leftModule (K := K) z lineators
  original_lineator : ∀ (c : C) (m : M),
    Functor.OplaxLeftLinear.δₗ (leftModule (K := K) z lineators).toFunctor (c, 𝟙_ Dᴹᵒᵖ) m =
      (productRestrictedCActionTensor C Dᴹᵒᵖ M z.1 c).inv.app m ≫
        (Prod.mkHom (z.2.β c).hom (𝟙 (𝟙_ Dᴹᵒᵖ))) ⊵ₗ m ≫
        (productRestrictedCActionTensor C Dᴹᵒᵖ M c z.1).hom.app m
  /-- Identify the regular left tensor endpoint. -/
  l : F₀ ≅ tensorLeft z.1
  /-- Identify the regular right tensor endpoint. -/
  r : G₀ ≅ tensorRight z.1
  original_regular : θ = regularComparison z l r
  /-- The original left exterior lineator. -/
  qL : leftUnit (D := D) ⋙ FS.toFunctor ≅ F₀.prod (𝟭 M) ⋙ leftUnit (D := D)
  /-- The original right exterior lineator. -/
  qR : leftUnit (D := D) ⋙ G.toFunctor ≅ (𝟭 C).prod G.toFunctor ⋙ leftUnit (D := D)
  /-- The original middle balance with the stated factor order. -/
  b : ∀ (c : C) (m : M),
    (leftUnit (D := D)).obj (G₀.obj c, m) ≅ (leftUnit (D := D)).obj (c, FS.toFunctor.obj m)
  original_left : ∀ (c : C) (m : M), HEq (qL.hom.app (c, m))
    ((productRestrictedCActionTensor C Dᴹᵒᵖ M z.1 c).inv.app m ≫
      (leftUnit (D := D)).map (Prod.mkHom (l.inv.app c) (𝟙 m)))
  original_right : ∀ (c : C) (m : M), (qR.app (c, m)).inv =
    Functor.LaxLeftLinear.μₗ G.toFunctor (c, 𝟙_ Dᴹᵒᵖ) m
  original_balance : ∀ (c : C) (m : M), HEq (b c m).hom
    ((leftUnit (D := D)).map (Prod.mkHom (r.hom.app c) (𝟙 m)) ≫
      (productRestrictedCActionTensor C Dᴹᵒᵖ M c z.1).hom.app m)

theorem LeftData.generator {z : Center C}
    [(actionLeft M (z.1, 𝟙_ Dᴹᵒᵖ)).Additive] [(actionLeft M (z.1, 𝟙_ Dᴹᵒᵖ)).Linear K]
    {FS G : TauCeti.ModuleFunctor K (C × Dᴹᵒᵖ) M M}
    (η : FS ≅ G) {F₀ G₀ : C ⥤ C} {θ : F₀ ≅ G₀} (u : LeftData z FS G θ)
    (c : C) (m : M) :
    η.hom.val.app ((leftUnit (D := D)).obj (c, m)) ≫ u.qR.hom.app (c, m) =
      u.qL.hom.app (c, m) ≫ word (leftUnit (D := D)) θ
        (TauCeti.ModuleFunctor.forget.mapIso η) u.b c m := by
  rcases u with ⟨lineators, canonical_left, original_lineator, l, r,
    original_regular, qL, qR, b, original_left, original_right, original_balance⟩
  subst FS
  apply (qR.app (c, m)).eq_comp_inv.mp
  symm
  erw [Category.assoc]
  dsimp only [word]
  erw [eq_of_heq (original_left c m), eq_of_heq (original_balance c m), original_right c m]
  have h := left_original_endpoint_word z lineators original_lineator η l r θ original_regular c m
  repeat' erw [Category.assoc] at h
  repeat' erw [Category.assoc]
  exact h

/-- The original right-unit balance and exteriors, with the canonical native lineator. -/
structure RightData (w : Center D)
    [(actionLeft M (𝟙_ C, mop w.1)).Additive] [(actionLeft M (𝟙_ C, mop w.1)).Linear K]
    (F GS : TauCeti.ModuleFunctor K (C × Dᴹᵒᵖ) M M)
    {F₀ G₀ : D ⥤ D} (η : F₀ ≅ G₀) where
  /-- The canonical full native bimodule lineators. -/
  lineators : (actionLeft M (𝟙_ C, mop w.1)).LeftLinear (C × Dᴹᵒᵖ)
  canonical_right : GS = rightModule (K := K) w lineators
  original_lineator : ∀ (d : D) (m : M),
    Functor.LaxLeftLinear.μₗ (rightModule (K := K) w lineators).toFunctor (𝟙_ C, mop d) m =
      (productRestrictedDActionTensor C D M w.1 d).inv.app m ≫
        (Prod.mkHom (𝟙 (𝟙_ C)) (w.2.β d).hom.mop) ⊵ₗ m ≫
        (productRestrictedDActionTensor C D M d w.1).hom.app m
  /-- Identify the regular left tensor endpoint. -/
  l : F₀ ≅ tensorLeft w.1
  /-- Identify the regular right tensor endpoint. -/
  r : G₀ ≅ tensorRight w.1
  original_regular : η = regularComparison w l r
  /-- The original left exterior lineator. -/
  qL : rightUnit (C := C) ⋙ F.toFunctor ≅ F.toFunctor.prod (𝟭 D) ⋙ rightUnit (C := C)
  /-- The original right exterior lineator. -/
  qR : rightUnit (C := C) ⋙ GS.toFunctor ≅ (𝟭 M).prod G₀ ⋙ rightUnit (C := C)
  /-- The original middle balance with the stated factor order. -/
  b : ∀ (m : M) (d : D),
    (rightUnit (C := C)).obj (GS.toFunctor.obj m, d) ≅ (rightUnit (C := C)).obj (m, F₀.obj d)
  original_left : ∀ (m : M) (d : D), qL.hom.app (m, d) =
    Functor.OplaxLeftLinear.δₗ F.toFunctor (𝟙_ C, mop d) m
  original_right : ∀ (m : M) (d : D), HEq (qR.app (m, d)).inv
    ((rightUnit (C := C)).map (Prod.mkHom (𝟙 m) (r.hom.app d)) ≫
      (productRestrictedDActionTensor C D M d w.1).hom.app m)
  original_balance : ∀ (m : M) (d : D), HEq (b m d).hom
    ((productRestrictedDActionTensor C D M w.1 d).inv.app m ≫
      (rightUnit (C := C)).map (Prod.mkHom (𝟙 m) (l.inv.app d)))

theorem RightData.generator {w : Center D}
    [(actionLeft M (𝟙_ C, mop w.1)).Additive] [(actionLeft M (𝟙_ C, mop w.1)).Linear K]
    {F GS : TauCeti.ModuleFunctor K (C × Dᴹᵒᵖ) M M}
    (θ : F ≅ GS) {F₀ G₀ : D ⥤ D} {η : F₀ ≅ G₀} (u : RightData w F GS η)
    (m : M) (d : D) :
    θ.hom.val.app ((rightUnit (C := C)).obj (m, d)) ≫ u.qR.hom.app (m, d) =
      u.qL.hom.app (m, d) ≫ word (rightUnit (C := C))
        (TauCeti.ModuleFunctor.forget.mapIso θ) η u.b m d := by
  rcases u with ⟨lineators, canonical_right, original_lineator, l, r,
    original_regular, qL, qR, b, original_left, original_right, original_balance⟩
  subst GS
  apply (qR.app (m, d)).eq_comp_inv.mp
  symm
  erw [Category.assoc]
  dsimp only [word]
  erw [original_left m d, eq_of_heq (original_balance m d), eq_of_heq (original_right m d)]
  have h := right_original_endpoint_word w lineators original_lineator θ l r η original_regular m d
  repeat' erw [Category.assoc] at h
  repeat' erw [Category.assoc]
  exact h

end CategoryTheory.Center.MoritaWitnessComposition.UnitData

end NativeUnits

open CategoryTheory.Center.MoritaWitnessComposition.Internal
open CategoryTheory.Center.MoritaWitnessComposition
open CategoryTheory.Center.MoritaWitnessComposition.UnitTransport

namespace CategoryTheory.Center.MoritaWitnessComposition.BinaryTransport

variable {K : Type*} [Semiring K]
  {C D E : Type*} [Category C] [Category D] [Category E]
  [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
  {M N P S : Type*} [Category M] [Category N] [Category P] [Category S]
  [Preadditive M] [Preadditive N] [Preadditive P] [Preadditive S]
  [Linear K M] [Linear K N] [Linear K P] [Linear K S]
  [MonoidalLeftAction (C × Dᴹᵒᵖ) M]
  [MonoidalLeftAction (D × Eᴹᵒᵖ) N]
  [MonoidalLeftAction (C × Eᴹᵒᵖ) P]
  [MonoidalLeftAction (C × Eᴹᵒᵖ) S]
  {T : Type*} [Category T]

variable
  {A : CentreActions (K := K) (C := C) (D := D) (M := M)}
  {B : CentreActions (K := K) (C := D) (D := E) (M := N)}
  {H : CentreActions (K := K) (C := C) (D := E) (M := P)}

theorem actual_binary_equivalence
    (d : GivenProduct (T := T) A B H)
    (z : Center C) (w : Center D) (v : Center E)
    (θ : (A.left.obj z).obj ≅ (A.right.obj w).obj)
    (η : (B.left.obj w).obj ≅ (B.right.obj v).obj)
    (L : TauCeti.ModuleFunctor K (C × Eᴹᵒᵖ) P S)
    (relativeEquivalence : P ≌ S) (underlying_equivalence : relativeEquivalence.functor =
      L.toFunctor)
    (FS GS : TauCeti.ModuleFunctor K (C × Eᴹᵒᵖ) S S) (ΘS : FS ≅ GS)
    [Limits.PreservesFiniteColimits FS.toFunctor] [Limits.PreservesFiniteColimits GS.toFunctor]
    (Q : M × N ⥤ S) (a : d.q ⋙ L.toFunctor ≅ Q)
    (eL : TauCeti.ModuleFunctor.comp (H.left.obj z).obj L ≅ TauCeti.ModuleFunctor.comp L FS)
    (eR : TauCeti.ModuleFunctor.comp (H.right.obj v).obj L ≅ TauCeti.ModuleFunctor.comp L GS)
    (qSL : Q ⋙ FS.toFunctor ≅ (A.left.obj z).obj.toFunctor.prod (𝟭 N) ⋙ Q)
    (qSR : Q ⋙ GS.toFunctor ≅ (𝟭 M).prod (B.right.obj v).obj.toFunctor ⋙ Q)
    (bQ : ∀ (m : M) (n : N),
      Q.obj ((A.right.obj w).obj.toFunctor.obj m, n) ≅
        Q.obj (m, (B.left.obj w).obj.toFunctor.obj n))
    (target_generator : ∀ (m : M) (n : N),
      ΘS.hom.val.app (Q.obj (m, n)) ≫ qSR.hom.app (m, n) =
        qSL.hom.app (m, n) ≫ word Q (TauCeti.ModuleFunctor.forget.mapIso θ)
          (TauCeti.ModuleFunctor.forget.mapIso η) bQ m n)
    (original_left : ∀ (m : M) (n : N),
      L.toFunctor.map ((d.nativeLeftIso z).hom.app (m, n)) ≫
        a.hom.app ((A.left.obj z).obj.toFunctor.obj m, n) =
      eL.hom.val.app (d.q.obj (m, n)) ≫ FS.toFunctor.map (a.hom.app (m, n)) ≫
        qSL.hom.app (m, n))
    (original_right : ∀ (m : M) (n : N),
      L.toFunctor.map ((d.nativeRightIso v).hom.app (m, n)) ≫
        a.hom.app (m, (B.right.obj v).obj.toFunctor.obj n) =
      eR.hom.val.app (d.q.obj (m, n)) ≫ GS.toFunctor.map (a.hom.app (m, n)) ≫
        qSR.hom.app (m, n))
    (original_balance : ∀ (m : M) (n : N),
      L.toFunctor.map ((d.nativeSlide w).hom.app (m, n)) ≫
        a.hom.app (m, (B.left.obj w).obj.toFunctor.obj n) =
      a.hom.app ((A.right.obj w).obj.toFunctor.obj m, n) ≫ (bQ m n).hom)
    {T' : Type*} [Category T']
    (restriction : Coherence.Chosen (K := K) (B := C × Eᴹᵒᵖ) (X := P) (Y := S) ⥤ T')
    (hrestriction : restriction.FullyFaithful)
    (forgetBalance : T' ⥤ (M × N ⥤ S)) [forgetBalance.Faithful]
    (view : restriction ⋙ forgetBalance ≅ Coherence.precomposition
      (K := K) (B := C × Eᴹᵒᵖ) (Y := S) d.q) :
    eL.inv ≫ TauCeti.ModuleFunctor.compWhiskerRight L (d.comparison z w v θ η).hom ≫ eR.hom =
      TauCeti.ModuleFunctor.compWhiskerLeft L ΘS.hom := by
  let : Limits.PreservesFiniteColimits L.toFunctor := by
    rw [← underlying_equivalence]
    infer_instance
  apply Coherence.AssociatorConjugation.reflected_conjugation L
    (H.left.obj z).obj (H.right.obj v).obj FS GS (d.comparison z w v θ η) ΘS
    d.q Q ((A.left.obj z).obj.toFunctor.prod (𝟭 N))
    ((𝟭 M).prod (B.right.obj v).obj.toFunctor) a eL eR
    (d.nativeLeftIso z) (d.nativeRightIso v) qSL qSR
    (fun u => word d.q (TauCeti.ModuleFunctor.forget.mapIso θ)
      (TauCeti.ModuleFunctor.forget.mapIso η) (fun m n => (d.nativeSlide w).app (m, n)) u.1 u.2)
    (fun u => word Q (TauCeti.ModuleFunctor.forget.mapIso θ)
      (TauCeti.ModuleFunctor.forget.mapIso η) bQ u.1 u.2)
    (fun u => d.native_generator z w v θ η u.1 u.2)
    (fun u => target_generator u.1 u.2) (fun u => original_left u.1 u.2)
    (fun u => original_right u.1 u.2) _ restriction hrestriction forgetBalance view
  rintro ⟨m, n⟩
  exact word_transport d.q Q L.toFunctor a (TauCeti.ModuleFunctor.forget.mapIso θ)
    (TauCeti.ModuleFunctor.forget.mapIso η) (fun m n => (d.nativeSlide w).app (m, n))
    bQ original_balance m n

end CategoryTheory.Center.MoritaWitnessComposition.BinaryTransport

open CategoryTheory.Center.MoritaWitnessComposition.Internal
open CategoryTheory.Center.MoritaWitnessComposition
open CategoryTheory.Center.MoritaWitnessComposition.BinaryTransport
open CategoryTheory.Center.MoritaWitnessComposition.UnitData
open CategoryTheory.Center.MoritaWitnessComposition.UnitActions
open CategoryTheory.Center.MoritaWitnessComposition.UnitGenerators
open CategoryTheory.Center.MoritaWitnessComposition.CanonicalUnits

namespace CategoryTheory.Center.MoritaWitnessComposition.LeftUnit

variable {K C D M P T : Type*} [Semiring K] [Category C] [Category D]
  [MonoidalCategory C] [MonoidalCategory D] [Category M] [Category P] [Category T]
  [Preadditive C] [Preadditive M] [Preadditive P] [Linear K C] [Linear K M] [Linear K P]
  [MonoidalLeftAction (C × Cᴹᵒᵖ) C]
  [MonoidalLeftAction (C × Dᴹᵒᵖ) M] [MonoidalLeftAction (C × Dᴹᵒᵖ) P]
  {A : CentreActions (K := K) (C := C) (D := C) (M := C)}
  {B : CentreActions (K := K) (C := C) (D := D) (M := M)}
  {H : CentreActions (K := K) (C := C) (D := D) (M := P)}

theorem actual_left_unit
    (d : GivenProduct (T := T) A B H)
    (z : Center C) (v : Center D)
    [(actionLeft M (z.1, 𝟙_ Dᴹᵒᵖ)).Additive] [(actionLeft M (z.1, 𝟙_ Dᴹᵒᵖ)).Linear K]
    (θ : (A.left.obj z).obj ≅ (A.right.obj z).obj)
    (η : (B.left.obj z).obj ≅ (B.right.obj v).obj)
    (L : TauCeti.ModuleFunctor K (C × Dᴹᵒᵖ) P M)
    (relativeEquivalence : P ≌ M) (underlying_equivalence : relativeEquivalence.functor =
      L.toFunctor)
    (a : d.q ⋙ L.toFunctor ≅ leftUnit (D := D))
    (eL : TauCeti.ModuleFunctor.comp (H.left.obj z).obj L ≅ TauCeti.ModuleFunctor.comp L
      (B.left.obj z).obj)
    (eR : TauCeti.ModuleFunctor.comp (H.right.obj v).obj L ≅ TauCeti.ModuleFunctor.comp L
      (B.right.obj v).obj)
    (u : LeftData z (B.left.obj z).obj (B.right.obj v).obj
      (TauCeti.ModuleFunctor.forget.mapIso θ))
    (original_left : ∀ (c : C) (m : M),
      L.toFunctor.map ((d.nativeLeftIso z).hom.app (c, m)) ≫
        a.hom.app ((A.left.obj z).obj.toFunctor.obj c, m) =
      eL.hom.val.app (d.q.obj (c, m)) ≫ (B.left.obj z).obj.toFunctor.map (a.hom.app (c, m)) ≫
        u.qL.hom.app (c, m))
    (original_right : ∀ (c : C) (m : M),
      L.toFunctor.map ((d.nativeRightIso v).hom.app (c, m)) ≫
        a.hom.app (c, (B.right.obj v).obj.toFunctor.obj m) =
      eR.hom.val.app (d.q.obj (c, m)) ≫ (B.right.obj v).obj.toFunctor.map (a.hom.app (c, m)) ≫
        u.qR.hom.app (c, m))
    (original_balance : ∀ (c : C) (m : M),
      L.toFunctor.map ((d.nativeSlide z).hom.app (c, m)) ≫
        a.hom.app (c, (B.left.obj z).obj.toFunctor.obj m) =
      a.hom.app ((A.right.obj z).obj.toFunctor.obj c, m) ≫ (u.b c m).hom)
    {T' : Type*} [Category T']
    (restriction : Coherence.Chosen (K := K) (B := C × Dᴹᵒᵖ) (X := P) (Y := M) ⥤ T')
    (hrestriction : restriction.FullyFaithful)
    (forgetBalance : T' ⥤ (C × M ⥤ M)) [forgetBalance.Faithful]
    (view : restriction ⋙ forgetBalance ≅ Coherence.precomposition
      (K := K) (B := C × Dᴹᵒᵖ) (Y := M) d.q) :
    eL.inv ≫ TauCeti.ModuleFunctor.compWhiskerRight L (d.comparison z z v θ η).hom ≫ eR.hom =
      TauCeti.ModuleFunctor.compWhiskerLeft L η.hom := by
  let : Limits.PreservesFiniteColimits (B.left.obj z).obj.toFunctor := (B.left.obj z).property
  let : Limits.PreservesFiniteColimits (B.right.obj v).obj.toFunctor := (B.right.obj v).property
  apply actual_binary_equivalence d z z v θ η L relativeEquivalence underlying_equivalence
    (B.left.obj z).obj (B.right.obj v).obj η (leftUnit (D := D)) a eL eR u.qL u.qR u.b
    _ original_left original_right original_balance restriction hrestriction forgetBalance view
  intro c m
  exact u.generator η c m

end CategoryTheory.Center.MoritaWitnessComposition.LeftUnit

namespace CategoryTheory.Center.MoritaWitnessComposition.RightUnit

variable {K C D M P T : Type*} [Semiring K] [Category C] [Category D]
  [MonoidalCategory C] [MonoidalCategory D] [Category M] [Category P] [Category T]
  [Preadditive D] [Preadditive M] [Preadditive P] [Linear K D] [Linear K M] [Linear K P]
  [MonoidalLeftAction (D × Dᴹᵒᵖ) D]
  [MonoidalLeftAction (C × Dᴹᵒᵖ) M] [MonoidalLeftAction (C × Dᴹᵒᵖ) P]
  {A : CentreActions (K := K) (C := C) (D := D) (M := M)}
  {B : CentreActions (K := K) (C := D) (D := D) (M := D)}
  {H : CentreActions (K := K) (C := C) (D := D) (M := P)}

theorem actual_right_unit
    (productData : GivenProduct (T := T) A B H)
    (z : Center C) (w : Center D)
    [(actionLeft M (𝟙_ C, mop w.1)).Additive] [(actionLeft M (𝟙_ C, mop w.1)).Linear K]
    (θ : (A.left.obj z).obj ≅ (A.right.obj w).obj)
    (η : (B.left.obj w).obj ≅ (B.right.obj w).obj)
    (L : TauCeti.ModuleFunctor K (C × Dᴹᵒᵖ) P M)
    (relativeEquivalence : P ≌ M) (underlying_equivalence : relativeEquivalence.functor =
      L.toFunctor)
    (a : productData.q ⋙ L.toFunctor ≅ rightUnit (C := C))
    (eL : TauCeti.ModuleFunctor.comp (H.left.obj z).obj L ≅ TauCeti.ModuleFunctor.comp L
      (A.left.obj z).obj)
    (eR : TauCeti.ModuleFunctor.comp (H.right.obj w).obj L ≅ TauCeti.ModuleFunctor.comp L
      (A.right.obj w).obj)
    (u : RightData w (A.left.obj z).obj (A.right.obj w).obj
      (TauCeti.ModuleFunctor.forget.mapIso η))
    (original_left : ∀ (m : M) (d : D),
      L.toFunctor.map ((productData.nativeLeftIso z).hom.app (m, d)) ≫
        a.hom.app ((A.left.obj z).obj.toFunctor.obj m, d) =
      eL.hom.val.app (productData.q.obj (m, d)) ≫ (A.left.obj z).obj.toFunctor.map (a.hom.app
        (m, d)) ≫
        u.qL.hom.app (m, d))
    (original_right : ∀ (m : M) (d : D),
      L.toFunctor.map ((productData.nativeRightIso w).hom.app (m, d)) ≫
        a.hom.app (m, (B.right.obj w).obj.toFunctor.obj d) =
      eR.hom.val.app (productData.q.obj (m, d)) ≫ (A.right.obj w).obj.toFunctor.map (a.hom.app
        (m, d)) ≫
        u.qR.hom.app (m, d))
    (original_balance : ∀ (m : M) (d : D),
      L.toFunctor.map ((productData.nativeSlide w).hom.app (m, d)) ≫
        a.hom.app (m, (B.left.obj w).obj.toFunctor.obj d) =
      a.hom.app ((A.right.obj w).obj.toFunctor.obj m, d) ≫ (u.b m d).hom)
    {T' : Type*} [Category T']
    (restriction : Coherence.Chosen (K := K) (B := C × Dᴹᵒᵖ) (X := P) (Y := M) ⥤ T')
    (hrestriction : restriction.FullyFaithful)
    (forgetBalance : T' ⥤ (M × D ⥤ M)) [forgetBalance.Faithful]
    (view : restriction ⋙ forgetBalance ≅ Coherence.precomposition
      (K := K) (B := C × Dᴹᵒᵖ) (Y := M) productData.q) :
    eL.inv ≫ TauCeti.ModuleFunctor.compWhiskerRight L (productData.comparison z w w θ η).hom ≫
      eR.hom =
      TauCeti.ModuleFunctor.compWhiskerLeft L θ.hom := by
  let : Limits.PreservesFiniteColimits (A.left.obj z).obj.toFunctor := (A.left.obj z).property
  let : Limits.PreservesFiniteColimits (A.right.obj w).obj.toFunctor := (A.right.obj w).property
  apply actual_binary_equivalence productData z w w θ η L relativeEquivalence underlying_equivalence
    (A.left.obj z).obj (A.right.obj w).obj θ (rightUnit (C := C)) a eL eR u.qL u.qR u.b
    _ original_left original_right original_balance restriction hrestriction forgetBalance view
  intro m d
  exact u.generator θ m d

end CategoryTheory.Center.MoritaWitnessComposition.RightUnit
