/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import TauCeti.CategoryTheory.Linear.DeligneProduct.Basic

/-!
# Functoriality of the linear tensor product

Two `k`-linear functors `F : C ⥤ C'` and `G : D ⥤ D'` induce the `k`-linear functor
`TauCeti.LinearTensor.map k F G : LinearTensor k C D ⥤ LinearTensor k C' D'`, sending a pair
`(X, Y)` to `(F X, G Y)` and a pure tensor `f ⊗ g` to `F f ⊗ G g`. It is the extension
`TauCeti.LinearTensor.lift` of the bifunctor `TauCeti.LinearTensor.mapBifunctor F G`.

Two equivalences `e : C ≌ C'` and `e' : D ≌ D'` with `k`-linear functors induce the equivalence
`TauCeti.LinearTensor.congr k e e' : LinearTensor k C D ≌ LinearTensor k C' D'`, whose functor and
inverse are the induced functors and whose unit and counit are the pure tensors of the units and
counits of `e` and `e'`. Its functor is again `k`-linear.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe w v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

namespace TauCeti.LinearTensor

variable {k : Type w} [CommSemiring k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D]
  {C' : Type u₃} [Category.{v₃} C'] [Preadditive C'] [Linear k C']
  {D' : Type u₄} [Category.{v₄} D'] [Preadditive D'] [Linear k D']

section Map

variable (k) in
/-- The bifunctor `C ⥤ D ⥤ LinearTensor k C' D'` sending `X` and `Y` to the pair `(F X, G Y)` and
morphisms `f` and `g` to the pure tensors `F f ⊗ 𝟙` and `𝟙 ⊗ G g`. Its extension to
`LinearTensor k C D` is `TauCeti.LinearTensor.map`. -/
def mapBifunctor (F : C ⥤ C') (G : D ⥤ D') : C ⥤ D ⥤ LinearTensor k C' D' where
  obj X :=
    { obj Y := ⟨F.obj X, G.obj Y⟩
      map g := tmul (𝟙 (F.obj X)) (G.map g)
      map_id Y := by rw [G.map_id, tmul_id_id]
      map_comp g g' := by rw [tmul_comp_tmul, Category.comp_id, G.map_comp] }
  map f :=
    { app Y := tmul (F.map f) (𝟙 (G.obj Y))
      naturality _ _ g := by
        simp only [tmul_comp_tmul, Category.comp_id, Category.id_comp] }
  map_id X := by
    ext Y
    exact (congrArg (tmul (k := k) · (𝟙 (G.obj Y))) (F.map_id X)).trans (tmul_id_id _ _)
  map_comp f f' := by
    ext Y
    simp only [NatTrans.comp_app, tmul_comp_tmul, Category.comp_id, F.map_comp]

variable (F : C ⥤ C') [F.Additive] [F.Linear k] (G : D ⥤ D') [G.Additive] [G.Linear k]

instance (X : C) : ((mapBifunctor k F G).obj X).Additive where
  map_add {_ _ _ _} := (congrArg (tmul (k := k) (𝟙 (F.obj X))) G.map_add).trans
    (tmul_add _ _ _)

instance (X : C) : ((mapBifunctor k F G).obj X).Linear k where
  map_smul g r := (congrArg (tmul (k := k) (𝟙 (F.obj X))) (G.map_smul r g)).trans
    (tmul_smul _ _ _)

instance : (mapBifunctor k F G).Additive where
  map_add {_ _ f f'} := by
    ext Y
    exact (congrArg (tmul (k := k) · (𝟙 (G.obj Y))) F.map_add).trans (add_tmul _ _ _)

instance : (mapBifunctor k F G).Linear k where
  map_smul f r := by
    ext Y
    exact (congrArg (tmul (k := k) · (𝟙 (G.obj Y))) (F.map_smul r f)).trans (smul_tmul _ _ _)

variable (k) in
/-- The `k`-linear functor `LinearTensor k C D ⥤ LinearTensor k C' D'` induced by `k`-linear
functors `F : C ⥤ C'` and `G : D ⥤ D'`: it sends `(X, Y)` to `(F X, G Y)` and a pure tensor `f ⊗ g`
to `F f ⊗ G g`. -/
def map (F : C ⥤ C') [F.Additive] [F.Linear k] (G : D ⥤ D') [G.Additive] [G.Linear k] :
    LinearTensor k C D ⥤ LinearTensor k C' D' :=
  lift k (mapBifunctor k F G)

/-- The induced functor applies the two functors componentwise to a pair. -/
@[simp]
theorem map_obj (P : LinearTensor k C D) : (map k F G).obj P = ⟨F.obj P.fst, G.obj P.snd⟩ :=
  rfl

/-- The induced functor sends `f ⊗ g` to `F f ⊗ G g`. -/
@[simp]
theorem map_map_tmul {X X' : C} {Y Y' : D} (f : X ⟶ X') (g : Y ⟶ Y') :
    (map k F G).map (tmul f g) = tmul (F.map f) (G.map g) := by
  change (lift k (mapBifunctor k F G)).map (tmul f g) = _
  rw [lift_map_tmul]
  simp only [mapBifunctor, tmul_comp_tmul, Category.comp_id, Category.id_comp]
  rfl

instance : (map k F G).Additive :=
  inferInstanceAs ((lift k (mapBifunctor k F G)).Additive)

instance : (map k F G).Linear k :=
  inferInstanceAs ((lift k (mapBifunctor k F G)).Linear k)

end Map

section Congr

variable (k) in
/-- Equivalences `e : C ≌ C'` and `e' : D ≌ D'` with `k`-linear functors induce an equivalence
`LinearTensor k C D ≌ LinearTensor k C' D'`, acting componentwise on pairs and by
`f ⊗ g ↦ e f ⊗ e' g` on pure tensors. -/
def congr (e : C ≌ C') [e.functor.Additive] [e.functor.Linear k]
    (e' : D ≌ D') [e'.functor.Additive] [e'.functor.Linear k] :
    LinearTensor k C D ≌ LinearTensor k C' D' where
  functor := map k e.functor e'.functor
  inverse := map k e.inverse e'.inverse
  unitIso := NatIso.ofComponents (fun P ↦ isoMk (e.unitIso.app P.fst) (e'.unitIso.app P.snd))
    fun t ↦ by
      refine naturality_of_tmul (G := 𝟭 _)
        (G' := map k e.functor e'.functor ⋙ map k e.inverse e'.inverse)
        (fun P ↦ (isoMk (e.unitIso.app P.fst) (e'.unitIso.app P.snd)).hom) ?_ ?_ t <;>
      intros <;> simp [tmul_comp_tmul]
  counitIso := NatIso.ofComponents
    (fun P ↦ isoMk (e.counitIso.app P.fst) (e'.counitIso.app P.snd))
    fun t ↦ by
      refine naturality_of_tmul
        (G := map k e.inverse e'.inverse ⋙ map k e.functor e'.functor) (G' := 𝟭 _)
        (fun P ↦ (isoMk (e.counitIso.app P.fst) (e'.counitIso.app P.snd)).hom) ?_ ?_ t <;>
      intros <;> simp [tmul_comp_tmul]
  functor_unitIso_comp P := by
    -- The components of the unit and counit are the pure tensors of the components of `e`, `e'`.
    change (map k e.functor e'.functor).map
        (tmul (e.unitIso.hom.app P.fst) (e'.unitIso.hom.app P.snd)) ≫
      tmul (e.counitIso.hom.app (e.functor.obj P.fst))
        (e'.counitIso.hom.app (e'.functor.obj P.snd)) = 𝟙 _
    rw [map_map_tmul]
    exact (tmul_comp_tmul _ _ _ _).trans <| (congrArg₂ tmul (e.functor_unit_comp P.fst)
      (e'.functor_unit_comp P.snd)).trans (tmul_id_id _ _)

variable (e : C ≌ C') [e.functor.Additive] [e.functor.Linear k]
  (e' : D ≌ D') [e'.functor.Additive] [e'.functor.Linear k]

/-- The functor of the induced equivalence is induced by the functors of `e` and `e'`. -/
theorem congr_functor : (congr k e e').functor = map k e.functor e'.functor :=
  rfl

/-- The inverse of the induced equivalence is induced by the inverses of `e` and `e'`. -/
theorem congr_inverse : (congr k e e').inverse = map k e.inverse e'.inverse :=
  rfl

/-- The functor of the induced equivalence applies `e` and `e'` componentwise to a pair. -/
@[simp]
theorem congr_functor_obj (P : LinearTensor k C D) :
    (congr k e e').functor.obj P = ⟨e.functor.obj P.fst, e'.functor.obj P.snd⟩ :=
  rfl

/-- The inverse of the induced equivalence applies the inverses of `e` and `e'` componentwise. -/
@[simp]
theorem congr_inverse_obj (P : LinearTensor k C' D') :
    (congr k e e').inverse.obj P = ⟨e.inverse.obj P.fst, e'.inverse.obj P.snd⟩ :=
  rfl

/-- The functor of the induced equivalence sends `f ⊗ g` to `e f ⊗ e' g`. -/
@[simp]
theorem congr_functor_map_tmul {X X' : C} {Y Y' : D} (f : X ⟶ X') (g : Y ⟶ Y') :
    (congr k e e').functor.map (tmul f g) = tmul (e.functor.map f) (e'.functor.map g) :=
  map_map_tmul _ _ f g

/-- The inverse of the induced equivalence sends `f ⊗ g` to the pure tensor of the images under
the inverses of `e` and `e'`. -/
@[simp]
theorem congr_inverse_map_tmul {X X' : C'} {Y Y' : D'} (f : X ⟶ X') (g : Y ⟶ Y') :
    (congr k e e').inverse.map (tmul f g) = tmul (e.inverse.map f) (e'.inverse.map g) :=
  map_map_tmul _ _ f g

/-- The unit of the induced equivalence is the pure tensor of the units of `e` and `e'`. -/
@[simp]
theorem congr_unitIso_hom_app (P : LinearTensor k C D) :
    (congr k e e').unitIso.hom.app P = tmul (e.unitIso.hom.app P.fst) (e'.unitIso.hom.app P.snd) :=
  rfl

/-- The inverse unit of the induced equivalence is the pure tensor of the inverse units. -/
@[simp]
theorem congr_unitIso_inv_app (P : LinearTensor k C D) :
    (congr k e e').unitIso.inv.app P = tmul (e.unitIso.inv.app P.fst) (e'.unitIso.inv.app P.snd) :=
  rfl

/-- The counit of the induced equivalence is the pure tensor of the counits of `e` and `e'`. -/
@[simp]
theorem congr_counitIso_hom_app (P : LinearTensor k C' D') :
    (congr k e e').counitIso.hom.app P =
      tmul (e.counitIso.hom.app P.fst) (e'.counitIso.hom.app P.snd) :=
  rfl

/-- The inverse counit of the induced equivalence is the pure tensor of the inverse counits. -/
@[simp]
theorem congr_counitIso_inv_app (P : LinearTensor k C' D') :
    (congr k e e').counitIso.inv.app P =
      tmul (e.counitIso.inv.app P.fst) (e'.counitIso.inv.app P.snd) :=
  rfl

instance : (congr k e e').functor.Additive :=
  inferInstanceAs (map k e.functor e'.functor).Additive

instance : (congr k e e').functor.Linear k :=
  inferInstanceAs ((map k e.functor e'.functor).Linear k)

end Congr

end TauCeti.LinearTensor
