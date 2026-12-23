/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Triangulated.TStructure.TExact
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT

/-!
# t-exact functors commute with truncations

Let `F : C ⥤ D` be a triangulated functor which is t-exact for t-structures `t₁` on `C` and `t₂`
on `D`. It sends the truncation triangle `τ^{≤ n} X ⟶ X ⟶ τ^{≥ n + 1} X` of an object `X` of `C`
to a distinguished triangle with first term `≤ n` and third term `≥ n + 1`, which is therefore the
truncation triangle of `F.obj X`. So the canonical maps identify `F (τ^{≤ n} X)` with
`τ^{≤ n} (F X)` and `F (τ^{≥ n} X)` with `τ^{≥ n} (F X)`.

## Main definitions

* `CategoryTheory.Functor.truncLECompIso`: the natural isomorphism
  `t₁.truncLE n ⋙ F ≅ F ⋙ t₂.truncLE n`, compatible with the maps `τ^{≤ n} ⟶ 𝟭`.
* `CategoryTheory.Functor.truncGECompIso`: the natural isomorphism
  `t₁.truncGE n ⋙ F ≅ F ⋙ t₂.truncGE n`, compatible with the maps `𝟭 ⟶ τ^{≥ n}`.
-/

public section

open CategoryTheory Limits Pretriangulated Triangulated

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ] [HasShift D ℤ]
  [∀ (n : ℤ), (shiftFunctor C n).Additive] [∀ (n : ℤ), (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D]
  (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated] (t₁ : TStructure C) (t₂ : TStructure D)
  [F.TExact t₁ t₂] (n : ℤ)

/-- A t-exact functor sends `τ^{≤ n} X ⟶ X` to a morphism which `τ^{≤ n}` inverts. -/
instance isIso_truncLE_map_map_truncLEι_app (X : C) :
    IsIso ((t₂.truncLE n).map (F.map ((t₁.truncLEι n).app X))) := by
  have : t₂.IsLE (F.obj ((t₁.truncLE n).obj X)) n := F.isLE_obj t₁ t₂ _ n
  let e : (t₂.truncLE n).obj (F.obj ((t₁.truncLE n).obj X)) ≅ F.obj ((t₁.truncLE n).obj X) :=
    asIso ((t₂.truncLEι n).app _)
  let T := F.mapTriangle.obj ((t₁.triangleLEGE n (n + 1) rfl).obj X)
  refine (t₂.isIso_truncLE_map_iff _ n (n + 1) rfl).2 ⟨T.obj₃, T.mor₂, T.mor₃ ≫ e.inv⟦1⟧', ?_,
    F.isGE_obj t₁ t₂ ((t₁.truncGE (n + 1)).obj X) (n + 1)⟩
  exact isomorphic_distinguished T
    (F.map_distinguished _ (t₁.triangleLEGE_distinguished n (n + 1) rfl X)) _
    (Triangle.isoMk _ _ e (Iso.refl _) (Iso.refl _) (by simp [T, e]) (by simp)
      (by simp [← Functor.map_comp]))

/-- A t-exact functor sends `X ⟶ τ^{≥ n} X` to a morphism which `τ^{≥ n}` inverts. -/
instance isIso_truncGE_map_map_truncGEπ_app (X : C) :
    IsIso ((t₂.truncGE n).map (F.map ((t₁.truncGEπ n).app X))) := by
  have : t₂.IsGE (F.obj ((t₁.truncGE n).obj X)) n := F.isGE_obj t₁ t₂ _ n
  let e : F.obj ((t₁.truncGE n).obj X) ≅ (t₂.truncGE n).obj (F.obj ((t₁.truncGE n).obj X)) :=
    asIso ((t₂.truncGEπ n).app _)
  let T := F.mapTriangle.obj ((t₁.triangleLEGE (n - 1) n (by lia)).obj X)
  refine (t₂.isIso_truncGE_map_iff _ (n - 1) n (by lia)).2 ⟨T.obj₁, T.mor₁, e.inv ≫ T.mor₃, ?_,
    F.isLE_obj t₁ t₂ ((t₁.truncLE (n - 1)).obj X) (n - 1)⟩
  exact isomorphic_distinguished T
    (F.map_distinguished _ (t₁.triangleLEGE_distinguished (n - 1) n (by lia) X)) _
    (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) e.symm (by simp) (by simp [T, e]) (by simp))

/-- **t-exact functors commute with `τ^{≤ n}`.** The isomorphism is characterised by
`truncLECompIso_hom_app_truncLEι_app`. -/
noncomputable def truncLECompIso : t₁.truncLE n ⋙ F ≅ F ⋙ t₂.truncLE n :=
  NatIso.ofComponents (fun X ↦
    have : t₂.IsLE (F.obj ((t₁.truncLE n).obj X)) n := F.isLE_obj t₁ t₂ _ n
    (asIso ((t₂.truncLEι n).app (F.obj ((t₁.truncLE n).obj X)))).symm ≪≫
      asIso ((t₂.truncLE n).map (F.map ((t₁.truncLEι n).app X)))) fun {X Y} f ↦ by
    have : t₂.IsLE (F.obj ((t₁.truncLE n).obj X)) n := F.isLE_obj t₁ t₂ _ n
    have : t₂.IsLE ((t₁.truncLE n ⋙ F).obj X) n := this
    refine t₂.to_truncLE_obj_ext ?_
    simp [← Functor.map_comp]

/-- `truncLECompIso` is compatible with the maps `τ^{≤ n} ⟶ 𝟭`. -/
@[reassoc (attr := simp)]
lemma truncLECompIso_hom_app_truncLEι_app (X : C) :
    (F.truncLECompIso t₁ t₂ n).hom.app X ≫ (t₂.truncLEι n).app (F.obj X) =
      F.map ((t₁.truncLEι n).app X) := by
  simp [truncLECompIso]

/-- **t-exact functors commute with `τ^{≥ n}`.** The isomorphism is characterised by
`map_truncGEπ_app_truncGECompIso_hom_app`. -/
noncomputable def truncGECompIso : t₁.truncGE n ⋙ F ≅ F ⋙ t₂.truncGE n :=
  Iso.symm <| NatIso.ofComponents (fun X ↦
    have : t₂.IsGE (F.obj ((t₁.truncGE n).obj X)) n := F.isGE_obj t₁ t₂ _ n
    asIso ((t₂.truncGE n).map (F.map ((t₁.truncGEπ n).app X))) ≪≫
      (asIso ((t₂.truncGEπ n).app (F.obj ((t₁.truncGE n).obj X)))).symm) fun {X Y} f ↦ by
    have : t₂.IsGE (F.obj ((t₁.truncGE n).obj Y)) n := F.isGE_obj t₁ t₂ _ n
    have : t₂.IsGE ((t₁.truncGE n ⋙ F).obj Y) n := this
    refine t₂.from_truncGE_obj_ext ?_
    simp [← Functor.map_comp]

/-- `truncGECompIso` is compatible with the maps `𝟭 ⟶ τ^{≥ n}`. -/
@[reassoc (attr := simp)]
lemma map_truncGEπ_app_truncGECompIso_hom_app (X : C) :
    F.map ((t₁.truncGEπ n).app X) ≫ (F.truncGECompIso t₁ t₂ n).hom.app X =
      (t₂.truncGEπ n).app (F.obj X) := by
  rw [← cancel_mono ((F.truncGECompIso t₁ t₂ n).inv.app X)]
  simp [truncGECompIso]

end CategoryTheory.Functor
