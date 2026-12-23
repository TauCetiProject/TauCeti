/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Triangulated.TStructure.TExact
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT
public import TauCeti.CategoryTheory.Shift.CommShift.Basic

/-!
# t-exact functors: composition, adjunctions and truncations

Let `F : C ⥤ D` be a triangulated functor which is t-exact for t-structures `t₁` on `C` and `t₂`
on `D`. It sends the truncation triangle `τ^{≤ n} X ⟶ X ⟶ τ^{≥ n + 1} X` of an object `X` of `C`
to a distinguished triangle with first term `≤ n` and third term `≥ n + 1`, which is therefore the
truncation triangle of `F.obj X`. So the canonical maps identify `F (τ^{≤ n} X)` with
`τ^{≤ n} (F X)` and `F (τ^{≥ n} X)` with `τ^{≥ n} (F X)`.

One-sided t-exactness is stable under composition, and it passes through an adjunction `L ⊣ R` of
triangulated functors: `L` is right t-exact if and only if `R` is left t-exact.

## Main definitions

* `CategoryTheory.Functor.truncLECompIso`: the natural isomorphism
  `t₁.truncLE n ⋙ F ≅ F ⋙ t₂.truncLE n`, compatible with the maps `τ^{≤ n} ⟶ 𝟭`.
* `CategoryTheory.Functor.truncGECompIso`: the natural isomorphism
  `t₁.truncGE n ⋙ F ≅ F ⋙ t₂.truncGE n`, compatible with the maps `𝟭 ⟶ τ^{≥ n}`.

## Main results

* `CategoryTheory.Functor.RightTExact.comp`, `CategoryTheory.Functor.LeftTExact.comp`,
  `CategoryTheory.Functor.TExact.comp`: composites of t-exact functors.
* `CategoryTheory.Adjunction.rightTExact_iff_leftTExact`: the criterion for an adjunction.
* `TauCeti.rightTExact_shiftFunctor`, `TauCeti.leftTExact_shiftFunctor`: the shift `⟦n⟧` is
  right t-exact for `0 ≤ n` and left t-exact for `n ≤ 0`.

## References

* [Beilinson, Bernstein, Deligne, Gabber, *Faisceaux pervers*][bbd-1982], 1.3.17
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

section Comp

variable {E : Type*} [Category* E] [Preadditive E] [HasZeroObject E] [HasShift E ℤ]
  [∀ (n : ℤ), (shiftFunctor E n).Additive] [Pretriangulated E]

instance tExact_id (t : TStructure C) : (𝟭 C).TExact t t where
  rightTExact := .mk _ _ _ fun _ h ↦ h
  leftTExact := .mk _ _ _ fun _ h ↦ h

variable {F : C ⥤ D} [F.CommShift ℤ] [F.IsTriangulated] {G : D ⥤ E} [G.CommShift ℤ]
  [G.IsTriangulated] {t₁ : TStructure C} {t₂ : TStructure D} {t₃ : TStructure E}

/-- A composite of right t-exact functors is right t-exact. -/
lemma RightTExact.comp (hF : F.RightTExact t₁ t₂) (hG : G.RightTExact t₂ t₃) :
    (F ⋙ G).RightTExact t₁ t₃ :=
  .mk _ _ _ fun X _ ↦
    have := F.isLE_obj t₁ t₂ (self := hF) X 0
    G.isLE_obj t₂ t₃ (self := hG) (F.obj X) 0

/-- A composite of left t-exact functors is left t-exact. -/
lemma LeftTExact.comp (hF : F.LeftTExact t₁ t₂) (hG : G.LeftTExact t₂ t₃) :
    (F ⋙ G).LeftTExact t₁ t₃ :=
  .mk _ _ _ fun X _ ↦
    have := F.isGE_obj t₁ t₂ (self := hF) X 0
    G.isGE_obj t₂ t₃ (self := hG) (F.obj X) 0

/-- A composite of t-exact functors is t-exact. -/
lemma TExact.comp (hF : F.TExact t₁ t₂) (hG : G.TExact t₂ t₃) : (F ⋙ G).TExact t₁ t₃ where
  rightTExact := hF.rightTExact.comp hG.rightTExact
  leftTExact := hF.leftTExact.comp hG.leftTExact

end Comp

end CategoryTheory.Functor

namespace CategoryTheory.Adjunction

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ] [HasShift D ℤ]
  [∀ (n : ℤ), (shiftFunctor C n).Additive] [∀ (n : ℤ), (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D]
  {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) (t₁ : TStructure C) (t₂ : TStructure D)

include adj in
/-- For an adjunction `L ⊣ R`, not necessarily of triangulated functors, `L` sends `t₁.le a` to
`t₂.le b` if and only if `R` sends `t₂.ge (b + 1)` to `t₁.ge (a + 1)`. -/
lemma forall_isLE_obj_iff_forall_isGE_obj {a a' b b' : ℤ} (ha : a + 1 = a') (hb : b + 1 = b') :
    (∀ X, t₁.IsLE X a → t₂.IsLE (L.obj X) b) ↔ ∀ Y, t₂.IsGE Y b' → t₁.IsGE (R.obj Y) a' := by
  refine ⟨fun h Y _ ↦ (t₁.isGE_iff_orthogonal a a' ha _).2 fun X f hX ↦ ?_,
    fun h X _ ↦ (t₂.isLE_iff_orthogonal b b' hb _).2 fun Y f hY ↦ ?_⟩
  · have := h X hX
    exact (adj.homEquiv X Y).symm.injective
      ((t₂.zero _ b b' (by lia)).trans (t₂.zero _ b b' (by lia)).symm)
  · have := h Y hY
    exact (adj.homEquiv X Y).injective
      ((t₁.zero _ a a' (by lia)).trans (t₁.zero _ a a' (by lia)).symm)

variable [L.CommShift ℤ] [L.IsTriangulated]

include adj in
/-- The right adjoint of a right t-exact functor sends `t₂.ge n` to `t₁.ge n`. The right adjoint
need not carry a commutation with the shifts. -/
lemma isGE_obj_of_rightTExact [L.RightTExact t₁ t₂] (Y : D) (n : ℤ) [t₂.IsGE Y n] :
    t₁.IsGE (R.obj Y) n :=
  (adj.forall_isLE_obj_iff_forall_isGE_obj t₁ t₂ (sub_add_cancel n 1) (sub_add_cancel n 1)).1
    (fun X _ ↦ L.isLE_obj t₁ t₂ X (n - 1)) Y ‹_›

include adj in
/-- **For an adjunction `L ⊣ R` of triangulated functors, `L` is right t-exact if and only if `R`
is left t-exact** ([BBD][bbd-1982], 1.3.17 (iii)). -/
lemma rightTExact_iff_leftTExact [R.CommShift ℤ] [R.IsTriangulated] :
    L.RightTExact t₁ t₂ ↔ R.LeftTExact t₂ t₁ :=
  ⟨fun _ ↦ .mk _ _ _ fun Y _ ↦ adj.isGE_obj_of_rightTExact t₁ t₂ Y 0,
    fun _ ↦ .mk _ _ _ <| (adj.forall_isLE_obj_iff_forall_isGE_obj t₁ t₂ (zero_add 1)
      (zero_add 1)).2 fun Y _ ↦ R.isGE_obj t₂ t₁ Y 1⟩

end CategoryTheory.Adjunction

namespace TauCeti

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C] (t : TStructure C) {n : ℤ}

/-- The shift functor `⟦n⟧` is right t-exact if `0 ≤ n`. -/
lemma rightTExact_shiftFunctor (hn : 0 ≤ n) :
    letI := shiftFunctorCommShift C n
    haveI := isTriangulated_shiftFunctor C n
    (shiftFunctor C n).RightTExact t t :=
  letI := shiftFunctorCommShift C n
  haveI := isTriangulated_shiftFunctor C n
  .mk _ _ _ fun X _ ↦
    have := t.isLE_shift X 0 n (-n)
    t.isLE_of_le _ (-n) 0

/-- The shift functor `⟦n⟧` is left t-exact if `n ≤ 0`. -/
lemma leftTExact_shiftFunctor (hn : n ≤ 0) :
    letI := shiftFunctorCommShift C n
    haveI := isTriangulated_shiftFunctor C n
    (shiftFunctor C n).LeftTExact t t :=
  letI := shiftFunctorCommShift C n
  haveI := isTriangulated_shiftFunctor C n
  .mk _ _ _ fun X _ ↦
    have := t.isGE_shift X 0 n (-n)
    t.isGE_of_ge _ 0 (-n)

end TauCeti
