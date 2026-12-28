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
* `CategoryTheory.Adjunction.exists_triangle_isLE_isGE`: for a reflection `L ⊣ R`, each object `X`
  is in a distinguished triangle `A ⟶ X ⟶ R V` with `L A ≤ n` and `V ≥ n + 1`.
* `CategoryTheory.Triangulated.TStructure.rightTExact_shiftFunctor`,
  `CategoryTheory.Triangulated.TStructure.leftTExact_shiftFunctor`: the shift `⟦n⟧` is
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
  (n : ℤ)

/-- A left t-exact functor sends `τ^{≤ n} X ⟶ X` to a morphism which `τ^{≤ n}` inverts. -/
instance isIso_truncLE_map_map_truncLEι_app [F.LeftTExact t₁ t₂] (X : C) :
    IsIso ((t₂.truncLE n).map (F.map ((t₁.truncLEι n).app X))) := by
  have hT := F.map_distinguished _ (t₁.triangleLEGT_distinguished n X)
  have : t₁.IsGE ((t₁.truncGT n).obj X) (n + 1) := t₁.isGE_truncGT_obj X n (n + 1)
  have : t₂.IsGE (F.obj ((t₁.truncGT n).obj X)) (n + 1) := F.isGE_obj t₁ t₂ _ (n + 1)
  -- `τ^{≤ n} (F X) ⟶ F X` factors through `F (τ^{≤ n} X)`, as the third term is `≥ n + 1`.
  obtain ⟨k, hk⟩ := Triangle.coyoneda_exact₂ _ hT ((t₂.truncLEι n).app (F.obj X))
    (t₂.zero_of_isLE_of_isGE _ n (n + 1) (by lia) inferInstance (by dsimp; infer_instance))
  dsimp at k hk
  refine ⟨t₂.liftTruncLE k n, t₂.to_truncLE_obj_ext ?_, t₂.to_truncLE_obj_ext (by simp [← hk])⟩
  -- The difference of the two morphisms factors through the shift of the third term by `-1`.
  have h : ((t₂.truncLE n).map (F.map ((t₁.truncLEι n).app X)) ≫ k -
      -- Not a rewrite: the ascription states the target `(𝟭 D).obj Z` of the component of
      -- `τ^{≤ n} ⟶ 𝟭 D` as `Z`, its value by definition, so that both terms have one type.
      (show (t₂.truncLE n).obj (F.obj ((t₁.truncLE n).obj X)) ⟶ F.obj ((t₁.truncLE n).obj X) from
        (t₂.truncLEι n).app (F.obj ((t₁.truncLE n).obj X)))) ≫
        F.map ((t₁.truncLEι n).app X) = 0 := by
    simp [← hk]
  obtain ⟨l, hl⟩ := Triangle.coyoneda_exact₂ _ (inv_rot_of_distTriang _ hT) _ h
  have : t₂.IsGE ((F.obj ((t₁.truncGT n).obj X))⟦(-1 : ℤ)⟧) (n + 2) :=
    t₂.isGE_shift _ (n + 1) (-1) (n + 2) (by lia)
  have hl0 : l = 0 :=
    t₂.zero_of_isLE_of_isGE _ n (n + 2) (by lia) inferInstance (by dsimp; infer_instance)
  rw [hl0, zero_comp, sub_eq_zero] at hl
  simpa using hl

/-- A right t-exact functor sends `X ⟶ τ^{≥ n} X` to a morphism which `τ^{≥ n}` inverts. -/
instance isIso_truncGE_map_map_truncGEπ_app [F.RightTExact t₁ t₂] (X : C) :
    IsIso ((t₂.truncGE n).map (F.map ((t₁.truncGEπ n).app X))) := by
  have hT := F.map_distinguished _ (t₁.triangleLTGE_distinguished n X)
  have : t₁.IsLE ((t₁.truncLT n).obj X) (n - 1) := inferInstance
  have : t₂.IsLE (F.obj ((t₁.truncLT n).obj X)) (n - 1) := F.isLE_obj t₁ t₂ _ (n - 1)
  -- `F X ⟶ τ^{≥ n} (F X)` factors through `F (τ^{≥ n} X)`, as the first term is `≤ n - 1`.
  obtain ⟨k, hk⟩ := Triangle.yoneda_exact₂ _ hT ((t₂.truncGEπ n).app (F.obj X))
    (t₂.zero_of_isLE_of_isGE _ (n - 1) n (by lia) (by dsimp; infer_instance) inferInstance)
  dsimp at k hk
  have nat : F.map ((t₁.truncGEπ n).app X) ≫ (t₂.truncGEπ n).app (F.obj ((t₁.truncGE n).obj X)) =
      (t₂.truncGEπ n).app (F.obj X) ≫ (t₂.truncGE n).map (F.map ((t₁.truncGEπ n).app X)) :=
    (t₂.truncGEπ n).naturality (F.map ((t₁.truncGEπ n).app X))
  refine ⟨t₂.descTruncGE k n, t₂.from_truncGE_obj_ext ?_, t₂.from_truncGE_obj_ext ?_⟩
  · dsimp only [Functor.id_obj] at nat ⊢
    rw [← reassoc_of% nat, t₂.π_descTruncGE, ← hk, Category.comp_id]
  -- The difference of the two morphisms factors through the shift of the first term by `1`.
  have h : F.map ((t₁.truncGEπ n).app X) ≫
      (k ≫ (t₂.truncGE n).map (F.map ((t₁.truncGEπ n).app X)) -
        -- Not a rewrite: the ascription states the source `(𝟭 D).obj Z` of the component of
        -- `𝟭 D ⟶ τ^{≥ n}` as `Z`, its value by definition, so that both terms have one type.
        (show F.obj ((t₁.truncGE n).obj X) ⟶ (t₂.truncGE n).obj (F.obj ((t₁.truncGE n).obj X)) from
          (t₂.truncGEπ n).app (F.obj ((t₁.truncGE n).obj X)))) =
        0 := by
    rw [Preadditive.comp_sub, ← Category.assoc, ← hk, sub_eq_zero]
    exact nat.symm
  obtain ⟨l, hl⟩ := Triangle.yoneda_exact₃ _ hT _ h
  have : t₂.IsLE ((F.obj ((t₁.truncLT n).obj X))⟦(1 : ℤ)⟧) (n - 2) :=
    t₂.isLE_shift _ (n - 1) 1 (n - 2) (by lia)
  have hl0 : l = 0 :=
    t₂.zero_of_isLE_of_isGE _ (n - 2) n (by lia) (by dsimp; infer_instance) inferInstance
  rw [hl0, comp_zero, sub_eq_zero] at hl
  dsimp only [Functor.id_obj] at hl ⊢
  rw [t₂.π_descTruncGE_assoc, Category.comp_id]
  exact hl

variable [F.TExact t₁ t₂]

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

/-- The inverse comparison sends the image of the truncation inclusion to the inclusion
at the image object. -/
@[reassoc (attr := simp)]
lemma truncLECompIso_inv_app_map_truncLEι_app (X : C) :
    (F.truncLECompIso t₁ t₂ n).inv.app X ≫ F.map ((t₁.truncLEι n).app X) =
      (t₂.truncLEι n).app (F.obj X) := by
  rw [← truncLECompIso_hom_app_truncLEι_app F t₁ t₂ n X,
    ← Category.assoc, Iso.inv_hom_id_app]
  exact Category.id_comp _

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

/-- The inverse comparison carries the truncation projection to its image under the functor. -/
@[reassoc (attr := simp)]
lemma truncGEπ_app_truncGECompIso_inv_app (X : C) :
    (t₂.truncGEπ n).app (F.obj X) ≫ (F.truncGECompIso t₁ t₂ n).inv.app X =
      F.map ((t₁.truncGEπ n).app X) := by
  rw [← map_truncGEπ_app_truncGECompIso_hom_app F t₁ t₂ n X,
    Category.assoc, Iso.hom_inv_id_app]
  exact Category.comp_id _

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

include adj in
/-- The left adjoint of a left t-exact functor sends `t₁.le n` to `t₂.le n`. The left adjoint
need not carry a commutation with the shifts. -/
lemma isLE_obj_of_leftTExact [R.CommShift ℤ] [R.IsTriangulated] [R.LeftTExact t₂ t₁] (X : C)
    (n : ℤ) [t₁.IsLE X n] : t₂.IsLE (L.obj X) n :=
  (adj.forall_isLE_obj_iff_forall_isGE_obj t₁ t₂ rfl rfl).2
    (fun Y _ ↦ R.isGE_obj t₂ t₁ Y (n + 1)) X ‹_›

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
    fun _ ↦ .mk _ _ _ fun X _ ↦ adj.isLE_obj_of_leftTExact t₁ t₂ X 0⟩

include adj in
/-- For a reflection `L ⊣ R` onto a category with a t-structure, each object `X` has a map to some
`R V` with `V ≥ n₁` whose fibre `A` satisfies `L A ≤ n₀`, where `n₀ + 1 = n₁`. -/
lemma exists_triangle_isLE_isGE [R.Full] [R.Faithful] (X : C) (n₀ n₁ : ℤ) (h : n₀ + 1 = n₁) :
    ∃ (A : C) (V : D) (f : A ⟶ X) (g : X ⟶ R.obj V) (δ : R.obj V ⟶ A⟦(1 : ℤ)⟧),
      Triangle.mk f g δ ∈ distTriang C ∧ t₂.IsLE (L.obj A) n₀ ∧ t₂.IsGE V n₁ := by
  obtain ⟨E₀, E₁, h₀, h₁, a, b, c, hT⟩ := t₂.exists_triangle (L.obj X) n₀ n₁ h
  obtain ⟨A, f, δ, hA⟩ := distinguished_cocone_triangle₁ (adj.homEquiv X E₁ b)
  refine ⟨A, E₁, f, _, δ, hA, ?_, ⟨h₁⟩⟩
  have hb : L.map (adj.homEquiv X E₁ b) ≫ adj.counit.app E₁ = b := by
    simp [adj.homEquiv_unit]
  -- The counit at `E₁` is an isomorphism, so `L A` is the first term `E₀` of the truncation
  -- triangle of `L X`, up to isomorphism.
  let e := isoTriangleOfIso₁₂ _ _ (rot_of_distTriang _ (L.map_distinguished _ hA))
    (rot_of_distTriang _ hT) (Iso.refl _) (asIso (adj.counit.app E₁)) (by simpa using hb)
  have : t₂.IsLE E₀ n₀ := ⟨h₀⟩
  have : t₂.IsLE (E₀⟦(1 : ℤ)⟧) (n₀ - 1) := t₂.isLE_shift E₀ n₀ 1 (n₀ - 1)
  let e₃ : E₀⟦(1 : ℤ)⟧ ≅ (L.obj A)⟦(1 : ℤ)⟧ := (Triangle.π₃.mapIso e).symm
  have : t₂.IsLE ((L.obj A)⟦(1 : ℤ)⟧) (n₀ - 1) := t₂.isLE_of_iso e₃ (n₀ - 1)
  exact t₂.isLE_of_shift (L.obj A) n₀ 1 (n₀ - 1)

end CategoryTheory.Adjunction

namespace CategoryTheory.Triangulated.TStructure

open TauCeti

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

end CategoryTheory.Triangulated.TStructure
