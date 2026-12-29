/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic

/-!
# Maps from a tensor product to a direct image

Let `f : Y ⟶ X` be a morphism of schemes. The projection morphism `M ⊗ f_* N ⟶ f_* (f^* M ⊗ N)`
turns a map `c : f^* M ⟶ E` of modules on `Y` and a map `u : A ⟶ f_* N` of modules on `X` into a map
`M ⊗ A ⟶ f_* (E ⊗ N)`, natural in `M`, `E` and `u`. If `u` is the map `𝒪_X ⟶ f_* 𝒪_Y` given by
pulling back functions along `f`, it is the transpose `M ⟶ f_* E` of `c`, up to the unitors of `M`
and `E`.

## Main declarations

In the namespace `AlgebraicGeometry.Scheme.Hom`:

* `rightUnitor_inv_whiskerLeft_unitToPushforwardObjUnit_tensorPushforwardHom`: the projection
  morphism for `N = 𝒪_Y`, preceded by `𝒪_X ⟶ f_* 𝒪_Y`, is the adjunction unit `M ⟶ f_* f^* M`, up to
  unitors.
* `tensorPushforwardNatTrans`: the projection morphism as a natural transformation in `M`.
* `epi_pullbackPushforwardAdjunction_unit_app_of_epi_tensorPushforwardHom` and
  `isIso_pullbackPushforwardAdjunction_unit_app_of_isIso_tensorPushforwardHom`: the unit
  `M ⟶ f_* f^* M` is an epimorphism, or an isomorphism, if `𝒪_X ⟶ f_* 𝒪_Y` and the projection
  morphism are.
* `tensorToPushforward`: the map `M ⊗ A ⟶ f_* (E ⊗ N)` of `c : f^* M ⟶ E` and `u : A ⟶ f_* N`.
* `tensorShortComplexToPushforward`: the morphism of short complexes `M ⊗ S ⟶ f_* (E ⊗ T)` of
  `c : f^* M ⟶ E` and `φ : S ⟶ f_* T`.
* `epi_tensorToPushforward_iff`: if `u` and the projection morphism are epimorphisms, then
  `tensorToPushforward` is an epimorphism exactly when `f_* (c ⊗ N)` is.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Exercise II.5.1(d),
  for the projection morphism.
* The compatibility with the unit generalizes
  `AlgebraicGeometry.Scheme.IdealSheafData.tensorPushforwardSubschemeHom_unit`, which is adapted
  from
  [QPainleve's restriction comparison](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/IdealSheaf/Tensor/Restriction.lean)
  (Apache-2.0).
-/

public section

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal (right_unitality_inv)

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (f : Y ⟶ X)

/-- The map `𝒪_X ⟶ f_* 𝒪_Y` tensored with `M`, followed by the projection morphism
`M ⊗ f_* 𝒪_Y ⟶ f_* (f^* M ⊗ 𝒪_Y)`, is the adjunction unit `M ⟶ f_* f^* M`, up to the unitors of `M`
and `f^* M`. -/
@[reassoc (attr := simp)]
lemma rightUnitor_inv_whiskerLeft_unitToPushforwardObjUnit_tensorPushforwardHom (M : X.Modules) :
    (ρ_ M).inv ≫
        whiskerLeft M (Y₁ := 𝟙_ X.Modules) (Y₂ := (Modules.pushforward f).obj (𝟙_ Y.Modules))
          (SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom) ≫
        f.tensorPushforwardHom M (𝟙_ Y.Modules) =
      (Modules.pullbackPushforwardAdjunction f).unit.app M ≫
        (Modules.pushforward f).map (ρ_ ((Modules.pullback f).obj M)).inv := by
  rw [← Modules.pushforward_ε, tensorPushforwardHom_def, whisker_exchange_assoc,
    ← rightUnitor_inv_naturality_assoc]
  dsimp only [Functor.comp_obj, Functor.id_obj]
  rw [right_unitality_inv]

/-- The projection morphism `M ⊗ f_* N ⟶ f_* (f^* M ⊗ N)`, as a natural transformation of functors
of `M`. -/
def tensorPushforwardNatTrans (N : Y.Modules) :
    tensorRight ((Modules.pushforward f).obj N) ⟶
      (Modules.pullback f ⋙ tensorRight N) ⋙ Modules.pushforward f where
  app M := f.tensorPushforwardHom M N
  naturality _ _ a := f.tensorPushforwardHom_naturality_left a N

@[simp]
lemma tensorPushforwardNatTrans_app (N : Y.Modules) (M : X.Modules) :
    (f.tensorPushforwardNatTrans N).app M = f.tensorPushforwardHom M N := (rfl)

/-- The adjunction unit `M ⟶ f_* f^* M` has a property `P` of morphisms, stable under composition
and isomorphisms, if `M ⊗ 𝒪_X ⟶ M ⊗ f_* 𝒪_Y` and the projection morphism
`M ⊗ f_* 𝒪_Y ⟶ f_* (f^* M ⊗ 𝒪_Y)` have it. -/
private theorem prop_pullbackPushforwardAdjunction_unit_app (P : MorphismProperty X.Modules)
    [P.IsStableUnderComposition] [P.RespectsIso] (M : X.Modules)
    (h : P (whiskerLeft M (Y₁ := 𝟙_ X.Modules) (Y₂ := (Modules.pushforward f).obj (𝟙_ Y.Modules))
      (SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom)))
    (h' : P (f.tensorPushforwardHom M (𝟙_ Y.Modules))) :
    P ((Modules.pullbackPushforwardAdjunction f).unit.app M) := by
  have h₂ := (P.cancel_left_of_respectsIso (ρ_ M).inv _).2 (P.comp_mem _ _ h h')
  rw [rightUnitor_inv_whiskerLeft_unitToPushforwardObjUnit_tensorPushforwardHom] at h₂
  exact (P.cancel_right_of_respectsIso _ _).1 h₂

/-- If `𝒪_X ⟶ f_* 𝒪_Y` and the projection morphism `M ⊗ f_* 𝒪_Y ⟶ f_* (f^* M ⊗ 𝒪_Y)` are
epimorphisms, then so is the adjunction unit `M ⟶ f_* f^* M`. -/
theorem epi_pullbackPushforwardAdjunction_unit_app_of_epi_tensorPushforwardHom (M : X.Modules)
    (h : @Epi X.Modules _ (𝟙_ X.Modules) ((Modules.pushforward f).obj (𝟙_ Y.Modules))
      (SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom))
    [Epi (f.tensorPushforwardHom M (𝟙_ Y.Modules))] :
    Epi ((Modules.pullbackPushforwardAdjunction f).unit.app M) :=
  f.prop_pullbackPushforwardAdjunction_unit_app (.epimorphisms _) M ((tensorLeft M).map_epi _) ‹_›

/-- If `𝒪_X ⟶ f_* 𝒪_Y` and the projection morphism `M ⊗ f_* 𝒪_Y ⟶ f_* (f^* M ⊗ 𝒪_Y)` are
isomorphisms, then so is the adjunction unit `M ⟶ f_* f^* M`. -/
theorem isIso_pullbackPushforwardAdjunction_unit_app_of_isIso_tensorPushforwardHom (M : X.Modules)
    (h : @IsIso X.Modules _ (𝟙_ X.Modules) ((Modules.pushforward f).obj (𝟙_ Y.Modules))
      (SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom))
    [IsIso (f.tensorPushforwardHom M (𝟙_ Y.Modules))] :
    IsIso ((Modules.pullbackPushforwardAdjunction f).unit.app M) :=
  f.prop_pullbackPushforwardAdjunction_unit_app (.isomorphisms _) M ((tensorLeft M).map_isIso _)
    ‹_›

variable {M : X.Modules} {E : Y.Modules} (c : (Modules.pullback f).obj M ⟶ E)

/-- For a morphism `f : Y ⟶ X`, a map `c : f^* M ⟶ E` of modules on `Y` and a map `u : A ⟶ f_* N` of
modules on `X`, the map `M ⊗ A ⟶ M ⊗ f_* N ⟶ f_* (f^* M ⊗ N) ⟶ f_* (E ⊗ N)`, the second of these
being the projection morphism. -/
def tensorToPushforward {A : X.Modules} {N : Y.Modules} (u : A ⟶ (Modules.pushforward f).obj N) :
    M ⊗ A ⟶ (Modules.pushforward f).obj (E ⊗ N) :=
  M ◁ u ≫ f.tensorPushforwardHom M N ≫ (Modules.pushforward f).map (c ▷ N)

/-- The map `tensorToPushforward` is given by `u`, the projection morphism and `c`. -/
lemma tensorToPushforward_def {A : X.Modules} {N : Y.Modules}
    (u : A ⟶ (Modules.pushforward f).obj N) :
    f.tensorToPushforward c u =
      M ◁ u ≫ f.tensorPushforwardHom M N ≫ (Modules.pushforward f).map (c ▷ N) :=
  (rfl)

/-- If `u : A ⟶ f_* N` and the projection morphism `M ⊗ f_* N ⟶ f_* (f^* M ⊗ N)` are epimorphisms,
for instance if the projection formula holds for `M` and `N`, then the map `M ⊗ A ⟶ f_* (E ⊗ N)` is
an epimorphism exactly when the direct image of `c ⊗ N` is. -/
lemma epi_tensorToPushforward_iff {A : X.Modules} {N : Y.Modules}
    (u : A ⟶ (Modules.pushforward f).obj N) [Epi u] [Epi (f.tensorPushforwardHom M N)] :
    Epi (f.tensorToPushforward c u) ↔ Epi ((Modules.pushforward f).map (c ▷ N)) := by
  rw [tensorToPushforward_def, ← Category.assoc]
  exact epi_comp_iff_of_epi (M ◁ u ≫ f.tensorPushforwardHom M N) _

/-- The map `tensorToPushforward` is natural: a commutative square from `a : A ⟶ A'` to the direct
image of `b : N ⟶ N'` gives one from `M ⊗ A ⟶ M ⊗ A'` to the direct image of `E ⊗ N ⟶ E ⊗ N'`. -/
@[reassoc]
lemma tensorToPushforward_comp_map {A A' : X.Modules} {N N' : Y.Modules} {a : A ⟶ A'}
    {b : N ⟶ N'} {u : A ⟶ (Modules.pushforward f).obj N}
    {v : A' ⟶ (Modules.pushforward f).obj N'} (h : u ≫ (Modules.pushforward f).map b = a ≫ v) :
    f.tensorToPushforward c u ≫ (Modules.pushforward f).map (E ◁ b) =
      M ◁ a ≫ f.tensorToPushforward c v := by
  simp only [tensorToPushforward_def, Category.assoc]
  rw [← CategoryTheory.Functor.map_comp, ← whisker_exchange, CategoryTheory.Functor.map_comp,
    ← f.tensorPushforwardHom_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, h,
    MonoidalCategory.whiskerLeft_comp_assoc]

/-- The map `tensorToPushforward` is natural in `E`: composing with the direct image of `e ⊗ N`, for
`e : E ⟶ E'`, replaces `c` by `c ≫ e`. -/
@[reassoc]
lemma tensorToPushforward_comp_map_whiskerRight {A : X.Modules} {N E' : Y.Modules}
    (u : A ⟶ (Modules.pushforward f).obj N) (e : E ⟶ E') :
    f.tensorToPushforward c u ≫ (Modules.pushforward f).map (e ▷ N) =
      f.tensorToPushforward (c ≫ e) u := by
  simp only [tensorToPushforward_def, Category.assoc, comp_whiskerRight,
    CategoryTheory.Functor.map_comp]

/-- The map `tensorToPushforward` is natural in `M`: composing `a ⊗ A`, for `a : M' ⟶ M`, with it
replaces `c` by `f^* a ≫ c`. -/
@[reassoc]
lemma whiskerRight_tensorToPushforward {M' A : X.Modules} {N : Y.Modules} (a : M' ⟶ M)
    (u : A ⟶ (Modules.pushforward f).obj N) :
    a ▷ A ≫ f.tensorToPushforward c u =
      f.tensorToPushforward ((Modules.pullback f).map a ≫ c) u := by
  rw [tensorToPushforward_def, tensorToPushforward_def, ← whisker_exchange_assoc,
    f.tensorPushforwardHom_naturality_left_assoc, comp_whiskerRight,
    CategoryTheory.Functor.map_comp]

/-- For `u` the map `𝒪_X ⟶ f_* 𝒪_Y` given by pulling back functions along `f`, the map
`tensorToPushforward` is `M ⟶ f_* f^* M ⟶ f_* E`, the adjunction unit followed by the direct image
of `c`, up to the unitors of `M` and `E`. -/
@[reassoc (attr := simp)]
lemma rightUnitor_inv_tensorToPushforward_unitToPushforwardObjUnit :
    (ρ_ M).inv ≫ f.tensorToPushforward (A := 𝟙_ X.Modules) (N := 𝟙_ Y.Modules) c
        (SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom) =
      (Modules.pullbackPushforwardAdjunction f).unit.app M ≫ (Modules.pushforward f).map c ≫
        (Modules.pushforward f).map (ρ_ E).inv := by
  rw [← Modules.pushforward_ε, tensorToPushforward_def, Modules.pushforward_ε,
    rightUnitor_inv_whiskerLeft_unitToPushforwardObjUnit_tensorPushforwardHom_assoc,
    ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
    rightUnitor_inv_naturality]

section ShortComplex

variable {S : ShortComplex X.Modules} {T : ShortComplex Y.Modules}
  (φ : S ⟶ T.map (Modules.pushforward f))

/-- For a morphism `f : Y ⟶ X`, a map `c : f^* M ⟶ E` of modules on `Y` and a morphism `φ` from a
short complex `S` of modules on `X` to the direct image of a short complex `T` of modules on `Y`,
the morphism `M ⊗ S ⟶ f_* (E ⊗ T)` with components `tensorToPushforward`. -/
def tensorShortComplexToPushforward :
    S.map (tensorLeft M) ⟶ (T.map (tensorLeft E)).map (Modules.pushforward f) where
  τ₁ := f.tensorToPushforward c φ.τ₁
  τ₂ := f.tensorToPushforward c φ.τ₂
  τ₃ := f.tensorToPushforward c φ.τ₃
  comm₁₂ := f.tensorToPushforward_comp_map c φ.comm₁₂
  comm₂₃ := f.tensorToPushforward_comp_map c φ.comm₂₃

/-- The first component of `tensorShortComplexToPushforward` is given by that of `φ`. -/
@[simp]
lemma tensorShortComplexToPushforward_τ₁ :
    (f.tensorShortComplexToPushforward c φ).τ₁ = f.tensorToPushforward c φ.τ₁ :=
  (rfl)

/-- The second component of `tensorShortComplexToPushforward` is given by that of `φ`. -/
@[simp]
lemma tensorShortComplexToPushforward_τ₂ :
    (f.tensorShortComplexToPushforward c φ).τ₂ = f.tensorToPushforward c φ.τ₂ :=
  (rfl)

/-- The third component of `tensorShortComplexToPushforward` is given by that of `φ`. -/
@[simp]
lemma tensorShortComplexToPushforward_τ₃ :
    (f.tensorShortComplexToPushforward c φ).τ₃ = f.tensorToPushforward c φ.τ₃ :=
  (rfl)

end ShortComplex

end AlgebraicGeometry.Scheme.Hom
