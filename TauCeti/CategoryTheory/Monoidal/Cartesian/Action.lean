/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.MorphismProperty.Descent
public import TauCeti.CategoryTheory.Monoidal.Grp.Translation.Basic
public import TauCeti.CategoryTheory.Monoidal.Mod.Basic
import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
import TauCeti.CategoryTheory.Comma.Over
import TauCeti.CategoryTheory.Monoidal.Cartesian.Pullback

/-!
# Orbit morphisms and translations for internal actions

An action in a cartesian monoidal category gives an orbit morphism from the acting
monoid to the acted-on object for each global point. For a group object, translation
by a global group point is an automorphism. The orbit morphism intertwines left
translation on the group with translation on the acted-on object. Moving its base
point corresponds instead to right multiplication on the group.

The action morphism `G ⊗ X ⟶ X` sends a point `r` to the action of its first component on its second
(`TauCeti.comp_smul_eq_fst_smul_snd`), also for additive actions
(`TauCeti.comp_vadd_eq_fst_vadd_snd`).

A morphism is equivariant exactly when it commutes with the action on points with values in
every object (`TauCeti.isModHom_iff_map_smul`). A point `x : Z ⟶ X` of a pseudo-torsor, an
action for which `(g, x) ↦ (g • x, x)` is an isomorphism, trivialises it over `Z`
(`TauCeti.isIso_lift_smul_snd_of_isIso_leftSMul`). A morphism equivariant along a morphism of the
acting monoids intertwines these morphisms (`TauCeti.leftSMul_comp_tensorHom`), so being a
pseudo-torsor is invariant under equivariant isomorphisms
(`TauCeti.isIso_leftSMul_iff_of_tensorHom_comp_smul`). In a slice category `Over S`, this condition
means that the action and projection form a kernel pair
(`CategoryTheory.Over.isIso_leftSMul_iff_isKernelPair`). Let `X` be a
pseudo-torsor under `G` with a point over `Z`. A property of morphisms that is stable under base
change and descends along `Z ⟶ S` passes from `G ⟶ S` to `X ⟶ S`
(`CategoryTheory.MorphismProperty.of_isIso_leftSMul`).

A pseudo-torsor `X` under `G` has a **difference morphism** `TauCeti.ModObj.diff G X : X ⊗ X ⟶ G`,
sending `(x, y)` to the unique `g` with `g • x = y` (`TauCeti.ModObj.lift_diff_smul`,
`TauCeti.ModObj.eq_lift_diff_iff`). It needs no point of `X`; a point `β` of `X` over `T`
identifies the points of `X` over `T` with those of `G` (`TauCeti.ModObj.diffEquiv`).
A global point `x` of a pseudo-torsor trivialises it: the orbit morphism `g ↦ g • x` is an
isomorphism `G ≅ X` (`TauCeti.isIso_orbitMap`), equivariant for the action of `G` on itself by
multiplication (`TauCeti.isModHom_orbitMap`).

A group object acts on itself from the left by right translation, `g • x = x * g⁻¹`
(`TauCeti.ModObj.rightRegular`). Restricted to a subgroup object, this is the action whose
quotient is the space of left cosets.
Two homomorphisms `f₁ f₂ : K ⟶ G` make `K` act on `G` by `k • x = f₁(k) * x * f₂(k)⁻¹`
(`TauCeti.ModObj.twoSided`).

The points `(g, x)` of `G ⊗ X` are the arrows, from `x` to `g • x`, of the action groupoid. Their
composition `TauCeti.ModObj.actionComp`, identities `TauCeti.ModObj.actionUnit` and inverses
`TauCeti.ModObj.actionInv` satisfy the laws of a groupoid, also for additive actions
(`TauCeti.AddModObj.actionComp`).

These constructions apply in particular to group schemes acting on schemes over a
base. All identities are identities of morphisms, rather than only of global points.
They use Mathlib's `Hom.mulAction` and the existing group-object `TauCeti.leftTranslation`.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj ModObj

namespace TauCeti

universe u v

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

section Monoid

variable (G : C) [MonObj G] {X Y : C} [ModObj G X] [ModObj G Y]

variable {G} in
/-- The action morphism on a point `r` of `G ⊗ X` is the action of its first component on its second
component. -/
@[to_additive
/-- The additive action morphism on a point `r` of `G ⊗ X` is the action of its first component on
its second component. -/]
theorem comp_smul_eq_fst_smul_snd {T : C} (r : T ⟶ G ⊗ X) :
    r ≫ γ[G, X] = (r ≫ fst G X) • (r ≫ snd G X) := by
  rw [Hom.smul_def, lift_comp_fst_snd]

/-- The orbit morphism of a global point, sending `g` to `g • x`. -/
def orbitMap (x : 𝟙_ C ⟶ X) : G ⟶ X :=
  (𝟙 G) • (toUnit G ≫ x)

/-- Evaluation of the orbit morphism on an arbitrary test-object point. -/
@[reassoc (attr := simp)]
theorem comp_orbitMap {T : C} (g : T ⟶ G) (x : 𝟙_ C ⟶ X) :
    g ≫ orbitMap G x = g • (toUnit T ≫ x) := by
  simp [orbitMap, comp_smul]

/-- The orbit morphism intertwines multiplication with the action morphism. -/
@[reassoc]
theorem mul_orbitMap (x : 𝟙_ C ⟶ X) :
    μ[G] ≫ orbitMap G x = G ◁ orbitMap G x ≫ γ[G, X] := by
  calc
    μ[G] ≫ orbitMap G x = (fst G G * snd G G) ≫ orbitMap G x := by
      simp [Hom.mul_def]
    _ = fst G G • (snd G G ≫ orbitMap G x) := by
      simp [comp_orbitMap, SemigroupAction.mul_smul]
    _ = G ◁ orbitMap G x ≫ γ[G, X] := by
      rw [Hom.smul_def, ← lift_whiskerLeft, lift_fst_snd, Category.id_comp]

/-- An equivariant morphism carries an orbit morphism to the orbit morphism of the image. -/
@[reassoc]
theorem orbitMap_comp (x : 𝟙_ C ⟶ X) (f : X ⟶ Y) [IsModHom G f] :
    orbitMap G x ≫ f = orbitMap G (x ≫ f) := by
  simp [orbitMap, IsModHom.map_smul, Category.assoc]

variable {G} in
/-- A morphism is equivariant if and only if it commutes with the action on points with values
in every object. -/
theorem isModHom_iff_map_smul (f : X ⟶ Y) :
    IsModHom G f ↔ ∀ (T : C) (g : T ⟶ G) (x : T ⟶ X), (g • x) ≫ f = g • (x ≫ f) := by
  refine ⟨fun _ T g x ↦ IsModHom.map_smul f g x, fun hf ↦ ⟨?_⟩⟩
  have := hf (G ⊗ X) (fst G X) (snd G X)
  simp only [Hom.smul_def, ← lift_whiskerLeft, lift_fst_snd, Category.id_comp] at this
  exact this

variable {G} in
/-- A point `x : Z ⟶ X` of a pseudo-torsor trivialises it over `Z`: when
`(g, x) ↦ (g • x, x)` is an isomorphism `G ⊗ X ≅ X ⊗ X`, the morphism `(g, z) ↦ (g • x z, z)`
is an isomorphism `G ⊗ Z ≅ X ⊗ Z`. -/
theorem isIso_lift_smul_snd_of_isIso_leftSMul [IsIso (ModObj.leftSMul G X)] {Z : C}
    (x : Z ⟶ X) : IsIso (lift (fst G Z • (snd G Z ≫ x)) (snd G Z)) := by
  have H := (ModObj.isIso_leftSMul_iff (M := G) (X := X)).1 ‹_›
  have key {T : C} (g : T ⟶ G) (z : T ⟶ Z) :
      lift g z ≫ lift (fst G Z • (snd G Z ≫ x)) (snd G Z) = lift (g • (z ≫ x)) z := by
    simp [comp_smul]
  rw [isIso_iff_yoneda_map_bijective]
  refine fun T ↦ ⟨fun t t' htt ↦ ?_, fun y ↦ ?_⟩
  · dsimp only at htt
    rw [← lift_comp_fst_snd t, ← lift_comp_fst_snd t', key, key] at htt
    have h₂ : t ≫ snd G Z = t' ≫ snd G Z := by simpa using congrArg (· ≫ snd X Z) htt
    have h₁ : (t ≫ fst G Z) • (t ≫ snd G Z ≫ x) = (t' ≫ fst G Z) • (t' ≫ snd G Z ≫ x) := by
      simpa using congrArg (· ≫ fst X Z) htt
    refine CartesianMonoidalCategory.hom_ext _ _
      ((H T (t ≫ snd G Z ≫ x) _).unique rfl ?_).symm h₂
    rw [h₁, reassoc_of% h₂]
  · obtain ⟨g, hg, -⟩ := H T (y ≫ snd X Z ≫ x) (y ≫ fst X Z)
    refine ⟨lift g (y ≫ snd X Z), ?_⟩
    dsimp only
    rw [key, Category.assoc, hg, lift_comp_fst_snd]

variable {G} in
/-- A morphism `f` equivariant along a morphism `φ` of the acting monoids intertwines the
morphisms `(g, x) ↦ (g • x, x)`. -/
theorem leftSMul_comp_tensorHom {N Z : C} [MonObj N] [ModObj N Z] {φ : G ⟶ N} {f : X ⟶ Z}
    (h : (φ ⊗ₘ f) ≫ γ[N,Z] = γ[G,X] ≫ f) :
    leftSMul G X ≫ (f ⊗ₘ f) = (φ ⊗ₘ f) ≫ leftSMul N Z := by
  ext1 <;> simp [leftSMul, h]

variable {G} in
/-- Let `e₂ : X ≅ Z` be equivariant along an isomorphism `e₁ : G ≅ N` of the acting monoids.
Then `(g, x) ↦ (g • x, x)` is an isomorphism on `X` if and only if it is one on `Z`. -/
theorem isIso_leftSMul_iff_of_tensorHom_comp_smul {N Z : C} [MonObj N] [ModObj N Z]
    (e₁ : G ≅ N) (e₂ : X ≅ Z) (h : (e₁.hom ⊗ₘ e₂.hom) ≫ γ[N,Z] = γ[G,X] ≫ e₂.hom) :
    IsIso (leftSMul G X) ↔ IsIso (leftSMul N Z) := by
  rw [← isIso_comp_right_iff (leftSMul G X) (e₂.hom ⊗ₘ e₂.hom), leftSMul_comp_tensorHom h,
    isIso_comp_left_iff]

open Limits in
/-- An action of `G` on `X` in a slice category `Over S` is a pseudo-torsor, that is,
`(g, x) ↦ (g • x, x)` is an isomorphism, if and only if the underlying morphisms of the action and
the second projection are the kernel pair of the structure morphism `X ⟶ S`. -/
theorem _root_.CategoryTheory.Over.isIso_leftSMul_iff_isKernelPair
    {D : Type*} [Category* D] {S : D}
    [CartesianMonoidalCategory (Over S)] (G X : Over S) [MonObj G] [ModObj G X] :
    IsIso (ModObj.leftSMul G X) ↔ IsKernelPair X.hom γ[G, X].left (snd G X).left := by
  have H : IsPullback (fst X X).left (snd X X).left X.hom X.hom :=
    Over.isPullback_of_binaryFan_isLimit _ (tensorProductIsBinaryProduct X X)
  have h₁ : (ModObj.leftSMul G X).left ≫ (fst X X).left = γ[G, X].left := by
    rw [← Over.comp_left, ModObj.leftSMul_fst]
  have h₂ : (ModObj.leftSMul G X).left ≫ (snd X X).left = (snd G X).left := by
    rw [← Over.comp_left, ModObj.leftSMul_snd]
  refine ⟨fun _ ↦ H.of_iso (asIso (ModObj.leftSMul G X).left).symm (.refl _) (.refl _) (.refl _)
    (by simp [← h₁]) (by simp [← h₂]) (by simp) (by simp), fun h ↦ ?_⟩
  -- On underlying objects `(g, x) ↦ (g • x, x)` is the comparison of the two fibre products.
  have : IsIso (ModObj.leftSMul G X).left := by
    rw [show (ModObj.leftSMul G X).left = (h.isoIsPullback _ _ H).hom from
      H.hom_ext (by simp [h₁]) (by simp [h₂])]
    infer_instance
  exact Over.isIso_of_isIso_left _

namespace ModObj

variable [IsIso (leftSMul G X)]

/-- The inverse of `(g, x) ↦ (g • x, x)` keeps the second component. -/
@[reassoc (attr := simp)]
theorem inv_leftSMul_snd : inv (leftSMul G X) ≫ snd G X = snd X X := by
  rw [IsIso.inv_comp_eq, leftSMul_snd]

variable (X) in
/-- The **difference morphism** of a pseudo-torsor `X` under `G`, an action for which
`(g, x) ↦ (g • x, x)` is an isomorphism: it sends `(x, y)` to the unique `g` with `g • x = y`
(`TauCeti.ModObj.eq_lift_diff_iff`). It is defined without a point of `X`, which need not
exist. -/
noncomputable def diff : X ⊗ X ⟶ G :=
  lift (snd X X) (fst X X) ≫ inv (leftSMul G X) ≫ fst G X

/-- The inverse of `(g, x) ↦ (g • x, x)` sends `(y, x)` to `(diff (x, y), x)`. -/
theorem lift_comp_inv_leftSMul {T : C} (x y : T ⟶ X) :
    lift y x ≫ inv (leftSMul G X) = lift (lift x y ≫ diff G X) x := by
  ext
  · simp only [diff, comp_lift_assoc, lift_snd, lift_fst, Category.assoc]
  · simp

/-- **The difference acts as a translation**: `diff (x, y) • x = y`. -/
@[simp]
theorem lift_diff_smul {T : C} (x y : T ⟶ X) : (lift x y ≫ diff G X) • x = y := by
  rw [← lift_leftSMul_eq_lift_iff, ← lift_comp_inv_leftSMul, Category.assoc, IsIso.inv_hom_id,
    Category.comp_id]

/-- The difference `diff (x, y)` is the unique `m` with `m • x = y`. -/
theorem eq_lift_diff_iff {T : C} (x y : T ⟶ X) (m : T ⟶ G) :
    m = lift x y ≫ diff G X ↔ m • x = y :=
  ⟨fun h ↦ h ▸ lift_diff_smul G x y, fun h ↦
    ((isIso_leftSMul_iff (M := G) (X := X)).1 ‹_› T x y).unique h (lift_diff_smul G x y)⟩

/-- The difference of a translate: `diff (x, m • x) = m`. -/
@[simp]
theorem lift_smul_diff {T : C} (x : T ⟶ X) (m : T ⟶ G) : lift x (m • x) ≫ diff G X = m :=
  ((eq_lift_diff_iff G x _ m).2 rfl).symm

/-- The difference of a point with itself is the unit: `diff (x, x) = 1`. -/
@[simp]
theorem lift_self_diff {T : C} (x : T ⟶ X) : lift x x ≫ diff G X = 1 :=
  ((eq_lift_diff_iff G x x 1).2 (one_smul _ x)).symm

/-- Differences compose: `diff (y, z) * diff (x, y) = diff (x, z)`. -/
@[simp]
theorem lift_diff_mul_lift_diff {T : C} (x y z : T ⟶ X) :
    (lift y z ≫ diff G X) * (lift x y ≫ diff G X) = lift x z ≫ diff G X := by
  rw [eq_lift_diff_iff, SemigroupAction.mul_smul, lift_diff_smul, lift_diff_smul]

/-- **A change of origin is a translation.** A point `β : T ⟶ X` of a pseudo-torsor identifies
the points of `X` over `T` with those of `G`, by `x ↦ diff (β, x)`, with inverse `m ↦ m • β`.
These bijections are compatible with base change along `g : T' ⟶ T` when `β` is replaced by
`g ≫ β` (`TauCeti.ModObj.diffEquiv_comp`). -/
@[expose, simps]
noncomputable def diffEquiv {T : C} (β : T ⟶ X) : (T ⟶ X) ≃ (T ⟶ G) where
  toFun x := lift β x ≫ diff G X
  invFun m := m • β
  left_inv x := lift_diff_smul G β x
  right_inv m := lift_smul_diff G β m

/-- The change of origin commutes with base change: `diffEquiv (g ≫ β) (g ≫ x)` is the base
change `g ≫ diffEquiv β x`. -/
theorem diffEquiv_comp {T T' : C} (g : T' ⟶ T) (β x : T ⟶ X) :
    diffEquiv G (g ≫ β) (g ≫ x) = g ≫ diffEquiv G β x := by
  rw [diffEquiv_apply, diffEquiv_apply, comp_lift_assoc]

end ModObj

/-- **A global point trivialises a pseudo-torsor**: for an action of `G` on `X` for which
`(g, x) ↦ (g • x, x)` is an isomorphism, the orbit morphism `g ↦ g • x` of a global point `x` is
an isomorphism `G ≅ X`. On points it is the inverse of the change of origin
`TauCeti.ModObj.diffEquiv`. -/
instance isIso_orbitMap [IsIso (ModObj.leftSMul G X)] (x : 𝟙_ C ⟶ X) :
    IsIso (orbitMap G x) := by
  rw [isIso_iff_yoneda_map_bijective]
  intro T
  convert (ModObj.diffEquiv G (toUnit T ≫ x)).symm.bijective using 1
  ext g
  exact comp_orbitMap G g x

/-- For a monoid acting on itself by multiplication, the orbit morphism of a global point of an
acted-on object is equivariant. The self-action is any `ModObj G G` whose action morphism is the
multiplication, such as `ModObj.regular G`. -/
theorem isModHom_orbitMap [ModObj G G] (h : γ[G,G] = μ[G]) (x : 𝟙_ C ⟶ X) :
    IsModHom G (orbitMap G x) where
  smul_hom := by rw [h, mul_orbitMap, selfLeftAction_actionHomRight]

end Monoid

/-! ### Points of the action groupoid

A point `(g, x)` of `G ⊗ X` is regarded as an arrow from `x` to `g • x`. -/

section ActionGroupoid

variable {G X T : C}

namespace ModObj

/-- The point `(h * g, x)` of `G ⊗ X`, for `f = (g, x)` and `f' = (h, y)`. If `y = g • x`, it is the
composite of `f` followed by `f'` in the action groupoid. -/
@[to_additive AddModObj.actionComp
/-- The point `(h + g, x)` of `G ⊗ X`, for `f = (g, x)` and `f' = (h, y)`. If `y = g +ᵥ x`, it is
the composite of `f` followed by `f'` in the action groupoid. -/]
abbrev actionComp [MonObj G] (f f' : T ⟶ G ⊗ X) : T ⟶ G ⊗ X :=
  lift ((f' ≫ fst G X) * (f ≫ fst G X)) (f ≫ snd G X)

/-- The morphism `x ↦ (1, x)`, which gives the identities of the action groupoid. -/
@[to_additive AddModObj.actionUnit
/-- The morphism `x ↦ (0, x)`, which gives the identities of the action groupoid. -/]
abbrev actionUnit (G X : C) [MonObj G] : X ⟶ G ⊗ X :=
  lift 1 (𝟙 X)

section Monoid

variable [MonObj G] [ModObj G X]

/-- The composite of `f` followed by `f'` has the same target as `f'`. -/
@[to_additive AddModObj.actionComp_vadd
/-- The composite of `f` followed by `f'` has the same target as `f'`. -/]
theorem actionComp_smul (f f' : T ⟶ G ⊗ X) (h : f ≫ γ[G,X] = f' ≫ snd G X) :
    actionComp f f' ≫ γ[G,X] = f' ≫ γ[G,X] := by
  rw [comp_smul_eq_fst_smul_snd, lift_fst, lift_snd, SemigroupAction.mul_smul,
    ← comp_smul_eq_fst_smul_snd f, h, ← comp_smul_eq_fst_smul_snd]

omit [ModObj G X] in
/-- Composition of points of the action groupoid is associative. -/
@[to_additive AddModObj.actionComp_assoc
/-- Composition of points of the action groupoid is associative. -/]
theorem actionComp_assoc (f f' f'' : T ⟶ G ⊗ X) :
    actionComp (actionComp f f') f'' = actionComp f (actionComp f' f'') := by
  simp only [actionComp, lift_fst, lift_snd, _root_.mul_assoc]

omit [ModObj G X] in
/-- Composition of points of the action groupoid commutes with base change. -/
@[to_additive AddModObj.comp_actionComp
/-- Composition of points of the action groupoid commutes with base change. -/]
theorem comp_actionComp {T' : C} (k : T' ⟶ T) (f f' : T ⟶ G ⊗ X) :
    k ≫ actionComp f f' = actionComp (k ≫ f) (k ≫ f') := by
  simp only [actionComp, comp_lift, MonObj.comp_mul, Category.assoc]

/-- The target of the identity of `x` is `x`. -/
@[to_additive AddModObj.actionUnit_vadd /-- The target of the identity of `x` is `x`. -/]
theorem actionUnit_smul : actionUnit G X ≫ γ[G,X] = 𝟙 X := by
  rw [comp_smul_eq_fst_smul_snd, lift_fst, lift_snd, MulAction.one_smul]

omit [ModObj G X] in
/-- The identity of the source of `f` followed by `f` is `f`. -/
@[to_additive AddModObj.actionUnit_actionComp
/-- The identity of the source of `f` followed by `f` is `f`. -/]
theorem actionUnit_actionComp (f : T ⟶ G ⊗ X) :
    actionComp ((f ≫ snd G X) ≫ actionUnit G X) f = f := by
  ext <;> simp [MonObj.comp_one]

/-- `f` followed by the identity of its target is `f`. -/
@[to_additive AddModObj.actionComp_actionUnit
/-- `f` followed by the identity of its target is `f`. -/]
theorem actionComp_actionUnit (f : T ⟶ G ⊗ X) :
    actionComp f ((f ≫ γ[G,X]) ≫ actionUnit G X) = f := by
  ext <;> simp [MonObj.comp_one]

end Monoid

section Group

variable [GrpObj G] [ModObj G X]

/-- The morphism `(g, x) ↦ (g⁻¹, g • x)`, which gives the inverses of the action groupoid. -/
@[to_additive AddModObj.actionInv
/-- The morphism `(g, x) ↦ (-g, g +ᵥ x)`, which gives the inverses of the action groupoid. -/]
abbrev actionInv (G X : C) [GrpObj G] [ModObj G X] : G ⊗ X ⟶ G ⊗ X :=
  lift (fst G X)⁻¹ γ[G,X]

/-- The target of the inverse of `(g, x)` is `x`. -/
@[to_additive AddModObj.actionInv_vadd /-- The target of the inverse of `(g, x)` is `x`. -/]
theorem actionInv_smul : actionInv G X ≫ γ[G,X] = snd G X := by
  have h := comp_smul_eq_fst_smul_snd (𝟙 (G ⊗ X))
  simp only [Category.id_comp] at h
  rw [comp_smul_eq_fst_smul_snd, lift_fst, lift_snd, h, inv_smul_smul]

/-- `f` followed by its inverse is the identity of its source. -/
@[to_additive AddModObj.actionComp_actionInv
/-- `f` followed by its inverse is the identity of its source. -/]
theorem actionComp_actionInv (f : T ⟶ G ⊗ X) :
    actionComp f (f ≫ actionInv G X) = (f ≫ snd G X) ≫ actionUnit G X := by
  ext <;> simp [MonObj.comp_one, GrpObj.comp_inv]

/-- The inverse of `f` followed by `f` is the identity of the target of `f`. -/
@[to_additive AddModObj.actionInv_actionComp
/-- The inverse of `f` followed by `f` is the identity of the target of `f`. -/]
theorem actionInv_actionComp (f : T ⟶ G ⊗ X) :
    actionComp (f ≫ actionInv G X) f = (f ≫ γ[G,X]) ≫ actionUnit G X := by
  ext <;> simp [MonObj.comp_one, GrpObj.comp_inv]

end Group

end ModObj

end ActionGroupoid

variable {G X Y : C} [GrpObj G] [ModObj G X] [ModObj G Y]

namespace ModObj

/-- The difference is antisymmetric: `diff (x, y)⁻¹ = diff (y, x)`. -/
theorem inv_lift_diff [IsIso (leftSMul G X)] {T : C} (x y : T ⟶ X) :
    (lift x y ≫ diff G X)⁻¹ = lift y x ≫ diff G X := by
  refine (eq_lift_diff_iff G y x _).2 ?_
  have h := lift_diff_smul G x y
  calc (lift x y ≫ diff G X)⁻¹ • y = (lift x y ≫ diff G X)⁻¹ • (lift x y ≫ diff G X) • x := by
        rw [h]
    _ = x := inv_smul_smul _ _

/-- For a group acting on itself by left multiplication, the difference of `x` and `y` is
`y * x⁻¹`. The action is any `ModObj G G` whose action morphism is the multiplication, such as
`ModObj.regular G`. -/
theorem lift_diff_eq_mul_inv [ModObj G G] [IsIso (leftSMul G G)] (h : γ[G,G] = μ[G]) {T : C}
    (x y : T ⟶ G) : lift x y ≫ diff G G = y * x⁻¹ :=
  ((eq_lift_diff_iff G x y _).2 (by rw [Hom.smul_def, h, ← Hom.mul_def, inv_mul_cancel_right])).symm

variable (G) in
/-- The left action of a group object `G` on itself by right translation, `g • x = x * g⁻¹`
(`TauCeti.ModObj.rightRegular_smul`). -/
@[instance_reducible]
def rightRegular : ModObj G G where
  smul := snd G G * (fst G G)⁻¹
  one_smul := by
    simp [MonObj.comp_mul, GrpObj.comp_inv, MonObj.one_eq_one, MonObj.comp_one, leftUnitor_hom]
  mul_smul := by
    simp [MonObj.comp_mul, GrpObj.comp_inv, MonObj.mul_eq_mul, _root_.mul_assoc]

variable (G) in
/-- The action morphism of the action by right translation is `(g, x) ↦ x * g⁻¹`. -/
@[simp]
theorem rightRegular_smul :
    letI := rightRegular G
    γ[G,G] = snd G G * (fst G G)⁻¹ :=
  (rfl)

/-- On points, the action by right translation takes `(g, x)` to `x * g⁻¹`. The action is written
through its action morphism because `g • x` denotes the product `g * x` of the monoid `T ⟶ G`. -/
theorem lift_rightRegular_smul {T : C} (g x : T ⟶ G) :
    letI := rightRegular G
    lift g x ≫ γ[G,G] = x * g⁻¹ := by
  rw [rightRegular_smul, MonObj.comp_mul, GrpObj.comp_inv, lift_snd, lift_fst]

/-- For a homomorphism `f : K ⟶ G` from a monoid object to a group object, the restriction to `K`
of the action of `G` on itself by right translation is `(k, x) ↦ x * f(k)⁻¹`. -/
theorem scalarRestriction_rightRegular_smul {K : C} [MonObj K] (f : K ⟶ G) [IsMonHom f] :
    letI := rightRegular G
    letI := Mod.scalarRestriction f G
    γ[K,G] = snd K G * (fst K G ≫ f)⁻¹ := by
  let := rightRegular G
  rw [Mod.scalarRestriction_smul, selfLeftAction_actionHomLeft, rightRegular_smul,
    MonObj.comp_mul, GrpObj.comp_inv, whiskerRight_fst, whiskerRight_snd]

/-- For the restriction along `f : K ⟶ G` of the action of `G` on itself by right translation, a
point `k` of `K` sends `x` to `x * f(k)⁻¹`. -/
theorem smul_scalarRestriction_rightRegular {K : C} [MonObj K] (f : K ⟶ G) [IsMonHom f]
    {T : C} (k : T ⟶ K) (x : T ⟶ G) :
    letI := rightRegular G
    letI := Mod.scalarRestriction f G
    k • x = x * (k ≫ f)⁻¹ := by
  let := rightRegular G
  let := Mod.scalarRestriction f G
  rw [Hom.smul_def, scalarRestriction_rightRegular_smul, MonObj.comp_mul, GrpObj.comp_inv,
    lift_snd, lift_fst_assoc]

/-- The two-sided action of a monoid object `K` on a group object `G` through two homomorphisms
`f₁ f₂ : K ⟶ G`, on points `k • x = f₁(k) * x * f₂(k)⁻¹` (`TauCeti.ModObj.smul_twoSided`). -/
@[instance_reducible]
def twoSided {K : C} [MonObj K] (f₁ f₂ : K ⟶ G) [IsMonHom f₁] [IsMonHom f₂] : ModObj K G where
  smul := (fst K G ≫ f₁) * snd K G * (fst K G ≫ f₂)⁻¹
  one_smul := by
    simp [MonObj.comp_mul, GrpObj.comp_inv, MonObj.one_eq_one, MonObj.comp_one, leftUnitor_hom]
  mul_smul := by
    simp [MonObj.comp_mul, MonObj.mul_comp, GrpObj.comp_inv, MonObj.mul_eq_mul,
      _root_.mul_assoc]

/-- The action morphism of the two-sided action is `(k, x) ↦ f₁(k) * x * f₂(k)⁻¹`. -/
@[simp]
theorem twoSided_smul {K : C} [MonObj K] (f₁ f₂ : K ⟶ G) [IsMonHom f₁] [IsMonHom f₂] :
    letI := twoSided f₁ f₂
    γ[K,G] = (fst K G ≫ f₁) * snd K G * (fst K G ≫ f₂)⁻¹ :=
  (rfl)

/-- On points, the two-sided action through `f₁` and `f₂` takes `(k, x)` to
`f₁(k) * x * f₂(k)⁻¹`. -/
theorem smul_twoSided {K : C} [MonObj K] (f₁ f₂ : K ⟶ G) [IsMonHom f₁] [IsMonHom f₂]
    {T : C} (k : T ⟶ K) (x : T ⟶ G) :
    letI := twoSided f₁ f₂
    k • x = (k ≫ f₁) * x * (k ≫ f₂)⁻¹ := by
  let := twoSided f₁ f₂
  rw [Hom.smul_def, twoSided_smul]
  simp only [MonObj.comp_mul, GrpObj.comp_inv, lift_snd, lift_fst_assoc]

end ModObj

/-- Translation of an acted-on object by a global group point. -/
noncomputable def translation (X : C) [ModObj G X] (g : 𝟙_ C ⟶ G) : X ≅ X where
  hom := (toUnit X ≫ g) • 𝟙 X
  inv := (toUnit X ≫ g⁻¹) • 𝟙 X
  hom_inv_id := by simp [comp_smul, ← SemigroupAction.mul_smul, ← MonObj.comp_mul]
  inv_hom_id := by simp [comp_smul, ← SemigroupAction.mul_smul, ← MonObj.comp_mul]

/-- Translation acts on points by the native test-object action. -/
@[reassoc (attr := simp)]
theorem comp_translation_hom {T : C} (x : T ⟶ X) (g : 𝟙_ C ⟶ G) :
    x ≫ (translation X g).hom = (toUnit T ≫ g) • x := by
  simp [translation, comp_smul]

/-- Inverse translation acts by the inverse group point. -/
@[reassoc (attr := simp)]
theorem comp_translation_inv {T : C} (x : T ⟶ X) (g : 𝟙_ C ⟶ G) :
    x ≫ (translation X g).inv = (toUnit T ≫ g⁻¹) • x := by
  simp [translation, comp_smul]

/-- Translation by the identity is the identity isomorphism. -/
@[simp]
theorem translation_one : translation X (1 : 𝟙_ C ⟶ G) = Iso.refl X := by
  apply Iso.ext
  simp [translation, MonObj.comp_one]

/-- Translation by a product composes translations in action order. -/
@[simp]
theorem translation_mul (g h : 𝟙_ C ⟶ G) :
    translation X (g * h) = translation X h ≪≫ translation X g := by
  apply Iso.ext
  simp [translation, comp_smul, MonObj.comp_mul, SemigroupAction.mul_smul]

/-- Translation by the inverse point is the inverse translation isomorphism. -/
@[simp]
theorem translation_inv (g : 𝟙_ C ⟶ G) :
    translation X g⁻¹ = (translation X g).symm := by
  apply Iso.ext
  rfl

/-- Equivariant morphisms intertwine translations. -/
@[reassoc]
theorem translation_hom_comp (g : 𝟙_ C ⟶ G) (f : X ⟶ Y) [IsModHom G f] :
    (translation X g).hom ≫ f = f ≫ (translation Y g).hom := by
  simp [translation, IsModHom.map_smul, comp_smul]

/-- For the action restricted along a homomorphism `f : K ⟶ G` of group objects, translation by a
global point `g` of `K` is translation by its image `g ≫ f`. -/
@[simp low]
theorem translation_scalarRestriction {K : C} [GrpObj K] (f : K ⟶ G) [IsMonHom f]
    (g : 𝟙_ C ⟶ K) :
    letI := Mod.scalarRestriction f X
    translation X g = translation X (g ≫ f) := by
  let := Mod.scalarRestriction f X
  apply Iso.ext
  simp [translation, Hom.smul_def, Mod.scalarRestriction_smul, lift_whiskerRight_assoc]

/-- The orbit morphism intertwines left translation with the action on its target. -/
@[reassoc]
theorem leftTranslation_hom_orbitMap (g : 𝟙_ C ⟶ G) (x : 𝟙_ C ⟶ X) :
    (TauCeti.leftTranslation g).hom ≫ orbitMap G x =
      orbitMap G x ≫ (translation X g).hom := by
  simp [TauCeti.leftTranslation_hom, TauCeti.MonObj.mulLeft_def, comp_smul,
    SemigroupAction.mul_smul, orbitMap]

/-- Moving the base point of an orbit morphism amounts to right multiplication on the group.
The order of multiplication matters for a noncommutative group. -/
theorem orbitMap_smul (g : 𝟙_ C ⟶ G) (x : 𝟙_ C ⟶ X) :
    orbitMap G (g • x) = (GrpObj.mulRight g).hom ≫ orbitMap G x := by
  simp [orbitMap, ← Hom.mul_def, comp_smul, SemigroupAction.mul_smul]

end TauCeti

namespace CategoryTheory.MorphismProperty

/-- Let a monoid object `G` act on `X` in a slice category `Over S` with a cartesian monoidal
structure, such that `(g, x) ↦ (g • x, x)` is an isomorphism `G ⊗ X ≅ X ⊗ X`. Let `P` be a property
of morphisms that is stable under base change and descends along morphisms with `Q`. If `X` has a
point over some `Z` whose structure morphism `Z ⟶ S` has `Q`, and `G ⟶ S` has `P`, then `X ⟶ S`
has `P`. -/
theorem of_isIso_leftSMul {C : Type*} [Category* C] {P Q : MorphismProperty C}
    [P.IsStableUnderBaseChange] [P.DescendsAlong Q] {S : C} [CartesianMonoidalCategory (Over S)]
    {G X Z : Over S} [MonObj G] [ModObj G X] [IsIso (ModObj.leftSMul G X)] (x : Z ⟶ X)
    (hZ : Q Z.hom) (hG : P G.hom) : P X.hom := by
  have : P.RespectsIso := IsStableUnderBaseChange.respectsIso
  have hpb (Y : Over S) : IsPullback (fst Y Z).left (snd Y Z).left Y.hom Z.hom :=
    Over.isPullback_of_binaryFan_isLimit _ (tensorProductIsBinaryProduct Y Z)
  -- The base changes of `X` and `G` to `Z` are isomorphic over `Z`, by `(g, z) ↦ (g • x z, z)`.
  have := TauCeti.isIso_lift_smul_snd_of_isIso_leftSMul (G := G) x
  refine of_isPullback_of_descendsAlong (hpb X).flip hZ ?_
  rw [← P.cancel_left_of_respectsIso (lift (fst G Z • (snd G Z ≫ x)) (snd G Z)).left,
    ← Over.comp_left, lift_snd]
  exact P.of_isPullback (hpb G) hG

/-- Let a group object `G` act on `X` in a slice category `Over S` with a cartesian monoidal
structure. Let `P` be a property of morphisms that is stable under base change and descends along
morphisms with `Q`, where `Q` is stable under base change too. If the global points `x` and `y` of
`X` are translates of each other by a point of `G` over some `Z` whose structure morphism `Z ⟶ S`
has `Q`, and the orbit morphism of `y` has `P`, then the orbit morphism of `x` has `P`. -/
theorem orbitMap_left_of_smul_eq {C : Type*} [Category* C] {P Q : MorphismProperty C}
    [P.IsStableUnderBaseChange] [Q.IsStableUnderBaseChange] [P.DescendsAlong Q] {S : C}
    [CartesianMonoidalCategory (Over S)] {G X Z : Over S} [GrpObj G] [ModObj G X]
    {x y : 𝟙_ (Over S) ⟶ X} (g : Z ⟶ G) (hg : g • (toUnit Z ≫ y) = toUnit Z ≫ x)
    (hZ : Q Z.hom) (hy : P (TauCeti.orbitMap G y).left) : P (TauCeti.orbitMap G x).left := by
  have : P.RespectsIso := IsStableUnderBaseChange.respectsIso
  have hpb (f : G ⟶ X) : IsPullback (fst G Z).left (f ▷ Z).left f.left (fst X Z).left :=
    (TauCeti.isPullback_fst_whiskerRight f Z).map (Over.forget S)
  -- Over `Z`, the two orbit morphisms differ by right multiplication by `g`.
  let a : G ⊗ Z ⟶ G ⊗ Z := lift (fst G Z * (snd G Z ≫ g)) (snd G Z)
  let b : G ⊗ Z ⟶ G ⊗ Z := lift (fst G Z * (snd G Z ≫ g)⁻¹) (snd G Z)
  have : IsIso a := ⟨b, by ext1 <;> simp [a, b, comp_mul, GrpObj.comp_inv],
    by ext1 <;> simp [a, b, comp_mul]⟩
  have hab : a ≫ (TauCeti.orbitMap G y ▷ Z) = TauCeti.orbitMap G x ▷ Z := by
    ext1
    · have h : (snd G Z ≫ g) • (toUnit (G ⊗ Z) ≫ y) = toUnit (G ⊗ Z) ≫ x := by
        rw [toUnit_unique (toUnit (G ⊗ Z)) (snd G Z ≫ toUnit Z), Category.assoc, ← comp_smul, hg,
          Category.assoc]
      rw [Category.assoc, whiskerRight_fst, whiskerRight_fst, TauCeti.comp_orbitMap,
        TauCeti.comp_orbitMap, comp_smul, lift_fst, ← Category.assoc,
        toUnit_unique (a ≫ toUnit _) (toUnit _), SemigroupAction.mul_smul, h]
    · simp [a]
  refine of_isPullback_of_descendsAlong (hpb _).flip (Q.of_isPullback
    (Over.isPullback_of_binaryFan_isLimit _ (tensorProductIsBinaryProduct X Z)).flip hZ) ?_
  rw [← hab, Over.comp_left, P.cancel_left_of_respectsIso]
  exact P.of_isPullback (hpb _) hy

end CategoryTheory.MorphismProperty

namespace CategoryTheory.Functor

open scoped Obj

variable {C D : Type*} [Category C] [Category D]
  [CartesianMonoidalCategory C] [CartesianMonoidalCategory D]
  (F : C ⥤ D) [F.Monoidal] (G X : C) [MonObj G] [ModObj G X]

/-- A monoidal functor between cartesian categories preserves orbit morphisms, with
the base point transported by its unit comparison. -/
theorem map_orbitMap (x : 𝟙_ C ⟶ X) :
    letI := F.modObjObj G X
    F.map (TauCeti.orbitMap G x) =
      TauCeti.orbitMap (F.obj G) (LaxMonoidal.ε F ≫ F.map x) := by
  let := F.modObjObj G X
  simp only [TauCeti.orbitMap, Hom.smul_def, modObjObj_smul]
  rw [Monoidal.toUnit_ε_assoc, ← F.map_comp, ← F.map_id G,
    Monoidal.lift_μ_assoc, ← F.map_comp]

end CategoryTheory.Functor
