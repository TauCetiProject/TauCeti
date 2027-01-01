/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Basic

/-!
# Translation by a point of a group object

Let `G` be a monoid object in a cartesian monoidal category `C`. A global point
`x : 𝟙_ C ⟶ G` acts on `G` by left multiplication `y ↦ x * y`. In terms of points with values in
an object `Y`, it sends `f : Y ⟶ G` to the product of the constant point `toUnit Y ≫ x` and `f`.
When `G` is a group object, this left translation is an automorphism of `G`, with inverse the
translation by `x⁻¹`, and a homomorphism of group objects `i : H ⟶ G` intertwines translation by
`x` on `H` with translation by `x ≫ i` on `G`.

For a group scheme `G` over `S`, these are the translations of `G` by its `S`-points, which move
closed subschemes of `G` around; a closed subgroup scheme is stable under translation by its own
points.

More generally, a point `φ : Y ⟶ G` with values in an object `Y` acts on `G ⊗ Y`, the base change
of `G` to `Y`, by `(g, y) ↦ (φ y * g, y)`. For a group scheme `G` over `S` and a scheme `Y` over
`S`, this is left translation of `G ×_S Y` over `Y` by the `Y`-point of `G ×_S Y` given by `φ`; it
moves points of `G` that are not defined over the base, such as the tautological point `Y = G`,
`φ = 𝟙 G`.

Finally, a morphism `c : X ⟶ G` to a monoid object gives the **universal shift**
`G ⊗ X ⟶ G ⊗ G`, `(y, x) ↦ (y, y * c x)`, over the first factor `G`. With `c = 1` it is the
diagonal shift `(y, x) ↦ (y, y)`. It commutes with a monoidal functor `F` through the product
comparison maps, with `F.obj G` carrying the image monoid structure. Its second component,
`(y, x) ↦ y * c x`, is **translation along** `c`, the morphism `G ⊗ X ⟶ G` that together with the
first projection relates `y` to its translates by points of `X`.

## Main definitions

* `TauCeti.MonObj.mulLeft x`: left multiplication by `x` on a monoid object, as a morphism
  `G ⟶ G`.
* `TauCeti.leftTranslation x`: left translation by `x`, as an isomorphism `G ≅ G`.
* `TauCeti.leftTranslationHom`: left translation, as a group homomorphism from the global points
  of `G` to `Aut G`; it is injective (`TauCeti.leftTranslationHom_injective`).
* `TauCeti.leftTranslationProd φ`: left translation by a point `φ : Y ⟶ G`, as an isomorphism
  `G ⊗ Y ≅ G ⊗ Y`.
* `TauCeti.rightTranslationProd φ`: right translation by a point `φ : Y ⟶ G`, as an isomorphism
  `G ⊗ Y ≅ G ⊗ Y`.
* `TauCeti.GrpObj.universalShift c`: the morphism `(y, x) ↦ (y, y * c x)`.
* `TauCeti.rightTranslationAlong c`: the morphism `(y, x) ↦ y * c x`.

## Main results

* `TauCeti.MonObj.comp_mulLeft`: left multiplication by `x` sends a point `f` to `x * f`.
* `TauCeti.MonObj.mulLeft_comp_mulLeft`: left multiplication by `x` and then by `y` is left
  multiplication by `y * x`.
* `TauCeti.MonObj.mulLeft_comp`: a homomorphism `i` intertwines left multiplication by `x` with
  left multiplication by `x ≫ i`.
* `TauCeti.comp_leftTranslation_hom`: translation by `x` sends a point `f` to `x * f`.
* `TauCeti.one_comp_leftTranslation_hom` and `TauCeti.leftTranslation_hom_eq_id_iff`: translation
  by `x` sends `1` to `x`, so it is the identity morphism if and only if `x = 1`.
* `TauCeti.leftTranslation_hom_comp`: a homomorphism `i` intertwines translation by `x` with
  translation by `x ≫ i`.
* `TauCeti.exists_comp_leftTranslation_hom_left_eq_iff`: over a base `S`, a point `p` factors
  through the translate of a morphism `f` by `x` if and only if `x⁻¹ * p` factors through `f`.
* `TauCeti.lift_comp_leftTranslationProd_hom`: translation by `φ` sends a point `(a, b)` of
  `G ⊗ Y` to `((b ≫ φ) * a, b)`.
* `TauCeti.leftTranslationProd_hom_comp_whiskerRight`: a homomorphism `i` intertwines translation
  by `φ` with translation by `φ ≫ i`.
* `TauCeti.rightTranslationProd_hom_comp_whiskerRight`: the corresponding compatibility for
  right translation.
* `TauCeti.GrpObj.lift_comp_universalShift`: the universal shift on points with values in an
  object.
* `TauCeti.GrpObj.isPullback_universalShift`: for a group object, the universal shift of `c` is the
  base change of `c` along `(y, z) ↦ y⁻¹ * z`.
* `TauCeti.GrpObj.map_universalShift_comp_prodComparison`: compatibility with monoidal functors.
* `TauCeti.comp_rightTranslationAlong` and `TauCeti.lift_comp_rightTranslationAlong`: right
  translation along `c` on points with values in an object; it sends `(y, x)` to `y * c x`.
* `TauCeti.rightTranslationAlong_comp_of_comp_eq_one`: a homomorphism that kills `c` is constant
  along translations by `c`.
* `CategoryTheory.Functor.map_rightTranslationAlong`: compatibility of translation along `c` with
  monoidal functors.

## References

* X. Yuan, *Arithmetic bigness and a uniform Bogomolov-type result*, arXiv:2108.05625v4, §4.6.2,
  for the universal shift.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj

namespace TauCeti

universe u v

namespace MonObj

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] {G : C} [MonObj G]

/-- **Left multiplication** `y ↦ x * y` on a monoid object `G` by a global point
`x : 𝟙_ C ⟶ G`: the product of the constant point `x` and the identity of `G`. -/
noncomputable def mulLeft (x : 𝟙_ C ⟶ G) : G ⟶ G :=
  (toUnit G ≫ x) * 𝟙 G

/-- Left multiplication by `x` is the product of the constant point `x` and the identity of
`G`. -/
theorem mulLeft_def (x : 𝟙_ C ⟶ G) : mulLeft x = (toUnit G ≫ x) * 𝟙 G :=
  (rfl)

/-- Left multiplication by `x` sends a point `f : Y ⟶ G` to `x * f`. -/
@[reassoc (attr := simp)]
theorem comp_mulLeft {Y : C} (f : Y ⟶ G) (x : 𝟙_ C ⟶ G) :
    f ≫ mulLeft x = (toUnit Y ≫ x) * f := by
  simp [mulLeft_def, CategoryTheory.MonObj.comp_mul]

/-- Left multiplication by the identity point is the identity morphism. -/
@[simp]
theorem mulLeft_one : mulLeft (1 : 𝟙_ C ⟶ G) = 𝟙 G := by
  simp [mulLeft_def, CategoryTheory.MonObj.comp_one]

/-- Multiplying on the left first by `x` and then by `y` is left multiplication by `y * x`. -/
@[reassoc]
theorem mulLeft_comp_mulLeft (x y : 𝟙_ C ⟶ G) : mulLeft x ≫ mulLeft y = mulLeft (y * x) := by
  simp [mulLeft_def, CategoryTheory.MonObj.comp_mul, _root_.mul_assoc]

/-- A homomorphism of monoid objects `i : H ⟶ G` intertwines left multiplication by a point `x`
of `H` with left multiplication by its image `x ≫ i`. -/
@[reassoc]
theorem mulLeft_comp {H : C} [MonObj H] (i : H ⟶ G) [IsMonHom i] (x : 𝟙_ C ⟶ H) :
    mulLeft x ≫ i = i ≫ mulLeft (x ≫ i) := by
  simp [mulLeft_def, CategoryTheory.MonObj.mul_comp, CategoryTheory.MonObj.comp_mul]

end MonObj

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] {G : C} [GrpObj G]

/-- **Left translation** `y ↦ x * y` on a group object `G` by a global point `x : 𝟙_ C ⟶ G`, as an
automorphism of `G`. Its inverse is the translation by `x⁻¹`. -/
noncomputable def leftTranslation (x : 𝟙_ C ⟶ G) : G ≅ G where
  hom := MonObj.mulLeft x
  inv := MonObj.mulLeft x⁻¹
  hom_inv_id := by rw [MonObj.mulLeft_comp_mulLeft, inv_mul_cancel, MonObj.mulLeft_one]
  inv_hom_id := by rw [MonObj.mulLeft_comp_mulLeft, mul_inv_cancel, MonObj.mulLeft_one]

/-- Translation by `x` is left multiplication by `x`. -/
theorem leftTranslation_hom (x : 𝟙_ C ⟶ G) : (leftTranslation x).hom = MonObj.mulLeft x :=
  (rfl)

/-- The inverse of translation by `x` is translation by `x⁻¹`. -/
@[simp]
theorem leftTranslation_inv (x : 𝟙_ C ⟶ G) : (leftTranslation x).inv = (leftTranslation x⁻¹).hom :=
  (rfl)

/-- Translation by `x` sends a point `f : Y ⟶ G` to `x * f`. -/
@[reassoc (attr := simp)]
theorem comp_leftTranslation_hom {Y : C} (f : Y ⟶ G) (x : 𝟙_ C ⟶ G) :
    f ≫ (leftTranslation x).hom = (toUnit Y ≫ x) * f :=
  MonObj.comp_mulLeft f x

/-- Right translation by a global point acts by multiplication by the corresponding
constant point. -/
@[reassoc (attr := simp↓)]
theorem comp_mulRight_hom {Y : C} (a : Y ⟶ G) (b : 𝟙_ C ⟶ G) :
    a ≫ (GrpObj.mulRight b).hom = a * (toUnit Y ≫ b) := by
  simp [GrpObj.mulRight_hom, comp_lift_assoc, Hom.mul_def]

/-- Left translation of a global point by another agrees with right translation of the latter
by the former. -/
theorem comp_leftTranslation_hom_eq_comp_mulRight (a b : 𝟙_ C ⟶ G) :
    b ≫ (leftTranslation a).hom = a ≫ (GrpObj.mulRight b).hom := by
  simp only [comp_leftTranslation_hom, comp_mulRight_hom, toUnit_unit, Category.id_comp]

/-- Left translation by the identity point is the identity morphism. -/
@[simp]
theorem leftTranslation_one_hom : (leftTranslation (1 : 𝟙_ C ⟶ G)).hom = 𝟙 G :=
  MonObj.mulLeft_one

/-- Left translation by `x` sends the identity point to `x`. Not `@[simp]`: `simp` already
reduces the left-hand side via `comp_leftTranslation_hom`, `toUnit_unit`, and `mul_one`. -/
@[reassoc]
theorem one_comp_leftTranslation_hom (x : 𝟙_ C ⟶ G) :
    (1 : 𝟙_ C ⟶ G) ≫ (leftTranslation x).hom = x := by
  rw [comp_leftTranslation_hom, toUnit_unit, Category.id_comp, _root_.mul_one]

/-- Left translation by `x` is the identity morphism if and only if `x = 1`. -/
@[simp]
theorem leftTranslation_hom_eq_id_iff {x : 𝟙_ C ⟶ G} :
    (leftTranslation x).hom = 𝟙 G ↔ x = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, leftTranslation_one_hom]⟩
  simpa only [one_comp_leftTranslation_hom, Category.comp_id] using
    congrArg ((1 : 𝟙_ C ⟶ G) ≫ ·) h

/-- Translating first by `x` and then by `y` is translation by `y * x`. -/
@[reassoc]
theorem leftTranslation_hom_comp_leftTranslation_hom (x y : 𝟙_ C ⟶ G) :
    (leftTranslation x).hom ≫ (leftTranslation y).hom = (leftTranslation (y * x)).hom :=
  MonObj.mulLeft_comp_mulLeft x y

/-- The power of left translation by a point is left translation by the corresponding power. -/
theorem leftTranslation_hom_pow (x : 𝟙_ C ⟶ G) (n : ℕ) :
    End.of (leftTranslation x).hom ^ n = End.of (leftTranslation (x ^ n)).hom := by
  induction n with
  | zero =>
    apply End.ext
    rw [pow_zero, End.one_asHom, pow_zero, leftTranslation_one_hom]
  | succ n ih =>
    apply End.ext
    rw [pow_succ, ih, End.mul_asHom, leftTranslation_hom_comp_leftTranslation_hom, pow_succ]

/-- **Left translation as a group homomorphism** from the global points of `G` to the automorphisms
of `G`: translation by `x * y` is translation by `y` followed by translation by `x`. -/
noncomputable def leftTranslationHom : (𝟙_ C ⟶ G) →* Aut G where
  toFun x := .of (leftTranslation x)
  map_one' := Aut.ext (Iso.ext leftTranslation_one_hom)
  map_mul' x y := Aut.ext (Iso.ext (leftTranslation_hom_comp_leftTranslation_hom y x).symm)

/-- The automorphism `leftTranslationHom x` is the translation by `x`. -/
@[simp]
theorem leftTranslationHom_apply_asIso (x : 𝟙_ C ⟶ G) :
    (leftTranslationHom x).asIso = leftTranslation x := by
  unfold leftTranslationHom
  rfl

/-- Distinct global points give distinct translations: translation by `x` sends the unit point to
`x`. -/
theorem leftTranslationHom_injective : Function.Injective (leftTranslationHom (G := G)) :=
  fun x y h ↦ by simpa using congrArg (fun a : Aut G ↦ (1 : 𝟙_ C ⟶ G) ≫ a.asIso.hom) h

/-- A homomorphism of group objects `i : H ⟶ G` intertwines translation by a point `x` of `H` with
translation by its image `x ≫ i`. -/
theorem leftTranslation_hom_comp {H : C} [GrpObj H] (i : H ⟶ G) [IsMonHom i] (x : 𝟙_ C ⟶ H) :
    (leftTranslation x).hom ≫ i = i ≫ (leftTranslation (x ≫ i)).hom :=
  MonObj.mulLeft_comp i x

/-- **Factorization through a translate**: let `G` be a group object over `S`, and `f : X ⟶ G` a
morphism of the underlying objects. A `T`-point `p` of `G` factors through the translate of `f` by a
global point `x` exactly when `x⁻¹ * p` factors through `f`. -/
theorem exists_comp_leftTranslation_hom_left_eq_iff {C : Type*} [Category* C] {S : C}
    [CartesianMonoidalCategory (Over S)] {G T : Over S} [GrpObj G] {X : C}
    (f : X ⟶ G.left) (x : 𝟙_ (Over S) ⟶ G) (p : T ⟶ G) :
    (∃ q : T.left ⟶ X, q ≫ f ≫ (leftTranslation x).hom.left = p.left) ↔
      ∃ q : T.left ⟶ X, q ≫ f = ((toUnit T ≫ x)⁻¹ * p).left := by
  have h : ((toUnit T ≫ x)⁻¹ * p).left ≫ (leftTranslation x).hom.left = p.left := by
    rw [← Over.comp_left, comp_leftTranslation_hom, mul_inv_cancel_left]
  simp only [← h, ← Category.assoc, cancel_mono]

/-! ### Translation by a point with values in an object -/

section Along

variable {H G : C} [MonObj G] (i : H ⟶ G)

/-- **Right translation along** a morphism `i : H ⟶ G` into a monoid object: the map `G ⊗ H ⟶ G`,
`(x, c) ↦ x * i c` (`TauCeti.lift_comp_rightTranslationAlong`), the second component of
`TauCeti.GrpObj.universalShift i` (`TauCeti.GrpObj.universalShift_snd`). With the first projection
it forms the translation relation of `i`. -/
noncomputable def rightTranslationAlong : G ⊗ H ⟶ G :=
  fst G H * (snd G H ≫ i)

/-- Right translation along `i` multiplies the first projection by the image of the second
projection under `i`. -/
theorem rightTranslationAlong_def : rightTranslationAlong i = fst G H * (snd G H ≫ i) := (rfl)

/-- Translation along the trivial morphism is the first projection. -/
@[simp]
theorem rightTranslationAlong_one : rightTranslationAlong (1 : H ⟶ G) = fst G H := by
  simp [rightTranslationAlong_def]

/-- Composing with translation along `i` multiplies the first component by the image of the second
component under `i`. -/
@[reassoc (attr := simp)]
theorem comp_rightTranslationAlong {T : C} (f : T ⟶ G ⊗ H) :
    f ≫ rightTranslationAlong i = (f ≫ fst G H) * (f ≫ snd G H ≫ i) := by
  rw [rightTranslationAlong_def, MonObj.comp_mul]

/-- Translation along `i` sends a point `(x, c)` of `G ⊗ H` to `x * i c`. -/
@[reassoc]
theorem lift_comp_rightTranslationAlong {T : C} (x : T ⟶ G) (c : T ⟶ H) :
    lift x c ≫ rightTranslationAlong i = x * (c ≫ i) := by
  simp

/-- A homomorphism of monoid objects that kills `i` is constant along translations by `i`. -/
@[reassoc]
theorem rightTranslationAlong_comp_of_comp_eq_one {G' : C} [MonObj G'] (φ : G ⟶ G') [IsMonHom φ]
    (h : i ≫ φ = 1) : rightTranslationAlong i ≫ φ = fst G H ≫ φ := by
  rw [rightTranslationAlong_def, MonObj.mul_comp, Category.assoc, h, MonObj.comp_one,
    _root_.mul_one]

/-- If a morphism `p` out of a monoid object is constant along right translations by `i`, then `p`
sends `i` to the image of the unit. The target needs no group law. -/
@[reassoc]
theorem comp_eq_toUnit_comp_one_of_rightTranslationAlong_comp_eq {Q : C} (p : G ⟶ Q)
    (h : rightTranslationAlong i ≫ p = fst G H ≫ p) : i ≫ p = toUnit H ≫ η[G] ≫ p := by
  -- evaluate at the points `(1, c)`
  have h₁ := lift (1 : H ⟶ G) (𝟙 H) ≫= h
  rw [lift_comp_rightTranslationAlong_assoc, lift_fst_assoc, _root_.one_mul, Category.id_comp] at h₁
  rw [h₁, Hom.one_def, Category.assoc]

end Along

section Prod

variable {Y : C}

/-- **Left translation by a point with values in `Y`.** For a point `φ : Y ⟶ G`, the automorphism
`(g, y) ↦ (φ y * g, y)` of `G ⊗ Y`, the base change of `G` to `Y`. Its inverse is the translation
by `φ⁻¹`. -/
noncomputable def leftTranslationProd (φ : Y ⟶ G) : G ⊗ Y ≅ G ⊗ Y where
  hom := lift ((snd G Y ≫ φ) * fst G Y) (snd G Y)
  inv := lift ((snd G Y ≫ φ⁻¹) * fst G Y) (snd G Y)
  hom_inv_id := by ext <;> simp [MonObj.comp_mul, GrpObj.comp_inv, ← _root_.mul_assoc]
  inv_hom_id := by ext <;> simp [MonObj.comp_mul, GrpObj.comp_inv, ← _root_.mul_assoc]

/-- Translation by `φ` is `(g, y) ↦ (φ y * g, y)`. -/
theorem leftTranslationProd_hom (φ : Y ⟶ G) :
    (leftTranslationProd φ).hom = lift ((snd G Y ≫ φ) * fst G Y) (snd G Y) :=
  (rfl)

/-- The inverse of translation by `φ` is translation by `φ⁻¹`. -/
@[simp]
theorem leftTranslationProd_inv (φ : Y ⟶ G) :
    (leftTranslationProd φ).inv = (leftTranslationProd φ⁻¹).hom :=
  (rfl)

/-- Translation by `φ` sends a point `(a, b)` of `G ⊗ Y` to `((b ≫ φ) * a, b)`. -/
@[reassoc (attr := simp)]
theorem lift_comp_leftTranslationProd_hom {Z : C} (a : Z ⟶ G) (b : Z ⟶ Y) (φ : Y ⟶ G) :
    lift a b ≫ (leftTranslationProd φ).hom = lift ((b ≫ φ) * a) b := by
  simp [leftTranslationProd_hom, MonObj.comp_mul]

/-- The first component of the translate of `(g, y)` by `φ` is `φ y * g`. -/
@[reassoc (attr := simp)]
theorem leftTranslationProd_hom_fst (φ : Y ⟶ G) :
    (leftTranslationProd φ).hom ≫ fst G Y = (snd G Y ≫ φ) * fst G Y := by
  simp [leftTranslationProd_hom]

/-- Translation by `φ` lies over `Y`. -/
@[reassoc (attr := simp)]
theorem leftTranslationProd_hom_snd (φ : Y ⟶ G) :
    (leftTranslationProd φ).hom ≫ snd G Y = snd G Y := by
  simp [leftTranslationProd_hom]

/-- A homomorphism of group objects `i : G ⟶ H` intertwines translation by a point `φ` of `G` with
translation by its image `φ ≫ i`. -/
@[reassoc]
theorem leftTranslationProd_hom_comp_whiskerRight {H : C} [GrpObj H] (i : G ⟶ H) [IsMonHom i]
    (φ : Y ⟶ G) :
    (leftTranslationProd φ).hom ≫ i ▷ Y = i ▷ Y ≫ (leftTranslationProd (φ ≫ i)).hom := by
  ext <;> simp [leftTranslationProd_hom, MonObj.mul_comp, MonObj.comp_mul]

/-- Right translation by `φ : Y ⟶ G` acts on `G ⊗ Y` by `(g, y) ↦ (g * φ y, y)`.
Its inverse is translation by `φ⁻¹`. -/
noncomputable def rightTranslationProd (φ : Y ⟶ G) : G ⊗ Y ≅ G ⊗ Y where
  hom := lift (fst G Y * (snd G Y ≫ φ)) (snd G Y)
  inv := lift (fst G Y * (snd G Y ≫ φ⁻¹)) (snd G Y)
  hom_inv_id := by ext <;> simp [MonObj.comp_mul, GrpObj.comp_inv, _root_.mul_assoc]
  inv_hom_id := by ext <;> simp [MonObj.comp_mul, GrpObj.comp_inv, _root_.mul_assoc]

/-- Right translation by `φ` is `(g, y) ↦ (g * φ y, y)`. -/
theorem rightTranslationProd_hom (φ : Y ⟶ G) :
    (rightTranslationProd φ).hom = lift (fst G Y * (snd G Y ≫ φ)) (snd G Y) :=
  (rfl)

/-- The inverse of right translation by `φ` is right translation by `φ⁻¹`. -/
@[simp]
theorem rightTranslationProd_inv (φ : Y ⟶ G) :
    (rightTranslationProd φ).inv = (rightTranslationProd φ⁻¹).hom :=
  (rfl)

/-- Right translation by `φ` sends a point `(a, b)` to `(a * (b ≫ φ), b)`. -/
@[reassoc (attr := simp)]
theorem lift_comp_rightTranslationProd_hom {Z : C} (a : Z ⟶ G) (b : Z ⟶ Y) (φ : Y ⟶ G) :
    lift a b ≫ (rightTranslationProd φ).hom = lift (a * (b ≫ φ)) b := by
  simp [rightTranslationProd_hom, MonObj.comp_mul]

/-- The first component of right translation by `φ` is translation along `φ`, `(g, y) ↦ g * φ y`. -/
@[reassoc (attr := simp)]
theorem rightTranslationProd_hom_fst (φ : Y ⟶ G) :
    (rightTranslationProd φ).hom ≫ fst G Y = rightTranslationAlong φ := by
  simp [rightTranslationProd_hom, rightTranslationAlong_def]

/-- Right translation by `φ` lies over `Y`. -/
@[reassoc (attr := simp)]
theorem rightTranslationProd_hom_snd (φ : Y ⟶ G) :
    (rightTranslationProd φ).hom ≫ snd G Y = snd G Y := by
  simp [rightTranslationProd_hom]

/-- A homomorphism of group objects `i : G ⟶ H` intertwines right translation by a point `φ`
of `G` with right translation by its image `φ ≫ i`. -/
@[reassoc]
theorem rightTranslationProd_hom_comp_whiskerRight {H : C} [GrpObj H] (i : G ⟶ H) [IsMonHom i]
    (φ : Y ⟶ G) :
    (rightTranslationProd φ).hom ≫ i ▷ Y = i ▷ Y ≫ (rightTranslationProd (φ ≫ i)).hom := by
  ext <;> simp [rightTranslationProd_hom, MonObj.mul_comp, MonObj.comp_mul]

/-- Multiplication by a point with values in `Y` is the first component of its right
translation automorphism. -/
theorem rightTranslationProd_hom_fst_eq_whiskerLeft_mul (φ : Y ⟶ G) :
    (rightTranslationProd φ).hom ≫ fst G Y = (G ◁ φ) ≫ μ[G] := by
  simp only [rightTranslationProd_hom_fst, rightTranslationAlong_def, Hom.mul_def,
    ← lift_whiskerLeft_assoc, lift_fst_snd, Category.id_comp]

end Prod

end TauCeti

/-! ### The universal shift -/

namespace TauCeti.GrpObj

universe u u' v v'

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] {X G : C} [MonObj G]

/-- The **universal shift** of a morphism `c : X ⟶ G` to a monoid object: the morphism
`G ⊗ X ⟶ G ⊗ G` sending `(y, x)` to `(y, y * c x)` (`lift_comp_universalShift`). It is a morphism
over the first factor `G` (`universalShift_fst`). -/
noncomputable def universalShift (c : X ⟶ G) : G ⊗ X ⟶ G ⊗ G :=
  lift (fst G X) (fst G X * snd G X ≫ c)

/-- The universal shift keeps the first factor. -/
@[reassoc (attr := simp)]
theorem universalShift_fst (c : X ⟶ G) : universalShift c ≫ fst G G = fst G X := by
  simp [universalShift]

/-- The second coordinate of the universal shift is translation along `c`, `(y, x) ↦ y * c x`. -/
@[reassoc (attr := simp)]
theorem universalShift_snd (c : X ⟶ G) :
    universalShift c ≫ snd G G = rightTranslationAlong c := by
  simp [universalShift, rightTranslationAlong_def]

/-- The universal shift sends a pair of points `(y, x)` to `(y, y * c x)`. -/
@[reassoc (attr := simp)]
theorem lift_comp_universalShift {T : C} (y : T ⟶ G) (x : T ⟶ X) (c : X ⟶ G) :
    lift y x ≫ universalShift c = lift y (y * x ≫ c) := by
  ext <;> simp

/-- For a group object `G`, the universal shift `(y, x) ↦ (y, y * c x)` is the base change of `c`
along `(y, z) ↦ y⁻¹ * z`. So it has every property of `c` that is stable under base change. -/
theorem isPullback_universalShift {G : C} [GrpObj G] (c : X ⟶ G) :
    IsPullback (universalShift c) (snd G X) ((fst G G)⁻¹ * snd G G) c := by
  refine IsPullback.mk' ?_ (fun T f g h₁ h₂ ↦ ?_) fun T a b hab ↦ ⟨lift (a ≫ fst G G) b, ?_, ?_⟩
  · simp [MonObj.comp_mul, GrpObj.comp_inv, rightTranslationAlong_def]
  · exact CartesianMonoidalCategory.hom_ext _ _ (by simpa using h₁ =≫ fst G G) h₂
  · rw [lift_comp_universalShift, ← hab]
    ext <;> simp [MonObj.comp_mul, GrpObj.comp_inv]
  · exact lift_snd _ _

/-- The universal shift of the trivial morphism is the diagonal shift `(y, x) ↦ (y, y)`. -/
@[simp]
theorem universalShift_one : universalShift (1 : X ⟶ G) = lift (fst G X) (fst G X) := by
  simp [universalShift]

open scoped CategoryTheory.Obj in
/-- A monoidal functor commutes with the universal shift through the product comparison maps,
where `F.obj G` carries the image monoid structure. -/
@[reassoc]
theorem map_universalShift_comp_prodComparison {D : Type u'} [Category.{v'} D]
    [CartesianMonoidalCategory D] (F : C ⥤ D) [F.Monoidal] (c : X ⟶ G) :
    F.map (universalShift c) ≫ prodComparison F G G =
      prodComparison F G X ≫ universalShift (F.map c) := by
  rw [universalShift, Functor.map_lift_prodComparison]
  ext <;> simp [Functor.map_mul]

end TauCeti.GrpObj

namespace CategoryTheory.Functor

open TauCeti

open scoped Obj in
/-- A monoidal functor carries right translation along `c` to right translation along `F.map c`,
through the product comparison map, where `F.obj G` carries the image monoid structure. -/
@[reassoc]
theorem map_rightTranslationAlong {C D : Type*} [Category C] [CartesianMonoidalCategory C]
    [Category D] [CartesianMonoidalCategory D] (F : C ⥤ D) [F.Monoidal] {X G : C} [MonObj G]
    (c : X ⟶ G) :
    F.map (rightTranslationAlong c) = prodComparison F G X ≫ rightTranslationAlong (F.map c) := by
  simp [rightTranslationAlong_def, Functor.map_mul, MonObj.comp_mul]

end CategoryTheory.Functor
