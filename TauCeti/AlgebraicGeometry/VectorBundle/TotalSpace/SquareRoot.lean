/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace.Tensor

/-!
# The scheme of square roots of a section of `E ⊗ E`

Let `E` be a finite locally free sheaf on a scheme `X` and `b : X ⟶ 𝕍(E ⊗ E)` a section of the
geometric total space of `E ⊗ E` over `X`. The *scheme of square roots of `b`* is the closed
subscheme

`Y_b = {t ∈ 𝕍(E) | t ⊗ t = b} ⊆ 𝕍(E)`,

the equalizer over `X` of the squaring map `t ↦ t ⊗ t` of
`TauCeti.AlgebraicGeometry.totalSpaceSquare` and the constant map with value `b`. For a scheme
`q : T ⟶ X` over `X`, morphisms `T ⟶ Y_b` over `X` are the sections `s : 𝒪_T ⟶ q^* E` whose tensor
square `s ⊗ s` is the pullback of `b` (`squareRootScheme.homEquiv`).

When `E = A` is a line bundle this is the double cover of `X` defined by `A` and `b`, the
cyclic cover of degree two of Barth–Hulek–Peters–Van de Ven: classically, over an open of `X` on
which `A` is trivialised by a generator, `b` becomes a function `f` and `Y_b` is the spectrum of
`𝒪[t] ⧸ (t² - f)`, a cover of degree two branched along the zero locus of `b`, whose structure
sheaf is `𝒪 ⊕ A⁻¹` with multiplication given by `b`. Double covers of this kind model the
degree-two maps of surfaces to the plane, such as the double-plane models of Enriques surfaces.

Negation `t ↦ -t` of the vector bundle preserves `Y_b`, since `(-t) ⊗ (-t) = t ⊗ t`; it is the
deck involution `squareRootScheme.neg` of the double cover, acting on points by `s ↦ -s`
(`squareRootScheme.homEquiv_comp_neg`).

Since `𝕍(E ⊗ E)` is affine, hence separated, over `X`, the inclusion `Y_b ⟶ 𝕍(E)` is a closed
immersion (`squareRootScheme.isClosedImmersion_ι_left`), and `Y_b` is affine over `X`
(`squareRootScheme.isAffineHom_hom`).

## Main declarations

* `TauCeti.AlgebraicGeometry.squareRootScheme E b`: the scheme `Y_b` over `X`;
* `TauCeti.AlgebraicGeometry.squareRootScheme.ι`: its inclusion into `𝕍(E)`, with
  `squareRootScheme.ι_comp_totalSpaceSquare` saying that its points square to `b`;
* `TauCeti.AlgebraicGeometry.squareRootScheme.homEquiv`: points of `Y_b` are square roots of `b`
  in the sections of `q^* E`;
* `TauCeti.AlgebraicGeometry.squareRootScheme.negIso`: the deck involution `t ↦ -t`;
* `TauCeti.AlgebraicGeometry.squareRootScheme.map` and
  `TauCeti.AlgebraicGeometry.squareRootScheme.mapIso`: functoriality in the vector bundle, carrying
  square roots of `b` to square roots of its image under `a ⊗ a`, compatibly with the deck
  involutions (`squareRootScheme.map_comp_neg`).

## References

* W. Barth, K. Hulek, C. Peters, A. Van de Ven, *Compact Complex Surfaces*, 2nd ed., Section I.17
  (cyclic coverings defined by a line bundle and a section of a tensor power).
* I. Dolgachev, *A brief introduction to Enriques surfaces*, Section 4 (the degree-two map to the
  plane of an Enriques surface).
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AddMonObj

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry FiniteLocallyFreeSheaf

universe u

noncomputable section

variable {X : Scheme.{u}} (E : FiniteLocallyFreeSheaf X)
  (b : 𝟙_ (Over X) ⟶ (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj (E ⊗ E)))

/-- **The scheme of square roots of a section of `E ⊗ E`.** For a section `b` of `𝕍(E ⊗ E)` over
`X`, the subscheme `{t | t ⊗ t = b}` of `𝕍(E)`, the equalizer over `X` of the squaring map and the
constant map with value `b`. For a line bundle `E` it is the double cover of `X` defined by `b`. -/
def squareRootScheme : Over X :=
  equalizer (totalSpaceSquare E) (toUnit _ ≫ b)

namespace squareRootScheme

/-- The inclusion of the scheme of square roots of `b` into the total space `𝕍(E)`. -/
def ι : squareRootScheme E b ⟶
    (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj E) :=
  equalizer.ι _ _

/-- The points of the scheme of square roots of `b` square to `b`. -/
@[reassoc]
theorem ι_comp_totalSpaceSquare : ι E b ≫ totalSpaceSquare E = toUnit _ ≫ b :=
  (equalizer.condition (totalSpaceSquare E) (toUnit _ ≫ b)).trans
    (by rw [← Category.assoc, comp_toUnit]; exact congrArg (· ≫ b) (toUnit_unique _ _))

/-- Two points of the scheme of square roots of `b` agree if their images in `𝕍(E)` agree. -/
@[ext]
theorem hom_ext {T : Over X} {y y' : T ⟶ squareRootScheme E b} (h : y ≫ ι E b = y' ≫ ι E b) :
    y = y' :=
  equalizer.hom_ext h

/-- The point of the scheme of square roots of `b` given by a point `t` of `𝕍(E)` with
`t ⊗ t = b`. -/
def lift {T : Over X}
    (t : T ⟶ (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj E))
    (ht : t ≫ totalSpaceSquare E = toUnit _ ≫ b) : T ⟶ squareRootScheme E b :=
  equalizer.lift t (by rw [ht, ← Category.assoc, comp_toUnit])

@[reassoc (attr := simp)]
theorem lift_ι {T : Over X}
    (t : T ⟶ (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj E))
    (ht : t ≫ totalSpaceSquare E = toUnit _ ≫ b) : lift E b t ht ≫ ι E b = t :=
  equalizer.lift_ι _ _

/-- **Points of the scheme of square roots are square roots of sections.** For a scheme
`q : T ⟶ X` over `X`, morphisms `T ⟶ Y_b` over `X` correspond to the sections `s : 𝒪_T ⟶ q^* E`
whose tensor square `𝒪_T ≅ 𝒪_T ⊗ 𝒪_T ⟶ q^* E ⊗ q^* E` is the section of `q^* E ⊗ q^* E` given by
the point `T ⟶ X ⟶ 𝕍(E ⊗ E)` of `b`. -/
def homEquiv (T : Over X) :
    (T ⟶ squareRootScheme E b) ≃
      {s : 𝟙_ T.left.Modules ⟶ (Scheme.Modules.pullback T.hom).obj E.obj //
        (λ_ _).inv ≫ (s ⊗ₘ s) = totalSpaceTensorHomEquiv E E T (toUnit T ≫ b)} where
  toFun y := ⟨totalSpaceHomEquiv E T (y ≫ ι E b), by
    rw [← totalSpaceTensorHomEquiv_comp_totalSpaceSquare, Category.assoc,
      ι_comp_totalSpaceSquare, ← Category.assoc, comp_toUnit]⟩
  invFun s := lift E b ((totalSpaceHomEquiv E T).symm s) (by
    apply (totalSpaceTensorHomEquiv E E T).injective
    rw [totalSpaceTensorHomEquiv_comp_totalSpaceSquare, Equiv.apply_symm_apply, s.property])
  left_inv y := hom_ext E b (by simp)
  right_inv s := Subtype.ext (by simp)

/-- The section of a point of the scheme of square roots is the section of its image in `𝕍(E)`. -/
@[simp]
theorem coe_homEquiv_apply {T : Over X} (y : T ⟶ squareRootScheme E b) :
    (homEquiv E b T y : 𝟙_ T.left.Modules ⟶ (Scheme.Modules.pullback T.hom).obj E.obj) =
      totalSpaceHomEquiv E T (y ≫ ι E b) :=
  (rfl)

/-- The image in `𝕍(E)` of the point of a square root `s` is the point of `s`. -/
@[simp]
theorem homEquiv_symm_apply_ι {T : Over X}
    (s : {s : 𝟙_ T.left.Modules ⟶ (Scheme.Modules.pullback T.hom).obj E.obj //
      (λ_ _).inv ≫ (s ⊗ₘ s) = totalSpaceTensorHomEquiv E E T (toUnit T ≫ b)}) :
    (homEquiv E b T).symm s ≫ ι E b = (totalSpaceHomEquiv E T).symm s := by
  simp only [homEquiv, Equiv.coe_fn_symm_mk, lift_ι]

/-! ### The deck involution -/

/-- **The deck involution** `t ↦ -t` of the scheme of square roots of `b`, the restriction of the
negation of the vector bundle `𝕍(E)`, which preserves square roots since `(-t) ⊗ (-t) = t ⊗ t`. -/
def neg : squareRootScheme E b ⟶ squareRootScheme E b :=
  lift E b (-ι E b) (by rw [neg_comp_totalSpaceSquare, ι_comp_totalSpaceSquare])

@[reassoc (attr := simp)]
theorem neg_ι : neg E b ≫ ι E b = -ι E b :=
  lift_ι _ _ _ _

/-- The deck involution is an involution. -/
@[reassoc (attr := simp)]
theorem neg_comp_neg : neg E b ≫ neg E b = 𝟙 _ :=
  hom_ext E b (by rw [Category.assoc, neg_ι, AddGrpObj.comp_neg, neg_ι, _root_.neg_neg,
    Category.id_comp])

/-- The deck involution `t ↦ -t` as an automorphism of the scheme of square roots of `b`. -/
def negIso : squareRootScheme E b ≅ squareRootScheme E b where
  hom := neg E b
  inv := neg E b
  hom_inv_id := neg_comp_neg E b
  inv_hom_id := neg_comp_neg E b

@[simp]
theorem negIso_hom : (negIso E b).hom = neg E b :=
  (rfl)

@[simp]
theorem negIso_inv : (negIso E b).inv = neg E b :=
  (rfl)

/-- **The deck involution acts on points by negation**: the square root of the point `y ≫ neg` is
the negative of the square root of `y`. -/
theorem homEquiv_comp_neg {T : Over X} (y : T ⟶ squareRootScheme E b) :
    (homEquiv E b T (y ≫ neg E b) :
        𝟙_ T.left.Modules ⟶ (Scheme.Modules.pullback T.hom).obj E.obj) =
      -(homEquiv E b T y : 𝟙_ T.left.Modules ⟶ (Scheme.Modules.pullback T.hom).obj E.obj) := by
  rw [coe_homEquiv_apply, coe_homEquiv_apply, Category.assoc, neg_ι, AddGrpObj.comp_neg,
    ← totalSpaceHomAddEquiv_apply, map_neg, totalSpaceHomAddEquiv_apply]

/-! ### Functoriality in the vector bundle -/

section Map

variable {E b} {F G : FiniteLocallyFreeSheaf X}
  {b' : 𝟙_ (Over X) ⟶ (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj (F ⊗ F))}
  {b'' : 𝟙_ (Over X) ⟶ (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj (G ⊗ G))}

/-- A morphism `a : E ⟶ F` of vector bundles carries the square roots of `b` to square roots of
its image `(a ⊗ a)(b)`, given here as `b'`. -/
def map (a : E ⟶ F)
    (hb : b ≫ (MorphismProperty.Over.forget _ _ X).map ((totalSpaceScheme X).map (a ⊗ₘ a)) = b') :
    squareRootScheme E b ⟶ squareRootScheme F b' :=
  lift F b' (ι E b ≫ (MorphismProperty.Over.forget _ _ X).map ((totalSpaceScheme X).map a)) (by
    rw [Category.assoc, totalSpaceScheme_map_comp_totalSpaceSquare,
      ι_comp_totalSpaceSquare_assoc, hb])

@[reassoc (attr := simp)]
theorem map_ι (a : E ⟶ F)
    (hb : b ≫ (MorphismProperty.Over.forget _ _ X).map ((totalSpaceScheme X).map (a ⊗ₘ a)) = b') :
    map a hb ≫ ι F b' =
      ι E b ≫ (MorphismProperty.Over.forget _ _ X).map ((totalSpaceScheme X).map a) :=
  lift_ι _ _ _ _

@[simp]
theorem map_id
    (hb : b ≫ (MorphismProperty.Over.forget _ _ X).map ((totalSpaceScheme X).map (𝟙 E ⊗ₘ 𝟙 E)) =
      b) :
    map (𝟙 E) hb = 𝟙 _ :=
  hom_ext E b (by
    rw [map_ι, Category.id_comp, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
      Category.comp_id])

theorem map_comp (a : E ⟶ F) (a' : F ⟶ G)
    (hb : b ≫ (MorphismProperty.Over.forget _ _ X).map ((totalSpaceScheme X).map (a ⊗ₘ a)) = b')
    (hb' : b' ≫ (MorphismProperty.Over.forget _ _ X).map ((totalSpaceScheme X).map (a' ⊗ₘ a')) =
      b'')
    (hb'' : b ≫ (MorphismProperty.Over.forget _ _ X).map
      ((totalSpaceScheme X).map ((a ≫ a') ⊗ₘ (a ≫ a'))) = b'') :
    map a hb ≫ map a' hb' = map (a ≫ a') hb'' :=
  hom_ext G b'' (by
    rw [Category.assoc, map_ι, map_ι_assoc, map_ι, Functor.map_comp, Functor.map_comp])

/-- The section `b'` that is the image of `b` under `a ⊗ a`, for an isomorphism `a`, is carried
back to `b` by `a⁻¹ ⊗ a⁻¹`. -/
theorem comp_map_inv_tensorHom_inv (a : E ≅ F)
    (hb : b ≫ (MorphismProperty.Over.forget _ _ X).map ((totalSpaceScheme X).map (a.hom ⊗ₘ a.hom)) =
      b') :
    b' ≫ (MorphismProperty.Over.forget _ _ X).map ((totalSpaceScheme X).map (a.inv ⊗ₘ a.inv)) =
      b := by
  rw [← hb, Category.assoc]
  exact (congrArg (b ≫ ·)
    (Iso.hom_inv_id_map (F := totalSpaceScheme X ⋙ MorphismProperty.Over.forget _ _ X)
      (tensorIso a a))).trans
    (Category.comp_id b)

/-- An isomorphism `a : E ≅ F` of vector bundles identifies the square roots of `b` with those of
its image `(a ⊗ a)(b)`, given here as `b'`. -/
def mapIso (a : E ≅ F)
    (hb : b ≫ (MorphismProperty.Over.forget _ _ X).map ((totalSpaceScheme X).map (a.hom ⊗ₘ a.hom)) =
      b') :
    squareRootScheme E b ≅ squareRootScheme F b' where
  hom := map a.hom hb
  inv := map a.inv (comp_map_inv_tensorHom_inv a hb)
  hom_inv_id := hom_ext E b (by
    rw [Category.assoc, map_ι, map_ι_assoc, ← Functor.map_comp, ← Functor.map_comp, a.hom_inv_id,
      CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.comp_id,
      Category.id_comp])
  inv_hom_id := hom_ext F b' (by
    rw [Category.assoc, map_ι, map_ι_assoc, ← Functor.map_comp, ← Functor.map_comp, a.inv_hom_id,
      CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.comp_id,
      Category.id_comp])

@[simp]
theorem mapIso_hom (a : E ≅ F)
    (hb : b ≫ (MorphismProperty.Over.forget _ _ X).map ((totalSpaceScheme X).map (a.hom ⊗ₘ a.hom)) =
      b') :
    (mapIso a hb).hom = map a.hom hb :=
  (rfl)

@[simp]
theorem mapIso_inv (a : E ≅ F)
    (hb : b ≫ (MorphismProperty.Over.forget _ _ X).map ((totalSpaceScheme X).map (a.hom ⊗ₘ a.hom)) =
      b') :
    (mapIso a hb).inv = map a.inv (comp_map_inv_tensorHom_inv a hb) :=
  (rfl)

/-- **The maps induced by morphisms of vector bundles commute with the deck involutions**, since
the maps of total spaces are additive. -/
@[reassoc]
theorem map_comp_neg (a : E ⟶ F)
    (hb : b ≫ (MorphismProperty.Over.forget _ _ X).map ((totalSpaceScheme X).map (a ⊗ₘ a)) = b') :
    map a hb ≫ neg F b' = neg E b ≫ map a hb :=
  hom_ext F b' (by
    rw [Category.assoc, neg_ι, AddGrpObj.comp_neg, map_ι, Category.assoc, map_ι, neg_ι_assoc,
      AddGrpObj.neg_comp])

end Map

/-! ### Geometry of the scheme of square roots -/

/-- The scheme of square roots of `b` is a closed subscheme of the total space `𝕍(E)`: the
equalizer of two maps into `𝕍(E ⊗ E)`, which is separated over `X`. -/
instance isClosedImmersion_ι_left : IsClosedImmersion (ι E b).left :=
  have : IsAffineHom ((MorphismProperty.Over.forget _ _ X).obj
      ((totalSpaceScheme X).obj (E ⊗ E))).hom := ((totalSpaceScheme X).obj (E ⊗ E)).prop
  isClosedImmersion_equalizer_ι_left _ _

/-- The scheme of square roots of `b` is affine over `X`. -/
instance isAffineHom_hom : IsAffineHom (squareRootScheme E b).hom := by
  have : IsAffineHom ((MorphismProperty.Over.forget _ _ X).obj
      ((totalSpaceScheme X).obj E)).hom := ((totalSpaceScheme X).obj E).prop
  rw [← Over.w (ι E b)]
  infer_instance

end squareRootScheme

end

end TauCeti.AlgebraicGeometry
