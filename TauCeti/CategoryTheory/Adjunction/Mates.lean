/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.CategoryTheory.Localization.Bousfield

/-!
# Mates and conjugates

`CategoryTheory.mateEquiv_adjunction_id` is the case of the mate bijection
`CategoryTheory.mateEquiv` in which both adjunctions are identity adjunctions: a two-square
between the identity functors of the source and target category is its own mate.  Use it to
normalize a mate that has been routed through the identity functors, so a computation about
such a square can be read back on the square itself.

The internal-Hom comparison of a monoidal functor is one such computation: at the tensor unit
the left unitor identifies the unit with left tensoring by the unit, and the mate that remains
is taken between the two tensor--Hom adjunctions.

A mate is determined by its unit equation on components, and also by its counit equation:
`CategoryTheory.Adjunction.mateEquiv_eq_iff_unit` and
`CategoryTheory.Adjunction.mateEquiv_eq_iff_counit`. Neither needs the square or the
transformations to be invertible, so they apply where the `_compat` variants below, stated for the
mate of a natural isomorphism, do not. `CategoryTheory.Adjunction.conjugateEquiv_eq_mateEquiv` and
`CategoryTheory.Adjunction.conjugateEquiv_symm_eq_mateEquiv_symm` record Mathlib's definition of
`CategoryTheory.conjugateEquiv` as the mate for identity side functors composed with the unitors,
so a statement about conjugates reduces to one about mates without unfolding `Iso.homCongr` or the
equivalence itself.

`CategoryTheory.Adjunction.homEquiv_conjugateEquiv` transposes a morphism across two adjunctions
whose left adjoints are compared by a natural transformation `α`: transposing along the first
adjunction and then applying the conjugate of `α` is transposing `α` followed by the morphism along
the second.
It computes transposes along an adjunction whose left adjoint is only known up to a comparison
with another left adjoint, such as a composite of pullback functors.

Let `P ⊣ Q` be adjunctions indexed by morphisms, with conjugate comparisons of the identity left
and right adjoints with identity functors, and of composite left and right adjoints with the left
and right adjoints of a composite. A family of endofunctors `W` with comparisons
`W ⋙ P ⟶ P ⋙ W` then respects the comparisons of the left adjoints as soon as the mate
comparisons `Q ⋙ W ⟶ W ⋙ Q` respect those of the right adjoints. This is how coherence of
comparisons with pullback is deduced from coherence with pushforward, for example for exterior
and symmetric powers of modules over schemes, where the pullback comparison is defined as the
mate of the pushforward comparison.

Both coherence statements are instances of
`CategoryTheory.Adjunction.whiskerLeft_eq_whiskerRight_iff_mateEquiv`: a square whiskered on its
left side agrees with a square whiskered on its right side exactly when their mates, whiskered on
the top and the bottom by the conjugate transformations, agree.

`CategoryTheory.Adjunction.isIso_mateEquiv_symm` gives invertibility of the inverse mate of an
invertible two-square when `adj₁.unit` and `adj₂.counit` are isomorphisms.
`CategoryTheory.Adjunction.isIso_mateEquiv_symm_of_isEquivalence` says that an invertible
two-square `R₁ ⋙ G ⟶ H ⋙ R₂` of right adjoints has an invertible inverse mate when `G` and `H`
are equivalences. Mating it once more along `G` and `H` makes it a conjugate, by
`CategoryTheory.iterated_mateEquiv_conjugateEquiv_symm`. For instance, an isomorphism of direct
image functors across equivalences of sites gives an isomorphism of the corresponding inverse
image functors, whose unit compatibility is `CategoryTheory.unit_mateEquiv_symm`.

`CategoryTheory.Adjunction.isIso_mateEquiv_app_iff_mem_essImage` treats the mate `R₁ ⋙ G ⟶ H ⋙ R₂`
of a two-square `G ⋙ L₂ ⟶ L₁ ⋙ H` with invertible components, when `G` is full and `H` is fully
faithful:
its component at `d` is invertible exactly when `R₂.obj (H.obj d)` lies in the essential image of
`G`. The reason is `CategoryTheory.Adjunction.map_comp_mateEquiv_app_bijective`: composition with
this component is a bijection from `X ⟶ R₁.obj d` to `G.obj X ⟶ R₂.obj (H.obj d)` as soon as the
two-square is invertible at `X`, also when `G` is not full.

For four adjunctions, suppose the inverse mate of the comparison is invertible.
Precomposing the mapped double mate and right base change with the first unit gives
the image of the second unit. If the second unit is invertible at the chosen object,
composing with the image of its inverse gives the identity.

## Main declarations

* `CategoryTheory.Adjunction.unit_comp_map_mateEquiv_comp_mateEquiv_eq_map_unit`:
  the composite giving the image of the second unit;
* `CategoryTheory.Adjunction.unit_comp_map_mateEquiv_comp_mateEquiv_comp_map_inv_unit`:
  the resulting identity;

* `CategoryTheory.Adjunction.isIso_iterated_mateEquiv` for an invertible square of left adjoints;
* `CategoryTheory.Adjunction.iterated_mateEquiv_vcomp` for two vertically adjacent squares
  of left adjoints;
* `CategoryTheory.Adjunction.iterated_mateEquiv_hcomp` for two adjacent squares of left adjoints;

* `CategoryTheory.mateEquiv_adjunction_id`;
* `CategoryTheory.Adjunction.map_comp_mateEquiv_app_bijective`: for a fully faithful `H` and a
  two-square invertible at `X`, the map `g ↦ G.map g ≫ (mateEquiv adj₁ adj₂ α).app d` is bijective
  on morphisms `X ⟶ R₁.obj d`;
* `CategoryTheory.Adjunction.isIso_mateEquiv_app_iff_mem_essImage`: for a full `G`, a fully
  faithful `H` and a two-square with invertible components, when a component of the mate is
  invertible;
* `CategoryTheory.Adjunction.homEquiv_conjugateEquiv`;
* `CategoryTheory.Adjunction.conjugateEquiv_self_ofNatIsoRight` and
  `CategoryTheory.Adjunction.conjugateEquiv_ofNatIsoRight_self`: for an adjunction transported along
  an isomorphism of right adjoints, the identity of the left adjoint is conjugate to that
  isomorphism and to its inverse;
* `CategoryTheory.Adjunction.conjugateEquiv_eq_mateEquiv` and
  `CategoryTheory.Adjunction.conjugateEquiv_symm_eq_mateEquiv_symm`: conjugation and its inverse
  as the mate and the inverse mate for identity side functors;
* `CategoryTheory.Adjunction.whiskerLeft_eq_whiskerRight_iff_mateEquiv`;
* `CategoryTheory.Adjunction.mateEquiv_whiskerTop` and
  `CategoryTheory.Adjunction.mateEquiv_whiskerBottom`: the two whiskering laws for mates;
* `CategoryTheory.Adjunction.whiskerTop_eq_whiskerBottom_iff_mateEquiv`: compatibility
  with comparison maps between the transition functors on the two sides;
* `CategoryTheory.Adjunction.mateEquiv_eq_iff_unit` and
  `CategoryTheory.Adjunction.mateEquiv_eq_iff_counit`: characterizing the mate of an arbitrary
  two-square by its unit or counit equation on components;
* `CategoryTheory.Adjunction.mateEquiv_eq_iff_unit_compat` and
  `CategoryTheory.Adjunction.mateEquiv_eq_iff_counit_compat`: characterizing when the mate of a
  natural isomorphism equals a given square via unit or counit compatibility;
* `CategoryTheory.Adjunction.app_comp_map_app_eq_app_of_mateEquiv`: compatibility with a
  comparison of the left adjoint with the identity functor;
* `CategoryTheory.Adjunction.app_comp_map_app_eq_app_comp_map_app_comp_app_of_mateEquiv`:
  compatibility with a comparison of a left adjoint with a composite of left adjoints;
* `CategoryTheory.Adjunction.isIso_mateEquiv`: the mate of an invertible two-square is invertible
  when `adj₂.unit` and `adj₁.counit` are isomorphisms;
* `CategoryTheory.Adjunction.isIso_mateEquiv_symm`: the inverse mate of an invertible two-square
  is invertible when `adj₁.unit` and `adj₂.counit` are isomorphisms;
* `CategoryTheory.Adjunction.isIso_mateEquiv_symm_of_isEquivalence`: the inverse mate of an
  invertible two-square of right adjoints is invertible when the horizontal functors are
  equivalences.
## References

P. Scholze, *Étale cohomology of diamonds* (2026), Proposition 23.16(i), for the application
to exceptional base change. See Mathlib's iterated_mateEquiv_conjugateEquiv for the
identification with conjugation.
-/

public section

namespace CategoryTheory

open Category CategoryTheory.Functor

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]

/-- The mate of a two-square between the identity functors of the source and target category is
the two-square itself. -/
-- `high` priority: Mathlib's generated equational lemma `mateEquiv_apply` is itself a simp lemma
-- that unfolds the mate, so at the default priority this rule would never fire, and `simpNF`
-- rejects a simp lemma whose left-hand side another simp lemma already simplifies.
@[simp high]
theorem mateEquiv_adjunction_id {G H : C ⥤ D} (α : TwoSquare G (𝟭 C) (𝟭 D) H) :
    mateEquiv (Adjunction.id : (𝟭 C) ⊣ (𝟭 C))
      (Adjunction.id : (𝟭 D) ⊣ (𝟭 D)) α = α := by
  -- The mate is a whiskered composite of the units and counits of the two adjunctions with the
  -- component of the square; the unit and the counit of an identity adjunction are the identity
  -- maps, so every whiskered unit and counit is the identity and only the square survives.
  ext X
  simp

section Conjugate

namespace Adjunction

variable {L₁ L₂ : C ⥤ D} {R₁ R₂ : D ⥤ C} (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)

/-- Transposing `a : L₁ c ⟶ d` along `adj₁` and then applying the conjugate of `α : L₂ ⟶ L₁` is
the transpose of `α.app c ≫ a` along `adj₂`. -/
theorem homEquiv_conjugateEquiv (α : L₂ ⟶ L₁) {c : C} {d : D} (a : L₁.obj c ⟶ d) :
    adj₁.homEquiv c d a ≫ (conjugateEquiv adj₁ adj₂ α).app d =
      adj₂.homEquiv c d (α.app c ≫ a) := by
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Functor.map_comp, ← Category.assoc,
    ← unit_conjugateEquiv, Category.assoc, Category.assoc, NatTrans.naturality]

/-- Conjugation is the mate for identity side functors, conjugated by the unitors. -/
theorem conjugateEquiv_eq_mateEquiv (α : L₂ ⟶ L₁) :
    conjugateEquiv adj₁ adj₂ α =
      R₁.rightUnitor.inv ≫
        mateEquiv adj₁ adj₂ (L₂.leftUnitor.hom ≫ α ≫ L₁.rightUnitor.inv) ≫
        R₂.leftUnitor.hom := (rfl)

/-- Inverse conjugation is the inverse mate for identity side functors, conjugated by the
unitors. -/
theorem conjugateEquiv_symm_eq_mateEquiv_symm (β : R₁ ⟶ R₂) :
    (conjugateEquiv adj₁ adj₂).symm β =
      L₂.leftUnitor.inv ≫
        (mateEquiv adj₁ adj₂).symm (R₁.rightUnitor.hom ≫ β ≫ R₂.leftUnitor.inv) ≫
        L₁.rightUnitor.hom := (rfl)

/-- For an adjunction transported along `e : R₁ ≅ R₂`, the identity of the left adjoint is conjugate
to `e.hom`. -/
@[simp]
theorem conjugateEquiv_self_ofNatIsoRight (e : R₁ ≅ R₂) :
    conjugateEquiv adj₁ (adj₁.ofNatIsoRight e) (𝟙 L₁) = e.hom := by
  ext d
  have h := homEquiv_conjugateEquiv adj₁ (adj₁.ofNatIsoRight e) (𝟙 L₁) (adj₁.counit.app d)
  rw [homEquiv_ofNatIsoRight_apply, NatTrans.id_app, Category.id_comp, homEquiv_unit,
    right_triangle_components, Category.id_comp, Category.id_comp] at h
  exact h

/-- For an adjunction transported along `e : R₁ ≅ R₂`, the identity of the left adjoint is conjugate
to `e.inv` in the other direction. -/
@[simp]
theorem conjugateEquiv_ofNatIsoRight_self (e : R₁ ≅ R₂) :
    conjugateEquiv (adj₁.ofNatIsoRight e) adj₁ (𝟙 L₁) = e.inv := by
  rw [← cancel_epi e.hom, Iso.hom_inv_id, ← conjugateEquiv_self_ofNatIsoRight adj₁ e,
    conjugateEquiv_comp, Category.comp_id, conjugateEquiv_id]

end Adjunction

end Conjugate

section MateCoherence

namespace Adjunction

/-- A two-square `c` whiskered on its left side by `f` agrees with a two-square `s` whiskered on its
right side by `g` if and only if their mates agree after whiskering the mate of `c` on the top by
the conjugate of `f` and the mate of `s` on the bottom by the conjugate of `g`. -/
theorem whiskerLeft_eq_whiskerRight_iff_mateEquiv {A : Type u₁} {B : Type u₂}
    {E : Type u₃} {F : Type u₄} [Category.{v₁} A] [Category.{v₂} B] [Category.{v₃} E]
    [Category.{v₄} F] {G : A ⥤ E} {H : B ⥤ F} {L₁ L₂ : A ⥤ B} {R₁ R₂ : B ⥤ A}
    {L₃ L₄ : E ⥤ F} {R₃ R₄ : F ⥤ E}
    (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (adj₃ : L₃ ⊣ R₃) (adj₄ : L₄ ⊣ R₄)
    {f : L₂ ⟶ L₁} {g : L₃ ⟶ L₄} {c : TwoSquare G L₂ L₃ H} {s : TwoSquare G L₁ L₄ H} :
    c.whiskerLeft f = s.whiskerRight g ↔
      (mateEquiv adj₂ adj₃ c).whiskerTop (conjugateEquiv adj₁ adj₂ f) =
        (mateEquiv adj₁ adj₄ s).whiskerBottom (conjugateEquiv adj₄ adj₃ g) := by
  rw [← conjugateEquiv_mateEquiv_vcomp, ← mateEquiv_conjugateEquiv_vcomp, Equiv.apply_eq_iff_eq]

section Criteria

variable {A : Type u₁} {B : Type u₂} {E : Type u₃} {F : Type u₄}
  [Category.{v₁} A] [Category.{v₂} B] [Category.{v₃} E] [Category.{v₄} F]
  {L₁ : A ⥤ B} {R₁ : B ⥤ A} {L₂ : E ⥤ F} {R₂ : F ⥤ E} {G : A ⥤ E} {H : B ⥤ F}
  (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)

/-- A transformation of right-adjoint squares is the mate of `α` exactly when the unit equation
holds on all components. -/
theorem mateEquiv_eq_iff_unit (α : TwoSquare G L₁ L₂ H) (β : TwoSquare R₁ H G R₂) :
    mateEquiv adj₁ adj₂ α = β ↔
      ∀ a : A, G.map (adj₁.unit.app a) ≫ β.app (L₁.obj a) =
        adj₂.unit.app (G.obj a) ≫ R₂.map (α.app a) := by
  constructor
  · intro h a
    rw [← h]
    exact unit_mateEquiv adj₁ adj₂ α a
  · intro h
    rw [← Equiv.eq_symm_apply]
    ext a
    apply (adj₂.homEquiv _ _).injective
    simp only [Adjunction.homEquiv_unit]
    exact (h a).symm.trans (unit_mateEquiv_symm adj₁ adj₂ β a)

/-- A transformation of right-adjoint squares is the mate of `α` exactly when the counit equation
holds on all components. -/
theorem mateEquiv_eq_iff_counit (α : TwoSquare G L₁ L₂ H) (β : TwoSquare R₁ H G R₂) :
    mateEquiv adj₁ adj₂ α = β ↔
      ∀ b : B, L₂.map (β.app b) ≫ adj₂.counit.app (H.obj b) =
        α.app (R₁.obj b) ≫ H.map (adj₁.counit.app b) := by
  constructor
  · intro h b
    rw [← h]
    exact mateEquiv_counit adj₁ adj₂ α b
  · intro h
    ext b
    apply (adj₂.homEquiv _ _).symm.injective
    simp only [Adjunction.homEquiv_counit]
    rw [mateEquiv_counit adj₁ adj₂ α b]
    exact (h b).symm

end Criteria

/-- For a natural isomorphism `e : G ⋙ L₂ ≅ L₁ ⋙ H`, the mate of `e.hom` equals `ψ` if and
only if the unit of `adj₂` factors through `G` applied to the unit of `adj₁`, `ψ`, and `R₂`
applied to `e.inv`. -/
theorem mateEquiv_eq_iff_unit_compat
    {A : Type u₁} {B : Type u₂} {E : Type u₃} {F : Type u₄}
    [Category.{v₁} A] [Category.{v₂} B] [Category.{v₃} E] [Category.{v₄} F]
    {L₁ : A ⥤ B} {R₁ : B ⥤ A} (adj₁ : L₁ ⊣ R₁)
    {L₂ : E ⥤ F} {R₂ : F ⥤ E} (adj₂ : L₂ ⊣ R₂)
    {G : A ⥤ E} {H : B ⥤ F} (e : G ⋙ L₂ ≅ L₁ ⋙ H) (ψ : R₁ ⋙ G ⟶ H ⋙ R₂) :
    mateEquiv adj₁ adj₂ e.hom = ψ ↔
      ∀ a : A, adj₂.unit.app (G.obj a) =
        G.map (adj₁.unit.app a) ≫ ψ.app (L₁.obj a) ≫ R₂.map (e.inv.app a) := by
  -- The general criterion with `e.inv` moved across the equation.
  rw [mateEquiv_eq_iff_unit adj₁ adj₂ e.hom ψ]
  refine forall_congr' fun a ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← Category.assoc, h, Category.assoc, ← R₂.map_comp, Iso.hom_inv_id_app]
    simp
  · rw [h, Category.assoc, Category.assoc, ← R₂.map_comp, Iso.inv_hom_id_app]
    simp

/-- For a natural isomorphism `e : G ⋙ L₂ ≅ L₁ ⋙ H`, the mate of `e.hom` equals `ψ` if and
only if the counit of `adj₂` precomposed with `e.inv` and `L₂.map ψ` equals `H` applied to
the counit of `adj₁`. -/
theorem mateEquiv_eq_iff_counit_compat
    {A : Type u₁} {B : Type u₂} {E : Type u₃} {F : Type u₄}
    [Category.{v₁} A] [Category.{v₂} B] [Category.{v₃} E] [Category.{v₄} F]
    {L₁ : A ⥤ B} {R₁ : B ⥤ A} (adj₁ : L₁ ⊣ R₁)
    {L₂ : E ⥤ F} {R₂ : F ⥤ E} (adj₂ : L₂ ⊣ R₂)
    {G : A ⥤ E} {H : B ⥤ F} (e : G ⋙ L₂ ≅ L₁ ⋙ H) (ψ : R₁ ⋙ G ⟶ H ⋙ R₂) :
    mateEquiv adj₁ adj₂ e.hom = ψ ↔
      ∀ b : B, (e.inv.app (R₁.obj b) ≫ L₂.map (ψ.app b)) ≫ adj₂.counit.app (H.obj b) =
        H.map (adj₁.counit.app b) := by
  -- The general criterion precomposed with `e.inv`.
  rw [mateEquiv_eq_iff_counit adj₁ adj₂ e.hom ψ]
  refine forall_congr' fun b ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [Category.assoc, h, ← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]
  · rw [← h, Category.assoc, Iso.hom_inv_id_app_assoc]

/-- Whiskering the top of a 2-square becomes right whiskering of its mate. -/
theorem mateEquiv_whiskerTop
    {A : Type u₁} {B : Type u₂} {E : Type u₃} {F : Type u₄}
    [Category.{v₁} A] [Category.{v₂} B] [Category.{v₃} E] [Category.{v₄} F]
    {L₁ : A ⥤ B} {R₁ : B ⥤ A} (adj₁ : L₁ ⊣ R₁)
    {L₂ : E ⥤ F} {R₂ : F ⥤ E} (adj₂ : L₂ ⊣ R₂)
    {G G' : A ⥤ E} {H : B ⥤ F} (c : TwoSquare G' L₁ L₂ H) (f : G ⟶ G') :
    mateEquiv adj₁ adj₂ (c.whiskerTop f) =
      (mateEquiv adj₁ adj₂ c).whiskerRight f := by
  ext b
  symm
  simpa only [TwoSquare.whiskerRight_app, Functor.map_id, Category.comp_id] using
    (adj₂.homEquiv_naturality_right_square_iff (f.app (R₁.obj b))
      ((mateEquiv adj₁ adj₂ c).app b) ((mateEquiv adj₁ adj₂ (c.whiskerTop f)).app b)
      (𝟙 (H.obj b))).mp (by
        simp only [homEquiv_counit, mateEquiv_counit, TwoSquare.whiskerTop_app,
          Category.comp_id, Category.assoc])

/-- Whiskering the bottom of a 2-square becomes left whiskering of its mate. -/
theorem mateEquiv_whiskerBottom
    {A : Type u₁} {B : Type u₂} {E : Type u₃} {F : Type u₄}
    [Category.{v₁} A] [Category.{v₂} B] [Category.{v₃} E] [Category.{v₄} F]
    {L₁ : A ⥤ B} {R₁ : B ⥤ A} (adj₁ : L₁ ⊣ R₁)
    {L₂ : E ⥤ F} {R₂ : F ⥤ E} (adj₂ : L₂ ⊣ R₂)
    {G : A ⥤ E} {H H' : B ⥤ F} (s : TwoSquare G L₁ L₂ H) (g : H ⟶ H') :
    mateEquiv adj₁ adj₂ (s.whiskerBottom g) =
      (mateEquiv adj₁ adj₂ s).whiskerLeft g := by
  ext b
  simpa only [TwoSquare.whiskerLeft_app, Category.id_comp] using
    (adj₂.homEquiv_naturality_right_square_iff (𝟙 (G.obj (R₁.obj b)))
      ((mateEquiv adj₁ adj₂ (s.whiskerBottom g)).app b) ((mateEquiv adj₁ adj₂ s).app b)
      (g.app b)).mp (by
        simp only [homEquiv_counit, mateEquiv_counit, TwoSquare.whiskerBottom_app,
          Functor.map_id, Category.id_comp, Category.assoc, ← g.naturality, Functor.id_obj])

/-- A comparison of the transition functors on each side respects two 2-squares
if and only if it respects their mates. For pullback functors at three cutoffs, take the first
square to be the direct comparison and the second to be the pasted comparison. -/
theorem whiskerTop_eq_whiskerBottom_iff_mateEquiv
    {A : Type u₁} {B : Type u₂} {E : Type u₃} {F : Type u₄}
    [Category.{v₁} A] [Category.{v₂} B] [Category.{v₃} E] [Category.{v₄} F]
    {L₁ : A ⥤ B} {R₁ : B ⥤ A} (adj₁ : L₁ ⊣ R₁)
    {L₂ : E ⥤ F} {R₂ : F ⥤ E} (adj₂ : L₂ ⊣ R₂)
    {G G' : A ⥤ E} {H H' : B ⥤ F} {f : G ⟶ G'} {g : H ⟶ H'}
    {c : TwoSquare G' L₁ L₂ H'} {s : TwoSquare G L₁ L₂ H} :
    c.whiskerTop f = s.whiskerBottom g ↔
      (mateEquiv adj₁ adj₂ c).whiskerRight f = (mateEquiv adj₁ adj₂ s).whiskerLeft g := by
  rw [← (mateEquiv adj₁ adj₂).apply_eq_iff_eq, mateEquiv_whiskerTop, mateEquiv_whiskerBottom]

/-- Let `adj : P ⊣ Q` be an adjunction of endofunctors, `b : Q ≅ 𝟭 C` an isomorphism and
`a : P ⟶ 𝟭 C` the transformation conjugate to `b.inv`. If the mate `q` of a square
`c : W ⋙ P ⟶ P ⋙ W` is compatible with `b`, then `c` is compatible with `a`. -/
theorem app_comp_map_app_eq_app_of_mateEquiv {P Q : C ⥤ C} (adj : P ⊣ Q)
    (a : P ⟶ 𝟭 C) (b : Q ≅ 𝟭 C) (hab : conjugateEquiv Adjunction.id adj a = b.inv)
    {W : C ⥤ C} (c : TwoSquare W P P W) (q : TwoSquare Q W W Q) (hcq : mateEquiv adj adj c = q)
    (hq : ∀ M, q.app M ≫ b.hom.app (W.obj M) = W.map (b.hom.app M)) (M : C) :
    c.app M ≫ W.map (a.app M) = a.app (W.obj M) := by
  -- The proof follows that of `app_comp_map_app_eq_app_comp_map_app_comp_app_of_mateEquiv`
  -- below, with the identity square of `W` in place of the composite square. Across the mate
  -- bijection, `hab` and `hcq` turn whiskering `c` by `a` into whiskering `q` by `b.inv`, and
  -- `mateEquiv_adjunction_id` fixes the identity square of `W`.
  have h : c.whiskerLeft a = (TwoSquare.vId W).whiskerRight a := by
    rw [whiskerLeft_eq_whiskerRight_iff_mateEquiv Adjunction.id adj adj Adjunction.id,
      mateEquiv_adjunction_id, hcq, hab]
    ext N
    simp only [Functor.comp_obj, Functor.id_obj, TwoSquare.whiskerTop_app,
      TwoSquare.whiskerBottom_app, TwoSquare.vId_app, Category.id_comp]
    -- What is left is the inverse form of `hq`, obtained from `hq` by moving the components of
    -- `b` across the equation.
    rw [← cancel_mono (b.hom.app _)]
    simp only [Functor.id_obj, Category.assoc, hq, Iso.inv_hom_id_app]
    exact W.map_inv_hom' (b.app N)
  -- Components of the whiskered squares are the two sides of the asserted equation.
  simpa only [Functor.comp_obj, Functor.id_obj, TwoSquare.whiskerLeft_app, TwoSquare.vId_app,
    TwoSquare.whiskerRight_app, Category.comp_id] using congr_app h M

/-- Let `A : P₁ ⊣ Q₁`, `B : P₂ ⊣ Q₂` and `C : P₃ ⊣ Q₃` be adjunctions, with
`e : P₃ ⟶ P₁ ⋙ P₂` and `d : Q₂ ⋙ Q₁ ⟶ Q₃` conjugate. If the mates `qᵢ` of squares
`cᵢ : Wᵢ ⋙ Pᵢ ⟶ Pᵢ ⋙ Wᵢ₊₁` (with `c₃` from `W₁` to `W₃`) are compatible with `d`, then the `cᵢ`
are compatible with `e`. -/
theorem app_comp_map_app_eq_app_comp_map_app_comp_app_of_mateEquiv {C₁ : Type u₁}
    {C₂ : Type u₂} {C₃ : Type u₃} [Category.{v₁} C₁] [Category.{v₂} C₂] [Category.{v₃} C₃]
    {P₁ : C₁ ⥤ C₂} {Q₁ : C₂ ⥤ C₁} {P₂ : C₂ ⥤ C₃} {Q₂ : C₃ ⥤ C₂} {P₃ : C₁ ⥤ C₃} {Q₃ : C₃ ⥤ C₁}
    (A : P₁ ⊣ Q₁) (B : P₂ ⊣ Q₂) (C : P₃ ⊣ Q₃) (e : P₃ ⟶ P₁ ⋙ P₂) (d : Q₂ ⋙ Q₁ ⟶ Q₃)
    (hed : conjugateEquiv (A.comp B) C e = d)
    {W₁ : C₁ ⥤ C₁} {W₂ : C₂ ⥤ C₂} {W₃ : C₃ ⥤ C₃}
    (c₁ : TwoSquare W₁ P₁ P₁ W₂) (c₂ : TwoSquare W₂ P₂ P₂ W₃) (c₃ : TwoSquare W₁ P₃ P₃ W₃)
    (q₁ : TwoSquare Q₁ W₂ W₁ Q₁) (q₂ : TwoSquare Q₂ W₃ W₂ Q₂) (q₃ : TwoSquare Q₃ W₃ W₁ Q₃)
    (h₁ : mateEquiv A A c₁ = q₁) (h₂ : mateEquiv B B c₂ = q₂) (h₃ : mateEquiv C C c₃ = q₃)
    (hq : ∀ N, q₁.app (Q₂.obj N) ≫ Q₁.map (q₂.app N) ≫ d.app (W₃.obj N) =
      W₁.map (d.app N) ≫ q₃.app N) (M : C₁) :
    c₃.app M ≫ W₃.map (e.app M) =
      e.app (W₁.obj M) ≫ P₂.map (c₁.app M) ≫ c₂.app (P₁.obj M) := by
  have h : c₃.whiskerLeft e = (TwoSquare.vComp c₁ c₂).whiskerRight e := by
    rw [(A.comp B).whiskerLeft_eq_whiskerRight_iff_mateEquiv C C (A.comp B),
      mateEquiv_hcomp, h₁, h₂, h₃, hed]
    ext N
    simp only [Functor.comp_obj, TwoSquare.whiskerTop_app, TwoSquare.whiskerBottom_app,
      TwoSquare.hComp_app, Category.assoc]
    exact (hq N).symm
  -- Components of the square operations are the two routes in the asserted diagram.
  simpa only [TwoSquare.whiskerLeft_app, TwoSquare.whiskerRight_app, TwoSquare.vComp_app,
    Functor.associator_hom_app, Functor.associator_inv_app,
    Category.id_comp, Category.comp_id, Category.assoc] using congr_app h M

end Adjunction

end MateCoherence

namespace Adjunction

section IteratedMate

open TwoSquare

variable {A : Type u₁} {B : Type u₂} {C : Type u₃} {D : Type u₄}
  [Category.{v₁} A] [Category.{v₂} B] [Category.{v₃} C] [Category.{v₄} D]
  {L₁ : A ⥤ B} {R₁ : B ⥤ A} {L₂ : C ⥤ D} {R₂ : D ⥤ C}
  {F₁ : A ⥤ C} {U₁ : C ⥤ A} {F₂ : B ⥤ D} {U₂ : D ⥤ B}
  (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (adj₃ : F₁ ⊣ U₁) (adj₄ : F₂ ⊣ U₂)

/-- For four adjunctions, taking mates first along the horizontal and then along the
vertical adjunctions sends an invertible square to an invertible square. -/
theorem isIso_iterated_mateEquiv (α : TwoSquare F₁ L₁ L₂ F₂) [IsIso α] :
    IsIso (mateEquiv adj₄ adj₃ (mateEquiv adj₁ adj₂ α)) := by
  rw [iterated_mateEquiv_conjugateEquiv]
  infer_instance

variable {E : Type*} {K : Type*} [Category* E] [Category* K]
  {L₃ : B ⥤ E} {R₃ : E ⥤ B} {L₄ : D ⥤ K} {R₄ : K ⥤ D}
  {F₃ : E ⥤ K} {U₃ : K ⥤ E}
  (adj₅ : L₃ ⊣ R₃) (adj₆ : L₄ ⊣ R₄) (adj₇ : F₃ ⊣ U₃)

/-- For adjacent squares of left adjoints with a common vertical adjunction,
the iterated mate of their horizontal pasting is the horizontal pasting of their
iterated mates in reverse order. -/
theorem iterated_mateEquiv_hcomp (α : TwoSquare F₁ L₁ L₂ F₂)
    (β : TwoSquare F₂ L₃ L₄ F₃) :
    mateEquiv adj₇ adj₃ (mateEquiv (adj₁.comp adj₅) (adj₂.comp adj₆) (α ≫ᵥ β)) =
      mateEquiv adj₇ adj₄ (mateEquiv adj₅ adj₆ β) ≫ᵥ
        mateEquiv adj₄ adj₃ (mateEquiv adj₁ adj₂ α) := by
  rw [mateEquiv_hcomp adj₁ adj₂ adj₅ adj₆, mateEquiv_vcomp adj₇ adj₄ adj₃]

end IteratedMate

section IteratedMateVertical

variable {A : Type u₁} {B : Type u₂} {C : Type u₃} {D : Type u₄}
  [Category.{v₁} A] [Category.{v₂} B] [Category.{v₃} C] [Category.{v₄} D]
  {L₁ : A ⥤ B} {R₁ : B ⥤ A} {L₂ : C ⥤ D} {R₂ : D ⥤ C}
  {F₁ : A ⥤ C} {U₁ : C ⥤ A} {F₂ : B ⥤ D} {U₂ : D ⥤ B}
  (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (adj₃ : F₁ ⊣ U₁) (adj₄ : F₂ ⊣ U₂)
  {E : Type*} {K : Type*} [Category* E] [Category* K]
  {L₃ : E ⥤ K} {R₃ : K ⥤ E} {F₃ : C ⥤ E} {U₃ : E ⥤ C}
  {F₄ : D ⥤ K} {U₄ : K ⥤ D}
  (adj₅ : L₃ ⊣ R₃) (adj₆ : F₃ ⊣ U₃) (adj₇ : F₄ ⊣ U₄)

open TwoSquare

/-- For two squares of left adjoints with a common horizontal adjunction,
the iterated mate of their vertical pasting is the vertical pasting of their
iterated mates in reverse order. -/
theorem iterated_mateEquiv_vcomp (α : TwoSquare F₁ L₁ L₂ F₂)
    (β : TwoSquare F₃ L₂ L₃ F₄) :
    mateEquiv (adj₄.comp adj₇) (adj₃.comp adj₆) (mateEquiv adj₁ adj₅ (α ≫ₕ β)) =
      mateEquiv adj₇ adj₆ (mateEquiv adj₂ adj₅ β) ≫ₕ
        mateEquiv adj₄ adj₃ (mateEquiv adj₁ adj₂ α) := by
  rw [mateEquiv_vcomp adj₁ adj₂ adj₅, mateEquiv_hcomp adj₄ adj₃ adj₇ adj₆]

end IteratedMateVertical

end Adjunction

section Equivalence

namespace Adjunction

variable {A : Type u₁} {B : Type u₂} {E : Type u₃} {F : Type u₄} [Category.{v₁} A]
  [Category.{v₂} B] [Category.{v₃} E] [Category.{v₄} F] {L₁ : A ⥤ B} {R₁ : B ⥤ A}
  {L₂ : E ⥤ F} {R₂ : F ⥤ E}

/-- The mate of an invertible two-square `G ⋙ L₂ ⟶ L₁ ⋙ H` is invertible when
`adj₂.unit` and `adj₁.counit` are isomorphisms. -/
instance isIso_mateEquiv (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    {G : A ⥤ E} {H : B ⥤ F} (α : TwoSquare G L₁ L₂ H)
    [IsIso adj₂.unit] [IsIso adj₁.counit] [IsIso α] :
    IsIso (mateEquiv adj₁ adj₂ α) := by
  rw [mateEquiv_apply]
  infer_instance

/-- The inverse mate of an invertible two-square `R₁ ⋙ G ⟶ H ⋙ R₂` is invertible when
`adj₁.unit` and `adj₂.counit` are isomorphisms. -/
instance isIso_mateEquiv_symm (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    {G : A ⥤ E} {H : B ⥤ F} (α : R₁ ⋙ G ⟶ H ⋙ R₂)
    [IsIso adj₁.unit] [IsIso adj₂.counit] [IsIso α] :
    IsIso ((mateEquiv adj₁ adj₂).symm α) := by
  rw [mateEquiv_symm_apply]
  infer_instance

/-- The inverse mate of an invertible two-square `R₁ ⋙ G ⟶ H ⋙ R₂` of right adjoints is invertible
when the horizontal functors `G` and `H` are equivalences. -/
instance isIso_mateEquiv_symm_of_isEquivalence (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    {G : A ⥤ E} {H : B ⥤ F} [G.IsEquivalence] [H.IsEquivalence] (α : TwoSquare R₁ H G R₂)
    [IsIso α] : IsIso ((mateEquiv adj₁ adj₂).symm α) := by
  -- Mating `α` once more, along the adjunctions `G ⊣ G.inv` and `H ⊣ H.inv`, gives a square whose
  -- components are composites of `α`, units and counits of equivalences, so it is invertible.
  -- The inverse mate of `α` is the conjugate of that square, hence invertible as well.
  let adjG := G.asEquivalence.toAdjunction
  let adjH := H.asEquivalence.toAdjunction
  have : IsIso (mateEquiv adjH adjG α) := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro X
    simp only [mateEquiv_apply, NatTrans.comp_app, Functor.whiskerLeft_app,
      Functor.whiskerRight_app, Equivalence.toAdjunction_unit, Equivalence.toAdjunction_counit,
      adjG, adjH]
    infer_instance
  rw [← (mateEquiv adjH adjG).symm_apply_apply α, iterated_mateEquiv_conjugateEquiv_symm]
  infer_instance

section EssImage

variable {C₁ D₁ C₂ D₂ : Type*} [Category* C₁] [Category* D₁] [Category* C₂] [Category* D₂]
  {L₁ : C₁ ⥤ D₁} {R₁ : D₁ ⥤ C₁} {L₂ : C₂ ⥤ D₂} {R₂ : D₂ ⥤ C₂} (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
  {G : C₁ ⥤ C₂} {H : D₁ ⥤ D₂} [H.Full] [H.Faithful] (α : TwoSquare G L₁ L₂ H)

/-- Let `α : G ⋙ L₂ ⟶ L₁ ⋙ H` be invertible at `X`, with `H` fully faithful. Composition with the
component at `d` of the mate `R₁ ⋙ G ⟶ H ⋙ R₂` is a bijection from the morphisms `X ⟶ R₁.obj d` to
the morphisms `G.obj X ⟶ R₂.obj (H.obj d)`. -/
theorem map_comp_mateEquiv_app_bijective (X : C₁) [IsIso (α.app X)] (d : D₁) :
    Function.Bijective fun g : X ⟶ R₁.obj d ↦ G.map g ≫ (mateEquiv adj₁ adj₂ α).app d := by
  -- The map is a composite of the two hom-set bijections, `H.map` and composition with `α.app X`.
  have h : (fun g : X ⟶ R₁.obj d ↦ G.map g ≫ (mateEquiv adj₁ adj₂ α).app d) =
      adj₂.homEquiv (G.obj X) (H.obj d) ∘
        ((asIso (α.app X)).homCongr (Iso.refl (H.obj d))).symm ∘
        H.map ∘ (adj₁.homEquiv X d).symm := by
    funext g
    apply (adj₂.homEquiv _ _).symm.injective
    have hn : L₂.map (G.map g) ≫ α.app _ = α.app X ≫ H.map (L₁.map g) := α.naturality g
    simp [homEquiv_counit, reassoc_of% hn]
  rw [h]
  exact (Equiv.bijective _).comp ((Equiv.bijective _).comp
    ((Functor.FullyFaithful.ofFullyFaithful H).map_bijective _ _ |>.comp (Equiv.bijective _)))

/-- Let `α : G ⋙ L₂ ⟶ L₁ ⋙ H` have invertible components, with `G` full and `H` fully faithful. The
component at `d` of the mate `R₁ ⋙ G ⟶ H ⋙ R₂` is invertible if and only if `R₂.obj (H.obj d)`
lies in the essential image of `G`. -/
theorem isIso_mateEquiv_app_iff_mem_essImage [G.Full] [∀ X, IsIso (α.app X)] (d : D₁) :
    IsIso ((mateEquiv adj₁ adj₂ α).app d) ↔ G.essImage (R₂.obj (H.obj d)) := by
  refine ⟨fun _ ↦ ⟨R₁.obj d, ⟨asIso ((mateEquiv adj₁ adj₂ α).app d)⟩⟩, fun h ↦ ?_⟩
  -- Both objects lie in the essential image of `G`, so it suffices to test on objects `G.obj X`.
  refine (G.essImage.isColocal_iff_isIso _ (G.obj_mem_essImage _) h).1 ?_
  rw [← G.isoClosure_eq_essImage, ObjectProperty.isoClosure_isColocal]
  rintro _ ⟨X, rfl⟩
  have key := map_comp_mateEquiv_app_bijective adj₁ adj₂ α X d
  exact ⟨Function.Injective.of_comp_right key.1 G.map_surjective, Function.Surjective.of_comp key.2⟩

end EssImage

end Adjunction

end Equivalence

namespace Adjunction

variable {A B C D : Type*} [Category A] [Category B] [Category C] [Category D]
  {F : A ⥤ B} {R : B ⥤ A} {G : C ⥤ D} {T : D ⥤ C}
  {J : C ⥤ A} {S : A ⥤ C} {K : D ⥤ B} {V : B ⥤ D}

/-- If the inverse mate of `α` is invertible, map the double mate along `S` and
follow it by right base change. Precomposing with the unit of `j` gives the image
under `T` of the unit of `k` at `X`. -/
theorem unit_comp_map_mateEquiv_comp_mateEquiv_eq_map_unit
    (f : F ⊣ R) (g : G ⊣ T) (j : J ⊣ S) (k : K ⊣ V)
    (α : S ⋙ G ⟶ F ⋙ V) [IsIso ((mateEquiv j k).symm α)] (X : D) :
    j.unit.app (T.obj X) ≫
      S.map ((mateEquiv g f (inv ((mateEquiv j k).symm α))).app X) ≫
      (mateEquiv f g α).app (K.obj X) = T.map (k.unit.app X) := by
  let p := TwoSquare.hComp (inv ((mateEquiv j k).symm α)) α
  have hp : G.map (j.unit.app (T.obj X)) ≫ p.app (T.obj X) = k.unit.app (G.obj (T.obj X)) := by
    simpa only [p, TwoSquare.hComp_app, asIso_inv] using
      ((mateEquiv_eq_iff_unit_compat j k (asIso ((mateEquiv j k).symm α)) α).mp
        ((mateEquiv j k).apply_symm_apply α) (T.obj X)).symm
  have q : j.unit.app (T.obj X) ≫ (mateEquiv g g p).app X = T.map (k.unit.app X) := by
    have h := g.homEquiv_naturality_right_square_iff (j.unit.app (T.obj X))
      ((mateEquiv g g p).app X) (𝟙 (T.obj X)) (k.unit.app X)
    simp only [Functor.id_obj, id_comp] at h
    apply h.mp
    rw [g.homEquiv_counit, mateEquiv_counit g g p X, g.homEquiv_symm_id, ← assoc, hp]
    exact k.unit_naturality (g.counit.app X)
  rw [mateEquiv_vcomp g f g] at q
  simpa only [TwoSquare.vComp_app] using q

/-- If the inverse mate of `α` and the unit of `k` at `X` are invertible, the double mate
mapped by `S` followed by right base change identifies with the identity on `T.obj X`
via the two units. -/
theorem unit_comp_map_mateEquiv_comp_mateEquiv_comp_map_inv_unit
    (f : F ⊣ R) (g : G ⊣ T) (j : J ⊣ S) (k : K ⊣ V)
    (α : S ⋙ G ⟶ F ⋙ V) [IsIso ((mateEquiv j k).symm α)] (X : D) [IsIso (k.unit.app X)] :
    j.unit.app (T.obj X) ≫
      S.map ((mateEquiv g f (inv ((mateEquiv j k).symm α))).app X) ≫
      (mateEquiv f g α).app (K.obj X) ≫ T.map (inv (k.unit.app X)) =
        𝟙 (T.obj X) := by
  rw [← assoc (S.map _), ← assoc, f.unit_comp_map_mateEquiv_comp_mateEquiv_eq_map_unit g j k α X]
  exact IsIso.hom_inv_id_map (k.unit.app X) T

end Adjunction

end CategoryTheory
