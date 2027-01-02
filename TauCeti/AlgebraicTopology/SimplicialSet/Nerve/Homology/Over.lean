/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Comma.Over.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Homology.DerivedColimit
import TauCeti.Algebra.Homology.HomologicalComplex.Colimits
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Homology.Terminal
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Over
import TauCeti.CategoryTheory.Preadditive.Projective.Basic

/-!
# Category homology over the slices, and diagrams with exact colimits

Let `C` be a category and `M : C ⥤ A` a diagram in a preadditive category `A` with coproducts.
A string `c₀ ⟶ ⋯ ⟶ cₙ` of `C` is a string of objects over its last object `cₙ`, so the category
chain complex of `M` is the colimit over `t : C` of the category chain complexes of the
restrictions `Over.forget t ⋙ M` of `M` to the slices `Over t`
(`CategoryTheory.Functor.isColimitCategoryChainComplexOverCocone`). This is the chain-level form
of `CategoryTheory.Functor.isColimitNerveCostructuredArrowCocone` for the identity functor,
which presents the nerve of `C` as the colimit of the nerves of its slices.

Each slice `Over t` has a terminal object, so its higher category homology vanishes. Hence, when `A`
has homology (`CategoryTheory.CategoryWithHomology`) and colimits of shape `C` are exact in `A`
(for instance, when `C` is a small filtered category and `A` is a Grothendieck abelian category),
the higher category homology `Hₙ₊₁(C, M)` vanishes as well
(`CategoryTheory.Functor.isZero_categoryHomology_succ_of_hasExactColimitsOfShape`). So the category
chain complex

`⋯ → ∐_{c₀ → c₁ → c₂} M(c₀) → ∐_{c₀ → c₁} M(c₀) → ∐_{c₀} M(c₀)`

resolves `colimit M`
(`CategoryTheory.Functor.quasiIso_categoryChainComplexToSingle₀_of_hasExactColimitsOfShape`),
and it is a projective resolution of `colimit M` when the values of `M` are projective
(`CategoryTheory.Functor.categoryChainComplexProjectiveResolution`).

For a directed set `C`, this is B. L. Osofsky's projective resolution of a directed module
(Osofsky, *Homological dimension and the continuum hypothesis*, §2 and Proposition 3.1), stated
for diagrams in a preadditive category with homology. Osofsky takes for `C` a set of free
generators `x` of a directed module, ordered by inclusion of the free cyclic submodules `xR`, and
for `M` the diagram `x ↦ xR`. Osofsky's summands are indexed by the chains `x₀ > x₁ > ⋯ > xₙ`
without repetitions, while the chains here may repeat vertices.

## Main declarations

* `CategoryTheory.Functor.categoryChainComplexOverDiagram M`: the diagram
  `t ↦ categoryChainComplex (Over.forget t ⋙ M)` of the category chain complexes of the
  restrictions of `M` to the slices.
* `CategoryTheory.Functor.categoryChainComplexOverCocone M`: its cocone with point
  `categoryChainComplex M`, whose legs are the pushforwards along the forgetful functors
  `Over t ⥤ C`.
* `CategoryTheory.Functor.isColimitCategoryChainComplexOverCocone M`: this cocone is a colimit.
* `CategoryTheory.Functor.isZero_categoryHomology_succ_of_hasExactColimitsOfShape`:
  `Hₙ₊₁(C, M) = 0` when colimits of shape `C` are exact.
* `CategoryTheory.Functor.categoryChainComplexProjectiveResolution M`: the projective resolution
  of `colimit M` by the category chain complex, when colimits of shape `C` are exact and the
  values of `M` are projective.

## References

* B. L. Osofsky, *Homological dimension and the continuum hypothesis*, Trans. Amer. Math. Soc. 132
  (1968), 217–230, §2 and Proposition 3.1.
-/

public section

noncomputable section

open CategoryTheory Category Limits TauCeti

universe w u v u' v'

-- The empty coproduct is a zero object. As in `DerivedColimit.lean`, this instance is needed to
-- state that the category chain complex resolves an object placed in degree zero.
local instance {D : Type*} [Category* D] [Preadditive D] [HasCoproducts.{w} D] :
    HasZeroObject D := Preadditive.hasZeroObject_of_hasCoproduct.{w} D

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] {A : Type u'} [Category.{v'} A] [HasCoproducts.{max u v} A]

section Diagram

variable [Preadditive A] (M : C ⥤ A)

/-- The diagram, indexed by `t : C`, of the category chain complexes of the restrictions
`Over.forget t ⋙ M` of `M` to the slices `Over t`. An arrow `f : t ⟶ t'` acts by the pushforward
along `Over.map f`. -/
-- `Over.map f ⋙ Over.forget t'` is `Over.forget t` by definition (Mathlib's `Over.mapForget_eq`
-- is `rfl`), so the pushforward along `Over.map f` has source `categoryChainComplex
-- (Over.forget t ⋙ M)`. The functor laws are `Over.mapId_eq` and `Over.mapComp_eq`, transported
-- through `HEq`, since the source of a pushforward depends on the functor it is taken along.
-- Exposed so that its values are the category chain complexes of the slices, as its `simp` lemmas
-- state.
@[expose]
def categoryChainComplexOverDiagram : C ⥤ ChainComplex A ℕ where
  obj t := categoryChainComplex (Over.forget t ⋙ M)
  map {_ t'} f := categoryChainComplexPushforward (Over.map f) (Over.forget t' ⋙ M)
  map_id t := eq_of_heq <|
    (by rw [Over.mapId_eq] : HEq (categoryChainComplexPushforward (Over.map (𝟙 t))
      (Over.forget t ⋙ M)) (categoryChainComplexPushforward (𝟭 _) (Over.forget t ⋙ M))).trans
      (heq_of_eq (categoryChainComplexPushforward_id (Over.forget t ⋙ M)))
  map_comp {_ _ t''} f g := eq_of_heq <|
    (by rw [Over.mapComp_eq] : HEq (categoryChainComplexPushforward (Over.map (f ≫ g))
      (Over.forget t'' ⋙ M)) (categoryChainComplexPushforward (Over.map f ⋙ Over.map g)
        (Over.forget t'' ⋙ M))).trans
      (heq_of_eq (categoryChainComplexPushforward_comp (Over.map f) (Over.map g)
        (Over.forget t'' ⋙ M)))

@[simp]
lemma categoryChainComplexOverDiagram_obj (t : C) :
    (categoryChainComplexOverDiagram M).obj t = categoryChainComplex (Over.forget t ⋙ M) :=
  (rfl)

@[simp]
lemma categoryChainComplexOverDiagram_map {t t' : C} (f : t ⟶ t') :
    (categoryChainComplexOverDiagram M).map f =
      categoryChainComplexPushforward (Over.map f) (Over.forget t' ⋙ M) :=
  (rfl)

/-- The cocone over `categoryChainComplexOverDiagram M` with point `categoryChainComplex M`, whose
legs are the pushforwards along the forgetful functors `Over t ⥤ C`. -/
-- Naturality: the pushforward along `Over.map f`, followed by the one along `Over.forget t'`, is
-- the pushforward along `Over.map f ⋙ Over.forget t'`, which is `Over.forget t` by definition.
-- Exposed, like the diagram, so that its legs are the pushforwards, as its `simp` lemmas state.
@[expose]
def categoryChainComplexOverCocone : Cocone (categoryChainComplexOverDiagram M) where
  pt := categoryChainComplex M
  ι :=
    { app t := categoryChainComplexPushforward (Over.forget t) M
      naturality {_ t'} f :=
        (categoryChainComplexPushforward_comp (Over.map f) (Over.forget t') M).symm.trans
          (comp_id _).symm }

@[simp]
lemma categoryChainComplexOverCocone_pt :
    (categoryChainComplexOverCocone M).pt = categoryChainComplex M :=
  (rfl)

@[simp]
lemma categoryChainComplexOverCocone_ι_app (t : C) :
    (categoryChainComplexOverCocone M).ι.app t =
      categoryChainComplexPushforward (Over.forget t) M :=
  (rfl)

/-- A string is the image of its front face over its last object: the summand of
`σ.frontOver (Fin.last n)` is sent to the summand of `σ` by the pushforward along the forgetful
functor of the slice. -/
@[reassoc]
private lemma ιCategoryChainComplex_frontOver_last_pushforward_f {n : ℕ}
    (σ : ComposableArrows C n) :
    ιCategoryChainComplex (Over.forget _ ⋙ M) (σ.frontOver (Fin.last n)) ≫
        (categoryChainComplexPushforward (Over.forget _) M).f n =
      ιCategoryChainComplex M σ :=
  -- The two summands differ by the equality `frontOver_last_comp_forget`; their sources are both
  -- `M.obj (σ.obj 0)` by definition, so the transport is an identity.
  (ιCategoryChainComplex_pushforward_f (Over.forget _) M _).trans
    ((ιCategoryChainComplex_congr M σ.frontOver_last_comp_forget rfl).trans (id_comp _))

/-- A string `τ` over `t` is the image of the front face of its underlying string over its last
object, under `Over.map` of the structure map of that last object. -/
@[reassoc]
private lemma ιCategoryChainComplex_frontOver_last_overMap_f {n : ℕ} {t : C}
    (τ : ComposableArrows (Over t) n) :
    ιCategoryChainComplex (Over.forget _ ⋙ M)
        (ComposableArrows.frontOver (τ ⋙ Over.forget t) (Fin.last n)) ≫
        (categoryChainComplexPushforward (Over.map (τ.obj (Fin.last n)).hom)
          (Over.forget t ⋙ M)).f n =
      ιCategoryChainComplex (Over.forget t ⋙ M) τ :=
  -- As above, using `frontOver_last_comp_map`. The two strings start at different objects over
  -- `t`, with the same underlying object, so the transport is again an identity.
  (ιCategoryChainComplex_pushforward_f (Over.map (τ.obj (Fin.last n)).hom) (Over.forget t ⋙ M)
    _).trans ((ιCategoryChainComplex_congr (Over.forget t ⋙ M)
      (ComposableArrows.frontOver_last_comp_map τ)
      (congrArg (·.obj 0) (ComposableArrows.frontOver_last_comp_map τ))).trans
      (id_comp _))

/-- In each degree, the category chain complex of `M` is the colimit of those of the restrictions
of `M` to the slices `Over t`: a string is a string over its last object, in a universal way. -/
private def isColimitCategoryChainComplexOverCoconeEval (n : ℕ) :
    IsColimit ((HomologicalComplex.eval A _ n).mapCocone (categoryChainComplexOverCocone M)) where
  desc s := descCategoryChainComplex M fun σ ↦
    ιCategoryChainComplex (Over.forget _ ⋙ M) (σ.frontOver (Fin.last n)) ≫ s.ι.app _
  fac s t := categoryChainComplex_hom_ext fun τ ↦
    -- The leg at `t` sends the summand of `τ` to that of its underlying string, which `desc` sends
    -- through the front face over its last object; `s.w` moves it back to `t`.
    ((ιCategoryChainComplex_pushforward_f_assoc _ _ _ _).trans
      (ιCategoryChainComplex_desc _ _ _)).trans
      ((congrArg (_ ≫ ·) (s.w (τ.obj (Fin.last n)).hom).symm).trans
        (ιCategoryChainComplex_frontOver_last_overMap_f_assoc M τ _))
  uniq s m hm := categoryChainComplex_hom_ext fun σ ↦ by
    rw [ιCategoryChainComplex_desc, ← hm]
    exact (ιCategoryChainComplex_frontOver_last_pushforward_f_assoc M σ m).symm

/-- **The category chain complex is the colimit of those of the slices.** The category chain
complex of `M` is the colimit over `t : C` of the category chain complexes of the restrictions
`Over.forget t ⋙ M` of `M` to the slices `Over t`. -/
def isColimitCategoryChainComplexOverCocone : IsColimit (categoryChainComplexOverCocone M) :=
  HomologicalComplex.isColimitOfEval _ _ (isColimitCategoryChainComplexOverCoconeEval M)

end Diagram

section Resolution

variable [Preadditive A] [CategoryWithHomology A] [HasColimitsOfShape C A]
  [HasExactColimitsOfShape C A] (M : C ⥤ A)

/-- **Higher category homology vanishes when colimits are exact.** If colimits of shape `C` are
exact in `A` (for instance, `C` is a small filtered category and `A` is a Grothendieck abelian
category), then `Hₙ₊₁(C, M) = 0`. -/
theorem isZero_categoryHomology_succ_of_hasExactColimitsOfShape (n : ℕ) :
    IsZero (categoryHomology M (n + 1)) :=
  (isColimitOfPreserves (HomologicalComplex.homologyFunctor A _ (n + 1))
    (isColimitCategoryChainComplexOverCocone M)).isZero_pt
    (Functor.isZero _ fun t ↦
      isZero_categoryHomology_succ_of_isTerminal (Over.forget t ⋙ M) Over.mkIdTerminal n)

/-- **The category chain complex resolves the colimit when colimits are exact.** If colimits of
shape `C` are exact in `A`, the augmentation `categoryChainComplex M ⟶ colimit M` is a
quasi-isomorphism. -/
theorem quasiIso_categoryChainComplexToSingle₀_of_hasExactColimitsOfShape :
    QuasiIso (categoryChainComplexToSingle₀ M) :=
  (quasiIso_categoryChainComplexToSingle₀_iff M).2
    (isZero_categoryHomology_succ_of_hasExactColimitsOfShape M)

/-- **Osofsky's projective resolution of a colimit of projective objects.** If colimits of shape
`C` are exact in `A` and the values of `M` are projective, the category chain complex of `M` is a
projective resolution of `colimit M`. -/
-- Exposed so that its complex is the category chain complex, as its `simp` lemmas state. The term
-- of degree `n` of the alternating face map complex is the `n`-simplices of the simplicial object,
-- presented as a coproduct by `isColimitCategorySimplicialObjectXCofan`.
@[expose]
def categoryChainComplexProjectiveResolution [∀ c, Projective (M.obj c)] :
    ProjectiveResolution (colimit M) where
  complex := categoryChainComplex M
  projective n := Projective.of_isColimit_cofan (isColimitCategorySimplicialObjectXCofan M n)
  π := categoryChainComplexToSingle₀ M
  quasiIso := quasiIso_categoryChainComplexToSingle₀_of_hasExactColimitsOfShape M

@[simp]
lemma categoryChainComplexProjectiveResolution_complex [∀ c, Projective (M.obj c)] :
    (categoryChainComplexProjectiveResolution M).complex = categoryChainComplex M :=
  (rfl)

@[simp]
lemma categoryChainComplexProjectiveResolution_π [∀ c, Projective (M.obj c)] :
    (categoryChainComplexProjectiveResolution M).π = categoryChainComplexToSingle₀ M :=
  (rfl)

end Resolution

end CategoryTheory.Functor
