/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Homology.DerivedColimit
public import TauCeti.CategoryTheory.Preadditive.Projective.Basic
import Mathlib.Order.LatticeIntervals
import TauCeti.Algebra.Homology.HomologicalComplex.Colimits
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Homology.Terminal

/-!
# Category homology of a directed set

Let `I` be a preorder and `M : I ⥤ A` a diagram in an abelian category `A` with coproducts, in
which colimits of shape `I` are exact; for instance `I` is directed and `A` is a Grothendieck
abelian category. Then the higher category homology `Hₙ₊₁(I, M)` vanishes
(`TauCeti.isZero_categoryHomology_succ_of_hasExactColimitsOfShape`), so the category chain complex

`⋯ → ∐_{j₀ ≤ j₁ ≤ j₂} M(j₀) → ∐_{j₀ ≤ j₁} M(j₀) → ∐_{j₀} M(j₀)`

resolves `colimit M` (`TauCeti.quasiIso_categoryChainComplexToSingle₀_of_hasExactColimitsOfShape`).
If moreover the values of `M` are projective, this is a projective resolution of `colimit M`
(`TauCeti.categoryChainComplexProjectiveResolution`). This is B. L. Osofsky's projective
resolution of a directed module (Osofsky, *Homological dimension and the continuum hypothesis*,
§2 and Proposition 3.1), stated for diagrams in an abelian category. Osofsky takes for `I` the free
generators `x` of the module, ordered by inclusion of the free cyclic submodules `xR`, and for `M`
the diagram `x ↦ xR`; his summands are indexed by the chains `x₀ > x₁ > ⋯ > xₙ` without
repetitions, while the chains here may repeat vertices.

The proof restricts `M` to the intervals `Set.Iic t`. Each of them has a greatest element, so the
higher category homology of the restriction vanishes
(`TauCeti.isZero_categoryHomology_succ_of_isTerminal`). Every chain of `I` lies in the interval
below its last vertex, so the category chain complex of `M` is the colimit over `t : I` of those of
the restrictions (`TauCeti.isColimitCategoryChainComplexIicCocone`), and exactness of colimits of
shape `I` carries the vanishing to the colimit.

## Main definitions

* `TauCeti.categoryChainComplexIic M`: the diagram, indexed by `t : I`, of the category chain
  complexes of the restrictions of `M` to the intervals `Set.Iic t`.
* `TauCeti.categoryChainComplexIicCocone M`: its cocone with point `categoryChainComplex M`, whose
  legs are the pushforwards along the inclusions `Set.Iic t ⥤ I`.
* `TauCeti.categoryChainComplexProjectiveResolution M`: the projective resolution of `colimit M`
  by the category chain complex, when the values of `M` are projective.

## References

* B. L. Osofsky, *Homological dimension and the continuum hypothesis*, Trans. Amer. Math. Soc. 132
  (1968), 217–230, §2 and Proposition 3.1.
-/

@[expose] public section

noncomputable section

open CategoryTheory Category Limits

universe u u' v'

namespace TauCeti

variable {I : Type u} [Preorder I] {A : Type u'} [Category.{v'} A]

section Iic

/-- The inclusion functor of the interval `Set.Iic t` into `I`. -/
abbrev iicFunctor (t : I) : Set.Iic t ⥤ I :=
  (OrderHom.Subtype.val (· ∈ Set.Iic t)).monotone.functor

/-- The inclusion functor `Set.Iic t ⥤ Set.Iic t'` of intervals, for `t ≤ t'`. -/
abbrev iicMapFunctor {t t' : I} (h : t ≤ t') : Set.Iic t ⥤ Set.Iic t' :=
  (show Monotone (Set.inclusion (Set.Iic_subset_Iic.2 h)) from fun _ _ hab ↦ hab).functor

/-- A chain of `I` whose last vertex lies below `t`, as a chain of the interval `Set.Iic t`. -/
def iicLift {n : ℕ} (σ : ComposableArrows I n) {t : I} (h : σ.right ≤ t) :
    ComposableArrows (Set.Iic t) n :=
  (show Monotone fun i : Fin (n + 1) ↦
      (⟨σ.obj i, (leOfHom (σ.map (homOfLE (Fin.le_last i)))).trans h⟩ : Set.Iic t) from
    fun _ _ hij ↦ leOfHom (σ.map (homOfLE hij))).functor

lemma iicFunctor_mapComposableArrows_iicLift {n : ℕ} (σ : ComposableArrows I n) {t : I}
    (h : σ.right ≤ t) : ((iicFunctor t).mapComposableArrows n).obj (iicLift σ h) = σ :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ Subsingleton.elim _ _

lemma iicMapFunctor_mapComposableArrows_iicLift {n : ℕ} {t : I}
    (τ : ComposableArrows (Set.Iic t) n) :
    ((iicMapFunctor τ.right.property).mapComposableArrows n).obj
      (iicLift (((iicFunctor t).mapComposableArrows n).obj τ) le_rfl) = τ :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ Subsingleton.elim _ _

end Iic

variable [HasCoproducts.{u} A]

section Diagram

variable [Preadditive A] (M : I ⥤ A)

/-- The diagram, indexed by `t : I`, of the category chain complexes of the restrictions of `M` to
the intervals `Set.Iic t`, with the pushforwards along the inclusions of intervals. -/
def categoryChainComplexIic : I ⥤ ChainComplex A ℕ where
  obj t := categoryChainComplex (iicFunctor t ⋙ M)
  map {_ t'} h := categoryChainComplexPushforward (iicMapFunctor (leOfHom h)) (iicFunctor t' ⋙ M)
  map_id t := categoryChainComplexPushforward_id (iicFunctor t ⋙ M)
  map_comp {_ _ t''} h h' :=
    categoryChainComplexPushforward_comp (iicMapFunctor (leOfHom h)) (iicMapFunctor (leOfHom h'))
      (iicFunctor t'' ⋙ M)

@[simp]
lemma categoryChainComplexIic_obj (t : I) :
    (categoryChainComplexIic M).obj t = categoryChainComplex (iicFunctor t ⋙ M) :=
  rfl

@[simp]
lemma categoryChainComplexIic_map {t t' : I} (h : t ⟶ t') :
    (categoryChainComplexIic M).map h =
      categoryChainComplexPushforward (iicMapFunctor (leOfHom h)) (iicFunctor t' ⋙ M) :=
  rfl

/-- The cocone over `categoryChainComplexIic M` with point `categoryChainComplex M`, whose legs are
the pushforwards along the inclusions `Set.Iic t ⥤ I`. -/
def categoryChainComplexIicCocone : Cocone (categoryChainComplexIic M) where
  pt := categoryChainComplex M
  ι :=
    { app t := categoryChainComplexPushforward (iicFunctor t) M
      naturality {_ t'} h :=
        (categoryChainComplexPushforward_comp (iicMapFunctor (leOfHom h)) (iicFunctor t')
          M).symm.trans (comp_id _).symm }

@[simp]
lemma categoryChainComplexIicCocone_pt :
    (categoryChainComplexIicCocone M).pt = categoryChainComplex M :=
  rfl

@[simp]
lemma categoryChainComplexIicCocone_ι_app (t : I) :
    (categoryChainComplexIicCocone M).ι.app t = categoryChainComplexPushforward (iicFunctor t) M :=
  rfl

/-- The summand of a chain of `I` lifted to an interval is sent to the summand of the chain by the
pushforward along the inclusion of the interval. -/
@[reassoc]
lemma ιCategoryChainComplex_iicLift_pushforward {n : ℕ} (σ : ComposableArrows I n) {t : I}
    (h : σ.right ≤ t) :
    ιCategoryChainComplex (iicFunctor t ⋙ M) (iicLift σ h) ≫
        (categoryChainComplexPushforward (iicFunctor t) M).f n =
      ιCategoryChainComplex M σ :=
  (ιCategoryChainComplex_pushforward_f _ _ _).trans
    ((ιCategoryChainComplex_congr M (iicFunctor_mapComposableArrows_iicLift σ h) rfl).trans
      (id_comp _))

/-- The summand of a chain of `Set.Iic t`, lifted to the interval below its last vertex, is sent
back to the summand of the chain by the pushforward along the inclusion of intervals. -/
@[reassoc]
lemma ιCategoryChainComplex_iicLift_pushforward_iicMapFunctor {n : ℕ} {t : I}
    (τ : ComposableArrows (Set.Iic t) n) :
    ιCategoryChainComplex (iicFunctor (((iicFunctor t).mapComposableArrows n).obj τ).right ⋙ M)
        (iicLift (((iicFunctor t).mapComposableArrows n).obj τ) le_rfl) ≫
        (categoryChainComplexPushforward (iicMapFunctor τ.right.property)
          (iicFunctor t ⋙ M)).f n =
      ιCategoryChainComplex (iicFunctor t ⋙ M) τ :=
  (ιCategoryChainComplex_pushforward_f (iicMapFunctor τ.right.property) (iicFunctor t ⋙ M) _).trans
    ((ιCategoryChainComplex_congr _ (iicMapFunctor_mapComposableArrows_iicLift τ) rfl).trans
      (id_comp _))

/-- In each degree, the category chain complex of `M` is the colimit of those of the restrictions of
`M` to the intervals `Set.Iic t`: every chain lies in the interval below its last vertex. -/
def isColimitCategoryChainComplexIicCoconeEval (n : ℕ) :
    IsColimit ((HomologicalComplex.eval A _ n).mapCocone (categoryChainComplexIicCocone M)) where
  desc s := descCategoryChainComplex M fun σ ↦
    ιCategoryChainComplex (iicFunctor σ.right ⋙ M) (iicLift σ le_rfl) ≫ s.ι.app σ.right
  fac s t := categoryChainComplex_hom_ext fun τ ↦ by
    dsimp
    rw [ιCategoryChainComplex_pushforward_f_assoc, ιCategoryChainComplex_desc]
    exact (congrArg (_ ≫ ·) (s.w (homOfLE τ.right.property)).symm).trans
      (ιCategoryChainComplex_iicLift_pushforward_iicMapFunctor_assoc M τ _)
  uniq s m hm := categoryChainComplex_hom_ext fun σ ↦ by
    rw [ιCategoryChainComplex_desc, ← hm]
    exact (ιCategoryChainComplex_iicLift_pushforward_assoc M σ le_rfl m).symm

/-- The category chain complex of `M` is the colimit of the category chain complexes of the
restrictions of `M` to the intervals `Set.Iic t`. -/
def isColimitCategoryChainComplexIicCocone : IsColimit (categoryChainComplexIicCocone M) :=
  HomologicalComplex.isColimitOfEval _ _ (isColimitCategoryChainComplexIicCoconeEval M)

end Diagram

section Resolution

variable [Abelian A] [HasColimitsOfShape I A] [HasExactColimitsOfShape I A] (M : I ⥤ A)

/-- **Higher category homology of a directed set vanishes.** If colimits of shape `I` are exact in
`A` (for instance, `I` is directed and `A` is a Grothendieck abelian category), then
`Hₙ₊₁(I, M) = 0`. -/
theorem isZero_categoryHomology_succ_of_hasExactColimitsOfShape (n : ℕ) :
    IsZero (categoryHomology M (n + 1)) :=
  (IsZero.iff_id_eq_zero _).2 <|
    (isColimitOfPreserves (HomologicalComplex.homologyFunctor A _ (n + 1))
      (isColimitCategoryChainComplexIicCocone M)).hom_ext fun t ↦
        (isZero_categoryHomology_succ_of_isTerminal (iicFunctor t ⋙ M) isTerminalTop n).eq_of_src
          _ _

/-- **The category chain complex of a directed set resolves the colimit.** If colimits of shape
`I` are exact in `A`, the augmentation `categoryChainComplex M ⟶ colimit M` is a
quasi-isomorphism. -/
theorem quasiIso_categoryChainComplexToSingle₀_of_hasExactColimitsOfShape :
    QuasiIso (categoryChainComplexToSingle₀ M) :=
  (quasiIso_categoryChainComplexToSingle₀_iff M).2
    (isZero_categoryHomology_succ_of_hasExactColimitsOfShape M)

/-- **Osofsky's projective resolution of a colimit of projective objects.** If colimits of shape
`I` are exact in `A` and the values of `M` are projective, the category chain complex of `M` is a
projective resolution of `colimit M`. -/
def categoryChainComplexProjectiveResolution [∀ i, Projective (M.obj i)] :
    ProjectiveResolution (colimit M) where
  complex := categoryChainComplex M
  projective n := Projective.of_isColimit_cofan (isColimitCategorySimplicialObjectXCofan M n)
  π := categoryChainComplexToSingle₀ M
  quasiIso := quasiIso_categoryChainComplexToSingle₀_of_hasExactColimitsOfShape M

@[simp]
lemma categoryChainComplexProjectiveResolution_complex [∀ i, Projective (M.obj i)] :
    (categoryChainComplexProjectiveResolution M).complex = categoryChainComplex M :=
  rfl

@[simp]
lemma categoryChainComplexProjectiveResolution_π [∀ i, Projective (M.obj i)] :
    (categoryChainComplexProjectiveResolution M).π = categoryChainComplexToSingle₀ M :=
  rfl

end Resolution

end TauCeti
