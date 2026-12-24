/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FixedRestriction
public import TauCeti.AlgebraicTopology.Quasicategory.HasLimits
public import TauCeti.AlgebraicTopology.Quasicategory.LeftTensored

/-!
# Linear functors between left-tensored quasicategories

Let `p : X ⟶ N(LM^⊗)` and `q : Y ⟶ N(LM^⊗)` be left-tensored quasicategories over a common
monoidal quasicategory `A ⟶ N(Assoc^⊗)`, included in both by maps `i : A ⟶ X` and `j : A ⟶ Y` over
`N(LM^⊗)` (typically exhibiting `A` as the restriction of `p` and of `q` to the algebra color, as in
`SSet.LeftTensoredQuasicategory.monoidalQuasicategory_of_isPullback`). A *linear functor* is a map
`F : X ⟶ Y` over `N(LM^⊗)` which preserves coCartesian edges and is the identity on the common
monoidal part, `i ≫ F = j`. The quasicategory of linear functors `SSet.linearFunctors i j h` is the
full subquasicategory of the relative functors with prescribed restriction `j` along `i`
(`SSet.ihomOver.fixedRestriction.coCartesianFunctors`) spanned by these maps, with all relative
natural transformations between them that restrict to the identity of `j`.

The *underlying functor* of a linear functor is its map of module quasicategories, the fibres over
the module color `m` (`SSet.LeftTensoredQuasicategory.moduleFiber`). It is the simplicial map
`SSet.linearFunctors.underlying` from linear functors to the functor quasicategory
`Fun(M_X, M_Y)`, which sends identities to the identity and composites to composites
(`SSet.linearFunctors.id_underlying`, `SSet.linearFunctors.comp_underlying`). On the algebra
color, on the other hand, a linear functor is the identity of the common monoidal part
(`SSet.linearFunctors.fiberMap_color_a`). Since categorical equivalences on all fibres are detected
on the fibres over the two colors
(`SSet.LeftTensoredQuasicategory.isCategoricalEquivalence_fiberMap_of_colors`), a linear functor
is a categorical equivalence on every fibre exactly when its underlying functor is one.

The identities and composites of linear functors are those of
`SSet.ihomOver.fixedRestriction.coCartesianFunctors`. The linear functors whose underlying functor
preserves colimits, sending every colimit cocone `SSet.coslice.IsColimit` of the module
quasicategory of `p` to a colimit cocone (`SSet.PreservesColimitsOfSize` for diagrams indexed by
simplicial sets of the universe of `X`), span a full subquasicategory
`SSet.colimitPreservingLinearFunctors i j h`, which contains the identities and is closed under
composition. Preservation of colimits indexed by a smaller universe follows by
`SSet.preservesColimitsOfSize_shrink`.

## Main definitions

* `SSet.linearFunctors i j h`: the quasicategory of linear functors.
* `SSet.linearFunctors.underlying i j h`: the underlying functor of module quasicategories.
* `SSet.linearFunctors.idVertex p i`, `SSet.linearFunctors.compVertex F G`: the identity linear
  functor and the composite of two linear functors, as vertices of the linear functors.
* `SSet.colimitPreservingLinearFunctors i j h`: the linear functors whose underlying functor
  preserves colimits, with their identities `SSet.colimitPreservingLinearFunctors.id`
  and composites `SSet.colimitPreservingLinearFunctors.comp`.

## Main results

* `SSet.linearFunctors.forall_isCategoricalEquivalence_fiberMap_iff`: a linear functor induces
  categorical equivalences on every fibre over `LM` exactly when its underlying functor of module
  quasicategories is a categorical equivalence.

## References

* J. Lurie, *Higher Algebra*, §4.2.1 (left-tensored ∞-categories) and §4.6.2 (the ∞-category
  `LinFun_C(M, N)` of linear functors).
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial
  TauCeti

namespace SSet

open LeftTensoredQuasicategory
open ihomOver.fixedRestriction.coCartesianFunctors (obj₀EquivCoCartesianFunctor
  toCoCartesianFunctors ihomObj₀Equiv_toCoCartesianFunctors_evalFiber_app)

variable {A X Y Z W : SSet.{u}} {p : X ⟶ nerve LM.{u}} {q : Y ⟶ nerve LM.{u}}
  {r : Z ⟶ nerve LM.{u}} {s : W ⟶ nerve LM.{u}}

/-- The quasicategory of linear functors from `p : X ⟶ N(LM^⊗)` to `q : Y ⟶ N(LM^⊗)` relative to
the inclusions `i : A ⟶ X` and `j : A ⟶ Y` of a common monoidal part: the maps `X ⟶ Y` over
`N(LM^⊗)` preserving coCartesian edges whose restriction along `i` is `j`, with the relative
natural transformations between them that restrict to the identity of `j`. It is a quasicategory
when `i` is a monomorphism and `q` is an inner fibration. -/
noncomputable abbrev linearFunctors (i : A ⟶ X) (j : A ⟶ Y) (h : j ≫ q = i ≫ p) :
    (ihomOver.fixedRestriction (q := q) i ⟨j, h⟩ : SSet).Subcomplex :=
  ihomOver.fixedRestriction.coCartesianFunctors i ⟨j, h⟩

namespace linearFunctors

/-- The underlying functor of module quasicategories: evaluation of linear functors, and of the
natural transformations between them, on the fibres over the module color `m`. -/
noncomputable def underlying (i : A ⟶ X) (j : A ⟶ Y) (h : j ≫ q = i ≫ p) :
    (linearFunctors i j h : SSet) ⟶ (ihom (moduleFiber p : SSet)).obj (moduleFiber q : SSet) :=
  toCoCartesianFunctors i ⟨j, h⟩ ≫ (SSet.coCartesianFunctors p q).ι ≫
    ihomOver.evalFiber p q LM.Color.m.vertex

/-- The underlying functor is the evaluation on module fibres of the underlying relative
functor. -/
lemma underlying_eq (i : A ⟶ X) (j : A ⟶ Y) (h : j ≫ q = i ≫ p) :
    underlying i j h = (linearFunctors i j h).ι ≫ (ihomOver.fixedRestriction i ⟨j, h⟩).ι ≫
      ihomOver.evalFiber p q LM.Color.m.vertex := by
  rw [underlying, ← ihomOver.fixedRestriction.coCartesianFunctors.toCoCartesianFunctors_ι_assoc]

/-- On vertices, the underlying functor of a linear functor is its map of module
quasicategories. -/
@[simp]
lemma ihomObj₀Equiv_underlying_app (i : A ⟶ X) (j : A ⟶ Y) (h : j ≫ q = i ≫ p)
    (v : (linearFunctors i j h : SSet) _⦋0⦌) :
    dsimp% ihomObj₀Equiv _ _ ((underlying i j h).app _ v) =
      (obj₀EquivCoCartesianFunctor i ⟨j, h⟩ v).val.fiberMap
        LM.Color.m.vertex := by
  rw [underlying]
  exact ihomObj₀Equiv_toCoCartesianFunctors_evalFiber_app i ⟨j, h⟩ _ v

/-- The underlying functor of the identity linear functor is the identity. -/
@[reassoc (attr := simp)]
lemma id_underlying (i : A ⟶ X) :
    ihomOver.fixedRestriction.coCartesianFunctors.id i ≫ underlying i i (rfl : i ≫ p = i ≫ p) =
      MonoidalClosed.id (moduleFiber p : SSet) := by
  rw [underlying, ihomOver.fixedRestriction.coCartesianFunctors.id_toCoCartesianFunctors_assoc,
    SSet.coCartesianFunctors.id_ι_assoc, ihomOver.id_evalFiber]

/-- The underlying functor of a composite of linear functors is the composite of the underlying
functors. -/
@[reassoc]
lemma comp_underlying (i : A ⟶ X) (j : A ⟶ Y) (k : A ⟶ Z) (hj : j ≫ q = i ≫ p)
    (hk : k ≫ r = j ≫ q) :
    ihomOver.fixedRestriction.coCartesianFunctors.comp i ⟨j, hj⟩ ⟨k, hk⟩ ≫
        underlying i k (hk.trans hj) =
      (underlying i j hj ⊗ₘ underlying j k hk) ≫
        MonoidalClosed.comp (moduleFiber p : SSet) (moduleFiber q : SSet)
          (moduleFiber r : SSet) := by
  rw [underlying, ihomOver.fixedRestriction.coCartesianFunctors.comp_toCoCartesianFunctors_assoc]
  simp [underlying, ihomOver.comp_evalFiber]

/-- **A linear functor is the identity on the common monoidal part.** When `i` and `j` exhibit `A`
as the restrictions of `p` and of `q` to the algebra color, the map of fibres over the algebra
color `a` of every linear functor is the identification of the two fibres with the underlying
quasicategory of `A`. -/
lemma fiberMap_color_a {pA : A ⟶ nerve Assoc.{u}} {i : A ⟶ X} {j : A ⟶ Y}
    (sqX : IsPullback i pA p (nerveMap Assoc.toLM.{u}))
    (sqY : IsPullback j pA q (nerveMap Assoc.toLM.{u}))
    (v : (linearFunctors i j (sqY.w.trans sqX.w.symm) : SSet) _⦋0⦌) :
    (obj₀EquivCoCartesianFunctor i ⟨j, _⟩ v).val.fiberMap
        LM.Color.a.vertex =
      (algebraFiberIsoOfIsPullback sqX).inv ≫ (algebraFiberIsoOfIsPullback sqY).hom := by
  rw [← cancel_epi (algebraFiberIsoOfIsPullback sqX).hom,
    ← cancel_mono (fiber q LM.Color.a.vertex).ι]
  simp only [Iso.hom_inv_id_assoc, Category.assoc, fiber.map_ι,
    algebraFiberIsoOfIsPullback_hom_ι_assoc, algebraFiberIsoOfIsPullback_hom_ι,
    (obj₀EquivCoCartesianFunctor i ⟨j, _⟩ v).property]

/-- A linear functor induces categorical equivalences on every fibre over `LM` if and only if
its underlying functor of module quasicategories is a categorical equivalence. Here `sqX` and
`sqY` exhibit the two restrictions to the algebra color as the common monoidal quasicategory. -/
theorem forall_isCategoricalEquivalence_fiberMap_iff [LeftTensoredQuasicategory p]
    [LeftTensoredQuasicategory q] {pA : A ⟶ nerve Assoc.{u}} {i : A ⟶ X} {j : A ⟶ Y}
    (sqX : IsPullback i pA p (nerveMap Assoc.toLM.{u}))
    (sqY : IsPullback j pA q (nerveMap Assoc.toLM.{u}))
    (F : (linearFunctors i j (sqY.w.trans sqX.w.symm) : SSet) _⦋0⦌) :
    (∀ b : (nerve LM.{u}) _⦋0⦌, QCat.IsCategoricalEquivalence
      (X := ⟨fiber p b, inferInstance⟩) (Y := ⟨fiber q b, inferInstance⟩)
      (ObjectProperty.homMk ((obj₀EquivCoCartesianFunctor i ⟨j, _⟩ F).val.fiberMap b))) ↔
    QCat.IsCategoricalEquivalence (X := ⟨moduleFiber p, inferInstance⟩)
      (Y := ⟨moduleFiber q, inferInstance⟩) (ObjectProperty.homMk
        (ihomObj₀Equiv _ _ ((underlying i j (sqY.w.trans sqX.w.symm)).app _ F))) := by
  rw [ihomObj₀Equiv_underlying_app]
  refine ⟨fun h ↦ h LM.Color.m.vertex, fun h ↦ ?_⟩
  apply (obj₀EquivCoCartesianFunctor i ⟨j, _⟩ F).val.isCategoricalEquivalence_fiberMap_of_colors
  intro c
  cases c with
  | m => exact h
  | a =>
    rw [fiberMap_color_a sqX sqY F]
    let e : (⟨algebraFiber p, inferInstance⟩ : QCat) ≅ ⟨algebraFiber q, inferInstance⟩ :=
      ObjectProperty.isoMk _ ((algebraFiberIsoOfIsPullback sqX).symm ≪≫
        algebraFiberIsoOfIsPullback sqY)
    exact QCat.IsCategoricalEquivalence.of_isIso e.hom

/-! ### Identities and composites on vertices -/

section Vertices

variable {i : A ⟶ X} {j : A ⟶ Y} {k : A ⟶ Z} {l : A ⟶ W}

/-- Two linear functors are equal when their underlying maps of total spaces are. -/
lemma vertex_ext {h : j ≫ q = i ≫ p} {F F' : (linearFunctors i j h : SSet) _⦋0⦌}
    (hF : (obj₀EquivCoCartesianFunctor i ⟨j, h⟩ F).val.hom =
      (obj₀EquivCoCartesianFunctor i ⟨j, h⟩ F').val.hom) : F = F' :=
  (obj₀EquivCoCartesianFunctor i ⟨j, h⟩).injective (Subtype.ext (CoCartesianFunctor.ext hF))

variable (p i) in
/-- The identity linear functor of `p`, as a vertex of the linear functors from `p` to `p`. -/
noncomputable def idVertex : (linearFunctors i i (rfl : i ≫ p = i ≫ p) : SSet) _⦋0⦌ :=
  unitHomEquiv _ (ihomOver.fixedRestriction.coCartesianFunctors.id i)

variable (p i) in
/-- The identity vertex is the value of the simplicial identity at the point. -/
lemma idVertex_eq :
    idVertex p i = unitHomEquiv _ (ihomOver.fixedRestriction.coCartesianFunctors.id i) :=
  (rfl)

/-- The coCartesian functor of the identity linear functor is the identity. -/
@[simp]
lemma obj₀EquivCoCartesianFunctor_idVertex :
    dsimp% (obj₀EquivCoCartesianFunctor i ⟨i, rfl⟩ (idVertex p i)).val = CoCartesianFunctor.id p :=
  ihomOver.fixedRestriction.coCartesianFunctors.obj₀EquivCoCartesianFunctor_id_app i _

/-- The composite of a linear functor `F` from `p` to `q` and a linear functor `G` from `q` to `r`,
as a vertex of the linear functors from `p` to `r`. -/
noncomputable def compVertex {hj : j ≫ q = i ≫ p} {hk : k ≫ r = j ≫ q}
    (F : (linearFunctors i j hj : SSet) _⦋0⦌) (G : (linearFunctors j k hk : SSet) _⦋0⦌) :
    (linearFunctors i k (hk.trans hj) : SSet) _⦋0⦌ :=
  (ihomOver.fixedRestriction.coCartesianFunctors.comp i ⟨j, hj⟩ ⟨k, hk⟩).app _ (F, G)

/-- The composite of two vertices is the value of the simplicial composition at their pair. -/
lemma compVertex_eq {hj : j ≫ q = i ≫ p} {hk : k ≫ r = j ≫ q}
    (F : (linearFunctors i j hj : SSet) _⦋0⦌) (G : (linearFunctors j k hk : SSet) _⦋0⦌) :
    compVertex F G =
      (ihomOver.fixedRestriction.coCartesianFunctors.comp i ⟨j, hj⟩ ⟨k, hk⟩).app _ (F, G) :=
  (rfl)

/-- The coCartesian functor of a composite of linear functors is the composite of their coCartesian
functors. -/
@[simp]
lemma obj₀EquivCoCartesianFunctor_compVertex {hj : j ≫ q = i ≫ p} {hk : k ≫ r = j ≫ q}
    (F : (linearFunctors i j hj : SSet) _⦋0⦌) (G : (linearFunctors j k hk : SSet) _⦋0⦌) :
    dsimp% (obj₀EquivCoCartesianFunctor i ⟨k, hk.trans hj⟩ (compVertex F G)).val =
      (obj₀EquivCoCartesianFunctor i ⟨j, hj⟩ F).val.comp
        (obj₀EquivCoCartesianFunctor j ⟨k, hk⟩ G).val :=
  ihomOver.fixedRestriction.coCartesianFunctors.obj₀EquivCoCartesianFunctor_comp_app i ⟨j, hj⟩
    ⟨k, hk⟩ F G

/-- The identity linear functor is a left unit for the composition of linear functors. -/
@[simp]
lemma idVertex_compVertex {h : j ≫ q = i ≫ p} (F : (linearFunctors i j h : SSet) _⦋0⦌) :
    compVertex (idVertex p i) F = F :=
  vertex_ext (by simp)

/-- The identity linear functor is a right unit for the composition of linear functors. -/
@[simp]
lemma compVertex_idVertex {h : j ≫ q = i ≫ p} (F : (linearFunctors i j h : SSet) _⦋0⦌) :
    compVertex F (idVertex q j) = F :=
  vertex_ext (by simp)

/-- The composition of linear functors is associative. -/
lemma compVertex_assoc {hj : j ≫ q = i ≫ p} {hk : k ≫ r = j ≫ q} {hl : l ≫ s = k ≫ r}
    (F : (linearFunctors i j hj : SSet) _⦋0⦌) (G : (linearFunctors j k hk : SSet) _⦋0⦌)
    (H : (linearFunctors k l hl : SSet) _⦋0⦌) :
    compVertex (compVertex F G) H = compVertex F (compVertex G H) :=
  vertex_ext (by simp)

end Vertices

end linearFunctors

/-! ### Linear functors preserving colimits -/

/-- The full subquasicategory of the linear functors whose underlying functor of module
quasicategories preserves colimits: it sends every colimit cocone `SSet.coslice.IsColimit`, over a
diagram indexed by a simplicial set of the universe of `X`, to a colimit cocone. Natural
transformations between such linear functors carry no further condition. -/
noncomputable def colimitPreservingLinearFunctors (i : A ⟶ X) (j : A ⟶ Y) (h : j ≫ q = i ≫ p) :
    (linearFunctors i j h : SSet).Subcomplex :=
  (linearFunctors i j h : SSet).fullEnhancedSubcategory fun v ↦
    PreservesColimitsOfSize.{u, u}
      ((obj₀EquivCoCartesianFunctor i ⟨j, h⟩ v).val.fiberMap
        LM.Color.m.vertex)

/-- The full-subcategory presentation of the colimit-preserving linear functors. -/
lemma colimitPreservingLinearFunctors_eq_fullEnhancedSubcategory (i : A ⟶ X) (j : A ⟶ Y)
    (h : j ≫ q = i ≫ p) :
    colimitPreservingLinearFunctors i j h =
      (linearFunctors i j h : SSet).fullEnhancedSubcategory fun v ↦
        PreservesColimitsOfSize.{u, u}
          ((obj₀EquivCoCartesianFunctor i ⟨j, h⟩ v).val.fiberMap
            LM.Color.m.vertex) :=
  (rfl)

/-- A linear functor belongs to the colimit-preserving linear functors exactly when its underlying
functor preserves colimits. -/
@[simp]
lemma mem_colimitPreservingLinearFunctors_obj_zero_iff (i : A ⟶ X) (j : A ⟶ Y)
    (h : j ≫ q = i ≫ p) (v : (linearFunctors i j h : SSet) _⦋0⦌) :
    v ∈ (colimitPreservingLinearFunctors i j h).obj (Opposite.op ⦋0⦌) ↔
      PreservesColimitsOfSize.{u, u}
        ((obj₀EquivCoCartesianFunctor i ⟨j, h⟩ v).val.fiberMap
          LM.Color.m.vertex) := by
  rw [colimitPreservingLinearFunctors_eq_fullEnhancedSubcategory,
    mem_fullEnhancedSubcategory_obj_zero_iff]

/-- A family of linear functors consists of colimit-preserving linear functors exactly when its
linear functor at each parameter vertex is colimit-preserving. Natural transformations carry no
additional condition. -/
@[simp]
lemma range_le_colimitPreservingLinearFunctors_iff (i : A ⟶ X) (j : A ⟶ Y)
    (h : j ≫ q = i ≫ p) {P : SSet.{u}} (φ : P ⟶ linearFunctors i j h) :
    Subcomplex.range φ ≤ colimitPreservingLinearFunctors i j h ↔
      ∀ z : P _⦋0⦌, PreservesColimitsOfSize.{u, u}
        ((obj₀EquivCoCartesianFunctor i ⟨j, h⟩ (φ.app _ z)).val.fiberMap
          LM.Color.m.vertex) := by
  rw [colimitPreservingLinearFunctors_eq_fullEnhancedSubcategory,
    range_le_fullEnhancedSubcategory_iff]

namespace colimitPreservingLinearFunctors

/-- The inclusion of the colimit-preserving linear functors is fully faithful. -/
instance isFullyFaithful_ι (i : A ⟶ X) (j : A ⟶ Y) (h : j ≫ q = i ≫ p) :
    IsFullyFaithful (colimitPreservingLinearFunctors i j h).ι := by
  rw [colimitPreservingLinearFunctors_eq_fullEnhancedSubcategory]
  infer_instance

/-- The inclusion of the colimit-preserving linear functors is an inner fibration. -/
instance innerFibration_ι (i : A ⟶ X) (j : A ⟶ Y) (h : j ≫ q = i ≫ p) :
    InnerFibration (colimitPreservingLinearFunctors i j h).ι := by
  rw [colimitPreservingLinearFunctors_eq_fullEnhancedSubcategory]
  infer_instance

/-- The colimit-preserving linear functors form a quasicategory. -/
instance quasicategory (i : A ⟶ X) (j : A ⟶ Y) (h : j ≫ q = i ≫ p) [Mono i] [InnerFibration q] :
    Quasicategory (colimitPreservingLinearFunctors i j h : SSet) :=
  quasicategory_of_innerFibration (colimitPreservingLinearFunctors i j h).ι

/-- The identity linear functor preserves colimits. -/
noncomputable def id (i : A ⟶ X) :
    𝟙_ SSet.{u} ⟶ colimitPreservingLinearFunctors i i (rfl : i ≫ p = i ≫ p) :=
  Subcomplex.lift (ihomOver.fixedRestriction.coCartesianFunctors.id i)
    ((range_le_colimitPreservingLinearFunctors_iff _ _ _ _).2 fun z ↦ by
      rw [ihomOver.fixedRestriction.coCartesianFunctors.obj₀EquivCoCartesianFunctor_id_app,
        CoCartesianFunctor.id_fiberMap]
      infer_instance)

/-- Forgetting colimit preservation sends the identity to the identity linear functor. -/
@[reassoc (attr := simp)]
lemma id_ι (i : A ⟶ X) :
    id (p := p) i ≫ (colimitPreservingLinearFunctors i i rfl).ι =
      ihomOver.fixedRestriction.coCartesianFunctors.id i :=
  Subcomplex.lift_ι _ _

/-- The composite of colimit-preserving linear functors preserves colimits. -/
noncomputable def comp (i : A ⟶ X) (j : A ⟶ Y) (k : A ⟶ Z) (hj : j ≫ q = i ≫ p)
    (hk : k ≫ r = j ≫ q) :
    (colimitPreservingLinearFunctors i j hj : SSet) ⊗
        (colimitPreservingLinearFunctors j k hk : SSet) ⟶
      colimitPreservingLinearFunctors i k (hk.trans hj) :=
  Subcomplex.lift
    (((colimitPreservingLinearFunctors i j hj).ι ⊗ₘ
      (colimitPreservingLinearFunctors j k hk).ι) ≫
        ihomOver.fixedRestriction.coCartesianFunctors.comp i ⟨j, hj⟩ ⟨k, hk⟩)
    ((range_le_colimitPreservingLinearFunctors_iff _ _ _ _).2 fun ⟨f, g⟩ ↦ by
      have := (mem_colimitPreservingLinearFunctors_obj_zero_iff _ _ _ _).1 f.property
      have := (mem_colimitPreservingLinearFunctors_obj_zero_iff _ _ _ _).1 g.property
      -- The tensor product of the two inclusions acts on a pair of vertices componentwise.
      have e : ((colimitPreservingLinearFunctors i j hj).ι ⊗ₘ
          (colimitPreservingLinearFunctors j k hk).ι).app _ (f, g) = (f.val, g.val) :=
        tensorHom_app_apply _ _ _
      rw [NatTrans.comp_app, ConcreteCategory.comp_apply, e,
        ihomOver.fixedRestriction.coCartesianFunctors.obj₀EquivCoCartesianFunctor_comp_app,
        CoCartesianFunctor.comp_fiberMap]
      infer_instance)

/-- Forgetting colimit preservation, the composite is the composite of linear functors. -/
@[reassoc (attr := simp)]
lemma comp_ι (i : A ⟶ X) (j : A ⟶ Y) (k : A ⟶ Z) (hj : j ≫ q = i ≫ p)
    (hk : k ≫ r = j ≫ q) :
    comp i j k hj hk ≫ (colimitPreservingLinearFunctors i k (hk.trans hj)).ι =
      ((colimitPreservingLinearFunctors i j hj).ι ⊗ₘ
        (colimitPreservingLinearFunctors j k hk).ι) ≫
          ihomOver.fixedRestriction.coCartesianFunctors.comp i ⟨j, hj⟩ ⟨k, hk⟩ :=
  Subcomplex.lift_ι _ _

/-- Left unit law for colimit-preserving linear functors. -/
@[reassoc (attr := simp)]
lemma id_comp (i : A ⟶ X) (j : A ⟶ Y) (h : j ≫ q = i ≫ p) :
    (λ_ (colimitPreservingLinearFunctors i j h : SSet)).inv ≫ id i ▷ _ ≫
      comp i i j rfl h = 𝟙 _ :=
  leftUnitor_inv_whiskerRight_comp_eq_id_of_mono _ _ (id_ι i) (comp_ι i i j rfl h)
    (ihomOver.fixedRestriction.coCartesianFunctors.id_comp i ⟨j, h⟩)

/-- Right unit law for colimit-preserving linear functors. -/
@[reassoc (attr := simp)]
lemma comp_id (i : A ⟶ X) (j : A ⟶ Y) (h : j ≫ q = i ≫ p) :
    (ρ_ (colimitPreservingLinearFunctors i j h : SSet)).inv ≫ _ ◁ id j ≫
      comp i j j h rfl = 𝟙 _ :=
  rightUnitor_inv_whiskerLeft_comp_eq_id_of_mono _ _ (id_ι j) (comp_ι i j j h rfl)
    (ihomOver.fixedRestriction.coCartesianFunctors.comp_id i ⟨j, h⟩)

/-- Associativity of composition of colimit-preserving linear functors. -/
@[reassoc]
lemma assoc (i : A ⟶ X) (j : A ⟶ Y) (k : A ⟶ Z) (l : A ⟶ W) (hj : j ≫ q = i ≫ p)
    (hk : k ≫ r = j ≫ q) (hl : l ≫ s = k ≫ r) :
    (α_ (colimitPreservingLinearFunctors i j hj : SSet)
      (colimitPreservingLinearFunctors j k hk : SSet)
        (colimitPreservingLinearFunctors k l hl : SSet)).inv ≫
          comp i j k hj hk ▷ _ ≫ comp i k l (hk.trans hj) hl =
      _ ◁ comp j k l hk hl ≫ comp i j l hj (hl.trans hk) :=
  associator_inv_whiskerRight_comp_eq_whiskerLeft_comp_of_mono _ _ _ _ _ _ (comp_ι i j k hj hk)
    (comp_ι j k l hk hl) (comp_ι i k l (hk.trans hj) hl) (comp_ι i j l hj (hl.trans hk))
    (ihomOver.fixedRestriction.coCartesianFunctors.assoc i ⟨j, hj⟩ ⟨k, hk⟩ ⟨l, hl⟩)

end colimitPreservingLinearFunctors

end SSet
