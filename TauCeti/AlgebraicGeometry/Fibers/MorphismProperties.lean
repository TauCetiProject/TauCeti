/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.CategoryTheory.MorphismProperty.Descent
public import TauCeti.AlgebraicGeometry.Fibers.Composition
public import TauCeti.AlgebraicGeometry.ResidueField
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import TauCeti.AlgebraicGeometry.Descent.MorphismProperty
import TauCeti.AlgebraicGeometry.Fibers.BaseChange
import TauCeti.AlgebraicGeometry.Fibers.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Finite.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Fiber
import TauCeti.AlgebraicGeometry.Morphisms.FormallyUnramified.Basic
import TauCeti.AlgebraicGeometry.Scheme.ClosedPoint
import TauCeti.CategoryTheory.MorphismProperty.Descent
import TauCeti.CategoryTheory.MorphismProperty.Limits
import TauCeti.CategoryTheory.Comma.Over

/-!
# Detecting properties of morphisms over a base on its fibres

For a morphism `f : X ⟶ Y` over `S`, the fibre over a point `y : Y` is a base change of
`fₛ : Xₛ ⟶ Yₛ`, where `s` is the image of `y` in `S`
(`CategoryTheory.Over.Hom.fiberToSpecResidueField_mem`). Hence a base-change-stable property
detected on the fibres over `Y` is detected by the maps `fₛ`. In particular, the maps `fₛ`
detect surjectivity, local quasi-finiteness and, for proper `f`, finiteness. For `f` locally of
finite type they detect formal unramifiedness, and for flat `f` locally of finite presentation
they detect étaleness. For finite `f` locally of finite presentation with `X` flat over `S`, they
detect flatness, by the fibrewise criterion of flatness. For finite flat `f`, they also determine
its rank at every point of `Y`.

For a property that is stable under base change and satisfies fpqc descent, the map on the fibre
over `s` can be replaced by the map on the geometric fibre over `s`. In particular the maps on
geometric fibres detect finiteness of a proper `f`
(`CategoryTheory.Over.Hom.isFinite_left_iff_forall_pullback_fromSpecAlgebraicClosure`), and a
proper morphism is finite as soon as its geometric fibres are
(`AlgebraicGeometry.Scheme.Hom.isFinite_iff_forall_pullback_fromSpecAlgebraicClosure`).

For `p : Y ⟶ S` locally of finite type and a closed point `y` of `Y`, the map `Spec κ(y) ⟶ S` is
locally quasi-finite
(`AlgebraicGeometry.Scheme.Hom.locallyQuasiFinite_fromSpecResidueField_comp_of_isClosed`), so the
fibre over `y` of a base change `Y ×_S Z ⟶ Y` is locally quasi-finite over `Z`
(`AlgebraicGeometry.Scheme.Hom.locallyQuasiFinite_fiberι_comp_pullbackSnd`). Consequently two
points of `Y ×_S Z` over `y` with the same image in `Z` are equal as soon as one specializes to the
other (`AlgebraicGeometry.Scheme.Pullback.eq_of_specializes_of_fst_eq_of_snd_eq`).

## References

* The Stacks Project, Tag 02LS (proper locally quasi-finite morphisms are finite).
* The Stacks Project, Tag 02G8 (unramifiedness and fibres).
* The Stacks Project, Tag 039E (the fibrewise criterion of flatness).
-/

public section

universe u

open AlgebraicGeometry CategoryTheory Limits

namespace CategoryTheory.Over.Hom

variable {S : Scheme.{u}} {X Y : Over S}

/-- A base-change-stable property of morphisms that is detected on the fibres over the points
of the target holds for a morphism over `S` exactly when it holds for its maps on all fibres over
the base. -/
theorem left_mem_iff_forall_pullback_fromSpecResidueField {P : MorphismProperty Scheme.{u}}
    [P.IsStableUnderBaseChange] (f : X ⟶ Y)
    (hP : (∀ y : Y.left, P (f.left.fiberToSpecResidueField y)) → P f.left) :
    P f.left ↔ ∀ s : S, P ((Over.pullback (S.fromSpecResidueField s)).map f).left :=
  ⟨fun hf s ↦ MorphismProperty.overPullbackMap (S.fromSpecResidueField s) f hf,
    fun h ↦ hP fun y ↦ f.fiberToSpecResidueField_mem y (h (Y.hom y))⟩

/-- A morphism over a scheme is surjective exactly when its maps on all fibres over the base
are surjective. -/
theorem surjective_left_iff_forall_pullback_fromSpecResidueField (f : X ⟶ Y) :
    Surjective f.left ↔
      ∀ s : S, Surjective ((Over.pullback (S.fromSpecResidueField s)).map f).left := by
  refine f.left_mem_iff_forall_pullback_fromSpecResidueField fun h ↦ ⟨fun y ↦ ?_⟩
  obtain ⟨x, -⟩ := (h y).surj (IsLocalRing.closedPoint (Y.left.residueField y))
  exact ⟨_, f.left.apply_fiberι y x⟩

/-- A morphism over a scheme is locally quasi-finite exactly when its maps on all fibres
over the base are locally quasi-finite. -/
theorem locallyQuasiFinite_left_iff_forall_pullback_fromSpecResidueField (f : X ⟶ Y) :
    LocallyQuasiFinite f.left ↔
      ∀ s : S, LocallyQuasiFinite ((Over.pullback (S.fromSpecResidueField s)).map f).left :=
  f.left_mem_iff_forall_pullback_fromSpecResidueField
    (LocallyQuasiFinite.of_fiberToSpecResidueField f.left)

/-- A proper morphism over a scheme is finite exactly when its maps on all fibres over the
base are finite. -/
theorem isFinite_left_iff_forall_pullback_fromSpecResidueField (f : X ⟶ Y) [IsProper f.left] :
    IsFinite f.left ↔
      ∀ s : S, IsFinite ((Over.pullback (S.fromSpecResidueField s)).map f).left := by
  refine ⟨fun hf s ↦ MorphismProperty.overPullbackMap (S.fromSpecResidueField s) f hf, ?_⟩
  intro h
  have : LocallyQuasiFinite f.left :=
    f.locallyQuasiFinite_left_iff_forall_pullback_fromSpecResidueField.mpr fun s ↦ by
      have := h s
      infer_instance
  exact IsFinite.of_isProper_of_locallyQuasiFinite f.left

/-- A property of morphisms that is stable under base change and satisfies fpqc descent holds for
the map of `f` on the fibre over a point `s` of the base exactly when it holds for the map on the
geometric fibre over `s`. -/
theorem pullback_fromSpecAlgebraicClosure_map_left_mem_iff {P : MorphismProperty Scheme.{u}}
    [P.IsStableUnderBaseChange] [P.DescendsAlong (@Surjective ⊓ @Flat ⊓ @QuasiCompact)]
    (f : X ⟶ Y) (s : S) :
    P ((Over.pullback (S.fromSpecAlgebraicClosure s)).map f).left ↔
      P ((Over.pullback (S.fromSpecResidueField s)).map f).left := by
  have : (@Surjective ⊓ @Flat : MorphismProperty Scheme.{u}).IsStableUnderBaseChange := .inf
  have : (@Surjective ⊓ @Flat ⊓ @QuasiCompact :
    MorphismProperty Scheme.{u}).IsStableUnderBaseChange := .inf
  rw [S.fromSpecAlgebraicClosure_def]
  exact MorphismProperty.overPullbackMap_comp_iff_of_descendsAlong f
    (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ _

/-- A proper morphism over a scheme is finite exactly when its maps on all geometric fibres over
the base are finite. -/
theorem isFinite_left_iff_forall_pullback_fromSpecAlgebraicClosure (f : X ⟶ Y)
    [IsProper f.left] :
    IsFinite f.left ↔
      ∀ s : S, IsFinite ((Over.pullback (S.fromSpecAlgebraicClosure s)).map f).left := by
  simp only [f.isFinite_left_iff_forall_pullback_fromSpecResidueField,
    f.pullback_fromSpecAlgebraicClosure_map_left_mem_iff (P := @IsFinite)]

/-- **The fibrewise criterion of flatness over a base.** A finite morphism over `S` that is
locally of finite presentation, with flat source over `S`, is flat exactly when its maps on all
fibres over the base are flat. -/
theorem flat_left_iff_forall_pullback_fromSpecResidueField (f : X ⟶ Y) [IsFinite f.left]
    [LocallyOfFinitePresentation f.left] [Flat X.hom] :
    Flat f.left ↔ ∀ s : S, Flat ((Over.pullback (S.fromSpecResidueField s)).map f).left := by
  refine ⟨fun hf s ↦ MorphismProperty.overPullbackMap (S.fromSpecResidueField s) f hf,
    fun h ↦ ?_⟩
  have : Flat (f.left ≫ Y.hom) := by
    rw [Over.w f]
    infer_instance
  refine f.left.flat_of_flat_pullback_fiberι Y.hom fun s ↦ ?_
  -- The fibre inclusion `Y.hom.fiberι s` is the first projection of the pullback along the
  -- residue field, and the base change of `f` along it is the map on fibres over `s`, up to the
  -- canonical isomorphism of pullbacks.
  have hsq := (Over.isPullback_pullback_map_left (S.fromSpecResidueField s) f).flip
  have := h s
  have : Flat (pullback.snd f.left (pullback.fst Y.hom (S.fromSpecResidueField s))) := by
    rw [← hsq.isoPullback_inv_snd]
    infer_instance
  exact this

/-- The base change of a finite flat morphism over `S` to the fibre over `s` has, at a point `y`
of the fibre of the target, the rank of the morphism at the image of `y`. -/
theorem finrank_pullback_fromSpecResidueField_map_left (f : X ⟶ Y) [IsFinite f.left]
    [Flat f.left] (s : S) (y : Y.hom.fiber s) :
    ((Over.pullback (S.fromSpecResidueField s)).map f).left.finrank y =
      f.left.finrank (Y.hom.fiberι s y) := by
  -- The target of the base-changed map is the pullback defining `Y.hom.fiber s`.
  refine Scheme.Hom.finrank_of_isPullback (X.hom.fiberι s) _ f.left (Y.hom.fiberι s) ?_ y
  unfold Scheme.Hom.fiberι
  exact (Over.isPullback_pullback_map_left (S.fromSpecResidueField s) f).flip

/-- The rank of a finite flat morphism over `S` agrees with a prescribed function on the target
exactly when, for every point `s` of `S`, the map on fibres over `s` has the prescribed rank at
each point of the fibre of the target. For a function `d` on `S`, apply this to `d ∘ Y.hom`. -/
theorem finrank_left_eq_iff_forall_pullback_fromSpecResidueField (f : X ⟶ Y)
    [IsFinite f.left] [Flat f.left] (d : Y.left → ℕ) :
    (∀ y : Y.left, f.left.finrank y = d y) ↔
      ∀ (s : S) (y : Y.hom.fiber s),
        ((Over.pullback (S.fromSpecResidueField s)).map f).left.finrank y =
          d (Y.hom.fiberι s y) := by
  simp only [finrank_pullback_fromSpecResidueField_map_left]
  refine ⟨fun h s y ↦ h _, fun h y ↦ ?_⟩
  simpa using h (Y.hom y) (Y.hom.asFiber y)

/-- A morphism over a scheme that is locally of finite type is formally unramified exactly when
its maps on all fibres over the base are formally unramified. -/
theorem formallyUnramified_left_iff_forall_pullback_fromSpecResidueField (f : X ⟶ Y)
    [LocallyOfFiniteType f.left] :
    FormallyUnramified f.left ↔
      ∀ s : S, FormallyUnramified ((Over.pullback (S.fromSpecResidueField s)).map f).left :=
  f.left_mem_iff_forall_pullback_fromSpecResidueField
    (FormallyUnramified.of_formallyUnramified_fiberToSpecResidueField f.left)

/-- A flat morphism over a scheme that is locally of finite presentation is étale exactly
when its maps on all fibres over the base are étale. -/
theorem etale_left_iff_forall_pullback_fromSpecResidueField (f : X ⟶ Y) [Flat f.left]
    [LocallyOfFinitePresentation f.left] :
    Etale f.left ↔ ∀ s : S, Etale ((Over.pullback (S.fromSpecResidueField s)).map f).left := by
  refine ⟨fun hf s ↦ MorphismProperty.overPullbackMap (S.fromSpecResidueField s) f hf, ?_⟩
  intro h
  have : FormallyUnramified f.left :=
    f.formallyUnramified_left_iff_forall_pullback_fromSpecResidueField.mpr fun s ↦
      (Etale.iff_flat_and_formallyUnramified.mp (h s)).2.1
  exact Etale.of_formallyUnramified_of_flat f.left

end CategoryTheory.Over.Hom

namespace AlgebraicGeometry.Scheme.Hom

variable {Y Z S : Scheme.{u}}

/-- A proper morphism `q : Z ⟶ S` is finite exactly when its geometric fibres are finite. -/
theorem isFinite_iff_forall_pullback_fromSpecAlgebraicClosure (q : Z ⟶ S) [IsProper q] :
    IsFinite q ↔ ∀ s : S, IsFinite (pullback.fst (S.fromSpecAlgebraicClosure s) q) := by
  let f : Over.mk q ⟶ Over.mk (𝟙 S) := Over.homMk q
  have hf : f.left = q := Over.homMk_left _ _
  have : IsProper f.left := by rwa [hf]
  rw [← hf, f.isFinite_left_iff_forall_pullback_fromSpecAlgebraicClosure]
  refine forall_congr' fun s ↦ (MorphismProperty.overPullbackMap_homMk_iff @IsFinite q _).trans ?_
  rw [hf, ← pullbackSymmetry_hom_comp_snd, MorphismProperty.cancel_left_of_respectsIso @IsFinite]

/-- For `p : Y ⟶ S` locally of finite type and a closed point `y` of `Y`, the composite
`Spec κ(y) ⟶ Y ⟶ S` is locally quasi-finite, since `κ(y)` is finite over the residue field of
`p y`. -/
theorem locallyQuasiFinite_fromSpecResidueField_comp_of_isClosed (p : Y ⟶ S)
    [LocallyOfFiniteType p] {y : Y} (hy : IsClosed ({y} : Set Y)) :
    LocallyQuasiFinite (Y.fromSpecResidueField y ≫ p) := by
  have : IsFinite (Spec.map (p.residueFieldMap y)) :=
    (IsFinite.SpecMap_iff _).mpr (p.finite_residueFieldMap_of_isClosed hy)
  rw [← p.SpecMap_residueFieldMap_fromSpecResidueField y]
  infer_instance

/-- For `p : Y ⟶ S` locally of finite type, `q : Z ⟶ S` and a closed point `y` of `Y`, the
fibre over `y` of the projection `Y ×_S Z ⟶ Y` is locally quasi-finite over `Z`. It is the base
change along `q` of `Spec κ(y) ⟶ S`, which is locally quasi-finite since `κ(y)` is finite over
the residue field of `p y`. -/
theorem locallyQuasiFinite_fiberι_comp_pullbackSnd (p : Y ⟶ S) (q : Z ⟶ S)
    [LocallyOfFiniteType p] {y : Y} (hy : IsClosed ({y} : Set Y)) :
    LocallyQuasiFinite ((pullback.fst p q).fiberι y ≫ pullback.snd p q) := by
  have := p.locallyQuasiFinite_fromSpecResidueField_comp_of_isClosed hy
  exact MorphismProperty.of_isPullback
    ((IsPullback.of_hasPullback p q).flip.isPullback_fiber y).flip this

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry

/-- **Points of a fibre product over a closed point with the same image do not specialize to one
another.** Let `a : Z ⟶ X` be locally of finite type and `z` a closed point of `Z`. Two points of
`Z ×_X W` over `z` with the same image in `W` are equal as soon as one specializes to the other:
the fibre of `Z ×_X W` over `z` is locally quasi-finite over `W`
(`AlgebraicGeometry.Scheme.Hom.locallyQuasiFinite_fiberι_comp_pullbackSnd`), so its fibres over
the points of `W` are discrete. -/
theorem Scheme.Pullback.eq_of_specializes_of_fst_eq_of_snd_eq {X Z W : Scheme.{u}} (a : Z ⟶ X)
    (b : W ⟶ X) [LocallyOfFiniteType a] {z : Z} (hz : IsClosed ({z} : Set Z))
    {u v : ↥(pullback a b)} (huv : u ⤳ v) (hu : pullback.fst a b u = z)
    (hv : pullback.fst a b v = z) (hs : pullback.snd a b u = pullback.snd a b v) : u = v := by
  have := a.locallyQuasiFinite_fiberι_comp_pullbackSnd b hz
  -- Lift `u` and `v` to the fibre over `z`, where the specialization persists, as the fibre
  -- embeds; there they lie in a discrete fibre of the locally quasi-finite map to `W`.
  obtain ⟨u', rfl⟩ : u ∈ Set.range ((pullback.fst a b).fiberι z) := by
    rw [Scheme.Hom.range_fiberι]; exact hu
  obtain ⟨v', rfl⟩ : v ∈ Set.range ((pullback.fst a b).fiberι z) := by
    rw [Scheme.Hom.range_fiberι]; exact hv
  let φ := (pullback.fst a b).fiberι z ≫ pullback.snd a b
  exact congrArg _ ((φ.isDiscrete_preimage_singleton (φ v')).eq_of_specializes
    (((pullback.fst a b).fiberι z).isEmbedding.toIsInducing.specializes_iff.mp huv)
    (by simpa [φ] using hs) rfl)

end AlgebraicGeometry
