/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import TauCeti.AlgebraicGeometry.Fibers.Composition
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import TauCeti.AlgebraicGeometry.Morphisms.FormallyUnramified
import TauCeti.AlgebraicGeometry.Scheme.ClosedPoint
import TauCeti.CategoryTheory.Comma.Over

/-!
# Detecting properties of morphisms over a base on its fibres

For a morphism `f : X ⟶ Y` over `S`, the fibre over a point `y : Y` is a base change of
`fₛ : Xₛ ⟶ Yₛ`, where `s` is the image of `y` in `S`
(`CategoryTheory.Over.Hom.fiberToSpecResidueField_mem`). Hence a base-change-stable property
detected on the fibres over `Y` is detected by the maps `fₛ`. In particular, the maps `fₛ`
detect surjectivity, local quasi-finiteness and, for proper `f`, finiteness. For `f` locally of
finite type they detect formal unramifiedness, and for flat `f` locally of finite presentation
they detect étaleness. For finite flat `f`, they also determine its rank at every point of `Y`.

For `p : Y ⟶ S` locally of finite type and a closed point `y` of `Y`, the map `Spec κ(y) ⟶ S` is
locally quasi-finite
(`AlgebraicGeometry.Scheme.Hom.locallyQuasiFinite_fromSpecResidueField_comp_of_isClosed`), so the
fibre over `y` of a base change `Y ×_S Z ⟶ Y` is locally quasi-finite over `Z`
(`AlgebraicGeometry.Scheme.Hom.locallyQuasiFinite_fiberι_comp_pullbackSnd`). Hence no nontrivial
irreducible scheme mapping injectively into that fibre is mapped to a single point of `Z`
(`AlgebraicGeometry.Scheme.Hom.not_subsingleton_range_comp_fiberι_comp_pullbackSnd`).

## References

* The Stacks Project, Tag 02LS (proper locally quasi-finite morphisms are finite).
* The Stacks Project, Tag 02G8 (unramifiedness and fibres).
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
  have hx : f.left.fiberι y x ∈ Set.range (f.left.fiberι y) := ⟨x, rfl⟩
  rw [f.left.range_fiberι] at hx
  exact ⟨_, hx⟩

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
    ((IsPullback.of_hasPullback (pullback.fst p q) (Y.fromSpecResidueField y)).paste_horiz
      (IsPullback.of_hasPullback p q).flip).flip this

/-- For `p : Y ⟶ S` locally of finite type, `q : Z ⟶ S` and a closed point `y` of `Y`, a
nontrivial irreducible scheme mapping injectively to the fibre of `Y ×_S Z ⟶ Y` over `y` is not
mapped to a single point of `Z`, since that fibre is locally quasi-finite over `Z`. -/
theorem not_subsingleton_range_comp_fiberι_comp_pullbackSnd {p : Y ⟶ S} {q : Z ⟶ S}
    [LocallyOfFiniteType p] {y : Y} (hy : IsClosed ({y} : Set Y)) {C : Scheme.{u}}
    [IrreducibleSpace C] [Nontrivial C]
    (e : C ⟶ (pullback.fst p q).fiber y) (he : Function.Injective e) :
    ¬ (Set.range (e ≫ (pullback.fst p q).fiberι y ≫ pullback.snd p q)).Subsingleton := by
  intro hsub
  let r := (pullback.fst p q).fiberι y ≫ pullback.snd p q
  have := locallyQuasiFinite_fiberι_comp_pullbackSnd p q hy
  obtain ⟨c₀⟩ : Nonempty C := inferInstance
  have hz : Set.range e ⊆ r ⁻¹' {r (e c₀)} := by
    rintro _ ⟨x, rfl⟩
    simpa [r] using hsub ⟨x, rfl⟩ ⟨c₀, rfl⟩
  have hirr : IsPreirreducible (Set.range e) := Set.image_univ (f := e) ▸
    ((IrreducibleSpace.isIrreducible_univ C).image e e.continuous.continuousOn).isPreirreducible
  have hrange : (Set.range e).Subsingleton :=
    ((r.isDiscrete_preimage_singleton _).mono hz).subsingleton_of_isPreirreducible hirr
  obtain ⟨a, b, hab⟩ := exists_pair_ne C
  exact hab (he (hrange ⟨a, rfl⟩ ⟨b, rfl⟩))

end AlgebraicGeometry.Scheme.Hom
