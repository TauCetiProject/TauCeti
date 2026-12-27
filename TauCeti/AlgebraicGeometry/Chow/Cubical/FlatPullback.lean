/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineSpace.PureRelativeDimension
public import TauCeti.AlgebraicGeometry.Chow.Cubical.Pushforward
public import TauCeti.AlgebraicGeometry.Chow.FlatPullback
import TauCeti.AlgebraicGeometry.AlgebraicCycle.BaseChange
import TauCeti.AlgebraicGeometry.AlgebraicCycle.PreimmersionBaseChange
import TauCeti.AlgebraicGeometry.Fibers.Dimension.Basic
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Over

/-!
# Flat pullback of face-admissible cubical cycles

Let `f : Y ⟶ X` be a morphism of pure relative dimension `e` between schemes locally of finite type
over a field. Pulling back cycles along the induced maps of cubes sends the raw cubical cycles of
`X` in dimension grading `j` to those of `Y` in grading `j + e`, in every cube degree
(`Chow.cubicalCyclesPullback`). The inverse image of an admissible support is admissible, because
the faces of the cube commute with change of base and every map of cubes raises the dimensions of
point closures by at most `e`.

The multiplicities are those of `AlgebraicGeometry.AlgebraicCycle.pullback`. As for
`Chow.cyclesPullback`, flatness is not needed to define the map; for `f` flat it is the flat
pullback, and flatness enters in the functoriality.

## Main declarations

* `Chow.pullback_mem_cubicalCycles`: a criterion for the pullback along a map of cubes to be
  face-admissible.
* `Chow.cubicalCyclesPullback`: the pullback of cubical cycles.
* `Chow.coe_cubicalCyclesPullback_eq_coe_cubicalCyclesRestrict`: along an open immersion it is the
  open restriction.
* `Chow.coe_cubicalCyclesPullback_comp`: functoriality along flat morphisms.
* `Chow.cubicalCyclesMap_cubicalCyclesPullback_of_isPullback`: the pullback commutes with the
  pushforward along universally closed morphisms locally of finite type in cartesian squares.
* `Chow.cubicalCyclesZeroEquiv_cubicalCyclesPullback`: in cube degree zero it is the pullback of
  cycles on the base.

## References

* J. I. Burgos Gil and E. Feliu, [*Higher arithmetic Chow groups*](https://arxiv.org/abs/0907.5169),
  §2.2.
* W. Fulton, *Intersection Theory*, 2nd ed., §1.7.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory Order
open AlgebraicGeometry.AffineSpace

universe u

namespace TauCeti.AlgebraicGeometry.Chow

variable {X Y Z : Scheme.{u}} {j : ℤ} {n : ℕ}

/-- The inverse image of an admissible support under a morphism of bases of relative dimension at
most `e` is admissible in the dimension grading shifted by `e`. -/
lemma IsAdmissibleCubeSupport.preimage_of_relativeDimensionLE [IsLocallyNoetherian Y]
    {W : Set 𝔸(ULift.{u} (Fin n); X)} (hW : IsAdmissibleCubeSupport X j n W) (f : Y ⟶ X)
    [LocallyOfFiniteType f] (e : ℕ) [RelativeDimensionLE e f] :
    IsAdmissibleCubeSupport Y (j + e) n (AffineSpace.map _ f ⁻¹' W) :=
  hW.preimage_of_height_le f fun m y ↦
    have : IsLocallyNoetherian 𝔸(ULift.{u} (Fin m); Y) :=
      LocallyOfFiniteType.isLocallyNoetherian (𝔸(ULift.{u} (Fin m); Y) ↘ Y)
    height_le_height_add_of_relativeDimensionLE _ e y

/-- Let `g` be a map from an `m`-cube over `Y` to an `n`-cube over `X` that raises the dimension of
the closure of a point by `e` at the generic points of its fibres, and under which the inverse image
of an admissible support in grading `j` is admissible in grading `j'`, where `j + n + e = j' + m`.
Then the pullback along `g` of a cubical cycle is a cubical cycle. -/
lemma pullback_mem_cubicalCycles {m e : ℕ} {j' : ℤ}
    [IsLocallyNoetherian 𝔸(ULift.{u} (Fin m); Y)]
    (g : 𝔸(ULift.{u} (Fin m); Y) ⟶ 𝔸(ULift.{u} (Fin n); X))
    (hdim : ∀ y, g.IsFiberGenericPoint y → height y = height (g y) + e)
    (hadm : ∀ W, IsAdmissibleCubeSupport X j n W → IsAdmissibleCubeSupport Y j' m (g ⁻¹' W))
    (hj : j + n + e = j' + m) {α : AlgebraicCycle 𝔸(ULift.{u} (Fin n); X) ℤ}
    (hα : α ∈ cubicalCycles X j n) :
    AlgebraicCycle.pullback g α ∈ cubicalCycles Y j' m := by
  refine mem_cubicalCycles_iff.mpr fun y hy ↦ ?_
  rw [Function.mem_support, AlgebraicCycle.pullback_apply] at hy
  obtain ⟨hd, hW⟩ := mem_admissibleCubePoints_iff.mp
    (mem_cubicalCycles_iff.mp hα (left_ne_zero_of_mul hy))
  obtain ⟨b, hb, hbj⟩ := mem_pointsOfDimension.mp hd
  have hg := AlgebraicCycle.isFiberGenericPoint_of_pullbackMultiplicity_ne_zero g
    (by exact_mod_cast right_ne_zero_of_mul hy)
  refine mem_admissibleCubePoints_iff.mpr ⟨mem_pointsOfDimension.mpr
    ⟨b + e, by rw [hdim y hg, hb]; norm_cast, by push_cast; omega⟩, (hadm _ hW).mono ?_⟩
  exact (Set.mapsTo_singleton.mpr (Set.mem_singleton _)).closure g.continuous

section OverField

variable (k : Type u) [Field k] [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
  [LocallyOfFiniteType (X ↘ Spec (.of k))] [LocallyOfFiniteType (Y ↘ Spec (.of k))]

/-- The pullback of raw cubical cycles along a morphism `f : Y ⟶ X` of pure relative dimension `e`
between schemes locally of finite type over a field `k`, from dimension grading `j` to `j + e`. In
cube degree `n` it is the pullback of cycles along the map of `n`-cubes induced by `f`. For `f` flat
this is the flat pullback. -/
def cubicalCyclesPullback (f : Y ⟶ X) [f.IsOver (Spec (.of k))] (e : ℕ)
    [PureRelativeDimension e f] (j : ℤ) (n : ℕ) :
    cubicalCycles X j n →+ cubicalCycles Y (j + e) n :=
  haveI := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of k))
  haveI := LocallyOfFiniteType.isLocallyNoetherian (𝔸(ULift.{u} (Fin n); Y) ↘ Y)
  haveI := f.locallyOfFiniteType_of_isOver (Spec (.of k))
  haveI (S : Scheme.{u}) [S.Over (Spec (.of k))] [LocallyOfFiniteType (S ↘ Spec (.of k))] :
      LocallyOfFiniteType (𝔸(ULift.{u} (Fin n); S) ↘ Spec (.of k)) :=
    inferInstanceAs (LocallyOfFiniteType ((𝔸(ULift.{u} (Fin n); S) ↘ S) ≫ S ↘ Spec (.of k)))
  ((AlgebraicCycle.pullback (AffineSpace.map _ f)).comp (cubicalCycles X j n).subtype).codRestrict _
    fun α ↦ pullback_mem_cubicalCycles _
      (fun _ ↦ height_eq_height_add_of_isFiberGenericPoint k (AffineSpace.map _ f) e)
      (fun _ hW ↦ hW.preimage_of_relativeDimensionLE f e) (add_right_comm _ _ _) α.property

variable {k}

/-- The coefficient of a pullback at a point of the cube over `Y` is the coefficient at its image in
the cube over `X` times the multiplicity of the fibre. -/
@[simp]
lemma cubicalCyclesPullback_apply (f : Y ⟶ X) [f.IsOver (Spec (.of k))] (e : ℕ)
    [PureRelativeDimension e f] (α : cubicalCycles X j n) (y : 𝔸(ULift.{u} (Fin n); Y)) :
    (cubicalCyclesPullback k f e j n α : AlgebraicCycle _ ℤ) y =
      (α : AlgebraicCycle _ ℤ) (AffineSpace.map _ f y) *
        AlgebraicCycle.pullbackMultiplicity (AffineSpace.map _ f) y :=
  letI := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of k))
  letI := LocallyOfFiniteType.isLocallyNoetherian (𝔸(ULift.{u} (Fin n); Y) ↘ Y)
  AlgebraicCycle.pullback_apply (AffineSpace.map _ f) _ y

/-- Forgetting face admissibility recovers the pullback of the underlying algebraic cycle. -/
lemma coe_cubicalCyclesPullback [IsLocallyNoetherian 𝔸(ULift.{u} (Fin n); Y)] (f : Y ⟶ X)
    [f.IsOver (Spec (.of k))] (e : ℕ) [PureRelativeDimension e f] (α : cubicalCycles X j n) :
    (cubicalCyclesPullback k f e j n α : AlgebraicCycle _ ℤ) =
      AlgebraicCycle.pullback (AffineSpace.map _ f) α.val :=
  (rfl)

/-- Along an open immersion, of pure relative dimension zero, the pullback of cubical cycles is the
open restriction. -/
lemma coe_cubicalCyclesPullback_eq_coe_cubicalCyclesRestrict (f : Y ⟶ X) [IsOpenImmersion f]
    [f.IsOver (Spec (.of k))] (α : cubicalCycles X j n) :
    (cubicalCyclesPullback k f 0 j n α : AlgebraicCycle _ ℤ) =
      (cubicalCyclesRestrict k f j n α).val := by
  have : IsOpenImmersion (AffineSpace.map (ULift.{u} (Fin n)) f) :=
    MorphismProperty.of_isPullback (isPullback_map f).flip inferInstance
  ext y
  rw [cubicalCyclesPullback_apply, cubicalCyclesRestrict_apply,
    AlgebraicCycle.pullbackMultiplicity_eq_one_of_isOpenImmersion, Nat.cast_one, mul_one]

/-- Pulling back cubical cycles along the identity does nothing. This is not a simp lemma: `simp`
rewrites the cast `((0 : ℕ) : ℤ)` in the grading `j + 0` of its left-hand side. -/
lemma coe_cubicalCyclesPullback_id (α : cubicalCycles X j n) :
    (cubicalCyclesPullback k (𝟙 X) 0 j n α : AlgebraicCycle _ ℤ) = α.val := by
  rw [coe_cubicalCyclesPullback_eq_coe_cubicalCyclesRestrict, cubicalCyclesRestrict_id,
    AddMonoidHom.id_apply]

/-- Pullback of cubical cycles is functorial along flat morphisms: for `f : Y ⟶ X` flat of pure
relative dimension `e`, `g : X ⟶ Z` of pure relative dimension `e'` and `f ≫ g` of pure relative
dimension `d` (necessarily `e + e'` when `Y` is nonempty), `(g ∘ f)^* α = f^* (g^* α)`. -/
lemma coe_cubicalCyclesPullback_comp [Z.Over (Spec (.of k))]
    [LocallyOfFiniteType (Z ↘ Spec (.of k))] (f : Y ⟶ X) [Flat f] [f.IsOver (Spec (.of k))]
    (g : X ⟶ Z) [g.IsOver (Spec (.of k))] (e e' d : ℕ) [PureRelativeDimension e f]
    [PureRelativeDimension e' g] [PureRelativeDimension d (f ≫ g)] (α : cubicalCycles Z j n) :
    (cubicalCyclesPullback k (f ≫ g) d j n α : AlgebraicCycle _ ℤ) =
      (cubicalCyclesPullback k f e _ n (cubicalCyclesPullback k g e' j n α)).val := by
  have hN (S : Scheme.{u}) [S.Over (Spec (.of k))] [LocallyOfFiniteType (S ↘ Spec (.of k))] :
      IsLocallyNoetherian 𝔸(ULift.{u} (Fin n); S) :=
    LocallyOfFiniteType.isLocallyNoetherian ((𝔸(ULift.{u} (Fin n); S) ↘ S) ≫ S ↘ Spec (.of k))
  rw [coe_cubicalCyclesPullback, coe_cubicalCyclesPullback, coe_cubicalCyclesPullback,
    AffineSpace.map_comp, AlgebraicCycle.pullback_comp, AddMonoidHom.comp_apply]

/-- **Pushforward of cubical cycles commutes with pullback.** For a cartesian square of schemes
locally of finite type over a field `k`, with `f' : Y' ⟶ Z` the base change of `f : Y ⟶ X`, of pure
relative dimension `e`, along a universally closed `g : Z ⟶ X` locally of finite type, and
`g' : Y' ⟶ Y`, the cubical cycles `g'_* (f'^* α)` and `f^* (g_* α)` agree. The morphisms `g` and
`g'` need not be over `k`, as the pushforward does not refer to `k`. Universal closedness of `g'`
and the relative dimension of `f'` follow from the conditions on `g` and `f`; they are assumed
because the two operations are defined for morphisms with these properties. -/
theorem cubicalCyclesMap_cubicalCyclesPullback_of_isPullback {Y' : Scheme.{u}}
    [Z.Over (Spec (.of k))] [Y'.Over (Spec (.of k))] [LocallyOfFiniteType (Z ↘ Spec (.of k))]
    [LocallyOfFiniteType (Y' ↘ Spec (.of k))] {g' : Y' ⟶ Y} {f' : Y' ⟶ Z} {f : Y ⟶ X} {g : Z ⟶ X}
    [f.IsOver (Spec (.of k))] [f'.IsOver (Spec (.of k))] [LocallyOfFiniteType g]
    [UniversallyClosed g] [UniversallyClosed g'] (H : IsPullback g' f' f g) (e : ℕ)
    [PureRelativeDimension e f] [PureRelativeDimension e f'] (α : cubicalCycles Z j n) :
    cubicalCyclesMap g' (j + e) n (cubicalCyclesPullback k f' e j n α) =
      cubicalCyclesPullback k f e j n (cubicalCyclesMap g j n α) := by
  have hN (S : Scheme.{u}) [S.Over (Spec (.of k))] [LocallyOfFiniteType (S ↘ Spec (.of k))] :
      IsLocallyNoetherian 𝔸(ULift.{u} (Fin n); S) :=
    LocallyOfFiniteType.isLocallyNoetherian ((𝔸(ULift.{u} (Fin n); S) ↘ S) ≫ S ↘ Spec (.of k))
  have hF (S : Scheme.{u}) [S.Over (Spec (.of k))] [LocallyOfFiniteType (S ↘ Spec (.of k))] :
      LocallyOfFiniteType (𝔸(ULift.{u} (Fin n); S) ↘ Spec (.of k)) :=
    inferInstanceAs (LocallyOfFiniteType ((𝔸(ULift.{u} (Fin n); S) ↘ S) ≫ S ↘ Spec (.of k)))
  have := f.locallyOfFiniteType_of_isOver (Spec (.of k))
  have := f'.locallyOfFiniteType_of_isOver (Spec (.of k))
  apply Subtype.ext
  rw [coe_cubicalCyclesMap, coe_cubicalCyclesPullback, coe_cubicalCyclesPullback,
    coe_cubicalCyclesMap]
  -- The cycles no longer refer to the structures over `k`; use those induced by `g` and `f'`, for
  -- which all four morphisms are over `k`.
  refine g.induced_over (Spec (.of k)) ?_
  intro _ _ _
  refine f'.induced_over (Spec (.of k)) ?_
  intro _ _ _
  have : g'.IsOver (Spec (.of k)) := ⟨by
    rw [← comp_over f, H.w_assoc, comp_over g, comp_over f']⟩
  exact AlgebraicCycle.map_height_pullback_of_isPullback k (isPullback_map_of_isPullback _ H) e _

/-- In cube degree zero, the pullback of cubical cycles is the pullback `Chow.cyclesPullback` of
cycles on the base. -/
lemma cubicalCyclesZeroEquiv_cubicalCyclesPullback (f : Y ⟶ X) [f.IsOver (Spec (.of k))] (e : ℕ)
    [PureRelativeDimension e f] (α : cubicalCycles X j 0) :
    cubicalCyclesZeroEquiv Y (j + e) (cubicalCyclesPullback k f e j 0 α) =
      cyclesPullback k f e (cubicalCyclesZeroEquiv X j α) := by
  refine Subtype.ext (Function.locallyFinsuppWithin.ext fun y ↦ ?_)
  obtain ⟨y, rfl⟩ := (𝔸(ULift.{u} (Fin 0); Y) ↘ Y).surjective y
  -- The projections of the zero-dimensional cubes are isomorphisms and preserve multiplicities.
  have hm := AlgebraicCycle.pullbackMultiplicity_of_isPullback
    (isPullback_map (n := ULift.{u} (Fin 0)) f).flip y
  have hf : f ((𝔸(ULift.{u} (Fin 0); Y) ↘ Y) y) =
      (𝔸(ULift.{u} (Fin 0); X) ↘ X) (AffineSpace.map _ f y) := by
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, map_over]
  rw [cubicalCyclesZeroEquiv_apply, cubicalCyclesPullback_apply, cyclesPullback_apply, hf,
    cubicalCyclesZeroEquiv_apply, hm]

end OverField

end TauCeti.AlgebraicGeometry.Chow
