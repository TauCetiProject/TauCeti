/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import TauCeti.AlgebraicGeometry.AffineSpace.PureRelativeDimension
public import TauCeti.AlgebraicGeometry.Chow.FlatPullback
public import TauCeti.AlgebraicGeometry.Chow.Simplicial.Pushforward
import TauCeti.AlgebraicGeometry.AlgebraicCycle.BaseChange
import TauCeti.AlgebraicGeometry.Chow.Cubical.FlatPullback
import TauCeti.AlgebraicGeometry.Fibers.Dimension.Basic
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Over
import TauCeti.AlgebraicGeometry.Scheme.Basic

/-!
# Flat pullback of face-admissible cycles on simplices

Let `f : Y ⟶ X` be a morphism of pure relative dimension `e` between schemes locally of finite type
over a field. Pulling back cycles along the maps of algebraic simplices induced by `f` sends the
group `z_j(X, n)` of face-admissible cycles to `z_{j + e}(Y, n)`, in every simplicial degree `n`
(`Chow.simplicialCyclesPullback`). The grading is by dimension. If `X` and `Y` are equidimensional
of dimensions `d` and `d + e`, then codimension `p` corresponds to `j = d - p` on `X` and to `j + e`
on `Y`, so the pullback preserves the codimension. This fails without the assumption on the
dimensions: the inclusion of the origin in the affine line has pure relative dimension `0`, and the
pullback along it sends the origin, of codimension one, to a cycle of codimension zero.

The multiplicities are those of `AlgebraicGeometry.AlgebraicCycle.pullback`. As for
`Chow.cyclesPullback`, flatness is not needed to define the map; for `f` flat it is the flat
pullback, and flatness enters in the functoriality.

The construction and its proofs are adapted from those for cubical cycles in
`TauCeti.AlgebraicGeometry.Chow.Cubical.FlatPullback`: `Chow.simplicialCyclesPullback`, its
functoriality and its base change follow `Chow.cubicalCyclesPullback` and
`Chow.cubicalCyclesMap_cubicalCyclesPullback_of_isPullback`.

## Main declarations

* `Chow.IsAdmissibleSimplexSupport.preimage_of_relativeDimensionLE`: the inverse image of an
  admissible support is admissible.
* `Chow.simplicialCyclesPullback`: the pullback of simplicial cycles, with its coefficients
  `Chow.simplicialCyclesPullback_apply`, and with `Chow.coe_simplicialCyclesPullback_id` and
  `Chow.coe_simplicialCyclesPullback_comp`.
* `Chow.simplicialCyclesMap_simplicialCyclesPullback_of_isPullback`: base change, the pullback
  commutes with the pushforward along universally closed morphisms in cartesian squares.
* `Chow.coe_simplicialCyclesMap_simplicialCyclesPullback_of_finrank_eq`: for `f` finite and flat of
  constant degree `d`, pulling back and pushing forward is multiplication by `d`.
* `Chow.simplicialCyclesZeroEquiv_simplicialCyclesPullback`: in simplicial degree zero it is the
  pullback of cycles on the base.

## References

* S. Bloch, *Algebraic cycles and higher K-theory*, Adv. Math. 61 (1986), 267–304, Proposition 1.3.
* C. Mazza, V. Voevodsky and C. Weibel, *Lecture notes on motivic cohomology*, Properties 17.4.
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
lemma IsAdmissibleSimplexSupport.preimage_of_relativeDimensionLE [IsLocallyNoetherian Y]
    {W : Set 𝔸(ULift.{u} (Fin n); X)} (hW : IsAdmissibleSimplexSupport X j n W) (f : Y ⟶ X)
    [LocallyOfFiniteType f] (e : ℕ) [RelativeDimensionLE e f] :
    IsAdmissibleSimplexSupport Y (j + e) n (AffineSpace.map _ f ⁻¹' W) := by
  refine isAdmissibleSimplexSupport_iff.mpr fun m φ y hy ↦ ?_
  rw [Scheme.Hom.preimage_preimage_eq_of_comp_eq (map_simplexMap φ f).symm] at hy
  obtain ⟨b, hb, hj⟩ := isAdmissibleSimplexSupport_iff.mp hW φ _ hy
  refine ⟨b + e, ?_, by push_cast; omega⟩
  push_cast
  exact (height_le_height_add_of_relativeDimensionLE _ e y).trans (by gcongr)

section OverField

variable (k : Type u) [Field k] [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
  [LocallyOfFiniteType (X ↘ Spec (.of k))] [LocallyOfFiniteType (Y ↘ Spec (.of k))]

private lemma pullback_mem_simplicialCycles [IsLocallyNoetherian Y] (f : Y ⟶ X)
    [f.IsOver (Spec (.of k))] (e : ℕ) [PureRelativeDimension e f]
    {α : AlgebraicCycle 𝔸(ULift.{u} (Fin n); X) ℤ} (hα : α ∈ simplicialCycles X j n) :
    AlgebraicCycle.pullback (AffineSpace.map _ f) α ∈ simplicialCycles Y (j + e) n := by
  have := f.locallyOfFiniteType_of_isOver (Spec (.of k))
  refine mem_simplicialCycles_iff.mpr fun y hy ↦ mem_admissibleSimplexPoints_iff.mpr ?_
  rw [add_right_comm]
  exact mem_pointsOfDimension_and_closure_of_mem_support_pullback (AffineSpace.map _ f)
    (fun _ ↦ height_eq_height_add_of_isFiberGenericPoint k (AffineSpace.map _ f) e)
    (fun _ _ hZ h ↦ (hZ.preimage_of_relativeDimensionLE f e).mono h)
    (fun _ hx ↦ mem_admissibleSimplexPoints_iff.mp (mem_simplicialCycles_iff.mp hα hx)) hy

/-- The **pullback of simplicial cycles** `z_j(X, n) →+ z_{j + e}(Y, n)` along a morphism
`f : Y ⟶ X` of pure relative dimension `e` between schemes locally of finite type over a field `k`.
It is the pullback of cycles along the map of `n`-simplices induced by `f`. For `f` flat this is the
flat pullback. -/
def simplicialCyclesPullback (f : Y ⟶ X) [f.IsOver (Spec (.of k))] (e : ℕ)
    [PureRelativeDimension e f] (j : ℤ) (n : ℕ) :
    simplicialCycles X j n →+ simplicialCycles Y (j + e) n :=
  haveI := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of k))
  ((AlgebraicCycle.pullback (AffineSpace.map _ f)).comp
    (simplicialCycles X j n).subtype).codRestrict _
      fun α ↦ pullback_mem_simplicialCycles k f e α.property

variable {k}

/-- Forgetting admissibility, the pullback of simplicial cycles is the pullback of cycles along the
map of simplices. -/
@[simp]
lemma coe_simplicialCyclesPullback [IsLocallyNoetherian 𝔸(ULift.{u} (Fin n); Y)] (f : Y ⟶ X)
    [f.IsOver (Spec (.of k))] (e : ℕ) [PureRelativeDimension e f] (α : simplicialCycles X j n) :
    (simplicialCyclesPullback k f e j n α : AlgebraicCycle _ ℤ) =
      AlgebraicCycle.pullback (AffineSpace.map _ f) α.val :=
  (rfl)

/-- The coefficient of a pullback of simplicial cycles at a point `y` is the coefficient at the
image of `y` times the multiplicity. -/
@[simp]
lemma simplicialCyclesPullback_apply (f : Y ⟶ X) [f.IsOver (Spec (.of k))] (e : ℕ)
    [PureRelativeDimension e f] (α : simplicialCycles X j n) (y : 𝔸(ULift.{u} (Fin n); Y)) :
    (simplicialCyclesPullback k f e j n α : AlgebraicCycle _ ℤ) y =
      (α : AlgebraicCycle _ ℤ) (AffineSpace.map _ f y) *
        AlgebraicCycle.pullbackMultiplicity (AffineSpace.map _ f) y := by
  have := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of k))
  rw [coe_simplicialCyclesPullback, AlgebraicCycle.pullback_apply]

/-- Pulling back simplicial cycles along the identity does nothing. -/
lemma coe_simplicialCyclesPullback_id (α : simplicialCycles X j n) :
    (simplicialCyclesPullback k (𝟙 X) 0 j n α : AlgebraicCycle _ ℤ) = α.val := by
  have := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  rw [coe_simplicialCyclesPullback]
  simp only [AffineSpace.map_id, AlgebraicCycle.pullback_id, AddMonoidHom.id_apply]

/-- Pullback of simplicial cycles is functorial along flat morphisms: for `f : Y ⟶ X` flat of pure
relative dimension `e`, `g : X ⟶ Z` of pure relative dimension `e'` and `f ≫ g` of pure relative
dimension `d` (necessarily `e + e'` when `Y` is nonempty), `(g ∘ f)^* α = f^* (g^* α)`. -/
lemma coe_simplicialCyclesPullback_comp [Z.Over (Spec (.of k))]
    [LocallyOfFiniteType (Z ↘ Spec (.of k))] (f : Y ⟶ X) [Flat f] [f.IsOver (Spec (.of k))]
    (g : X ⟶ Z) [g.IsOver (Spec (.of k))] (e e' d : ℕ) [PureRelativeDimension e f]
    [PureRelativeDimension e' g] [PureRelativeDimension d (f ≫ g)] (α : simplicialCycles Z j n) :
    (simplicialCyclesPullback k (f ≫ g) d j n α : AlgebraicCycle _ ℤ) =
      (simplicialCyclesPullback k f e _ n (simplicialCyclesPullback k g e' j n α)).val := by
  have := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  have := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of k))
  rw [coe_simplicialCyclesPullback, coe_simplicialCyclesPullback, coe_simplicialCyclesPullback,
    AffineSpace.map_comp, AlgebraicCycle.pullback_comp, AddMonoidHom.comp_apply]

/-- **Pushforward of simplicial cycles commutes with pullback.** For a cartesian square of schemes
locally of finite type over a field `k`, with `f' : Y' ⟶ Z` the base change of `f : Y ⟶ X`, of pure
relative dimension `e`, along a universally closed `g : Z ⟶ X` locally of finite type, and
`g' : Y' ⟶ Y`, the simplicial cycles `g'_* (f'^* α)` and `f^* (g_* α)` agree. Universal closedness
of `g'` and the relative dimension of `f'` follow from the conditions on `g` and `f`; they are
assumed because the two operations are defined for morphisms with these properties. -/
theorem simplicialCyclesMap_simplicialCyclesPullback_of_isPullback {Y' : Scheme.{u}}
    [Z.Over (Spec (.of k))] [Y'.Over (Spec (.of k))] [LocallyOfFiniteType (Z ↘ Spec (.of k))]
    [LocallyOfFiniteType (Y' ↘ Spec (.of k))] {g' : Y' ⟶ Y} {f' : Y' ⟶ Z} {f : Y ⟶ X} {g : Z ⟶ X}
    [f.IsOver (Spec (.of k))] [f'.IsOver (Spec (.of k))] [LocallyOfFiniteType g]
    [UniversallyClosed g] [UniversallyClosed g'] (H : IsPullback g' f' f g) (e : ℕ)
    [PureRelativeDimension e f] [PureRelativeDimension e f'] (α : simplicialCycles Z j n) :
    simplicialCyclesMap g' (j + e) n (simplicialCyclesPullback k f' e j n α) =
      simplicialCyclesPullback k f e j n (simplicialCyclesMap g j n α) := by
  have := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of k))
  have := LocallyOfFiniteType.isLocallyNoetherian (Y' ↘ Spec (.of k))
  have := f.locallyOfFiniteType_of_isOver (Spec (.of k))
  apply Subtype.ext
  rw [coe_simplicialCyclesMap, coe_simplicialCyclesPullback, coe_simplicialCyclesPullback,
    coe_simplicialCyclesMap]
  exact AlgebraicCycle.map_height_pullback_of_isPullback k (isPullback_map_of_isPullback _ H) _

/-- **Pullback followed by pushforward is multiplication by the degree.** Let `f` be finite and flat
of constant degree `d`, for instance the morphism of spectra of a field extension of degree `d`,
separable or not. Then `f_* (f^* α) = d α` for every simplicial cycle `α`. -/
theorem coe_simplicialCyclesMap_simplicialCyclesPullback_of_finrank_eq (f : Y ⟶ X)
    [f.IsOver (Spec (.of k))] [IsFinite f] [Flat f] {d : ℕ} (hd : ∀ x, f.finrank x = d)
    (α : simplicialCycles X j n) :
    (simplicialCyclesMap f _ n (simplicialCyclesPullback k f 0 j n α) : AlgebraicCycle _ ℤ) =
      d • α.val := by
  have := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of k))
  rw [coe_simplicialCyclesMap, coe_simplicialCyclesPullback]
  exact AlgebraicCycle.map_height_pullback_of_finrank_eq _
    (fun x ↦ (Scheme.Hom.finrank_of_isPullback _ _ _ _ (isPullback_map f).flip x).trans (hd _)) _

/-- In simplicial degree zero, the pullback of simplicial cycles is the pullback
`Chow.cyclesPullback` of cycles on the base. -/
lemma simplicialCyclesZeroEquiv_simplicialCyclesPullback (f : Y ⟶ X) [f.IsOver (Spec (.of k))]
    (e : ℕ) [PureRelativeDimension e f] (α : simplicialCycles X j 0) :
    simplicialCyclesZeroEquiv Y (j + e) (simplicialCyclesPullback k f e j 0 α) =
      cyclesPullback k f e (simplicialCyclesZeroEquiv X j α) := by
  have := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of k))
  rw [simplicialCyclesZeroEquiv_eq_cubicalCyclesZeroEquiv,
    simplicialCyclesZeroEquiv_eq_cubicalCyclesZeroEquiv,
    ← cubicalCyclesZeroEquiv_cubicalCyclesPullback]
  exact congrArg _ (Subtype.ext (by rw [coe_cubicalCyclesPullback, coe_simplicialCyclesPullback]))

end OverField

end TauCeti.AlgebraicGeometry.Chow
