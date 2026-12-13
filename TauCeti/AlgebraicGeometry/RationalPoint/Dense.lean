/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import TauCeti.CategoryTheory.Monoidal.Grp.Translation
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen

/-!
# Dense sets of rational points in scheme products

Over a field, the product of two dense sets of rational points is dense in the scheme fibre
product. This allows a closed condition on a scheme product to be tested on pairs from the
two dense sets. The underlying point of a rational point `p : 𝟙_ (Over (Spec K)) ⟶ X` is
`Over.pointValue p`. When `X` is a monoid object, the underlying point of a product `p * q` of
rational points is the image of the underlying point of `q` under left multiplication by `p`, and
the underlying point of `1` is that of the unit `η`.

## References

* The Stacks Project, Lemma [047B](https://stacks.math.columbia.edu/tag/047B).
-/

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace CategoryTheory.Over

universe u

variable {K : Type u} [Field K]

/-- The underlying point of a rational point `p : 𝟙_ (Over (Spec K)) ⟶ X`: the image under
`p.left` of the closed point of `Spec K`. -/
noncomputable abbrev pointValue {X : Over (Spec (.of K))} (p : 𝟙_ (Over (Spec (.of K))) ⟶ X) :
    X.left :=
  p.left (IsLocalRing.closedPoint K)

/-- The underlying point of a composite is the image of the underlying point. -/
@[simp]
theorem pointValue_comp {X Y : Over (Spec (.of K))} (p : 𝟙_ (Over (Spec (.of K))) ⟶ X)
    (f : X ⟶ Y) : pointValue (p ≫ f) = f.left (pointValue p) :=
  (rfl)

/-- The underlying point of a product of rational points of a monoid object is the image of the
underlying point of the second factor under left multiplication by the first. -/
theorem pointValue_mul {X : Over (Spec (.of K))} [MonObj X] (p q : 𝟙_ (Over (Spec (.of K))) ⟶ X) :
    pointValue (p * q) = (TauCeti.MonObj.mulLeft p).left (pointValue q) := by
  rw [← pointValue_comp, TauCeti.MonObj.comp_mulLeft, toUnit_unit, Category.id_comp]

/-- The underlying point of the rational point `1` of a monoid object is that of its unit. -/
@[simp]
theorem pointValue_one {X : Over (Spec (.of K))} [MonObj X] :
    pointValue (1 : 𝟙_ (Over (Spec (.of K))) ⟶ X) = pointValue η[X] := by
  rw [Hom.one_def, toUnit_unit, Category.id_comp]

/-- The points obtained by pairing two dense sets of rational points are dense in the fibre
product of schemes over a field. -/
theorem dense_image_lift_of_dense {X Y : Over (Spec (.of K))}
    {s : Set (𝟙_ (Over (Spec (.of K))) ⟶ X)} {t : Set (𝟙_ (Over (Spec (.of K))) ⟶ Y)}
    (hs : Dense (pointValue '' s)) (ht : Dense (pointValue '' t)) :
    Dense ((fun p : (𝟙_ (Over (Spec (.of K))) ⟶ X) × (𝟙_ (Over (Spec (.of K))) ⟶ Y) ↦
      pointValue (lift p.1 p.2)) '' (s ×ˢ t)) := by
  let point : (𝟙_ (Over (Spec (.of K)))).left := IsLocalRing.closedPoint K
  have : UniversallyOpen (snd X Y).left := by
    rw [Over.snd_left]
    infer_instance
  refine dense_iff_inter_open.mpr fun U hU hne ↦ ?_
  obtain ⟨_, ⟨b, hb, rfl⟩, w, hw, hwb⟩ :=
    ht.exists_mem_open ((snd X Y).left.isOpenMap _ hU) (hne.image _)
  -- The fibre over the rational point `b` is the image of the slice of the product at `b`.
  have hwRange : w ∈ Set.range (X ◁ b).left := by
    rw [Over.whiskerLeft_left, Scheme.Pullback.range_map, ← Over.fst_left, ← Over.snd_left]
    exact ⟨⟨(fst X Y).left w, by simp⟩, ⟨point, hwb.symm⟩⟩
  obtain ⟨z, hz⟩ := hwRange
  let slice : X ⟶ X ⊗ Y := (ρ_ X).inv ≫ X ◁ b
  have hslice : (slice.left ⁻¹' U).Nonempty := by
    refine ⟨(ρ_ X).hom.left z, ?_⟩
    rw [Set.mem_preimage, ← Scheme.Hom.comp_apply, ← Over.comp_left]
    simpa [slice, hz] using hw
  obtain ⟨_, ⟨a, ha, rfl⟩, haU⟩ := hs.exists_mem_open (hU.preimage slice.left.continuous) hslice
  have hab : a ≫ slice = lift a b := by
    ext1 <;> simp [slice]
  refine ⟨(lift a b).left point, ?_, ⟨(a, b), ⟨ha, hb⟩, rfl⟩⟩
  rwa [← hab, Over.comp_left, Scheme.Hom.comp_apply]

end CategoryTheory.Over
