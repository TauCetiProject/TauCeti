/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
public import TauCeti.Geometry.Manifold.ThinPath.Homotopy

/-!
# The thin path groupoid of a manifold

The *thin path groupoid* `TauCeti.ThinPathGroupoid I M` of a manifold `M` has the points of `M` as
objects. Its arrows from `x` to `y` are the smooth paths with sitting instants from `x` to `y`, up
to thin homotopy, and they compose in the order in which the paths are traversed: `f ≫ g` runs
through `f` and then through `g`. The inverse of an arrow is the class of the reversed path.

It refines the fundamental groupoid: a thin homotopy is a homotopy with fixed ends, so forgetting
smoothness gives a functor `TauCeti.ThinPathGroupoid.toFundamentalGroupoid`, the identity on points.
Unlike homotopy classes, thin classes are fine enough to carry the parallel transport of connections
with curvature.

## Main definitions

* `TauCeti.ThinPathGroupoid I M`: the thin path groupoid, with its `CategoryTheory.Groupoid`
  instance.
* `TauCeti.ThinPathGroupoid.homMk γ`: the arrow represented by a path with sitting instants.
* `TauCeti.ThinPathGroupoid.homLift φ hφ`: the function on arrows given by a function `φ` of paths
  with sitting instants which takes the same value on thinly homotopic paths.
* `TauCeti.ThinPathGroupoid.toFundamentalGroupoid`: the comparison functor to the fundamental
  groupoid.

## References

* U. Schreiber and K. Waldorf, [*Parallel transport and functors*](https://arxiv.org/abs/0705.0452),
  J. Homotopy Relat. Struct. 4 (2009), Definition 2.4.
-/

public section

noncomputable section

open CategoryTheory
open scoped Manifold ContDiff

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The **thin path groupoid** of a manifold `M`: a copy of `M`, whose arrows are the smooth paths
with sitting instants up to thin homotopy. The model with corners `I` is a parameter because it
determines which paths are smooth. -/
@[ext]
structure ThinPathGroupoid (I : ModelWithCorners ℝ E H) (M : Type*) where
  /-- The point of `M` underlying an object of the thin path groupoid. -/
  as : M

namespace ThinPathGroupoid

instance : Quiver (ThinPathGroupoid I M) where
  Hom x y := Quotient (SittingPath.thinSetoid I x.as y.as)

variable {x y z : ThinPathGroupoid I M}

/-- The arrow of the thin path groupoid represented by a path with sitting instants. -/
def homMk (γ : SittingPath I x.as y.as) : x ⟶ y :=
  Quotient.mk (SittingPath.thinSetoid I x.as y.as) γ

/-- Every arrow of the thin path groupoid is represented by a path. -/
theorem homMk_surjective : Function.Surjective (homMk : SittingPath I x.as y.as → (x ⟶ y)) :=
  Quotient.mk_surjective

/-- Two paths represent the same arrow exactly when they are thinly homotopic. -/
theorem homMk_eq_homMk_iff {γ γ' : SittingPath I x.as y.as} :
    (homMk γ : x ⟶ y) = homMk γ' ↔ γ.ThinHomotopic γ' :=
  Quotient.eq (r := SittingPath.thinSetoid I x.as y.as)

/-- To prove a property of all arrows of the thin path groupoid, prove it for the arrows represented
by paths. -/
@[elab_as_elim]
theorem hom_induction {motive : (x ⟶ y) → Prop} (homMk : ∀ γ, motive (homMk γ)) (f : x ⟶ y) :
    motive f :=
  Quotient.ind homMk f

/-- To define a function on the arrows of the thin path groupoid from `x` to `y`, define it on the
paths with sitting instants, with the same value on thinly homotopic paths. -/
def homLift {α : Sort*} (φ : SittingPath I x.as y.as → α)
    (hφ : ∀ γ γ', γ.ThinHomotopic γ' → φ γ = φ γ') : (x ⟶ y) → α :=
  Quotient.lift φ hφ

/-- The function on arrows defined by `φ` takes the value `φ γ` on the arrow represented by `γ`. -/
@[simp, grind =]
theorem homLift_homMk {α : Sort*} (φ : SittingPath I x.as y.as → α)
    (hφ : ∀ γ γ', γ.ThinHomotopic γ' → φ γ = φ γ') (γ : SittingPath I x.as y.as) :
    homLift φ hφ (homMk γ) = φ γ :=
  (rfl)

instance : Groupoid (ThinPathGroupoid I M) where
  id x := homMk (.refl I x.as)
  comp := Quotient.map₂ SittingPath.trans fun _ _ h _ _ h' ↦ h.hcomp h'
  inv := Quotient.map SittingPath.symm fun _ _ h ↦ h.symm₂
  id_comp f := by
    induction f using hom_induction with | homMk γ => exact homMk_eq_homMk_iff.2 (.refl_trans γ)
  comp_id f := by
    induction f using hom_induction with | homMk γ => exact homMk_eq_homMk_iff.2 (.trans_refl γ)
  assoc f g h := by
    induction f using hom_induction with | homMk γ =>
    induction g using hom_induction with | homMk η =>
    induction h using hom_induction with | homMk ζ =>
    exact homMk_eq_homMk_iff.2 (.trans_assoc γ η ζ)
  inv_comp f := by
    induction f using hom_induction with | homMk γ => exact homMk_eq_homMk_iff.2 (.symm_trans γ)
  comp_inv f := by
    induction f using hom_induction with | homMk γ => exact homMk_eq_homMk_iff.2 (.trans_symm γ)

/-- The constant path represents the identity. -/
@[simp, grind =]
theorem homMk_refl (x : ThinPathGroupoid I M) : homMk (.refl I x.as) = 𝟙 x :=
  (rfl)

/-- The concatenation of two paths represents the composite of their arrows, in the order in which
the paths are traversed. -/
@[simp, grind =]
theorem homMk_trans (γ : SittingPath I x.as y.as) (η : SittingPath I y.as z.as) :
    (homMk (γ.trans η) : x ⟶ z) = homMk γ ≫ homMk η :=
  (rfl)

/-- The groupoid structure is defined so that it inverts the arrow of a path by reversing the
path. -/
private theorem groupoidInv_homMk (γ : SittingPath I x.as y.as) :
    Groupoid.inv (homMk γ : x ⟶ y) = homMk γ.symm :=
  (rfl)

/-- The reversal of a path represents the inverse arrow. -/
@[simp, grind =]
theorem homMk_symm (γ : SittingPath I x.as y.as) : (homMk γ.symm : y ⟶ x) = inv (homMk γ) := by
  rw [← Groupoid.inv_eq_inv, groupoidInv_homMk]

/-- Reparametrizing a path by a smooth map of the unit interval fixing `0` and `1` does not change
the arrow it represents. The map need not be monotone, so pauses and backtracking along the path do
not matter. -/
@[simp, grind =]
theorem homMk_reparam (γ : SittingPath I x.as y.as) (φ : unitInterval → unitInterval)
    (hφ : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ φ) (h₀ : φ 0 = 0) (h₁ : φ 1 = 1) :
    (homMk (γ.reparam φ hφ h₀ h₁) : x ⟶ y) = homMk γ :=
  homMk_eq_homMk_iff.2 (.reparam γ φ hφ h₀ h₁)

/-! ### Comparison with the fundamental groupoid -/

variable (I M) in
/-- The **comparison functor** from the thin path groupoid to the fundamental groupoid. It is the
identity on points and sends the thin homotopy class of a path to its homotopy class. -/
@[expose]
def toFundamentalGroupoid : ThinPathGroupoid I M ⥤ FundamentalGroupoid M where
  obj x := ⟨x.as⟩
  map := homLift (fun γ ↦ Path.Homotopic.Quotient.mk γ.toPath)
    fun _ _ h ↦ Path.Homotopic.Quotient.eq.2 h.homotopic
  map_id x := by
    rw [← homMk_refl, homLift_homMk, SittingPath.refl_toPath]
    exact (FundamentalGroupoid.id_eq_path_refl _).symm
  map_comp f g := by
    induction f using hom_induction with | homMk γ =>
    induction g using hom_induction with | homMk η =>
    rw [← homMk_trans, homLift_homMk, homLift_homMk, homLift_homMk, SittingPath.trans_toPath,
      FundamentalGroupoid.comp_eq]
    exact Path.Homotopic.Quotient.mk_trans γ.toPath η.toPath

@[simp]
theorem toFundamentalGroupoid_obj_as (x : ThinPathGroupoid I M) :
    ((toFundamentalGroupoid I M).obj x).as = x.as :=
  (rfl)

/-- The comparison functor sends the thin homotopy class of a path to its homotopy class. -/
@[simp]
theorem toFundamentalGroupoid_map_homMk (γ : SittingPath I x.as y.as) :
    (toFundamentalGroupoid I M).map (homMk γ : x ⟶ y) = Path.Homotopic.Quotient.mk γ.toPath :=
  (rfl)

end ThinPathGroupoid

end TauCeti
