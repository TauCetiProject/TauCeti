/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.CircleFamily.Torus

/-!
# The universal family of tori and families with a single period

For finitely many positive period functions `p i : B → ℝ_{>0}`, the family
`TauCeti.TorusFamily p` has the torus `∀ i, AddCircle (p i b)` as its fiber over `b`. This file
compares it with two other families.

* **The universal family.** Over the space `ι → ℝ_{>0}` of all `ι`-tuples of positive periods,
  the coordinate functions `c ↦ c i` (`Function.eval i`) are period functions. Their family
  `TorusFamily Function.eval` has the torus `∀ i, AddCircle (c i)` over `c`, and every family is
  its base change along the map `Function.swap p : b ↦ (p i b)ᵢ` recording the periods at each
  base point: the period functions `Function.eval i ∘ Function.swap p` are `p i` by definition, so
  `TauCeti.TorusFamily.comap Function.eval (Function.swap p)` maps the family of `p` to the
  universal family. It is the classifying map of the family. For continuous periods the family of
  `p` is the fiber product of `Function.swap p` and the base projection of the universal family
  (`TauCeti.TorusFamily.fiberProductHomeomorph`), and in the smooth category a map into the family
  of `p` is `C^n` exactly when its base and its image in the universal family are
  (`TauCeti.TorusFamily.contMDiff_iff_comap_swap`). The classifying map is `C^n` when the periods
  are (`TauCeti.TorusFamily.contMDiff_comap_swap`). Both comparisons are the classifying-map case
  of the corresponding facts for base change along any continuous or `C^n` map
  (`TauCeti.TorusFamily.comapFiberProductHomeomorph`, `TauCeti.TorusFamily.contMDiff_iff_comap`).
* **A single period.** When `ι` has exactly one element, the family of `p` is the family of
  circles `TauCeti.CircleFamily.Pullback (p default)`: the coordinate `TauCeti.TorusFamily.coord`
  of the unique factor is a `C^n` diffeomorphism
  (`TauCeti.TorusFamily.diffeomorphPullback`, `TauCeti.TorusFamily.coe_diffeomorphPullback`).

## Main definitions

* `TauCeti.TorusFamily.fiberProductHomeomorph p hp`: the family of `p` as the fiber product of
  `Function.swap p` and the universal family.
* `TauCeti.TorusFamily.diffeomorphPullback p IB n`: for a `Unique` index type, the identification
  of the family of tori with the family of circles of the single period function.

## Main results

* `TauCeti.TorusFamily.contMDiff_comap_swap`: the classifying map into the universal family is
  `C^n` for `C^n` periods.
* `TauCeti.TorusFamily.contMDiff_iff_comap_swap`: for `C^n` periods, a map into the family is
  `C^n` exactly when its base and its image in the universal family are.
* `TauCeti.TorusFamily.coe_diffeomorphPullback`,
  `TauCeti.TorusFamily.diffeomorphPullback_symm_apply`: the identification with the family of
  circles is the coordinate of the unique factor.

## References

* V. I. Arnold, *Mathematical Methods of Classical Mechanics*, second edition, Graduate Texts in
  Mathematics 60, Springer, 1989, Section 50 (families of invariant tori whose periods vary with
  the action variables).
-/

public section

noncomputable section

open Set Topology
open scoped Manifold ContDiff

namespace TauCeti

namespace TorusFamily

variable {B ι : Type*} (p : ι → B → PositivePeriod)

/-! ### The universal family -/

section Topology

variable [TopologicalSpace B]

/-- **The family of `p` is the fiber product of its periods and the universal family.** For
continuous periods, the map `z ↦ (z.base, comap Function.eval (Function.swap p) z)` is a
homeomorphism onto the pairs `(b, w)` of a base point and a point of the universal family over
the periods `(p i b)ᵢ`. This is `TauCeti.TorusFamily.comapFiberProductHomeomorph` for the
classifying map `Function.swap p`. -/
def fiberProductHomeomorph (hp : ∀ i, Continuous (p i)) :
    TorusFamily p ≃ₜ {w : B × TorusFamily (Function.eval (β := fun _ : ι ↦ PositivePeriod)) //
      Function.swap p w.1 = w.2.base} :=
  comapFiberProductHomeomorph (Function.eval (β := fun _ : ι ↦ PositivePeriod)) (Function.swap p)
    (continuous_pi hp)

/-- The fiber-product homeomorphism records the base point and the image in the universal
family. -/
@[simp]
theorem coe_fiberProductHomeomorph (hp : ∀ i, Continuous (p i)) (z : TorusFamily p) :
    (fiberProductHomeomorph p hp z).val =
      (z.base, comap (Function.eval (β := fun _ : ι ↦ PositivePeriod)) (Function.swap p) z) :=
  coe_comapFiberProductHomeomorph (Function.eval (β := fun _ : ι ↦ PositivePeriod))
    (Function.swap p) (continuous_pi hp) z

/-- The inverse fiber-product homeomorphism keeps the base point and the point of the torus. -/
@[simp]
theorem fiberProductHomeomorph_symm_apply (hp : ∀ i, Continuous (p i))
    (w : {w : B × TorusFamily (Function.eval (β := fun _ : ι ↦ PositivePeriod)) //
      Function.swap p w.1 = w.2.base}) :
    (fiberProductHomeomorph p hp).symm w =
      ⟨w.val.1, retraction (Function.eval (β := fun _ : ι ↦ PositivePeriod))
            (Function.swap p w.val.1) w.val.2⟩ :=
  comapFiberProductHomeomorph_symm_apply (Function.eval (β := fun _ : ι ↦ PositivePeriod))
    (Function.swap p) (continuous_pi hp) w

end Topology

section Manifold

variable [Fintype ι] {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [TopologicalSpace HB] (IB : ModelWithCorners ℝ EB HB) [TopologicalSpace B] [ChartedSpace HB B]
  {n : ℕ∞ω}

/-- The classifying map `(b, x) ↦ ((p i b)ᵢ, x)` of the family of `p` into the universal family is
`C^n` when the periods are. -/
theorem contMDiff_comap_swap (hp : ∀ i, ContMDiff IB 𝓘(ℝ) n (p i)) :
    ContMDiff (IB.prod (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)))
      ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))) n
      (comap (Function.eval (β := fun _ : ι ↦ PositivePeriod)) (Function.swap p)) :=
  contMDiff_comap (Function.eval (β := fun _ : ι ↦ PositivePeriod)) (Function.swap p) _
    (contMDiff_pi_iff.2 hp)

variable {EX HX X : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
  {IX : ModelWithCorners ℝ EX HX} [TopologicalSpace X] [ChartedSpace HX X]
  {g : X → TorusFamily p}

/-- **The family of `p` is the smooth pullback of the universal family.** For `C^n` periods, a map
into the family of `p` is `C^n` exactly when its base and its image in the universal family are.
This is `TauCeti.TorusFamily.contMDiff_iff_comap` for the classifying map `Function.swap p`. -/
theorem contMDiff_iff_comap_swap (hp : ∀ i, ContMDiff IB 𝓘(ℝ) n (p i)) :
    ContMDiff IX (IB.prod (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))) n g ↔
      ContMDiff IX IB n (base ∘ g) ∧
        ContMDiff IX
          ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))) n
          (comap (Function.eval (β := fun _ : ι ↦ PositivePeriod)) (Function.swap p) ∘ g) :=
  contMDiff_iff_comap (Function.eval (β := fun _ : ι ↦ PositivePeriod)) (Function.swap p) _
    (contMDiff_pi_iff.2 hp)

end Manifold

/-! ### Families with a single period -/

section Unique

variable [Fintype ι] [Unique ι] {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [TopologicalSpace HB] (IB : ModelWithCorners ℝ EB HB) [TopologicalSpace B] [ChartedSpace HB B]

/-- Placing a point of the circle over `b` as the unique factor of the torus over `b` is `C^n`. -/
private theorem contMDiff_mk_uniqueElim (n : ℕ∞ω) :
    ContMDiff (IB.prod 𝓘(ℝ)) (IB.prod (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))) n
      fun z : CircleFamily.Pullback (p default) ↦ mk (p := p) z.base (uniqueElim z.point) := by
  refine (contMDiff_iff p IB).2 ⟨CircleFamily.Pullback.contMDiff_base _ IB n, fun i ↦ ?_⟩
  obtain rfl : i = default := Subsingleton.elim _ _
  convert contMDiff_id using 1
  funext z
  rw [Function.comp_apply, coord_mk, uniqueElim_default, id]

/-- For an index type with a single element, the family of tori of `p` is the family of circles of
the period function `p default`: the coordinate `(b, x) ↦ (b, x default)` of the unique factor is a
`C^n` diffeomorphism. -/
def diffeomorphPullback (n : ℕ∞ω) :
    TorusFamily p ≃ₘ^n⟮IB.prod (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)), IB.prod 𝓘(ℝ)⟯
      CircleFamily.Pullback (p default) where
  toFun := coord p default
  invFun z := mk z.base (uniqueElim z.point)
  left_inv z := by
    rcases z with ⟨b, x⟩
    rw [coord_mk]
    exact congrArg (mk b) (funext fun i ↦ by
      obtain rfl : i = default := Subsingleton.elim _ _
      exact uniqueElim_default _)
  right_inv z := by
    rw [coord_mk, uniqueElim_default]
  contMDiff_toFun := contMDiff_coord p IB n default
  contMDiff_invFun := contMDiff_mk_uniqueElim p IB n

/-- The identification with the family of circles is the coordinate of the unique factor. -/
@[simp]
theorem coe_diffeomorphPullback (n : ℕ∞ω) :
    ⇑(diffeomorphPullback p IB n) = coord p default := (rfl)

/-- The inverse identification places a point of the circle over `b` as the unique factor of the
torus over `b`. -/
@[simp]
theorem diffeomorphPullback_symm_apply (n : ℕ∞ω) (z : CircleFamily.Pullback (p default)) :
    (diffeomorphPullback p IB n).symm z = mk z.base (uniqueElim z.point) := (rfl)

end Unique

end TorusFamily

end TauCeti
