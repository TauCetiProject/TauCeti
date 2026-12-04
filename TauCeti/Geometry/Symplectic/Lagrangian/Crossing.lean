/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv
public import Mathlib.LinearAlgebra.QuadraticForm.Prod
public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import TauCeti.Geometry.Symplectic.Lagrangian.Constructions
public import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# The crossing form of a path of Lagrangian subspaces

Let `(V, ω)` be a symplectic vector space, `Λ₀ ⊆ V` a fixed subspace and `t ↦ Λ t` a path of
Lagrangian subspaces. Robbin and Salamon count the Maslov index of `Λ` relative to `Λ₀` by the
*crossing forms* of the path at the times where `Λ t` meets `Λ₀`. Writing `Λ s`, for `s` near `t`,
as the graph `{v + A s v}` of maps `A s : Λ t → W` into a Lagrangian complement `W` of `Λ t`, the
crossing form at `t` is the quadratic form

`Γ(Λ, Λ₀, t) (v) = d/ds|_{s = t} ω (v, A s v)`, `v ∈ Λ t ∩ Λ₀`.

This file reads the crossing form through a *frame* of the path: a linear map `Z t : E → V` with
image `Λ t`, and its velocity `Z' t`. The form is `u ↦ ω (Z t u, Z' t u)` on the vectors `u` that
`Z t` sends into `Λ₀` (`TauCeti.SymplecticForm.lagrangianCrossingForm ω Λ₀ (Z t) (Z' t)`). The graph
description is the frame `Z s = ι + A s` on `E = Λ t`, with `ι` the inclusion and `A t = 0`, whose
velocity is `A' t`.

The form is a property of the path of subspaces, not of the frame:

* **The velocity counts modulo the subspace.** When the image `Λ` of `Z` is isotropic, changing the
  velocity by vectors of `Λ` does not change the form
  (`TauCeti.SymplecticForm.lagrangianCrossingForm_congr_velocity`), since `ω (Z u, v) = 0` for
  `v ∈ Λ`.
* **Change of frame.** Two frames of the same path differ by a path of linear equivalences:
  `Z₂ = Z₁ ∘ g`, with velocity `Z₂' = Z₁' ∘ g + Z₁ ∘ g'` by the product rule. Then `g` is an
  isometry from the crossing form of `Z₂` to that of `Z₁`
  (`TauCeti.SymplecticForm.lagrangianCrossingFormFrameChangeIsometryEquiv`), and the same holds
  for differentiable paths of frames related by a differentiable path of continuous linear
  equivalences, with derivatives taken within any set of unique differentiability such as `[0, 1]`
  (`TauCeti.SymplecticForm.lagrangianCrossingForm_equivalent_of_hasDerivWithinAt`). In particular
  the signature of the crossing form does not depend on the frame.

It is also natural under linear symplectic maps
(`TauCeti.SymplecticForm.lagrangianCrossingFormMapIsometryEquiv`), and additive under direct sums:
the crossing form of a product of frames in `(V₁ × V₂, ω₁ ⊕ ω₂)` relative to a product of
subspaces is the orthogonal sum of the crossing forms of the factors
(`TauCeti.SymplecticForm.lagrangianCrossingFormProdIsometryEquiv`), so the signatures add
(`TauCeti.SymplecticForm.sigPos_lagrangianCrossingForm_prodMap`,
`TauCeti.SymplecticForm.sigNeg_lagrangianCrossingForm_prodMap`).

The sign convention is that of Robbin and Salamon: position first, velocity second. For the
Lagrangian graphs `{x + i A x}` of symmetric matrices in `ℂⁿ` with `ω = Im ⟪·, ·⟫`, framed by
`x ↦ x + i A x`, the form relative to `ℝⁿ` is `x ↦ x ⬝ᵥ A' x` on the kernel of `A`, the form
`Matrix.crossingForm` that computes the Maslov index `Matrix.UnitaryGroup.maslovIndex`
(`Matrix.lagrangianCrossingFormComplexFrameIsometryEquiv`). For the graphs of a path of linear
symplectic maps relative to the diagonal it is the crossing form of the Conley–Zehnder index
(`TauCeti.SymplecticForm.lagrangianCrossingFormGraphIsometryEquiv`).

## Main definitions

* `TauCeti.SymplecticForm.lagrangianCrossingForm`: the crossing form `u ↦ ω (Z u, Z' u)` of a
  frame `Z` with velocity `Z'`, relative to a subspace `Λ₀`.
* `TauCeti.SymplecticForm.lagrangianCrossingFormFrameChangeIsometryEquiv`: the isometry of
  crossing forms induced by a change of frame.
* `TauCeti.SymplecticForm.lagrangianCrossingFormMapIsometryEquiv`: naturality under linear
  symplectic maps.
* `TauCeti.SymplecticForm.lagrangianCrossingFormProdIsometryEquiv`: the crossing form of a product
  of frames is the orthogonal sum of the crossing forms.

## Main results

* `TauCeti.SymplecticForm.lagrangianCrossingForm_smul`: scaling the velocity scales the crossing
  form.
* `TauCeti.SymplecticForm.lagrangianCrossingForm_congr_velocity`: the velocity of an isotropic
  frame only counts modulo its image.
* `TauCeti.SymplecticForm.lagrangianCrossingForm_equivalent_of_hasDerivWithinAt`: for a path of
  frames `Z` with `Z t` of isotropic image and a path `g` of continuous linear equivalences, both
  differentiable at `t` within a set of unique differentiability, the frames `Z` and `Z ∘ g` have
  equivalent crossing forms at `t`.

## References

* J. Robbin and D. Salamon, *The Maslov index for paths*, Topology **32** (1993), 827–844,
  Sections 1 and 2 (the crossing form of a path of Lagrangian subspaces, its computation in a
  frame, and the Maslov index of a path with regular crossings).
-/

public section

noncomputable section

namespace TauCeti.SymplecticForm

variable {V E E₂ : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup E] [Module ℝ E]
  [AddCommGroup E₂] [Module ℝ E₂] (ω : SymplecticForm V)

/-! ### The crossing form of a frame -/

/-- The **crossing form** of a frame `Z : E → V` with velocity `Z'`, relative to a subspace `Λ₀`:
the quadratic form `u ↦ ω (Z u, Z' u)` on the vectors `u` that `Z` sends into `Λ₀`. For a path of
Lagrangian subspaces `Λ t` framed by `Z t`, with velocity `Z' t`, it is the crossing form of
Robbin and Salamon of the path relative to `Λ₀` at the time `t`, read in the frame. -/
def lagrangianCrossingForm (Λ₀ : Submodule ℝ V) (Z Z' : E →ₗ[ℝ] V) :
    QuadraticForm ℝ (Λ₀.comap Z) :=
  (LinearMap.BilinMap.toQuadraticMap (ω.toBilinForm.compl₁₂ Z Z')).restrict (Λ₀.comap Z)

/-- The crossing form pairs the position `Z u` with the velocity `Z' u`. -/
@[simp]
theorem lagrangianCrossingForm_apply (Λ₀ : Submodule ℝ V) (Z Z' : E →ₗ[ℝ] V) (u : Λ₀.comap Z) :
    ω.lagrangianCrossingForm Λ₀ Z Z' u = ω (Z u) (Z' u) :=
  (rfl)

/-- **The velocity of an isotropic frame counts modulo its image.** If the image of `Z` is
isotropic and two velocities `Z₁'` and `Z₂'` differ by vectors of that image, the crossing forms
agree. -/
theorem lagrangianCrossingForm_congr_velocity {Λ₀ : Submodule ℝ V} {Z Z₁' Z₂' : E →ₗ[ℝ] V}
    (hZ : ω.IsIsotropic (LinearMap.range Z)) (h : ∀ u, Z₁' u - Z₂' u ∈ LinearMap.range Z) :
    ω.lagrangianCrossingForm Λ₀ Z Z₁' = ω.lagrangianCrossingForm Λ₀ Z Z₂' := by
  ext u
  have h₀ : ω.toBilinForm (Z u) (Z₁' u - Z₂' u) = 0 :=
    (ω.isIsotropic_iff.1 hZ) (Z u) (LinearMap.mem_range_self Z u) _ (h u)
  rw [map_sub, sub_eq_zero] at h₀
  simpa only [lagrangianCrossingForm_apply] using h₀

/-- Adding to the velocity of an isotropic frame `Z` a velocity `Z ∘ G` tangent to its image does
not change the crossing form. -/
@[simp]
theorem lagrangianCrossingForm_add_comp {Λ₀ : Submodule ℝ V} {Z : E →ₗ[ℝ] V}
    (hZ : ω.IsIsotropic (LinearMap.range Z)) (Z' : E →ₗ[ℝ] V) (G : E →ₗ[ℝ] E) :
    ω.lagrangianCrossingForm Λ₀ Z (Z' + Z ∘ₗ G) = ω.lagrangianCrossingForm Λ₀ Z Z' :=
  ω.lagrangianCrossingForm_congr_velocity hZ fun u ↦ by simp

/-- Scaling the velocity scales the crossing form: reparametrizing a path of frames at speed `c`
multiplies its crossing forms by `c`. -/
@[simp]
theorem lagrangianCrossingForm_smul (Λ₀ : Submodule ℝ V) (Z Z' : E →ₗ[ℝ] V) (c : ℝ) :
    ω.lagrangianCrossingForm Λ₀ Z (c • Z') = c • ω.lagrangianCrossingForm Λ₀ Z Z' := by
  ext u
  simp

/-! ### Change of frame -/

/-- Precomposing a frame and its velocity by a linear equivalence `g : E₂ ≃ E`: `g` is an
isometry from the crossing form of `Z ∘ g` and `Z' ∘ g` to that of `Z` and `Z'`. -/
def lagrangianCrossingFormCompIsometryEquiv (Λ₀ : Submodule ℝ V) (Z Z' : E →ₗ[ℝ] V)
    (g : E₂ ≃ₗ[ℝ] E) :
    (ω.lagrangianCrossingForm Λ₀ (Z ∘ₗ g.toLinearMap) (Z' ∘ₗ g.toLinearMap)).IsometryEquiv
      (ω.lagrangianCrossingForm Λ₀ Z Z') where
  toLinearEquiv := g.ofSubmodules _ _ (by
    rw [Submodule.comap_comp, Submodule.map_comap_eq_of_surjective g.surjective])
  map_app' _ := (rfl)

@[simp]
theorem coe_lagrangianCrossingFormCompIsometryEquiv_apply (Λ₀ : Submodule ℝ V) (Z Z' : E →ₗ[ℝ] V)
    (g : E₂ ≃ₗ[ℝ] E) (u : Λ₀.comap (Z ∘ₗ g.toLinearMap)) :
    (ω.lagrangianCrossingFormCompIsometryEquiv Λ₀ Z Z' g u : E) = g u :=
  (rfl)

/-- **Change of frame.** Let `Z : E → V` be a frame with isotropic image and velocity `Z'`, and
`g : E₂ ≃ E` a linear equivalence with velocity `g'`. The frame `Z ∘ g` has velocity
`Z' ∘ g + Z ∘ g'` by the product rule, and `g` is an isometry from its crossing form to that of
`Z`. -/
def lagrangianCrossingFormFrameChangeIsometryEquiv {Λ₀ : Submodule ℝ V} {Z : E →ₗ[ℝ] V}
    (hZ : ω.IsIsotropic (LinearMap.range Z)) (Z' : E →ₗ[ℝ] V) (g : E₂ ≃ₗ[ℝ] E)
    (g' : E₂ →ₗ[ℝ] E) :
    (ω.lagrangianCrossingForm Λ₀ (Z ∘ₗ g.toLinearMap)
      (Z' ∘ₗ g.toLinearMap + Z ∘ₗ g')).IsometryEquiv (ω.lagrangianCrossingForm Λ₀ Z Z') where
  toLinearEquiv := (ω.lagrangianCrossingFormCompIsometryEquiv Λ₀ Z Z' g).toLinearEquiv
  map_app' u := by
    -- The extra velocity `Z ∘ g'` is tangent to the image of `Z ∘ g`, which is that of `Z`.
    have hZg : ω.IsIsotropic (LinearMap.range (Z ∘ₗ g.toLinearMap)) := by
      rwa [LinearMap.range_comp_of_range_eq_top Z (LinearEquiv.range g)]
    exact ((ω.lagrangianCrossingFormCompIsometryEquiv Λ₀ Z Z' g).map_app u).trans
      (DFunLike.congr_fun (ω.lagrangianCrossingForm_congr_velocity hZg
        fun u ↦ ⟨g.symm (g' u), by simp⟩) u).symm

@[simp]
theorem coe_lagrangianCrossingFormFrameChangeIsometryEquiv_apply {Λ₀ : Submodule ℝ V}
    {Z : E →ₗ[ℝ] V} (hZ : ω.IsIsotropic (LinearMap.range Z)) (Z' : E →ₗ[ℝ] V) (g : E₂ ≃ₗ[ℝ] E)
    (g' : E₂ →ₗ[ℝ] E) (u : Λ₀.comap (Z ∘ₗ g.toLinearMap)) :
    (ω.lagrangianCrossingFormFrameChangeIsometryEquiv hZ Z' g g' u : E) = g u :=
  (rfl)

/-- A change of frame keeps the positive index of inertia of the crossing form. -/
theorem sigPos_lagrangianCrossingForm_frameChange {Λ₀ : Submodule ℝ V} {Z : E →ₗ[ℝ] V}
    (hZ : ω.IsIsotropic (LinearMap.range Z)) (Z' : E →ₗ[ℝ] V) (g : E₂ ≃ₗ[ℝ] E)
    (g' : E₂ →ₗ[ℝ] E) :
    sigPos (ω.lagrangianCrossingForm Λ₀ (Z ∘ₗ g.toLinearMap) (Z' ∘ₗ g.toLinearMap + Z ∘ₗ g')) =
      sigPos (ω.lagrangianCrossingForm Λ₀ Z Z') :=
  QuadraticMap.Equivalent.sigPos_eq
    ⟨ω.lagrangianCrossingFormFrameChangeIsometryEquiv hZ Z' g g'⟩

/-- A change of frame keeps the negative index of inertia of the crossing form. -/
theorem sigNeg_lagrangianCrossingForm_frameChange {Λ₀ : Submodule ℝ V} {Z : E →ₗ[ℝ] V}
    (hZ : ω.IsIsotropic (LinearMap.range Z)) (Z' : E →ₗ[ℝ] V) (g : E₂ ≃ₗ[ℝ] E)
    (g' : E₂ →ₗ[ℝ] E) :
    sigNeg (ω.lagrangianCrossingForm Λ₀ (Z ∘ₗ g.toLinearMap) (Z' ∘ₗ g.toLinearMap + Z ∘ₗ g')) =
      sigNeg (ω.lagrangianCrossingForm Λ₀ Z Z') :=
  QuadraticMap.Equivalent.sigNeg_eq
    ⟨ω.lagrangianCrossingFormFrameChangeIsometryEquiv hZ Z' g g'⟩

/-! ### Naturality and direct sums -/

section Map

variable {V' : Type*} [AddCommGroup V'] [Module ℝ V']

/-- **Naturality.** A linear map `e : V → V'` carrying `ω` to `ω'` carries the crossing form of a
frame `Z` relative to `e⁻¹ Λ₀'` to the crossing form of the frame `e ∘ Z` relative to `Λ₀'`. -/
def lagrangianCrossingFormMapIsometryEquiv {ω' : SymplecticForm V'} {e : V →ₗ[ℝ] V'}
    (he : ∀ x y, ω' (e x) (e y) = ω x y) (Λ₀' : Submodule ℝ V') (Z Z' : E →ₗ[ℝ] V) :
    (ω'.lagrangianCrossingForm Λ₀' (e ∘ₗ Z) (e ∘ₗ Z')).IsometryEquiv
      (ω.lagrangianCrossingForm (Λ₀'.comap e) Z Z') where
  toLinearEquiv := LinearEquiv.ofEq _ _ (Submodule.comap_comp Z e Λ₀')
  map_app' u := by simp [he]

@[simp]
theorem coe_lagrangianCrossingFormMapIsometryEquiv_apply {ω' : SymplecticForm V'}
    {e : V →ₗ[ℝ] V'} (he : ∀ x y, ω' (e x) (e y) = ω x y) (Λ₀' : Submodule ℝ V')
    (Z Z' : E →ₗ[ℝ] V) (u : Λ₀'.comap (e ∘ₗ Z)) :
    (ω.lagrangianCrossingFormMapIsometryEquiv he Λ₀' Z Z' u : E) = u :=
  (rfl)

end Map

section Prod

variable {V₂ : Type*} [AddCommGroup V₂] [Module ℝ V₂] (ω₂ : SymplecticForm V₂)

/-- **Direct sums.** In `(V × V₂, ω ⊕ ω₂)`, the crossing form of a product of frames relative to a
product of subspaces is the orthogonal sum of the crossing forms of the factors. -/
def lagrangianCrossingFormProdIsometryEquiv (Λ₁ : Submodule ℝ V) (Λ₂ : Submodule ℝ V₂)
    (Z₁ Z₁' : E →ₗ[ℝ] V) (Z₂ Z₂' : E₂ →ₗ[ℝ] V₂) :
    ((ω.prod ω₂).lagrangianCrossingForm (Λ₁.prod Λ₂) (Z₁.prodMap Z₂)
      (Z₁'.prodMap Z₂')).IsometryEquiv
      ((ω.lagrangianCrossingForm Λ₁ Z₁ Z₁').prod (ω₂.lagrangianCrossingForm Λ₂ Z₂ Z₂')) where
  toLinearEquiv := (LinearEquiv.ofEq _ _ (LinearMap.prodMap_comap_prod Z₁ Z₂ Λ₁ Λ₂)).trans
    (Submodule.prodEquiv _ _)
  map_app' _ := by simp [Submodule.prodEquiv]

/-- The positive index of inertia of the crossing form of a product of frames is the sum of
those of the factors, for frames on finite-dimensional spaces. -/
theorem sigPos_lagrangianCrossingForm_prodMap [FiniteDimensional ℝ E] [FiniteDimensional ℝ E₂]
    (Λ₁ : Submodule ℝ V) (Λ₂ : Submodule ℝ V₂)
    (Z₁ Z₁' : E →ₗ[ℝ] V) (Z₂ Z₂' : E₂ →ₗ[ℝ] V₂) :
    sigPos ((ω.prod ω₂).lagrangianCrossingForm (Λ₁.prod Λ₂) (Z₁.prodMap Z₂) (Z₁'.prodMap Z₂')) =
      sigPos (ω.lagrangianCrossingForm Λ₁ Z₁ Z₁') +
        sigPos (ω₂.lagrangianCrossingForm Λ₂ Z₂ Z₂') := by
  rw [QuadraticMap.Equivalent.sigPos_eq
    ⟨ω.lagrangianCrossingFormProdIsometryEquiv ω₂ Λ₁ Λ₂ Z₁ Z₁' Z₂ Z₂'⟩, QuadraticForm.sigPos_prod]

/-- The negative index of inertia of the crossing form of a product of frames is the sum of
those of the factors, for frames on finite-dimensional spaces. -/
theorem sigNeg_lagrangianCrossingForm_prodMap [FiniteDimensional ℝ E] [FiniteDimensional ℝ E₂]
    (Λ₁ : Submodule ℝ V) (Λ₂ : Submodule ℝ V₂)
    (Z₁ Z₁' : E →ₗ[ℝ] V) (Z₂ Z₂' : E₂ →ₗ[ℝ] V₂) :
    sigNeg ((ω.prod ω₂).lagrangianCrossingForm (Λ₁.prod Λ₂) (Z₁.prodMap Z₂) (Z₁'.prodMap Z₂')) =
      sigNeg (ω.lagrangianCrossingForm Λ₁ Z₁ Z₁') +
        sigNeg (ω₂.lagrangianCrossingForm Λ₂ Z₂ Z₂') := by
  rw [QuadraticMap.Equivalent.sigNeg_eq
    ⟨ω.lagrangianCrossingFormProdIsometryEquiv ω₂ Λ₁ Λ₂ Z₁ Z₁' Z₂ Z₂'⟩, QuadraticForm.sigNeg_prod]

end Prod

/-! ### Paths of frames -/

section Path

variable {V E E₂ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] (ω : SymplecticForm V)

/-- **The crossing form does not depend on the frame.** Let `Z` be a path of frames with isotropic
image at the time `t` and derivative `Z'` there, and `g` a path of linear equivalences with
derivative `g'` at `t`, both derivatives taken within a set `s` of unique differentiability at `t`
(such as `[0, 1]`, so that the endpoint crossings are covered). The second frame `r ↦ Z r ∘ g r` of
the same path of subspaces, with derivative `Z₂'` at `t` within `s`, has a crossing form
equivalent to that of `Z`, relative to every subspace `Λ₀`. -/
theorem lagrangianCrossingForm_equivalent_of_hasDerivWithinAt (Λ₀ : Submodule ℝ V)
    {Z : ℝ → E →L[ℝ] V} {g : ℝ → E₂ ≃L[ℝ] E} {Z' : E →L[ℝ] V} {g' : E₂ →L[ℝ] E}
    {Z₂' : E₂ →L[ℝ] V} {s : Set ℝ} {t : ℝ} (hs : UniqueDiffWithinAt ℝ s t)
    (hZt : ω.IsIsotropic (LinearMap.range (Z t : E →ₗ[ℝ] V))) (hZ : HasDerivWithinAt Z Z' s t)
    (hg : HasDerivWithinAt (fun r ↦ (g r : E₂ →L[ℝ] E)) g' s t)
    (hZ₂ : HasDerivWithinAt (fun r ↦ (Z r).comp (g r : E₂ →L[ℝ] E)) Z₂' s t) :
    (ω.lagrangianCrossingForm Λ₀ ((Z t).comp (g t : E₂ →L[ℝ] E) : E₂ →ₗ[ℝ] V)
      (Z₂' : E₂ →ₗ[ℝ] V)).Equivalent
      (ω.lagrangianCrossingForm Λ₀ (Z t : E →ₗ[ℝ] V) (Z' : E →ₗ[ℝ] V)) := by
  -- By the product rule the second frame has derivative `Z' ∘ g t + Z t ∘ g'`.
  obtain rfl : Z₂' = Z'.comp (g t : E₂ →L[ℝ] E) + (Z t).comp g' :=
    hs.eq_deriv s hZ₂ (hZ.clm_comp hg)
  simp only [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_comp,
    ContinuousLinearEquiv.toLinearMap_toContinuousLinearMap]
  exact ⟨ω.lagrangianCrossingFormFrameChangeIsometryEquiv hZt Z' (g t).toLinearEquiv g'⟩

end Path

end TauCeti.SymplecticForm
