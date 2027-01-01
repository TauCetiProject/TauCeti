/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.ClosedImmersion
public import TauCeti.Analysis.Matrix.Normed
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Height
import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.NormedAlgebra

/-!
# The matrices of an adelic point at the infinite places

Let `G` be an affine group over a number field `K` and let `e` be a closed immersion of `G` into
`GL_n`. An adelic point of `G` has a matrix in `M_n(K_w)` for every infinite place `w`. Together
they form a representation of `G(𝔸_K)` in the real algebra `∏_{w | ∞} M_n(K_w)`, which is faithful
on the archimedean points `∏_w G(K_w)`. Its norm is at most `n` times the height defined by `e`.
This bounds quantities which are polynomial in the matrices, such as the coefficients of the adjoint
representation of `∏_w G(K_w)`, and volumes, by powers of the height.

## Main definitions

* `TauCeti.AdelicPoints.infiniteMatrix`: the representation of `G(𝔸_K)` in `∏_w M_n(K_w)`.

## Main results

* `TauCeti.AdelicPoints.norm_infiniteMatrix_le`: the bound by the height.
* `TauCeti.AdelicPoints.isInducing_infiniteMatrix_comp`: the matrices induce the topology of the
  archimedean points.
* `TauCeti.AdelicPoints.infiniteMatrix_infinitePlacesEmbed_injective`: they determine an
  archimedean point.
-/

public section

open Function IsDedekindDomain NumberField Topology
open TauCeti.GeneralLinear TauCeti.GlobalNumberFields
open scoped Matrix.Norms.Operator NumberField NumberField.InfinitePlace.Completion

namespace TauCeti.AdelicPoints

variable {K : Type*} [Field K] [NumberField K] {H : Type*} [CommRing H] [HopfAlgebra K H]
  (e : ClosedImmersion K H)

/-- The matrices of an adelic point at the infinite places. -/
noncomputable def infiniteMatrix : AdelicPoints (𝓞 K) K H →*
    ∀ w : InfinitePlace K, Matrix (Fin e.dim) (Fin e.dim) w.Completion :=
  MonoidHom.pi fun w ↦ (Units.coeHom _).comp <|
    (e.onPoints w.Completion).comp (infinitePlaceProjection (𝓞 K) K H w)

@[simp]
theorem infiniteMatrix_apply (x : AdelicPoints (𝓞 K) K H) (w : InfinitePlace K) :
    infiniteMatrix e x w = (e.onPoints w.Completion (infinitePlaceProjection (𝓞 K) K H w x)).val :=
  (rfl)

/-- The norm of the matrix of `x` at the infinite places is at most `n` times the height of `x`. -/
theorem norm_infiniteMatrix_le (x : AdelicPoints (𝓞 K) K H) :
    ‖infiniteMatrix e x‖ ≤ e.dim * height e.coord x := by
  have hx := (height_pos e.coord x).le
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun w ↦ ?_
  refine (Matrix.linfty_opNorm_le_card_mul_of_norm_apply_le hx fun i j ↦ ?_).trans_eq (by simp)
  have h := (norm_apply_le_euclideanLocalHeight _ (.inl (i, j))).trans <|
    euclideanLocalHeight_le_adelicTupleHeight
      (pointsMulEquiv e.dim (BialgHom.mapDomain e.coord x)).entriesAndInv w
  rw [← height_eq_adelicTupleHeight, entriesAndInv_pointsMulEquiv_mapDomain] at h
  simpa only [infiniteMatrix_apply, ClosedImmersion.onPoints_apply,
    infinitePlaceProjection_apply_apply, entryFamily_inl] using h

/-- The matrices at the infinite places induce the topology of the archimedean points. -/
theorem isInducing_infiniteMatrix_comp {G : Type*} [TopologicalSpace G]
    {f : G → AdelicPoints (𝓞 K) K H}
    (hf : IsInducing fun x w ↦ infinitePlaceProjection (𝓞 K) K H w (f x)) :
    IsInducing (infiniteMatrix e ∘ f) := by
  have h (w : InfinitePlace K) : IsInducing fun y : InfiniteLocalPoints K H w ↦
      (e.onPoints w.Completion y).val :=
    Units.isOpenEmbedding_val.isInducing.comp (e.isEmbedding_onPoints w.Completion).isInducing
  convert (IsInducing.piMap h).comp hf using 1
  ext1 x
  funext w
  simp only [Function.comp_apply, Pi.map_apply, infiniteMatrix_apply]

/-- The projections to the infinite places induce the topology of the archimedean points. -/
theorem isInducing_infinitePlaceProjection_infinitePlacesEmbed :
    IsInducing fun (x : ∀ w, InfiniteLocalPoints K H w) w ↦
      infinitePlaceProjection (𝓞 K) K H w (infinitePlacesEmbed (𝓞 K) K H x) := by
  simp only [infinitePlaceProjection_infinitePlacesEmbed]
  exact .id

/-- An archimedean point is determined by its matrices. -/
theorem infiniteMatrix_infinitePlacesEmbed_injective :
    Injective fun x : ∀ w, InfiniteLocalPoints K H w ↦
      infiniteMatrix e (infinitePlacesEmbed (𝓞 K) K H x) := fun x y h ↦ funext fun w ↦ by
  have h := congrFun h w
  simp only [infiniteMatrix_apply, infinitePlaceProjection_infinitePlacesEmbed] at h
  exact e.onPoints_injective w.Completion (Units.ext h)

end TauCeti.AdelicPoints
