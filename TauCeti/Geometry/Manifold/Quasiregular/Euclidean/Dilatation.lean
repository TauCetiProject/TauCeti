/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Quasiregular.Dilatation.Basic
public import TauCeti.Geometry.Manifold.Quasiregular.Euclidean
public import TauCeti.Geometry.Manifold.Quasiregular.InnerDistortion
import TauCeti.Geometry.Manifold.Measure.EuclideanOpens
import TauCeti.Geometry.Manifold.Sobolev.Map.Euclidean

/-!
# The distortions of a map of a Euclidean domain are its dilatations

Let `E` be a real inner product space of finite dimension `n ≥ 1` with an orientation `o`, and let
`Ω ⊆ E` be open. Give `Ω` and `E` the flat metric and the constant orientation `o`. For every map
`f : E → E`, the outer, inner and maximal distortions of the restriction of `f` to the open
submanifold `Ω` (`TauCeti.Manifold.Orientation.outerDistortion`,
`TauCeti.Manifold.Orientation.innerDistortion`, `TauCeti.Manifold.Orientation.maximalDistortion`)
are the Euclidean dilatations of `f` on `Ω` (`TauCeti.outerDilatationOn`,
`TauCeti.innerDilatationOn`, `TauCeti.maximalDilatationOn`). This includes the value `∞` for maps
that are not quasiregular. On `EuclideanSpace ℝ (Fin n)` these dilatations agree with the definition
of Martio, Rickman and Väisälä, by `TauCeti.isLeast_outerDilatationOn_formalDeriv` and its
companions.

`TauCeti.isKQuasiregularMap_opens_iff` identifies `K`-quasiregular maps, `K_O(f) ≤ K`. For Martio,
Rickman and Väisälä a map is `K`-quasiregular when `K(f) ≤ K`.

## Main results

* `TauCeti.isQuasiregularMap_opens_iff`: quasiregular maps, without a constant.
* `TauCeti.Manifold.Orientation.outerDistortion_opens`,
  `TauCeti.Manifold.Orientation.innerDistortion_opens`,
  `TauCeti.Manifold.Orientation.maximalDistortion_opens`: agreement of the distortions.
* `TauCeti.Manifold.minimalStretch_tangentSpace_open_vectorSpace`: the minimal stretch for the flat
  metrics on the tangent spaces is the minimal stretch in `E`.

## References

* O. Martio, S. Rickman and J. Väisälä, *Definitions for quasiregular mappings*, 2.20, p. 14.
-/

public section

open Bundle MeasureTheory Module Set TopologicalSpace
open scoped ENNReal Manifold TauCeti

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- For the flat Riemannian metrics of an open subset `Ω` of `E` and of `F`, the minimal stretch of
a map between tangent spaces is its minimal stretch as a map `E →ₗ[ℝ] F`. -/
theorem Manifold.minimalStretch_tangentSpace_open_vectorSpace {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {Ω : Opens E} (x : Ω) (y : F)
    (A : E →ₗ[ℝ] F) :
    LinearMap.minimalStretch (E := TangentSpace 𝓘(ℝ, E) x) (F := TangentSpace 𝓘(ℝ, F) y) A =
      A.minimalStretch := by
  let eE : TangentSpace 𝓘(ℝ, E) x ≃ₗᵢ[ℝ] E :=
    (tangentSpaceOpenLinearIsometryEquiv Ω x).trans (fromTangentSpaceₗᵢ (x : E))
  let eF : TangentSpace 𝓘(ℝ, F) y ≃ₗᵢ[ℝ] F := fromTangentSpaceₗᵢ y
  -- Both isometries are the identity on vectors, so `eF ∘ A` and `A ∘ eE` are the same map.
  have hE (v : TangentSpace 𝓘(ℝ, E) x) : eE v = v := by
    simp only [eE, LinearIsometryEquiv.trans_apply, coe_tangentSpaceOpenLinearIsometryEquiv,
      tangentSpaceOpenEquiv_apply]
    exact fromTangentSpaceₗᵢ_apply (x : E) v
  have hF (v : TangentSpace 𝓘(ℝ, F) y) : eF v = v := fromTangentSpaceₗᵢ_apply y v
  have h : (eF : TangentSpace 𝓘(ℝ, F) y →ₗ[ℝ] F) ∘ₗ A =
      A ∘ₗ (eE : TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] E) :=
    LinearMap.ext fun v ↦ (hF (A v)).trans (congrArg A (hE v)).symm
  exact (LinearMap.minimalStretch_linearIsometryEquiv_comp (E := TangentSpace 𝓘(ℝ, E) x) eF
    A).symm.trans ((congrArg _ h).trans (LinearMap.minimalStretch_comp_linearIsometryEquiv A eE))

variable [MeasurableSpace E] [BorelSpace E] {n : ℕ} [NeZero n] {Ω : Opens E} {f : E → E}

/-- For the flat metric and one constant orientation of `E` on both sides, the restriction of `f` to
the open submanifold `Ω` is quasiregular as a map of oriented Riemannian manifolds exactly when `f`
is Euclidean `K`-quasiregular on `Ω` for some `K`. -/
theorem isQuasiregularMap_opens_iff (o : Orientation ℝ E (Fin n))
    (hn : Fintype.card (Fin n) = finrank ℝ E) :
    IsQuasiregularMap ((Manifold.Orientation.model (I := 𝓘(ℝ, E)) o hn).restrict Ω)
        (Manifold.Orientation.model (I := 𝓘(ℝ, E)) o hn) (f ∘ ((↑) : Ω → E)) ↔
      ∃ K, IsQuasiregularOn K Ω f :=
  isQuasiregularMap_iff.trans (exists_congr fun _ ↦ isKQuasiregularMap_opens_iff o hn)

namespace Manifold.Orientation

/-- **The outer distortion of a map of a Euclidean domain is its outer dilatation**, for the flat
metric and one constant orientation of `E` on both sides. -/
theorem outerDistortion_opens (o : _root_.Orientation ℝ E (Fin n))
    (hn : Fintype.card (Fin n) = finrank ℝ E) :
    ((model (I := 𝓘(ℝ, E)) o hn).restrict Ω).outerDistortion (model (I := 𝓘(ℝ, E)) o hn)
      (f ∘ ((↑) : Ω → E)) = outerDilatationOn Ω f :=
  ENNReal.eq_of_forall_le_nnreal_iff fun K ↦ by
    rw [← ENNReal.ofReal_coe_nnreal, ← isKQuasiregularMap_iff_outerDistortion_le_ofReal,
      isKQuasiregularMap_opens_iff, outerDilatationOn_le_ofReal_iff]

/-- **The inner distortion of a map of a Euclidean domain is its inner dilatation**, for the flat
metric and one constant orientation of `E` on both sides. -/
theorem innerDistortion_opens (o : _root_.Orientation ℝ E (Fin n))
    (hn : Fintype.card (Fin n) = finrank ℝ E) :
    ((model (I := 𝓘(ℝ, E)) o hn).restrict Ω).innerDistortion (model (I := 𝓘(ℝ, E)) o hn)
      (f ∘ ((↑) : Ω → E)) = innerDilatationOn Ω f := by
  by_cases hq : ∃ K, IsQuasiregularOn K Ω f
  · obtain ⟨Du, hDu⟩ := hq.choose_spec.exists_hasWeakFDerivOn
    have hf := (isQuasiregularMap_opens_iff o hn).2 hq
    have hfin : finrank ℝ E = n := by rw [← hn, Fintype.card_fin]
    refine ENNReal.eq_of_forall_le_nnreal_iff fun K ↦ ?_
    rw [← ENNReal.ofReal_coe_nnreal,
      hf.innerDistortion_le_ofReal_iff ((hasWeakMFDerivMap_opens_iff fun _ ↦ rfl).2 hDu),
      innerDilatationOn_le_ofReal_iff hDu, and_iff_right hq, ← ae_opens_coe_iff volume, hfin]
    refine and_congr_right fun _ ↦ Filter.eventually_congr (.of_forall fun x ↦ ?_)
    exact iff_of_eq (congrArg₂ (fun a b : ℝ ↦ a ≤ K * b ^ n)
      (orientedJacobian_opens_eq_det o hn x (f x) (Du x : E →ₗ[ℝ] E))
      (minimalStretch_tangentSpace_open_vectorSpace x (f x) (Du x : E →ₗ[ℝ] E)))
  · rw [innerDistortion_eq_top_of_not_isQuasiregularMap
      (mt (isQuasiregularMap_opens_iff o hn).1 hq), innerDilatationOn_eq_top_iff.2 hq]

/-- **The maximal distortion of a map of a Euclidean domain is its maximal dilatation**, for the
flat metric and one constant orientation of `E` on both sides. -/
theorem maximalDistortion_opens (o : _root_.Orientation ℝ E (Fin n))
    (hn : Fintype.card (Fin n) = finrank ℝ E) :
    ((model (I := 𝓘(ℝ, E)) o hn).restrict Ω).maximalDistortion (model (I := 𝓘(ℝ, E)) o hn)
      (f ∘ ((↑) : Ω → E)) = maximalDilatationOn Ω f := by
  rw [maximalDistortion_def, outerDistortion_opens, innerDistortion_opens, maximalDilatationOn_def]

end Manifold.Orientation

end TauCeti
