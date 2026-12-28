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
import TauCeti.Geometry.Manifold.Riemannian.Restriction.MinimalStretch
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

* `TauCeti.Manifold.Orientation.outerDistortion_opens`,
  `TauCeti.Manifold.Orientation.innerDistortion_opens`,
  `TauCeti.Manifold.Orientation.maximalDistortion_opens`: agreement of the distortions.

## References

* O. Martio, S. Rickman and J. Väisälä, *Definitions for quasiregular mappings*, 2.20, p. 14.
-/

public section

open Bundle MeasureTheory Module Set TopologicalSpace
open scoped ENNReal Manifold TauCeti

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {n : ℕ} [NeZero n] {Ω : Opens E} {f : E → E}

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
