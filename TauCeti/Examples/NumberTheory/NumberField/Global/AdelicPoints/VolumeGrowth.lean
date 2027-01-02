/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.SchwartzFunction.Adelic.Convolution
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.InfinitePoints.LieGroup
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.VolumeGrowth

/-!
# Checks for the integrability of negative powers of the height

Let `G = Spec H` be an affine group over a number field `K` with automorphic data `d`.

* The height of `d` has an integrable negative power for every left Haar measure on
  `G_∞ = ∏_w G(K_w)`.
* If `G` is smooth, so that `G_∞` is a Lie group, the convolution of adelic Schwartz functions on
  `G_∞ × G(𝔸_{K,f})` relative to the height of `d` is therefore defined without a hypothesis on the
  height.
-/

public section

open MeasureTheory NumberField TauCeti.AdelicPoints
open scoped NumberField NumberField.InfinitePlace.Completion

namespace TauCeti.Examples.AdelicPoints

universe u

variable {K H : Type u} [Field K] [NumberField K] [CommRing H] [HopfAlgebra K H]
  (d : AutomorphicData K H) [MeasurableSpace (∀ w, InfiniteLocalPoints K H w)]
  [BorelSpace (∀ w, InfiniteLocalPoints K H w)] (μ : Measure (∀ w, InfiniteLocalPoints K H w))
  [μ.IsHaarMeasure]

/-- The height of `d` has an integrable negative power on `G_∞` for every left Haar measure. This is
the hypothesis of `TauCeti.AdelicSchwartzFunction.convolution`. -/
example [Algebra.FiniteType K H] : d.groupHeight.restrictFst.HasIntegrableInvPow μ :=
  d.hasIntegrableInvPow_restrictFst_groupHeight

/-- The convolution of adelic Schwartz functions on `G_∞ × G(𝔸_{K,f})`. -/
noncomputable example [Algebra.Smooth K H]
    (ν : HaarMeasureWithValues ℂ (FiniteAdelicPoints (𝓞 K) K H)) :
    letI 𝒮 := AdelicSchwartzFunction (infinitePointsModel K H) d.groupHeight.restrictFst
      (FiniteAdelicPoints (𝓞 K) K H)
    𝒮 →ₗ[ℂ] 𝒮 →ₗ[ℂ] 𝒮 :=
  AdelicSchwartzFunction.convolution (d.hasIntegrableInvPow_restrictFst_groupHeight (μ := μ)) ν

end TauCeti.Examples.AdelicPoints
