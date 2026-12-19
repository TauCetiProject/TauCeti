/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Induced.Torus

/-!
# Checks: the local model of the circle acting on the sphere

The circle acts on the sphere `S²` by rotation about the vertical axis, with the height as momentum
map. Its orbits are of two kinds, and this file checks the local model of a torus action at both,
with `𝔱 = ℝ`: at a pole through the fixed-point model
(`TauCeti.CotangentBundle.map_fixedPointModelMap_nhds`), and at the equator through the model
`G ×_K (𝔪* × V)` (`TauCeti.CotangentBundle.map_balancedProductInducedMomentMap_nhds`).

**A pole.** A pole is a fixed point: the stabilizer is the whole circle, `𝔨^⊥ = 0`, and the slice
is `ℂ`, on which the circle acts through a character of weight `1` at one pole (and `-1` at the
other). The model is the weight model `z ↦ ν - ½ |z|²`
(`TauCeti.CotangentBundle.fixedPointModelMap_eq_add_weightMomentMap`), whose image is the
half-line `η ≤ ν` (`TauCeti.Examples.TorusLocalModel.vadd_range_weightMomentMap_id`). So the model
maps the neighbourhoods of `0` onto the neighbourhoods of `ν` in that half-line
(`TauCeti.Examples.TorusLocalModel.map_fixedPointModelMap_nhds_zero_of_weight_one`).

**The equator.** A point of the equator has trivial stabilizer, so `𝔨 = 0`, there are no weights,
`𝔪 = 𝔱` and `P` is the identity. The local cone is all of `𝔱*`, and the momentum map of the model
`G × 𝔱*` maps the neighbourhoods of `[g, a]` onto the neighbourhoods of its value `ν + a`: the image
germ is that of an open interval
(`TauCeti.Examples.TorusLocalModel.map_balancedProductInducedMomentMap_nhds_of_free`).
-/

public section

noncomputable section

open Function Set Filter Topology
open scoped ContDiff Manifold Pointwise

namespace TauCeti.Examples.TorusLocalModel

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

open CotangentBundle

/-! ### A pole: one weight -/

/-- **The image of the weight model with weight `1`** on `ℂ`, translated by `ν ∈ ℝ*`, is the
half-line `η ≤ ν`: the value at `z` is `ν - ½ |z|²`. -/
theorem vadd_range_weightMomentMap_id (ν : StrongDual ℝ ℝ) :
    ν +ᵥ range (weightMomentMap fun _ : Unit ↦ ContinuousLinearMap.id ℝ ℝ) = {η | η 1 ≤ ν 1} := by
  ext η
  rw [mem_ofPred_eq (p := fun η : StrongDual ℝ ℝ ↦ η 1 ≤ ν 1), mem_vadd_set_iff_neg_vadd_mem,
    vadd_eq_add, neg_add_eq_sub]
  refine ⟨fun ⟨z, hz⟩ ↦ ?_, fun h ↦ ?_⟩
  · -- The value at `1` is `-½ |z|² ≤ 0`.
    have h := DFunLike.congr_fun hz 1
    simp only [weightMomentMap_apply, ContinuousLinearMap.id_apply, Finset.univ_unique,
      Finset.sum_singleton, one_mul, sub_apply] at h
    linarith [show 0 ≤ z.1.ofLp default ^ 2 + z.2.ofLp default ^ 2 by positivity]
  · -- Realize `η - ν = -c`, `c ≥ 0`, by the coordinate `z = √(2c)`.
    refine ⟨(WithLp.toLp 2 fun _ ↦ √(2 * (ν 1 - η 1)), 0), ContinuousLinearMap.ext_ring ?_⟩
    have hc : 0 ≤ 2 * (ν 1 - η 1) := by linarith
    simp only [weightMomentMap_apply, ContinuousLinearMap.id_apply, Finset.univ_unique,
      Finset.sum_singleton, one_mul, sub_apply, PiLp.zero_apply, Real.sq_sqrt hc]
    ring

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ ℝ H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

section Pole

variable [I.Boundaryless] [T2Space G]
  [DistribMulAction G (EuclideanSpace ℝ Unit × EuclideanSpace ℝ Unit)]
  [SMulCommClass G ℝ (EuclideanSpace ℝ Unit × EuclideanSpace ℝ Unit)]
  [ContMDiffSMul I 𝓘(ℝ, EuclideanSpace ℝ Unit × EuclideanSpace ℝ Unit) ∞ G
    (EuclideanSpace ℝ Unit × EuclideanSpace ℝ Unit)]
  {C : Type*} [FunLike C G Circle]

/-- **The model at a pole.** Let a Lie group `G` with Lie algebra `ℝ`, such as the circle, act on
`ℂ` through a character `χ` of weight `1`, `χ (exp ξ) = e^{iξ}`. Then the model `z ↦ ν - ½ |z|²` at
a fixed point maps the neighbourhoods of `0` onto the neighbourhoods of `ν` in the half-line
`η ≤ ν`. -/
theorem map_fixedPointModelMap_nhds_zero_of_weight_one (ν : StrongDual ℝ ℝ) {χ : C}
    (hχ : ∀ (g : G) z, g • z = weightRotation (fun _ : Unit ↦ Complex.arg (χ g : ℂ)) z)
    (hα : ∀ ξ : GroupLieAlgebra I G, χ (mulInvariantExp (I := I) ξ) = Circle.exp ξ) :
    map (fixedPointModelMap I G stdSymplecticForm ν)
        (𝓝 (0 : EuclideanSpace ℝ Unit × EuclideanSpace ℝ Unit)) = 𝓝[{η | η 1 ≤ ν 1}] ν := by
  have hα' (j : Unit) (ξ : GroupLieAlgebra I G) :
      (fun _ : Unit ↦ χ) j (mulInvariantExp (I := I) ξ) =
        Circle.exp ((fun _ : Unit ↦ ContinuousLinearMap.id ℝ ℝ) j ξ) :=
    hα ξ
  rw [map_fixedPointModelMap_nhds hχ hα' 0, vadd_range_weightMomentMap_id,
    fixedPointModelMap_eq_add_weightMomentMap hχ hα', weightMomentMap_zero, add_zero]

end Pole

/-! ### The equator: a free orbit -/

section Equator

variable {K : Subgroup G} [ChartedSpace (EuclideanSpace ℝ (Fin 0)) K]
  [LieGroup 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) ∞ K] [T2Space K]
  [DistribMulAction K (EuclideanSpace ℝ Empty × EuclideanSpace ℝ Empty)]
  [SMulCommClass K ℝ (EuclideanSpace ℝ Empty × EuclideanSpace ℝ Empty)]
  [ContMDiffSMul 𝓘(ℝ, EuclideanSpace ℝ (Fin 0))
    𝓘(ℝ, EuclideanSpace ℝ Empty × EuclideanSpace ℝ Empty) ∞ K
    (EuclideanSpace ℝ Empty × EuclideanSpace ℝ Empty)]
  [DistribMulAction K (StrongDual ℝ ℝ)] [IsMulCommutative G]
  {ν : StrongDual ℝ ℝ} {R : ℝ →L[ℝ] GroupLieAlgebra 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) K}
  {hfK : ∀ (k : K) (y : StrongDual ℝ ℝ × (EuclideanSpace ℝ Empty × EuclideanSpace ℝ Empty)),
    localModelMap stdSymplecticForm ν (ContinuousLinearMap.id ℝ ℝ) R (k • y) =
      localModelMap stdSymplecticForm ν (ContinuousLinearMap.id ℝ ℝ) R y ∘L
        Lie.adjointContinuousLinearMap (I := I) (k : G)⁻¹}

/-- **The model on the equator.** Let a commutative Lie group `G` with Lie algebra `ℝ`, such as
the circle, act with a discrete stabilizer `K`, a Lie group modelled on `ℝ⁰`, so that the slice is
`0` and `𝔪 = 𝔱` with `P` the identity. Then the momentum map of the model `G ×_K 𝔱*` maps the
neighbourhoods of `[g, a]` onto the neighbourhoods of its value `ν + a`. -/
theorem map_balancedProductInducedMomentMap_nhds_of_free (g : G)
    (y : StrongDual ℝ ℝ × (EuclideanSpace ℝ Empty × EuclideanSpace ℝ Empty)) :
    map (fun x ↦ (LinearMap.toContinuousLinearMap (balancedProductInducedMomentMap G hfK x) :
        StrongDual ℝ ℝ)) (𝓝 (BalancedProduct.mk K (K.toRightTranslation g) y)) =
      𝓝 (ν + y.1) := by
  -- The Lie algebra `GroupLieAlgebra 𝓘(ℝ, F) K` of `K` is the model space `F = ℝ⁰` by definition.
  have : Subsingleton (GroupLieAlgebra 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) K) :=
    inferInstanceAs (Subsingleton (EuclideanSpace ℝ (Fin 0)))
  -- There are no weights, the slice `ℂ^∅` is a point, and `𝔨 = 0`.
  have hχ (k : K) (z : EuclideanSpace ℝ Empty × EuclideanSpace ℝ Empty) :
      k • z = weightRotation (fun j ↦ Complex.arg ((Empty.elim j : K →* Circle) k : ℂ)) z :=
    Subsingleton.elim _ _
  have hβ (j : Empty) (κ : GroupLieAlgebra 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) K) :
      (Empty.elim j : K →* Circle) (mulInvariantExp (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 0))) κ) =
        Circle.exp ((Empty.elim j : StrongDual ℝ (EuclideanSpace ℝ (Fin 0))) κ) :=
    j.elim
  have h := map_balancedProductInducedMomentMap_nhds (hfK := hfK) hχ hβ
    (fun κ ↦ by rw [Subsingleton.elim κ 0, map_zero]; exact (ContinuousLinearMap.id ℝ ℝ).map_zero)
    (fun _ ↦ Subsingleton.elim _ _)
    g y
  -- The local cone is all of `𝔱*`, since `P` is the identity.
  have hA : (range fun a : StrongDual ℝ ℝ ↦ a.comp (ContinuousLinearMap.id ℝ ℝ)) = univ :=
    range_eq_univ.2 fun η ↦ ⟨η, η.comp_id⟩
  rw [hA, univ_add (range_nonempty _), vadd_set_univ, nhdsWithin_univ,
    localModelMap_eq_add_weightMomentMap _ _ _ hχ hβ, ContinuousLinearMap.comp_id,
    Subsingleton.elim y.2 0, weightMomentMap_zero, add_zero] at h
  exact h

end Equator

end TauCeti.Examples.TorusLocalModel
