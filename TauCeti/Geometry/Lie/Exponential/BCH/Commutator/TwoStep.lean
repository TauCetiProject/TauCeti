/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.BCHGroup
public import TauCeti.Geometry.Lie.Exponential.BCH.Commutator.ProductFormula

/-!
# The tangent bracket of a two-step BCH group

Let `L` be a real Lie algebra of nilpotency class at most two. Suppose its algebraic
BCH group carries a finite-dimensional real Lie group structure. If a linear map identifies
the two exponentials near zero on each line in `L`, it preserves brackets
(`TauCeti.BCHGroup.map_lie_of_lieExp_eq_exp`).

The group structure comes from the rational Lie algebra obtained by restricting scalars.
The identity `TauCeti.BCHGroup.commutatorElement_exp_exp` gives an exact
commutator at time `s * t`, so `LeftInvariantDerivation.lie_eq_of_commutatorElement_lieExp_smul`
identifies its generator. The Lie group structure and the exponential comparison are inputs.
-/

public section

open Filter
open scoped ContDiff Manifold Topology

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

namespace TauCeti.BCHGroup

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace (BCHGroup L)] [ChartedSpace H (BCHGroup L)]

/-- In nilpotency class at most two, a linear map from the original Lie algebra to the
Lie algebra of its BCH group preserves brackets if it identifies the two exponentials
near zero on each line. -/
theorem map_lie_of_lieExp_eq_exp (h₂ : LieModule.lowerCentralSeries ℝ L L 2 = ⊥) :
    letI := ratLieAlgebra ℝ L
    letI := LieModule.IsNilpotent.mk L h₂
    ∀ [LieGroup I ∞ (BCHGroup L)],
    letI : T2Space (BCHGroup L) := I.t2Space_of_lieGroup ∞
    ∀ f : L →ₗ[ℝ] LeftInvariantDerivation I (BCHGroup L),
      (∀ x, ∀ᶠ s : ℝ in 𝓝 0, lieExp (f (s • x)) = exp (s • x)) →
        ∀ x y, f ⁅x, y⁆ = ⁅f x, f y⁆ := by
  let _ := ratLieAlgebra ℝ L
  let _ := LieModule.IsNilpotent.mk L h₂
  intro inst
  let _ : T2Space (BCHGroup L) := I.t2Space_of_lieGroup ∞
  intro f hf x y
  symm
  apply (f x).lie_eq_of_commutatorElement_lieExp_smul
  have hm : Tendsto (fun p : ℝ × ℝ ↦ p.1 * p.2) (𝓝 (0, 0)) (𝓝 0) := by
    simpa only [Prod.mk_zero_zero, Prod.fst_zero, Prod.snd_zero, zero_mul] using
      continuous_mul.tendsto ((0, 0) : ℝ × ℝ)
  filter_upwards [(hf x).prodMk_nhds (hf y), hm.eventually (hf ⁅x, y⁆)] with p hxy hz
  have hc (z : L) : ⁅z, ⁅p.1 • x, p.2 • y⁆⁆ = 0 := by
    simpa only [mul_one, h₂, LieSubmodule.mem_bot, Function.iterate_one, LinearMap.comp_apply,
      LieModule.toEnd_apply_apply] using
      LieModule.iterate_toEnd_mem_lowerCentralSeries₂ ℝ L L z (p.1 • x) (p.2 • y) 1
  simp only [← map_smul, hxy.1, hxy.2, hz]
  rw [commutatorElement_exp_exp (hc _) (hc _), smul_lie, lie_smul, smul_smul]

end TauCeti.BCHGroup
