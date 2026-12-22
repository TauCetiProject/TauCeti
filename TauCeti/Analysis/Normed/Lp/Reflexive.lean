/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Reflexive
public import TauCeti.Analysis.Normed.Lp.Dual.Family

/-!
# Reflexivity of `ℓᵖ`

Over real or complex scalars, an `ℓᵖ` sum of reflexive normed spaces is reflexive for
`1 < p < ∞` (`lp.surjective_inclusionInDoubleDual`). The fibres may depend on the index,
and the index type is arbitrary. Dependent sequence duality identifies a bidual element
with an `ℓᵖ` family of fibre bidual elements, using `lp.strongDualEquiv`. Reflexivity supplies
their preimages, whose norms agree coordinatewise, so they form an `ℓᵖ` family as well.

On an infinite index type, `ℓ¹` is not reflexive
(`lp.not_surjective_inclusionInDoubleDual_one`). Indeed `ℓ¹` is isometric to the dual of `c₀`,
a Banach space is reflexive exactly when its dual is, and `c₀` is not reflexive. By James's
basis criterion the coordinate basis of `ℓ¹` is therefore not shrinking. Together with the
coordinate basis of `c₀`, which is shrinking but not boundedly complete, this shows that the two
conditions of James's criterion are independent. The bounded completeness of the coordinate basis
of `ℓ¹` is `lp.isBoundedlyComplete_toSchauderBasis_unconditionalBasis` in `Lp.Basis`.

## References

* F. Albiac and N. J. Kalton, *Topics in Banach Space Theory*, Chapters 1 and 3.
* R. E. Megginson, *An Introduction to Banach Space Theory*, §4.4.
-/

public section

noncomputable section

open Filter Function NormedSpace Set Topology
open scoped ENNReal ZeroAtInfty

namespace lp

variable {𝕜 ι : Type*} [RCLike 𝕜]

/-- On an infinite index type, `ℓ¹` is not reflexive. -/
theorem not_surjective_inclusionInDoubleDual_one [Infinite ι] :
    ¬ Surjective (inclusionInDoubleDual 𝕜 (lp (fun _ : ι ↦ 𝕜) 1)) := by
  -- `ℓ¹` is the dual of `c₀` on the discrete topology.
  let : TopologicalSpace ι := ⊥
  have : DiscreteTopology ι := ⟨rfl⟩
  -- The target is named so that its module structure is the one of the continuous dual.
  rw [ContinuousLinearEquiv.surjective_inclusionInDoubleDual_iff (F := StrongDual 𝕜 C₀(ι, 𝕜))
    (ZeroAtInftyContinuousMap.dualEquiv 𝕜 ι).toContinuousLinearEquiv,
    TauCeti.surjective_inclusionInDoubleDual_strongDual_iff]
  exact ZeroAtInftyContinuousMap.not_surjective_inclusionInDoubleDual

/-- The coordinate basis of `ℓ¹` is not shrinking. -/
theorem not_isShrinking_toSchauderBasis_unconditionalBasis_one :
    ¬ (unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) ENNReal.one_ne_top).toSchauderBasis.IsShrinking :=
  fun h ↦
  -- A shrinking and boundedly complete basis would make `ℓ¹` reflexive.
  not_surjective_inclusionInDoubleDual_one <|
    (unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) ENNReal.one_ne_top).toSchauderBasis
      |>.surjective_inclusionInDoubleDual_of_isShrinking_of_isBoundedlyComplete h
        (isBoundedlyComplete_toSchauderBasis_unconditionalBasis _)

/-- For `1 < p < ∞`, an arbitrary dependent ℓᵖ sum of reflexive normed spaces is
reflexive. Neither completeness of the fibres nor countability of the index type
needs to be assumed separately. -/
theorem surjective_inclusionInDoubleDual {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp₁ : 1 < p) (hp : p ≠ ∞)
    (hE : ∀ i, Surjective (inclusionInDoubleDual 𝕜 (E i))) :
    Surjective (inclusionInDoubleDual 𝕜 (lp E p)) := by
  have : Fact (1 ≤ p.conjExponent) := ⟨ENNReal.HolderConjugate.one_le _ p⟩
  have hq : p.conjExponent ≠ ∞ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt _ p).2 hp₁).ne
  let D := strongDualEquiv 𝕜 E p.conjExponent p hp
  let D' := strongDualEquiv 𝕜 (fun i ↦ StrongDual 𝕜 (E i)) p p.conjExponent hq
  intro Φ
  let a := D'.symm (Φ.comp D.toContinuousLinearEquiv.toContinuousLinearMap)
  choose x hx using fun i ↦ hE i (a i)
  have hnorm (i : ι) : ‖x i‖ = ‖a i‖ := by
    rw [← hx i]
    exact ((inclusionInDoubleDualLi 𝕜 (E := E i)).norm_map (x i)).symm
  let v : lp E p := ⟨x, a.memℓp.mono' fun i ↦ (hnorm i).le⟩
  refine ⟨v, ContinuousLinearMap.ext fun f ↦ ?_⟩
  obtain ⟨b, rfl⟩ := D.surjective f
  have hΦ : Φ (D b) = D' a b := by simp [a]
  rw [dual_def, hΦ]
  simp only [D, D', strongDualEquiv_apply, ← hx, dual_def, v, lp.coe_mk]

end lp
