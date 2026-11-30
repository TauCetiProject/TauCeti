/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.CompatibleCouple
public import TauCeti.Analysis.Normed.Lp.PiLp.Basic

/-!
# Finite `ℓ^q` products of compatible couples

For a finite family `i ↦ (X₀ i, X₁ i)` of compatible couples in ambient spaces `V i` and exponents
`1 ≤ q₀, q₁ ≤ ∞`, the spaces `PiLp q₀ X₀` and `PiLp q₁ X₁` form a compatible couple
`TauCeti.CompatibleCouple.piLp q₀ q₁ C` in the ambient product `∀ i, V i`, embedded
coordinatewise. Its intersection consists of the families whose coordinates lie in `X₀ i ∩ X₁ i`
(`TauCeti.CompatibleCouple.mem_piLp_inter_iff`).

Its sum space is the product of the coordinate sum spaces `X₀ i + X₁ i`: the coordinate inclusions
`TauCeti.CompatibleCouple.sumSingle` and projections `TauCeti.CompatibleCouple.sumProj` of the sum
spaces (built from `TauCeti.CompatibleCouple.piLp_single_compat` and
`TauCeti.CompatibleCouple.piLp_proj_compat`) satisfy
`sumProj q₀ q₁ C k (sumSingle q₀ q₁ C j u) = Pi.single j u k`
(`TauCeti.CompatibleCouple.sumProj_sumSingle`) and
`∑ k, sumSingle q₀ q₁ C k (sumProj q₀ q₁ C k u) = u`
(`TauCeti.CompatibleCouple.sum_sumSingle_sumProj`), and both lie over the coordinate maps of
`∀ i, V i`.

These couples are the vector-valued sequence spaces of interpolation theory: Bergh–Löfström,
Theorem 5.1.2, computes their complex interpolation spaces as
`[ℓ^{q₀}(X₀), ℓ^{q₁}(X₁)]_θ = ℓ^q([X₀, X₁]_θ)` with `1 / q = (1 - θ) / q₀ + θ / q₁`, which for two
coordinates interpolates two-term maps such as `(x, y) ↦ (x + y, x - y)` in Clarkson's
inequalities.

## References

* J. Bergh and J. Löfström, *Interpolation Spaces. An Introduction*, Grundlehren 223,
  Springer, 1976, §5.1 (Theorem 5.1.2).
-/

public noncomputable section

open scoped ENNReal

namespace TauCeti.CompatibleCouple

section Defs

variable {𝕜 ι : Type*} [Semiring 𝕜] {X₀ X₁ V : ι → Type*}
  [∀ i, NormedAddCommGroup (X₀ i)] [∀ i, Module 𝕜 (X₀ i)]
  [∀ i, NormedAddCommGroup (X₁ i)] [∀ i, Module 𝕜 (X₁ i)]
  [∀ i, AddCommMonoid (V i)] [∀ i, Module 𝕜 (V i)] [∀ i, TopologicalSpace (V i)]

/-- Coordinatewise compatible couple `(PiLp q₀ X₀, PiLp q₁ X₁)` in the product `∀ i, V i`. -/
def piLp (q₀ q₁ : ℝ≥0∞) (C : ∀ i, CompatibleCouple 𝕜 (X₀ i) (X₁ i) (V i)) :
    CompatibleCouple 𝕜 (PiLp q₀ X₀) (PiLp q₁ X₁) (∀ i, V i) where
  embed₀ := ContinuousLinearMap.pi fun i => (C i).embed₀.comp (PiLp.proj q₀ X₀ i)
  embed₁ := ContinuousLinearMap.pi fun i => (C i).embed₁.comp (PiLp.proj q₁ X₁ i)
  embed₀_injective _ _ h := PiLp.ext fun i =>
    (C i).embed₀_injective (by simpa [PiLp.proj_apply] using congrFun h i)
  embed₁_injective _ _ h := PiLp.ext fun i =>
    (C i).embed₁_injective (by simpa [PiLp.proj_apply] using congrFun h i)

/-- `embed₀` of `CompatibleCouple.piLp` acts coordinatewise. -/
@[simp]
theorem piLp_embed₀_apply (q₀ q₁ : ℝ≥0∞) (C : ∀ i, CompatibleCouple 𝕜 (X₀ i) (X₁ i) (V i))
    (x : PiLp q₀ X₀) (i : ι) :
    (piLp q₀ q₁ C).embed₀ x i = (C i).embed₀ (x i) :=
  (rfl)

/-- `embed₁` of `CompatibleCouple.piLp` acts coordinatewise. -/
@[simp]
theorem piLp_embed₁_apply (q₀ q₁ : ℝ≥0∞) (C : ∀ i, CompatibleCouple 𝕜 (X₀ i) (X₁ i) (V i))
    (x : PiLp q₁ X₁) (i : ι) :
    (piLp q₀ q₁ C).embed₁ x i = (C i).embed₁ (x i) :=
  (rfl)

end Defs

variable {𝕜 ι : Type*} [NormedField 𝕜] {X₀ X₁ V : ι → Type*}
  [∀ i, NormedAddCommGroup (X₀ i)] [∀ i, NormedSpace 𝕜 (X₀ i)]
  [∀ i, NormedAddCommGroup (X₁ i)] [∀ i, NormedSpace 𝕜 (X₁ i)]
  [∀ i, AddCommGroup (V i)] [∀ i, Module 𝕜 (V i)] [∀ i, TopologicalSpace (V i)]
  {q₀ q₁ : ℝ≥0∞} {C : ∀ i, CompatibleCouple 𝕜 (X₀ i) (X₁ i) (V i)}

/-- A pair of families lies in the intersection `ℓ^{q₀}(X₀) ∩ ℓ^{q₁}(X₁)` exactly when each pair
of coordinates lies in `X₀ i ∩ X₁ i`. -/
theorem mem_piLp_inter_iff [Fintype ι] [Fact (1 ≤ q₀)] [Fact (1 ≤ q₁)]
    {x : PiLp q₀ X₀ × PiLp q₁ X₁} :
    x ∈ (piLp q₀ q₁ C).inter ↔ ∀ i, (x.1 i, x.2 i) ∈ (C i).inter := by
  simp [funext_iff]

/-! ### The coordinate maps of the sum spaces -/

section Coordinate

variable [Fintype ι] [Fact (1 ≤ q₀)] [Fact (1 ≤ q₁)]

omit [Fintype ι] [Fact (1 ≤ q₀)] [Fact (1 ≤ q₁)] in
/-- The family `((C j).embed₀ (Pi.single k x j))_j` is `Pi.single k ((C k).embed₀ x)`. -/
private theorem embed₀_single [DecidableEq ι] (k : ι) (x : X₀ k) :
    (piLp q₀ q₁ C).embed₀ (PiLp.single q₀ k x) = Pi.single k ((C k).embed₀ x) := by
  ext j
  rcases eq_or_ne j k with rfl | hj <;> simp [*]

omit [Fintype ι] [Fact (1 ≤ q₀)] [Fact (1 ≤ q₁)] in
private theorem embed₁_single [DecidableEq ι] (k : ι) (x : X₁ k) :
    (piLp q₀ q₁ C).embed₁ (PiLp.single q₁ k x) = Pi.single k ((C k).embed₁ x) := by
  ext j
  rcases eq_or_ne j k with rfl | hj <;> simp [*]

variable [∀ i, ContinuousAdd (V i)]

/-- The two coordinate inclusions agree on `(C k).inter` after embedding into the product sum
space `(piLp q₀ q₁ C).SumSpace`. -/
theorem piLp_single_compat [DecidableEq ι]
    (C : ∀ i, CompatibleCouple 𝕜 (X₀ i) (X₁ i) (V i)) (k : ι) (x : (C k).inter) :
    (piLp q₀ q₁ C).fstToSum (PiLp.singleCLM q₀ 𝕜 X₀ k ((C k).interFst x)) =
      (piLp q₀ q₁ C).sndToSum (PiLp.singleCLM q₁ 𝕜 X₁ k ((C k).interSnd x)) :=
  sumSpace_ext _ <| by
    simp only [sumSpaceEmbed_fstToSum, sumSpaceEmbed_sndToSum, PiLp.singleCLM_apply,
      embed₀_single, embed₁_single]
    exact congrArg _ ((C k).embed₀_interFst x)

variable (q₀ q₁ C) in
/-- The inclusion `X₀ k + X₁ k → ℓ^{q₀}(X₀) + ℓ^{q₁}(X₁)` of the `k`-th coordinate of the sum
spaces: `x₀ + x₁ ↦ single k x₀ + single k x₁`. It lies over `Pi.single k`
(`sumSpaceEmbed_sumSingle`). -/
def sumSingle [DecidableEq ι] (k : ι) : (C k).SumSpace →L[𝕜] (piLp q₀ q₁ C).SumSpace :=
  (C k).sumLift ((piLp q₀ q₁ C).fstToSum.comp (PiLp.singleCLM q₀ 𝕜 X₀ k))
    ((piLp q₀ q₁ C).sndToSum.comp (PiLp.singleCLM q₁ 𝕜 X₁ k))
    (fun x => by simpa only [ContinuousLinearMap.comp_apply] using piLp_single_compat C k x)

@[simp]
theorem sumSingle_fstToSum [DecidableEq ι] (k : ι) (x : X₀ k) :
    sumSingle q₀ q₁ C k ((C k).fstToSum x) = (piLp q₀ q₁ C).fstToSum (PiLp.single q₀ k x) := by
  simp [sumSingle]

@[simp]
theorem sumSingle_sndToSum [DecidableEq ι] (k : ι) (x : X₁ k) :
    sumSingle q₀ q₁ C k ((C k).sndToSum x) = (piLp q₀ q₁ C).sndToSum (PiLp.single q₁ k x) := by
  simp [sumSingle]

/-- The coordinate inclusion of the sum spaces lies over `Pi.single k : V k → (∀ i, V i)`. -/
@[simp]
theorem sumSpaceEmbed_sumSingle [DecidableEq ι] (k : ι) (u : (C k).SumSpace) :
    (piLp q₀ q₁ C).sumSpaceEmbed (sumSingle q₀ q₁ C k u) =
      Pi.single k ((C k).sumSpaceEmbed u) := by
  obtain ⟨x₀, x₁, rfl⟩ := (C k).exists_fstToSum_add_sndToSum_eq u
  simp [embed₀_single, embed₁_single, Pi.single_add]

/-- Compatibility of the `k`-th coordinate projections on the intersection space of `piLp`. -/
theorem piLp_proj_compat (C : ∀ i, CompatibleCouple 𝕜 (X₀ i) (X₁ i) (V i)) (k : ι)
    (x : (piLp q₀ q₁ C).inter) :
    (C k).fstToSum (PiLp.proj (𝕜 := 𝕜) q₀ X₀ k ((piLp q₀ q₁ C).interFst x)) =
      (C k).sndToSum (PiLp.proj (𝕜 := 𝕜) q₁ X₁ k ((piLp q₀ q₁ C).interSnd x)) :=
  sumSpace_ext _ <| by simpa using congrFun ((piLp q₀ q₁ C).embed₀_interFst x) k

variable (q₀ q₁ C) in
/-- The projection `ℓ^{q₀}(X₀) + ℓ^{q₁}(X₁) → X₀ k + X₁ k` onto the `k`-th coordinate of the sum
spaces: `x₀ + x₁ ↦ x₀ k + x₁ k`. It lies over the evaluation at `k` (`sumSpaceEmbed_sumProj`). -/
def sumProj (k : ι) : (piLp q₀ q₁ C).SumSpace →L[𝕜] (C k).SumSpace :=
  (piLp q₀ q₁ C).sumLift ((C k).fstToSum.comp (PiLp.proj q₀ X₀ k))
    ((C k).sndToSum.comp (PiLp.proj q₁ X₁ k))
    (fun x => by simpa only [ContinuousLinearMap.comp_apply] using piLp_proj_compat C k x)

@[simp]
theorem sumProj_fstToSum (k : ι) (x : PiLp q₀ X₀) :
    sumProj q₀ q₁ C k ((piLp q₀ q₁ C).fstToSum x) = (C k).fstToSum (x k) := by
  simp [sumProj]

@[simp]
theorem sumProj_sndToSum (k : ι) (x : PiLp q₁ X₁) :
    sumProj q₀ q₁ C k ((piLp q₀ q₁ C).sndToSum x) = (C k).sndToSum (x k) := by
  simp [sumProj]

/-- The coordinate projection of the sum spaces lies over the evaluation at `k`. -/
@[simp]
theorem sumSpaceEmbed_sumProj (k : ι) (u : (piLp q₀ q₁ C).SumSpace) :
    (C k).sumSpaceEmbed (sumProj q₀ q₁ C k u) = (piLp q₀ q₁ C).sumSpaceEmbed u k := by
  obtain ⟨x₀, x₁, rfl⟩ := (piLp q₀ q₁ C).exists_fstToSum_add_sndToSum_eq u
  simp

@[simp]
theorem sumProj_sumSingle [DecidableEq ι] (k j : ι) (u : (C j).SumSpace) :
    sumProj q₀ q₁ C k (sumSingle q₀ q₁ C j u) =
      Pi.single (M := fun i => (C i).SumSpace) j u k := by
  refine sumSpace_ext _ ?_
  rcases eq_or_ne k j with rfl | hk <;> simp [*]

/-- The sum space of `(ℓ^{q₀}(X₀), ℓ^{q₁}(X₁))` is the product of the coordinate sum spaces:
every element is the sum of the coordinate inclusions of its coordinate projections. -/
theorem sum_sumSingle_sumProj [DecidableEq ι] (u : (piLp q₀ q₁ C).SumSpace) :
    ∑ k, sumSingle q₀ q₁ C k (sumProj q₀ q₁ C k u) = u := by
  refine sumSpace_ext _ ?_
  simp [map_sum, Finset.univ_sum_single]

end Coordinate

end TauCeti.CompatibleCouple

end
