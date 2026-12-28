/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame

/-!
# Local expansion of a smooth family of sections

Let `σ_p` be a family of sections of a vector bundle `V → M` of finite rank, indexed by the points
`p` of a manifold `P` and jointly `C^n` in `(p, x) ∈ P × M`. Near a point of `M` it is a
combination

`σ_p = ∑ⱼ gⱼ(p, ·) sⱼ`

of finitely many `C^n` sections `sⱼ`, defined on all of `M` and independent of the parameter, with
jointly `C^n` coefficients `gⱼ` (`TauCeti.exists_eq_sum_smul_of_contMDiff_family`). The
neighbourhood of `M` does not depend on `p`. This reduces statements about an operator on sections
that is local and satisfies a Leibniz rule, applied to a family `σ_p`, to its values on sections
that do not depend on `p`.

## Main results

* `TauCeti.exists_eq_sum_smul_of_contMDiff_family`: the local expansion.
-/

public section

open Bundle Module Set
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  {HP : Type*} [TopologicalSpace HP] {J : ModelWithCorners ℝ EP HP}
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  {n : ℕ∞ω} [IsManifold I n M] [ContMDiffVectorBundle n F V I]

/-- **Local expansion of a smooth family of sections.** Near a point `x₀`, a family `σ_p` of
sections that is jointly `C^n` in the parameter `p` and the point of `M`, `n ≤ ∞`, is a combination
`∑ⱼ gⱼ(p, ·) sⱼ` of finitely many `C^n` sections `sⱼ` that do not depend on the parameter, with
jointly `C^n` coefficients `gⱼ`. The neighbourhood of `x₀` is the same for all parameters. -/
theorem exists_eq_sum_smul_of_contMDiff_family (hn : n ≤ ∞) {σ : P → Π x : M, V x}
    (hσ : ContMDiff (J.prod I) (I.prod 𝓘(ℝ, F)) n
      fun q : P × M ↦ TotalSpace.mk' F q.2 (σ q.1 q.2)) (x₀ : M) :
    ∃ U : Set M, IsOpen U ∧ x₀ ∈ U ∧ ∃ (s : Fin (finrank ℝ F) → Π x : M, V x)
      (g : Fin (finrank ℝ F) → P × M → ℝ), (∀ j, CMDiff n (T% (s j))) ∧
        (∀ j, ContMDiffOn (J.prod I) 𝓘(ℝ) n (g j) (univ ×ˢ U)) ∧
        ∀ p, ∀ x ∈ U, σ p x = ∑ j, g j (p, x) • s j x := by
  let e := trivializationAt F V x₀
  let b := finBasis ℝ F
  have hx₀ : x₀ ∈ e.baseSet := mem_baseSet_trivializationAt F V x₀
  -- Smooth sections on `M` that agree with the local frame of `e` near `x₀`.
  obtain ⟨s, hs, hse⟩ := e.exists_contMDiff_eventuallyEq_localFrame (I := I) b hn hx₀
  obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1 (hse.and (e.open_baseSet.mem_nhds hx₀))
  refine ⟨U, hUo, hxU, s, fun j q ↦ b.repr (e (TotalSpace.mk' F q.2 (σ q.1 q.2))).2 j, hs,
    fun j ↦ ?_, fun p x hx ↦ ?_⟩
  · have hcoord : ContMDiffOn (J.prod I) 𝓘(ℝ, F) n
        (fun q : P × M ↦ (e (TotalSpace.mk' F q.2 (σ q.1 q.2))).2) (univ ×ˢ U) := fun q hq ↦
      ((e.contMDiffAt_iff (e.mem_source.2 (hU q.2 hq.2).2)).1 (hσ q)).2.contMDiffWithinAt
    exact (LinearMap.toContinuousLinearMap (b.coord j)).contMDiff.comp_contMDiffOn hcoord
  · obtain ⟨hsx, hxe⟩ := hU x hx
    rw [← (e.basisAt b hxe).sum_repr (σ p x)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hsx j, e.localFrame_apply_of_mem_baseSet b hxe]
    simp [Trivialization.basisAt]

end TauCeti
