/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Topology.Algebra.Module.Spaces.PointwiseConvergenceCLM
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.Normed.Module.RieszLemma
import Mathlib.Order.Filter.AtTopBot.Prod
import TauCeti.Analysis.Normed.Module.Dual.Submodule
import TauCeti.Topology.Algebra.Module.Spaces.PointwiseConvergenceCLM

/-!
# Rank-one nets in the strong operator topology

On an infinite-dimensional normed space, finite sets of test vectors have proper closed spans.
The Hahn–Banach separation theorem `Submodule.exists_dual_forall_mem_eq_zero_eq_one` gives
functionals which vanish on these spans and take value one on suitable unit vectors.
Using reciprocal scalings gives two strongly null nets of rank-one maps whose composition is
a prescribed rank-one map with a range vector of positive norm. The outer maps have norms
tending to infinity and the inner maps converge to zero in operator norm.
-/

open Filter Topology

variable {𝕜 E X Y : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
  [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]

private theorem exists_dual_vanishing_on_finset (hE : ¬ FiniteDimensional 𝕜 E) (s : Finset E) :
    ∃ (z : E) (g : StrongDual 𝕜 E), ‖z‖ = 1 ∧ g z = 1 ∧
      ∀ x ∈ Submodule.span 𝕜 (s : Set E), g x = 0 := by
  let := IsRCLikeNormedField.rclike 𝕜
  let M := Submodule.span 𝕜 (s : Set E)
  let : FiniteDimensional 𝕜 M := FiniteDimensional.span_finset 𝕜 s
  have hM : M ≠ ⊤ := by
    intro h
    have : FiniteDimensional 𝕜 (⊤ : Submodule 𝕜 E) := h ▸ ‹FiniteDimensional 𝕜 M›
    exact hE Submodule.topEquiv.finiteDimensional
  have hclosed := M.isClosed_of_finiteDimensional
  obtain ⟨z, hz, hzn, -⟩ :=
    riesz_lemma_of_lt_one hclosed (SetLike.exists_notMem_of_ne_top M hM) zero_lt_one
  obtain ⟨g, hg, hgz⟩ := Submodule.exists_dual_forall_mem_eq_zero_eq_one hclosed hz
  exact ⟨z, g, hzn, hgz, hg⟩

public section

namespace ContinuousLinearMap

/-- A rank-one map `φ.smulRight y` with `‖y‖ > 0` factors through an infinite-dimensional
space via two strongly null rank-one nets. The outer net annihilates each indexed finite span
and its operator norms tend to infinity. The inner net tends to zero even in operator norm.
The index is ordered by inclusion of its finite set and increase of its natural number. -/
theorem exists_tendsto_zero_rank_one_comp (hE : ¬ FiniteDimensional 𝕜 E)
    {φ : StrongDual 𝕜 X} (hφ : φ ≠ 0) {y : Y} (hy : 0 < ‖y‖) :
    ∃ (S : Finset E × ℕ → E →L[𝕜] Y) (T : Finset E × ℕ → X →L[𝕜] E),
      (∀ i, Module.finrank 𝕜 (S i).toLinearMap.range = 1 ∧
        Module.finrank 𝕜 (T i).toLinearMap.range = 1 ∧ (S i).comp (T i) = φ.smulRight y) ∧
      (∀ i, ∀ x ∈ Submodule.span 𝕜 (i.1 : Set E), S i x = 0) ∧
      Tendsto (fun i ↦ toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) E Y (S i)) atTop (𝓝 0) ∧
      Tendsto (fun i ↦ ‖S i‖) atTop atTop ∧ Tendsto T atTop (𝓝 0) := by
  classical
  let := IsRCLikeNormedField.rclike 𝕜
  choose z g hzn hgz hg using exists_dual_vanishing_on_finset hE
  let a (i : Finset E × ℕ) : 𝕜 := ((i.2 + 1 : ℕ) : 𝕜)
  have ha (i : Finset E × ℕ) : a i ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have han (i : Finset E × ℕ) : ‖a i‖ = (i.2 : ℝ) + 1 :=
    (RCLike.norm_natCast (K := 𝕜) (i.2 + 1)).trans (by simp)
  let S (i : Finset E × ℕ) := (g i.1).smulRight (a i • y)
  let T (i : Finset E × ℕ) := φ.smulRight ((a i)⁻¹ • z i.1)
  have hS (i : Finset E × ℕ) (x : E) (hx : x ∈ Submodule.span 𝕜 (i.1 : Set E)) :
      S i x = 0 := by simp [S, hg i.1 x hx]
  have ha_top : Tendsto (fun i ↦ ‖a i‖) atTop atTop := by
    have hsnd : Tendsto (Prod.snd : Finset E × ℕ → ℕ) atTop atTop := by
      rw [← prod_atTop_atTop_eq]
      exact tendsto_snd
    simpa only [han, Function.comp_apply] using
      tendsto_atTop_add_const_right atTop (1 : ℝ) (tendsto_natCast_atTop_atTop.comp hsnd)
  have hy₀ : y ≠ 0 := ne_zero_of_norm_ne_zero hy.ne'
  refine ⟨S, T, fun i ↦ ?_, hS, ?_, ?_, ?_⟩
  · have hg₀ : g i.1 ≠ 0 := by
      intro h
      simpa [h] using hgz i.1
    have hz₀ : z i.1 ≠ 0 := by
      intro h
      simpa [h] using hzn i.1
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [S]
      rw [range_smulRight_apply hg₀, finrank_span_singleton (smul_ne_zero (ha i) hy₀)]
    · dsimp only [T]
      rw [range_smulRight_apply hφ, finrank_span_singleton (smul_ne_zero (inv_ne_zero (ha i)) hz₀)]
    · ext x
      simp [S, T, smulRight_apply, hgz, smul_smul, ha i]
  · apply PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.2
    intro x
    simp only [toPointwiseConvergenceCLM_apply_apply, zero_apply]
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [eventually_ge_atTop (({x}, 0) : Finset E × ℕ)] with i hi
    exact hS i x (Submodule.subset_span (Finset.singleton_subset_iff.1 hi.1))
  · refine tendsto_atTop_mono (fun i ↦ ?_) (ha_top.const_mul_atTop hy)
    have h := (S i).le_opNorm (z i.1)
    simpa [S, smulRight_apply, hgz, hzn, norm_smul, mul_comm] using h
  · apply tendsto_zero_iff_norm_tendsto_zero.2
    simpa [T, norm_smulRight_apply, norm_smul, hzn] using
      (tendsto_inv_atTop_zero.comp ha_top).const_mul ‖φ‖

end ContinuousLinearMap

namespace PointwiseConvergenceCLM

/-- Evaluating a product at a nonzero vector is discontinuous at the pair of zero
endomorphisms in the strong operator topology on an infinite-dimensional normed space. -/
theorem not_continuousAt_comp_apply_zero (hE : ¬ FiniteDimensional 𝕜 E) {x : E}
    (hx : x ≠ 0) :
    ¬ ContinuousAt (fun p : (E →Lₚₜ[𝕜] E) × (E →Lₚₜ[𝕜] E) ↦ p.1 (p.2 x)) (0, 0) := by
  classical
  let := IsRCLikeNormedField.rclike 𝕜
  obtain ⟨g, hgx⟩ := SeparatingDual.exists_eq_one (R := 𝕜) hx
  have hg : g ≠ 0 := by
    intro h
    simp [h] at hgx
  obtain ⟨S, T, hcomp, -, hS, -, hT⟩ :=
    ContinuousLinearMap.exists_tendsto_zero_rank_one_comp hE hg (norm_pos_iff.2 hx)
  intro h
  let q := ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) E E
  have hT' := (q.continuous.tendsto (0 : E →L[𝕜] E)).comp hT
  rw [map_zero] at hT'
  have hlim := h.tendsto.comp (hS.prodMk_nhds hT')
  dsimp only at hlim
  rw [zero_apply] at hlim
  have hconst : Tendsto (fun _ : Finset E × ℕ ↦ x) atTop (𝓝 0) := by
    apply hlim.congr
    intro i
    calc
      q (S i) (q (T i) x) = (S i).comp (T i) x := by
        simp only [q, ContinuousLinearMap.toPointwiseConvergenceCLM_apply_apply,
          ContinuousLinearMap.comp_apply]
      _ = x := by rw [(hcomp i).2.2, ContinuousLinearMap.smulRight_apply, hgx, one_smul]
  exact hx (tendsto_nhds_unique tendsto_const_nhds hconst)

end PointwiseConvergenceCLM
