/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Projection
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Order.LiminfLimsup
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# Coordinate projections and the compact endpoint

For a Hilbert basis `(bⱼ)_{j ∈ ℕ}` of `E`, for instance the standard basis of `ℓ²(ℕ)`, the
orthogonal projections `P_k` onto the spans of the first `k` basis vectors
(`TauCeti.hilbertBasisProj`) are finite-rank orthogonal projections increasing strongly to
the identity (`TauCeti.tendsto_hilbertBasisProj_apply`). Their extended Schatten gauges are
`‖P_k‖_p = k^(1/p)` for `p < ∞`, which tends to `∞ = ‖1‖_p`
(`TauCeti.schattenGauge_hilbertBasisProj_of_ne_top`,
`TauCeti.tendsto_schattenGauge_hilbertBasisProj`), and `‖P_k‖_∞ = 1` for `k ≥ 1`
(`TauCeti.schattenGauge_top_hilbertBasisProj`), while the identity, which is not compact,
has `‖1‖_∞ = ∞`.

So the compression bound `‖X‖_p ≤ liminf ‖P_k X P_k‖_p` stops at `p < ∞`: on an
infinite-dimensional space it fails at `p = ∞` for `X = 1` and every family of finite-rank
orthogonal projections (`TauCeti.not_schattenGauge_top_id_le_liminf`), in particular for the
coordinate projections (`TauCeti.not_schattenGauge_top_id_le_liminf_hilbertBasisProj`).
-/

public section

noncomputable section

open Filter Module
open scoped ENNReal NNReal Topology

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*}
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]

/-- An orthogonal projection onto a finite-dimensional subspace has extended Schatten
`∞`-gauge at most `1`. -/
theorem schattenGauge_top_starProjection_le_one (U : Submodule 𝕜 E) [FiniteDimensional 𝕜 U] :
    schattenGauge ∞ U.starProjection ≤ 1 := by
  rw [schattenGauge_starProjection]
  split_ifs <;> simp

/-- **The compression bound stops at `p < ∞`.** On an infinite-dimensional space, the identity
has extended Schatten `∞`-gauge `∞`, while its compressions `P_i 1 P_i` by orthogonal
projections onto finite-dimensional subspaces have `∞`-gauge at most `1`; so
`‖1‖_∞ ≤ liminf ‖P_i 1 P_i‖_∞` fails along every nontrivial filter. -/
theorem not_schattenGauge_top_id_le_liminf (hE : ¬FiniteDimensional 𝕜 E) {ι : Type*}
    {l : Filter ι} [l.NeBot] (U : ι → Submodule 𝕜 E) [∀ i, FiniteDimensional 𝕜 (U i)] :
    ¬schattenGauge ∞ (ContinuousLinearMap.id 𝕜 E) ≤
      liminf (fun i ↦ schattenGauge ∞
        ((U i).starProjection.comp ((ContinuousLinearMap.id 𝕜 E).comp (U i).starProjection)))
        l := by
  rw [schattenGauge_id_of_not_finiteDimensional ∞ hE, top_le_iff]
  intro h
  have hle : liminf (fun i ↦ schattenGauge ∞
      ((U i).starProjection.comp ((ContinuousLinearMap.id 𝕜 E).comp (U i).starProjection)))
      l ≤ 1 := by
    refine liminf_le_of_le (by isBoundedDefault) fun b hb ↦ ?_
    obtain ⟨i, hi⟩ := hb.exists
    refine hi.trans ?_
    rw [ContinuousLinearMap.id_comp, Submodule.starProjection_comp_starProjection_of_le le_rfl]
    exact schattenGauge_top_starProjection_le_one (U i)
  rw [h] at hle
  exact ENNReal.top_ne_one (le_antisymm hle le_top)

variable (b : HilbertBasis ℕ 𝕜 E)

/-- The span of the first `k` vectors of a Hilbert basis indexed by `ℕ`. -/
def hilbertBasisSpan (k : ℕ) : Submodule 𝕜 E :=
  Submodule.span 𝕜 (Set.range fun j : Fin k ↦ b j)

instance (k : ℕ) : FiniteDimensional 𝕜 (hilbertBasisSpan b k) :=
  FiniteDimensional.span_of_finite 𝕜 (Set.finite_range _)

omit [CompleteSpace E] in
/-- The span of the first `k` vectors of a Hilbert basis has dimension `k`. -/
@[simp]
theorem finrank_hilbertBasisSpan (k : ℕ) : finrank 𝕜 (hilbertBasisSpan b k) = k :=
  (finrank_span_eq_card (b.orthonormal.linearIndependent.comp _ Fin.val_injective)).trans
    (Fintype.card_fin k)

omit [CompleteSpace E] in
/-- The spans of initial segments of a Hilbert basis increase. -/
theorem monotone_hilbertBasisSpan : Monotone (hilbertBasisSpan b) := by
  intro k m hkm
  refine Submodule.span_mono ?_
  rintro _ ⟨j, rfl⟩
  exact ⟨Fin.castLE hkm j, rfl⟩

omit [CompleteSpace E] in
/-- The spans of initial segments of a Hilbert basis have dense union. -/
theorem top_le_topologicalClosure_iSup_hilbertBasisSpan :
    ⊤ ≤ (⨆ k, hilbertBasisSpan b k).topologicalClosure := by
  rw [← b.dense_span]
  refine Submodule.topologicalClosure_mono (Submodule.span_le.2 ?_)
  rintro _ ⟨j, rfl⟩
  exact Submodule.mem_iSup_of_mem (j + 1)
    (Submodule.subset_span ⟨⟨j, Nat.lt_succ_self j⟩, rfl⟩)

/-- The orthogonal projection onto the span of the first `k` vectors of a Hilbert basis. -/
def hilbertBasisProj (k : ℕ) : E →L[𝕜] E :=
  (hilbertBasisSpan b k).starProjection

omit [CompleteSpace E] in
/-- The coordinate projections increase strongly to the identity. -/
theorem tendsto_hilbertBasisProj_apply (x : E) :
    Tendsto (fun k ↦ hilbertBasisProj b k x) atTop (𝓝 x) :=
  Submodule.starProjection_tendsto_self (hilbertBasisSpan b) (monotone_hilbertBasisSpan b) x
    (top_le_topologicalClosure_iSup_hilbertBasisSpan b)

omit [CompleteSpace E] in
/-- The coordinate projections are contractions. -/
theorem norm_hilbertBasisProj_le (k : ℕ) : ‖hilbertBasisProj b k‖ ≤ 1 :=
  Submodule.starProjection_norm_le _

/-- For `p < ∞`, the `k`-th coordinate projection has extended Schatten `p`-gauge `k^(1/p)`. -/
theorem schattenGauge_hilbertBasisProj_of_ne_top (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp' : p ≠ ∞)
    (k : ℕ) : schattenGauge p (hilbertBasisProj b k) = (k : ℝ≥0∞) ^ (1 / p.toReal) := by
  rw [hilbertBasisProj, schattenGauge_starProjection, finrank_hilbertBasisSpan]
  simp only [hp', ↓reduceIte]

/-- For `k ≥ 1`, the `k`-th coordinate projection has extended Schatten `∞`-gauge `1`. -/
theorem schattenGauge_top_hilbertBasisProj {k : ℕ} (hk : 0 < k) :
    schattenGauge ∞ (hilbertBasisProj b k) = 1 := by
  rw [hilbertBasisProj, schattenGauge_starProjection, finrank_hilbertBasisSpan]
  simp only [↓reduceIte, hk]

/-- For `p < ∞`, the extended Schatten `p`-gauges `k^(1/p)` of the coordinate projections tend to
`∞`, the gauge of the identity. -/
theorem tendsto_schattenGauge_hilbertBasisProj (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp' : p ≠ ∞) :
    Tendsto (fun k ↦ schattenGauge p (hilbertBasisProj b k)) atTop (𝓝 ∞) := by
  have hq : 0 < 1 / p.toReal :=
    one_div_pos.2 (ENNReal.toReal_pos (one_pos.trans_le Fact.out).ne' hp')
  simp only [schattenGauge_hilbertBasisProj_of_ne_top b p hp']
  exact (ENNReal.tendsto_rpow_at_top hq).comp (ENNReal.tendsto_nat_nhds_top)

omit [CompleteSpace E] in
/-- A Hilbert space with a Hilbert basis indexed by an infinite type is infinite-dimensional. -/
theorem not_finiteDimensional_of_hilbertBasis {ι : Type*} [Infinite ι] (c : HilbertBasis ι 𝕜 E) :
    ¬FiniteDimensional 𝕜 E := fun _ ↦
  Module.Finite.not_linearIndependent_of_infinite _ c.orthonormal.linearIndependent

/-- **The compression bound fails at `p = ∞` for the coordinate projections.** The coordinate
projections `P_k` increase strongly to the identity
(`TauCeti.tendsto_hilbertBasisProj_apply`), but `‖1‖_∞ = ∞` while `‖P_k 1 P_k‖_∞ ≤ 1`. -/
theorem not_schattenGauge_top_id_le_liminf_hilbertBasisProj :
    ¬schattenGauge ∞ (ContinuousLinearMap.id 𝕜 E) ≤
      liminf (fun k ↦ schattenGauge ∞
        ((hilbertBasisProj b k).comp ((ContinuousLinearMap.id 𝕜 E).comp (hilbertBasisProj b k))))
        atTop :=
  not_schattenGauge_top_id_le_liminf (not_finiteDimensional_of_hilbertBasis b)
    (hilbertBasisSpan b)

end TauCeti
