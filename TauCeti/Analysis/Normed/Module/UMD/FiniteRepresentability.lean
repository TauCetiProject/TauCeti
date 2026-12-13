/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.UMD.Basic
public import TauCeti.Probability.Martingale.PaleyWalsh.FiniteRepresentability

/-!
# Optimal UMD bounds and finite representability

Every admissible finite Paley–Walsh phase bound passes to a finitely representable space
without changing the constant. Consequently finite representability decreases the optimal
constant `TauCeti.UMD.beta`. This is the local stability principle used when testing UMD
against finite-dimensional subspaces.

A dense linear isometric embedding preserves the optimal constant, even when its source is
incomplete. In particular a normed space and its completion have the same admissible bounds
and the same optimal constant. The finite representability result allows arbitrary normed
fields and every extended exponent; the dense-subspace results require a complete,
nontrivially normed scalar field.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  §4.3, pp. 307–309.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace TauCeti

variable {𝕜 E F : Type*} [NormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Every admissible cube bound passes to a finitely representable space with exactly the
same constant, for all extended exponents and deterministic scalar phases. -/
theorem UMD.CubeBound.finitelyRepresentable {p : ℝ≥0∞} {C : ℝ≥0}
    (hF : UMD.CubeBound 𝕜 F p C) (h : FinitelyRepresentable 𝕜 E F) :
    UMD.CubeBound 𝕜 E p C := by
  apply UMD.cubeBound_iff.mpr
  intro n v c hc
  have htest := h.paleyWalshProcess_transform_bound n
    (r := finiteWordBits n) (μ := uniformOn Set.univ) .of_discrete c p C
    (fun w ↦ ?_) v
  · simpa only [paleyWalshProcess_eq_comp_bitPrefix, Int.toNat_natCast,
      Function.comp_def, bitPrefix_finiteWordBits] using htest
  · simpa only [paleyWalshProcess_eq_comp_bitPrefix, Int.toNat_natCast,
      Function.comp_def, bitPrefix_finiteWordBits] using UMD.cubeBound_iff.mp hF n w c hc

/-- Finite representability can only decrease the optimal UMD cube constant. -/
theorem FinitelyRepresentable.beta_le (h : FinitelyRepresentable 𝕜 E F) (p : ℝ≥0∞) :
    UMD.beta 𝕜 E p ≤ UMD.beta 𝕜 F p :=
  UMD.le_beta_iff.mpr fun _ hF ↦ (hF.finitelyRepresentable h).beta_le

end TauCeti

namespace LinearIsometry

open TauCeti UMD

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- A dense isometric subspace has exactly the same admissible cube bounds as the ambient
space. Neither space needs to be complete. -/
theorem cubeBound_iff_of_denseRange (T : E →ₗᵢ[𝕜] F) (hT : DenseRange T)
    {p : ℝ≥0∞} {C : ℝ≥0} : CubeBound 𝕜 E p C ↔ CubeBound 𝕜 F p C :=
  ⟨fun h ↦ h.finitelyRepresentable (T.finitelyRepresentable_of_denseRange hT),
    fun h ↦ h.of_linearIsometry T⟩

/-- The optimal UMD cube constant is unchanged on passing to a dense isometric subspace. -/
theorem beta_eq_of_denseRange (T : E →ₗᵢ[𝕜] F) (hT : DenseRange T) (p : ℝ≥0∞) :
    beta 𝕜 E p = beta 𝕜 F p :=
  le_antisymm (T.beta_le p) ((T.finitelyRepresentable_of_denseRange hT).beta_le p)

end LinearIsometry

namespace TauCeti.UMD

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Completing a normed space preserves every admissible cube bound. -/
@[simp]
theorem cubeBound_completion_iff {p : ℝ≥0∞} {C : ℝ≥0} :
    CubeBound 𝕜 (UniformSpace.Completion E) p C ↔ CubeBound 𝕜 E p C :=
  ⟨fun h ↦ h.of_linearIsometry UniformSpace.Completion.toComplₗᵢ,
    fun h ↦ h.finitelyRepresentable (finitelyRepresentable_completion 𝕜 E)⟩

/-- Completing a normed space preserves its optimal UMD cube constant. -/
@[simp]
theorem beta_completion (p : ℝ≥0∞) : beta 𝕜 (UniformSpace.Completion E) p = beta 𝕜 E p :=
  le_antisymm ((finitelyRepresentable_completion 𝕜 E).beta_le p)
    (UniformSpace.Completion.toComplₗᵢ.beta_le p)

end TauCeti.UMD
