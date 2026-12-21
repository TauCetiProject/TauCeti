/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.ProdL2
public import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Invariance

/-!
# Schatten classes of block operators

An operator on the Hilbert direct sum `E ⊕ F` is a `2 × 2` block matrix
`[[a, b], [c, d]]` (`WithLp.blockL2`) of operators between the summands. For `1 ≤ p ≤ ∞` it lies
in the Schatten class `S_p` exactly when its four blocks do
(`WithLp.blockL2_mem_finiteSubmodule_schattenOperatorGauge_iff`): each block is the compression
of the operator by an inclusion and a projection, and the operator is the sum of its blocks
composed with these, so both directions are the two-sided ideal property of `S_p`. In particular
a block sum `S ⊕ T` lies in `S_p` exactly when `S` and `T` do
(`ContinuousLinearMap.withLpProdMap_mem_finiteSubmodule_schattenOperatorGauge_iff`).

These are the membership statements used to compute the Schatten classes of commutators with a
doubled operator, such as the symmetry `[[F, √(1 - F²)], [√(1 - F²), -F]]` dilating a
self-adjoint contraction `F`.
-/

public section

open scoped ENNReal

namespace WithLp

variable {𝕜 E F : Type*} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

open TauCeti

/-- **Schatten classes of block operators.** A block operator `[[a, b], [c, d]]` on `E ⊕ F` lies
in `S_p` exactly when each of its four blocks does. -/
theorem blockL2_mem_finiteSubmodule_schattenOperatorGauge_iff {a : E →L[𝕜] E} {b : F →L[𝕜] E}
    {c : E →L[𝕜] F} {d : F →L[𝕜] F} :
    blockL2 a b c d ∈
        (schattenOperatorGauge p (WithLp 2 (E × F)) (WithLp 2 (E × F))).finiteSubmodule ↔
      a ∈ (schattenOperatorGauge p E E).finiteSubmodule ∧
        b ∈ (schattenOperatorGauge p F E).finiteSubmodule ∧
        c ∈ (schattenOperatorGauge p E F).finiteSubmodule ∧
        d ∈ (schattenOperatorGauge p F F).finiteSubmodule := by
  refine ⟨fun h ↦ ⟨?_, ?_, ?_, ?_⟩, fun ⟨ha, hb, hc, hd⟩ ↦ ?_⟩
  · simpa using comp_comp_mem_finiteSubmodule_schattenOperatorGauge p
      (WithLp.fstL 2 𝕜 E F) h (inlL2 𝕜 E F)
  · simpa using comp_comp_mem_finiteSubmodule_schattenOperatorGauge p
      (WithLp.fstL 2 𝕜 E F) h (inrL2 𝕜 E F)
  · simpa using comp_comp_mem_finiteSubmodule_schattenOperatorGauge p
      (WithLp.sndL 2 𝕜 E F) h (inlL2 𝕜 E F)
  · simpa using comp_comp_mem_finiteSubmodule_schattenOperatorGauge p
      (WithLp.sndL 2 𝕜 E F) h (inrL2 𝕜 E F)
  · have h : blockL2 a b c d =
        inlL2 𝕜 E F ∘L a ∘L WithLp.fstL 2 𝕜 E F + inlL2 𝕜 E F ∘L b ∘L WithLp.sndL 2 𝕜 E F +
          (inrL2 𝕜 E F ∘L c ∘L WithLp.fstL 2 𝕜 E F + inrL2 𝕜 E F ∘L d ∘L WithLp.sndL 2 𝕜 E F) :=
      ContinuousLinearMap.ext fun z ↦ WithLp.ofLp_injective 2 (Prod.ext (by simp) (by simp))
    rw [h]
    exact Submodule.add_mem _
      (Submodule.add_mem _
        (comp_comp_mem_finiteSubmodule_schattenOperatorGauge p _ ha _)
        (comp_comp_mem_finiteSubmodule_schattenOperatorGauge p _ hb _))
      (Submodule.add_mem _
        (comp_comp_mem_finiteSubmodule_schattenOperatorGauge p _ hc _)
        (comp_comp_mem_finiteSubmodule_schattenOperatorGauge p _ hd _))

end WithLp

namespace ContinuousLinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

open TauCeti

/-- **Schatten classes of block sums.** `S ⊕ T` lies in `S_p` exactly when `S` and `T` do. -/
theorem withLpProdMap_mem_finiteSubmodule_schattenOperatorGauge_iff {S : E →L[𝕜] E}
    {T : F →L[𝕜] F} :
    S.withLpProdMap 2 T ∈
        (schattenOperatorGauge p (WithLp 2 (E × F)) (WithLp 2 (E × F))).finiteSubmodule ↔
      S ∈ (schattenOperatorGauge p E E).finiteSubmodule ∧
        T ∈ (schattenOperatorGauge p F F).finiteSubmodule := by
  rw [← WithLp.blockL2_zero_zero, WithLp.blockL2_mem_finiteSubmodule_schattenOperatorGauge_iff]
  simp only [Submodule.zero_mem, true_and]

end ContinuousLinearMap
