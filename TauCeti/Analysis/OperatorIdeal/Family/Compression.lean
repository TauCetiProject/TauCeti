/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Projection.ExtendByZero
public import TauCeti.Analysis.OperatorIdeal.Family

/-!
# Operator-ideal gauges under compression and extension by zero

Let `Φ` be an operator-ideal family. Compressing a bounded operator `T : E →L[𝕜] F` to complete
subspaces `V` of `E` and `W` of `F`, that is, passing to
`W.orthogonalProjectionOnto ∘L T ∘L V.subtypeL`, does not increase its gauge, since both outer
factors are contractions. Extending an operator `S` on a complete subspace `U` by zero on `Uᗮ`
preserves its gauge, because compressing the extension back to `U` returns `S`.

## Main results

* `TauCeti.OperatorIdealFamily.gauge_orthogonalProjectionOnto_comp_comp_subtypeL_le`:
  `Φ(W.orthogonalProjectionOnto ∘L T ∘L V.subtypeL) ≤ Φ(T)`.
* `TauCeti.OperatorIdealFamily.gauge_extendByZero`: `Φ(U.extendByZero S) = Φ(S)`.
-/

public section

universe u v w

namespace TauCeti

namespace OperatorIdealFamily

variable {𝕜 : Type u} [RCLike 𝕜]

section Compression

variable {E : Type v} {F : Type w}
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- Compressing a bounded operator `T : E →L[𝕜] F` to complete subspaces `V` of `E` and `W` of
`F`, that is, passing to `W.orthogonalProjectionOnto ∘L T ∘L V.subtypeL`, does not increase an
operator-ideal gauge. -/
theorem gauge_orthogonalProjectionOnto_comp_comp_subtypeL_le
    (Φ : OperatorIdealFamily.{u, v, w} 𝕜) (W : Submodule 𝕜 F) [CompleteSpace W]
    (V : Submodule 𝕜 E) [CompleteSpace V] (T : E →L[𝕜] F) :
    Φ.gauge (W.orthogonalProjectionOnto ∘L T ∘L V.subtypeL) ≤ Φ.gauge T :=
  (Φ.gauge_comp_left_le_self W.orthogonalProjectionOnto_norm_le _).trans
    (Φ.gauge_comp_right_le_self _ (Submodule.norm_subtypeL_le V))

end Compression

variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Extending an operator on a complete subspace `U` by zero on `Uᗮ` does not change its
operator-ideal gauge: `Φ(U.extendByZero S) = Φ(S)`. -/
@[simp]
theorem gauge_extendByZero (Φ : OperatorIdealFamily.{u, v, v} 𝕜) (U : Submodule 𝕜 H)
    [CompleteSpace U] (S : U →L[𝕜] U) : Φ.gauge (U.extendByZero S) = Φ.gauge S := by
  refine le_antisymm ?_ ?_
  · rw [Submodule.extendByZero_def]
    exact (Φ.gauge_comp_left_le_self (Submodule.norm_subtypeL_le U) _).trans
      (Φ.gauge_comp_right_le_self S U.orthogonalProjectionOnto_norm_le)
  · simpa using Φ.gauge_orthogonalProjectionOnto_comp_comp_subtypeL_le U U (U.extendByZero S)

end OperatorIdealFamily

end TauCeti
