/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.Span.Defs

/-!
# Iterates of a linear map on an eigenline

Let `f` be a linear map of a seminormed space over a normed field `𝕜`, and `v` an eigenvector of
`f` with eigenvalue `c`. On the line `𝕜 ∙ v` the iterate `fⁿ` multiplies norms by `‖c‖ ^ n`
(`TauCeti.norm_iterate_of_mem_span_singleton`). Compare
`TauCeti.norm_iterate_le_of_apply_eq_rotation` for a pair of vectors on which `f` acts by a
rotation.
-/

public section

namespace TauCeti

open Function

/-- On the line spanned by an eigenvector `v` of `f` with eigenvalue `c`, the iterate `fⁿ`
multiplies norms by `‖c‖ ^ n`. -/
theorem norm_iterate_of_mem_span_singleton {𝕜 E G : Type*} [NormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [FunLike G E E] [LinearMapClass G 𝕜 E E]
    (f : G) {c : 𝕜} {v : E} (hv : f v = c • v) (n : ℕ) {w : E} (hw : w ∈ 𝕜 ∙ v) :
    ‖(⇑f)^[n] w‖ = ‖c‖ ^ n * ‖w‖ := by
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hw
  have h : (⇑f)^[n] (a • v) = c ^ n • a • v := by
    induction n with
    | zero => simp
    | succ n ih => rw [iterate_succ_apply', ih, map_smul, map_smul, hv, smul_comm a c, pow_succ,
        mul_smul]
  rw [h, norm_smul, norm_pow]

end TauCeti
