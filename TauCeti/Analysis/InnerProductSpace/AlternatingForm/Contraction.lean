/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.AlternatingForm

/-!
# The part of a two-form along a unit vector

Let `t` be a unit vector of a finite-dimensional real inner product space `V`, with covector
`t♭ = ⟪t, ·⟫`. The part of a two-form `F` along `t` is `t♭ ∧ ι_t F`, where `ι_t F` is the interior
product. The one-form `ι_t F` vanishes on `t`, so wedging it with the unit covector `t♭` preserves
its norm. This file proves

`|t♭ ∧ ι_t F|² = |ι_t F|²`

(`TauCeti.alternatingFormInner_ofSubsingleton_innerSL_wedge_curryLeft_self`), which bounds the
pairing of the part of `F` along `t` with another two-form by the norm of `ι_t F`.
-/

public section

open Module exteriorPower
open scoped RealInnerProductSpace

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The norm of the part of a two-form along a unit vector.** For a unit vector `t` with covector
`t♭ = ⟪t, ·⟫` and a two-form `F`, `|t♭ ∧ ι_t F|² = |ι_t F|²`. -/
theorem alternatingFormInner_ofSubsingleton_innerSL_wedge_curryLeft_self {t : V} (ht : ‖t‖ = 1)
    (F : V [⋀^Fin 2]→L[ℝ] ℝ) :
    alternatingFormInner V 2
        ((ContinuousAlternatingMap.ofSubsingleton ℝ V ℝ (0 : Fin 1) (innerSL ℝ t)).wedge
          (F.curryLeft t))
        ((ContinuousAlternatingMap.ofSubsingleton ℝ V ℝ (0 : Fin 1) (innerSL ℝ t)).wedge
          (F.curryLeft t)) =
      alternatingFormInner V 1 (F.curryLeft t) (F.curryLeft t) := by
  obtain ⟨y, rfl⟩ := (alternatingFormEquiv V 2).surjective F
  -- The vector dual to `ι_t F` is orthogonal to `t`, so the Gram determinant is its square norm.
  have h := inner_twoVectorContraction_apply_self y t
  rw [← alternatingFormEquiv_ιMulti_twoVectorContraction, ← alternatingFormEquiv_ιMulti_pair,
    alternatingFormInner_alternatingFormEquiv, alternatingFormInner_alternatingFormEquiv,
    inner_ιMulti_ιMulti, inner_ιMulti_ιMulti]
  simp [Matrix.det_fin_two, ht, h]

end TauCeti
