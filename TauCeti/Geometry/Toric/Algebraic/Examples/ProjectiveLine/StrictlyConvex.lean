/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Toric.Algebraic.Examples.ProjectiveLine.Basic
public import TauCeti.Geometry.Toric.Algebraic.FanRing.StrictlyConvex

/-!
# Strictly convex functions on the fan of the projective line

On the fan of `ℙ¹`, the function `max(0, m)` is strictly convex: it is `m` on the positive ray and
`0` on the negative ray, and each of these linear functions is strictly smaller than `max(0, m)` off
its ray. It is the support function of the ample line bundle `O(1)` in the convention in which
convex functions are maxima of their linear pieces, and the local model of a toric degeneration it
defines is the smoothing `xy = q` of the node. The function `min(0, m)` is linear on both rays, but
it is not convex: on the positive ray it is `0`, which exceeds `min(0, m)` on the negative ray.

## Main declarations

* `TauCeti.Toric.isStrictlyConvexOnFan_projectiveLineFan_max`: `max(0, m)` is strictly convex.
* `TauCeti.Toric.isStrictlyConvexAdditive_projectiveLineFan_max`: hence it is strictly convex in
  additive form on the lattice points of the fan.
* `TauCeti.Toric.not_isStrictlyConvexOnFan_projectiveLineFan_min`: `min(0, m)` is not strictly
  convex.

## References

* M. Gross, B. Siebert, *Mirror symmetry via logarithmic degeneration data I*, J. Differential
  Geom. **72** (2006), Definition 1.47.
-/

public section

namespace TauCeti.Toric

/-- The positive ray is a maximal cone of the fan of the projective line. -/
theorem maximal_affineRayCone_projectiveLineFan :
    Maximal (· ∈ projectiveLineFan.cones) affineRayCone := by
  refine ⟨affineRayCone_mem_projectiveLineFan, fun τ hτ hle ↦ ?_⟩
  rcases (mem_projectiveLineFan_cones τ).1 hτ with rfl | rfl | rfl
  · exact bot_le
  · exact le_rfl
  · have := hle ((mem_affineRayCone_iff 1).2 zero_le_one)
    norm_num at this

/-- The negative ray is a maximal cone of the fan of the projective line. -/
theorem maximal_negativeRayCone_projectiveLineFan :
    Maximal (· ∈ projectiveLineFan.cones) negativeRayCone := by
  refine ⟨negativeRayCone_mem_projectiveLineFan, fun τ hτ hle ↦ ?_⟩
  rcases (mem_projectiveLineFan_cones τ).1 hτ with rfl | rfl | rfl
  · exact bot_le
  · have := hle ((mem_negativeRayCone_iff (-1)).2 (by simp))
    norm_num at this
  · exact le_rfl

/-- The zero cone is not a maximal cone of the fan of the projective line. -/
theorem not_maximal_bot_projectiveLineFan : ¬Maximal (· ∈ projectiveLineFan.cones) ⊥ := by
  intro h
  have := h.2 affineRayCone_mem_projectiveLineFan bot_le ((mem_affineRayCone_iff 1).2 zero_le_one)
  simp at this

/-- On the fan of the projective line, `max(0, m)` is a strictly convex integral piecewise linear
function. -/
theorem isStrictlyConvexOnFan_projectiveLineFan_max :
    IsStrictlyConvexOnFan ((Int.castAddHom ℝ).compLeft (Fin 1)) projectiveLineFan.cones
      fun m ↦ max 0 (m 0) := by
  refine ⟨fun σ hσ ↦ ?_, fun σ hσ l hl m _ hmσ ↦ ?_⟩
  · rcases (mem_projectiveLineFan_cones σ).1 hσ with rfl | rfl | rfl
    · refine ⟨0, fun m hm ↦ ?_⟩
      have : (m 0 : ℝ) = 0 := by simpa using congrFun hm 0
      simp [Int.cast_eq_zero.1 this]
    · exact ⟨Pi.evalAddMonoidHom (fun _ ↦ ℤ) 0, fun m hm ↦ by simpa using hm⟩
    · exact ⟨0, fun m hm ↦ by simpa using hm⟩
  · rcases (mem_projectiveLineFan_cones σ).1 hσ.prop with rfl | rfl | rfl
    · exact (not_maximal_bot_projectiveLineFan hσ).elim
    · -- `l` is `m ↦ m 0`, which is negative off the positive ray.
      have h1 : l (Pi.single 0 1) = 1 := by simpa using (hl (Pi.single 0 1) (by simp)).symm
      have hm : m 0 < 0 := by simpa using hmσ
      have hlm : l m = m 0 := by
        rw [show m = (m 0) • Pi.single 0 1 by ext j; simp [Subsingleton.elim j 0], map_zsmul, h1,
          smul_eq_mul, mul_one]
        simp
      rw [hlm, max_eq_left hm.le]
      exact hm
    · -- `l` vanishes, and `max(0, m)` is positive off the negative ray.
      have h1 : l (Pi.single 0 (-1)) = 0 := by simpa using (hl (Pi.single 0 (-1)) (by simp)).symm
      have hm : 0 < m 0 := by simpa using hmσ
      have hlm : l m = 0 := by
        rw [show m = (-m 0) • Pi.single 0 (-1) by ext j; simp [Subsingleton.elim j 0], map_zsmul,
          h1, smul_zero]
      rw [hlm, max_eq_right hm.le]
      exact hm

/-- On the lattice points of the fan of the projective line, `max(0, m)` is strictly convex in
additive form. -/
theorem isStrictlyConvexAdditive_projectiveLineFan_max :
    IsStrictlyConvexAdditive
      (latticePointsFamily ((Int.castAddHom ℝ).compLeft (Fin 1)) projectiveLineFan.cones)
      fun m ↦ max 0 (m 0) := by
  refine isStrictlyConvexOnFan_projectiveLineFan_max.isStrictlyConvexAdditive
    projectiveLineFan.finite_cones ?_
  have h : (⋃ σ ∈ projectiveLineFan.cones, (σ : Set (Fin 1 → ℝ))) = Set.univ :=
    Set.eq_univ_of_forall fun x ↦ by
      obtain ⟨σ, hσ, hx⟩ := (Fan.isComplete_iff _).1 isComplete_projectiveLineFan x
      exact Set.mem_biUnion hσ hx
  rw [h]
  exact convex_univ

/-- On the fan of the projective line, `min(0, m)` is not strictly convex: the additive map `0`
agrees with it on the positive ray, but exceeds it at `-1`. -/
theorem not_isStrictlyConvexOnFan_projectiveLineFan_min :
    ¬IsStrictlyConvexOnFan ((Int.castAddHom ℝ).compLeft (Fin 1)) projectiveLineFan.cones
      fun m ↦ min 0 (m 0) := by
  intro h
  have := h.lt_apply maximal_affineRayCone_projectiveLineFan 0
    (fun m hm ↦ by simpa using hm) (m := -1) ⟨negativeRayCone,
      negativeRayCone_mem_projectiveLineFan, by simp⟩ (by simp)
  simp at this

end TauCeti.Toric
