/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Lebesgue.PieriCone.Basic
import Mathlib.Analysis.BoxIntegral.UnitPartition
import Mathlib.Analysis.Convex.Measure

/-!
# Lattice counts for Pieri regions

Intersect the step-image of the Pieri cone with a degree slab in the real exponent coordinates.
The count on the integer grid of mesh `1/n`, multiplied by the volume of a grid cell, converges
to the volume in those same coordinates. The Pieri share formula then gives a limit in terms of the
whole slab. This is the lattice-counting step used in the dimension estimate of
`New.FrobeniusCycle.exists_finrank_defectConditions_le_volume` in `lsernau/grh-lean`,
`grh/src/New/UpperBound/ElementaryDivisors/DefectCount.lean` at revision `72fead1`.
-/

public section

open Filter MeasureTheory Set
open scoped Pointwise Topology

namespace TauCeti

/-- Pieri's inequalities cut out a convex set. -/
theorem convex_pieriCone {k : ℕ} {T : Type*} [Add T] [One T] (v : T → Bool) (P : ℝ) :
    Convex ℝ (pieriCone (k := k) v P) := by
  intro x hx y hy a b ha hb _
  rw [mem_pieriCone] at hx hy ⊢
  intro j i i' hii'
  specialize hx j i i' hii'
  specialize hy j i i' hii'
  cases hv : v j <;> simp only [hv, Bool.false_eq_true, ↓reduceIte, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul] at hx hy ⊢ <;>
    nlinarith only [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]

/-- The blockwise degree slab is convex, with no sign constraint on its upper degrees. -/
theorem convex_degreeSlab {T : Type*} (k : ℕ) (D : T → ℝ) : Convex ℝ (degreeSlab k D) := by
  let degree (j : T) : (Fin k × T → ℝ) →ₗ[ℝ] ℝ := ∑ b : Fin k, LinearMap.proj (b, j)
  have h : degreeSlab k D = Ici 0 ∩ ⋂ j : T, degree j ⁻¹' Icc (D j - 1) (D j) := by
    ext β
    simp [mem_degreeSlab, degree]
  rw [h]
  exact (convex_Ici (𝕜 := ℝ) 0).inter (convex_iInter fun j ↦
    (convex_Icc (D j - 1) (D j)).linear_preimage (degree j))

/-- In the step coordinates, the grid density of the Pieri region in a slab converges to the
slab volume divided by the flag factor. The grid is the integer span of the coordinate basis
scaled by `1/n`, and the normalization divides by `n` to the ambient dimension. -/
theorem tendsto_card_pieri_slab {k N : ℕ} [NeZero N] (v : ZMod N → Bool) {P : ℝ}
    (hP : 1 < P) (D : ZMod N → ℝ) :
    let S := (pieriStepMap (k := k) v P 1 '' pieriCone v P) ∩ degreeSlab k D
    let L := (Submodule.span ℤ (range (Pi.basisFun ℝ (Fin k × ZMod N))) :
      Set (Fin k × ZMod N → ℝ))
    Tendsto (fun n : ℕ ↦ (Nat.card ↑(S ∩ (n : ℝ)⁻¹ • L) : ℝ) /
      n ^ Fintype.card (Fin k × ZMod N)) atTop
      (𝓝 (volume.real (degreeSlab k D) /
        ∏ l : Fin k, ((P ^ N) ^ (l.val + 1) - 1) / (P ^ N - 1))) := by
  intro S L
  let f := pieriStepMap (k := k) v P 1
  have hdet : LinearMap.det f ≠ 0 := det_pieriStepMap_ne_zero v
    (by rw [abs_of_pos (zero_lt_one.trans hP)]; exact hP.ne') 1
  have hu : IsUnit (LinearMap.det f) := isUnit_iff_ne_zero.mpr hdet
  let e := (f.equivOfIsUnitDet hu).toContinuousLinearEquiv
  have he : (e : (Fin k × ZMod N → ℝ) → (Fin k × ZMod N → ℝ)) = f := by
    funext x
    exact LinearMap.equivOfIsUnitDet_apply hu x
  have hclosed : IsClosed S := by
    exact ((he ▸ e.toHomeomorph.isClosedMap) _ (isClosed_pieriCone v P)).inter
      (isClosed_degreeSlab k D)
  have hconv : Convex ℝ S :=
    ((convex_pieriCone v P).linear_image f).inter (convex_degreeSlab k D)
  have hbound : Bornology.IsBounded S := (isBounded_degreeSlab k D).subset inter_subset_right
  have hcount := tendsto_card_div_pow_atTop_volume S hbound hclosed.measurableSet
    (hconv.addHaar_frontier volume)
  have hpre : f ⁻¹' (f '' pieriCone v P) = pieriCone v P :=
    ((he ▸ e.injective) : Function.Injective f).preimage_image _
  have hq : 1 < P ^ N := one_lt_pow₀ hP (NeZero.ne N)
  have hflag : 0 < ∏ l : Fin k, ((P ^ N) ^ (l.val + 1) - 1) / (P ^ N - 1) :=
    Finset.prod_pos fun l _ ↦ div_pos (sub_pos.mpr (one_lt_pow₀ hq (Nat.succ_ne_zero _)))
      (sub_pos.mpr hq)
  rw [← prod_mul_volume_real_inter_degreeSlab hP D hpre, mul_div_cancel_left₀ _ hflag.ne']
  exact hcount

end TauCeti
