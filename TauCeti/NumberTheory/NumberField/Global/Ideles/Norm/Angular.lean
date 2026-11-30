/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.CM

/-!
# Angular coordinates of the CM quotient by conjugation

At a complex place, the map from ideles to the norm-one torus given by division by
conjugation doubles the angle of the idele coordinate and discards its modulus.
-/

public section

open NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion
  NumberField.IsCMField TauCeti.GlobalNumberFields
open scoped AdeleGaloisAction

namespace NumberField.InfinitePlace

variable {E : Type} [Field E] [NumberField E] [IsCMField E]

/-- At a complex place, division by conjugation squares the unit-modulus part of the idele
coordinate. The complex coordinate is oriented by the place's chosen embedding. -/
theorem extensionEmbedding_ideleInfiniteCoord_ideleDivConj (w : InfinitePlace E)
    (y : IdeleGroup (𝓞 E) E) :
    extensionEmbedding w (w.ideleInfiniteCoord (ideleDivConj y).val : w.Completion) =
      (extensionEmbedding w (w.ideleInfiniteCoord y : w.Completion) /
        ‖extensionEmbedding w (w.ideleInfiniteCoord y : w.Completion)‖) ^ 2 := by
  have hc : extensionEmbedding w (w.ideleInfiniteCoord (complexConj E • y) : w.Completion) =
      (starRingEnd ℂ) (extensionEmbedding w (w.ideleInfiniteCoord y : w.Completion)) := by
    simp only [coe_ideleInfiniteCoord, coe_idele_smul, adeleGaloisAction_fst]
    rw [infiniteAdeleGaloisAction_apply, ← infiniteAdeleConj_def, infiniteAdeleConj_apply]
    exact InfiniteAdeleRing.extensionEmbedding_star_apply _ w
  rw [coe_ideleDivConj_apply, map_div, Units.val_div_eq_div_val,
    map_div₀, hc]
  set z := extensionEmbedding w (w.ideleInfiniteCoord y : w.Completion)
  have hz : z ≠ 0 := (map_ne_zero (extensionEmbedding w)).2 (Units.ne_zero _)
  rw [div_pow, ← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
    pow_two, mul_div_mul_left _ _ hz]

end NumberField.InfinitePlace
