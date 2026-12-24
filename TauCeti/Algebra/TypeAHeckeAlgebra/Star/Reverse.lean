/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.Star.Basic
public import TauCeti.Algebra.TypeAHeckeAlgebra.Reverse
public import TauCeti.Algebra.TypeAHeckeAlgebra.Seminormal.Reverse
import TauCeti.Algebra.TypeAHeckeAlgebra.Seminormal.BaseChange
import Mathlib.Analysis.RCLike.Basic

/-!
# Word reversal and the real-parameter Hecke involution

For trivial coefficient star, the finite type-A Hecke involution agrees with word reversal.
After extending real coefficients to an `RCLike` field, this identifies the involution on Young
idempotents and proves that central Young idempotents are self-adjoint.
-/

public section

namespace TauCeti.TypeAHeckeAlgebra

variable {R : Type*} [CommRing R] [StarRing R] {q : Rˣ} {n : ℕ}
variable [Fact (IsSelfAdjoint (q : R))]

/-- For trivial coefficient star, the involution is word reversal. -/
theorem star_eq_reverse [TrivialStar R] (x : TypeAHeckeAlgebra R q n) :
    star x = reverse q x := by
  classical
  rw [← (basisTw q (permCoxeterSystem n)).sum_repr x, star_sum, map_sum]
  simp only [star_smul, star_trivial, map_smul, coe_basisTw, star_Tw, reverse_Tw]

/-- The involution on an `RCLike` coefficient extension is the image of real word reversal. -/
theorem star_map_real_eq_map_reverse {𝕜 : Type*} [RCLike 𝕜] {r : ℝˣ} {q : 𝕜ˣ}
    [Fact (IsSelfAdjoint (q : 𝕜))] (h : algebraMap ℝ 𝕜 r = q)
    (x : TypeAHeckeAlgebra ℝ r n) :
    star (map n h x) = map n h (reverse r x) := by
  classical
  rw [← (basisTw r (permCoxeterSystem n)).sum_repr x, map_sum, star_sum, map_sum, map_sum]
  simp only [map_smul, coe_basisTw, map_Tw, reverse_Tw]
  apply Finset.sum_congr rfl
  intro w _
  rw [← IsScalarTower.algebraMap_smul 𝕜 ((basisTw r (permCoxeterSystem n)).repr x w),
    star_smul, star_Tw, RCLike.algebraMap_eq_ofReal, RCLike.star_def, RCLike.conj_ofReal]
  exact IsScalarTower.algebraMap_smul 𝕜 _ _

/-- The involution fixes central Young idempotents for a self-adjoint `RCLike` parameter. -/
@[simp]
theorem star_seminormalCentralIdempotent {𝕜 : Type*} [RCLike 𝕜] {q : 𝕜ˣ}
    [hq : Fact (IsSelfAdjoint (q : 𝕜))]
    (hn : ∀ d : ℕ, 0 < d → d ≤ n → additiveContent ((q : 𝕜) ^ 2) d ≠ 0)
    (Λ : n.Partition) :
    star (seminormalCentralIdempotent hn Λ) = seminormalCentralIdempotent hn Λ := by
  have hreal : (RCLike.re (q : 𝕜) : 𝕜) = q := RCLike.conj_eq_iff_re.mp hq.out
  have hne : RCLike.re (q : 𝕜) ≠ 0 := by
    intro hz
    have := hreal
    rw [hz, RCLike.ofReal_zero] at this
    exact q.ne_zero this.symm
  let r : ℝˣ := Units.mk0 _ hne
  have h : algebraMap ℝ 𝕜 r = q := hreal
  have hr : ∀ d : ℕ, 0 < d → d ≤ n → additiveContent ((r : ℝ) ^ 2) d ≠ 0 := by
    intro d hd hdn
    apply (map_ne_zero (algebraMap ℝ 𝕜)).mp
    simpa only [map_additiveContent, map_pow, h] using hn d hd hdn
  rw [← map_seminormalCentralIdempotent h hr hn, star_map_real_eq_map_reverse,
    reverse_seminormalCentralIdempotent]

end TauCeti.TypeAHeckeAlgebra
