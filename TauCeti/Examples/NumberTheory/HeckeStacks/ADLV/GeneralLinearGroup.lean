/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Tactic.NormNum
import TauCeti.NumberTheory.HeckeStacks.ADLV.GeneralLinearGroup

/-!
# Examples of affine Deligne–Lusztig sets for `GL_n`

These examples test the nonemptiness criterion for the affine Deligne–Lusztig sets `X_w(b)` of
`GL_n` over the fraction field `K(p, k)` of the Witt vectors of an algebraically closed field:

* for `GL₁`, the set of `b = p` and `w = 0` is empty: the only obstruction is the valuation of the
  determinant;
* for `GL₂` and `w = (1, 0)`, the set is nonempty exactly for the classes with Newton vectors
  `(1, 0)` and `(1/2, 1/2)`. The class with Newton vector `(2, -1)` has the same total, but its set
  is empty.
-/

open Matrix MonoidHom TauCeti TauCeti.ADLV
open scoped Isocrystal MatrixGroups

variable {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [IsAlgClosed k] [CharP k p] {u : K(p, k)ˣ}

-- For `GL₁`, `b = p` and `w = 0`, the totals `1` and `0` differ, and the set is empty.
example (hu : (u : K(p, k)) = p) :
    affineDeligneLusztigPoints (GeneralLinearGroup.map φ(p, k))
      (GeneralLinearGroup.map (algebraMap (WittVector p k) K(p, k))).range
        (GeneralLinearGroup.diagonal fun _ : Fin 1 ↦ u ^ (1 : ℤ))
          (GeneralLinearGroup.diagonal fun _ : Fin 1 ↦ u ^ (0 : ℤ)) = ∅ := by
  have hb : TauCeti.WittVector.newtonVectorEquiv p k 1
      (.mk _ (GeneralLinearGroup.diagonal fun _ : Fin 1 ↦ u ^ (1 : ℤ))) =
        ⟨fun _ ↦ ((1 : ℤ) : ℚ), isNewtonVector_intCast antitone_const⟩ := by
    rw [TauCeti.WittVector.newtonVectorEquiv_mk_eq_iff_mulVecSemilinear,
      GeneralLinearGroup.coe_diagonal_apply]
    simpa [hu] using LinearMap.hasNewtonSlopes_mulVecSemilinear_diagonal_zpow φ(p, k)
      (p : K(p, k)) fun _ : Fin 1 ↦ 1
  rw [← Set.not_nonempty_iff_eq_empty,
    affineDeligneLusztigPoints_nonempty_iff_wittVector hu (w := fun _ ↦ 0) antitone_const, hb,
    mem_admissibleNewtonVectors, dominates_iff_eq_fin_one]
  exact fun h ↦ by simpa using congrFun h.2 0

-- For `GL₂` and `w = (1, 0)`, exactly the ordinary and the basic class have a nonempty set.
example (hu : (u : K(p, k)) = p) (b : GL (Fin 2) K(p, k)) :
    (affineDeligneLusztigPoints (GeneralLinearGroup.map φ(p, k))
      (GeneralLinearGroup.map (algebraMap (WittVector p k) K(p, k))).range b
        (GeneralLinearGroup.diagonal fun i ↦ u ^ (![1, 0] : Fin 2 → ℤ) i)).Nonempty ↔
      (TauCeti.WittVector.newtonVectorEquiv p k 2 (.mk _ b) : Fin 2 → ℚ) = ![1, 0] ∨
        (TauCeti.WittVector.newtonVectorEquiv p k 2 (.mk _ b) : Fin 2 → ℚ) = ![1 / 2, 1 / 2] := by
  rw [affineDeligneLusztigPoints_nonempty_iff_wittVector hu (by simp [antitone_vecCons]),
    admissibleNewtonVectors_one_zero, Set.mem_insert_iff, Set.mem_singleton_iff]

-- The Newton vector `(2, -1)` has the total `1` as well, but its first slope is too large.
example (hu : (u : K(p, k)) = p) (b : GL (Fin 2) K(p, k))
    (hb : (TauCeti.WittVector.newtonVectorEquiv p k 2 (.mk _ b) : Fin 2 → ℚ) = ![2, -1]) :
    affineDeligneLusztigPoints (GeneralLinearGroup.map φ(p, k))
      (GeneralLinearGroup.map (algebraMap (WittVector p k) K(p, k))).range b
        (GeneralLinearGroup.diagonal fun i ↦ u ^ (![1, 0] : Fin 2 → ℤ) i) = ∅ := by
  rw [← Set.not_nonempty_iff_eq_empty,
    affineDeligneLusztigPoints_nonempty_iff_wittVector hu (by simp [antitone_vecCons]), hb,
    mem_admissibleNewtonVectors, dominates_iff_fin_two]
  norm_num
