/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.CanonicalTrace
public import TauCeti.Algebra.TypeAHeckeAlgebra.StrandIncl

/-!
# The canonical trace along the finite Hecke tower

The canonical traces restrict to one another and vanish on a last crossing multiplied
by an element of the preceding algebra. These are the tower identities at parameter zero.
-/

public section

namespace TauCeti.TypeAHeckeAlgebra

open Equiv.Perm

variable {R : Type*} [CommRing R] {q : Rˣ} {n : ℕ}

/-- The canonical symmetrizing traces agree along the tower. -/
@[simp↓]
theorem canonicalTrace_strandIncl (x : TypeAHeckeAlgebra R q n) :
    canonicalTrace (permCoxeterSystem (n + 1)) (strandIncl R q n x) =
      canonicalTrace (permCoxeterSystem n) x := by
  have h : (canonicalTrace (permCoxeterSystem (n + 1))).comp (strandIncl R q n).toLinearMap =
      canonicalTrace (permCoxeterSystem n) := by
    apply (basisTw q (permCoxeterSystem n)).ext
    intro w
    have hw : finSumPerm w (1 : Equiv.Perm (Fin 1)) = 1 ↔ w = 1 := by
      rw [← (permCoxeterSystem (n + 1)).length_eq_zero_iff,
        permCoxeterSystem_length_finSumPerm]
      simp
    simp [coe_basisTw, hw]
  exact DFunLike.congr_fun h x

/-- The last crossing pairs to zero with the entire preceding algebra. -/
@[simp↓]
theorem canonicalTrace_strandIncl_mul_T_last (x : TypeAHeckeAlgebra R q (n + 1)) :
    canonicalTrace (permCoxeterSystem (n + 2))
      (strandIncl R q (n + 1) x * T q (Fin.last n)) = 0 := by
  have h : ((canonicalTrace (permCoxeterSystem (n + 2))).comp
      (LinearMap.mulRight R (T q (Fin.last n)))).comp
        (strandIncl R q (n + 1)).toLinearMap = 0 := by
    apply (basisTw q (permCoxeterSystem (n + 1))).ext
    intro w
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulRight_apply,
      coe_basisTw, strandIncl_Tw, LinearMap.zero_apply]
    rw [← Tw_simple (permCoxeterSystem (n + 2)), canonicalTrace_Tw_mul_Tw]
    apply ite_eq_right
    intro he
    have hl := DFunLike.congr_fun he (Fin.last n).castSucc
    rw [Equiv.Perm.mul_apply, permCoxeterSystem_simple,
      BraidGroup.transposition_eq_swap_castSucc_succ, Fin.succ_last, Equiv.swap_apply_left,
      Equiv.Perm.one_apply] at hl
    have hf := finSumPerm_apply_natAdd w (1 : Equiv.Perm (Fin 1)) (Fin.last 0)
    rw [Equiv.Perm.one_apply, Fin.natAdd_last] at hf
    exact Fin.castSucc_ne_last _ (hl.symm.trans hf)
  exact DFunLike.congr_fun h x

end TauCeti.TypeAHeckeAlgebra
