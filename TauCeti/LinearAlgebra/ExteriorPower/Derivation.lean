/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.Data.Fin.Tuple.Basic
import TauCeti.Data.Fin.Tuple.Basic

/-!
# The Leibniz rule for exterior products of derivations

Contracting adjacent entries of a tuple by multiplying them and then applying a derivation
gives a sum of two exterior products. Each term omits one of the two entries and moves it
outside the wedge as a scalar.
-/

public section

open Function

namespace Derivation

variable {R A M : Type*} [CommSemiring R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module R M] [Module A M]

/-- Applying a derivation after contracting two adjacent tuple entries by multiplication
gives the sum of the two elementary wedges from the Leibniz rule. -/
theorem ιMulti_comp_contractNth (D : Derivation R A M) (n : ℕ) (j : Fin n) (v : Fin (n + 1) → A) :
    exteriorPower.ιMulti A n (D ∘ Fin.contractNth j.castSucc (· * ·) v) =
      v j.castSucc • exteriorPower.ιMulti A n (D ∘ j.castSucc.removeNth v) +
        v j.succ • exteriorPower.ιMulti A n (D ∘ j.succ.removeNth v) := by
  cases n with
  | zero => exact Fin.elim0 j
  | succ n =>
    classical
    let w := (exteriorPower.ιMulti A (n + 1) :
      (M) [⋀^Fin (n + 1)]→ₗ[A] ⋀[A]^(n + 1) (M))
      |>.toMultilinearMap
    -- Use the multilinear presentation of the same exterior product to distribute one slot.
    change w (D ∘ Fin.contractNth j.castSucc (· * ·) v) =
      v j.castSucc • w (D ∘ j.castSucc.removeNth v) + v j.succ • w (D ∘ j.succ.removeNth v)
    rw [Fin.contractNth_castSucc_eq_update_removeNth_succ, Function.comp_update, D.leibniz,
      w.map_update_add, w.map_update_smul, w.map_update_smul]
    have hleft : update (D ∘ j.succ.removeNth v) j (D (v j.succ)) =
        D ∘ j.castSucc.removeNth v := by
      rw [← Function.comp_update, Fin.update_removeNth_succ_eq_removeNth_castSucc]
    have hright : update (D ∘ j.succ.removeNth v) j (D (v j.castSucc)) =
        D ∘ j.succ.removeNth v := by
      rw [update_eq_self_iff]
      simp only [Function.comp_apply, Fin.removeNth_apply, Fin.succAbove_succ_self]
    rw [hleft, hright]
    simp only [RingHom.id_apply]

end Derivation
