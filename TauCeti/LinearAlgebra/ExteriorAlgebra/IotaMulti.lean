/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.ExteriorAlgebra.OfAlternating
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# Wedge products of families of vectors

For a family `v : Fin (n + 1) → M`, the wedge product `ιMulti R n (v ∘ p.succAbove)` omits the
factor `v p`. Multiplying it on the left by `ι R (v p)` restores the full wedge product up to the
sign `(-1)^p` of moving `v p` back to position `p`
(`ExteriorAlgebra.ι_mul_ιMulti_comp_succAbove`). Multiplying by any other factor `ι R (v i)`
gives `0`, since `v i` then occurs twice (`ExteriorAlgebra.ι_mul_ιMulti_comp_succAbove_of_ne`).

These are the identities behind the expansion of a top-degree form `d(∑_p (-1)^p f_p v̂_p)`, as
in the coordinate expression of the exterior derivative of an `(n - 1)`-form.

The wedge product of a basis `b` indexed by `Fin n` is a volume element: the coefficient `c` of
`c • ιMulti R n b` is determined by the product (`Module.Basis.smul_ιMulti_injective`).
-/

public section

namespace ExteriorAlgebra

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Wedging the omitted factor `v p` back in front of `v ∘ p.succAbove` gives `(-1)^p` times the
full wedge product of `v`. -/
theorem ι_mul_ιMulti_comp_succAbove {n : ℕ} (v : Fin (n + 1) → M) (p : Fin (n + 1)) :
    ι R (v p) * ιMulti R n (v ∘ p.succAbove) = (-1 : R) ^ (p : ℕ) • ιMulti R (n + 1) v := by
  have hv : v ∘ p.succAbove = p.removeNth v := funext fun i ↦ (Fin.removeNth_apply p v i).symm
  -- `Matrix.vecCons` is defined as `Fin.cons`.
  have hcons : (Fin.cons (v p) (p.removeNth v) : Fin (n + 1) → M) =
      Matrix.vecCons (v p) (p.removeNth v) := rfl
  rw [hv, ι_mul_ιMulti, hcons, ← AlternatingMap.neg_one_pow_smul_map_insertNth,
    Fin.insertNth_self_removeNth]
  simp [← Int.cast_smul_eq_zsmul R]

/-- Wedging any factor `v i` other than the omitted one in front of `v ∘ p.succAbove` gives `0`,
since `v i` already occurs among the remaining factors. -/
theorem ι_mul_ιMulti_comp_succAbove_of_ne {n : ℕ} (v : Fin (n + 1) → M) {i p : Fin (n + 1)}
    (h : i ≠ p) : ι R (v i) * ιMulti R n (v ∘ p.succAbove) = 0 := by
  obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq h
  rw [ι_mul_ιMulti]
  exact ιMulti_eq_zero_of_not_inj fun hinj ↦ Fin.succ_ne_zero k (hinj (by simp)).symm

/-- The wedge product of a basis is a volume element whose multiples have a unique coefficient:
`c • ιMulti R n b = d • ιMulti R n b` only if `c = d`. -/
theorem _root_.Module.Basis.smul_ιMulti_injective {n : ℕ} (b : Module.Basis (Fin n) R M) :
    Function.Injective fun c : R ↦ c • ιMulti R n b := fun c d h ↦ by
  simpa only [map_smul, liftAlternating_apply_ιMulti, Pi.single_eq_same, b.det_self,
    smul_eq_mul, mul_one] using
    congrArg (liftAlternating (Pi.single n b.det : ∀ i, M [⋀^Fin i]→ₗ[R] R)) h

end ExteriorAlgebra
