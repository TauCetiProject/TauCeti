/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
public import Mathlib.LinearAlgebra.Basis.Defs
import TauCeti.LinearAlgebra.Alternating.Basic
public import TauCeti.LinearAlgebra.Alternating.Derivation

/-!
# Replacing one basis vector by an arbitrary vector

Let `f` be an alternating map of `n + 1` arguments and `b` a basis indexed by `Fin (n + 1)`.
Evaluating `f` on a vector `w` followed by the basis with its `i`-th vector removed gives
`(-1) ^ i` times the `i`-th coordinate of `w`, times `f b`. This is the coordinate formula for
the contraction of a top-degree form with a vector, the alternating-map form of Cramer's rule.

In any degree, `AlternatingMap.alternatizeUncurryFin_curryLeft_comp` identifies the alternation
of contractions `v ↦ ι_{A v} ω` with the derivation `A.alternatingDerivation ω`. This identity
holds over any commutative ring.

Removing two arguments of an alternating map in all possible ways, with signs, and evaluating a
symmetric bilinear map at them gives zero
(`AlternatingMap.sum_neg_one_pow_smul_sum_removeNth_eq_zero_of_symmetric`). This is the evaluated
form, with signs in the ring, of
`AlternatingMap.alternatizeUncurryFin_alternatizeUncurryFinLM_comp_of_symmetric`.
-/

public section

namespace AlternatingMap

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [AddCommGroup N] [Module R M]
  [Module R N] {n : ℕ}

/-- Evaluating an alternating map on `w` followed by the basis `b` with its `i`-th vector removed
gives `(-1) ^ i` times the `i`-th coordinate of `w` times the value on `b`. -/
theorem map_vecCons_removeNth_basis (f : M [⋀^Fin (n + 1)]→ₗ[R] N)
    (b : Module.Basis (Fin (n + 1)) R M) (w : M) (i : Fin (n + 1)) :
    f (Matrix.vecCons w (i.removeNth b)) = ((-1) ^ (i : ℕ) * b.repr w i) • f b := by
  classical
  -- Move `w` into the `i`-th slot, then expand it in the basis: only its `i`-th coordinate
  -- survives, since every other basis vector already occurs among the remaining arguments.
  rw [← f.neg_one_pow_smul_map_insertNth, Fin.insertNth_removeNth]
  conv_lhs => rw [← b.sum_repr w]
  rw [f.map_update_sum_smul b (Finset.mem_univ i)]
  simp [mul_smul, ← Int.cast_smul_eq_zsmul R]

/-- Alternating the contractions `v ↦ ι_{A v} ω` is the derivation of `A` on `ω`,
over any commutative ring. -/
theorem alternatizeUncurryFin_curryLeft_comp (ω : M [⋀^Fin (n + 1)]→ₗ[R] N) (A : M →ₗ[R] M) :
    alternatizeUncurryFin (ω.curryLeft.comp A) = A.alternatingDerivation ω := by
  ext v
  rw [alternatizeUncurryFin_apply, LinearMap.alternatingDerivation_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LinearMap.comp_apply, curryLeft_apply_apply, ← Fin.insertNth_removeNth,
    map_insertNth]

/-- Let `f` be a symmetric bilinear map with values in alternating maps. Removing two entries of `v`
in all possible ways, with signs, and evaluating `f` at the removed entries and then at the
remaining ones gives zero, since the two orders of removal cancel. -/
theorem sum_neg_one_pow_smul_sum_removeNth_eq_zero_of_symmetric
    {f : M →ₗ[R] M →ₗ[R] M [⋀^Fin n]→ₗ[R] N} (hf : ∀ x y, f x y = f y x) (v : Fin (n + 2) → M) :
    ∑ i : Fin (n + 2), (-1 : R) ^ (i : ℕ) • ∑ j : Fin (n + 1), (-1 : R) ^ (j : ℕ) •
      f (v i) (i.removeNth v j) (j.removeNth (i.removeNth v)) = 0 := by
  simpa [alternatizeUncurryFin_apply, ← Int.cast_smul_eq_zsmul R] using
    congr($(alternatizeUncurryFin_alternatizeUncurryFinLM_comp_of_symmetric hf) v)

end AlternatingMap
