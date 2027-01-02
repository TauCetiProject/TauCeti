/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.IsValuedIn

/-!
# Proportional roots

If two roots of a finite root pairing are proportional, `α = t • β`, then their coroots are
proportional in the other direction, `β^∨ = t • α^∨` (Mathlib's
`RootPairing.coroot_eq_smul_coroot_iff`), and so the two roots have the same reflection. In a
nonreduced root pairing this identifies the reflections at `α` and `2α`. The pairings of `α` with
the coroots are `t` times those of `β`. For crystallographic root pairings in characteristic zero
this restricts the integral multiples of a root that are roots.

## Main results

* `RootPairing.pairing_eq_mul_of_root_eq_smul`: if `α = t • β`, then `⟨α, γ^∨⟩ = t ⟨β, γ^∨⟩`.
* `RootPairing.dvd_two_of_root_eq_zsmul`: if `n • α` is a root of a crystallographic root pairing in
  characteristic zero, then `n ∣ 2`.
* `RootPairing.smul_root'_sub_smul_root'_ne_zero`: for roots `α` and `β` with `α` not a multiple of
  `β`, the linear form `x β - y α` is nonzero if `y` is a unit.
* `RootPairing.reflection_eq_of_root_eq_smul`: proportional roots have the same reflection.
-/

public section

namespace RootPairing

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] (P : RootPairing ι R M N)

/-- The pairing is homogeneous in the root: if `α = t • β`, then `⟨α, γ^∨⟩ = t ⟨β, γ^∨⟩` for every
coroot `γ^∨`. -/
theorem pairing_eq_mul_of_root_eq_smul {i j : ι} {t : R} (h : P.root i = t • P.root j) (k : ι) :
    P.pairing i k = t * P.pairing j k := by
  rw [← P.root_coroot_eq_pairing, h, map_smul, LinearMap.smul_apply, P.root_coroot_eq_pairing,
    smul_eq_mul]

/-- In a crystallographic root pairing in characteristic zero, an integral multiple `n • α` of a
root can be a root only if `n` divides `2`: for the coroot `β^∨` of `β = n • α`, the integer
`⟨α, β^∨⟩` satisfies `n ⟨α, β^∨⟩ = 2`. -/
theorem dvd_two_of_root_eq_zsmul [CharZero R] [P.IsCrystallographic] {i j : ι} {n : ℤ}
    (h : P.root j = n • P.root i) : n ∣ 2 := by
  refine ⟨P.pairingIn ℤ i j, (algebraMap ℤ R).injective_int ?_⟩
  have h' := P.pairing_eq_mul_of_root_eq_smul (h.trans (Int.cast_smul_eq_zsmul R n _).symm) j
  rw [map_mul, P.algebraMap_pairingIn]
  simpa using h'

/-- If the root `α` is not a multiple of the root `β`, then the linear form `x β - y α` on the
coweight space is nonzero for every `x` and every unit `y`. -/
theorem smul_root'_sub_smul_root'_ne_zero {i j : ι} (hij : P.root i ∉ Submodule.span R {P.root j})
    (x : R) {y : R} (hy : IsUnit y) : x • P.root' j - y • P.root' i ≠ 0 := fun h ↦ by
  have h' : x • P.root j = y • P.root i := P.toPerfPair.injective <| by
    simpa [← P.toPerfPair_comp_root, sub_eq_zero] using h
  exact hij ((Submodule.smul_mem_iff_of_isUnit _ hy).mp
    (h' ▸ Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))

/-- Proportional roots have the same reflection: if `α = t • β`, then the coroot of `β` is
`t` times that of `α`, and `s_α = s_β`. -/
theorem reflection_eq_of_root_eq_smul [Finite ι] [HasUniqueDiv M] [HasUniqueDiv N] {i j : ι}
    {t : R} (h : P.root i = t • P.root j) : P.reflection i = P.reflection j := by
  have hc : P.coroot j = t • P.coroot i := coroot_eq_smul_coroot_iff.mpr h
  ext x
  simp [reflection_apply, coroot', h, hc, smul_smul, mul_comm]

end RootPairing
