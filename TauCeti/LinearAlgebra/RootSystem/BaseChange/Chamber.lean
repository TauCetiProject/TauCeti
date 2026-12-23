/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.BaseChange.Base
public import TauCeti.LinearAlgebra.RootSystem.Chamber
public import TauCeti.RingTheory.Flat.TorsionFree

/-!
# The dominant chamber under extension of scalars to `ℚ`

Extending the scalars of a root datum `P` over `ℤ` to `ℚ` keeps the simple roots of a base `b`
(`RootPairing.Base.support_baseChange`), and a coroot takes the value `a ⟨x, α^∨⟩` on a pure tensor
`a ⊗ x` (`RootPairing.baseChange_coroot'_tmul`). So for `a > 0` the weight `a ⊗ x` is dominant for
the extended base exactly when `x` is dominant for `b`.

## Main results

* `RootPairing.tmul_mem_dominantChamber_baseChange_iff`: for `a > 0`, the weight `a ⊗ x` is
  dominant for `b.baseChange ℚ` exactly when `x` is dominant for `b`.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4–6*, Ch. VI, §1.
-/

public section

open TensorProduct

namespace RootPairing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] (P : RootPairing ι ℤ M N)
  [Module.Free ℤ N] [Module.Finite ℤ N] (b : P.Base)

/-- **Dominance under extension of scalars to `ℚ`**: for `a > 0`, the weight `a ⊗ x` is dominant
for the extended base exactly when `x` is dominant for `b`. -/
theorem tmul_mem_dominantChamber_baseChange_iff {a : ℚ} (ha : 0 < a) (x : M) :
    a ⊗ₜ[ℤ] x ∈ dominantChamber (P.baseChange ℚ) (b.baseChange ℚ) ↔
      x ∈ dominantChamber P b := by
  simp only [mem_dominantChamber, Base.support_baseChange, baseChange_coroot'_tmul]
  refine forall₂_congr fun i _ ↦ ?_
  rw [algebraMap_int_eq, eq_intCast, mul_nonneg_iff_of_pos_left ha, Int.cast_nonneg_iff]

end RootPairing
