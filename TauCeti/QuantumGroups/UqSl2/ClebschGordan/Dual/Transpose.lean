/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.UqSl2.ClebschGordan.Dual.Channels

/-!
# Transposes of Clebsch–Gordan channels

Under the reversed tensor-dual comparison, the transpose of a normalized
Clebsch–Gordan inclusion is the matching reversed channel projection, followed by
the channel pairing map. Conversely, the transpose of the projection, composed
with that pairing map, is the reversed inclusion. The pairing map retains the
nonzero normalization scalar of the original inclusions.

These identities express compatibility with contragredient evaluation for every
channel, without choosing new inclusions or identifying differently indexed ladder
modules by casts.

## References

* C. Kassel, *Quantum Groups*, Graduate Texts in Mathematics 155, Chapters VII
  and XIV, for Clebsch–Gordan maps and contragredient duality.
-/

public noncomputable section

namespace TauCeti.UqSl2

open BialgebraModule LadderModule

variable {q : ℂ} [Fact (q ≠ 0)] {m n : ℕ} {ε δ : ℤˣ}

/-- Transposing a channel inclusion extracts the matching reversed channel.
The channel map includes the normalization of the rigid pairing. -/
theorem dualTranspose_clebschGordanInclusion_comp_ladderTensorDualEquiv
    (hq : IsGenericQuantumParameter q)
    (i : Fin (min n m + 1)) (j : Fin (min m n + 1))
    (hij : (i : ℕ) = (j : ℕ)) :
    (dualTranspose ℂ (UqSl2 q) (clebschGordanInclusion hq j)).comp
        (ladderTensorDualEquiv (ε := ε) (δ := δ) hq).toLinearMap =
      (hopfDualEquiv hq).toLinearMap.comp
        ((clebschGordanDualChannel hq i j).comp (clebschGordanProjection hq i)) := by
  apply LinearMap.ext
  intro x
  conv_lhs => rw [← sum_clebschGordanInclusion_projection hq x]
  simp only [LinearMap.comp_apply, map_sum]
  rw [Finset.sum_eq_single i]
  · apply (dualEquiv ℂ (UqSl2 q) _).injective
    ext y
    simp only [LinearEquiv.coe_toLinearMap, dualEquiv_dualTranspose_apply, dualEquiv_hopfDualEquiv,
      dualEquiv_ladderTensorDualEquiv_inclusion]
  · intro k _ hki
    have hkj : (k : ℕ) ≠ (j : ℕ) := fun h => hki (Fin.ext (h.trans hij.symm))
    have hz := clebschGordanDualChannel_eq_zero (ε := ε) (δ := δ) hq hkj
    apply (dualEquiv ℂ (UqSl2 q) _).injective
    ext y
    simp [dualEquiv_dualTranspose_apply, dualEquiv_ladderTensorDualEquiv_inclusion, hz]
  · simp

/-- The transpose of a channel projection is the reversed inclusion after
identifying the ladder dual by its nondegenerate channel pairing. -/
theorem dualTranspose_clebschGordanProjection_comp_hopfDualEquiv
    (hq : IsGenericQuantumParameter q)
    (i : Fin (min n m + 1)) (j : Fin (min m n + 1))
    (hij : (i : ℕ) = (j : ℕ)) :
    (dualTranspose ℂ (UqSl2 q) (clebschGordanProjection hq j)).comp
        ((hopfDualEquiv hq).toLinearMap.comp
          (clebschGordanDualChannel (ε := ε) (δ := δ) hq i j)) =
      (ladderTensorDualEquiv hq).toLinearMap.comp (clebschGordanInclusion hq i) := by
  apply LinearMap.ext
  intro x
  apply (dualEquiv ℂ (UqSl2 q) _).injective
  ext y
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    dualEquiv_dualTranspose_apply, dualEquiv_hopfDualEquiv]
  exact (dualEquiv_ladderTensorDualEquiv_inclusion_eq_projection hq i j hij x y).symm

/-- The channel spectral idempotents are exchanged by contragredient transpose
and reversal of the two tensor factors. -/
theorem dualTranspose_clebschGordanInclusion_comp_projection
    (hq : IsGenericQuantumParameter q)
    (i : Fin (min n m + 1)) (j : Fin (min m n + 1))
    (hij : (i : ℕ) = (j : ℕ)) :
    (dualTranspose ℂ (UqSl2 q)
        ((clebschGordanInclusion hq j).comp (clebschGordanProjection hq j))).comp
        (ladderTensorDualEquiv (ε := ε) (δ := δ) hq).toLinearMap =
      (ladderTensorDualEquiv hq).toLinearMap.comp
        ((clebschGordanInclusion hq i).comp (clebschGordanProjection hq i)) := by
  rw [dualTranspose_comp, LinearMap.comp_assoc,
    dualTranspose_clebschGordanInclusion_comp_ladderTensorDualEquiv hq i j hij]
  have h := congrArg (fun f => f.comp (clebschGordanProjection hq i))
    (dualTranspose_clebschGordanProjection_comp_hopfDualEquiv (ε := ε) (δ := δ) hq i j hij)
  simpa only [LinearMap.comp_assoc] using h

end TauCeti.UqSl2
