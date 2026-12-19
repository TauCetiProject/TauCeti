/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.UqSl2.ClebschGordan.Dual.Basic
public import TauCeti.Algebra.HopfAlgebra.Module.TensorDual

/-!
# Rigid pairings of Clebsch–Gordan channels

The right dual of a tensor product reverses its factors. Identifying each signed ladder
with its contragredient gives a nondegenerate pairing between `L_n^δ ⊗ L_m^ε` and
`L_m^ε ⊗ L_n^δ`. This file compares that actual rigid pairing with the normalized
Clebsch–Gordan inclusions. Distinct channels are orthogonal. On matching channels the
pairing is a nonzero scalar times the normalized contragredient pairing of the ladder.
The scalar is extracted by Schur's lemma; no new choice of duality or channel normalization
is made. This comparison allows channel projections to be recovered by contraction.

## References

* C. Kassel, *Quantum Groups*, Graduate Texts in Mathematics 155, Chapters VII and XIV,
  for Clebsch–Gordan decompositions and contragredient duality.
-/

public noncomputable section

namespace TauCeti.UqSl2

open BialgebraModule LadderModule

variable {q : ℂ} [Fact (q ≠ 0)] {m n : ℕ} {ε δ : ℤˣ}

/-- The self-dualities of the two ladders followed by the canonical reversed tensor-dual
comparison. Its target is the chosen right dual of the tensor product. -/
def ladderTensorDualEquiv (hq : IsGenericQuantumParameter q) :
    Tensor ℂ (UqSl2 q) (LadderModule q n δ) (LadderModule q m ε) ≃ₗ[UqSl2 q]
      Dual ℂ (UqSl2 q)
        (Tensor ℂ (UqSl2 q) (LadderModule q m ε) (LadderModule q n δ)) :=
  (tensorCongr ℂ (UqSl2 q) (hopfDualEquiv hq) (hopfDualEquiv hq)).trans
    (tensorDualEquiv ℂ (UqSl2 q) _ _)

/-- On pure tensors the rigid pairing is the product of the two ladder pairings. -/
@[simp]
theorem dualEquiv_ladderTensorDualEquiv_tmul (hq : IsGenericQuantumParameter q)
    (y : LadderModule q n δ) (x : LadderModule q m ε)
    (v : LadderModule q m ε) (w : LadderModule q n δ) :
    dualEquiv ℂ (UqSl2 q) _ (ladderTensorDualEquiv hq (tmul ℂ (UqSl2 q) y x))
      (tmul ℂ (UqSl2 q) v w) = contragredientEquiv hq x v * contragredientEquiv hq y w := by
  simp [ladderTensorDualEquiv]

/-- Restrict the reversed tensor-dual comparison to channel `i`, contract with channel `j`,
and identify the resulting ladder dual with its normalized ladder. -/
def clebschGordanDualChannel (hq : IsGenericQuantumParameter q)
    (i : Fin (min n m + 1)) (j : Fin (min m n + 1)) :
    LadderModule q (n + m - 2 * i) (δ * ε) →ₗ[UqSl2 q]
      LadderModule q (m + n - 2 * j) (ε * δ) :=
  (hopfDualEquiv hq).symm.toLinearMap.comp
    ((dualTranspose ℂ (UqSl2 q) (clebschGordanInclusion hq j)).comp
      ((ladderTensorDualEquiv hq).toLinearMap.comp (clebschGordanInclusion hq i)))

/-- The normalization coefficient of the rigid pairing between two channels. It vanishes
on distinct channels and is nonzero on matching channels. -/
def clebschGordanDualScalar (hq : IsGenericQuantumParameter q)
    (i : Fin (min n m + 1)) (j : Fin (min m n + 1)) : ℂ :=
  schurScalar (clebschGordanDualChannel (ε := ε) (δ := δ) hq i j)

/-- Contracting a reversed channel with a forward channel is the contragredient functional
of the corresponding channel map. -/
theorem dualEquiv_ladderTensorDualEquiv_inclusion (hq : IsGenericQuantumParameter q)
    (i : Fin (min n m + 1)) (j : Fin (min m n + 1))
    (x : LadderModule q (n + m - 2 * i) (δ * ε))
    (y : LadderModule q (m + n - 2 * j) (ε * δ)) :
    dualEquiv ℂ (UqSl2 q) _ (ladderTensorDualEquiv hq (clebschGordanInclusion hq i x))
      (clebschGordanInclusion hq j y) =
      contragredientEquiv hq (clebschGordanDualChannel hq i j x) y := by
  rw [← dualEquiv_hopfDualEquiv]
  simp [clebschGordanDualChannel]

/-- Different highest-weight channels are orthogonal for the rigid tensor pairing. -/
@[simp]
theorem clebschGordanDualChannel_eq_zero (hq : IsGenericQuantumParameter q)
    {i : Fin (min n m + 1)} {j : Fin (min m n + 1)} (hij : (i : ℕ) ≠ (j : ℕ)) :
    clebschGordanDualChannel (ε := ε) (δ := δ) hq i j = 0 := by
  apply hom_eq_zero_of_ne hq (.inl ?_)
  have := i.isLt
  have := j.isLt
  omega

/-- The normalization coefficient vanishes off the matching channel. -/
@[simp]
theorem clebschGordanDualScalar_eq_zero (hq : IsGenericQuantumParameter q)
    {i : Fin (min n m + 1)} {j : Fin (min m n + 1)} (hij : (i : ℕ) ≠ (j : ℕ)) :
    clebschGordanDualScalar (ε := ε) (δ := δ) hq i j = 0 := by
  simp [clebschGordanDualScalar, clebschGordanDualChannel_eq_zero hq hij]

/-- The rigid pairing on channel ladder vectors is its normalization coefficient times the
normalized contragredient form. This includes every lowering vector, not only the highest. -/
theorem dualEquiv_ladderTensorDualEquiv_inclusion_vec (hq : IsGenericQuantumParameter q)
    (i : Fin (min n m + 1)) (j : Fin (min m n + 1)) (l : ℤ)
    (y : LadderModule q (m + n - 2 * j) (ε * δ)) :
    dualEquiv ℂ (UqSl2 q) _
        (ladderTensorDualEquiv hq (clebschGordanInclusion hq i (vec q _ _ l)))
        (clebschGordanInclusion hq j y) =
      clebschGordanDualScalar (ε := ε) (δ := δ) hq i j *
        contragredientEquiv hq (vec q _ _ l) y := by
  rw [dualEquiv_ladderTensorDualEquiv_inclusion,
    apply_vec_eq_schurScalar_smul (fun r hr _ => quantumInteger_ne_zero hq (ne_of_gt hr))
      (fun r hr _ => quantumInteger_ne_zero hq (ne_of_gt hr)),
    map_smul, LinearMap.smul_apply, smul_eq_mul]
  rfl

/-- The pairing of an included reversed channel with any tensor depends only on
its matching forward projection, for arbitrary channel vectors. -/
theorem dualEquiv_ladderTensorDualEquiv_inclusion_eq_projection
    (hq : IsGenericQuantumParameter q)
    (i : Fin (min n m + 1)) (j : Fin (min m n + 1))
    (hij : (i : ℕ) = (j : ℕ))
    (x : LadderModule q (n + m - 2 * i) (δ * ε))
    (y : Tensor ℂ (UqSl2 q) (LadderModule q m ε) (LadderModule q n δ)) :
    dualEquiv ℂ (UqSl2 q) _
        (ladderTensorDualEquiv hq (clebschGordanInclusion hq i x)) y =
      contragredientEquiv hq (clebschGordanDualChannel hq i j x)
        (clebschGordanProjection hq j y) := by
  conv_lhs => rw [← sum_clebschGordanInclusion_projection hq y]
  rw [map_sum]
  simp only [dualEquiv_ladderTensorDualEquiv_inclusion]
  apply Finset.sum_eq_single j
  · intro k _ hkj
    have hik : (i : ℕ) ≠ (k : ℕ) := fun h => hkj (Fin.ext (h.symm.trans hij))
    simp [clebschGordanDualChannel_eq_zero hq hik]
  · simp

/-- Pairing with a reversed channel extracts precisely its matching forward projection. -/
theorem dualEquiv_ladderTensorDualEquiv_inclusion_projection
    (hq : IsGenericQuantumParameter q)
    (i : Fin (min n m + 1)) (j : Fin (min m n + 1)) (hij : (i : ℕ) = (j : ℕ)) (l : ℤ)
    (y : Tensor ℂ (UqSl2 q) (LadderModule q m ε) (LadderModule q n δ)) :
    dualEquiv ℂ (UqSl2 q) _
        (ladderTensorDualEquiv hq (clebschGordanInclusion hq i (vec q _ _ l))) y =
      clebschGordanDualScalar (ε := ε) (δ := δ) hq i j *
        contragredientEquiv hq (vec q _ _ l) (clebschGordanProjection hq j y) := by
  rw [dualEquiv_ladderTensorDualEquiv_inclusion_eq_projection hq i j hij,
    apply_vec_eq_schurScalar_smul (fun r hr _ => quantumInteger_ne_zero hq (ne_of_gt hr))
      (fun r hr _ => quantumInteger_ne_zero hq (ne_of_gt hr)),
      map_smul, LinearMap.smul_apply, smul_eq_mul]
  rfl

/-- The normalization coefficient is the pairing of the highest vector of the reversed
channel with the lowest vector of the forward channel. -/
theorem clebschGordanDualScalar_eq_pairing (hq : IsGenericQuantumParameter q)
    (i : Fin (min n m + 1)) (j : Fin (min m n + 1)) :
    clebschGordanDualScalar (ε := ε) (δ := δ) hq i j =
      dualEquiv ℂ (UqSl2 q) _
        (ladderTensorDualEquiv (ε := ε) (δ := δ) hq
          (clebschGordanInclusion hq i (vec q _ _ 0)))
        (clebschGordanInclusion hq j (vec q _ _ ((m + n - 2 * (j : ℕ) : ℕ) : ℤ))) := by
  rw [dualEquiv_ladderTensorDualEquiv_inclusion_vec]
  simp [Module.Basis.coord_apply]

/-- The rigid pairing is nondegenerate on every matching pair of channels. -/
theorem clebschGordanDualScalar_ne_zero (hq : IsGenericQuantumParameter q)
    (i : Fin (min n m + 1)) (j : Fin (min m n + 1)) (hij : (i : ℕ) = (j : ℕ)) :
    clebschGordanDualScalar (ε := ε) (δ := δ) hq i j ≠ 0 := by
  intro hs
  have hz : ladderTensorDualEquiv hq
      (clebschGordanInclusion hq i (vec q (n + m - 2 * (i : ℕ)) (δ * ε) 0)) = 0 := by
    apply (dualEquiv ℂ (UqSl2 q) _).injective
    ext y
    rw [dualEquiv_ladderTensorDualEquiv_inclusion_projection hq i j hij 0 y, hs, zero_mul]
    simp
  have hv : clebschGordanInclusion hq i
      (vec q (n + m - 2 * (i : ℕ)) (δ * ε) 0) = 0 :=
    (ladderTensorDualEquiv hq).injective (by simpa only [map_zero] using hz)
  have : vec q (n + m - 2 * (i : ℕ)) (δ * ε) 0 = 0 :=
    clebschGordanInclusion_injective hq i (by simpa only [map_zero] using hv)
  have := vec_eq_zero_iff.mp this
  omega

end TauCeti.UqSl2
