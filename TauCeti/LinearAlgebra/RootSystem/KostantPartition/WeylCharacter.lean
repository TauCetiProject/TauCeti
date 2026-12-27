/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.KostantPartition.Basic
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Demazure.LongestElement
public import TauCeti.LinearAlgebra.RootSystem.Dominance
import TauCeti.LinearAlgebra.RootSystem.KostantPartition.Multiplicity
import TauCeti.LinearAlgebra.RootSystem.Weyl.DominantIntegral

/-!
# Kostant's formula for the Weyl character

Let `P` be a root datum with a base, weight lattice `M` and finite Weyl group `W`. The Weyl
character `χ(λ) ∈ ℤ[M]` (`RootPairing.weylCharacter`) is the element with
`Δ · χ(λ) = ∑_{w ∈ W} sgn(w) e^{w ⬝ λ}`, where `Δ` is the Weyl denominator and `w ⬝ λ` is the dot
action, written without `ρ` as `w λ - ∑ β`, the sum over the positive roots `β` with `w⁻¹ β < 0`.
This file proves **Kostant's formula**: the coefficient of `χ(λ)` at `μ` is
`∑_{w ∈ W} sgn(w) p(w ⬝ λ - μ)`, with `p` the Kostant partition function.

For `λ = 0`, where `χ(0) = 1`, the formula says that `∑_{w ∈ W} sgn(w) p(w ⬝ 0 + ξ)` is `1` for
`ξ = 0` and `0` for `ξ ≠ 0`. This is the condition on `p` in the criterion
`RootPairing.eq_weylCharacter_of_coeff_eq_sum`, which recognizes `χ(λ)` from its coefficients.

Kostant's formula also bounds the weights of `χ(λ)`, that is the `μ` at which its coefficient is
not zero: each of them lies below a Weyl conjugate of `λ` in the order by sums of simple roots, for
every `λ`. If `λ` is dominant, its weights lie below `λ`, and the coefficients at the Weyl
conjugates of `λ` are `1`.

## Main results

* `RootPairing.coeff_weylCharacter`: **Kostant's formula** for the coefficients of `χ(λ)`.
* `RootPairing.sum_weylSign_mul_kostantPartition`: the Kostant partition function satisfies the
  condition on `p` in that criterion.
* `RootPairing.exists_rootLE_smul_of_coeff_weylCharacter_ne_zero`,
  `RootPairing.rootLE_of_coeff_weylCharacter_ne_zero`: the bounds on the weights of `χ(λ)`.
* `RootPairing.coeff_weylCharacter_smul_self`: for dominant `λ`, the coefficient of `χ(λ)` at `w λ`
  is `1`.

## References

* B. Kostant, *A formula for the multiplicity of a weight*, Trans. Amer. Math. Soc. **93** (1959).
* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, GTM 9, §24.2.
-/

public section

namespace RootPairing

open AddMonoidAlgebra TauCeti

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] (P : RootPairing ι ℤ M N) [Finite ι]
  (b : P.Base) [P.IsReduced] [Fintype P.weylGroup]

/-- **Kostant's formula for the Weyl character**: the coefficient of `χ(λ)` at `μ` is
`∑_{w ∈ W} sgn(w) p(w ⬝ λ - μ)`, with `p` the Kostant partition function. -/
theorem coeff_weylCharacter (lam mu : M) : (weylCharacter P b lam).coeff mu =
    ∑ w : P.weylGroup, (weylSign P b w : ℤ) * (kostantPartition P b
      (w • lam - ∑ i ∈ inversionsFinset P b w⁻¹, P.root i - mu) : ℤ) := by
  rw [← sum_coeff_mul_weylDenominator_mul_kostantPartition P b, ← kostantPairing_apply, mul_comm,
    weylDenominator_mul_weylCharacter, dotAlternatization_single, map_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [map_zsmul, kostantPairing_single, one_mul, smul_eq_mul]

open Classical in
/-- The Kostant partition function `p` satisfies `∑_{w ∈ W} sgn(w) p(w ⬝ 0 + ξ) = 0` for `ξ ≠ 0`,
and the sum is `1` for `ξ = 0`. -/
theorem sum_weylSign_mul_kostantPartition (ξ : M) :
    ∑ w : P.weylGroup, (weylSign P b w : ℤ) * (kostantPartition P b
      (ξ - ∑ i ∈ inversionsFinset P b w⁻¹, P.root i) : ℤ) = if ξ = 0 then 1 else 0 := by
  have h := coeff_weylCharacter P b 0 (-ξ)
  simp only [smul_zero, zero_sub, sub_neg_eq_add, neg_add_eq_sub, weylCharacter_zero] at h
  rw [← h, one_def, coeff_single, Finsupp.single_apply]
  simp

/-! ### The weights of a Weyl character -/

section Weights

omit [Fintype P.weylGroup]

omit [P.IsReduced] in
/-- The translate `w ⬝ x` for the dot action lies below `w x`, since `w x - w ⬝ x` is a sum of
positive roots. -/
theorem rootLE_latticeDotAction_smul (w : P.weylGroup) (x : M) :
    P.rootLE b (latticeDotAction P b w x) (w • x) := by
  rw [rootLE_iff_sub_mem_posRootCone, latticeDotAction_def, sub_sub_cancel]
  refine sum_mem fun i hi ↦ root_mem_posRootCone_of_mem_posRoots P b ((mem_posRoots P b i).mpr ?_)
  exact ((mem_inversions P b _ i).mp ((mem_inversionsFinset P b _ i).mp hi)).1

variable {P b} {lam mu : M}

/-- **Every weight of the Weyl character `χ(λ)` lies below a Weyl conjugate of `λ`**, in the order
by sums of simple roots. Here `λ` is any weight, dominant or not. -/
theorem exists_rootLE_smul_of_coeff_weylCharacter_ne_zero
    (h : (weylCharacter P b lam).coeff mu ≠ 0) : ∃ w : P.weylGroup, P.rootLE b mu (w • lam) := by
  have := P.finite_weylGroup_of_base b
  let _ := Fintype.ofFinite P.weylGroup
  rw [coeff_weylCharacter] at h
  obtain ⟨w, -, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨w, P.rootLE_trans b ?_ (P.rootLE_latticeDotAction_smul b w lam)⟩
  rw [rootLE_iff_sub_mem_posRootCone, latticeDotAction_def]
  exact mem_posRootCone_of_kostantPartition_ne_zero P b
    (Nat.cast_ne_zero.mp (right_ne_zero_of_mul hw))

/-- A dominant weight of a root datum lies above its Weyl conjugates, in the order by sums of simple
roots. -/
private theorem rootLE_smul_of_mem_dominantChamber (hlam : lam ∈ dominantChamber P b)
    (w : P.weylGroup) : P.rootLE b (w • lam) lam :=
  rootLE_weylGroup_smul_of_mem_dominantChamber_of_mem_coweightLattice b hlam
    (P.flip.mem_coweightLattice.mpr fun _ ↦ ⟨_, rfl⟩) w

/-- **Every weight of the Weyl character `χ(λ)` of a dominant weight lies below `λ`**, in the order
by sums of simple roots. -/
theorem rootLE_of_coeff_weylCharacter_ne_zero (hlam : lam ∈ dominantChamber P b)
    (h : (weylCharacter P b lam).coeff mu ≠ 0) : P.rootLE b mu lam := by
  obtain ⟨w, hw⟩ := exists_rootLE_smul_of_coeff_weylCharacter_ne_zero h
  exact P.rootLE_trans b hw (rootLE_smul_of_mem_dominantChamber hlam w)

/-- **The highest weight `λ` has multiplicity `1` in the Weyl character `χ(λ)`**, for dominant
`λ`. -/
theorem coeff_weylCharacter_self (hlam : lam ∈ dominantChamber P b) :
    (weylCharacter P b lam).coeff lam = 1 := by
  have := P.finite_weylGroup_of_base b
  let _ := Fintype.ofFinite P.weylGroup
  rw [coeff_weylCharacter, Fintype.sum_eq_single 1 fun w hw ↦ ?_]
  · simp [inversionsFinset_one]
  · -- a nonzero term gives `λ ≤ w ⬝ λ ≤ w λ ≤ λ`, so `w ⬝ λ = λ`
    by_contra h
    have h1 := mem_posRootCone_of_kostantPartition_ne_zero P b
      (Nat.cast_ne_zero.mp (right_ne_zero_of_mul h))
    rw [← latticeDotAction_def, ← rootLE_iff_sub_mem_posRootCone] at h1
    have h2 := P.rootLE_antisymm b h1 (P.rootLE_trans b (P.rootLE_latticeDotAction_smul b w lam)
      (rootLE_smul_of_mem_dominantChamber hlam w))
    exact hw (P.eq_one_of_latticeDotAction_mem_dominantChamber b hlam (h2 ▸ hlam))

/-- **The Weyl conjugates of a dominant weight `λ` have multiplicity `1` in `χ(λ)`.** -/
theorem coeff_weylCharacter_smul_self (hlam : lam ∈ dominantChamber P b) (w : P.weylGroup) :
    (weylCharacter P b lam).coeff (w • lam) = 1 := by
  rw [(isWeylInvariant_weylCharacter P b lam).coeff_smul, coeff_weylCharacter_self hlam]

end Weights

end RootPairing
