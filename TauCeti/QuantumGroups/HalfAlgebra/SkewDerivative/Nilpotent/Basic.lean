/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.HalfAlgebra.SkewDerivative.Kernel

import TauCeti.Algebra.OreExtension.Nilpotent
import TauCeti.GroupTheory.GroupAction.Hom

/-!
# Local nilpotence of the skew commutators on the kernels of the skew derivatives

Let `f` be Lusztig's half algebra for a symmetric bicharacter `χ` with values in a commutative ring,
and let `σᵢ` be the scaling `θⱼ ↦ χᵢⱼ θⱼ`. Fix an index `i` such that for every `j ≠ i` there is
`n` with `χᵢᵢⁿ χᵢⱼ² = 1`. This file proves that the skew commutator `x ↦ θᵢ x - σᵢ(x) θᵢ` is locally
nilpotent on the kernel of the right skew derivative `Rᵢ`, and that its mirror image
`x ↦ x θᵢ - θᵢ σᵢ(x)` is locally nilpotent on the kernel of the left skew derivative `Lᵢ`.

For a Cartan datum at `q ≠ 0` the condition holds with `n = -aᵢⱼ`
(`HalfAlgebra.SkewDerivative.Nilpotent.Cartan`). No quantum integer is assumed to be nonzero, so `q`
may be a root of unity.

The proof does not use the quantum Serre relations. Let `yₙ` be the `n`th iterate of the skew
commutator on `θⱼ`. Then `Rₖ yₙ = 0` for `k ≠ j`, and
`Rⱼ yₙ = (1 - χᵢⱼ²) (1 - χᵢᵢ χᵢⱼ²) ⋯ (1 - χᵢᵢⁿ⁻¹ χᵢⱼ²) θᵢⁿ`. So `yₙ₊₁ = 0` for the `n` of the
condition. The `yₙ` generate `ker Rᵢ`.

## Main results

* `TauCeti.halfRemoveRight_halfAd`: the right skew derivatives of a skew commutator.
* `TauCeti.halfRemoveRight_iterate_halfAd`: the right skew derivatives of the `yₙ`.
* `TauCeti.iterate_succ_halfAd_halfGenerator_eq_zero`: the vanishing of `yₙ₊₁`.
* `TauCeti.exists_iterate_halfAd_eq_zero`: local nilpotence on `ker Rᵢ`.
* `TauCeti.exists_iterate_mul_halfGenerator_sub_eq_zero`: local nilpotence on `ker Lᵢ`.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  Chapter 38.
-/

public section

noncomputable section

namespace TauCeti

variable {R I : Type*} [CommRing R] [DecidableEq I] {χ : I → I → R} {hχ : ∀ i j, χ i j = χ j i}
  {i j : I}

local notation "θ" => halfGenerator χ hχ
local notation "δ" => halfAd χ hχ i

/-- The skew commutator with `θᵢ` commutes with the diagonal scaling `θⱼ ↦ cⱼ θⱼ` up to the factor
`cᵢ`. -/
theorem halfScale_halfAd (c : I → R) (x : Half χ hχ) :
    halfScale χ hχ c (halfAd χ hχ i x) = c i • halfAd χ hχ i (halfScale χ hχ c x) := by
  simp only [halfAd_apply, map_sub, map_mul, halfScale_generator, smul_mul_assoc, mul_smul_comm,
    smul_sub, ← AlgHom.comp_apply, halfScale_comp_halfScale, mul_comm]

/-- The scaling `σᵢ` multiplies the iterates of the skew commutator on `θⱼ` by scalars. -/
private theorem exists_iterate_halfScale_iterate_halfAd (n l : ℕ) :
    ∃ b : R, (halfScale χ hχ (χ i))^[l] (δ^[n] (θ j)) = b • δ^[n] (θ j) := by
  have h (n : ℕ) : ∃ b : R, halfScale χ hχ (χ i) (δ^[n] (θ j)) = b • δ^[n] (θ j) := by
    induction n with
    | zero => exact ⟨χ i j, by simp⟩
    | succ n ih =>
      obtain ⟨b, hb⟩ := ih
      exact ⟨χ i i * b, by
        rw [Function.iterate_succ_apply', halfScale_halfAd, hb, map_smul, smul_smul]⟩
  obtain ⟨b, hb⟩ := h n
  induction l with
  | zero => exact ⟨1, by simp⟩
  | succ l ih =>
    obtain ⟨c, hc⟩ := ih
    exact ⟨c * b, by rw [Function.iterate_succ_apply', hc, map_smul, hb, smul_smul]⟩

/-- The right skew derivative `Rₖ` of a skew commutator with `θᵢ`:
`Rₖ (θᵢ x - σᵢ(x) θᵢ) = θᵢ Rₖ x - χᵢₖ² σᵢ(Rₖ x) θᵢ`. -/
theorem halfRemoveRight_halfAd (k : I) (x : Half χ hχ) :
    halfRemoveRight χ hχ k (halfAd χ hχ i x) = θ i * halfRemoveRight χ hχ k x -
      χ i k ^ 2 • (halfScale χ hχ (χ i) (halfRemoveRight χ hχ k x) * θ i) := by
  rw [halfAd_apply, map_sub, halfRemoveRight_mul, halfRemoveRight_mul_generator,
    halfRemoveRight_halfScale, halfRemoveRight_generator, hχ k i]
  split_ifs with h
  · subst h
    simp only [one_mul, smul_mul_assoc, smul_smul, sq]
    abel
  · simp [smul_smul, sq]

/-- The right skew derivative `Rₖ` of the `n`th iterate of the skew commutator with `θᵢ` on `θⱼ` is
`(1 - χᵢⱼ²) (1 - χᵢᵢ χᵢⱼ²) ⋯ (1 - χᵢᵢⁿ⁻¹ χᵢⱼ²) θᵢⁿ` if `k = j`, and `0` otherwise. -/
theorem halfRemoveRight_iterate_halfAd (k : I) (n : ℕ) :
    halfRemoveRight χ hχ k (δ^[n] (θ j)) =
      if k = j then (∏ m ∈ Finset.range n, (1 - χ i i ^ m * χ i j ^ 2)) • θ i ^ n else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', halfRemoveRight_halfAd, ih]
    split_ifs with hkj
    · subst hkj
      simp only [halfScale_generator, map_smul, map_pow, smul_pow, smul_mul_assoc, mul_smul_comm,
        smul_smul, Finset.prod_range_succ, ← pow_succ, ← pow_succ', ← sub_smul]
      congr 1
      ring
    · simp

/-- If `χᵢᵢⁿ χᵢⱼ² = 1`, then the iterate `n + 1` of the skew commutator with `θᵢ` kills `θⱼ`. -/
theorem iterate_succ_halfAd_halfGenerator_eq_zero {n : ℕ} (hn : χ i i ^ n * χ i j ^ 2 = 1) :
    δ^[n + 1] (θ j) = 0 := by
  have h := (forall_halfRemoveRight_eq_zero_iff χ hχ (δ^[n + 1] (θ j))).1 fun k => by
    rw [halfRemoveRight_iterate_halfAd, Finset.prod_range_succ, hn, sub_self, mul_zero,
      zero_smul, ite_self]
  rw [h, Function.iterate_succ_apply', halfAd_apply]
  simp

/-- **The skew commutator is locally nilpotent on the kernel of the right skew derivative.** Let
`χ` be a symmetric bicharacter such that for every `j ≠ i` there is `n` with `χᵢᵢⁿ χᵢⱼ² = 1`. Then
some power of `x ↦ θᵢ x - σᵢ(x) θᵢ`, where `σᵢ` is the scaling `θⱼ ↦ χᵢⱼ θⱼ`, kills `x ∈ ker Rᵢ`. -/
theorem exists_iterate_halfAd_eq_zero (h : ∀ j, i ≠ j → ∃ n, χ i i ^ n * χ i j ^ 2 = 1)
    {x : Half χ hχ} (hx : x ∈ halfRemoveRightKer χ hχ i) : ∃ n, (halfAd χ hχ i)^[n] x = 0 := by
  set s : Set (Half χ hχ) := {y | ∃ j, i ≠ j ∧ ∃ n, δ^[n] (θ j) = y}
  have hσ (y) (hy : y ∈ Algebra.adjoin R s) : halfScale χ hχ (χ i) y ∈ Algebra.adjoin R s := by
    rw [← Subalgebra.mem_comap]
    refine Algebra.adjoin_le ?_ hy
    rintro _ ⟨j, hj, n, rfl⟩
    obtain ⟨b, hb⟩ := exists_iterate_halfScale_iterate_halfAd (hχ := hχ) (i := i) (j := j) n 1
    rw [Function.iterate_one] at hb
    rw [SetLike.mem_coe, Subalgebra.mem_comap, hb]
    exact Subalgebra.smul_mem _ (Algebra.subset_adjoin (s := s) ⟨j, hj, n, rfl⟩) b
  have hδ (y) (hy : y ∈ Algebra.adjoin R s) : δ y ∈ Algebra.adjoin R s := by
    induction hy using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨j, hj, n, rfl⟩ := hy
      exact Algebra.subset_adjoin ⟨j, hj, n + 1, Function.iterate_succ_apply' ..⟩
    | algebraMap r => simp [Algebra.algebraMap_eq_smul_one]
    | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
    | mul y z hy' hz' hy hz =>
      rw [SigmaDerivation.leibniz]
      exact add_mem (mul_mem (hσ y hy') hz) (mul_mem hy hz')
  have hker : Algebra.adjoin R s = halfRemoveRightKer χ hχ i := by
    refine eq_halfRemoveRightKer (Algebra.adjoin_le ?_)
      (fun j hj => Algebra.subset_adjoin ⟨j, hj.symm, 0, rfl⟩) fun y hy =>
        ⟨_, hσ y hy, by rw [← halfAd_apply]; exact hδ y hy⟩
    rintro _ ⟨j, hj, n, rfl⟩
    rw [SetLike.mem_coe, mem_halfRemoveRightKer, halfRemoveRight_iterate_halfAd,
      ite_eq_right hj]
  rw [← hker] at hx
  obtain ⟨n, hn⟩ := (halfAd χ hχ i).exists_iterate_eq_zero_of_mem_adjoin
    (halfScale_halfAd (χ i)) (s := s)
    (by
      rintro _ ⟨j, hj, n, rfl⟩
      obtain ⟨N, hN⟩ := h j hj
      refine ⟨N + 1, fun l => ?_⟩
      obtain ⟨b, hb⟩ := exists_iterate_halfScale_iterate_halfAd (hχ := hχ) (i := i) (j := j) n l
      rw [hb, iterate_map_smul, ← Function.iterate_add_apply, add_comm, Function.iterate_add_apply,
        iterate_succ_halfAd_halfGenerator_eq_zero hN, iterate_map_zero, smul_zero]) hx
  exact ⟨n, hn 0⟩

/-- **The mirrored skew commutator is locally nilpotent on the kernel of the left skew derivative.**
Let `χ` be a symmetric bicharacter such that for every `j ≠ i` there is `n` with `χᵢᵢⁿ χᵢⱼ² = 1`.
Then some power of `x ↦ x θᵢ - θᵢ σᵢ(x)`, where `σᵢ` is the scaling `θⱼ ↦ χᵢⱼ θⱼ`, kills
`x ∈ ker Lᵢ`. -/
theorem exists_iterate_mul_halfGenerator_sub_eq_zero
    (h : ∀ j, i ≠ j → ∃ n, χ i i ^ n * χ i j ^ 2 = 1) {x : Half χ hχ}
    (hx : x ∈ halfRemoveKer χ hχ i) :
    ∃ n, (fun y => y * θ i - θ i * halfScale χ hχ (χ i) y)^[n] x = 0 := by
  obtain ⟨n, hn⟩ := exists_iterate_halfAd_eq_zero h (halfReverse_mem_halfRemoveRightKer_iff.2 hx)
  have hs : Function.Semiconj (halfReverse χ hχ)
      (fun y => y * θ i - θ i * halfScale χ hχ (χ i) y) (halfAd χ hχ i) := fun y => by
    simp [halfAd_apply, halfReverse_halfScale]
  exact ⟨n, by rw [← (halfReverse χ hχ).map_eq_zero_iff, (hs.iterate_right n).eq, hn]⟩

end TauCeti
