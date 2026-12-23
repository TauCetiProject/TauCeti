/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.BumpFunction.LittlewoodPaley.Partition
public import TauCeti.Analysis.Calculus.CoordinateDeriv
public import TauCeti.Analysis.Fourier.Multiplier.Mihlin
import TauCeti.Analysis.Calculus.CoordinateDeriv.MultiIndex
import TauCeti.Analysis.Fourier.Multiplier.Mihlin.Glue

/-!
# Isotropic Mihlin bounds for dilates of a smooth scalar symbol

Let `g : ℝⁿ → ℂ` be `n` times continuously differentiable, with weighted coordinate derivatives
bounded by `‖η‖∞ ^ |A| ‖∂ᴬ g η‖ ≤ C A` for every set `A` of coordinates. A scalar symbol `m`
which on each open dyadic Whitney cube agrees with a dilate `ξ ↦ g (c • ξ)` of `g`, the factor
`c` depending on the cube, has isotropic Mihlin bound `∑ A, C A` on every complex normed space
(`TauCeti.mihlinBound_smul_id_of_eq_comp_smul`). The dilation is absorbed by the weights:
`‖ξ‖∞ ^ |A| ‖∂ᴬ (g (c • ·)) ξ‖ = ‖c • ξ‖∞ ^ |A| ‖∂ᴬ g (c • ξ)‖`. The symbol may jump across the
faces of the cubes, and no cuts are needed inside them. If `g` also has compact support, such
bounds exist, so there is one Mihlin bound for all these glued symbols
(`TauCeti.exists_mihlinBound_smul_id_of_eq_comp_smul`).

The derivative of order `A` is the iterated coordinate derivative `TauCeti.coordinateDeriv`
along the coordinates of `A`, listed in any order: for `g` of class `C^n` the order does not
matter (`List.Perm.coordinateDeriv_eq_of_contDiffAt`).

The main use is a smooth Littlewood–Paley cutoff `ψ`
(`TauCeti.IsSmoothDyadicPartition`) localized to the dyadic shells: on the Whitney cubes of
scale `2 ^ k` take the cutoff `ψ (2 ^ (-(k + δ)) • ·)` at the scale shifted by a fixed `δ`. These
glued cutoffs have one Mihlin bound for all shifts `δ`
(`TauCeti.IsSmoothDyadicPartition.exists_mihlinBound_smul_id`). Each cutoff meets only finitely
many shells, so the randomized sums of the cutoffs decompose into finitely many such glued
symbols acting on the sharp Whitney projections.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*, Springer,
  2016, Definition 5.5.9 and Section 5.5 (smooth Littlewood–Paley decompositions, pp. 445–448).
-/

public noncomputable section

open Set Filter
open scoped NNReal ContDiff Topology

namespace TauCeti

variable {n : ℕ}

/-- A set of coordinates of `ℝⁿ` has at most `n` elements. -/
private theorem card_le (A : Finset (Fin n)) : A.card ≤ n :=
  A.card_le_univ.trans_eq (Fintype.card_fin n)

/-- The coordinate derivatives of a `C^n` function on `ℝⁿ` along sets of coordinates are
continuous. -/
private theorem continuous_coordinateDeriv_toList {g : CoordinateSpace n → ℂ}
    (hg : ContDiff ℝ n g) (A : Finset (Fin n)) : Continuous (coordinateDeriv A.toList g) :=
  (hg.coordinateDeriv_of_le A.toList (m := 0) (by
    rw [Finset.length_toList, zero_add]; exact_mod_cast card_le A)).continuous

/-- Along the coordinate direction `i ∉ A`, the coordinate derivative of a `C^n` function along
the coordinates of `A` has derivative its coordinate derivative along the coordinates of
`insert i A`. -/
private theorem hasDerivAt_coordinateDeriv_toList {g : CoordinateSpace n → ℂ}
    (hg : ContDiff ℝ n g) {A : Finset (Fin n)} {i : Fin n} (hi : i ∉ A) (x : CoordinateSpace n) :
    HasDerivAt (fun t : ℝ ↦ coordinateDeriv A.toList g (x + t • EuclideanSpace.single i 1))
      (coordinateDeriv (insert i A).toList g x) 0 := by
  have hcard := card_le (insert i A)
  have hG : Differentiable ℝ (coordinateDeriv A.toList g) := by
    rw [Finset.card_insert_of_notMem hi] at hcard
    exact (hg.coordinateDeriv_of_le A.toList (m := 1) (by
      rw [Finset.length_toList]; exact_mod_cast (by omega : 1 + A.card ≤ n))).differentiable
      one_ne_zero
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add x
  have h := (hG x).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
  rwa [(Finset.toList_insert hi).coordinateDeriv_eq_of_contDiffAt
    (hg.contDiffAt.of_le (by rw [Finset.length_toList]; exact_mod_cast hcard)),
    coordinateDeriv_cons]

variable (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- **Mihlin bounds for dilates of a smooth symbol glued along the Whitney cubes.** Let `g` be
of class `C^n` on `ℝⁿ` with weighted coordinate derivatives `‖η‖∞ ^ |A| ‖∂ᴬ g η‖ ≤ C A`, the
derivative being taken along the coordinates of `A`. If a scalar symbol `m` agrees on the open
Whitney cube of scale `2 ^ k` and shape `s` with the dilate `ξ ↦ g (c k s • ξ)`, then `m` acting
on any complex normed space has Mihlin bound `∑ A, C A`, for every `1 ≤ p`. -/
theorem mihlinBound_smul_id_of_eq_comp_smul {p : ℝ} (hp : 1 ≤ p) {g : CoordinateSpace n → ℂ}
    (hg : ContDiff ℝ n g) {C : Finset (Fin n) → ℝ≥0}
    (hC : ∀ A η, ‖WithLp.ofLp η‖ ^ A.card * ‖coordinateDeriv A.toList g η‖ ≤ C A)
    {m : CoordinateSpace n → ℂ} {c : ℤ → (Fin n → Fin 4) → ℝ}
    (hm : ∀ k, ∀ s ∈ dyadicWhitneyShapes, ∀ ξ : CoordinateSpace n,
      WithLp.ofLp ξ ∈ interior (dyadicCube k (dyadicWhitneyPosition s)) → m ξ = g (c k s • ξ)) :
    MihlinBound p (fun ξ ↦ m ξ • ContinuousLinearMap.id ℂ X) (∑ A, C A) := by
  refine mihlinBound_smul_id_of_forall_mem_interior X hp (cuts := fun _ _ _ ↦ ∅)
    (D := fun k s A ξ ↦ (c k s ^ A.card : ℝ) • coordinateDeriv A.toList g (c k s • ξ))
    (fun k s hs ↦ (hg.continuous.comp (continuous_const_smul _)).continuousOn.congr
      fun ξ hξ ↦ hm k s hs ξ hξ)
    (fun k s hs ξ hξ _ ↦ by simp [hm k s hs ξ hξ])
    (fun k s _ ξ _ _ A ↦ by have := continuous_coordinateDeriv_toList hg A; fun_prop)
    (fun k s _ ξ _ _ A i hi ↦ ?_) (fun k s _ ξ _ _ A ↦ ?_)
  · -- Chain rule along the line through `c • ξ` in the direction `c • eᵢ`.
    set a := c k s
    have hmul : HasDerivAt (fun t : ℝ ↦ a * t) a 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul a
    have h := (hasDerivAt_coordinateDeriv_toList hg hi (a • ξ)).scomp_of_eq (0 : ℝ) hmul
      (by simp)
    have h' := h.const_smul (a ^ A.card)
    convert h' using 1
    · funext t
      simp only [Pi.smul_apply, Function.comp_apply, smul_add, smul_smul]
    · rw [smul_smul, Finset.card_insert_of_notMem hi, pow_succ]
  · -- The dilation is absorbed by the weight.
    set a := c k s
    calc ‖WithLp.ofLp ξ‖ ^ A.card * ‖(a ^ A.card : ℝ) • coordinateDeriv A.toList g (a • ξ)‖
        = ‖WithLp.ofLp (a • ξ)‖ ^ A.card * ‖coordinateDeriv A.toList g (a • ξ)‖ := by
          rw [norm_smul, WithLp.ofLp_smul, norm_smul, norm_pow, mul_pow]
          ring
      _ ≤ C A := hC A (a • ξ)

/-- **One Mihlin bound for all glued dilates of a compactly supported smooth symbol.** If `g` is
of class `C^n` on `ℝⁿ` with compact support, there is a bound `B` such that every scalar symbol
`m` agreeing on each open Whitney cube with some dilate `ξ ↦ g (c k s • ξ)` of `g` has Mihlin
bound `B`, on every complex normed space and for every `1 ≤ p`. -/
theorem exists_mihlinBound_smul_id_of_eq_comp_smul (g : CoordinateSpace n → ℂ)
    (hg : ContDiff ℝ n g) (hgc : HasCompactSupport g) :
    ∃ B : ℝ≥0, ∀ (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] {p : ℝ}, 1 ≤ p →
      ∀ {m : CoordinateSpace n → ℂ} {c : ℤ → (Fin n → Fin 4) → ℝ},
        (∀ k, ∀ s ∈ dyadicWhitneyShapes, ∀ ξ : CoordinateSpace n,
          WithLp.ofLp ξ ∈ interior (dyadicCube k (dyadicWhitneyPosition s)) →
            m ξ = g (c k s • ξ)) →
        MihlinBound p (fun ξ ↦ m ξ • ContinuousLinearMap.id ℂ X) B := by
  have hbdd (A : Finset (Fin n)) : BddAbove (range fun η : CoordinateSpace n ↦
      ‖WithLp.ofLp η‖ ^ A.card * ‖coordinateDeriv A.toList g η‖) := by
    have hsupp : HasCompactSupport (coordinateDeriv A.toList g) :=
      hgc.mono' ((subset_tsupport _).trans (tsupport_coordinateDeriv_subset _ _))
    exact ((continuous_norm.comp (PiLp.continuous_ofLp 2 _)).pow _ |>.mul
      (continuous_coordinateDeriv_toList hg A).norm).bddAbove_range_of_hasCompactSupport
      hsupp.norm.mul_left
  choose M hM using hbdd
  refine ⟨∑ A, (M A).toNNReal, fun X _ _ p hp m c hm ↦
    mihlinBound_smul_id_of_eq_comp_smul X hp hg (fun A η ↦ ?_) hm⟩
  exact (hM A ⟨η, rfl⟩).trans (Real.le_coe_toNNReal _)

/-- **Mihlin bounds for smooth Littlewood–Paley cutoffs localized to the shells.** For a smooth
dyadic partition `ψ` on `ℝⁿ` there is a bound `B` such that, for every shift `δ ∈ ℤ`, every
scalar symbol agreeing on each open Whitney cube of scale `2 ^ k` with the cutoff
`ξ ↦ ψ (2 ^ (-(k + δ)) • ξ)` has Mihlin bound `B`, on every complex normed space and for every
`1 ≤ p`. -/
theorem IsSmoothDyadicPartition.exists_mihlinBound_smul_id {ψ : CoordinateSpace n → ℝ}
    (hψ : IsSmoothDyadicPartition ψ) :
    ∃ B : ℝ≥0, ∀ (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] {p : ℝ}, 1 ≤ p →
      ∀ (δ : ℤ) {m : CoordinateSpace n → ℂ},
        (∀ k, ∀ s ∈ dyadicWhitneyShapes, ∀ ξ : CoordinateSpace n,
          WithLp.ofLp ξ ∈ interior (dyadicCube k (dyadicWhitneyPosition s)) →
            m ξ = ψ ((2 : ℝ) ^ (-(k + δ)) • ξ)) →
        MihlinBound p (fun ξ ↦ m ξ • ContinuousLinearMap.id ℂ X) B := by
  obtain ⟨B, hB⟩ := exists_mihlinBound_smul_id_of_eq_comp_smul (fun η ↦ (ψ η : ℂ))
    (Complex.ofRealCLM.contDiff.comp (hψ.contDiff.of_le (by exact_mod_cast le_top)))
    (hψ.hasCompactSupport.comp_left Complex.ofReal_zero)
  exact ⟨B, fun X _ _ p hp δ m hm ↦ hB X hp (c := fun k _ ↦ (2 : ℝ) ^ (-(k + δ)))
    fun k s hs ξ hξ ↦ hm k s hs ξ hξ⟩

end TauCeti
