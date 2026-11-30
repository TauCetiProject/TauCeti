/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Entropy.FiniteType
public import TauCeti.Dynamics.SymbolicDynamics.FiniteType.TwoSided
import Mathlib.Dynamics.TopologicalEntropy.Semiconj
import Mathlib.Dynamics.TopologicalEntropy.Subset
import TauCeti.Analysis.Asymptotics.ExpGrowth
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Growth

/-!
# Topological entropy of two-sided one-step subshifts of finite type

For a finite discrete alphabet `α` and any relation `A : α → α → Bool`, the two-sided subshift of
finite type `TauCeti.sftTwoSided A` has the topological entropy of the one-sided one, `log` of the
spectral radius of the `0`-`1` transition matrix `M` of `A`:

```text
coverEntropy (shift 1) (sftTwoSided A) = log (spectralRadius ℝ M).
```

Both inequalities come from the semiconjugacies `TauCeti.restrictNat c` to the one-sided shift on
`ℕ → α`, reading a configuration from the coordinate `c` on. Restriction to the coordinates
`n : ℕ` is uniformly continuous and maps `sftTwoSided A` onto `sftOneSided A` (predecessors extend
points to the left), so the two-sided entropy is at least the one-sided one. Conversely, an
entourage "agree on a finite set `S ⊆ [-c, c)`" contains the pullback of the entourage "agree on
`[0, 2 c)`" along `restrictNat (-c) : x ↦ (m ↦ x (-c + m))`, which maps `sftTwoSided A` into
`sftOneSided A`; by Mathlib's `Dynamics.le_coverEntropyEntourage_image` the two-sided entropy
is at most the one-sided one. This inequality needs no hypothesis on `A`.

Without predecessors, `restrictNat 0` maps `sftTwoSided A` onto a shift-invariant part of
`sftOneSided A`, whose words still grow at the rate `log ρ`: by two-sided pruning
(`TauCeti.card_sftAdmissibleWords_le_mul_languageCount_sftTwoSided`), the admissible words of
length `n + 2 card α + 1` are at most `card α ^ (2 card α)` times its words of length `n + 1`.
So no symbol needs to be pruned first.

## Main results

* `TauCeti.coverEntropy_shift_sftTwoSided_le_sftOneSided`: the two-sided entropy is at most the
  one-sided one.
* `TauCeti.log_spectralRadius_le_coverEntropy_shift_sftTwoSided`: the lower bound `log ρ`, for
  every relation.
* `TauCeti.coverEntropy_shift_sftTwoSided`: the entropy formula, for every relation.
-/

public section

open Dynamics Set Function SymbolicDynamics.FullShift ExpGrowth
open scoped SetRel ENNReal Matrix

namespace TauCeti

variable {α : Type*}

variable [UniformSpace α] [DiscreteUniformity α]

/-- The topological entropy of the two-sided subshift of finite type of any relation `A` is at most
that of the one-sided one. -/
theorem coverEntropy_shift_sftTwoSided_le_sftOneSided (A : α → α → Bool) :
    coverEntropy (shift (1 : ℤ)) (sftTwoSided A) ≤
      coverEntropy (shift (1 : ℕ)) (sftOneSided A) := by
  rw [coverEntropy_eq_iSup_basis Pi.hasBasis_uniformity_of_discreteUniformity]
  refine iSup₂_le fun S hS ↦ ?_
  obtain ⟨N, hN⟩ := (hS.image Int.natAbs).bddAbove
  set c := N + 1
  set V : SetRel (ℕ → α) (ℕ → α) := agreeOn (Iio (2 * c))
  have hV : V ∈ uniformity (ℕ → α) :=
    Pi.hasBasis_uniformity_of_discreteUniformity.mem_of_mem (finite_Iio _)
  -- The pullback of `V ○ V` along `restrictNat (-c)` is finer than agreement on `S`.
  have hsub : Prod.map (restrictNat (-c)) (restrictNat (-c)) ⁻¹' (V ○ V) ⊆
      {p : (ℤ → α) × (ℤ → α) | ∀ i ∈ S, p.1 i = p.2 i} := by
    rintro ⟨x, y⟩ ⟨z, hxz, hzy⟩ i hi
    have hi' : i.natAbs ≤ N := hN (mem_image_of_mem _ hi)
    have hj : (i + c).toNat < 2 * c := by omega
    have hcast : -(c : ℤ) + ((i + c).toNat : ℕ) = i := by omega
    have := (hxz _ hj).trans (hzy _ hj)
    simpa only [restrictNat_apply, hcast] using this
  have himage : restrictNat (-c) '' sftTwoSided A ⊆ sftOneSided A := by
    rintro _ ⟨x, hx, rfl⟩
    exact restrictNat_mem_sftOneSided hx _
  calc coverEntropyEntourage (shift (1 : ℤ)) (sftTwoSided A) {p | ∀ i ∈ S, p.1 i = p.2 i}
      ≤ coverEntropyEntourage (shift (1 : ℤ)) (sftTwoSided A)
          (Prod.map (restrictNat (-c)) (restrictNat (-c)) ⁻¹' (V ○ V)) :=
        coverEntropyEntourage_antitone _ _ hsub
    _ ≤ coverEntropyEntourage (shift (1 : ℕ)) (restrictNat (-c) '' sftTwoSided A) V :=
        le_coverEntropyEntourage_image (semiconj_restrictNat _) _
    _ ≤ coverEntropy (shift (1 : ℕ)) (restrictNat (-c) '' sftTwoSided A) :=
        coverEntropyEntourage_le_coverEntropy _ _ hV
    _ ≤ coverEntropy (shift (1 : ℕ)) (sftOneSided A) := coverEntropy_monotone _ himage

omit [DiscreteUniformity α] in
/-- The topological entropy of the two-sided subshift of finite type is at least that of the
one-sided one when every symbol has a predecessor. -/
theorem coverEntropy_shift_sftOneSided_le_sftTwoSided (A : α → α → Bool)
    (hcol : ∀ j, ∃ i, A i j) :
    coverEntropy (shift (1 : ℕ)) (sftOneSided A) ≤
      coverEntropy (shift (1 : ℤ)) (sftTwoSided A) := by
  rw [← image_restrictNat_sftTwoSided hcol 0]
  exact coverEntropy_image_le_of_uniformContinuous (semiconj_restrictNat 0)
    (uniformContinuous_restrictNat 0) _

/-- For a finite discrete alphabet and any relation `A`, the topological entropy of the two-sided
subshift of finite type `sftTwoSided A` is at least `log (spectralRadius ℝ M)` for the `0`-`1`
transition matrix `M` of `A`. No symbol needs a predecessor or a successor: the words read from
the coordinate `0` on in `sftTwoSided A` grow at the rate of the admissible words, by two-sided
pruning. -/
theorem log_spectralRadius_le_coverEntropy_shift_sftTwoSided [Fintype α] (A : α → α → Bool) :
    ENNReal.log (spectralRadius ℝ (sftTransitionMatrix ℝ A)) ≤
      coverEntropy (shift (1 : ℤ)) (sftTwoSided A) := by
  classical
  set c := Fintype.card α
  set Y := restrictNat 0 '' sftTwoSided A
  set L : ℕ → ℝ≥0∞ := fun n ↦ (languageCount Y n : ℝ≥0∞)
  set N : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (∑ i, (sftTransitionMatrix ℝ A ^ n *ᵥ 1) i)
  have hmono : Monotone L := fun _ _ h ↦ Nat.cast_le.2 (languageCount_mono _ h)
  have hNL (n : ℕ) : N (n + 2 * c) ≤ ((c ^ (2 * c) : ℕ) : ℝ≥0∞) * L (n + 2 * c + 1) := by
    simp only [N, ← card_sftAdmissibleWords (R := ℝ), ENNReal.ofReal_natCast]
    calc _ ≤ ((c ^ (2 * c) * languageCount Y (n + 1) : ℕ) : ℝ≥0∞) :=
          Nat.cast_le.2 (card_sftAdmissibleWords_le_mul_languageCount_sftTwoSided A n)
      _ ≤ ((c ^ (2 * c) : ℕ) : ℝ≥0∞) * L (n + 2 * c + 1) := by
          rw [Nat.cast_mul]
          gcongr
          exact hmono (by omega)
  calc ENNReal.log (spectralRadius ℝ (sftTransitionMatrix ℝ A)) = expGrowthSup N :=
        (Matrix.expGrowthSup_sum_pow_mulVec_eq (sftTransitionMatrix_nonneg A)).symm
    _ ≤ expGrowthSup fun n ↦ L (n + 1) :=
        expGrowthSup_le_of_eventually_le (b := (c ^ (2 * c) : ℕ)) (ENNReal.natCast_ne_top _)
          (Filter.eventually_atTop.2 ⟨2 * c, fun m hm ↦ by
            obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
            exact hNL n⟩)
    _ = coverEntropy (shift (1 : ℕ)) Y := by
        rw [coverEntropy_shift_nat_eq_expGrowthSup, hmono.expGrowthSup_comp_add 1]
    _ ≤ coverEntropy (shift (1 : ℤ)) (sftTwoSided A) :=
        coverEntropy_image_le_of_uniformContinuous (semiconj_restrictNat 0)
          (uniformContinuous_restrictNat 0) _

/-- **Entropy of a two-sided subshift of finite type.** For a finite discrete alphabet and any
relation `A`, the two-sided subshift of finite type `sftTwoSided A` has topological entropy
`log (spectralRadius ℝ M)` for the `0`-`1` transition matrix `M` of `A`. Symbols without
predecessors or successors need not be pruned first. -/
theorem coverEntropy_shift_sftTwoSided [Fintype α] (A : α → α → Bool) :
    coverEntropy (shift (1 : ℤ)) (sftTwoSided A) =
      ENNReal.log (spectralRadius ℝ (sftTransitionMatrix ℝ A)) :=
  le_antisymm ((coverEntropy_shift_sftTwoSided_le_sftOneSided A).trans_eq
    (coverEntropy_shift_sftOneSided A)) (log_spectralRadius_le_coverEntropy_shift_sftTwoSided A)

/-- The `liminf` topological entropy of a two-sided subshift of finite type is also
`log (spectralRadius ℝ M)`, for every relation. -/
theorem coverEntropyInf_shift_sftTwoSided [Fintype α] (A : α → α → Bool) :
    coverEntropyInf (shift (1 : ℤ)) (sftTwoSided A) =
      ENNReal.log (spectralRadius ℝ (sftTransitionMatrix ℝ A)) :=
  (coverEntropyInf_eq_coverEntropy _ (mapsTo_shift_sftTwoSided A 1)).trans
    (coverEntropy_shift_sftTwoSided A)

end TauCeti
