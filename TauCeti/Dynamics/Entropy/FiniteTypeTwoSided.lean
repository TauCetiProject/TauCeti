/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Entropy.FiniteType
public import TauCeti.Dynamics.SymbolicDynamics.FiniteTypeTwoSided
import Mathlib.Dynamics.TopologicalEntropy.Semiconj
import Mathlib.Dynamics.TopologicalEntropy.Subset

/-!
# Topological entropy of two-sided one-step subshifts of finite type

For a finite discrete alphabet `α` and a relation `A : α → α → Bool` in which every symbol has a
successor and a predecessor, the two-sided subshift of finite type `TauCeti.sftTwoSided A` has the
topological entropy of the one-sided one, `log` of the spectral radius of the `0`-`1` transition
matrix `M` of `A`:

```text
coverEntropy (shift 1) (sftTwoSided A) = log (spectralRadius ℝ M).
```

Both inequalities come from semiconjugacies to the one-sided shift on `ℕ → α`. Restriction to the
coordinates `n : ℕ` is uniformly continuous and maps `sftTwoSided A` onto `sftOneSided A`
(predecessors extend points to the left), so the two-sided entropy is at least the one-sided one.
Conversely, an entourage "agree on a finite set `S ⊆ [-c, c)`" contains the pullback of the
entourage "agree on `[0, 2 c)`" along the map `x ↦ (m ↦ x (m - c))`, which maps `sftTwoSided A`
into `sftOneSided A`; by Mathlib's `Dynamics.le_coverEntropyEntourage_image` the two-sided entropy
is at most the one-sided one. The second inequality needs neither hypothesis on `A`.

## Main results

* `TauCeti.coverEntropy_shift_sftTwoSided_le`: the two-sided entropy is at most the one-sided one.
* `TauCeti.coverEntropy_shift_sftTwoSided`: the entropy formula.
-/

public section

open Dynamics Set Function SymbolicDynamics.FullShift
open scoped SetRel ENNReal

namespace TauCeti

variable {α : Type*}

/-- Configurations agreeing on a set of coordinates form a symmetric relation. -/
instance isSymm_agreeOn {G : Type*} (S : Set G) :
    (agreeOn S : SetRel (G → α) (G → α)).IsSymm where
  symm _ _ h i hi := (h i hi).symm

/-- Reading a two-sided configuration from the coordinate `-c` on. -/
private def readFrom (c : ℕ) (x : ℤ → α) : ℕ → α := fun m ↦ x (m - c)

private theorem semiconj_readFrom (c : ℕ) :
    Semiconj (readFrom (α := α) c) (shift (1 : ℤ)) (shift (1 : ℕ)) := by
  intro x
  funext m
  simp only [readFrom, shift_apply]
  congr 1
  push_cast
  ring

variable [UniformSpace α] [DiscreteUniformity α]

/-- The topological entropy of the two-sided subshift of finite type of any relation `A` is at most
that of the one-sided one. -/
theorem coverEntropy_shift_sftTwoSided_le (A : α → α → Bool) :
    coverEntropy (shift (1 : ℤ)) (sftTwoSided A) ≤
      coverEntropy (shift (1 : ℕ)) (sftOneSided A) := by
  rw [coverEntropy_eq_iSup_basis Pi.hasBasis_uniformity_of_discreteUniformity]
  refine iSup₂_le fun S hS ↦ ?_
  obtain ⟨N, hN⟩ := (hS.image Int.natAbs).bddAbove
  set c := N + 1
  set V : SetRel (ℕ → α) (ℕ → α) := agreeOn (Iio (2 * c))
  have hV : V ∈ uniformity (ℕ → α) :=
    Pi.hasBasis_uniformity_of_discreteUniformity.mem_of_mem (finite_Iio _)
  -- The pullback of `V ○ V` along `readFrom c` is finer than agreement on `S`.
  have hsub : Prod.map (readFrom c) (readFrom c) ⁻¹' (V ○ V) ⊆
      {p : (ℤ → α) × (ℤ → α) | ∀ i ∈ S, p.1 i = p.2 i} := by
    rintro ⟨x, y⟩ ⟨z, hxz, hzy⟩ i hi
    have hi' : i.natAbs ≤ N := hN (mem_image_of_mem _ hi)
    have hj : (i + c).toNat < 2 * c := by omega
    have hcast : (((i + c).toNat : ℕ) : ℤ) - c = i := by omega
    have := (hxz _ hj).trans (hzy _ hj)
    simpa only [readFrom, hcast] using this
  have himage : readFrom c '' sftTwoSided A ⊆ sftOneSided A := by
    rintro _ ⟨x, hx, rfl⟩
    refine mem_sftOneSided.2 fun k ↦ ?_
    simpa [readFrom, sub_add_eq_add_sub] using mem_sftTwoSided.1 hx ((k : ℤ) - c)
  calc coverEntropyEntourage (shift (1 : ℤ)) (sftTwoSided A) {p | ∀ i ∈ S, p.1 i = p.2 i}
      ≤ coverEntropyEntourage (shift (1 : ℤ)) (sftTwoSided A)
          (Prod.map (readFrom c) (readFrom c) ⁻¹' (V ○ V)) :=
        coverEntropyEntourage_antitone _ _ hsub
    _ ≤ coverEntropyEntourage (shift (1 : ℕ)) (readFrom c '' sftTwoSided A) V :=
        le_coverEntropyEntourage_image (semiconj_readFrom c) _
    _ ≤ coverEntropy (shift (1 : ℕ)) (readFrom c '' sftTwoSided A) :=
        coverEntropyEntourage_le_coverEntropy _ _ hV
    _ ≤ coverEntropy (shift (1 : ℕ)) (sftOneSided A) := coverEntropy_monotone _ himage

omit [DiscreteUniformity α] in
/-- The topological entropy of the two-sided subshift of finite type is at least that of the
one-sided one when every symbol has a predecessor. -/
theorem coverEntropy_shift_sftOneSided_le (A : α → α → Bool) (hcol : ∀ j, ∃ i, A i j) :
    coverEntropy (shift (1 : ℕ)) (sftOneSided A) ≤
      coverEntropy (shift (1 : ℤ)) (sftTwoSided A) := by
  have hsemi : Semiconj (restrictNat (α := α)) (shift (1 : ℤ)) (shift (1 : ℕ)) := by
    intro x
    funext m
    simp [shift_apply]
  have huc : UniformContinuous (restrictNat (α := α)) :=
    uniformContinuous_pi.2 fun n ↦ by
      simpa only [restrictNat_apply] using Pi.uniformContinuous_proj _ (n : ℤ)
  rw [← image_restrictNat_sftTwoSided hcol]
  exact coverEntropy_image_le_of_uniformContinuous hsemi huc _

/-- **Entropy of a two-sided subshift of finite type.** For a finite discrete alphabet and a
relation `A` in which every symbol has a successor and a predecessor, the two-sided subshift of
finite type `sftTwoSided A` has topological entropy `log (spectralRadius ℝ M)` for the `0`-`1`
transition matrix `M` of `A`. -/
theorem coverEntropy_shift_sftTwoSided [Fintype α] {A : α → α → Bool} (hrow : ∀ i, ∃ j, A i j)
    (hcol : ∀ j, ∃ i, A i j) :
    coverEntropy (shift (1 : ℤ)) (sftTwoSided A) =
      ENNReal.log (spectralRadius ℝ (sftTransitionMatrix ℝ A)) := by
  rw [← coverEntropy_shift_sftOneSided hrow]
  exact le_antisymm (coverEntropy_shift_sftTwoSided_le A)
    (coverEntropy_shift_sftOneSided_le A hcol)

/-- The `liminf` topological entropy of a two-sided subshift of finite type is also
`log (spectralRadius ℝ M)`. -/
theorem coverEntropyInf_shift_sftTwoSided [Fintype α] {A : α → α → Bool}
    (hrow : ∀ i, ∃ j, A i j) (hcol : ∀ j, ∃ i, A i j) :
    coverEntropyInf (shift (1 : ℤ)) (sftTwoSided A) =
      ENNReal.log (spectralRadius ℝ (sftTransitionMatrix ℝ A)) :=
  (coverEntropyInf_eq_coverEntropy _ (mapsTo_shift_sftTwoSided A)).trans
    (coverEntropy_shift_sftTwoSided hrow hcol)

end TauCeti
