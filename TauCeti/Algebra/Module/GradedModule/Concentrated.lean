/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.GradedModule.Trivial

/-!
# The grading of a module concentrated in one degree

Every module has, for each index `i₀`, the internal grading with the whole module in degree `i₀`
and zero in every other degree. For `i₀ = 0` in `ℤ` its pieces are those of
`TauCeti.trivialGrading`.

## Main definitions

* `TauCeti.InternalGrading.concentrated`: the grading with the whole module in one degree.
-/

public section

namespace TauCeti

namespace InternalGrading

variable (R M : Type*) {ι : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [DecidableEq ι]

/-- The grading of a module with every element in degree `i₀`. -/
def concentrated (i₀ : ι) : InternalGrading R M ι where
  piece i := if i = i₀ then ⊤ else ⊥
  isInternal := by
    change Function.Bijective
      (DirectSum.coeLinearMap fun i => if i = i₀ then (⊤ : Submodule R M) else ⊥)
    have hz (i : ι) (hi : i ≠ i₀) (x : (if i = i₀ then ⊤ else ⊥ : Submodule R M)) : x = 0 :=
      Subtype.ext (by simpa [hi] using x.property)
    have hc (c : DirectSum ι fun i => (if i = i₀ then ⊤ else ⊥ : Submodule R M)) :
        DirectSum.coeLinearMap (fun i => if i = i₀ then (⊤ : Submodule R M) else ⊥) c = c i₀ := by
      induction c using DirectSum.induction_on with
      | zero => simp
      | of j x =>
        by_cases hj : j = i₀
        · subst hj; simp
        · simp [hz j hj x]
      | add c d hc hd => simp [hc, hd]
    refine ⟨fun a b hab => DirectSum.ext_component R fun i => ?_, fun x =>
      ⟨DirectSum.of (fun i => (if i = i₀ then ⊤ else ⊥ : Submodule R M)) i₀ ⟨x, by simp⟩, by simp⟩⟩
    change a i = b i
    by_cases hi : i = i₀
    · subst hi
      exact Subtype.ext (by rw [← hc, ← hc, hab])
    · rw [hz i hi (a i), hz i hi (b i)]

@[simp]
theorem mem_concentrated_piece {i₀ i : ι} {x : M} :
    x ∈ (concentrated R M i₀).piece i ↔ i = i₀ ∨ x = 0 := by
  change x ∈ (if i = i₀ then ⊤ else ⊥ : Submodule R M) ↔ _
  split_ifs with h <;> simp [h]

/-- In degree `0` of `ℤ`, the concentrated grading is the trivial grading. -/
theorem concentrated_zero_piece : (concentrated R M (0 : ℤ)).piece = trivialGrading R M := by
  ext i x
  rw [mem_concentrated_piece, mem_trivialGrading_iff]

end InternalGrading

end TauCeti
