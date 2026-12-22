/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.BinaryQuartic.Soluble
public import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
public import Mathlib.NumberTheory.Padics.HeightOneSpectrum

/-!
# Everywhere locally soluble binary quartic forms

A binary quartic form over a number field `K` is everywhere locally soluble when it is soluble
over the completion of `K` at every place: at the adic completion at each height-one prime of
`𝓞 K` and at the completion at each infinite place. In two-descent the `PGL₂(K)`-orbits of
everywhere locally soluble forms with invariants `I` and `J` correspond to the `2`-Selmer group
of the curve with these invariants.

Over `ℚ` the condition unfolds to solubility over `ℝ` and over `ℚ_p` for every prime `p`
(`TauCeti.BinaryQuartic.isEverywhereLocallySoluble_rat_iff`), through Mathlib's identifications
of the completions of `ℚ` with `ℝ` and with `ℚ_p`. An integral form is locally soluble when its
rational form is.

## References

* M. Bhargava, A. Shankar, *Binary quartic forms having bounded invariants, and the
  boundedness of the average rank of elliptic curves*, Ann. of Math. 181 (2015), §3.1.
-/

public section

open IsDedekindDomain NumberField
open scoped MatrixGroups

namespace TauCeti.BinaryQuartic

section NumberField

variable {K : Type*} [Field K] [NumberField K] {f : BinaryQuartic K}

/-- A binary quartic form over a number field `K` is everywhere locally soluble when it is
soluble over the completion of `K` at every finite place and at every infinite place. -/
def IsEverywhereLocallySoluble (f : BinaryQuartic K) : Prop :=
  (∀ v : HeightOneSpectrum (𝓞 K), IsSoluble (algebraMap K (v.adicCompletion K) ∘ f)) ∧
    ∀ v : InfinitePlace K, IsSoluble (algebraMap K v.Completion ∘ f)

theorem isEverywhereLocallySoluble_iff :
    IsEverywhereLocallySoluble f ↔
      (∀ v : HeightOneSpectrum (𝓞 K), IsSoluble (algebraMap K (v.adicCompletion K) ∘ f)) ∧
        ∀ v : InfinitePlace K, IsSoluble (algebraMap K v.Completion ∘ f) :=
  Iff.rfl

/-- A form that is soluble over a number field is everywhere locally soluble. -/
theorem IsSoluble.isEverywhereLocallySoluble (h : IsSoluble f) :
    IsEverywhereLocallySoluble f :=
  ⟨fun _ ↦ h.map (algebraMap K _), fun _ ↦ h.map (algebraMap K _)⟩

/-- Everywhere local solubility is invariant under the determinant-twisted action of
`PGL₂(K)`. -/
@[simp] theorem isEverywhereLocallySoluble_smul_projGenLinGroup_iff (g : PGL(2, K)) :
    IsEverywhereLocallySoluble (g • f) ↔ IsEverywhereLocallySoluble f := by
  simp only [isEverywhereLocallySoluble_iff, ← projGenLinGroup_map_smul_comp,
    isSoluble_smul_projGenLinGroup_iff]

end NumberField

section Rat

/-- A rational form is soluble over a field `A` exactly when it is soluble over a field `B`
isomorphic to `A`: the isomorphism sends the image of each rational coefficient in `A` to its
image in `B`, since `ℚ` has only one embedding into a field. -/
private theorem isSoluble_comp_ratCast_iff {A B : Type*} [Field A] [Field B] (e : A ≃+* B)
    (φ : ℚ →+* A) (f : BinaryQuartic ℚ) :
    IsSoluble (φ ∘ f) ↔ IsSoluble (((↑) : ℚ → B) ∘ f) := by
  rw [← isSoluble_comp_ringEquiv_iff e]
  congr! 1
  funext i
  simp

/-- **Local solubility over `ℚ`.** A rational binary quartic form is everywhere locally soluble
exactly when it is soluble over `ℝ` and over `ℚ_p` for every prime `p`. -/
theorem isEverywhereLocallySoluble_rat_iff {f : BinaryQuartic ℚ} :
    IsEverywhereLocallySoluble f ↔
      IsSoluble (((↑) : ℚ → ℝ) ∘ f) ∧
        ∀ (p : ℕ) [Fact p.Prime], IsSoluble (((↑) : ℚ → ℚ_[p]) ∘ f) := by
  rw [isEverywhereLocallySoluble_iff, and_comm]
  congr! 1
  · rw [Unique.forall_iff, Unique.default_eq Rat.infinitePlace]
    exact isSoluble_comp_ratCast_iff
      (InfinitePlace.Completion.ringEquivRealOfIsReal Rat.isReal_infinitePlace) _ f
  · constructor
    · intro h p _
      exact (isSoluble_comp_ratCast_iff
        (Padic.adicCompletionEquiv (𝓞 ℚ) ⟨p, Fact.out⟩).symm.toAlgEquiv.toRingEquiv _ f).mp (h _)
    · intro h v
      have : Fact (Rat.HeightOneSpectrum.primesEquiv v : ℕ).Prime :=
        ⟨(Rat.HeightOneSpectrum.primesEquiv v).prop⟩
      exact (isSoluble_comp_ratCast_iff
        (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v).toAlgEquiv.toRingEquiv _ f).mpr (h _)

/-- An integral binary quartic form is locally soluble, that is, its rational form is
everywhere locally soluble, exactly when it is soluble over `ℝ` and over `ℚ_p` for every
prime `p`. -/
theorem isEverywhereLocallySoluble_intCast_iff {f : BinaryQuartic ℤ} :
    IsEverywhereLocallySoluble (((↑) : ℤ → ℚ) ∘ f) ↔
      IsSoluble (((↑) : ℤ → ℝ) ∘ f) ∧
        ∀ (p : ℕ) [Fact p.Prime], IsSoluble (((↑) : ℤ → ℚ_[p]) ∘ f) := by
  simp only [isEverywhereLocallySoluble_rat_iff, Function.comp_def, Rat.cast_intCast]

end Rat

end TauCeti.BinaryQuartic
