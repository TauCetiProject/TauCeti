/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Relrank
public import TauCeti.Algebra.Group.PowerClassGroup.Basic
public import TauCeti.FieldTheory.GaloisCohomology.KalethaGroup.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.ExplicitFunctoriality
public import TauCeti.RingTheory.Norm.Units

import TauCeti.FieldTheory.Galois.FiniteIndex
import TauCeti.FieldTheory.GaloisCohomology.Kummer.RelativeTrace
import TauCeti.RepresentationTheory.Homological.ContCohomology.Coinduced.Trace.Vanishing
import TauCeti.RepresentationTheory.Homological.ContCohomology.InverseLimit.Degree.One

/-!
# A criterion for the vanishing of the first cohomology of Kaletha's group

Let `F` be a field with absolute Galois group `Γ` and let `u = lim u_{E/F,n}` be Kaletha's
profinite group, with `u_{E/F,n} = Res_{E/F} μ_n / μ_n`. This file proves that `H¹(Γ, u) = 0`
if, for every `n` invertible in `F`, every finite Galois extension `E / F`

* has a finite Galois extension `L / F` containing `E` with `n ∣ [L : E]`, and
* has a finite Galois extension `L / F` containing `E` with `N_{L/E}(Lˣ) ⊆ (Eˣ)ⁿ`.

Nonarchimedean local fields satisfy both conditions.

## Outline of the proof

Since `u` is profinite, a class in `H¹(Γ, u)` is zero when its image in every `H¹(Γ, u_{E/F,n})`
is. So it suffices to find, for each `(E, n)`, a transition map to `u_{E/F,n}` that is zero on
`H¹(Γ, -)`. Take extensions `E ⊆ E' ⊆ E''` such that the norms from `E'` to `E` are `n`-th powers
and `n` divides `[E'' : E']`. The connecting map to `H²(Γ, μ_n)` turns the transition map
`u_{E''/F,n} → u_{E'/F,n}` into multiplication by `[E'' : E']`, which is zero. So the image of
`H¹(Γ, u_{E''/F,n})` in `H¹(Γ, u_{E'/F,n})` comes from `H¹(Γ, Res_{E'/F} μ_n) = E'ˣ ⧸ (E'ˣ)ⁿ`, on
which the norm to `Eˣ ⧸ (Eˣ)ⁿ` is zero.

## Main results

* `TauCeti.KalethaGroup.explicitCoeff1_transition_eq_zero`: a transition map that is zero on
  `H¹(Γ, -)`.
* `TauCeti.KalethaGroup.subsingleton_H1_of_forall_exists`: the criterion.

## References

* T. Kaletha, *Rigid inner forms of real and p-adic groups*, §3.1. Theorem 3.1 there states the
  vanishing for local fields of characteristic zero; the argument here is a direct one.
-/

public section

namespace TauCeti.KalethaGroup

open ContCohomology _root_.IntermediateField

variable {F : Type*} [Field F]

/-- **A transition map that is zero on `H¹`**: for indices `(E, l) ≤ (E', m) ≤ (E'', n)`, if `m`
divides `[E'' : E']` and every norm from `E'` to `E` is an `l`-th power, then the transition map
`u_{E''/F,n} → u_{E/F,l}` is zero on `H¹(Γ, -)`. -/
theorem explicitCoeff1_transition_eq_zero {i j k : Index F} (hij : i ≤ j) (hjk : j ≤ k)
    (hdeg : j.exponent ∣ j.field.toIntermediateField.relfinrank k.field.toIntermediateField)
    (hnorm : normGroup i.field.toIntermediateField (extendScalars
      ((FiniteGaloisIntermediateField.le_iff _ _).1 hij.1)) ≤
        powerSubgroup i.field.toIntermediateFieldˣ i.exponent)
    (x : H1 (AbsoluteGaloisGroup F) (Level k)) :
    explicitCoeff1 _ _ (transition (F := F) (hij.trans hjk)) continuous_of_discreteTopology x =
      0 := by
  have hidx := hdeg.trans (relIndex_fixingSubgroup_eq_relfinrank
    ((FiniteGaloisIntermediateField.le_iff _ _).1 hjk.1)).symm.dvd
  have hpow : kummerCoeffPow F (hij.trans hjk).2 =
      (kummerCoeffPow F hij.2).comp (kummerCoeffPow F hjk.2) :=
    DistribMulActionHom.ext fun z => (kummerCoeffPow_kummerCoeffPow hij.2 hjk.2 z).symm
  simp only [transition_eq_relativeTrace, hpow]
  refine explicitCoeff1_relativeTrace_comp_eq_zero (Index.subgroup_le hjk) (Index.subgroup_le hij)
    _ _ (fun m => ?_) (explicitCoeff1_relativeTrace_kummerCoeff_eq_zero
      i.natCast_exponent_ne_zero.isUnit _ hnorm) x
  obtain ⟨c, hc⟩ := hidx
  rw [hc, mul_comm, mul_nsmul, nsmul_additive_rootsOfUnity_eq_zero]

/-- **A criterion for `H¹(Γ, u) = 0`**: it suffices that for every `n` invertible in `F`, every
finite Galois extension `E / F` inside `Fˢ` has an overfield `L`, finite Galois over `F`, with
`n ∣ [L : E]`, and one with `N_{L/E}(Lˣ) ⊆ (Eˣ)ⁿ`. -/
theorem subsingleton_H1_of_forall_exists
    (hdeg : ∀ n : ℕ, (n : F) ≠ 0 → ∀ E : FiniteGaloisIntermediateField F (SeparableClosure F),
      ∃ L, E ≤ L ∧ n ∣ E.toIntermediateField.relfinrank L.toIntermediateField)
    (hnorm : ∀ n : ℕ, (n : F) ≠ 0 → ∀ E : FiniteGaloisIntermediateField F (SeparableClosure F),
      ∃ (L : FiniteGaloisIntermediateField F (SeparableClosure F))
        (h : E.toIntermediateField ≤ L.toIntermediateField),
        normGroup E.toIntermediateField (extendScalars h) ≤
          powerSubgroup E.toIntermediateFieldˣ n) :
    Subsingleton (H1 (AbsoluteGaloisGroup F) (KalethaGroup F)) := by
  refine subsingleton_H1_of_forall_exists_explicitCoeff1_eq_zero (fun i : Index F => proj i)
    continuous_proj proj_surjective (fun i j => ?_) (fun u hu => KalethaGroup.ext fun i => ?_)
    fun i => ?_
  · obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
    have hker {l : Index F} (h : l ≤ k) (u : KalethaGroup F) (hu : proj k u = 0) :
        proj l u = 0 := by
      rw [← transition_proj h, hu, map_zero]
    exact ⟨k, hker hik, hker hjk⟩
  · rw [hu, map_zero]
  · have hi := i.natCast_exponent_ne_zero
    obtain ⟨E₁, h₁, hE₁⟩ := hnorm i.exponent hi i.field
    obtain ⟨E₂, h₂, hE₂⟩ := hdeg i.exponent hi E₁
    have hij : i ≤ ⟨E₁, i.exponent, hi⟩ :=
      ⟨(FiniteGaloisIntermediateField.le_iff _ _).2 h₁, dvd_rfl⟩
    have hjk : (⟨E₁, i.exponent, hi⟩ : Index F) ≤ ⟨E₂, i.exponent, hi⟩ := ⟨h₂, dvd_rfl⟩
    exact ⟨_, transition (F := F) (hij.trans hjk), continuous_of_discreteTopology,
      transition_proj _, explicitCoeff1_transition_eq_zero hij hjk hE₂ hE₁⟩

end TauCeti.KalethaGroup
