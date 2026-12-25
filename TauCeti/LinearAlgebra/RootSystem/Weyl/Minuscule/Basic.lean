/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Weyl.WeightOrbitSum

/-!
# Minuscule weights of a root datum

Let `P` be a root datum, a root pairing over `ℤ`, with weight lattice `M` and Weyl group `W`. A
weight `x` is **minuscule** when it pairs with every coroot to `-1`, `0` or `1`
(`RootPairing.IsMinuscule`). The Weyl translates of a minuscule weight are minuscule
(`RootPairing.IsMinuscule.smul`).

For a base `b` of `P`, a dominant weight `λ` and a minuscule weight `ν`, the weight `λ + ν` is
dominant or pairs to `-1` with a simple coroot
(`RootPairing.IsMinuscule.add_mem_dominantChamber_or`). This is the combinatorial input to the
Pieri formula of `TauCeti.LinearAlgebra.RootSystem.Weyl.Minuscule.Pieri`.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras*, Chapters 7–9, Ch. VIII, §7, no. 3.
-/

public section

namespace RootPairing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}

variable (P) in
/-- A weight is **minuscule** when it pairs with every coroot to a value between `-1` and `1`. The
weight `0`, and every weight killed by all coroots, is minuscule. -/
def IsMinuscule (x : M) : Prop := ∀ i, |P.coroot' i x| ≤ 1

variable {b : P.Base} {x lam : M}

/-- The defining property of a minuscule weight. -/
theorem isMinuscule_iff : P.IsMinuscule x ↔ ∀ i, |P.coroot' i x| ≤ 1 := Iff.rfl

/-- The zero weight is minuscule. -/
@[simp]
theorem isMinuscule_zero : P.IsMinuscule (0 : M) := fun i ↦ by simp

/-- The Weyl translates of a minuscule weight are minuscule. -/
theorem IsMinuscule.smul (hx : P.IsMinuscule x) (w : P.weylGroup) : P.IsMinuscule (w • x) :=
  fun i ↦ by
    rw [← coroot'_weylGroupToPerm_smul P w⁻¹ i (w • x), inv_smul_smul]
    exact hx _

/-- The weights in the orbit of a minuscule weight are minuscule. -/
theorem IsMinuscule.of_mem_weylWeightOrbit [Finite P.weylGroup] (hx : P.IsMinuscule x) {y : M}
    (hy : y ∈ P.weylWeightOrbit x) : P.IsMinuscule y := by
  obtain ⟨w, rfl⟩ := mem_weylWeightOrbit.mp hy
  exact hx.smul w

/-- **A dominant weight plus a minuscule weight is dominant, or pairs to `-1` with a simple
coroot.** -/
theorem IsMinuscule.add_mem_dominantChamber_or (hx : P.IsMinuscule x)
    (hlam : lam ∈ dominantChamber P b) :
    lam + x ∈ dominantChamber P b ∨ ∃ i ∈ b.support, P.coroot' i (lam + x) = -1 := by
  refine or_iff_not_imp_left.mpr fun h ↦ ?_
  obtain ⟨i, hi, hlt⟩ : ∃ i ∈ b.support, P.coroot' i (lam + x) < 0 := by
    simpa only [mem_dominantChamber, not_forall, not_le, exists_prop] using h
  refine ⟨i, hi, ?_⟩
  have h1 := (mem_dominantChamber P b lam).mp hlam i hi
  have h2 := abs_le.mp (hx i)
  rw [map_add] at hlt ⊢
  omega

end RootPairing
