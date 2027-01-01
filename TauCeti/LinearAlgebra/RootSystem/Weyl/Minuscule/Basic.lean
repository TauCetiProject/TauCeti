/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Weyl.WeightOrbitSum
import TauCeti.LinearAlgebra.RootSystem.CoweightLattice
import TauCeti.LinearAlgebra.RootSystem.FundamentalDomain
import TauCeti.LinearAlgebra.RootSystem.RootSpan

/-!
# Minuscule weights of a root datum

Let `P` be a root datum, a root pairing over `ℤ`, with weight lattice `M` and Weyl group `W`. A
weight `x` is **minuscule** when it pairs with every coroot to `-1`, `0` or `1`
(`RootPairing.IsMinuscule`). The Weyl translates of a minuscule weight are minuscule
(`RootPairing.IsMinuscule.smul`). If a weight of the orbit of `x` pairs to `-1` with the coroot of
`α`, then adding `α` stays in the orbit, and every weight of the orbit of a dominant minuscule
weight is raised to it in this way by simple roots (`RootPairing.IsMinuscule.orbit_induction`). So
the value of a dominant coweight at any other weight of the orbit is at most its value at `x - αᵢ`
for some simple root `αᵢ` with `⟨x, αᵢ^∨⟩ = 1`
(`RootPairing.IsMinuscule.exists_toLinearMap_le_sub_of_mem_orbit_of_ne`).

Two minuscule weights are in one Weyl orbit exactly when they are in one coset of the root lattice
(`RootPairing.IsMinuscule.mem_orbit_iff_sub_mem_rootSpan`).

For a base `b` of `P`, a dominant weight `λ` and a minuscule weight `ν`, the weight `λ + ν` is
dominant or pairs to `-1` with a simple coroot
(`RootPairing.IsMinuscule.add_mem_dominantChamber_or`). This is the combinatorial input to the
Pieri formula of `TauCeti.LinearAlgebra.RootSystem.Weyl.Minuscule.Pieri`.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras*, Chapters 7–9, Ch. VIII, §7, no. 3.
-/

public section

open TauCeti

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

/-- The weights in the Weyl orbit of a minuscule weight are minuscule. -/
theorem IsMinuscule.of_mem_orbit (hx : P.IsMinuscule x) {y : M}
    (hy : y ∈ MulAction.orbit P.weylGroup x) : P.IsMinuscule y := by
  obtain ⟨w, rfl⟩ := hy
  exact hx.smul w

/-- The weights in the orbit of a minuscule weight, as a finite set, are minuscule. -/
theorem IsMinuscule.of_mem_weylWeightOrbit [Finite P.weylGroup] (hx : P.IsMinuscule x) {y : M}
    (hy : y ∈ P.weylWeightOrbit x) : P.IsMinuscule y :=
  hx.of_mem_orbit (mem_weylWeightOrbit.mp hy)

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

/-- **Induction on the Weyl orbit of a dominant minuscule weight.** A property of weights that holds
for the dominant minuscule weight `x`, and that passes from `y + αᵢ` to `y` whenever `αᵢ` is a
simple root with `⟨y, αᵢ^∨⟩ = -1`, holds on the whole Weyl orbit of `x`: every weight of the orbit
is raised to `x` by adding simple roots, without leaving the orbit. For a dominant weight that need
not be minuscule, see `RootPairing.orbit_weylGroup_induction`. -/
@[elab_as_elim]
theorem IsMinuscule.orbit_induction [Finite ι] (hx : P.IsMinuscule x)
    (hdom : x ∈ dominantChamber P b) {p : M → Prop} (self : p x)
    (raise : ∀ y ∈ MulAction.orbit P.weylGroup x, ∀ i ∈ b.support, P.coroot' i y = -1 →
      p (y + P.root i) → p y) {y : M} (hy : y ∈ MulAction.orbit P.weylGroup x) : p y := by
  refine P.orbit_weylGroup_induction b hdom self (fun y hy i hi hneg ih ↦ ?_) hy
  have hyi : P.coroot' i y = -1 :=
    le_antisymm (Int.le_sub_one_of_lt hneg) (abs_le.mp (hx.of_mem_orbit hy i)).1
  rw [reflection_apply, hyi, neg_one_smul, sub_neg_eq_add] at ih
  exact raise y hy i hi hyi ih

/-- **The second largest value of a dominant coweight on a minuscule orbit**: let `x` be a dominant
minuscule weight and `c` a dominant coweight. For every weight `y ≠ x` in the Weyl orbit of `x`,
there is a simple root `αᵢ` with `⟨x, αᵢ^∨⟩ = 1` and `⟨y, c⟩ ≤ ⟨x - αᵢ, c⟩`. -/
theorem IsMinuscule.exists_toLinearMap_le_sub_of_mem_orbit_of_ne [Finite ι] (hx : P.IsMinuscule x)
    (hdom : x ∈ dominantChamber P b) {c : N} (hc : c ∈ dominantChamber P.flip b.flip) {y : M}
    (hy : y ∈ MulAction.orbit P.weylGroup x) (hyx : y ≠ x) :
    ∃ i ∈ b.support, P.coroot' i x = 1 ∧
      P.toLinearMap y c ≤ P.toLinearMap x c - P.root' i c := by
  obtain ⟨i, hi, hpos, hle⟩ :=
    P.exists_toLinearMap_le_reflection_of_mem_orbit_of_ne b hdom hc hy hyx
  have hxi : P.coroot' i x = 1 := le_antisymm (abs_le.mp (hx i)).2 hpos
  refine ⟨i, hi, hxi, ?_⟩
  rwa [reflection_apply, hxi, one_smul, map_sub, LinearMap.sub_apply] at hle

/-- **The Weyl orbits of minuscule weights are their classes modulo the root lattice**: two
minuscule weights are conjugate under the Weyl group if and only if their difference lies in the
root lattice. -/
theorem IsMinuscule.mem_orbit_iff_sub_mem_rootSpan [Finite ι] {y : M}
    (hx : P.IsMinuscule x) (hy : P.IsMinuscule y) :
    y ∈ MulAction.orbit P.weylGroup x ↔ y - x ∈ P.rootSpan ℤ := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨w, rfl⟩
    exact weylGroup.smul_sub_mem_rootSpan w x
  have := Fintype.ofFinite ι
  -- Choose the weight `z = w • x` in the orbit of `x` that is nearest to `y` for the root form.
  let q (w : P.weylGroup) : ℕ := (P.RootForm (y - w • x) (y - w • x)).toNat
  obtain ⟨w, hw⟩ : ∃ w, ∀ w', q w ≤ q w' := ⟨_, fun w' ↦ Function.argmin_le q w'⟩
  refine ⟨w, (sub_eq_zero.mp ?_).symm⟩
  have hmem : y - w • x ∈ P.flip.corootSpan ℤ := by
    rw [← rootSpan_flip, flip_flip, ← sub_sub_sub_cancel_right y (w • x) x]
    exact sub_mem h (weylGroup.smul_sub_mem_rootSpan w x)
  -- As `y - z` is in the root lattice, it is zero once every coroot is `-1`, `0` or `1` on it.
  refine P.flip.eq_zero_of_mem_corootSpan_of_forall_abs_root'_lt_two hmem fun i ↦ ?_
  rw [flip_root', map_sub]
  -- The reflection in `αᵢ` does not move `z` nearer to `y`, so `⟨y, αᵢ^∨⟩ ⟨z, αᵢ^∨⟩ ≥ 0`.
  have hsign : 0 ≤ P.coroot' i y * P.coroot' i (w • x) := by
    have hle := hw (weylGroup.ofIdx P i * w)
    rw [Int.toNat_le, Int.toNat_of_nonneg (P.zero_le_rootForm _), mul_smul, weylGroup.ofIdx_smul,
      Equiv.reflection_smul, reflection_apply, ← sub_add] at hle
    have hroot := P.rootForm_root_self_mul_coroot' i (y - w • x)
    have hsymm := P.rootForm_symmetric.eq (P.root i) (y - w • x)
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      RingHom.id_apply] at hle hsymm
    rw [map_sub] at hroot
    refine nonneg_of_mul_nonneg_right (a := P.RootForm (P.root i) (P.root i)) ?_
      (P.zero_lt_rootForm_root_root_iff.mpr (by simp))
    linear_combination hle + P.coroot' i (w • x) * (-hroot - hsymm)
  have hy' := abs_le.mp (hy i)
  have hx' := abs_le.mp (hx.smul w i)
  rw [abs_lt]
  constructor <;> nlinarith

end RootPairing
