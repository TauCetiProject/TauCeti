/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Weyl.WeightOrbitSum
import TauCeti.LinearAlgebra.RootSystem.Indivisible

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

/-- **Two weights of a minuscule orbit that differ by a root**: for `y` in the Weyl orbit of a
minuscule weight, `y + αᵢ` lies in the same orbit exactly when `⟨y, αᵢ^∨⟩ = -1`. -/
theorem IsMinuscule.add_root_mem_orbit_weylGroup_iff (hx : P.IsMinuscule x) {y : M}
    (hy : y ∈ MulAction.orbit P.weylGroup x) {i : ι} :
    y + P.root i ∈ MulAction.orbit P.weylGroup x ↔ P.coroot' i y = -1 := by
  refine ⟨fun h ↦ ?_, add_root_mem_orbit_weylGroup hy⟩
  obtain ⟨v, rfl⟩ := hy
  obtain ⟨w, hw : w • x = v • x + P.root i⟩ := h
  have h1 := (abs_le.mp (hx.smul v i)).1
  have h2 := (abs_le.mp (hx.smul w i)).2
  rw [hw, map_add, root_coroot'_eq_pairing, pairing_same] at h2
  exact le_antisymm (by linarith) h1

/-- **Induction on the Weyl orbit of a dominant minuscule weight.** A property of weights that holds
for the dominant minuscule weight `x`, and that passes from `y + αᵢ` to `y` whenever `αᵢ` is a
simple root with `⟨y, αᵢ^∨⟩ = -1`, holds on the whole Weyl orbit of `x`: every weight of the orbit
is raised to `x` by adding simple roots, without leaving the orbit. -/
@[elab_as_elim]
theorem IsMinuscule.orbit_induction [Finite ι] (hx : P.IsMinuscule x)
    (hdom : x ∈ dominantChamber P b) {p : M → Prop} (self : p x)
    (raise : ∀ y ∈ MulAction.orbit P.weylGroup x, ∀ i ∈ b.support, P.coroot' i y = -1 →
      p (y + P.root i) → p y) {y : M} (hy : y ∈ MulAction.orbit P.weylGroup x) : p y := by
  have := b.isReduced
  have := P.finite_weylGroup_of_base b
  have : Finite (MulAction.orbit P.weylGroup x) := Finite.finite_mulAction_orbit x
  -- Raising increases the sum of the values on the positive coroots, and the orbit is finite.
  let r (u v : MulAction.orbit P.weylGroup x) : Prop :=
    posCorootSum P b (v : M) < posCorootSum P b (u : M)
  have : IsTrans _ r := ⟨fun _ _ _ h₁ h₂ ↦ h₂.trans h₁⟩
  have : Std.Irrefl r := ⟨fun _ ↦ lt_irrefl _⟩
  have hwf : WellFounded r := Finite.wellFounded_of_trans_of_irrefl r
  suffices h : ∀ u : MulAction.orbit P.weylGroup x, p u from h ⟨y, hy⟩
  intro u
  induction u using hwf.induction with
  | _ u ih =>
  obtain ⟨u, hu⟩ := u
  by_cases hud : u ∈ dominantChamber P b
  · -- The only dominant weight of the orbit is `x`.
    have hux : u = x := subsingleton_orbit_inter_dominantChamber P b x ⟨hu, hud⟩
      ⟨MulAction.mem_orbit_self x, hdom⟩
    exact hux ▸ self
  obtain ⟨i, hi, hlt⟩ : ∃ i ∈ b.support, P.coroot' i u < 0 := by
    simpa only [mem_dominantChamber, not_forall, not_le, exists_prop] using hud
  obtain ⟨w, rfl⟩ := hu
  have hi1 : P.coroot' i (w • x) = -1 :=
    le_antisymm (Int.le_sub_one_of_lt hlt) (abs_le.mp (hx.smul w i)).1
  have hsum : posCorootSum P b (w • x) < posCorootSum P b (w • x + P.root i) := by
    have h := posCorootSum_reflection P b hi (w • x)
    rw [reflection_apply, hi1, neg_one_smul, sub_neg_eq_add] at h
    omega
  exact raise _ ⟨w, rfl⟩ i hi hi1 (ih ⟨_, add_root_mem_orbit_weylGroup ⟨w, rfl⟩ hi1⟩ hsum)

/-- **The second largest value of a dominant coweight on a minuscule orbit**: let `x` be a dominant
minuscule weight and `c` a dominant coweight. For every weight `y ≠ x` in the Weyl orbit of `x`,
there is a simple root `αᵢ` with `⟨x, αᵢ^∨⟩ = 1` and `⟨y, c⟩ ≤ ⟨x - αᵢ, c⟩`. -/
theorem IsMinuscule.exists_toLinearMap_le_sub_of_mem_orbit_of_ne [Finite ι] (hx : P.IsMinuscule x)
    (hdom : x ∈ dominantChamber P b) {c : N} (hc : c ∈ dominantChamber P.flip b.flip) {y : M}
    (hy : y ∈ MulAction.orbit P.weylGroup x) (hyx : y ≠ x) :
    ∃ i ∈ b.support, P.coroot' i x = 1 ∧
      P.toLinearMap y c ≤ P.toLinearMap x c - P.root' i c := by
  revert hyx
  refine hx.orbit_induction hdom (absurd rfl) (fun y _ i hi hyi ih _ ↦ ?_) hy
  have hadd : P.toLinearMap (y + P.root i) c = P.toLinearMap y c + P.root' i c := by
    rw [map_add, LinearMap.add_apply]
  by_cases h : y + P.root i = x
  · refine ⟨i, hi, ?_, by rw [← h, hadd, add_sub_cancel_right]⟩
    rw [← h, map_add, hyi, root_coroot'_eq_pairing, pairing_same]
    norm_num
  · obtain ⟨j, hj, hj1, hle⟩ := ih h
    exact ⟨j, hj, hj1, (le_add_of_nonneg_right ((mem_dominantChamber _ _ _).mp hc i hi)).trans
      (hadd ▸ hle)⟩

end RootPairing
