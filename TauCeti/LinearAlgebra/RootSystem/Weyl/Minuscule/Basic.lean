/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Weyl.WeightOrbitSum
import TauCeti.LinearAlgebra.RootSystem.Finite.CanonicalBilinear
import TauCeti.LinearAlgebra.RootSystem.FundamentalDomain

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

/-- If `⟨x, α^∨⟩ < ⟨y, α^∨⟩` for minuscule weights `x` and `y`, then `α` can be subtracted from
`y - x` by moving the weights inside their Weyl orbits. -/
private theorem IsMinuscule.exists_sub_eq_sub_sub_root {y : M} (hx : P.IsMinuscule x)
    (hy : P.IsMinuscule y) {i : ι} (h : 0 < P.coroot' i (y - x)) :
    ∃ x' ∈ MulAction.orbit P.weylGroup x, ∃ y' ∈ MulAction.orbit P.weylGroup y,
      y' - x' = y - x - P.root i := by
  have hx' := abs_le.mp (isMinuscule_iff.mp hx i)
  have hy' := abs_le.mp (isMinuscule_iff.mp hy i)
  rw [map_sub] at h
  have hs (z : M) : weylGroup.ofIdx P i • z = z - P.coroot' i z • P.root i := by
    rw [weylGroup.ofIdx_smul, Equiv.reflection_smul, reflection_apply]
  -- Either `⟨y, α^∨⟩ = 1` or `⟨x, α^∨⟩ = -1`; the reflection moves that weight by `α`.
  obtain h1 | h1 : P.coroot' i y = 1 ∨ P.coroot' i x = -1 := by omega
  · refine ⟨x, MulAction.mem_orbit_self x, _, MulAction.mem_orbit y (weylGroup.ofIdx P i), ?_⟩
    rw [hs, h1, one_smul, sub_right_comm]
  · refine ⟨_, MulAction.mem_orbit x (weylGroup.ofIdx P i), y, MulAction.mem_orbit_self y, ?_⟩
    rw [hs, h1, neg_one_smul, sub_neg_eq_add, sub_add_eq_sub_sub]

/-- **The Weyl orbits of minuscule weights are their classes modulo the root lattice**: two
minuscule weights are conjugate under the Weyl group if and only if their difference lies in the
root lattice. -/
theorem IsMinuscule.mem_orbit_iff_sub_mem_rootSpan [Finite ι] {y : M}
    (hx : P.IsMinuscule x) (hy : P.IsMinuscule y) :
    y ∈ MulAction.orbit P.weylGroup x ↔ y - x ∈ P.rootSpan ℤ := by
  classical
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨w, rfl⟩
    exact weylGroup.smul_sub_mem_rootSpan w x
  have := Fintype.ofFinite ι
  obtain ⟨f, hf⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp h
  -- Induction on the sum of the absolute values of the coefficients of `y - x`.
  induction hn : ∑ i, (f i).natAbs using Nat.strong_induction_on generalizing x y f with
  | _ n ih =>
  by_cases h0 : y - x = 0
  · rw [sub_eq_zero.mp h0]
    exact MulAction.mem_orbit_self x
  obtain ⟨i, hi⟩ : ∃ i, 0 < f i * P.coroot' i (y - x) := by
    by_contra! hle
    refine h0 (hf ▸ P.sum_smul_root_eq_zero_of_forall_mul_coroot'_nonpos fun i _ ↦ ?_)
    rw [hf]
    exact hle i
  -- Changing the coefficient of `αᵢ` by one towards `0` makes the sum smaller.
  have key {x' y' : M} (hx' : x' ∈ MulAction.orbit P.weylGroup x)
      (hy' : y' ∈ MulAction.orbit P.weylGroup y) (c : ℤ) (hc : (f i - c).natAbs < (f i).natAbs)
      (hxy : y' - x' = y - x - c • P.root i) : y ∈ MulAction.orbit P.weylGroup x := by
    have hsum : ∑ j, (f - Pi.single i c : ι → ℤ) j • P.root j = y' - x' := by
      simp [sub_smul, Finset.sum_sub_distrib, hf, hxy, Pi.single_apply, ite_smul]
    have hlt : ∑ j, ((f - Pi.single i c : ι → ℤ) j).natAbs < n := by
      rw [← hn]
      refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨i, Finset.mem_univ i, by simpa using hc⟩
      obtain rfl | hj := eq_or_ne j i
      · simpa using hc.le
      · simp [hj]
    have h' := ih _ hlt (hx.of_mem_orbit hx') (hy.of_mem_orbit hy')
      (hsum ▸ sum_mem fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)) _ hsum rfl
    rw [← MulAction.orbit_eq_iff] at h' hx' hy' ⊢
    rw [← hy', h', hx']
  obtain ⟨hfi, hpos⟩ | ⟨hfi, hneg⟩ := pos_and_pos_or_neg_and_neg_of_mul_pos hi
  · obtain ⟨x', hx', y', hy', hxy⟩ := hx.exists_sub_eq_sub_sub_root hy hpos
    exact key hx' hy' 1 (by omega) (by rw [hxy, one_smul])
  · rw [← neg_pos, ← map_neg, neg_sub] at hneg
    obtain ⟨y', hy', x', hx', hxy⟩ := hy.exists_sub_eq_sub_sub_root hx hneg
    refine key hx' hy' (-1) (by omega) ?_
    rw [← neg_sub x' y', hxy]
    module

end RootPairing
