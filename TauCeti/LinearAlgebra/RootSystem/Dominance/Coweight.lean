/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Dominance
import TauCeti.Geometry.Convex.Cone.FiniteDuality

/-!
# Cone dominance in simple-root coordinates and through coweights

Cone dominance `x ≤ y` (`RootPairing.rootConeLE`) says that `y - x` is a nonnegative combination
of the simple roots `αᵢ`. This file gives two tests for it.

In coordinates: as the simple roots are linearly independent, `∑ᵢ dᵢ αᵢ ≥ 0` exactly when every
coefficient `dᵢ` is nonnegative, so a negative coefficient is not made up for by the others. For
distinct simple roots `αᵢ` and `αⱼ`, the weight `-αᵢ + 10 αⱼ` is not `≥ 0`.

Through coweights: a coweight `c` nonnegative on the simple roots is monotone for cone dominance
(`RootPairing.toLinearMap_apply_le_of_rootConeLE`), and over an ordered field these coweights
detect the order: `x ≤ y` exactly when `⟨x, c⟩ ≤ ⟨y, c⟩` for all of them. This is Farkas' lemma
for the finitely generated cone of the simple roots, whose separating linear forms are pairings
with coweights because the root pairing is perfect. A coweight vanishing on the simple roots is
such a coweight along with its negative, so comparable weights have the same pairing with it:
weights with different central components are incomparable, whatever their values on the
coroots.

## Main results

* `RootPairing.toLinearMap_apply_eq_of_rootConeLE`: comparable weights have the same pairing with
  every coweight vanishing on the simple roots.
* `RootPairing.rootConeLE_iff_forall_toLinearMap_apply_le`: over an ordered field, cone dominance
  is detected by the coweights nonnegative on the simple roots.
* `RootPairing.rootConeLE_zero_sum_smul_root_iff`: `∑ᵢ dᵢ αᵢ ≥ 0` exactly when every `dᵢ ≥ 0`.
* `RootPairing.not_rootConeLE_zero_smul_root_add_smul_root`: for distinct simple roots and
  `a < 0`, the weight `a αᵢ + t αⱼ` is not `≥ 0`, and
  `RootPairing.not_rootConeLE_zero_neg_root_add_ten_smul_root`: nor is `-αᵢ + 10 αⱼ`.

## References

* G. Boxer and V. Pilloni, *Higher Coleman theory*, §5.9, where slopes are compared in cone
  dominance.
-/

public section

namespace RootPairing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]

section Cone

variable {R : Type*} [CommRing R] [PartialOrder R] [IsOrderedRing R] [Module R M] [Module R N]
  (P : RootPairing ι R M N) (b : P.Base)

/-- **Comparable weights have the same central component**: if `x ≤ y` in cone dominance, then
`⟨x, c⟩ = ⟨y, c⟩` for every coweight `c` vanishing on the simple roots, since `c` and `-c` are
both nonnegative on them. -/
theorem toLinearMap_apply_eq_of_rootConeLE {x y : M} (h : P.rootConeLE b x y) {c : N}
    (hc : ∀ i ∈ b.support, P.root' i c = 0) : P.toLinearMap x c = P.toLinearMap y c := by
  refine le_antisymm (P.toLinearMap_apply_le_of_rootConeLE b h fun i hi ↦ (hc i hi).ge) ?_
  simpa using P.toLinearMap_apply_le_of_rootConeLE b h (c := -c) fun i hi ↦ by simp [hc i hi]

/-- **Cone dominance in simple-root coordinates**: `∑ᵢ dᵢ αᵢ ≥ 0` exactly when every coefficient
`dᵢ` is nonnegative, as the simple roots are linearly independent. -/
theorem rootConeLE_zero_sum_smul_root_iff (d : ι → R) :
    P.rootConeLE b 0 (∑ i ∈ b.support, d i • P.root i) ↔ ∀ i ∈ b.support, 0 ≤ d i := by
  refine ⟨fun h ↦ ?_, fun hd ↦ (P.rootConeLE_iff_exists_nonneg b).2 ⟨d, hd, sub_zero _⟩⟩
  obtain ⟨c, hc, hdc⟩ := (P.rootConeLE_iff_exists_nonneg b).1 h
  rw [sub_zero] at hdc
  -- The two expansions of the same weight in the simple roots have the same coefficients.
  have heq := (linearIndepOn_iff'.mp b.linearIndepOn_root) b.support (d - c) subset_rfl
    (by simp [sub_smul, Finset.sum_sub_distrib, hdc])
  exact fun i hi ↦ (hc i hi).trans (sub_eq_zero.mp (heq i hi)).ge

/-- **A negative simple-root coordinate is not made up for by another one**: for distinct simple
roots `αᵢ` and `αⱼ` and `a < 0`, the weight `a αᵢ + t αⱼ` is not `≥ 0`, however large `t` is. -/
theorem not_rootConeLE_zero_smul_root_add_smul_root {i j : ι} (hi : i ∈ b.support)
    (hj : j ∈ b.support) (hij : i ≠ j) {a : R} (ha : a < 0) (t : R) :
    ¬ P.rootConeLE b 0 (a • P.root i + t • P.root j) := by
  classical
  have h : a • P.root i + t • P.root j =
      ∑ l ∈ b.support, (Pi.single i a + Pi.single j t : ι → R) l • P.root l := by
    simp [add_smul, Finset.sum_add_distrib, Pi.single_apply, hi, hj]
  rw [h, rootConeLE_zero_sum_smul_root_iff]
  intro hd
  have hi' := hd i hi
  simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij, add_zero] at hi'
  exact (ha.trans_le hi').false

/-- **`-αᵢ + 10 αⱼ` is not `≥ 0`** for distinct simple roots `αᵢ` and `αⱼ`: its coefficient sum is
positive, but its coordinate along `αᵢ` is negative. -/
theorem not_rootConeLE_zero_neg_root_add_ten_smul_root {i j : ι} (hi : i ∈ b.support)
    (hj : j ∈ b.support) (hij : i ≠ j) : ¬ P.rootConeLE b 0 (-P.root i + 10 • P.root j) := by
  -- Two distinct roots make `M`, and so `R`, nontrivial, so that `-1 < 0`.
  have : Nontrivial M := nontrivial_of_ne _ _ (P.root.injective.ne hij)
  have : Nontrivial R := Module.nontrivial R M
  rw [← neg_one_smul R (P.root i), ← ofNat_smul_eq_nsmul R 10]
  exact P.not_rootConeLE_zero_smul_root_add_smul_root b hi hj hij (neg_lt_zero.2 one_pos) _

end Cone

section ConeField

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Module K M] [Module K N]
  (P : RootPairing ι K M N) (b : P.Base)

/-- **Cone dominance is detected by the coweights nonnegative on the simple roots**: over an
ordered field, `x ≤ y` exactly when `⟨x, c⟩ ≤ ⟨y, c⟩` for every coweight `c` with `⟨αᵢ, c⟩ ≥ 0`
for all simple roots `αᵢ`. These coweights include those vanishing on the simple roots and their
negatives, so the condition includes the equality of the pairings with these, the central
components. -/
theorem rootConeLE_iff_forall_toLinearMap_apply_le {x y : M} :
    P.rootConeLE b x y ↔
      ∀ c : N, (∀ i ∈ b.support, 0 ≤ P.root' i c) → P.toLinearMap x c ≤ P.toLinearMap y c := by
  refine ⟨fun h c hc ↦ P.toLinearMap_apply_le_of_rootConeLE b h hc, fun h ↦ ?_⟩
  rw [rootConeLE_iff_sub_mem_hull]
  by_contra hxy
  obtain ⟨f, hf, hlt⟩ := Submodule.FG.exists_cone_dual_nonneg_and_lt_zero
    (Submodule.fg_span ((b.support.finite_toSet).image P.root)) hxy
  -- The separating form `f` is the pairing with a coweight, as the root pairing is perfect.
  have hc (m : M) : P.toLinearMap m (P.toLinearMap.flip.toPerfPair.symm f) = f m :=
    P.toLinearMap.apply_toPerfPair_flip f m
  have hle := h (P.toLinearMap.flip.toPerfPair.symm f) fun i hi ↦ by
    rw [root', hc]
    exact hf _ (PointedCone.subset_hull ⟨i, hi, rfl⟩)
  rw [hc, hc] at hle
  rw [map_sub] at hlt
  linarith

end ConeField

end RootPairing
