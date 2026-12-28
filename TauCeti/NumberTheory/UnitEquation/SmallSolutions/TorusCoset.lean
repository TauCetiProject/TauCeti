/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.Coset.Basic
public import TauCeti.NumberTheory.UnitEquation.Nondegenerate

import Mathlib.LinearAlgebra.LinearIndependent.Basic
import TauCeti.Algebra.BigOperators.Ring.Finset

/-!
# Subgroup cosets in unit-equation hyperplanes

To count small points on a torus hypersurface, one separates off translates of subtori contained in
the hypersurface. In a unit-equation hyperplane, every coset of a nontrivial subgroup of torus
points contained in the hyperplane has a common vanishing subsum. The argument groups the
coordinates into fibers of the coordinate characters on the subgroup and uses Dedekind's linear
independence of characters. In particular, it applies to the points of subtori as well as finite
subgroups. In a coset cover of any subset of the hyperplane, only singleton cosets contribute to
the bound on the number of nondegenerate points.

## References

* W. M. Schmidt, *Heights of points on subvarieties of `𝔾ₘⁿ`*, in Number Theory (Paris, 1993–1994),
  London Math. Soc. Lecture Note Ser. 235, Cambridge Univ. Press, 1996, Theorem 4.
* J.-H. Evertse, H. P. Schlickewei, W. M. Schmidt, *Linear equations in variables which lie in a
  multiplicative group*, Ann. of Math. 155 (2002), 807–836, Proposition 11.1.
-/

public section

open Finset
open scoped Pointwise

namespace TauCeti

variable {R ι : Type*} [CommRing R] [IsDomain R] [Fintype ι]
variable {a : ι → R} {x : ι → Rˣ} {H : Subgroup (ι → Rˣ)}

/-- If a coset of a nontrivial subgroup is contained in `∑ aᵢ yᵢ = 1`, some nonempty subsum
vanishes everywhere on the coset. -/
theorem exists_subsum_eq_zero_of_coset_subset_unitEquation (hH : H ≠ ⊥)
    (h : x • (H : Set (ι → Rˣ)) ⊆ {y | ∑ i, a i * (y i : R) = 1}) :
    ∃ I : Finset ι, I.Nonempty ∧ ∀ y ∈ x • (H : Set (ι → Rˣ)),
      ∑ i ∈ I, a i * (y i : R) = 0 := by
  classical
  let χ (i : ι) : H →* R := (Units.coeHom R).comp ((Pi.evalMonoidHom _ i).comp H.subtype)
  have hχ (i : ι) (t : H) : χ i t = (t.val i : R) := rfl
  obtain ⟨t, ht, ht1⟩ := H.bot_or_exists_ne_one.resolve_left hH
  obtain ⟨j, hj⟩ := Function.ne_iff.mp ht1
  have hj' : χ j ≠ 1 := fun heq ↦ hj (Units.ext (by
    simpa only [hχ, one_apply, Pi.one_apply, Units.val_one] using
      DFunLike.congr_fun heq (⟨t, ht⟩ : H)))
  let c (i : ι) := a i * (x i : R)
  have hsum (u : H) : ∑ i, c i * χ i u = 1 := by
    have hu : ∑ i, a i * ((x • (u : ι → Rˣ)) i : R) = 1 :=
      h (mem_leftCoset x u.property)
    simpa only [c, hχ, smul_eq_mul, Pi.mul_apply, Units.val_mul, mul_assoc] using hu
  -- In the character expansion of the constant function one, only the trivial character occurs.
  have hcoeff : (∑ i, Finsupp.single (χ i) (c i)) = Finsupp.single (1 : H →* R) 1 := by
    apply (linearIndependent_monoidHom H R).finsuppLinearCombination_injective
    rw [map_sum, Finsupp.linearCombination_single, one_smul]
    funext u
    simpa only [Finsupp.linearCombination_single, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, one_apply] using hsum u
  have hzero : ∑ i with χ i = χ j, c i = 0 := by
    simpa [sum_apply, Finsupp.single_apply, Ne.symm hj', sum_filter, @eq_comm _ (χ j)] using
      congrArg (fun l : (H →* R) →₀ R ↦ l (χ j)) hcoeff
  refine ⟨univ.filter (fun i ↦ χ i = χ j), ⟨j, by simp⟩, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  calc
    ∑ i with χ i = χ j, a i * ((x • u) i : R) =
        ∑ i with χ i = χ j, c i * χ j ⟨u, hu⟩ := by
      refine sum_congr rfl fun i hi ↦ ?_
      simpa only [c, hχ, smul_eq_mul, Pi.mul_apply, Units.val_mul, mul_assoc] using
        congrArg (fun v ↦ c i * v ⟨u, hu⟩) (mem_filter.mp hi).2
    _ = 0 := by rw [← sum_mul, hzero, zero_mul]

/-- A subgroup coset contained in the unit-equation hyperplane is a singleton if it contains a
nondegenerate solution. -/
theorem IsNondegenerateSolution.subgroup_eq_bot_of_mem_coset {y : ι → Rˣ}
    (hnd : IsNondegenerateSolution a (fun i ↦ (y i : R))) (hy : y ∈ x • (H : Set (ι → Rˣ)))
    (h : x • (H : Set (ι → Rˣ)) ⊆ {y | ∑ i, a i * (y i : R) = 1}) : H = ⊥ := by
  by_contra hH
  obtain ⟨I, hI, hzero⟩ := exists_subsum_eq_zero_of_coset_subset_unitEquation hH h
  exact hnd.subsum_ne_zero hI (hzero y hy)

/-- When `R` has a unit other than `1`, a solution in the torus is nondegenerate exactly when
every subgroup coset through it and contained in the unit-equation hyperplane is a singleton. -/
theorem isNondegenerateSolution_iff_forall_subgroup_eq_bot [Nontrivial Rˣ]
    (hx : ∑ i, a i * (x i : R) = 1) :
    IsNondegenerateSolution a (fun i ↦ (x i : R)) ↔
      ∀ H : Subgroup (ι → Rˣ),
        x • (H : Set (ι → Rˣ)) ⊆ {y | ∑ i, a i * (y i : R) = 1} → H = ⊥ := by
  classical
  refine ⟨fun hnd H h ↦ ?_, fun h ↦ isNondegenerateSolution_iff.mpr ⟨hx, fun I hI hs ↦ ?_⟩⟩
  · exact hnd.subgroup_eq_bot_of_mem_coset (mem_own_leftCoset H.toSubmonoid x) h
  · let scale : Rˣ →* (ι → Rˣ) := .pi fun i ↦ if i ∈ I then MonoidHom.id _ else 1
    have hscale (u : Rˣ) (i : ι) : scale u i = if i ∈ I then u else 1 := by
      by_cases hi : i ∈ I <;> simp [scale, hi]
    have hbot : scale.range = ⊥ := h scale.range (by
      rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
      simpa only [Set.mem_ofPred_eq, smul_eq_mul, Pi.mul_apply, Units.val_mul, hscale,
        apply_ite (fun v : Rˣ ↦ (v : R)), Units.val_one, mul_assoc] using
        (Finset.univ.sum_mul_ite_eq_of_sum_filter_eq_zero (· ∈ I) (u : R)
          (by simpa using hs)).trans hx)
    obtain ⟨u, hu⟩ := exists_ne (1 : Rˣ)
    obtain ⟨i, hi⟩ := hI
    have hu' : scale u ∈ scale.range := ⟨u, rfl⟩
    have heq : scale u = 1 := Subgroup.mem_bot.mp (hbot ▸ hu')
    exact hu (by simpa [hscale, hi] using congrFun heq i)

/-- In a subgroup coset cover of a subset of a unit-equation hyperplane, with each coset
contained in the hyperplane, the number of nondegenerate points is at most the number of
singleton cosets in the indexed cover. -/
theorem encard_isNondegenerateSolution_le_of_subset_iUnion_unitEquation_cosets {κ : Type*}
    {s : Set (ι → Rˣ)} (b : κ → ι → Rˣ) (G : κ → Subgroup (ι → Rˣ))
    (hcover : s ⊆ ⋃ j, b j • (G j : Set (ι → Rˣ)))
    (hcoset : ∀ j, b j • (G j : Set (ι → Rˣ)) ⊆ {y | ∑ i, a i * (y i : R) = 1}) :
    {y ∈ s | IsNondegenerateSolution a (fun i ↦ (y i : R))}.encard ≤ {j | G j = ⊥}.encard := by
  refine (Set.encard_le_encard (t := b '' {j | G j = ⊥}) ?_).trans (Set.encard_image_le _ _)
  rintro y ⟨hys, hynd⟩
  obtain ⟨j, hyj⟩ := Set.mem_iUnion.mp (hcover hys)
  have hj : G j = ⊥ := hynd.subgroup_eq_bot_of_mem_coset hyj (hcoset j)
  exact ⟨j, hj, by simpa [hj, eq_comm] using hyj⟩

end TauCeti
