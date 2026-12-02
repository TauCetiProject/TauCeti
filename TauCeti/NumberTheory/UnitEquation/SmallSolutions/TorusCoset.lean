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
vanishes everywhere on the coset. One can take the fiber of any nontrivial coordinate character
on the subgroup. -/
theorem exists_subsum_eq_zero_of_coset_subset_unitEquation (hH : H ≠ ⊥)
    (h : x • (H : Set (ι → Rˣ)) ⊆ {y | ∑ i, a i * (y i : R) = 1}) :
    ∃ I : Finset ι, I.Nonempty ∧ ∀ y ∈ x • (H : Set (ι → Rˣ)),
      ∑ i ∈ I, a i * (y i : R) = 0 := by
  classical
  let χ (i : ι) : H →* R := (Units.coeHom R).comp ((Pi.evalMonoidHom _ i).comp H.subtype)
  have hχ (i : ι) (t : H) : χ i t = (t.val i : R) := rfl
  obtain ⟨t, ht, ht1⟩ := not_forall₂.mp (mt (Subgroup.eq_bot_iff_forall (H := H)).mpr hH)
  obtain ⟨j, hj⟩ := Function.ne_iff.mp ht1
  have hj' : χ j ≠ 1 := fun heq ↦ hj (Units.ext (by
    simpa only [hχ, MonoidHom.one_apply, Pi.one_apply, Units.val_one] using
      DFunLike.congr_fun heq (⟨t, ht⟩ : H)))
  let c (i : ι) := a i * (x i : R)
  -- In the character expansion of the constant function one, only the trivial character occurs.
  have hcoeff : (∑ i, Finsupp.single (χ i) (c i)) = Finsupp.single (1 : H →* R) 1 := by
    apply (linearIndependent_monoidHom H R).finsuppLinearCombination_injective
    rw [map_sum, Finsupp.linearCombination_single, one_smul]
    funext u
    simpa only [Set.mem_ofPred_eq, Finsupp.linearCombination_single, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, MonoidHom.one_apply, c, hχ, mul_assoc, ← Units.val_mul,
      ← Pi.mul_apply] using h (mem_leftCoset x u.property)
  have hzero : ∑ i with χ i = χ j, c i = 0 := by
    simpa [Finsupp.finsetSum_apply, Finsupp.single_apply, Ne.symm hj', sum_filter] using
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

/-- A solution in the torus is nondegenerate exactly when every subgroup coset through it and
contained in the hyperplane is a singleton. The converse uses a nonidentity unit to scale the
coordinates of a vanishing subsum. -/
theorem isNondegenerateSolution_iff_forall_subgroup_eq_bot [Nontrivial Rˣ]
    (hx : ∑ i, a i * (x i : R) = 1) :
    IsNondegenerateSolution a (fun i ↦ (x i : R)) ↔
      ∀ H : Subgroup (ι → Rˣ),
        x • (H : Set (ι → Rˣ)) ⊆ {y | ∑ i, a i * (y i : R) = 1} → H = ⊥ := by
  classical
  refine ⟨fun hnd H h ↦ ?_, fun h ↦ isNondegenerateSolution_iff.mpr ⟨hx, fun I hI hs ↦ ?_⟩⟩
  · by_contra hH
    obtain ⟨I, hI, hzero⟩ := exists_subsum_eq_zero_of_coset_subset_unitEquation hH h
    exact hnd.subsum_ne_zero hI (hzero x (mem_own_leftCoset H.toSubmonoid x))
  · let scale : Rˣ →* (ι → Rˣ) := .pi fun i ↦ if i ∈ I then MonoidHom.id _ else 1
    have hscale (u : Rˣ) (i : ι) : scale u i = if i ∈ I then u else 1 := by
      by_cases hi : i ∈ I <;> simp [scale, hi]
    have hbot : scale.range = ⊥ := h scale.range (by
      rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
      simp only [Set.mem_ofPred_eq, smul_eq_mul, Pi.mul_apply, Units.val_mul, hscale]
      rw [← sum_add_sum_compl I] at hx ⊢
      have hin : ∑ i ∈ I, a i * ((x i : R) * ↑(if i ∈ I then u else 1)) = 0 := by
        calc
          _ = ∑ i ∈ I, a i * (x i : R) * (u : R) :=
            sum_congr rfl fun i hi ↦ by simp [hi, mul_assoc]
          _ = 0 := by rw [← sum_mul, hs, zero_mul]
      rw [hin, zero_add]
      calc
        _ = ∑ i ∈ Iᶜ, a i * (x i : R) :=
          sum_congr rfl fun i hi ↦ by simp [mem_compl.mp hi]
        _ = 1 := by simpa [hs] using hx)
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
  have hj : G j = ⊥ := by
    by_contra hG
    obtain ⟨I, hI, hzero⟩ := exists_subsum_eq_zero_of_coset_subset_unitEquation hG (hcoset j)
    exact hynd.subsum_ne_zero hI (hzero y hyj)
  exact ⟨j, hj, by simpa [hj, eq_comm] using hyj⟩

end TauCeti
