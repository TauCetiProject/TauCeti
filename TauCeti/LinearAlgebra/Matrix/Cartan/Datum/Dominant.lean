/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Basic
import Mathlib.Algebra.Module.PID
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The monoid of dominant weights of a Cartan datum

The dominant weights `X⁺ = {λ ∈ X : ⟨λ, hᵢ⟩ ≥ 0 for all i}` of a Cartan datum form a submonoid of
the weight lattice `X`. When the index set is finite, for every index `i` some dominant weight pairs
positively with `hᵢ` and vanishes on all other simple coroots; it is a multiple of a fundamental
weight, which itself need not lie in `X`.

## Main definitions

* `TauCeti.CartanDatum.dominantWeights`: the submonoid `X⁺` of dominant weights.

## Main results

* `TauCeti.CartanDatum.exists_coweight_pos_and_forall_ne_eq_zero`: for every `i` there is a weight
  with `⟨λ, hᵢ⟩ > 0` and `⟨λ, hⱼ⟩ = 0` for `j ≠ i`.
* `TauCeti.CartanDatum.exists_mem_dominantWeights_le_coweight`: such a weight can be taken dominant
  with `⟨λ, hᵢ⟩` at least any given bound.
-/

public section

namespace TauCeti.CartanDatum

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : CartanDatum ι X Y)

/-- The submonoid `X⁺` of dominant weights: the `λ ∈ X` with `⟨λ, hᵢ⟩ ≥ 0` for every simple
coroot `hᵢ`. -/
def dominantWeights : AddSubmonoid X where
  carrier := {lam | D.IsDominant lam}
  zero_mem' := D.isDominant_zero
  add_mem' h h' := h.add h'

@[simp]
theorem mem_dominantWeights {lam : X} : lam ∈ D.dominantWeights ↔ D.IsDominant lam := Iff.rfl

/-- For a finite index set, every `i` admits a weight that pairs positively with `hᵢ` and vanishes
on the other simple coroots. -/
theorem exists_coweight_pos_and_forall_ne_eq_zero [Finite ι] (i : ι) :
    ∃ lam : X, 0 < D.coweight lam i ∧ ∀ j ≠ i, D.coweight lam j = 0 := by
  classical
  have := Fintype.ofFinite ι
  -- It suffices that the `i`-th unit vector has finite order modulo the lattice `R` of all
  -- `(⟨λ, hⱼ⟩)ⱼ`.
  let R : Submodule ℤ (ι → ℤ) :=
    LinearMap.range (LinearMap.pi fun j => D.pairing.flip (D.coroot j))
  suffices h : ∃ a : ℤ, a ≠ 0 ∧ a • Pi.single i (1 : ℤ) ∈ R by
    obtain ⟨a, ha, lam, hlam⟩ := h
    have hc (j : ι) : D.coweight lam j = a * Pi.single (M := fun _ => ℤ) i 1 j := by
      simpa [coweight_def] using congrFun hlam j
    have hi : D.coweight lam i = a := by simpa using hc i
    have hj (j : ι) (hj : j ≠ i) : D.coweight lam j = 0 := by simpa [hj] using hc j
    exact ⟨a • lam, by rw [coweight_zsmul, hi, smul_eq_mul]; exact mul_self_pos.2 ha,
      fun j hji => by rw [coweight_zsmul, hj j hji, smul_zero]⟩
  -- Otherwise a functional `g` vanishes on `R` and not on that vector.
  by_contra! h
  let T := Submodule.torsion ℤ ((ι → ℤ) ⧸ R)
  have hv : T.mkQ (R.mkQ (Pi.single i 1)) ≠ 0 := by
    intro hv
    obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff _).1 ((Submodule.Quotient.mk_eq_zero T).1 hv)
    exact h a (nonZeroDivisors.coe_ne_zero a) ((Submodule.Quotient.mk_eq_zero R).1 ha)
  obtain ⟨g, hg⟩ := Module.Projective.exists_dual_ne_zero ℤ hv
  let g' : (ι → ℤ) →ₗ[ℤ] ℤ := g ∘ₗ T.mkQ ∘ₗ R.mkQ
  -- Then `∑ⱼ g(eⱼ) hⱼ` pairs to `0` with every weight, against the independence of the coroots.
  have hsum : ∑ j, g' (Pi.single j 1) • D.coroot j = 0 := by
    refine (LinearMap.IsPerfPair.bijective_right D.pairing).1 (LinearMap.ext fun lam => ?_)
    have hR : R.mkQ (fun j => D.pairing lam (D.coroot j)) = 0 :=
      (Submodule.Quotient.mk_eq_zero R).2 ⟨lam, rfl⟩
    have h0 : g' (fun j => D.pairing lam (D.coroot j)) = 0 := by
      simp only [g', LinearMap.comp_apply, hR, map_zero]
    have hv : (fun j => D.pairing lam (D.coroot j)) =
        ∑ j, D.pairing lam (D.coroot j) • Pi.single (M := fun _ => ℤ) j 1 := by
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hv] at h0
    simp only [map_sum, map_smul, smul_eq_mul] at h0
    simpa [mul_comm] using h0
  exact hg (Fintype.linearIndependent_iff.1 D.linearIndependent_coroot _ hsum i)

/-- For a finite index set, every `i` and every bound `n` admit a dominant weight with `⟨λ, hᵢ⟩ ≥ n`
that vanishes on the other simple coroots. -/
theorem exists_mem_dominantWeights_le_coweight [Finite ι] (i : ι) (n : ℕ) :
    ∃ lam ∈ D.dominantWeights, (n : ℤ) ≤ D.coweight lam i ∧ ∀ j ≠ i, D.coweight lam j = 0 := by
  obtain ⟨lam, hpos, hne⟩ := D.exists_coweight_pos_and_forall_ne_eq_zero i
  refine ⟨n • lam, D.mem_dominantWeights.2 (D.isDominant_iff.2 fun j => ?_), ?_,
    fun j hj => by rw [coweight_nsmul, hne j hj, smul_zero]⟩
  · rw [coweight_nsmul]
    rcases eq_or_ne j i with rfl | hj
    · exact nsmul_nonneg hpos.le n
    · rw [hne j hj, smul_zero]
  · rw [coweight_nsmul, nsmul_eq_mul]
    exact le_mul_of_one_le_right (Int.natCast_nonneg n) hpos

end TauCeti.CartanDatum
