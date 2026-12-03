/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ThetaLift.FrobeniusCycle.Forms
public import TauCeti.NumberTheory.ThetaLift.FrobeniusCycle.Parahoric
import TauCeti.RingTheory.MvPolynomial.GaussFiltration

/-!
# Testing depth on parahoric cosets

In residue characteristic `p` the two-block parahoric preserves the filtration by depth:
it sends each deep variable to a linear combination of deep variables. Thus testing whether
all translates of a form are deep requires only one test per right parahoric coset (or the
inverses of representatives of the left cosets).

The depth test is used in `New.FrobeniusCycle.exists_originFunctions_factorization_det_dvd`
in [grh-lean, `New/UpperBound/ElementaryDivisors/Edges.lean`][source].

[source]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/ElementaryDivisors/Edges.lean
-/

public section

open IsLocalRing Matrix MvPolynomial TauCeti.GeneralLinear

namespace TauCeti.FrobeniusCycle

variable {W R : Type*} [CommRing W] [IsLocalRing W] [CommRing R] {N k n r : ℕ}
  (T : FrobeniusCycle W R N)

/-- Over a coefficient ring where the cycle prime vanishes, a parahoric translate of a form
supported at depth at least `d` is still supported at depth at least `d`. -/
theorem letterRep_mulVec_eq_zero_of_depth_lt {g : GL (Fin k) W}
    (hg : g ∈ parahoricSubgroup (twoBlockLabel r) (maximalIdeal W)) (hp : (T.p : R) = 0)
    {d : ℕ} {F : Exponent N k n → R} (hF : ∀ β, T.depth r β.val < d → F β = 0)
    {β : Exponent N k n} (hβ : T.depth r β.val < d) : (T.letterRep n g *ᵥ F) β = 0 := by
  let c : Fin k × ZMod N → ℝ := fun x ↦ if T.IsDeep r x then 1 else 0
  let G := gaussFiltration (adicFiltration (0 : R)) c
  have hw (α : Fin k × ZMod N →₀ ℕ) : Finsupp.weight c α = (T.depth r α : ℝ) := by
    simp only [Finsupp.weight_apply, T.depth_apply, Finsupp.sum, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro x _
    by_cases h : T.IsDeep r x <;> simp [c, h, nsmul_eq_mul, -isDeep_iff]
  have hpoly : formToMvPolynomial F ∈ G d := by
    refine mem_gaussFiltration_iff.mpr fun α ↦ ?_
    apply mem_adicFiltration_of_nonpos
    intro hα
    obtain ⟨γ, rfl, hγ⟩ := exists_of_mem_support_formToMvPolynomial (mem_support_iff.mpr hα)
    rw [hw]
    exact sub_nonpos.mpr (by exact_mod_cast le_of_not_gt fun h ↦ hγ (hF γ h))
  have hX (x : Fin k × ZMod N) : T.twistedAction g (X x) ∈ G (c x) := by
    obtain ⟨i, s⟩ := x
    rw [T.twistedAction_X]
    apply sum_mem
    intro j _
    rw [smul_eq_C_mul, C_mul_X_eq_monomial]
    apply monomial_mem_gaussFiltration
    apply mem_adicFiltration_of_nonpos
    intro hne
    rw [Finsupp.weight_single, one_smul]
    by_contra! h
    have hi : T.IsDeep r (i, s) := by
      by_contra hi
      by_cases hj : T.IsDeep r (j, s) <;> norm_num [c, hi, hj, -isDeep_iff] at h
    have hj : ¬T.IsDeep r (j, s) := by
      intro hj
      norm_num [c, hj, hi, -isDeep_iff] at h
    apply hne
    have hdiv := T.p_dvd_letterMatrix_of_mem_parahoricSubgroup hg (s := s) (i := j) (j := i) (by
      cases hs : T.isEven s
      · have hi' : (i : ℕ) < r := by simpa [hs] using hi
        have hj' : r ≤ (j : ℕ) := by simpa [hs] using hj
        exact Or.inr ⟨rfl, (twoBlockLabel_lt_iff r i j).mpr ⟨hi', hj'⟩⟩
      · have hi' : r ≤ (i : ℕ) := by simpa [hs] using hi
        have hj' : (j : ℕ) < r := by simpa [hs] using hj
        exact Or.inl ⟨rfl, (twoBlockLabel_lt_iff r j i).mpr ⟨hj', hi'⟩⟩)
    simpa [hp] using hdiv
  have h := (algHom_sub_mem_of_mem_gaussFiltration (F := adicFiltration (0 : R))
    (T.twistedAction g) G (antitone_gaussFiltration (antitone_adicFiltration _)) hpoly hX
    (T.twistedAction g) (ε := 0) le_rfl (fun _ ↦ by simp) (fun hx ↦ by
      simpa only [MvPolynomial.algebraMap_eq] using C_mem_gaussFiltration (c := c) hx)).1
  rw [T.twistedAction_formToMvPolynomial] at h
  have hm := (mem_gaussFiltration_iff.mp h) β.val
  rw [hw, coeff_formToMvPolynomial] at hm
  have ht : 0 < (d : ℝ) - T.depth r β.val := sub_pos.mpr (by exact_mod_cast hβ)
  simpa only [mem_adicFiltration_iff, zero_pow (Nat.ceil_pos.mpr ht).ne', zero_dvd_iff] using hm

/-- One test per right parahoric coset suffices to characterize deep forms in residue
characteristic. The test family can repeat representatives. -/
theorem mem_deepForms_iff_forall_coset_representatives {E : Type*} (g₀ : E → GL (Fin k) W)
    (hcover : ∀ g : GL (Fin k) W, ∃ e,
      g * (g₀ e)⁻¹ ∈ parahoricSubgroup (twoBlockLabel r) (maximalIdeal W))
    (hp : (T.p : R) = 0) {d : ℕ} {F : Exponent N k n → R} :
    F ∈ T.deepForms k n r d ↔ ∀ e β, T.depth r β.val < d → (T.letterRep n (g₀ e) *ᵥ F) β = 0 := by
  rw [T.mem_deepForms_iff]
  refine ⟨fun h e ↦ h (g₀ e), fun h g β hβ ↦ ?_⟩
  obtain ⟨e, he⟩ := hcover g
  have hz := T.letterRep_mulVec_eq_zero_of_depth_lt he hp (h e) hβ
  rwa [mulVec_mulVec, ← map_mul, inv_mul_cancel_right] at hz

end TauCeti.FrobeniusCycle
