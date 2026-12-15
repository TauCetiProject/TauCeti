/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Variational.CourantFischer

/-!
# Comparison and perturbation of variational eigenvalues

For compact form pairs with the same inclusion into the ambient Hilbert space, ordering the
energies orders their min–max values. More generally, an energy comparison
`q_P(u) ≤ q_Q(u) + δ ‖j u‖²` gives the same comparison of min–max values, provided the trial
space has the required dimension. Consequently, for `ε ≥ 0`, a uniform bound
`|q_P(u) - q_Q(u)| ≤ ε ‖j u‖²` bounds the difference of every pair of corresponding Ritz values
by `ε`. This last result also covers trial spaces of insufficient dimension: both values
are then zero.

The eigenvalue version uses `CompactFormPair.eigenvalue_eq_rayleighMinMax` for each form.
The eigenbases can be different, and no divergence or simplicity of the eigenvalues is assumed.
-/

public section

namespace TauCeti.CompactFormPair

variable {𝕜 V H : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  {P Q : CompactFormPair 𝕜 V H} {L : Submodule 𝕜 V} {n : ℕ}

/-- A one-sided energy perturbation bounds the corresponding min–max values. The dimension
hypothesis excludes the empty infimum, whose value is zero regardless of the energy. The
comparison constant `δ` may be negative. -/
theorem rayleighMinMax_le_add_of_energy_le {δ : ℝ} (hJ : P.inclusion = Q.inclusion)
    (hL : ∃ M ≤ L, Module.finrank 𝕜 M = n + 1)
    (hE : ∀ u ∈ L, P.energy u ≤ Q.energy u + δ * ‖Q.inclusion u‖ ^ 2) :
    P.rayleighMinMax L n ≤ Q.rayleighMinMax L n + δ := by
  obtain ⟨M₀, hM₀L, hM₀⟩ := hL
  have : Nonempty {M : Submodule 𝕜 V // M ≤ L ∧ Module.finrank 𝕜 M = n + 1} :=
    ⟨⟨M₀, hM₀L, hM₀⟩⟩
  rw [← sub_le_iff_le_add, Q.rayleighMinMax_def]
  refine le_ciInf fun ⟨M, hML, hM⟩ ↦ ?_
  have : FiniteDimensional 𝕜 M := Module.finite_of_finrank_pos (by omega)
  rw [sub_le_iff_le_add]
  refine P.rayleighMinMax_le_of_forall_mem hML hM fun u hu ↦ ?_
  rw [hJ]
  by_cases hu0 : u = 0
  · simp [hu0]
  · have hj : 0 < ‖Q.inclusion u‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.2 ((map_ne_zero_iff _ Q.injective).2 hu0))
    have hq := (div_le_iff₀ hj).1 (Q.rayleigh_le_iSup hu hu0)
    nlinarith [hE u (hML hu)]

/-- Ordering the energies of two forms with the same inclusion orders all their min–max
values, including the zero values on trial spaces of insufficient dimension. -/
theorem rayleighMinMax_le_of_energy_le (hJ : P.inclusion = Q.inclusion)
    (hE : ∀ u ∈ L, P.energy u ≤ Q.energy u) :
    P.rayleighMinMax L n ≤ Q.rayleighMinMax L n := by
  by_cases hL : ∃ M ≤ L, Module.finrank 𝕜 M = n + 1
  · simpa using rayleighMinMax_le_add_of_energy_le (δ := 0) hJ hL (by simpa using hE)
  · have hdim : ∀ M ≤ L, Module.finrank 𝕜 M ≠ n + 1 := by simpa using hL
    simp [P.rayleighMinMax_eq_zero hdim, Q.rayleighMinMax_eq_zero hdim]

/-- Min–max values depend only on the energy on the trial space and the common inclusion. -/
theorem rayleighMinMax_eq_of_energy_eq (hJ : P.inclusion = Q.inclusion)
    (hE : ∀ u ∈ L, P.energy u = Q.energy u) :
    P.rayleighMinMax L n = Q.rayleighMinMax L n :=
  le_antisymm (rayleighMinMax_le_of_energy_le hJ fun u hu ↦ (hE u hu).le)
    (rayleighMinMax_le_of_energy_le hJ.symm fun u hu ↦ (hE u hu).ge)

/-- A uniform energy perturbation measured in the ambient norm bounds the difference of
corresponding min–max values. This includes Ritz values on arbitrary trial spaces. -/
theorem abs_rayleighMinMax_sub_le {ε : ℝ} (hε : 0 ≤ ε) (hJ : P.inclusion = Q.inclusion)
    (hE : ∀ u ∈ L, |P.energy u - Q.energy u| ≤ ε * ‖Q.inclusion u‖ ^ 2) :
    |P.rayleighMinMax L n - Q.rayleighMinMax L n| ≤ ε := by
  by_cases hL : ∃ M ≤ L, Module.finrank 𝕜 M = n + 1
  · apply abs_sub_le_iff.2
    constructor
    · have h := rayleighMinMax_le_add_of_energy_le hJ hL (δ := ε) fun u hu ↦ by
        linarith [(abs_le.1 (hE u hu)).2]
      linarith
    · have h := rayleighMinMax_le_add_of_energy_le hJ.symm hL (δ := ε) fun u hu ↦ by
        rw [hJ]
        linarith [(abs_le.1 (hE u hu)).1]
      linarith
  · have hdim : ∀ M ≤ L, Module.finrank 𝕜 M ≠ n + 1 := by simpa using hL
    simpa [P.rayleighMinMax_eq_zero hdim, Q.rayleighMinMax_eq_zero hdim] using hε

/-- An exact energy shift by `δ ‖j u‖²` shifts every genuine min–max value by `δ`. -/
theorem rayleighMinMax_eq_add_of_energy_eq {δ : ℝ} (hJ : P.inclusion = Q.inclusion)
    (hL : ∃ M ≤ L, Module.finrank 𝕜 M = n + 1)
    (hE : ∀ u ∈ L, P.energy u = Q.energy u + δ * ‖Q.inclusion u‖ ^ 2) :
    P.rayleighMinMax L n = Q.rayleighMinMax L n + δ := by
  refine le_antisymm (rayleighMinMax_le_add_of_energy_le hJ hL fun u hu ↦ (hE u hu).le) ?_
  have h := rayleighMinMax_le_add_of_energy_le hJ.symm hL (δ := -δ) fun u hu ↦ by
    rw [hJ, hE u hu]
    linarith
  linarith

/-- For ordered Hilbert eigenbases of two forms with the same inclusion, a uniform energy
perturbation bounds the difference of corresponding eigenvalues, with multiplicity. -/
theorem abs_eigenvalue_sub_le_of_energy_sub_le (b b' : HilbertBasis ℕ 𝕜 H)
    {u u' : ℕ → V} {lam lam' : ℕ → ℝ} {ε : ℝ}
    (hJ : P.inclusion = Q.inclusion)
    (hb : ∀ k, P.inclusion (u k) = b k) (hb' : ∀ k, Q.inclusion (u' k) = b' k)
    (hlam : Monotone lam) (hlam' : Monotone lam')
    (heq : ∀ k, u k ∈ P.formEigenspace (lam k))
    (heq' : ∀ k, u' k ∈ Q.formEigenspace (lam' k))
    (hE : ∀ v, |P.energy v - Q.energy v| ≤ ε * ‖Q.inclusion v‖ ^ 2) (n : ℕ) :
    |lam n - lam' n| ≤ ε := by
  have hj : ‖Q.inclusion (u' 0)‖ = 1 := by
    rw [hb' 0]
    exact b'.orthonormal.norm_eq_one 0
  have hε : 0 ≤ ε := by
    simpa only [hj, one_pow, mul_one] using (abs_nonneg _).trans (hE (u' 0))
  rw [P.eigenvalue_eq_rayleighMinMax b hb hlam heq n,
    Q.eigenvalue_eq_rayleighMinMax b' hb' hlam' heq' n]
  exact abs_rayleighMinMax_sub_le hε hJ fun v _ ↦ hE v

end TauCeti.CompactFormPair
