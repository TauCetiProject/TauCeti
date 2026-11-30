/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Circle.Antiperiodic
public import TauCeti.Analysis.Sobolev.Circle.Laplacian
public import TauCeti.Topology.Order.IntermediateValue
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The antiperiodic Fourier spectrum for the Möbius line

On the circle of length `4π`, the subspace antiperiodic under a translation by `2π`
has frequencies `(2j + 1)/2` and their negatives. The Fourier Laplacian on this complex
coefficient model has eigenvalues `(j + 1/2)²` of multiplicity two, beginning at `1/4`.

Real continuous antiperiodic representatives have zeros. The Fourier eigenspaces in this
file are defined on the scalar double-cover model.
-/

public noncomputable section

open Real Set
open scoped Real

namespace TauCeti.CircleSobolev

local notation "H[" s "]" => CircleSobolev s ℂ

/-- The antiperiodic eigenspace of the Fourier Laplacian at a real eigenvalue `μ`, on the
circle of length `4π` with antiperiod `2π`. -/
def antiperiodicLaplacianEigenspace (μ : ℝ) : Submodule ℂ H[2] :=
  antiperiodic 2 ℂ ⊓ LinearMap.ker
    ((laplacian (4 * π) (by norm_num : (0 : ℝ) + 2 ≤ 2)).toLinearMap -
      (μ : ℂ) • (inclusion (by norm_num : (0 : ℝ) ≤ 2)).toLinearMap)

private theorem fourPi_symbol (n : ℤ) :
    (2 * π * (n : ℝ) / (4 * π)) ^ 2 = ((n : ℝ) / 2) ^ 2 := by
  congr 1
  field_simp [pi_ne_zero]
  ring

/-- A nonzero Fourier coefficient of an antiperiodic eigenvector has odd index and belongs
to the given eigenvalue. -/
theorem mem_antiperiodicLaplacianEigenspace_iff {μ : ℝ} {a : H[2]} :
    a ∈ antiperiodicLaplacianEigenspace μ ↔
      ∀ n : ℤ, a.coeff n ≠ 0 → Odd n ∧ μ = ((n : ℝ) / 2) ^ 2 := by
  constructor
  · intro ha n hn
    obtain ⟨hodd, hker⟩ := Submodule.mem_inf.1 ha
    refine ⟨Int.not_even_iff_odd.1 (fun he ↦ hn ((mem_antiperiodic_iff.1 hodd) n he)), ?_⟩
    have he := LinearMap.mem_ker.1 hker
    have hc := congrArg (fun u : H[0] ↦ u.coeff n) he
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
      coeff_sub, Pi.sub_apply, coeff_laplacian, fourPi_symbol, smul_eq_mul, coeff_smul,
      Pi.smul_apply, coeff_inclusion, coeff_zero, Pi.zero_apply, sub_eq_zero] at hc
    exact (Complex.ofReal_injective (mul_right_cancel₀ hn hc)).symm
  · intro h
    refine Submodule.mem_inf.2 ⟨mem_antiperiodic_iff.2 (fun n hn ↦ ?_), LinearMap.mem_ker.2 ?_⟩
    · by_contra hne
      exact (Int.not_even_iff_odd.2 (h n hne).1) hn
    · apply coeff_injective
      funext n
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
        coeff_sub, Pi.sub_apply, coeff_laplacian, fourPi_symbol, smul_eq_mul, coeff_smul,
        Pi.smul_apply, coeff_inclusion, coeff_zero, Pi.zero_apply]
      by_cases hn : a.coeff n = 0
      · simp only [hn, mul_zero, sub_zero]
      · rw [(h n hn).2, sub_self]

private theorem odd_half_sq (n : ℤ) (hn : Odd n) :
    ∃ j : ℕ, ((n : ℝ) / 2) ^ 2 = ((j : ℝ) + 1 / 2) ^ 2 := by
  obtain ⟨m, hm⟩ := hn
  by_cases h : 0 ≤ m
  · refine ⟨m.toNat, ?_⟩
    have he : n = 2 * (m.toNat : ℤ) + 1 := by omega
    rw [he]
    push_cast
    ring
  · refine ⟨(-m - 1).toNat, ?_⟩
    have he : n = -(2 * ((-m - 1).toNat : ℤ) + 1) := by omega
    rw [he]
    push_cast
    ring

private theorem odd_index (j : ℕ) : Odd (2 * (j : ℤ) + 1) :=
  ⟨j, by ring⟩

private theorem odd_index_sq (j : ℕ) :
    (((2 * (j : ℤ) + 1 : ℤ) : ℝ) / 2) ^ 2 = ((j : ℝ) + 1 / 2) ^ 2 := by
  push_cast
  ring

private theorem single_mem_antiperiodicLaplacianEigenspace (n : ℤ) (hn : Odd n) (z : ℂ) :
    single n z ∈ antiperiodicLaplacianEigenspace (((n : ℝ) / 2) ^ 2) := by
  refine mem_antiperiodicLaplacianEigenspace_iff.2 fun k hk ↦ ?_
  have h : k = n := by
    by_contra hne
    exact hk (by simp [coeff_single, hne])
  subst k
  exact ⟨hn, rfl⟩

/-- The antiperiodic Fourier eigenvalues are exactly the squares of the positive
half-integers. -/
theorem exists_ne_zero_mem_antiperiodicLaplacianEigenspace_iff (μ : ℝ) :
    (∃ a : H[2], a ≠ 0 ∧ a ∈ antiperiodicLaplacianEigenspace μ) ↔
      ∃ j : ℕ, μ = ((j : ℝ) + 1 / 2) ^ 2 := by
  constructor
  · rintro ⟨a, ha0, ha⟩
    have hex : ∃ n : ℤ, a.coeff n ≠ 0 := by
      by_contra! h
      exact ha0 (coeff_injective (funext fun n ↦ h n))
    obtain ⟨n, hn⟩ := hex
    obtain ⟨ho, hμ⟩ := mem_antiperiodicLaplacianEigenspace_iff.1 ha n hn
    rw [hμ]
    exact odd_half_sq n ho
  · rintro ⟨j, rfl⟩
    let n : ℤ := 2 * (j : ℤ) + 1
    have ha := single_mem_antiperiodicLaplacianEigenspace n (odd_index j) 1
    rw [odd_index_sq j] at ha
    refine ⟨single n 1, fun h ↦ ?_, ha⟩
    have hh := congrArg (fun a : H[2] ↦ a.coeff n) h
    simp only [coeff_single, Pi.single_eq_same, coeff_zero, Pi.zero_apply, one_ne_zero] at hh

private theorem eq_or_eq_neg_of_half_sq_eq (n k : ℤ)
    (h : ((k : ℝ) / 2) ^ 2 = ((n : ℝ) / 2) ^ 2) : k = n ∨ k = -n := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with h | h
  · exact Or.inl (by exact_mod_cast (show (k : ℝ) = n by linarith only [h]))
  · exact Or.inr (by exact_mod_cast (show (k : ℝ) = -(n : ℝ) by linarith only [h]))

/-- The two Fourier coefficients at the opposite odd frequencies give coordinates in
the antiperiodic eigenspace. -/
def antiperiodicLaplacianEigenspaceEquiv (j : ℕ) :
    antiperiodicLaplacianEigenspace (((j : ℝ) + 1 / 2) ^ 2) ≃ₗ[ℂ] ℂ × ℂ := by
  let n : ℤ := 2 * (j : ℤ) + 1
  have hn : n ≠ -n := by dsimp [n]; omega
  let F : antiperiodicLaplacianEigenspace (((j : ℝ) + 1 / 2) ^ 2) →ₗ[ℂ] ℂ × ℂ :=
    { toFun := fun a ↦ ((a : H[2]).coeff n, (a : H[2]).coeff (-n))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hsupport (a : antiperiodicLaplacianEigenspace (((j : ℝ) + 1 / 2) ^ 2)) {k : ℤ}
      (hk : (a : H[2]).coeff k ≠ 0) : k = n ∨ k = -n := by
    have h := (mem_antiperiodicLaplacianEigenspace_iff.1 a.property k hk).2
    exact eq_or_eq_neg_of_half_sq_eq n k (h.symm.trans (odd_index_sq j).symm)
  refine LinearEquiv.ofBijective F ⟨?_, ?_⟩
  · intro a b hab
    apply Subtype.ext
    apply coeff_injective
    funext k
    rcases eq_or_ne k n with rfl | hk
    · exact congrArg Prod.fst hab
    rcases eq_or_ne k (-n) with rfl | hk'
    · exact congrArg Prod.snd hab
    have hz (u : antiperiodicLaplacianEigenspace (((j : ℝ) + 1 / 2) ^ 2)) :
        (u : H[2]).coeff k = 0 :=
      not_ne_iff.1 fun hu ↦ (hsupport u hu).elim hk hk'
    rw [hz a, hz b]
  · rintro ⟨z, w⟩
    have hp := single_mem_antiperiodicLaplacianEigenspace n (odd_index j) z
    have hm := single_mem_antiperiodicLaplacianEigenspace (-n) (odd_index j).neg w
    rw [odd_index_sq j] at hp
    have hneg : (((-n : ℤ) : ℝ) / 2) ^ 2 = ((j : ℝ) + 1 / 2) ^ 2 := by
      rw [Int.cast_neg, neg_div, even_two.neg_pow]
      exact odd_index_sq j
    rw [hneg] at hm
    refine ⟨⟨single n z + single (-n) w, add_mem hp hm⟩, ?_⟩
    change ((single n z + single (-n) w : H[2]).coeff n,
      (single n z + single (-n) w : H[2]).coeff (-n)) = (z, w)
    simp [coeff_single, hn, hn.symm]

/-- Every eigenvalue of the antiperiodic complex Fourier model has multiplicity two. -/
theorem finrank_antiperiodicLaplacianEigenspace (j : ℕ) :
    Module.finrank ℂ (antiperiodicLaplacianEigenspace (((j : ℝ) + 1 / 2) ^ 2)) = 2 := by
  rw [(antiperiodicLaplacianEigenspaceEquiv j).finrank_eq, Module.finrank_prod]
  simp

/-- The least eigenvalue of the antiperiodic Fourier model is `1/4`. -/
theorem isLeast_antiperiodicLaplacianEigenvalue :
    IsLeast {μ | ∃ a : H[2], a ≠ 0 ∧ a ∈ antiperiodicLaplacianEigenspace μ} (1 / 4) := by
  refine ⟨(exists_ne_zero_mem_antiperiodicLaplacianEigenspace_iff _).2
    ⟨0, by norm_num⟩, ?_⟩
  intro μ h
  obtain ⟨j, rfl⟩ := (exists_ne_zero_mem_antiperiodicLaplacianEigenspace_iff _).1 h
  nlinarith [Nat.cast_nonneg (α := ℝ) j]

/-- A continuous real antiperiodic coefficient on the double cover must vanish somewhere. -/
theorem exists_zero_of_real_antiperiodic_coefficient {f : ℝ → ℝ} (hf : Continuous f)
    (hanti : Function.Antiperiodic f (2 * π)) : ∃ t, f t = 0 := by
  obtain ⟨t, -, ht⟩ := hanti.exists_mem_uIcc_eq_zero 0 hf.continuousOn
  exact ⟨t, ht⟩

end TauCeti.CircleSobolev
