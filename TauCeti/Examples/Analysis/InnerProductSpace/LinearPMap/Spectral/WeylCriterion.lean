/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Spectral.WeylCriterion
public import TauCeti.Examples.Analysis.InnerProductSpace.LinearPMap.Spectral.EssentialSpectrum
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Constructions
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Spectral.EssentialSpectrum
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Spectral.PointMass

/-!
# Weyl's criterion on worked operators

These examples check Weyl's criterion for the essential spectrum
(`IsSelfAdjoint.mem_essentialSpectrum_iff_exists_tendsto_inner` and
`IsSelfAdjoint.mem_essentialSpectrum_iff_exists_orthonormal`) and its hypotheses.

* The weak limit cannot be dropped. For the zero operator on `ℂ` the constant sequence `1` consists
  of unit vectors with `A 1 - 0 • 1 = 0`, but it does not tend weakly to zero, and `0` is not in the
  essential spectrum. On a finite-dimensional space no self-adjoint operator has a singular
  sequence, for any `z`.
* For the zero operator on `ℓ²(ℕ, ℂ)` the standard basis is such a sequence for `0`, and for `z ≠ 0`
  the residual of every unit vector has norm `‖z‖`.
* For the diagonal operator with entries `1 / (n + 1)` the residuals of the standard basis at `0`
  are `1 / (n + 1)`, so `0` lies in the essential spectrum although it is not an eigenvalue. The
  entries themselves do not: the spectral projection of a small window around an entry has rank
  one.
* At `z = i` the squared residual of `u` is `‖u‖² + ‖A u‖²`, for every self-adjoint `A`, so there
  are not even unit vectors with residuals tending to zero.
-/

public section

noncomputable section

open Filter LinearPMap Set Topology
open TauCeti.Examples.EssentialSpectrum
open scoped InnerProductSpace lp

namespace TauCeti.Examples.WeylCriterion

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : H →ₗ.[ℂ] H}

/-! ### Finite-dimensional spaces -/

/-- **Check.** For the zero operator on `ℂ`, the constant sequence `1` consists of unit vectors of
the domain with residual `0` at `z = 0`, but `⟪1, 1⟫ = 1` does not tend to zero, and `0` is not in
the essential spectrum. -/
theorem zero_complex_const_one :
    ‖(1 : ℂ)‖ = 1 ∧ (0 : ℂ →ₗ.[ℂ] ℂ) ⟨1, Submodule.mem_top⟩ - (0 : ℂ) • (1 : ℂ) = 0 ∧
      ¬Tendsto (fun _ : ℕ ↦ ⟪(1 : ℂ), (1 : ℂ)⟫_ℂ) atTop (𝓝 0) ∧
        (0 : ℂ) ∉ (0 : ℂ →ₗ.[ℂ] ℂ).essentialSpectrum := by
  refine ⟨norm_one, by simp, by simp [tendsto_const_nhds_iff], ?_⟩
  rw [(isSelfAdjoint_zero (𝕜 := ℂ) (H := ℂ)).essentialSpectrum_eq_empty]
  exact notMem_empty _

/-- **Check.** On a finite-dimensional space a self-adjoint operator has no essential spectrum, and
no `z` has a singular sequence. -/
theorem not_exists_tendsto_inner_of_finiteDimensional [FiniteDimensional ℂ H]
    (hA : IsSelfAdjoint A) (z : ℂ) :
    z ∉ A.essentialSpectrum ∧ ¬∃ u : ℕ → A.domain, (∀ n, ‖(u n : H)‖ = 1) ∧
      (∀ y : H, Tendsto (fun n ↦ ⟪y, (u n : H)⟫_ℂ) atTop (𝓝 0)) ∧
        Tendsto (fun n ↦ A (u n) - z • (u n : H)) atTop (𝓝 0) := by
  have hz : z ∉ A.essentialSpectrum := hA.essentialSpectrum_eq_empty ▸ notMem_empty z
  exact ⟨hz, fun h ↦ hz (hA.mem_essentialSpectrum_iff_exists_tendsto_inner.2 h)⟩

/-! ### The zero operator on `ℓ²(ℕ, ℂ)` -/

/-- **Check.** The standard basis of `ℓ²(ℕ, ℂ)` is an orthonormal sequence on which the zero
operator vanishes, so `0` lies in its essential spectrum. -/
theorem zero_mem_essentialSpectrum_zero :
    (0 : ℂ) ∈ (0 : ℓ²(ℕ, ℂ) →ₗ.[ℂ] ℓ²(ℕ, ℂ)).essentialSpectrum :=
  isSelfAdjoint_zero.mem_essentialSpectrum_iff_exists_orthonormal.2
    ⟨fun n ↦ ⟨stdBasis n, Submodule.mem_top⟩, stdBasis.orthonormal, by simp⟩

/-- **Check.** For the zero operator on `ℓ²(ℕ, ℂ)`, the residual of a unit vector at `z` has norm
`‖z‖`. -/
theorem norm_residual_zero (z : ℂ) (u : (0 : ℓ²(ℕ, ℂ) →ₗ.[ℂ] ℓ²(ℕ, ℂ)).domain)
    (hu : ‖(u : ℓ²(ℕ, ℂ))‖ = 1) :
    ‖(0 : ℓ²(ℕ, ℂ) →ₗ.[ℂ] ℓ²(ℕ, ℂ)) u - z • (u : ℓ²(ℕ, ℂ))‖ = ‖z‖ := by
  rw [LinearPMap.zero_apply, zero_sub, norm_neg, norm_smul, hu, mul_one]

/-! ### The entries `1 / (n + 1)` -/

/-- **Check.** The diagonal operator with entries `1 / (n + 1)` maps the `n`-th basis vector to a
vector of norm `1 / (n + 1)`. -/
theorem norm_diagInv_stdBasis (n : ℕ) :
    ‖diagInv ⟨stdBasis n, stdBasis.self_mem_diagonalPMap_domain _ n⟩‖ = 1 / ((n : ℝ) + 1) := by
  rw [HilbertBasis.diagonalPMap_apply_self, norm_smul, stdBasis.orthonormal.1 n, mul_one,
    Complex.norm_real, Real.norm_of_nonneg (by positivity)]

/-- **Check.** The standard basis shows that `0` lies in the essential spectrum of the diagonal
operator with entries `1 / (n + 1)`. It is not an eigenvalue
(`TauCeti.Examples.EssentialSpectrum.zero_notMem_pointSpectrum_diagInv`). -/
theorem zero_mem_essentialSpectrum_diagInv : (0 : ℂ) ∈ diagInv.essentialSpectrum := by
  refine isSelfAdjoint_diagInv.mem_essentialSpectrum_iff_exists_orthonormal.2
    ⟨fun n ↦ ⟨stdBasis n, stdBasis.self_mem_diagonalPMap_domain _ n⟩, stdBasis.orthonormal, ?_⟩
  refine squeeze_zero_norm (fun n ↦ ?_) (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [zero_smul, sub_zero, norm_diagInv_stdBasis]

/-- The distance from `1 / (n + 1)` to every other number `1 / (m + 1)` is at least
`1 / ((n + 1) (n + 2))`. -/
private theorem one_div_mul_le_abs_sub {m n : ℕ} (h : m ≠ n) :
    1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) ≤ |1 / ((m : ℝ) + 1) - 1 / ((n : ℝ) + 1)| := by
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rcases h.lt_or_gt with h | h
  · have h1 : (m : ℝ) + 1 ≤ n := by exact_mod_cast h
    refine le_trans ?_ (le_abs_self _)
    rw [div_sub_div _ _ hm.ne' hn.ne', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ ((n : ℝ) + 1) * ((n : ℝ) + 2))
      (sub_nonneg.2 h1), mul_nonneg hn.le (sub_nonneg.2 h1)]
  · have h1 : (n : ℝ) + 1 ≤ m := by exact_mod_cast h
    refine le_trans ?_ (neg_le_abs _)
    rw [neg_sub, div_sub_div _ _ hn.ne' hm.ne', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos hm hn, mul_nonneg hn.le (sub_nonneg.2 h1)]

/-- **Check.** For `0 < ε ≤ 1 / ((n + 1) (n + 2))` the spectral projection of the window of radius
`ε` around the entry `1 / (n + 1)` has rank one. -/
theorem finrank_range_spectralPVM_diagInv (n : ℕ) {ε : ℝ} (hε : 0 < ε)
    (hεn : ε ≤ 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) :
    Module.finrank ℂ ((diagInv.spectralPVM isSelfAdjoint_diagInv).proj
      (Ioo (1 / ((n : ℝ) + 1) - ε) (1 / ((n : ℝ) + 1) + ε)) measurableSet_Ioo).range = 1 := by
  set t : ℝ := 1 / ((n : ℝ) + 1)
  set P := diagInv.spectralPVM isSelfAdjoint_diagInv
  -- Away from the entry `t`, the window lies in the resolvent set.
  have h0 : P.proj (Ioo (t - ε) (t + ε) \ {t})
      (measurableSet_Ioo.diff (measurableSet_singleton t)) = 0 := by
    refine isSelfAdjoint_diagInv.spectralPVM_proj_eq_zero_of_forall_mem_continuousResolventSet _
      fun s hs ↦ ?_
    rw [HilbertBasis.mem_continuousResolventSet_diagonalPMap_iff]
    have hst : |s - t| < ε := abs_sub_lt_iff.2 ⟨by linarith [hs.1.2], by linarith [hs.1.1]⟩
    refine ⟨min |s - t| (ε - |s - t|), lt_min (abs_pos.2 (sub_ne_zero.2 hs.2)) (by linarith),
      fun m ↦ ?_⟩
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rcases eq_or_ne m n with rfl | hmn
    · exact min_le_left _ _
    · refine (min_le_right _ _).trans ?_
      have h1 := hεn.trans (one_div_mul_le_abs_sub hmn)
      have h2 := abs_sub_le (1 / ((m : ℝ) + 1)) s t
      rw [abs_sub_comm _ s] at h2
      linarith
  have ht : {t} ⊆ Ioo (t - ε) (t + ε) := singleton_subset_iff.2 ⟨by linarith, by linarith⟩
  have hP : P.proj (Ioo (t - ε) (t + ε)) measurableSet_Ioo =
      P.proj {t} (measurableSet_singleton t) := by
    rw [← add_zero (P.proj {t} _), ← h0, ← P.proj_union _ _ disjoint_sdiff_right]
    exact P.proj_congr (union_sdiff_cancel ht).symm _ _
  rw [hP, isSelfAdjoint_diagInv.range_spectralPVM_proj_singleton,
    HilbertBasis.subScalar_diagonalPMap, HilbertBasis.finrank_ker_diagonalPMap]
  have hset : {m : ℕ | ((1 / ((m : ℝ) + 1) : ℝ) : ℂ) - (t : ℂ) = 0} = {n} := by
    ext m
    rw [mem_ofPred_eq, sub_eq_zero, Complex.ofReal_inj, mem_singleton_iff]
    refine ⟨fun h ↦ by_contra fun hmn ↦ ?_, fun h ↦ h ▸ rfl⟩
    have h1 := hεn.trans (one_div_mul_le_abs_sub hmn)
    rw [h, sub_self, abs_zero] at h1
    exact h1.not_gt hε
  rw [hset, Nat.card_unique]

/-- **Check.** The entries `1 / (n + 1)` do not lie in the essential spectrum of the diagonal
operator with these entries, as a window around such an entry has a spectral projection of rank
one. -/
theorem one_div_notMem_essentialSpectrum_diagInv (n : ℕ) :
    ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) ∉ diagInv.essentialSpectrum := fun h ↦
  (isSelfAdjoint_diagInv.ofReal_mem_essentialSpectrum_iff _).1 h _
    (by positivity : 0 < 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)))
    (Module.finite_of_finrank_pos <| by
      rw [finrank_range_spectralPVM_diagInv n (by positivity) le_rfl]
      exact one_pos)

/-! ### Nonreal points -/

/-- **Check.** For a self-adjoint operator `A`, `‖i u - A u‖² = ‖u‖² + ‖A u‖²`. -/
theorem norm_I_smul_sub_sq (hA : IsSelfAdjoint A) (u : A.domain) :
    ‖Complex.I • (u : H) - A u‖ ^ 2 = ‖(u : H)‖ ^ 2 + ‖A u‖ ^ 2 := by
  rw [hA.isFormalAdjoint.norm_smul_sub_sq]
  simp

/-- **Check.** A self-adjoint operator `A` has no sequence of unit vectors `u n` with
`A (u n) - i • u n → 0`. -/
theorem not_exists_tendsto_residual_I (hA : IsSelfAdjoint A) :
    ¬∃ u : ℕ → A.domain, (∀ n, ‖(u n : H)‖ = 1) ∧
      Tendsto (fun n ↦ A (u n) - Complex.I • (u n : H)) atTop (𝓝 0) := by
  rintro ⟨u, hu, hlim⟩
  refine absurd (ge_of_tendsto' (hlim.norm.pow 2) (b := 1) fun n ↦ ?_) (by simp)
  rw [norm_sub_rev, norm_I_smul_sub_sq hA, hu]
  nlinarith [sq_nonneg ‖A (u n)‖]

end TauCeti.Examples.WeylCriterion
