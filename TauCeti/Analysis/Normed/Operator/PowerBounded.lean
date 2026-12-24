/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import TauCeti.Analysis.Normed.Algebra.Resolvent
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import TauCeti.Analysis.Normed.Operator.Restrict
import TauCeti.LinearAlgebra.Eigenspace.KernelChain

/-!
# Power-bounded operators: invariant subspaces and the spectral characterization

Let `T` be a bounded operator on a Banach space whose powers are bounded, `‖Tⁿ‖ ≤ M`. For
`‖z‖ > 1` the resolvent of `T` is the sum of the Neumann series `∑ z⁻⁽ⁿ⁺¹⁾ Tⁿ`
(`spectrum.hasSum_resolvent_of_norm_pow_le`), so it maps every closed `T`-invariant subspace `F`
into itself (`ContinuousLinearMap.resolvent_apply_mem_of_norm_pow_le`). Consequently `z` lies in
the resolvent set of the restriction `T|_F`
(`ContinuousLinearMap.mem_resolventSet_restrict_of_norm_pow_le`), and the resolvent of `T|_F` is
the restriction of the resolvent of `T` (`ContinuousLinearMap.resolvent_restrict_of_norm_pow_le`).

Without a power bound, at a point of the resolvent sets of both `T` and `T|_F` the resolvent of
`T|_F` is the restriction of that of `T` (`ContinuousLinearMap.coe_resolvent_restrict_apply`), so
its norm is at most that of `T` (`ContinuousLinearMap.norm_resolvent_restrict_le`). Over `ℂ` the
spectral radius of `T|_F` for a closed invariant `F` is at most that of `T`
(`ContinuousLinearMap.spectralRadius_restrict_le`), so the spectrum of `T|_F` lies in the closed
unit disc if that of `T` does
(`ContinuousLinearMap.spectrum_restrict_subset_closedBall_of_spectrum_subset`).

A power-bounded operator `T` on a normed space over `ℝ` or `ℂ`, complete or not, has no Jordan
block of size two at an eigenvalue `z` with `|z| ≥ 1`: its maximal generalized `z`-eigenspace is
its `z`-eigenspace (`ContinuousLinearMap.maxGenEigenspace_eq_eigenspace_of_norm_pow_le`). Over a
field such as `ℚ_[p]`, where the integers stay bounded, the statement fails: the powers
`[[1, k], [0, 1]]` of the shear are bounded.

On a finite-dimensional complex space this necessary condition and the spectrum in the closed unit
disc (`spectrum.mem_resolventSet_of_norm_pow_le`) are together sufficient: the powers of `T` are
bounded exactly when the spectrum of `T` lies in the closed unit disc and every eigenvalue on the
unit circle is semisimple (`ContinuousLinearMap.exists_forall_norm_pow_le_iff_spectrum`). The same
equivalence holds on a Banach space over `ℝ` or `ℂ`, of any dimension, whenever the generalized
eigenspaces of `T` span the space
(`ContinuousLinearMap.exists_forall_norm_pow_le_iff_spectrum_of_iSup_maxGenEigenspace_eq_top`), and
its sufficiency over every nontrivially normed field
(`ContinuousLinearMap.exists_forall_norm_pow_le_of_iSup_maxGenEigenspace_eq_top`). The spanning
condition cannot be dropped: twice a rotation of the real plane by a right angle has empty real
spectrum and unbounded powers. A generalized eigenvector for an eigenvalue of norm less than one
has a bounded orbit in every seminormed space
(`Module.End.exists_forall_norm_pow_apply_le_of_mem_maxGenEigenspace`).

## References

* B. Gustafsson, H.-O. Kreiss and J. Oliger, *Time-Dependent Problems and Difference Methods*,
  2nd ed., Wiley, 2013, Theorem 4.2.8, p. 137 (the Kreiss matrix theorem for families).
-/

public section

namespace ContinuousLinearMap

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [CompleteSpace E] {T : E →L[𝕜] E} {F : Submodule 𝕜 E} {M : ℝ}

/-- If the powers of a bounded operator `T` are bounded, then for `‖z‖ > 1` its resolvent
`(z - T)⁻¹` maps every closed `T`-invariant subspace `F` into itself: it is the sum of the Neumann
series `∑ z⁻⁽ⁿ⁺¹⁾ Tⁿ`, each of whose partial sums preserves `F`. -/
theorem resolvent_apply_mem_of_norm_pow_le (hF : IsClosed (F : Set E)) (hT : ∀ x ∈ F, T x ∈ F)
    (hM : ∀ n : ℕ, ‖T ^ n‖ ≤ M) {z : 𝕜} (hz : 1 < ‖z‖) {x : E} (hx : x ∈ F) :
    resolvent T z x ∈ F := by
  have hs := (spectrum.hasSum_resolvent_of_norm_pow_le hM hz).mapL (apply 𝕜 E x)
  refine hF.mem_of_tendsto hs.tendsto_sum_nat (Filter.Eventually.of_forall fun N ↦
    F.sum_mem fun n _ ↦ ?_)
  rw [apply_apply, smul_apply]
  exact F.smul_mem _ (T.pow_apply_mem_of_forall_mem n hT hx)

/-- If the powers of a bounded operator `T` are bounded, `F` is a closed `T`-invariant subspace
and `‖z‖ > 1`, then `z - T|_F` is a unit whose inverse is the restriction of the resolvent of
`T`. -/
private theorem exists_units_restrict_of_norm_pow_le (hF : IsClosed (F : Set E))
    (hT : ∀ x ∈ F, T x ∈ F) (hM : ∀ n : ℕ, ‖T ^ n‖ ≤ M) {z : 𝕜} (hz : 1 < ‖z‖) :
    ∃ u : (F →L[𝕜] F)ˣ, (u : F →L[𝕜] F) = algebraMap 𝕜 (F →L[𝕜] F) z - T.restrict hT ∧
      ((u⁻¹ : (F →L[𝕜] F)ˣ) : F →L[𝕜] F) =
        (resolvent T z).restrict fun _ hx ↦ resolvent_apply_mem_of_norm_pow_le hF hT hM hz hx := by
  have hu : IsUnit (algebraMap 𝕜 (E →L[𝕜] E) z - T) :=
    spectrum.mem_resolventSet_iff.mp (spectrum.mem_resolventSet_of_norm_pow_le hM hz)
  have h₁ : (algebraMap 𝕜 (E →L[𝕜] E) z - T) * resolvent T z = 1 := Ring.mul_inverse_cancel _ hu
  have h₂ : resolvent T z * (algebraMap 𝕜 (E →L[𝕜] E) z - T) = 1 := Ring.inverse_mul_cancel _ hu
  refine ⟨⟨algebraMap 𝕜 (F →L[𝕜] F) z - T.restrict hT,
    (resolvent T z).restrict fun _ hx ↦ resolvent_apply_mem_of_norm_pow_le hF hT hM hz hx,
    ?_, ?_⟩, rfl, rfl⟩
  · ext x
    simpa using congr($h₁ x)
  · ext x
    simpa using congr($h₂ x)

/-- If the powers of a bounded operator `T` are bounded and `F` is a closed `T`-invariant
subspace, then every `‖z‖ > 1` lies in the resolvent set of the restriction of `T` to `F`. -/
theorem mem_resolventSet_restrict_of_norm_pow_le (hF : IsClosed (F : Set E))
    (hT : ∀ x ∈ F, T x ∈ F) (hM : ∀ n : ℕ, ‖T ^ n‖ ≤ M) {z : 𝕜} (hz : 1 < ‖z‖) :
    z ∈ resolventSet 𝕜 (T.restrict hT) := by
  obtain ⟨u, hu, -⟩ := exists_units_restrict_of_norm_pow_le hF hT hM hz
  exact spectrum.mem_resolventSet_iff.mpr (hu ▸ u.isUnit)

/-- If the powers of a bounded operator `T` are bounded and `F` is a closed `T`-invariant
subspace, then for `‖z‖ > 1` the resolvent of the restriction of `T` to `F` is the restriction of
the resolvent of `T`. -/
theorem resolvent_restrict_of_norm_pow_le (hF : IsClosed (F : Set E)) (hT : ∀ x ∈ F, T x ∈ F)
    (hM : ∀ n : ℕ, ‖T ^ n‖ ≤ M) {z : 𝕜} (hz : 1 < ‖z‖) :
    resolvent (T.restrict hT) z =
      (resolvent T z).restrict fun _ hx ↦ resolvent_apply_mem_of_norm_pow_le hF hT hM hz hx := by
  obtain ⟨u, hu, hu'⟩ := exists_units_restrict_of_norm_pow_le hF hT hM hz
  rw [resolvent, ← hu, Ring.inverse_unit, hu']

omit [CompleteSpace E] in
/-- At a point `z` of the resolvent sets of both `T` and its restriction to an invariant subspace
`F`, the resolvent of the restriction is the restriction of the resolvent of `T`: for `x ∈ F`,
`(z - T|_F)⁻¹ x = (z - T)⁻¹ x`. -/
theorem coe_resolvent_restrict_apply (hT : ∀ x ∈ F, T x ∈ F) {z : 𝕜}
    (hzF : z ∈ resolventSet 𝕜 (T.restrict hT)) (hz : z ∈ resolventSet 𝕜 T) (x : F) :
    ((resolvent (T.restrict hT) z x : F) : E) = resolvent T z x := by
  obtain ⟨u, hu⟩ := hzF
  obtain ⟨v, hv⟩ := hz
  rw [resolvent, ← hu, Ring.inverse_unit, resolvent, ← hv, Ring.inverse_unit]
  -- `y = (z - T|_F)⁻¹ x` solves `(z - T) y = x`.
  have h1 : (v : E →L[𝕜] E) ((((u⁻¹ : (F →L[𝕜] F)ˣ) : F →L[𝕜] F) x : F) : E) = x := by
    have := congrArg (fun f : F →L[𝕜] F ↦ ((f x : F) : E)) u.mul_inv
    simp only [mul_apply_eq_comp, one_apply_eq_self] at this
    rw [← this, hv, hu]
    simp [Algebra.algebraMap_eq_smul_one]
  rw [← h1, ← mul_apply_eq_comp, Units.inv_mul, one_apply_eq_self]

omit [CompleteSpace E] in
/-- **The resolvent of a restriction is bounded by the resolvent.** If `F` is a `T`-invariant
subspace and `z` is in the resolvent set of `T`, then `‖(z - T|_F)⁻¹‖ ≤ ‖(z - T)⁻¹‖`. Where
`z - T|_F` is not invertible the left side is `0`. -/
theorem norm_resolvent_restrict_le (hT : ∀ x ∈ F, T x ∈ F) {z : 𝕜} (hz : z ∈ resolventSet 𝕜 T) :
    ‖resolvent (T.restrict hT) z‖ ≤ ‖resolvent T z‖ := by
  by_cases hzF : z ∈ resolventSet 𝕜 (T.restrict hT)
  swap
  · rw [spectrum.resolvent_zero_of_mem_spectrum hzF, opNorm_zero]
    exact norm_nonneg _
  refine opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
  have h := (resolvent T z).le_opNorm (x : E)
  rwa [← coe_resolvent_restrict_apply hT hzF hz x, Submodule.norm_coe, Submodule.norm_coe] at h

/-- The spectral radius of the restriction of a bounded operator on a complex Banach space to a
closed invariant subspace is at most that of the operator: `‖(T|_F)ⁿ‖ ≤ ‖Tⁿ‖`, so Gelfand's formula
applies. -/
theorem spectralRadius_restrict_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {T : E →L[ℂ] E} {F : Submodule ℂ E} (hF : IsClosed (F : Set E))
    (hT : ∀ x ∈ F, T x ∈ F) : spectralRadius ℂ (T.restrict hT) ≤ spectralRadius ℂ T := by
  have : CompleteSpace F := hF.completeSpace_coe
  refine (spectralRadius_le_liminf_pow_eNorm_rPow_one_div ℂ (T.restrict hT)).trans ?_
  have hle (n : ℕ) :
      ‖T.restrict hT ^ n‖ₑ ^ (1 / n : ℝ) ≤ ‖T ^ n‖ₑ ^ (1 / n : ℝ) := by
    rw [T.pow_restrict n hT, eNorm_eq_nnNorm, eNorm_eq_nnNorm]
    gcongr
    rw [← NNReal.coe_le_coe, coe_nnNorm, coe_nnNorm]
    exact (T ^ n).opNorm_restrict_le _
  refine (Filter.liminf_le_liminf (Filter.Eventually.of_forall hle)).trans ?_
  rw [(pow_eNorm_pow_one_div_tendsto_nhds_spectralRadius T).liminf_eq]

/-- If the spectrum of a bounded operator `T` on a complex Banach space lies in the closed unit
disc and `F` is a closed `T`-invariant subspace, then so does the spectrum of the restriction of
`T` to `F`. -/
theorem spectrum_restrict_subset_closedBall_of_spectrum_subset {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {T : E →L[ℂ] E} {F : Submodule ℂ E}
    (hF : IsClosed (F : Set E)) (hT : ∀ x ∈ F, T x ∈ F)
    (hσ : spectrum ℂ T ⊆ Metric.closedBall 0 1) :
    spectrum ℂ (T.restrict hT) ⊆ Metric.closedBall 0 1 := fun z hz ↦ by
  have : CompleteSpace F := hF.completeSpace_coe
  by_contra h
  rw [mem_closedBall_zero_iff, not_le] at h
  refine hz (spectrum.mem_resolventSet_of_spectralRadius_lt <|
    (spectralRadius_restrict_le hF hT).trans_lt ?_)
  rw [spectralRadius_eq_of_unital, ← ofReal_norm]
  refine (iSup₂_le fun k hk ↦ ?_).trans_lt (ENNReal.one_lt_ofReal.2 h)
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_one.2 (mem_closedBall_zero_iff.1 (hσ hk))

/-- A power-bounded operator has no Jordan chain of length two at an eigenvalue `z` with
`|z| ≥ 1`: if `T w = z w` and `T v = z v + w`, then `w = 0`, since `z Tᵏ v = zᵏ⁺¹ v + k zᵏ w`
gives `k ‖w‖ ≤ |z| (C + 1) ‖v‖` for every `k`. -/
private theorem eq_zero_of_norm_pow_le_of_apply_eq {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {T : E →L[𝕜] E} {C : ℝ} (hC : ∀ k : ℕ, ‖T ^ k‖ ≤ C)
    {z : 𝕜} (hz : 1 ≤ ‖z‖) {v w : E} (hTv : T v = z • v + w) (hTw : T w = z • w) : w = 0 := by
  have hz0 : 0 < ‖z‖ := one_pos.trans_le hz
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hpow (k : ℕ) : z • (T ^ k) v = z ^ (k + 1) • v + ((k : 𝕜) * z ^ k) • w := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep : z • (T ^ (k + 1)) v = T (z • (T ^ k) v) := by simp [pow_succ']
      simp only [hstep, ih, map_add, map_smul, hTv, hTw]
      push_cast
      module
  have hbound (k : ℕ) : k * ‖w‖ ≤ ‖z‖ * (C + 1) * ‖v‖ := by
    have hk : ((k : 𝕜) * z ^ k) • w = z • (T ^ k) v - z ^ (k + 1) • v := by
      rw [hpow]
      abel
    have hnorm := congrArg norm hk
    rw [norm_smul, norm_mul, RCLike.norm_natCast, norm_pow] at hnorm
    have h1 : ‖z • (T ^ k) v‖ ≤ ‖z‖ ^ (k + 1) * (C * ‖v‖) := by
      rw [norm_smul]
      calc ‖z‖ * ‖(T ^ k) v‖ ≤ ‖z‖ * (C * ‖v‖) := by
            gcongr
            exact ((T ^ k).le_opNorm v).trans (by gcongr; exact hC k)
        _ ≤ ‖z‖ ^ (k + 1) * (C * ‖v‖) := by
            gcongr
            exact le_self_pow₀ hz (Nat.succ_ne_zero k)
    have h2 : k * ‖z‖ ^ k * ‖w‖ ≤ ‖z‖ ^ k * (‖z‖ * (C + 1) * ‖v‖) := by
      calc k * ‖z‖ ^ k * ‖w‖ ≤ ‖z • (T ^ k) v‖ + ‖z ^ (k + 1) • v‖ :=
            hnorm ▸ norm_sub_le _ _
        _ ≤ ‖z‖ ^ (k + 1) * (C * ‖v‖) + ‖z‖ ^ (k + 1) * ‖v‖ := by
            rw [norm_smul (z ^ (k + 1)), norm_pow]
            gcongr
        _ = ‖z‖ ^ k * (‖z‖ * (C + 1) * ‖v‖) := by ring
    have hzk : 0 < ‖z‖ ^ k := pow_pos hz0 k
    nlinarith
  by_contra hw0
  have hwpos : 0 < ‖w‖ := norm_pos_iff.2 hw0
  obtain ⟨k, hk⟩ := exists_nat_gt (‖z‖ * (C + 1) * ‖v‖ / ‖w‖)
  exact (hbound k).not_gt ((div_lt_iff₀ hwpos).1 hk)

/-- **Eigenvalues of modulus at least one of a power-bounded operator are semisimple.** If the
powers of a bounded operator `T` on a normed space over `ℝ` or `ℂ` are bounded and `|z| ≥ 1`, then
the maximal generalized `z`-eigenspace of `T` is its `z`-eigenspace: `T` has no Jordan block of
size at least two for the eigenvalue `z`. -/
theorem maxGenEigenspace_eq_eigenspace_of_norm_pow_le {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {T : E →L[𝕜] E} {C : ℝ} (hC : ∀ k : ℕ, ‖T ^ k‖ ≤ C)
    {z : 𝕜} (hz : 1 ≤ ‖z‖) :
    Module.End.maxGenEigenspace (T : E →ₗ[𝕜] E) z = Module.End.eigenspace (T : E →ₗ[𝕜] E) z := by
  set f : Module.End 𝕜 E := (T : E →ₗ[𝕜] E)
  -- The kernels of the powers of `f - z` stop growing at the first step.
  have hker : LinearMap.ker ((f - z • 1) ^ 2) = LinearMap.ker (f - z • 1) := by
    refine le_antisymm (fun v hv ↦ ?_) fun v hv ↦ ?_
    · have hv' : (f - z • 1) ((f - z • 1) v) = 0 := by simpa [sq] using hv
      exact LinearMap.mem_ker.2 (eq_zero_of_norm_pow_le_of_apply_eq hC hz (v := v)
        (w := (f - z • 1) v) (by simp [f]) (by simpa [f, sub_eq_zero] using hv'))
    · simp_all [sq]
  rw [Module.End.maxGenEigenspace_eq_maxGenEigenspace_zero,
    Module.End.maxGenEigenspace_zero_eq_ker_of_ker_sq_eq _ hker, Module.End.eigenspace_def]

/-- **The orbit of a generalized eigenvector for an eigenvalue in the open unit disc is bounded.**
If `‖z‖ < 1` and `v` lies in the maximal generalized `z`-eigenspace of an endomorphism `f` of a
seminormed module with a bounded scalar action of a seminormed commutative ring, then `‖fᵏ v‖` is
bounded in `k`. Neither continuity of `f` nor finiteness of the
dimension is needed. For `‖z‖ = 1` this fails over `ℝ` and `ℂ`: a Jordan block of size two has an
unbounded orbit. -/
theorem _root_.Module.End.exists_forall_norm_pow_apply_le_of_mem_maxGenEigenspace {𝕜 E : Type*}
    [SeminormedCommRing 𝕜] [SeminormedAddCommGroup E] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
    {f : Module.End 𝕜 E} {z : 𝕜} (hz : ‖z‖ < 1) {v : E} (hv : v ∈ f.maxGenEigenspace z) :
    ∃ C : ℝ, ∀ k : ℕ, ‖(f ^ k) v‖ ≤ C := by
  obtain ⟨n, hn⟩ := (f.mem_maxGenEigenspace z v).1 hv
  -- Induct on the order `n` of `v`: the vector `w = f v - z v` has order at most `n - 1`.
  induction n generalizing v with
  | zero => exact ⟨0, fun k ↦ by simp_all⟩
  | succ n ih =>
    have hw : ((f - z • 1) ^ n) (f v - z • v) = 0 := by simpa [pow_succ] using hn
    obtain ⟨C, hC⟩ := ih ((f.mem_maxGenEigenspace z _).2 ⟨n, hw⟩) hw
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
    have hz' : 0 < 1 - ‖z‖ := sub_pos.2 hz
    -- The orbit satisfies `‖fᵏ⁺¹ v‖ ≤ ‖z‖ ‖fᵏ v‖ + C`, and `‖v‖ + C / (1 - ‖z‖)` is preserved.
    refine ⟨‖v‖ + C / (1 - ‖z‖), fun k ↦ ?_⟩
    induction k with
    | zero => simpa using div_nonneg hC0 hz'.le
    | succ k ihk =>
      have hstep : (f ^ (k + 1)) v = z • (f ^ k) v + (f ^ k) (f v - z • v) := by
        simp [pow_succ]
      calc ‖(f ^ (k + 1)) v‖ ≤ ‖z‖ * ‖(f ^ k) v‖ + C := by
            rw [hstep]
            exact norm_add_le_of_le (norm_smul_le _ _) (hC k)
        _ ≤ ‖z‖ * (‖v‖ + C / (1 - ‖z‖)) + C := by gcongr
        _ = ‖z‖ * ‖v‖ + C / (1 - ‖z‖) := by field
        _ ≤ ‖v‖ + C / (1 - ‖z‖) := by
            gcongr
            exact mul_le_of_le_one_left (norm_nonneg v) hz.le

/-- **Sufficient spectral conditions for power boundedness.** Let `T` be a bounded operator on a
complete space whose generalized eigenspaces span the space. If every eigenvalue of `T` has norm at
most one, and every eigenvalue of norm one is semisimple, its maximal generalized eigenspace being
its eigenspace, then the powers of `T` are bounded. The dimension may be infinite and the scalars
may be any nontrivially normed field. -/
theorem exists_forall_norm_pow_le_of_iSup_maxGenEigenspace_eq_top {𝕜 E : Type*}
    [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    {T : E →L[𝕜] E} (hT : ⨆ z : 𝕜, Module.End.maxGenEigenspace (T : E →ₗ[𝕜] E) z = ⊤)
    (hle : ∀ z : 𝕜, Module.End.HasEigenvalue (T : E →ₗ[𝕜] E) z → ‖z‖ ≤ 1)
    (hss : ∀ z : 𝕜, Module.End.HasEigenvalue (T : E →ₗ[𝕜] E) z → ‖z‖ = 1 →
      Module.End.maxGenEigenspace (T : E →ₗ[𝕜] E) z = Module.End.eigenspace (T : E →ₗ[𝕜] E) z) :
    ∃ C : ℝ, ∀ k : ℕ, ‖T ^ k‖ ≤ C := by
  -- By the uniform boundedness principle it is enough that every orbit is bounded.
  refine banach_steinhaus fun v ↦ ?_
  induction (hT ▸ Submodule.mem_top : v ∈ ⨆ z, Module.End.maxGenEigenspace (T : E →ₗ[𝕜] E) z)
    using Submodule.iSup_induction' with
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨C, hC⟩ := hx
    obtain ⟨D, hD⟩ := hy
    exact ⟨C + D, fun k ↦ by simpa using norm_add_le_of_le (hC k) (hD k)⟩
  | mem z x hx =>
    rcases eq_or_ne x 0 with rfl | hx0
    · exact ⟨0, by simp⟩
    have hz : Module.End.HasEigenvalue (T : E →ₗ[𝕜] E) z :=
      (Module.End.HasUnifEigenvector.hasUnifEigenvalue (k := ⊤) ⟨hx, hx0⟩).lt zero_lt_one
    rcases (hle z hz).lt_or_eq with hlt | heq
    · simpa only [← toLinearMap_pow, coe_coe] using
        Module.End.exists_forall_norm_pow_apply_le_of_mem_maxGenEigenspace hlt hx
    · have hev : Module.End.HasEigenvector (T : E →ₗ[𝕜] E) z x :=
        Module.End.hasEigenvector_iff.2 ⟨hss z hz heq ▸ hx, hx0⟩
      refine ⟨‖x‖, fun k ↦ ?_⟩
      rw [← coe_coe, toLinearMap_pow, hev.pow_apply, norm_smul, norm_pow, heq, one_pow, one_mul]

/-- **Spectral characterization of power-bounded operators, split case.** Let `T` be a bounded
operator on a Banach space over `ℝ` or `ℂ` whose generalized eigenspaces span the space. The powers
of `T` are bounded exactly when the spectrum of `T` lies in the closed unit disc and every spectral
value `z` with `|z| = 1` is semisimple: the maximal generalized `z`-eigenspace is the
`z`-eigenspace. -/
theorem exists_forall_norm_pow_le_iff_spectrum_of_iSup_maxGenEigenspace_eq_top {𝕜 E : Type*}
    [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] {T : E →L[𝕜] E}
    (hT : ⨆ z : 𝕜, Module.End.maxGenEigenspace (T : E →ₗ[𝕜] E) z = ⊤) :
    (∃ C : ℝ, ∀ k : ℕ, ‖T ^ k‖ ≤ C) ↔
      (∀ z ∈ spectrum 𝕜 T, ‖z‖ ≤ 1) ∧
        ∀ z ∈ spectrum 𝕜 T, ‖z‖ = 1 →
          Module.End.maxGenEigenspace (T : E →ₗ[𝕜] E) z =
            Module.End.eigenspace (T : E →ₗ[𝕜] E) z := by
  refine ⟨fun ⟨C, hC⟩ ↦ ⟨fun z hz ↦ ?_, fun z _ hz1 ↦ ?_⟩, fun ⟨hle, hss⟩ ↦ ?_⟩
  · exact not_lt.1 fun h ↦ hz (spectrum.mem_resolventSet_of_norm_pow_le hC h)
  · exact maxGenEigenspace_eq_eigenspace_of_norm_pow_le hC hz1.ge
  · have hmem (z : 𝕜) (hz : Module.End.HasEigenvalue (T : E →ₗ[𝕜] E) z) : z ∈ spectrum 𝕜 T :=
      T.spectrum_eq ▸ hz.mem_spectrum
    exact exists_forall_norm_pow_le_of_iSup_maxGenEigenspace_eq_top hT
      (fun z hz ↦ hle z (hmem z hz)) fun z hz ↦ hss z (hmem z hz)

/-- **Spectral characterization of power-bounded operators.** The powers of an operator `T` on a
finite-dimensional complex normed space are bounded exactly when the spectrum of `T` lies in the
closed unit disc and every eigenvalue `z` with `|z| = 1` is semisimple: its maximal generalized
eigenspace is its eigenspace. -/
theorem exists_forall_norm_pow_le_iff_spectrum {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] (T : E →L[ℂ] E) :
    (∃ C : ℝ, ∀ k : ℕ, ‖T ^ k‖ ≤ C) ↔
      (∀ z ∈ spectrum ℂ T, ‖z‖ ≤ 1) ∧
        ∀ z ∈ spectrum ℂ T, ‖z‖ = 1 →
          Module.End.maxGenEigenspace (T : E →ₗ[ℂ] E) z =
            Module.End.eigenspace (T : E →ₗ[ℂ] E) z :=
  have := FiniteDimensional.completeSpace ℂ E
  exists_forall_norm_pow_le_iff_spectrum_of_iSup_maxGenEigenspace_eq_top
    (Module.End.iSup_maxGenEigenspace_eq_top _)

end ContinuousLinearMap
