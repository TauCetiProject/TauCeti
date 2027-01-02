/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Robin.Eigensolution
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.InnerProductSpace.Variational.CompactFormPair.Multiplicity
import TauCeti.Analysis.InnerProductSpace.Variational.CompactFormPair.SuccessiveMinima
import TauCeti.Analysis.InnerProductSpace.Variational.EigenExpansion
import TauCeti.Analysis.InnerProductSpace.Variational.Spectrum
import TauCeti.Analysis.Sobolev.W1p.Interval.AbsolutelyContinuous
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.L2Space.Integral
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Basic
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Basic

/-!
# Robin eigenbases of an interval

A Robin eigenbasis of `[0, L]` for the data `μ, ν` is a sequence of functions `φ n`, with real
numbers `eig n`, such that

`-(φ n)'' = eig n φ n` on `[0, L]`, `(φ n)'(0) = μ φ n 0`, `(φ n)'(L) = ν φ n L`,

and the `φ n` agree almost everywhere on `[0, L]` with a Hilbert basis of `L²(0, L)`. This file
proves that one exists for every `L > 0` and all real `μ, ν`, by the spectral theorem for the
compact form pair `TauCeti.robinFormPair` and the regularity of weak eigenfunctions,
`TauCeti.exists_isRobinEigensolution_iff`. Conversely, every Robin eigenbasis is an eigenbasis of
that pair. So its eigenvalues tend to infinity, and any two Robin eigenbases for the same data have
the same eigenvalues up to order.

It then derives the estimates that make eigenfunction series converge. The functions
`φ n / √(eig n + c)` are orthonormal for the form `q + c ⟪·, ·⟫`, and evaluation at a point of
`[0, L]` is bounded on `H¹(0, L)`, so Bessel's inequality gives `∑ φ n(x)² / (eig n + c) ≤ C` with
`C` independent of `x`. Integrating over `[0, L]` yields `∑ 1 / (eig n + c) < ∞`.

The eigenvalues of the Robin problem are simple, so a Robin eigenbasis is unique up to the order and
the signs of its functions on `[0, L]`.

## Main declarations

* `TauCeti.IsRobinEigenbasis`: Robin eigenbases.
* `TauCeti.exists_isRobinEigenbasis`, `TauCeti.exists_isRobinEigenbasis_and_strictMono`: existence.
* `TauCeti.IsRobinEigenbasis.exists_hilbertBasis_mem_formEigenspace`: a Robin eigenbasis is an
  eigenbasis of the Robin form pair.
* `TauCeti.IsRobinEigenbasis.exists_sum_sq_div_le`: the Bessel bound.
* `TauCeti.IsRobinEigenbasis.exists_summable_inv_and_sq_le`: summability of `1 / (eig n + c)`, with
  the bound `φ n(x)² ≤ C (eig n + c)`.
* `TauCeti.IsRobinEigenbasis.tendsto_eig`: the eigenvalues tend to infinity.
* `TauCeti.IsRobinEigenbasis.eqOn_zero_of_forall_integral_mul_eq_zero`: a continuous function
  orthogonal to every `φ n` vanishes on `[0, L]`.
* `TauCeti.IsRobinEigenbasis.eig_injective`, `TauCeti.IsRobinEigenbasis.exists_eig_eq`: the
  eigenvalues are distinct, and every eigenvalue of the Robin problem is one of them.
* `TauCeti.IsRobinEigenbasis.exists_equiv_eig_eq`,
  `TauCeti.IsRobinEigenbasis.apply_mul_apply_eq`: two Robin eigenbases for the same data differ on
  `[0, L]` only by the order and the signs of their functions.

## References

* G. Barraquand, I. Corwin, Z. Yang, *Stationary measures for integrable polymers on a strip*,
  Invent. Math. 237 (2024), arXiv:2306.05983, Definition 4.1 and (100)–(101) (the boundary value
  problem).
* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*,
  Section 8.6 (Sturm–Liouville eigenfunctions).
-/

public section

noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal InnerProductSpace

namespace TauCeti

variable {L μ ν lam : ℝ}

/-- A **Robin eigenbasis** of `[0, L]` for the boundary data `u'(0) = μ u(0)`, `u'(L) = ν u(L)`:
Robin eigensolutions `φ n` with eigenvalues `eig n` that agree almost everywhere on `[0, L]` with a
Hilbert basis of `L²(0, L)`. The order of the eigenvalues is not prescribed; they are pairwise
distinct by `IsRobinEigenbasis.eig_injective`. -/
structure IsRobinEigenbasis (L μ ν : ℝ) (φ : ℕ → ℝ → ℝ) (eig : ℕ → ℝ) : Prop where
  /-- Each function solves the Robin eigenvalue problem classically. -/
  isRobinEigensolution : ∀ n, IsRobinEigensolution L μ ν (eig n) (φ n)
  /-- The functions represent a Hilbert basis of `L²(0, L)`. -/
  exists_hilbertBasis : ∃ b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Icc 0 L))),
    ∀ n, b n =ᵐ[volume.restrict (Icc 0 L)] φ n

/-- The spectral theorem for the Robin form pair gives a Robin eigenbasis with nondecreasing
eigenvalues. -/
private theorem exists_isRobinEigenbasis_and_monotone (hL : 0 < L) (μ ν : ℝ) :
    ∃ φ eig, IsRobinEigenbasis L μ ν φ eig ∧ Monotone eig := by
  obtain ⟨b, U, eig, hb, hmono, -, hU⟩ := (robinFormPair hL μ ν).exists_ordered_eigenbasis
    (L2.not_finiteDimensional_restrict_of_isOpen volume isOpen_Ioo (nonempty_Ioo.2 hL))
  choose φ hφ hUφ using fun n ↦
    (exists_isRobinEigensolution_iff hL).2 (mem_formEigenspace_robinFormPair_iff.1 (hU n))
  refine ⟨φ, eig, ⟨hφ, ?_⟩, hmono⟩
  rw [← restrict_Ioo_eq_restrict_Icc]
  exact ⟨b, fun n ↦ by rw [← hb, robinFormPair_inclusion]; exact hUφ n⟩

namespace IsRobinEigenbasis

variable {φ φ' : ℕ → ℝ → ℝ} {eig eig' : ℕ → ℝ} {v : ℝ → ℝ}

/-- The interval of a Robin eigenbasis is nondegenerate: for `L ≤ 0` the space `L²(0, L)` is zero
and has no Hilbert basis indexed by `ℕ`. -/
theorem pos (h : IsRobinEigenbasis L μ ν φ eig) : 0 < L := by
  obtain ⟨b, -⟩ := h.exists_hilbertBasis
  by_contra! hL
  have : Subsingleton (Lp ℝ 2 (volume.restrict (Icc 0 L))) :=
    subsingleton_Lp_restrict_of_measure_eq_zero (by simpa [Real.volume_Icc] using hL)
  exact b.orthonormal.ne_zero 0 (Subsingleton.elim _ _)

/-- The functions of a Robin eigenbasis are continuous on the whole line. -/
theorem continuous (h : IsRobinEigenbasis L μ ν φ eig) (n : ℕ) : Continuous (φ n) :=
  (h.isRobinEigensolution n).contDiff.continuous

/-- The functions of a Robin eigenbasis are orthonormal in `L²(0, L)`. -/
theorem integral_mul (h : IsRobinEigenbasis L μ ν φ eig) (m n : ℕ) :
    ∫ x in (0 : ℝ)..L, φ m x * φ n x = if m = n then 1 else 0 := by
  obtain ⟨b, hb⟩ := h.exists_hilbertBasis
  rw [← orthonormal_iff_ite.1 b.orthonormal m n, L2.inner_eq_integral_mul (hb n),
    intervalIntegral.integral_of_le h.pos.le, ← integral_Icc_eq_integral_Ioc]
  exact integral_congr_ae ((hb m).mono fun x hx ↦ by simp only [hx])

/-- **A Robin eigenbasis is an eigenbasis of the Robin form pair.** The functions `φ n` are the
continuous representatives of classes `U n ∈ H¹(0, L)` that lie in the variational eigenspaces of
the pair at `eig n` and whose values are a Hilbert basis of `L²(0, L)`. -/
theorem exists_hilbertBasis_mem_formEigenspace (h : IsRobinEigenbasis L μ ν φ eig) :
    ∃ (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict ((⟨Ioo 0 L, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ))))
      (U : ℕ → W1p volume ⟨Ioo 0 L, isOpen_Ioo⟩ 2),
      (∀ n, (robinFormPair h.pos μ ν).inclusion (U n) = b n) ∧
      (∀ n, U n ∈ (robinFormPair h.pos μ ν).formEigenspace (eig n)) ∧
      ∀ n, ∀ x : Icc 0 L, W1p.intervalRepresentativeL h.pos (U n) x = φ n x := by
  choose U hUr hU _ using fun n ↦ W1p.exists_intervalRepresentativeL_eq_of_contDiff (p := 2) h.pos
    ((h.isRobinEigensolution n).contDiff.of_le one_le_two)
  have hbasis := h.exists_hilbertBasis
  rw [← restrict_Ioo_eq_restrict_Icc] at hbasis
  obtain ⟨b, hb⟩ := hbasis
  refine ⟨b, U, fun n ↦ ?_, fun n ↦ mem_formEigenspace_robinFormPair_iff.2
    ((h.isRobinEigensolution n).robinForm_eq h.pos (hU n)), hUr⟩
  rw [robinFormPair_inclusion]
  exact Lp.ext ((hU n).trans (hb n).symm)

/-- **The Bessel bound.** There are constants `c`, `C` such that `eig n + c > 0` for every `n` and
`∑ φ n(x)² / (eig n + c) ≤ C` for every `x ∈ [0, L]`. -/
theorem exists_sum_sq_div_le (h : IsRobinEigenbasis L μ ν φ eig) :
    ∃ c C, (∀ n, 0 < eig n + c) ∧
      ∀ s : Finset ℕ, ∀ x ∈ Icc 0 L, ∑ n ∈ s, φ n x ^ 2 / (eig n + c) ≤ C := by
  obtain ⟨b, U, hb, hU, hUr⟩ := h.exists_hilbertBasis_mem_formEigenspace
  set P := robinFormPair h.pos μ ν
  obtain ⟨c, hc⟩ := P.exists_shift_isCoercive
  have hB := hc c le_rfl
  have horth : Orthonormal ℝ fun n ↦ P.inclusion (U n) := by simpa only [hb] using b.orthonormal
  have heq (n : ℕ) (w : W1p volume ⟨Ioo 0 L, isOpen_Ioo⟩ 2) :
      (P.shift c).form (U n) w = (eig n + c) * ⟪P.inclusion (U n), P.inclusion w⟫_ℝ := by
    rw [CompactFormPair.shift_form_apply, CompactFormPair.mem_formEigenspace.1 (hU n),
      RCLike.ofReal_real_eq_id, id, id, add_mul]
  obtain ⟨κ, hκ, hle⟩ := id hB
  set R := W1p.intervalRepresentativeL (p := 2) h.pos
  refine ⟨c, ‖R‖ ^ 2 / κ, fun n ↦ hB.pos_of_forall_apply_eq_smul_inner P.inclusion
    (fun h0 ↦ horth.ne_zero n (by simp [h0])) (heq n), fun s x hx ↦ ?_⟩
  -- Apply Bessel's inequality to the evaluation at `x`.
  let ℓ : W1p volume ⟨Ioo 0 L, isOpen_Ioo⟩ 2 →L[ℝ] ℝ :=
    (ContinuousMap.evalCLM ℝ (⟨x, hx⟩ : Icc 0 L)).comp R
  have hℓ (n : ℕ) : ℓ (U n) = φ n x := hUr n ⟨x, hx⟩
  have hnorm : ‖ℓ‖ ≤ ‖R‖ := ℓ.opNorm_le_bound R.opNorm_nonneg fun u ↦
    ((R u).norm_coe_le_norm _).trans (R.le_opNorm u)
  have h1 := sum_apply_sq_div_le_norm_sq_div (B := (P.shift c).form.toLinearMap₁₂)
    (J := P.inclusion.toLinearMap) hκ hle horth heq ℓ s
  simp only [hℓ] at h1
  exact h1.trans (by gcongr)

/-- There are constants `c`, `C` such that `eig n + c > 0` for every `n`, the reciprocals
`1 / (eig n + c)` are summable, and `φ n(x)² ≤ C (eig n + c)` for every `x ∈ [0, L]`. -/
theorem exists_summable_inv_and_sq_le (h : IsRobinEigenbasis L μ ν φ eig) :
    ∃ c C, (∀ n, 0 < eig n + c) ∧ (Summable fun n ↦ (eig n + c)⁻¹) ∧
      ∀ n, ∀ x ∈ Icc 0 L, φ n x ^ 2 ≤ C * (eig n + c) := by
  obtain ⟨c, C, hpos, hC⟩ := h.exists_sum_sq_div_le
  refine ⟨c, C, hpos, summable_of_sum_le (c := L * C) (fun n ↦ (inv_pos.2 (hpos n)).le)
    fun s ↦ ?_, fun n x hx ↦ ?_⟩
  · have hint (n : ℕ) : IntervalIntegrable (fun x ↦ φ n x ^ 2 / (eig n + c)) volume 0 L :=
      (((h.continuous n).pow 2).div_const _).intervalIntegrable _ _
    calc ∑ n ∈ s, (eig n + c)⁻¹ = ∫ x in (0 : ℝ)..L, ∑ n ∈ s, φ n x ^ 2 / (eig n + c) := by
          rw [intervalIntegral.integral_finsetSum fun n _ ↦ hint n]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [intervalIntegral.integral_div]
          simp only [sq, h.integral_mul n n, ite_true, one_div]
      _ ≤ ∫ _ in (0 : ℝ)..L, C := intervalIntegral.integral_mono_on h.pos.le
          (by simpa only [Finset.sum_fn] using IntervalIntegrable.sum s fun n _ ↦ hint n)
          intervalIntegrable_const (hC s)
      _ = L * C := by simp
  · simpa [div_le_iff₀ (hpos n)] using hC {n} x hx

/-- The eigenvalues of a Robin eigenbasis tend to infinity. -/
theorem tendsto_eig (h : IsRobinEigenbasis L μ ν φ eig) : Tendsto eig atTop atTop := by
  obtain ⟨b, U, hb, hU, -⟩ := h.exists_hilbertBasis_mem_formEigenspace
  rw [← Nat.cofinite_eq_atTop]
  exact CompactFormPair.tendsto_eigenvalue_cofinite_atTop
    (CompactFormPair.linearIndependent_of_orthonormal_inclusion
      (P := robinFormPair h.pos μ ν) (by simpa only [hb] using b.orthonormal)) hU

/-- **Completeness.** A function continuous on `[0, L]` and orthogonal to every function of a
Robin eigenbasis vanishes on `[0, L]`. -/
theorem eqOn_zero_of_forall_integral_mul_eq_zero (h : IsRobinEigenbasis L μ ν φ eig) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 L)) (h0 : ∀ n, ∫ y in (0 : ℝ)..L, φ n y * g y = 0) :
    EqOn g 0 (Icc 0 L) := by
  obtain ⟨b, hb⟩ := h.exists_hilbertBasis
  have hmem : MemLp g 2 (volume.restrict (Icc 0 L)) :=
    hg.memLp_restrict_Icc 2
  have hzero : hmem.toLp g = 0 := b.eq_zero_of_forall_inner_eq_zero fun n ↦ by
    have h1 := h0 n
    rw [intervalIntegral.integral_of_le h.pos.le, ← integral_Icc_eq_integral_Ioc] at h1
    rw [real_inner_comm, L2.inner_eq_integral_mul hmem.coeFn_toLp]
    exact (integral_congr_ae ((hb n).mono fun y hy ↦ by simp only [hy])).trans h1
  have hae := hmem.coeFn_toLp
  rw [hzero] at hae
  exact Measure.eqOn_Icc_of_ae_eq volume h.pos.ne (hae.symm.trans (Lp.coeFn_zero ℝ 2 _)) hg
    continuousOn_const

/-- The functions of a Robin eigenbasis do not vanish at `0`. -/
theorem apply_zero_ne_zero (h : IsRobinEigenbasis L μ ν φ eig) (n : ℕ) : φ n 0 ≠ 0 := fun h0 ↦ by
  have h1 : ∫ x in (0 : ℝ)..L, φ n x * φ n x = 0 := by
    refine intervalIntegral.integral_zero_ae (.of_forall fun x hx ↦ ?_)
    rw [uIoc_of_le h.pos.le] at hx
    simp [(h.isRobinEigensolution n).eqOn_zero h0 (Ioc_subset_Icc_self hx)]
  simp [h.integral_mul n n] at h1

/-- **The eigenvalues of a Robin eigenbasis are pairwise distinct.** -/
theorem eig_injective (h : IsRobinEigenbasis L μ ν φ eig) : Function.Injective eig := by
  intro m n hmn
  by_contra hne
  have hm := h.isRobinEigensolution m
  rw [hmn] at hm
  -- `φ m` and `φ n` are proportional on `[0, L]`; take the inner product with `φ n`.
  have h1 : ∫ x in (0 : ℝ)..L, φ m 0 * (φ n x * φ n x) =
      ∫ x in (0 : ℝ)..L, φ n 0 * (φ m x * φ n x) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le h.pos.le] at hx
    simp only [← mul_assoc, hm.apply_zero_mul_eq (h.isRobinEigensolution n) hx]
  simp [h.integral_mul, hne, h.apply_zero_ne_zero m] at h1

/-- Every eigenvalue of the Robin problem occurs in a Robin eigenbasis. For a Robin eigensolution
`v`, the condition `v 0 ≠ 0` says that `v` is not identically zero on `[0, L]`
(`IsRobinEigensolution.eqOn_zero`). -/
theorem exists_eig_eq (h : IsRobinEigenbasis L μ ν φ eig) (hv : IsRobinEigensolution L μ ν lam v)
    (h0 : v 0 ≠ 0) : ∃ n, eig n = lam := by
  by_contra! hne
  exact h0 (h.eqOn_zero_of_forall_integral_mul_eq_zero hv.contDiff.continuous.continuousOn
    (fun n ↦ (h.isRobinEigensolution n).integral_mul_eq_zero hv h.pos.le (hne n))
    (left_mem_Icc.2 h.pos.le))

/-- **Uniqueness up to signs.** If `eig' n = eig m` for two Robin eigenbases with the same boundary
data, then `φ' n = ± φ m` on `[0, L]`; equivalently, `φ' n(x) φ' n(y) = φ m(x) φ m(y)`. -/
theorem apply_mul_apply_eq (h : IsRobinEigenbasis L μ ν φ eig)
    (h' : IsRobinEigenbasis L μ ν φ' eig') {m n : ℕ} (hmn : eig' n = eig m) {x y : ℝ}
    (hx : x ∈ Icc 0 L) (hy : y ∈ Icc 0 L) : φ' n x * φ' n y = φ m x * φ m y := by
  have hn := h'.isRobinEigensolution n
  rw [hmn] at hn
  have hprop {z : ℝ} (hz : z ∈ Icc 0 L) : φ m 0 * φ' n z = φ' n 0 * φ m z :=
    (h.isRobinEigensolution m).apply_zero_mul_eq hn hz
  -- Both functions have norm one, so their values at `0` have the same square.
  have hsq : φ m 0 ^ 2 = φ' n 0 ^ 2 := by
    have h1 : ∫ z in (0 : ℝ)..L, φ m 0 ^ 2 * (φ' n z * φ' n z) =
        ∫ z in (0 : ℝ)..L, φ' n 0 ^ 2 * (φ m z * φ m z) := by
      refine intervalIntegral.integral_congr fun z hz ↦ ?_
      rw [uIcc_of_le h.pos.le] at hz
      linear_combination (φ m 0 * φ' n z + φ' n 0 * φ m z) * hprop hz
    simpa [h.integral_mul, h'.integral_mul] using h1
  refine mul_left_cancel₀ (pow_ne_zero 2 (h.apply_zero_ne_zero m)) ?_
  linear_combination φ m 0 * φ' n y * hprop hx + φ' n 0 * φ m x * hprop hy - φ m x * φ m y * hsq

/-- **Uniqueness up to order.** Two Robin eigenbases with the same boundary data have the same
eigenvalues, up to a permutation of the indices. -/
theorem exists_equiv_eig_eq (h : IsRobinEigenbasis L μ ν φ eig)
    (h' : IsRobinEigenbasis L μ ν φ' eig') : ∃ σ : ℕ ≃ ℕ, ∀ n, eig (σ n) = eig' n := by
  obtain ⟨b, U, hb, hU, -⟩ := h.exists_hilbertBasis_mem_formEigenspace
  obtain ⟨b', U', hb', hU', -⟩ := h'.exists_hilbertBasis_mem_formEigenspace
  exact CompactFormPair.exists_equiv_eigenvalue_eq hb' hU' hb hU

end IsRobinEigenbasis

/-- For every `L > 0` and all real `μ, ν` there is a Robin eigenbasis with strictly increasing
eigenvalues. -/
theorem exists_isRobinEigenbasis_and_strictMono (hL : 0 < L) (μ ν : ℝ) :
    ∃ φ eig, IsRobinEigenbasis L μ ν φ eig ∧ StrictMono eig :=
  let ⟨φ, eig, h, hmono⟩ := exists_isRobinEigenbasis_and_monotone hL μ ν
  ⟨φ, eig, h, hmono.strictMono_of_injective h.eig_injective⟩

/-- **Existence of a Robin eigenbasis** for every `L > 0` and all real `μ, ν`. -/
theorem exists_isRobinEigenbasis (hL : 0 < L) (μ ν : ℝ) :
    ∃ φ eig, IsRobinEigenbasis L μ ν φ eig :=
  let ⟨φ, eig, h, _⟩ := exists_isRobinEigenbasis_and_strictMono hL μ ν
  ⟨φ, eig, h⟩

end TauCeti
