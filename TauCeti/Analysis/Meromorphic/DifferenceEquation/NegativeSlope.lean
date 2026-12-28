/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Quotient.Basic
public import TauCeti.Analysis.Meromorphic.DifferenceEquation.Basic
import TauCeti.Analysis.Matrix.GeneralLinearGroup.ContinuousLinearEquiv
import TauCeti.Analysis.Normed.Module.BackwardRecurrence
import TauCeti.LinearAlgebra.LinearMap.Coprod

/-!
# Negative integral slopes for analytic difference equations

Over a complete nontrivially normed field, the operator `x ↦ x(qz) - z^d Cx(z)` on
meromorphic vector germs has a complement to its image consisting of the polynomials of
degree less than `d` when the dilation is contracting and the constant matrix `C` is
invertible. Multiplication by the system matrix `z^d C` carries the difference differential
`(z^d C)⁻¹ σ_q - 1` to this normalized operator, so the kernel and cokernel compute the local
difference cohomology. The finite principal part is solved from its lowest coefficient upwards.
The Taylor tail is solved backwards on a space of bounded weighted sequences, where sufficiently
late coefficients give a contraction.

For `d > 0`, a unit `q`, a constant matrix `C` and an integer `b`, each meromorphic vector
germ admits a unique Laurent polynomial `x` supported in exponents below `b` such that
`x(qz) - z^d Cx(z)` agrees with the germ in every exponent below `b`. The operator preserves
and reflects vanishing of the coefficients below `b`. Neither result requires completeness,
contraction or invertibility of `C`.

## References

* J.-P. Ramis, J. Sauloy and C. Zhang, *Local analytic classification of q-difference
  equations*, Astérisque 355 (2013), §3.1 and Appendix A.7.
-/

public noncomputable section

open Function HahnSeries
open scoped Matrix NNReal

namespace TauCeti.meromorphicGerms

section Matrix

variable {𝕜 ι : Type*} [NontriviallyNormedField 𝕜] [Fintype ι]

local notation "K" => meromorphicGerms 𝕜 0

private theorem vectorLaurentCoeff_rescaleSubMonomial_eq_zero_iff (q : 𝕜ˣ) (d : ℕ)
    (C : Matrix ι ι 𝕜) {x : ι → K} {m : ℤ} (h : vectorLaurentCoeff (m - d) x = 0) :
    vectorLaurentCoeff m (rescaleSubMonomial q d C x) = 0 ↔ vectorLaurentCoeff m x = 0 := by
  rw [vectorLaurentCoeff_rescaleSubMonomial, h, Matrix.mulVec_zero, sub_zero, smul_eq_zero]
  simp [zpow_ne_zero _ (Units.ne_zero q)]

/-- Embed the coefficient vectors of a polynomial of degree less than `d` as meromorphic
germs at zero. -/
def polynomialDegreeLTToGerm (d : ℕ) : (Fin d → ι → 𝕜) →ₗ[𝕜] (ι → K) :=
  LinearMap.pi fun i ↦ ∑ j : Fin d,
    ((LinearMap.proj i : (ι → 𝕜) →ₗ[𝕜] 𝕜).comp (LinearMap.proj j)).smulRight
      (coordinate (0 : 𝕜) ^ (j : ℕ))

omit [Fintype ι] in
/-- Evaluate the polynomial at the meromorphic coordinate germ. -/
@[simp]
theorem polynomialDegreeLTToGerm_apply (d : ℕ) (a : Fin d → ι → 𝕜) (i : ι) :
    polynomialDegreeLTToGerm d a i = ∑ j : Fin d, a j i • coordinate (0 : 𝕜) ^ (j : ℕ) := by
  simp [polynomialDegreeLTToGerm]

omit [Fintype ι] in
/-- The Laurent coefficients are the input coefficients in degrees `0 ≤ m < d` and zero
in every other degree. -/
theorem coeff_laurentSeries_polynomialDegreeLTToGerm (d : ℕ) (a : Fin d → ι → 𝕜)
    (i : ι) (m : ℤ) :
    (laurentSeries 0 (polynomialDegreeLTToGerm d a i)).coeff m =
      if h : 0 ≤ m ∧ m < d then a ⟨m.toNat, by omega⟩ i else 0 := by
  classical
  have hsum : (laurentSeries 0 (polynomialDegreeLTToGerm d a i)).coeff m =
      ∑ j : Fin d, if m = (j : ℕ) then a j i else 0 := by
    simp only [polynomialDegreeLTToGerm_apply, map_sum, HahnSeries.coeff_sum]
    apply Finset.sum_congr rfl
    intro j _
    simpa only [vectorLaurentCoeff_apply, vectorLaurentMonomial_apply,
      zpow_natCast, ite_apply, Pi.zero_apply] using
      congrFun (vectorLaurentCoeff_vectorLaurentMonomial (j : ℕ) m (a j)) i
  rw [hsum]
  split_ifs with h
  · let j : Fin d := ⟨m.toNat, by omega⟩
    have hj : m = (j : ℕ) := by dsimp [j]; omega
    rw [Finset.sum_eq_single j, ite_eq_left hj]
    · intro k _ hkj
      refine ite_eq_right fun hk ↦ hkj ?_
      apply Fin.ext
      omega
    · simp
  · refine Finset.sum_eq_zero fun j _ ↦ ite_eq_right ?_
    have hj := j.isLt
    omega

omit [Fintype ι] in
/-- At each index of the input, the Laurent coefficient recovers that input coefficient. -/
@[simp↓]
theorem coeff_laurentSeries_polynomialDegreeLTToGerm_fin {d : ℕ} (a : Fin d → ι → 𝕜)
    (i : ι) (j : Fin d) :
    (laurentSeries 0 (polynomialDegreeLTToGerm d a i)).coeff (j : ℕ) = a j i := by
  have hj := j.isLt
  rw [coeff_laurentSeries_polynomialDegreeLTToGerm, dite_eq_left (by omega)]
  exact congrArg (fun k ↦ a k i) (Fin.ext (Int.toNat_natCast _))

omit [Fintype ι] in
/-- Outside degrees `0 ≤ m < d`, the Laurent coefficient is zero. -/
@[simp↓]
theorem coeff_laurentSeries_polynomialDegreeLTToGerm_eq_zero {d : ℕ} (a : Fin d → ι → 𝕜)
    (i : ι) {m : ℤ} (hm : m < 0 ∨ d ≤ m) :
    (laurentSeries 0 (polynomialDegreeLTToGerm d a i)).coeff m = 0 := by
  rw [coeff_laurentSeries_polynomialDegreeLTToGerm, dite_eq_right (by omega)]

omit [Fintype ι] in
/-- A vector germ comes from a polynomial of degree less than `d` exactly when its
Laurent coefficients vanish outside degrees `0 ≤ m < d`. -/
theorem mem_range_polynomialDegreeLTToGerm_iff (d : ℕ) (y : ι → K) :
    y ∈ LinearMap.range (polynomialDegreeLTToGerm d) ↔
      ∀ (m : ℤ), (m < 0 ∨ d ≤ m) → ∀ i, (laurentSeries 0 (y i)).coeff m = 0 := by
  constructor
  · rintro ⟨a, rfl⟩ m hm i
    exact coeff_laurentSeries_polynomialDegreeLTToGerm_eq_zero a i hm
  · intro hy
    refine ⟨fun j ↦ vectorLaurentCoeff (j : ℕ) y, vectorLaurentCoeff_injective ?_⟩
    funext m i
    simp only [vectorLaurentCoeff_apply, coeff_laurentSeries_polynomialDegreeLTToGerm]
    split_ifs with h
    · rw [Int.toNat_of_nonneg h.1]
    · exact (hy m (by omega) i).symm

/-- The normalized operator preserves and reflects every lower bound on Laurent
exponents. Only the leading scalar must be invertible, so `C` may be singular. -/
theorem vectorLaurentCoeff_rescaleSubMonomial_eq_zero_below_iff (q : 𝕜ˣ)
    {d : ℕ} (hd : 0 < d) (C : Matrix ι ι 𝕜) (x : ι → K) (b : ℤ) :
    (∀ m < b, vectorLaurentCoeff m (rescaleSubMonomial q d C x) = 0) ↔
      ∀ m < b, vectorLaurentCoeff m x = 0 := by
  constructor
  · intro hx
    obtain ⟨N, hN⟩ := exists_vectorLaurentCoeff_lower_bound x
    have h (n : ℕ) : ∀ m < b, m < -(N : ℤ) + n → vectorLaurentCoeff m x = 0 := by
      induction n with
      | zero => exact fun m _ hm ↦ hN m (by omega)
      | succ n ih =>
        exact fun m hm hmn ↦ (vectorLaurentCoeff_rescaleSubMonomial_eq_zero_iff q d C
          (ih (m - d) (by omega) (by omega))).mp (hx m hm)
    exact fun m hm ↦ h (b + N).toNat m hm (by omega)
  · exact fun h m hm ↦ (vectorLaurentCoeff_rescaleSubMonomial_eq_zero_iff q d C
      (h (m - d) (by omega))).mpr (h m hm)

/-- Solve the normalized difference equation below any integer cutoff with a unique
Laurent polynomial supported strictly below that cutoff. Taking `b = 0` solves the
principal part. Neither convergence estimates nor invertibility of `C` are needed. -/
theorem existsUnique_rescaleSubMonomial_below (q : 𝕜ˣ)
    {d : ℕ} (hd : 0 < d) (C : Matrix ι ι 𝕜) (y : ι → K) (b : ℤ) :
    ∃! z, (∀ m < b, vectorLaurentCoeff m (y - rescaleSubMonomial q d C z) = 0) ∧
      ∀ m ≥ b, vectorLaurentCoeff m z = 0 := by
  obtain ⟨N, hN⟩ := exists_vectorLaurentCoeff_lower_bound y
  have aux (n : ℕ) (u : ι → K) (hu : ∀ m < b - n, vectorLaurentCoeff m u = 0) :
      ∃ z, (∀ m < b, vectorLaurentCoeff m (u - rescaleSubMonomial q d C z) = 0) ∧
        ∀ m ≥ b, vectorLaurentCoeff m z = 0 := by
    induction n generalizing u with
    | zero => exact ⟨0, by simpa using hu, by simp⟩
    | succ n ih =>
      let k : ℤ := b - (n + 1 : ℕ)
      let z := vectorLaurentMonomial k (((q : 𝕜) ^ k)⁻¹ • vectorLaurentCoeff k u)
      have hz : ∀ m < b - n, vectorLaurentCoeff m (u - rescaleSubMonomial q d C z) = 0 := by
        intro m hm
        rw [map_sub, vectorLaurentCoeff_rescaleSubMonomial]
        dsimp only [z]
        rw [vectorLaurentCoeff_vectorLaurentMonomial, vectorLaurentCoeff_vectorLaurentMonomial,
          ite_eq_right (show m - d ≠ k by dsimp [k]; omega), Matrix.mulVec_zero, sub_zero]
        by_cases hmk : m = k
        · subst m
          simp [smul_smul, zpow_ne_zero _ (Units.ne_zero q)]
        · rw [ite_eq_right hmk, smul_zero, sub_zero]
          exact hu _ (by dsimp [k] at hmk; omega)
      obtain ⟨w, hw, hw'⟩ := ih _ hz
      refine ⟨z + w, by simpa only [map_add, sub_sub] using hw, fun m hm ↦ ?_⟩
      rw [map_add, hw' m hm, add_zero, vectorLaurentCoeff_vectorLaurentMonomial,
        ite_eq_right (by dsimp [k]; omega)]
  obtain ⟨z, hz, hz'⟩ := aux (b + N).toNat y fun m hm ↦ hN m (by omega)
  refine ⟨z, ⟨hz, hz'⟩, ?_⟩
  rintro w ⟨hw, hw'⟩
  have h := (vectorLaurentCoeff_rescaleSubMonomial_eq_zero_below_iff q hd C (w - z) b).mp
    (fun m hm ↦ by
      rw [map_sub, map_sub, sub_eq_zero]
      have h₁ := hw m hm
      have h₂ := hz m hm
      rw [map_sub, sub_eq_zero] at h₁ h₂
      exact h₁.symm.trans h₂)
  apply vectorLaurentCoeff_injective
  funext m
  change vectorLaurentCoeff m w = vectorLaurentCoeff m z
  rcases lt_or_ge m b with hm | hm
  · exact sub_eq_zero.mp (by simpa only [map_sub] using h m hm)
  · rw [hz' m hm, hw' m hm]

/-- For positive `d`, the normalized difference operator has trivial kernel for every unit
dilation and every constant matrix. -/
theorem rescaleSubMonomial_injective (q : 𝕜ˣ) {d : ℕ} (hd : 0 < d) (C : Matrix ι ι 𝕜) :
    Injective (rescaleSubMonomial q d C) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  apply vectorLaurentCoeff_injective
  funext m
  change vectorLaurentCoeff m x = vectorLaurentCoeff m 0
  rw [map_zero]
  exact (vectorLaurentCoeff_rescaleSubMonomial_eq_zero_below_iff q hd C x (m + 1)).mp
    (by simp [hx]) m (by omega)

variable [DecidableEq ι]

private theorem vectorLaurentCoeff_rescaleSubMonomial_natAdd (q : 𝕜ˣ) (d : ℕ)
    (C : Matrix.GeneralLinearGroup ι 𝕜) (x : ι → K) (n : ℕ) :
    vectorLaurentCoeff (↑(n + d)) (rescaleSubMonomial q d (C : Matrix ι ι 𝕜) x) =
      (q : 𝕜) ^ (n + d) • vectorLaurentCoeff (↑(n + d)) x -
        C.toContinuousLinearEquiv (vectorLaurentCoeff n x) := by
  have hshift : ((n + d : ℕ) : ℤ) - d = (n : ℤ) := by omega
  rw [vectorLaurentCoeff_rescaleSubMonomial, hshift, zpow_natCast]
  simp

private theorem exists_rescaleSubMonomial_taylor_tail [CompleteSpace 𝕜]
    (q : 𝕜ˣ) (hq : ‖(q : 𝕜)‖ < 1)
    {d : ℕ} (hd : 0 < d) (C : Matrix.GeneralLinearGroup ι 𝕜) (y : ι → K) :
    ∃ x, (∀ m < 0, vectorLaurentCoeff m x = 0) ∧
      ∀ m : ℤ, d ≤ m →
        vectorLaurentCoeff m (rescaleSubMonomial q d (C : Matrix ι ι 𝕜) x) =
          vectorLaurentCoeff m y := by
  obtain ⟨r, M, hr, hy⟩ := exists_weighted_vectorLaurentCoeff_bound y
  obtain ⟨c, A, ha, hc⟩ := exists_weighted_backwardRecurrence hq
    (norm_pos_iff.mp hr) hd C.toContinuousLinearEquiv
    (fun n ↦ vectorLaurentCoeff n y) hy
  obtain ⟨x, hx, hx'⟩ := exists_vector_of_weighted_laurentCoeff hr ha
  refine ⟨x, hx, fun m hm ↦ ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = ↑(n + d) := ⟨(m - d).toNat, by omega⟩
  rw [vectorLaurentCoeff_rescaleSubMonomial_natAdd, hx', hx']
  exact hc n

private theorem eq_zero_of_rescaleSubMonomial_coeff_zero (q : 𝕜ˣ) (hq : ‖(q : 𝕜)‖ < 1)
    {d : ℕ} (hd : 0 < d) (C : Matrix.GeneralLinearGroup ι 𝕜) (x : ι → K)
    (hx : ∀ m : ℤ, (m < 0 ∨ d ≤ m) →
      vectorLaurentCoeff m (rescaleSubMonomial q d (C : Matrix ι ι 𝕜) x) = 0) : x = 0 := by
  have hn := (vectorLaurentCoeff_rescaleSubMonomial_eq_zero_below_iff q hd _ x 0).mp
    (fun m hm ↦ hx m (.inl hm))
  obtain ⟨r, M, hr, hb⟩ := exists_weighted_vectorLaurentCoeff_bound x
  have he (n : ℕ) :
      (q : 𝕜) ^ (n + d) • vectorLaurentCoeff (↑(n + d)) x -
        C.toContinuousLinearEquiv (vectorLaurentCoeff n x) = 0 := by
    rw [← vectorLaurentCoeff_rescaleSubMonomial_natAdd]
    exact hx (↑(n + d)) (.inr (by omega))
  have hz := eq_zero_of_weighted_backwardRecurrence hq
    (norm_pos_iff.mp hr) hd C.toContinuousLinearEquiv hb he
  apply vectorLaurentCoeff_injective
  funext m
  have h : vectorLaurentCoeff m x = 0 := by
    by_cases hm : m < 0
    · exact hn m hm
    · have hm' : (m.toNat : ℤ) = m := by omega
      rw [← hm']
      exact congrFun hz m.toNat
  exact h.trans (map_zero _).symm

/-- For a contracting dilation, a positive degree bound `d` and an invertible constant matrix
`C`, any vector germ `x` for which `rescaleSubMonomial q d C.val x` is a vector polynomial of
degree less than `d` must be zero. -/
theorem eq_zero_of_rescaleSubMonomial_mem_range (q : 𝕜ˣ) (hq : ‖(q : 𝕜)‖ < 1)
    {d : ℕ} (hd : 0 < d) (C : GL ι 𝕜) {x : ι → K}
    (hx : rescaleSubMonomial q d C.val x ∈ LinearMap.range (polynomialDegreeLTToGerm d)) :
    x = 0 := by
  apply eq_zero_of_rescaleSubMonomial_coeff_zero q hq hd C x
  intro m hm
  funext i
  simpa only [vectorLaurentCoeff_apply, Pi.zero_apply] using
    (mem_range_polynomialDegreeLTToGerm_iff d _).mp hx m hm i

variable [CompleteSpace 𝕜]

/-- Each meromorphic vector germ is the sum of an image under the normalized negative-slope
difference map and a polynomial of degree less than `d`. -/
private theorem rescaleSubMonomial_coprod_surjective (q : 𝕜ˣ) (hq : ‖(q : 𝕜)‖ < 1)
    {d : ℕ} (hd : 0 < d) (C : Matrix.GeneralLinearGroup ι 𝕜) :
    Surjective ((rescaleSubMonomial q d (C : Matrix ι ι 𝕜)).coprod
      (polynomialDegreeLTToGerm d)) := by
  intro y
  let D := rescaleSubMonomial q d (C : Matrix ι ι 𝕜)
  obtain ⟨z, ⟨hz, -⟩, -⟩ := existsUnique_rescaleSubMonomial_below q hd _ y 0
  obtain ⟨w, hw, hw'⟩ := exists_rescaleSubMonomial_taylor_tail q hq hd C (y - D z)
  let r := y - D z - D w
  have hr (m : ℤ) (hm : m < 0 ∨ d ≤ m) : vectorLaurentCoeff m r = 0 := by
    dsimp only [r]
    rw [map_sub]
    rcases hm with hm | hm
    · rw [hz m hm, (vectorLaurentCoeff_rescaleSubMonomial_eq_zero_iff q d _
        (hw (m - d) (by omega))).mpr (hw m hm), sub_zero]
    · rw [hw' m hm, sub_self]
  obtain ⟨a, ha⟩ := (mem_range_polynomialDegreeLTToGerm_iff d r).2
    fun m hm i ↦ by simpa only [vectorLaurentCoeff_apply, Pi.zero_apply] using congrFun (hr m hm) i
  refine ⟨(z + w, a), ?_⟩
  rw [LinearMap.coprod_apply, ha, map_add]
  dsimp only [r, D]
  abel

private theorem rescaleSubMonomial_coprod_bijective (q : 𝕜ˣ) (hq : ‖(q : 𝕜)‖ < 1)
    {d : ℕ} (hd : 0 < d) (C : Matrix.GeneralLinearGroup ι 𝕜) :
    Bijective ((rescaleSubMonomial q d (C : Matrix ι ι 𝕜)).coprod
      (polynomialDegreeLTToGerm d)) := by
  refine ⟨LinearMap.ker_eq_bot.mp ?_, rescaleSubMonomial_coprod_surjective q hq hd C⟩
  rw [Submodule.eq_bot_iff]
  rintro ⟨x, a⟩ h
  have e := LinearMap.mem_ker.mp h
  rw [LinearMap.coprod_apply] at e
  have hx : x = 0 := eq_zero_of_rescaleSubMonomial_mem_range q hq hd C
    ⟨-a, by rw [map_neg]; exact (eq_neg_of_add_eq_zero_left e).symm⟩
  subst x
  have ea : polynomialDegreeLTToGerm d a = 0 := by simpa using e
  suffices a = 0 by simp [this]
  funext j i
  have ha := congrArg (vectorLaurentCoeff (j : ℕ)) ea
  rw [map_zero] at ha
  simpa only [Pi.zero_apply, vectorLaurentCoeff_apply,
    coeff_laurentSeries_polynomialDegreeLTToGerm_fin] using congrFun ha i

/-- The normalized negative-slope equation splits meromorphic vector germs into an image
and a polynomial of degree less than `d`. Both the solution and the polynomial are unique. -/
def rescaleSubMonomialEquiv (q : 𝕜ˣ) (hq : ‖(q : 𝕜)‖ < 1)
    {d : ℕ} (hd : 0 < d) (C : Matrix.GeneralLinearGroup ι 𝕜) :
    ((ι → K) × (Fin d → ι → 𝕜)) ≃ₗ[𝕜] (ι → K) :=
  LinearEquiv.ofBijective ((rescaleSubMonomial q d (C : Matrix ι ι 𝕜)).coprod
    (polynomialDegreeLTToGerm d))
    (rescaleSubMonomial_coprod_bijective q hq hd C)

/-- The splitting sends a solution and polynomial coefficients to their combined right-hand side. -/
@[simp]
theorem rescaleSubMonomialEquiv_apply (q : 𝕜ˣ) (hq : ‖(q : 𝕜)‖ < 1)
    {d : ℕ} (hd : 0 < d) (C : Matrix.GeneralLinearGroup ι 𝕜)
    (x : ι → K) (a : Fin d → ι → 𝕜) :
    rescaleSubMonomialEquiv q hq hd C (x, a) =
      rescaleSubMonomial q d (C : Matrix ι ι 𝕜) x + polynomialDegreeLTToGerm d a := by
  rw [rescaleSubMonomialEquiv, LinearEquiv.ofBijective_apply, LinearMap.coprod_apply]

/-- The inverse splitting recovers the solution and coefficients from a known decomposition. -/
@[simp]
theorem rescaleSubMonomialEquiv_symm_apply (q : 𝕜ˣ) (hq : ‖(q : 𝕜)‖ < 1)
    {d : ℕ} (hd : 0 < d) (C : Matrix.GeneralLinearGroup ι 𝕜)
    (x : ι → K) (a : Fin d → ι → 𝕜) :
    (rescaleSubMonomialEquiv q hq hd C).symm
      (rescaleSubMonomial q d (C : Matrix ι ι 𝕜) x + polynomialDegreeLTToGerm d a) =
        (x, a) := by
  rw [← rescaleSubMonomialEquiv_apply q hq hd C, LinearEquiv.symm_apply_apply]

/-- Polynomials of degree less than `d` represent the cokernel of the normalized
negative-slope difference map. -/
def polynomialDegreeLTEquivQuotientRange (q : 𝕜ˣ) (hq : ‖(q : 𝕜)‖ < 1)
    {d : ℕ} (hd : 0 < d) (C : Matrix.GeneralLinearGroup ι 𝕜) :
    (Fin d → ι → 𝕜) ≃ₗ[𝕜] ((ι → K) ⧸ LinearMap.range
      (rescaleSubMonomial q d (C : Matrix ι ι 𝕜))) :=
  let h := LinearMap.bijective_coprod_iff.mp (rescaleSubMonomial_coprod_bijective q hq hd C)
  (LinearEquiv.ofInjective (polynomialDegreeLTToGerm d) h.2.1).trans
    (Submodule.quotientEquivOfIsCompl _ _ h.2.2).symm

/-- The cokernel equivalence is induced by the inclusion of polynomial germs. -/
@[simp]
theorem polynomialDegreeLTEquivQuotientRange_apply (q : 𝕜ˣ) (hq : ‖(q : 𝕜)‖ < 1)
    {d : ℕ} (hd : 0 < d) (C : Matrix.GeneralLinearGroup ι 𝕜) (a : Fin d → ι → 𝕜) :
    polynomialDegreeLTEquivQuotientRange q hq hd C a =
      Submodule.Quotient.mk (polynomialDegreeLTToGerm d a) := by
  simp [polynomialDegreeLTEquivQuotientRange]

/-- The inverse cokernel equivalence recovers the coefficients of a polynomial representative. -/
@[simp high]
theorem polynomialDegreeLTEquivQuotientRange_symm_apply (q : 𝕜ˣ) (hq : ‖(q : 𝕜)‖ < 1)
    {d : ℕ} (hd : 0 < d) (C : Matrix.GeneralLinearGroup ι 𝕜) (a : Fin d → ι → 𝕜) :
    (polynomialDegreeLTEquivQuotientRange q hq hd C).symm
      (Submodule.Quotient.mk (polynomialDegreeLTToGerm d a)) = a := by
  rw [← polynomialDegreeLTEquivQuotientRange_apply q hq hd C, LinearEquiv.symm_apply_apply]

/-- The inverse cokernel equivalence takes the polynomial part of the splitting of any
right-hand side. -/
@[simp]
theorem polynomialDegreeLTEquivQuotientRange_symm_apply_mk (q : 𝕜ˣ) (hq : ‖(q : 𝕜)‖ < 1)
    {d : ℕ} (hd : 0 < d) (C : Matrix.GeneralLinearGroup ι 𝕜) (y : ι → K) :
    (polynomialDegreeLTEquivQuotientRange q hq hd C).symm (Submodule.Quotient.mk y) =
      ((rescaleSubMonomialEquiv q hq hd C).symm y).2 := by
  obtain ⟨⟨x, a⟩, rfl⟩ := (rescaleSubMonomialEquiv q hq hd C).surjective y
  rw [LinearEquiv.symm_apply_apply, rescaleSubMonomialEquiv_apply]
  apply (polynomialDegreeLTEquivQuotientRange q hq hd C).injective
  rw [LinearEquiv.apply_symm_apply, polynomialDegreeLTEquivQuotientRange_apply,
    ← Submodule.mkQ_apply, map_add]
  have hx := (Submodule.Quotient.mk_eq_zero
    (rescaleSubMonomial q d (C : Matrix ι ι 𝕜)).range).2 ⟨x, rfl⟩
  rw [Submodule.mkQ_apply, hx, zero_add, Submodule.mkQ_apply]

/-- The cokernel dimension for the normalized difference map for `z^d C` is `d` times
the number of vector coordinates. -/
theorem finrank_quotient_range_rescaleSubMonomial (q : 𝕜ˣ) (hq : ‖(q : 𝕜)‖ < 1)
    {d : ℕ} (hd : 0 < d) (C : Matrix.GeneralLinearGroup ι 𝕜) :
    Module.finrank 𝕜 ((ι → K) ⧸ LinearMap.range (rescaleSubMonomial q d (C : Matrix ι ι 𝕜))) =
      d * Fintype.card ι := by
  rw [← (polynomialDegreeLTEquivQuotientRange q hq hd C).finrank_eq, Module.finrank_pi_fintype]
  simp [Module.finrank_fintype_fun_eq_card]

end Matrix
end TauCeti.meromorphicGerms
