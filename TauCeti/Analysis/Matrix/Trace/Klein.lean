/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Entropy
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.SpecialFunctions.Log.MulLog

/-!
# Klein-type trace inequalities

For Hermitian matrices `A` and `B` over `𝕜 = ℝ, ℂ` with eigenpairs `(aⱼ, uⱼ)` and `(bₖ, vₖ)`,
the trace of a product of functions of `A` and of `B` is the double sum
`Tr f(A) g(B) = ∑ⱼ,ₖ f(aⱼ) g(bₖ) |⟨uⱼ, vₖ⟩|²`
(`Matrix.IsHermitian.re_trace_cfc_mul_cfc`). Scalar inequalities between functions of two
variables therefore lift to trace inequalities.

* **The generalized Klein inequality** (`TauCeti.re_trace_sum_cfc_mul_cfc_nonneg`): if
  `∑ᵢ fᵢ(a) gᵢ(h) ≥ 0` for all `a, h ∈ I`, then `Tr ∑ᵢ fᵢ(A) gᵢ(B) ≥ 0` whenever the spectra of
  `A` and `B` lie in `I`.
* **Klein's inequality with a derivative** (`TauCeti.re_trace_mul_cfc_deriv_le`): for `f`
  convex on `I` with derivative `f'` at every point of `I`,
  `Tr ((A - B) f'(B)) ≤ Tr (f(A) - f(B))`. It is the generalized Klein inequality for the four
  pairs `(f, 1)`, `(1, -f)`, `(-id, f')`, `(1, id · f')`, by the supporting-line inequality
  `f(h) + (a - h) f'(h) ≤ f(a)`.
* **The equality case of Klein's inequality** (`Matrix.PosSemidef.relativeEntropy_eq_iff`): for
  positive semidefinite `ρ` and `σ`, `D(ρ ‖ σ) = Tr ρ - Tr σ` only for `ρ = σ`. Klein's
  inequality `Tr ρ - Tr σ ≤ D(ρ ‖ σ)` is `Matrix.PosSemidef.re_trace_sub_trace_le_relativeEntropy`.
  Under the support condition, the gap is `∑ⱼ,ₖ |⟨uⱼ, vₖ⟩|² θ(aⱼ, bₖ)` with
  `θ(a, b) = a log a - a log b - a + b ≥ 0`, which vanishes only for `a = b` on the pairs that
  occur. So `⟨uⱼ, ρ vₖ⟩ = aⱼ ⟨uⱼ, vₖ⟩ = bₖ ⟨uⱼ, vₖ⟩` for all `j`, that is `ρ vₖ = bₖ vₖ = σ vₖ`.

## Main results

* `TauCeti.re_trace_sum_cfc_mul_cfc_nonneg`: the generalized Klein inequality.
* `TauCeti.re_trace_mul_cfc_deriv_le`: Klein's inequality with a derivative.
* `Matrix.PosSemidef.relativeEntropy_eq_iff`: the equality case of Klein's inequality.

## References

* J. A. Tropp, *An Introduction to Matrix Concentration Inequalities*, Found. Trends Mach.
  Learn. **8** (2015), Proposition 8.3.4 (p. 182).
* R. Bhatia, *Matrix Analysis*, Graduate Texts in Mathematics 169, Springer (1997),
  Problem IX.8.13, (IX.64) (p. 281).
* O. Bratteli, D. W. Robinson, *Operator Algebras and Quantum Statistical Mechanics 2*, 2nd ed.,
  Springer (1997), Lemma 6.2.21 (p. 268).
* I. Bengtsson, K. Zyczkowski, *Geometry of Quantum States: An Introduction to Quantum
  Entanglement*, 2nd ed., Cambridge University Press (2017), (13.8) (p. 358).
-/

public section

open Matrix
open scoped InnerProductSpace ComplexOrder

variable {ι 𝕜 : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

namespace TauCeti

/-- **The generalized Klein inequality.** If `∑ᵢ fᵢ(a) gᵢ(h) ≥ 0` for all `a, h ∈ I`, then
`Tr ∑ᵢ fᵢ(A) gᵢ(B) ≥ 0` for matrices `A`, `B` with spectra in `I`. If `A` or `B` is not
Hermitian, the functional calculus of it is `0` by convention and the trace is `0`. -/
theorem re_trace_sum_cfc_mul_cfc_nonneg {κ : Type*} [Fintype κ] {f g : κ → ℝ → ℝ} {I : Set ℝ}
    (hfg : ∀ a ∈ I, ∀ h ∈ I, 0 ≤ ∑ i, f i a * g i h) {A B : Matrix ι ι 𝕜}
    (hAI : spectrum ℝ A ⊆ I) (hBI : spectrum ℝ B ⊆ I) :
    0 ≤ RCLike.re (∑ i, cfc (f i) A * cfc (g i) B).trace := by
  by_cases hA : A.IsHermitian
  swap
  · simp [cfc_apply_of_not_predicate A (mt isHermitian_iff_isSelfAdjoint.2 hA)]
  by_cases hB : B.IsHermitian
  swap
  · simp [cfc_apply_of_not_predicate B (mt isHermitian_iff_isSelfAdjoint.2 hB)]
  simp only [trace_sum, map_sum, hA.re_trace_cfc_mul_cfc hB]
  rw [Finset.sum_comm]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  rw [← Finset.sum_mul]
  exact mul_nonneg (hfg _ (hAI (hA.eigenvalues_mem_spectrum_real j)) _
    (hBI (hB.eigenvalues_mem_spectrum_real k))) (by positivity)

/-- The supporting-line inequality `f(h) + (a - h) f'(h) ≤ f(a)` for a function convex on `I`
and differentiable at `h ∈ I`. -/
private theorem add_sub_mul_le_of_convexOn {f : ℝ → ℝ} {I : Set ℝ} (hf : ConvexOn ℝ I f)
    {a h d : ℝ} (ha : a ∈ I) (hh : h ∈ I) (hd : HasDerivAt f d h) :
    f h + (a - h) * d ≤ f a := by
  rcases lt_trichotomy h a with hlt | rfl | hlt
  · have key := hf.le_slope_of_hasDerivAt hh ha hlt hd
    rw [slope_def_field, le_div_iff₀ (sub_pos.2 hlt)] at key
    linarith
  · simp
  · have key := hf.slope_le_of_hasDerivAt ha hh hlt hd
    rw [slope_def_field, div_le_iff₀ (sub_pos.2 hlt)] at key
    linarith

/-- **Klein's inequality with a derivative.** For `f` convex on `I` with derivative `f'` at every
point of `I`, and Hermitian `A`, `B` with spectra in `I`, `Tr ((A - B) f'(B)) ≤ Tr (f(A) - f(B))`.
-/
theorem re_trace_mul_cfc_deriv_le {f f' : ℝ → ℝ} {I : Set ℝ} (hf : ConvexOn ℝ I f)
    (hd : ∀ x ∈ I, HasDerivAt f (f' x) x) {A B : Matrix ι ι 𝕜} (hA : A.IsHermitian)
    (hB : B.IsHermitian) (hAI : spectrum ℝ A ⊆ I) (hBI : spectrum ℝ B ⊆ I) :
    RCLike.re ((A - B) * cfc f' B).trace ≤ RCLike.re (cfc f A - cfc f B).trace := by
  have key := re_trace_sum_cfc_mul_cfc_nonneg (A := A) (B := B)
    (f := ![f, fun _ ↦ 1, fun x ↦ -x, fun _ ↦ 1]) (g := ![fun _ ↦ 1, fun x ↦ -f x, f',
      fun x ↦ x * f' x]) (I := I) (fun a ha h hh ↦ by
        simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
        linarith [add_sub_mul_le_of_convexOn hf ha hh (hd h hh)]) hAI hBI
  simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at key
  rw [cfc_const_one ℝ A hA.isSelfAdjoint, cfc_const_one ℝ B hB.isSelfAdjoint,
    cfc_neg_id A hA.isSelfAdjoint, cfc_neg f B, ← hB.mul_cfc] at key
  rw [sub_mul, trace_sub, map_sub, trace_sub, map_sub]
  simp only [mul_one, one_mul, neg_mul, trace_add, trace_neg, map_add, map_neg] at key
  linarith

end TauCeti

namespace Matrix

variable {ρ σ : Matrix ι ι 𝕜}

/-- The equality case of the scalar Klein inequality `Real.sub_le_mul_log_sub_mul_log`: for
`0 ≤ a, b` with `a = 0` whenever `b = 0`, `a log a - a log b = a - b` only for `a = b`. -/
private theorem eq_of_mul_log_sub_mul_log_eq_sub {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : b = 0 → a = 0) (h : a * Real.log a - a * Real.log b = a - b) : a = b := by
  rcases hb.eq_or_lt with rfl | hb
  · exact hab rfl
  have key := TauCeti.sq_sqrt_sub_sqrt_le_mul_log_sub_mul_log_sub hb ha
  have hsq : √a = √b := by nlinarith [sq_nonneg (√a - √b)]
  rw [← Real.sq_sqrt ha, ← Real.sq_sqrt hb.le, hsq]

/-- Two Hermitian matrices are equal if every pair of eigenvectors with a nonzero overlap has
equal eigenvalues. -/
private theorem IsHermitian.eq_of_eigenvalues_eq (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian)
    (h : ∀ i j, ⟪hρ.eigenvectorBasis i, hσ.eigenvectorBasis j⟫_𝕜 ≠ 0 →
      hρ.eigenvalues i = hσ.eigenvalues j) : ρ = σ := by
  refine toEuclideanLin.injective (hσ.eigenvectorBasis.toBasis.ext fun j ↦ ?_)
  simp only [OrthonormalBasis.coe_toBasis]
  rw [hσ.toEuclideanLin_eigenvectorBasis]
  refine hρ.eigenvectorBasis.repr.injective (PiLp.ext fun i ↦ ?_)
  rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply, inner_smul_right,
    ← isSymmetric_toEuclideanLin_iff.mpr hρ, hρ.toEuclideanLin_eigenvectorBasis,
    inner_smul_left, RCLike.conj_ofReal]
  by_cases hij : ⟪hρ.eigenvectorBasis i, hσ.eigenvectorBasis j⟫_𝕜 = 0
  · simp [hij]
  · rw [h i j hij]

/-- The gap in Klein's inequality as a double sum over eigenpairs:
`Tr (ρ (log ρ - log σ)) - (Tr ρ - Tr σ) = ∑ᵢ,ⱼ (aᵢ log aᵢ - aᵢ log bⱼ - (aᵢ - bⱼ)) |⟨uᵢ, vⱼ⟩|²`. -/
private theorem IsHermitian.re_trace_mul_sub_sub_eq_sum (hρ : ρ.IsHermitian)
    (hσ : σ.IsHermitian) :
    RCLike.re (ρ * (cfc Real.log ρ - cfc Real.log σ)).trace -
        (RCLike.re ρ.trace - RCLike.re σ.trace) =
      ∑ i, ∑ j, (hρ.eigenvalues i * Real.log (hρ.eigenvalues i) -
          hρ.eigenvalues i * Real.log (hσ.eigenvalues j) -
            (hρ.eigenvalues i - hσ.eigenvalues j)) *
        ‖⟪hρ.eigenvectorBasis i, hσ.eigenvectorBasis j⟫_𝕜‖ ^ 2 := by
  have hD : ρ * (cfc Real.log ρ - cfc Real.log σ) =
      cfc (fun x ↦ x * Real.log x) ρ * cfc (fun _ : ℝ ↦ (1 : ℝ)) σ -
        cfc (fun x : ℝ ↦ x) ρ * cfc Real.log σ := by
    rw [mul_sub, hρ.mul_cfc, cfc_const_one ℝ σ hσ.isSelfAdjoint, mul_one,
      cfc_id' ℝ ρ hρ.isSelfAdjoint]
  have hρtr := hρ.re_trace_cfc_mul_cfc hσ (fun x ↦ x) (fun _ ↦ 1)
  have hσtr := hρ.re_trace_cfc_mul_cfc hσ (fun _ ↦ 1) (fun x ↦ x)
  rw [cfc_const_one ℝ σ hσ.isSelfAdjoint, mul_one, cfc_id' ℝ ρ hρ.isSelfAdjoint] at hρtr
  rw [cfc_const_one ℝ ρ hρ.isSelfAdjoint, one_mul, cfc_id' ℝ σ hσ.isSelfAdjoint] at hσtr
  rw [hD, trace_sub, map_sub, hρ.re_trace_cfc_mul_cfc hσ, hρ.re_trace_cfc_mul_cfc hσ, hρtr,
    hσtr]
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- **The equality case of Klein's inequality.** For positive semidefinite `ρ` and `σ`,
`D(ρ ‖ σ) = Tr ρ - Tr σ` only for `ρ = σ`. -/
theorem PosSemidef.relativeEntropy_eq_iff (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    relativeEntropy ρ σ = ((RCLike.re ρ.trace - RCLike.re σ.trace : ℝ) : EReal) ↔ ρ = σ := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by simp [h]⟩
  have hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin := by
    by_contra h
    exact EReal.coe_ne_top _ (heq.symm.trans (relativeEntropy_of_not_ker_le h))
  rw [relativeEntropy_of_ker_le hker, EReal.coe_eq_coe_iff] at heq
  have hsum := hρ.1.re_trace_mul_sub_sub_eq_sum hσ.1
  rw [heq, sub_self, eq_comm] at hsum
  -- Every term of the double sum is nonnegative, by the scalar Klein inequality.
  have hpair (i j) (hij : ⟪hρ.1.eigenvectorBasis i, hσ.1.eigenvectorBasis j⟫_𝕜 ≠ 0) :
      hσ.1.eigenvalues j = 0 → hρ.1.eigenvalues i = 0 :=
    hρ.1.eigenvalues_eq_zero_of_inner_ne_zero hσ.1 hker hij
  have hterm (i j) : 0 ≤ (hρ.1.eigenvalues i * Real.log (hρ.1.eigenvalues i) -
      hρ.1.eigenvalues i * Real.log (hσ.1.eigenvalues j) -
        (hρ.1.eigenvalues i - hσ.1.eigenvalues j)) *
      ‖⟪hρ.1.eigenvectorBasis i, hσ.1.eigenvectorBasis j⟫_𝕜‖ ^ 2 := by
    by_cases hij : ⟪hρ.1.eigenvectorBasis i, hσ.1.eigenvectorBasis j⟫_𝕜 = 0
    · simp [hij]
    refine mul_nonneg ?_ (by positivity)
    linarith [Real.sub_le_mul_log_sub_mul_log (hρ.eigenvalues_nonneg i)
      (hσ.eigenvalues_nonneg j) (hpair i j hij)]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hterm i j] at hsum
  refine hρ.1.eq_of_eigenvalues_eq hσ.1 fun i j hij ↦ ?_
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hterm i j).1 (hsum i
    (Finset.mem_univ _)) j (Finset.mem_univ _)
  rw [mul_eq_zero, or_iff_left (by simpa using hij)] at hzero
  exact eq_of_mul_log_sub_mul_log_eq_sub (hρ.eigenvalues_nonneg i) (hσ.eigenvalues_nonneg j)
    (hpair i j hij) (by linarith)

end Matrix
