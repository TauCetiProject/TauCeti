/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.HeisenbergModel.Fock.EntireHilbertSpace
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import TauCeti.Analysis.HeisenbergModel.Fock.Monomials
import TauCeti.Data.Finsupp.Factorial

/-!
# The Hilbert basis of normalised monomials of the Bargmann space

Write `|z|² = ∑ i, ‖z i‖²` on `ι → ℂ`, `μ = π^{-|ι|} dz` (`TauCeti.Fock.measure`), and let `ℬ`
be the Bargmann space of entire functions `F` on `ι → ℂ` with
`‖F‖²_ℬ = ∫ |F(z)|² exp (-|z|²) dμ(z) < ∞` (`TauCeti.Fock.bargmannSpace`). For a multi-index
`α : ι →₀ ℕ` write `z^α = ∏ i, z i ^ α i` and `α! = ∏ i, (α i)!`.

The polynomials lie in `ℬ` (`MvPolynomial.integrable_norm_eval_sq_mul_exp`), the monomials are
orthogonal with `‖z^α‖²_ℬ = α!` (`Finsupp.integral_conj_eval_monomial_mul_eval_monomial_mul_exp`),
and an element of `ℬ` orthogonal to every monomial is zero
(`TauCeti.Fock.eq_zero_of_forall_integral_conj_eval_monomial_mul_mul_exp_eq_zero`). So the
normalised monomials `(α!)^{-1/2} z^α` form a Hilbert basis of `ℬ`. Every `F ∈ ℬ` is then the sum
of its expansion in them in `ℬ` (`HilbertBasis.hasSum_repr`), hence also pointwise, as point
evaluations are continuous on `ℬ`. Through the Bargmann map `𝔟`, which sends the
polynomial vector `v_P` of the Fock space `𝓕(ε)` to `P`, the basis vectors are the images
`(α!)^{-1/2} 𝔟 v_{z^α}` of the normalised monomial vectors.

## Main definitions

* `TauCeti.Fock.BargmannSpace.ofMvPolynomial`: a polynomial as an element of `ℬ`.
* `TauCeti.Fock.monomialBasis`: the Hilbert basis `α ↦ (α!)^{-1/2} z^α` of `ℬ`.

## Main results

* `TauCeti.Fock.BargmannSpace.inner_ofMvPolynomial_left`: `⟨P, F⟩_ℬ` as an integral.
* `TauCeti.Fock.BargmannSpace.inner_ofMvPolynomial_monomial`,
  `TauCeti.Fock.BargmannSpace.norm_ofMvPolynomial_monomial`: `⟨z^α, z^β⟩_ℬ` is `α!` if `α = β`
  and `0` otherwise, and `‖z^α‖_ℬ = √α!`.
* `TauCeti.Fock.BargmannSpace.eq_zero_of_forall_inner_ofMvPolynomial_monomial_eq_zero`: an element
  of `ℬ` orthogonal to every monomial is zero.
* `TauCeti.Fock.coe_monomialBasis`, `TauCeti.Fock.monomialBasis_apply`,
  `TauCeti.Fock.representative_monomialBasis`: the basis vectors.
* `TauCeti.Fock.hasSum_representative_monomialBasis`: `F(z) = ∑ α, ⟨b_α, F⟩_ℬ b_α(z)` for every
  `F ∈ ℬ` and every `z`, for the basis `b`.
* `TauCeti.Fock.bargmannL2_polyVector`, `TauCeti.Fock.monomialBasis_eq_smul_bargmannL2_polyVector`:
  `𝔟 v_P = P` in `ℬ`, and `b_α = (α!)^{-1/2} 𝔟 v_{z^α}`.
-/

public noncomputable section

open MeasureTheory Complex MvPolynomial
open scoped ComplexConjugate InnerProductSpace

namespace TauCeti.Fock

variable {ι : Type*} [Fintype ι]

namespace BargmannSpace

/-- A polynomial `P` lies in `L²(exp (-|z|²) μ)`. -/
private theorem memLp_two_eval (P : MvPolynomial ι ℂ) :
    MemLp (fun z ↦ eval z P) 2 (gaussianMeasure ι) :=
  (memLp_two_gaussianMeasure_iff (continuous_eval P).aestronglyMeasurable).2
    (integrable_norm_eval_sq_mul_exp P)

/-- A polynomial `P` on `ι → ℂ` as an element of the Bargmann space. -/
def ofMvPolynomial : MvPolynomial ι ℂ →ₗ[ℂ] bargmannSpace ι where
  toFun P := of (fun z ↦ eval z P)
    (differentiableOn_univ.mp (AnalyticOnNhd.eval_mvPolynomial P).differentiableOn)
    (memLp_two_eval P)
  map_add' P Q := ext <| by
    ext z
    simp
  map_smul' c P := ext <| by
    ext z
    simp

/-- The representative of the polynomial `P` in the Bargmann space is `z ↦ P(z)`. -/
@[simp]
theorem representative_ofMvPolynomial (P : MvPolynomial ι ℂ) :
    representative (ofMvPolynomial P) = fun z ↦ eval z P :=
  representative_of _ _ _

/-- **Inner products with a polynomial**: `⟨P, f⟩_ℬ = ∫ conj (P(z)) F(z) exp (-|z|²) dμ(z)` for
the entire representative `F` of `f`. -/
theorem inner_ofMvPolynomial_left (P : MvPolynomial ι ℂ) (f : bargmannSpace ι) :
    ⟪ofMvPolynomial P, f⟫_ℂ =
      ∫ z, conj (eval z P) * representative f z * Real.exp (-∑ i, ‖z i‖ ^ 2) ∂measure ι := by
  rw [Submodule.coe_inner]
  exact inner_gaussianMeasure_eq_integral (coeFn_of _ _ _) (coeFn_ae_eq_representative f)

/-- **The monomials are orthogonal in the Bargmann space**: `⟨z^α, z^β⟩_ℬ` is
`α! = ∏ i, (α i)!` if `α = β` and `0` otherwise. -/
theorem inner_ofMvPolynomial_monomial [DecidableEq ι] (α β : ι →₀ ℕ) :
    ⟪ofMvPolynomial (monomial α 1 : MvPolynomial ι ℂ), ofMvPolynomial (monomial β 1)⟫_ℂ =
      if α = β then α.prod fun _ n ↦ (n.factorial : ℂ) else 0 := by
  rw [inner_ofMvPolynomial_left, representative_ofMvPolynomial,
    Finsupp.integral_conj_eval_monomial_mul_eval_monomial_mul_exp]

/-- **The norm of a monomial in the Bargmann space**: `‖z^α‖_ℬ = √α!`. -/
theorem norm_ofMvPolynomial_monomial (α : ι →₀ ℕ) :
    ‖ofMvPolynomial (monomial α 1 : MvPolynomial ι ℂ)‖ =
      Real.sqrt (α.prod fun _ n ↦ (n.factorial : ℝ)) := by
  classical
  have h := inner_ofMvPolynomial_monomial α α
  simp only [inner_self_eq_norm_sq_to_K, ↓reduceIte, Finsupp.prod] at h
  rw [Finsupp.prod, ← Real.sqrt_sq (norm_nonneg _)]
  congr 1
  apply ofReal_injective
  push_cast
  exact h

/-- **The monomials are complete in the Bargmann space**: an element orthogonal to every monomial
`z^α` is zero. -/
theorem eq_zero_of_forall_inner_ofMvPolynomial_monomial_eq_zero {f : bargmannSpace ι}
    (h : ∀ α : ι →₀ ℕ, ⟪ofMvPolynomial (monomial α 1 : MvPolynomial ι ℂ), f⟫_ℂ = 0) :
    f = 0 := by
  have h2 := (memLp_two_gaussianMeasure_iff
    (differentiable_representative f).continuous.aestronglyMeasurable).1
    ((Lp.memLp _).ae_eq (coeFn_ae_eq_representative f))
  refine ext ?_
  rw [representative_zero]
  exact eq_zero_of_forall_integral_conj_eval_monomial_mul_mul_exp_eq_zero
    (differentiable_representative f) h2 fun α ↦ by rw [← inner_ofMvPolynomial_left, h α]

end BargmannSpace

open BargmannSpace

/-- The normalised monomials `(α!)^{-1/2} z^α` are orthonormal in the Bargmann space. -/
private theorem orthonormal_monomial :
    Orthonormal ℂ fun α : ι →₀ ℕ ↦ ((Real.sqrt (α.prod fun _ n ↦ (n.factorial : ℝ)))⁻¹ : ℂ) •
      ofMvPolynomial (monomial α 1 : MvPolynomial ι ℂ) := by
  classical
  rw [orthonormal_iff_ite]
  intro α β
  rw [inner_smul_left (E := bargmannSpace ι), inner_smul_right (E := bargmannSpace ι),
    inner_ofMvPolynomial_monomial]
  split_ifs with hαβ
  · subst hαβ
    have hpos : 0 < α.prod fun _ n ↦ (n.factorial : ℝ) := α.prod_factorial_pos
    rw [map_inv₀, conj_ofReal, ← mul_assoc, ← mul_inv, ← ofReal_mul,
      Real.mul_self_sqrt hpos.le]
    simp only [Finsupp.prod] at hpos ⊢
    push_cast
    exact inv_mul_cancel₀ (by exact_mod_cast hpos.ne')
  · simp

/-- The span of the normalised monomials has zero orthogonal complement in the Bargmann space. -/
private theorem orthogonal_span_monomial_eq_bot :
    (Submodule.span ℂ (Set.range fun α : ι →₀ ℕ ↦
      ((Real.sqrt (α.prod fun _ n ↦ (n.factorial : ℝ)))⁻¹ : ℂ) •
        ofMvPolynomial (monomial α 1 : MvPolynomial ι ℂ)))ᗮ = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun f hf ↦
    eq_zero_of_forall_inner_ofMvPolynomial_monomial_eq_zero fun α ↦ ?_
  have h := Submodule.inner_right_of_mem_orthogonal
    (Submodule.subset_span (Set.mem_range_self α)) hf
  have hpos : 0 < α.prod fun _ n ↦ (n.factorial : ℝ) := α.prod_factorial_pos
  rw [inner_smul_left (E := bargmannSpace ι)] at h
  simp only [mul_eq_zero, map_eq_zero, ofReal_eq_zero, inv_eq_zero,
    Real.sqrt_eq_zero hpos.le] at h
  exact h.resolve_left hpos.ne'

variable (ι) in
/-- **The normalised monomials form a Hilbert basis of the Bargmann space**: the basis vector of
index `α : ι →₀ ℕ` is `(α!)^{-1/2} z^α`, for `z^α = ∏ i, z i ^ α i` and `α! = ∏ i, (α i)!`. -/
def monomialBasis : HilbertBasis (ι →₀ ℕ) ℂ (bargmannSpace ι) :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_monomial orthogonal_span_monomial_eq_bot

/-- The basis vector of index `α` of `monomialBasis ι` is `(α!)^{-1/2} z^α`. -/
theorem coe_monomialBasis :
    ⇑(monomialBasis ι) = fun α ↦ ((Real.sqrt (α.prod fun _ n ↦ (n.factorial : ℝ)))⁻¹ : ℂ) •
      ofMvPolynomial (monomial α 1 : MvPolynomial ι ℂ) :=
  HilbertBasis.coe_mkOfOrthogonalEqBot _ _

/-- The basis vector of index `α` of `monomialBasis ι` is `(α!)^{-1/2} z^α`. -/
@[simp]
theorem monomialBasis_apply (α : ι →₀ ℕ) :
    monomialBasis ι α = ((Real.sqrt (α.prod fun _ n ↦ (n.factorial : ℝ)))⁻¹ : ℂ) •
      ofMvPolynomial (monomial α 1 : MvPolynomial ι ℂ) := by
  rw [coe_monomialBasis]

/-- The representative of the basis vector of index `α` is `z ↦ (α!)^{-1/2} z^α`. -/
theorem representative_monomialBasis (α : ι →₀ ℕ) :
    representative (monomialBasis ι α) = fun z ↦
      ((Real.sqrt (α.prod fun _ n ↦ (n.factorial : ℝ)))⁻¹ : ℂ) * eval z (monomial α 1) := by
  ext z
  simp

/-- **Pointwise expansion in the normalised monomials**: for every `f` in the Bargmann space with
entire representative `F` and every `z`, `F(z) = ∑ α, ⟨b_α, f⟩_ℬ b_α(z)` for the basis
`b = monomialBasis ι`, the sum converging unconditionally. -/
theorem hasSum_representative_monomialBasis (f : bargmannSpace ι) (z : ι → ℂ) :
    HasSum (fun α ↦ ⟪monomialBasis ι α, f⟫_ℂ * representative (monomialBasis ι α) z)
      (representative f z) := by
  simpa [HilbertBasis.repr_apply_apply] using
    (evalCLM z).hasSum ((monomialBasis ι).hasSum_repr f)

/-- **Polynomial vectors through the Bargmann map**: `𝔟 v_P = P` in the Bargmann space, for
any signs `ε`. -/
@[simp]
theorem bargmannL2_polyVector [DecidableEq ι] (ε : ι → ℤˣ) (P : MvPolynomial ι ℂ) :
    bargmannL2 ε (polyVector ε P) = ofMvPolynomial P := by
  ext z
  simp [bargmann_polyVector]

/-- **The basis through the Bargmann map**: the basis vector of index `α` is the image
`(α!)^{-1/2} 𝔟 v_{z^α}` of the normalised polynomial vector of the monomial `z^α`, for any
signs `ε`. -/
theorem monomialBasis_eq_smul_bargmannL2_polyVector [DecidableEq ι] (ε : ι → ℤˣ)
    (α : ι →₀ ℕ) :
    monomialBasis ι α = ((Real.sqrt (α.prod fun _ n ↦ (n.factorial : ℝ)))⁻¹ : ℂ) •
      bargmannL2 ε (polyVector ε (monomial α 1)) := by
  rw [bargmannL2_polyVector, monomialBasis_apply]

end TauCeti.Fock
