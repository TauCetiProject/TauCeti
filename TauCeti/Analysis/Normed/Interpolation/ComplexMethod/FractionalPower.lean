/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Power
public import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Basic
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Fourier.RiemannLebesgue
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Basic
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Eigenbasis
import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Map
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Complex interpolation of the domains of the powers of a positive operator

Let `A` be a strictly positive self-adjoint operator with compact resolvent on a complex Hilbert
space `H` (`0 ≤ re ⟪A u, u⟫` and `ker A = 0`), with spectral powers `A^{-s}`
(`LinearPMap.negPow`) and `A^s` (`LinearPMap.posPow`). The domain of `A`, normed by `‖A u‖`, and
`H` form a compatible couple inside `H` (`LinearPMap.domainCouple`). This file proves that its
complex interpolation spaces are the domains of the fractional powers of `A`: for `0 ≤ θ ≤ 1`,

`[H, dom A]_θ = dom A^θ`, with norm `‖A^θ u‖`,

isometrically (`LinearPMap.domainCoupleComplexMethodEquiv`). Concretely, an element of
`H + dom A` lies in `[H, dom A]_θ` exactly when it lies in the domain of `A^θ`
(`LinearPMap.exists_complexMethodSpace_toSum_eq_iff_mem_domain_posPow`), and then its
interpolation norm is the norm of its image under `A^θ` (`LinearPMap.posPow_sumSpaceEmbed_toSum`).
This is how fractional Sobolev spaces arise as domains of fractional powers: when `A` is an
elliptic operator of order `m` whose domain is the Sobolev space `H^m`, it identifies `dom A^θ`
with `[L², H^m]_θ`, which complex interpolation of Sobolev spaces identifies with `H^{θ m}`.

In the couple, `dom A` is realised as a second copy of `H` embedded by the Green operator
`A^{-1}`: an element `x` of the second space stands for `A^{-1} x ∈ dom A`, of norm `‖x‖`.

## The argument

The proof follows the Euclidean identification of the complex interpolation spaces of Bessel
potential spaces, `TauCeti.CompatibleCouple.besselPotentialSpaceComplexMethodEquiv`
(`TauCeti/Analysis/Sobolev/BesselPotential/ComplexMethod/Basic.lean`), with the eigenbasis of `A` in
place of the Fourier transform.

`A` has a Hilbert basis `bₖ` of eigenvectors, `A bₖ = λₖ bₖ` with `λₖ > 0`
(`LinearPMap.IsFormalAdjoint.exists_hilbertBasis_forall_apply_eq_smul_of_hasCompactResolvent`), on
which `A^{-s}` acts by `λₖ ^ (-s)`.

* `dom A^θ ⊆ [H, dom A]_θ`. For a finite combination `y = ∑ cₖ bₖ`, the function
  `z ↦ ∑ cₖ λₖ ^ (-z) bₖ` is entire. On the line `re z = 0` its values have norm `‖y‖`, since
  `|λₖ ^ (-i t)| = 1`; on the line `re z = 1` they are `A^{-1}` applied to its values on the first
  line, so they have norm `‖y‖` in the second space. At `θ` it takes the value `A^{-θ} y`, so the
  interpolation norm of `A^{-θ} y` is at most `‖y‖`. Finite combinations are dense in `H`.
* `[H, dom A]_θ ⊆ dom A^θ`. Let `F` be an admissible function with boundary traces `g` and value
  `a` at `θ`, and `vₖ = λₖ ^ θ ⟪bₖ, a⟫`. For a finite set `s` of indices, the pairing
  `z ↦ ∑_{k ∈ s} conj vₖ λₖ ^ z ⟪bₖ, F z⟫` is holomorphic on the strip, bounded by
  `‖v|_s‖ ‖g‖` on both boundary lines, and equal to `‖v|_s‖²` at `θ`. By Hadamard's three-lines
  theorem `‖v|_s‖ ≤ ‖g‖`, so `v` is square-summable with norm at most the interpolation norm of
  `a`, and `a = A^{-θ} y` for the vector `y` with coordinates `vₖ`.

## Main definitions

* `LinearPMap.domainCouple`: the compatible couple `(H, dom A)`.
* `LinearPMap.domainCoupleComplexMethodEquiv`: the isometry `[H, dom A]_θ ≃ H`, `u ↦ A^θ u`,
  with inverse `y ↦ A^{-θ} y`.

## Main results

* `LinearPMap.negPow_domainCoupleComplexMethodEquiv_apply`: `A^{-θ}` maps the image of
  `u ∈ [H, dom A]_θ` to the element `u` of `H + dom A`.
* `LinearPMap.exists_complexMethodSpace_toSum_eq_iff_mem_domain_posPow`:
  `[H, dom A]_θ = dom A^θ` as subspaces of `H + dom A`.
* `LinearPMap.sumSpaceEmbed_toSum_mem_domain_posPow`: every element of `[H, dom A]_θ` lies in
  `dom A^θ`.
* `LinearPMap.posPow_sumSpaceEmbed_toSum`: on `[H, dom A]_θ` the isometry is `A^θ`.
* `LinearPMap.exists_continuousLinearEquiv_complexMethodSpace_eq_negPow`: for a couple
  `(X₀, X₁)` identified with `(H, dom A)` by isomorphisms `H ≃ X₀` and `A^{-1} : H ≃ X₁`, `A^{-θ}`
  is an isomorphism of `H` onto `[X₀, X₁]_θ`.

## References

* H. Triebel, *Interpolation Theory, Function Spaces, Differential Operators*, North-Holland,
  1978, §1.18.10.
* J. Bergh and J. Löfström, *Interpolation Spaces. An Introduction*, Springer, 1976, §4.1.
-/

public section

noncomputable section

open Complex Complex.HadamardThreeLines Filter Set TauCeti TauCeti.CompatibleCouple
open scoped InnerProductSpace ComplexConjugate NNReal ENNReal BoundedContinuousFunction
open scoped ZeroAtInfty lp

namespace LinearPMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) (h : A.HasCompactResolvent)
  (hpos : ∀ u : A.domain, 0 ≤ RCLike.re ⟪A u, (u : H)⟫_ℂ) (hker : A.ker = ⊥)

/-! ### The couple `(H, dom A)` -/

/-- The compatible couple `(H, dom A)` of a strictly positive self-adjoint operator `A` with
compact resolvent, inside `H`. The domain of `A` with the norm `‖A u‖` is realised as a second
copy of `H`, embedded by the Green operator `A^{-1}`: an element `x` of the second space stands
for `A^{-1} x ∈ dom A`. -/
def domainCouple : CompatibleCouple ℂ H H H where
  embed₀ := ContinuousLinearMap.id ℂ H
  embed₁ := A.negPow hA h 1
  embed₀_injective := Function.injective_id
  embed₁_injective := negPow_injective hpos hker 1

@[simp]
theorem domainCouple_embed₀ :
    (A.domainCouple hA h hpos hker).embed₀ = ContinuousLinearMap.id ℂ H :=
  (rfl)

@[simp]
theorem domainCouple_embed₁ : (A.domainCouple hA h hpos hker).embed₁ = A.negPow hA h 1 :=
  (rfl)

/-! ### Complex powers of the eigenvalues -/

section Eigen

variable {κ : Type*} {lam : κ → ℝ}

private theorem mem_Icc_coe {θ : ℝ≥0} (hθ : θ ≤ 1) : (θ : ℝ) ∈ Icc 0 1 :=
  ⟨θ.coe_nonneg, by exact_mod_cast hθ⟩

variable (b : HilbertBasis κ ℂ H)

omit [CompleteSpace H] in
/-- For an orthonormal basis, `‖∑_{k ∈ s} aₖ bₖ‖² = ∑_{k ∈ s} ‖aₖ‖²`. -/
private theorem norm_sum_smul_sq (s : Finset κ) (a : κ → ℂ) :
    ‖∑ k ∈ s, a k • b k‖ ^ 2 = ∑ k ∈ s, ‖a k‖ ^ 2 := by
  simpa using b.orthonormal.orthogonalFamily.norm_sum a s

/-- The finite combination `∑ cₖ λₖ ^ (-z) bₖ` of a finitely supported family of coefficients. -/
private def powSum (lam : κ → ℝ) (c : κ →₀ ℂ) (z : ℂ) : H :=
  ∑ k ∈ c.support, (c k * (lam k : ℂ) ^ (-z)) • b k

omit [CompleteSpace H] in
private theorem differentiable_powSum (hlam : ∀ k, 0 < lam k) (c : κ →₀ ℂ) :
    Differentiable ℂ (powSum b lam c) := by
  unfold powSum
  refine Differentiable.fun_sum fun k _ ↦ ?_
  refine Differentiable.smul_const (differentiable_const _ |>.mul ?_) _
  exact differentiable_id.neg.const_cpow (Or.inl (by exact_mod_cast (hlam k).ne'))

omit [CompleteSpace H] in
private theorem norm_powSum_le (hlam : ∀ k, 0 < lam k) (c : κ →₀ ℂ) {z : ℂ}
    (hz : z.re ∈ Icc 0 1) :
    ‖powSum b lam c z‖ ≤ ∑ k ∈ c.support, ‖c k‖ * max 1 (lam k)⁻¹ := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [norm_smul, b.orthonormal.norm_eq_one, mul_one, norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_ofReal_cpow_neg_le_max_one (hlam k).le hz)
    (norm_nonneg _)

omit [CompleteSpace H] in
/-- On the imaginary axis the finite combination has the norm of `∑ cₖ bₖ`. -/
private theorem norm_powSum_mul_I (hlam : ∀ k, 0 < lam k) (c : κ →₀ ℂ) (t : ℝ) :
    ‖powSum b lam c ((t : ℂ) * I)‖ = ‖Finsupp.linearCombination ℂ b c‖ := by
  rw [Finsupp.linearCombination_apply, Finsupp.sum, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    powSum, norm_sum_smul_sq, norm_sum_smul_sq]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [norm_mul, ← neg_mul, ← ofReal_neg, norm_cpow_mul_I (hlam k), mul_one]

/-- The values of the finite combination on the imaginary axis, as a bounded continuous function. -/
private def powTrace (hlam : ∀ k, 0 < lam k) (c : κ →₀ ℂ) : ℝ →ᵇ H :=
  .ofNormedAddCommGroup (fun t ↦ powSum b lam c ((t : ℂ) * I))
    ((differentiable_powSum b hlam c).continuous.comp (by fun_prop))
    ‖Finsupp.linearCombination ℂ b c‖ fun t ↦ (norm_powSum_mul_I b hlam c t).le

omit [CompleteSpace H] in
private theorem norm_powTrace_le (hlam : ∀ k, 0 < lam k) (c : κ →₀ ℂ) :
    ‖powTrace b hlam c‖ ≤ ‖Finsupp.linearCombination ℂ b c‖ :=
  BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (norm_nonneg _) _

variable {b}
variable (hb : ∀ (k : κ) (s : ℝ≥0), A.negPow hA h s (b k) = ((lam k ^ (-(s : ℝ)) : ℝ) : ℂ) • b k)
include hb

/-- In eigen-coordinates `A^{-s}` multiplies by `λₖ ^ (-s)`. -/
private theorem inner_negPow (k : κ) (s : ℝ≥0) (x : H) :
    ⟪b k, A.negPow hA h s x⟫_ℂ = ((lam k ^ (-(s : ℝ)) : ℝ) : ℂ) * ⟪b k, x⟫_ℂ := by
  rw [← (isSelfAdjoint_negPow s).adjoint_eq, ContinuousLinearMap.adjoint_inner_right, hb,
    inner_smul_left, conj_ofReal]

/-- The negative power `A^{-s}` maps `∑ cₖ λₖ ^ (-z) bₖ` to `∑ cₖ λₖ ^ (-(z + s)) bₖ`. -/
private theorem negPow_powSum (hlam : ∀ k, 0 < lam k) (c : κ →₀ ℂ) (s : ℝ≥0) (z : ℂ) :
    A.negPow hA h s (powSum b lam c z) = powSum b lam c (s + z) := by
  simp only [powSum, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [ContinuousLinearMap.map_smul, hb, smul_smul]
  congr 1
  have hl : (lam k : ℂ) ≠ 0 := by exact_mod_cast (hlam k).ne'
  rw [ofReal_cpow (hlam k).le, neg_add, cpow_add _ _ hl]
  push_cast
  ring

/-- At a real point `s ≥ 0`, the finite combination is `A^{-s} (∑ cₖ bₖ)`. -/
private theorem powSum_ofReal (hlam : ∀ k, 0 < lam k) (c : κ →₀ ℂ) (s : ℝ≥0) :
    powSum b lam c s = A.negPow hA h s (Finsupp.linearCombination ℂ b c) := by
  have h0 : powSum b lam c 0 = Finsupp.linearCombination ℂ b c := by
    simp [powSum, Finsupp.linearCombination_apply, Finsupp.sum]
  rw [← h0, negPow_powSum hA h hb hlam, add_zero]

/-- The finite combination is a bounded-boundary strip function of the couple `(H, dom A)`, with
both traces equal to its values on the imaginary axis. -/
private theorem isBoundedStripFunction_powSum (hlam : ∀ k, 0 < lam k) (c : κ →₀ ℂ) :
    (A.domainCouple hA h hpos hker).IsBoundedStripFunction
      (fun z ↦ (A.domainCouple hA h hpos hker).fstToSum (powSum b lam c z))
      (powTrace b hlam c, powTrace b hlam c) where
  diffContOnCl := ((A.domainCouple hA h hpos hker).fstToSum.differentiable.comp
    (differentiable_powSum b hlam c)).diffContOnCl
  isBounded := isBounded_iff_forall_norm_le.2 ⟨∑ k ∈ c.support, ‖c k‖ * max 1 (lam k)⁻¹, by
    rintro _ ⟨z, hz, rfl⟩
    exact ((A.domainCouple hA h hpos hker).norm_fstToSum_le _).trans
      (norm_powSum_le b hlam c hz)⟩
  apply_mul_I t := by rw [powTrace, BoundedContinuousFunction.coe_ofNormedAddCommGroup]
  apply_one_add_mul_I t := (A.domainCouple hA h hpos hker).sumSpace_ext <| by
    rw [sumSpaceEmbed_fstToSum, sumSpaceEmbed_sndToSum, domainCouple_embed₀,
      domainCouple_embed₁, ContinuousLinearMap.id_apply, powTrace,
      BoundedContinuousFunction.coe_ofNormedAddCommGroup, negPow_powSum hA h hb hlam]
    norm_num

/-! ### The inclusion `dom A^θ ⊆ [H, dom A]_θ` -/

variable (θ : ℝ≥0)

/-- A finite combination `y` of eigenvectors gives the element `A^{-θ} y` of `[H, dom A]_θ`,
through the admissible function `exp ((z - θ)²) ∑ cₖ λₖ ^ (-z) bₖ`. -/
private def powSumElt (hlam : ∀ k, 0 < lam k) (c : κ →₀ ℂ) :
    (A.domainCouple hA h hpos hker).ComplexMethodSpace θ :=
  have hF := isBoundedStripFunction_powSum hA h hpos hker hb hlam c
  ComplexMethodSpace.mk θ ⟨_, stripGaussianSMul_mem_stripTraces one_pos θ hF.diffContOnCl
    hF.isBounded hF.apply_mul_I hF.apply_one_add_mul_I⟩

private theorem toSum_powSumElt (hθ : θ ≤ 1) (hlam : ∀ k, 0 < lam k) (c : κ →₀ ℂ) :
    ComplexMethodSpace.toSum (powSumElt hA h hpos hker hb θ hlam c) =
      (A.domainCouple hA h hpos hker).fstToSum
        (A.negPow hA h θ (Finsupp.linearCombination ℂ b c)) := by
  have hF := isBoundedStripFunction_powSum hA h hpos hker hb hlam c
  rw [powSumElt, ComplexMethodSpace.toSum_mk, ← powSum_ofReal hA h hb hlam]
  exact stripEval_stripGaussianSMul one_pos (mem_Icc_coe hθ) hF.diffContOnCl hF.isBounded
    hF.apply_mul_I hF.apply_one_add_mul_I

/-- `c ↦ A^{-θ} (∑ cₖ bₖ)` as a linear map into `[H, dom A]_θ`. -/
private def finsuppToComplexMethod (hθ : θ ≤ 1) (hlam : ∀ k, 0 < lam k) :
    (κ →₀ ℂ) →ₗ[ℂ] (A.domainCouple hA h hpos hker).ComplexMethodSpace θ where
  toFun := powSumElt hA h hpos hker hb θ hlam
  map_add' c d := ComplexMethodSpace.ext <| by
    rw [ContinuousLinearMap.map_add, toSum_powSumElt hA h hpos hker hb θ hθ hlam (c + d),
      toSum_powSumElt hA h hpos hker hb θ hθ hlam c, toSum_powSumElt hA h hpos hker hb θ hθ hlam d,
      _root_.map_add, _root_.map_add, _root_.map_add]
  map_smul' a c := ComplexMethodSpace.ext <| by
    rw [ContinuousLinearMap.map_smul, toSum_powSumElt hA h hpos hker hb θ hθ hlam (a • c),
      toSum_powSumElt hA h hpos hker hb θ hθ hlam c, _root_.map_smul, _root_.map_smul,
      _root_.map_smul,
      RingHom.id_apply]

private theorem toSum_finsuppToComplexMethod (hθ : θ ≤ 1) (hlam : ∀ k, 0 < lam k)
    (c : κ →₀ ℂ) :
    ComplexMethodSpace.toSum (finsuppToComplexMethod hA h hpos hker hb θ hθ hlam c) =
      (A.domainCouple hA h hpos hker).fstToSum
        (A.negPow hA h θ (Finsupp.linearCombination ℂ b c)) :=
  toSum_powSumElt hA h hpos hker hb θ hθ hlam c

private theorem norm_finsuppToComplexMethod_le (hθ : θ ≤ 1) (hlam : ∀ k, 0 < lam k)
    (c : κ →₀ ℂ) :
    ‖finsuppToComplexMethod hA h hpos hker hb θ hθ hlam c‖ ≤
      1 * ‖Finsupp.linearCombination ℂ b c‖ := by
  rw [one_mul]
  refine (ComplexMethodSpace.norm_le_of_isBoundedStripFunction
    (isBoundedStripFunction_powSum hA h hpos hker hb hlam c) ?_).trans ?_
  · rw [toSum_finsuppToComplexMethod, powSum_ofReal hA h hb hlam]
  · exact norm_prod_le_iff.2 ⟨norm_powTrace_le b hlam c, norm_powTrace_le b hlam c⟩

/-- The inclusion `dom A^θ ⊆ [H, dom A]_θ`, read through `A^{-θ} : H → dom A^θ`. -/
private def toComplexMethod (hθ : θ ≤ 1) (hlam : ∀ k, 0 < lam k) :
    H →L[ℂ] (A.domainCouple hA h hpos hker).ComplexMethodSpace θ :=
  (finsuppToComplexMethod hA h hpos hker hb θ hθ hlam).extendOfNorm
    (Finsupp.linearCombination ℂ b)

private theorem norm_toComplexMethod_le (hθ : θ ≤ 1) (hlam : ∀ k, 0 < lam k) (y : H) :
    ‖toComplexMethod hA h hpos hker hb θ hθ hlam y‖ ≤ ‖y‖ := by
  have hle := LinearMap.norm_extendOfNorm_apply_le b.denseRange_linearCombination 1
    (norm_finsuppToComplexMethod_le hA h hpos hker hb θ hθ hlam) y
  rw [one_mul] at hle
  exact hle

private theorem sumSpaceEmbed_toSum_toComplexMethod (hθ : θ ≤ 1) (hlam : ∀ k, 0 < lam k)
    (y : H) :
    (A.domainCouple hA h hpos hker).sumSpaceEmbed
        (ComplexMethodSpace.toSum (toComplexMethod hA h hpos hker hb θ hθ hlam y)) =
      A.negPow hA h θ y := by
  refine b.denseRange_linearCombination.induction_on y
    (isClosed_eq (by fun_prop) (A.negPow hA h θ).continuous) fun c ↦ ?_
  rw [toComplexMethod, LinearMap.extendOfNorm_eq b.denseRange_linearCombination
    ⟨1, norm_finsuppToComplexMethod_le hA h hpos hker hb θ hθ hlam⟩,
    toSum_finsuppToComplexMethod, sumSpaceEmbed_fstToSum, domainCouple_embed₀,
    ContinuousLinearMap.id_apply]

/-! ### The inclusion `[H, dom A]_θ ⊆ dom A^θ` -/

omit hb in
/-- The pairing `z ↦ ∑_{k ∈ s} conj vₖ λₖ ^ z ⟪bₖ, F z⟫` of a function `F` on the strip with
values in `H + dom A`, read in `H`. -/
private def stripPairing (s : Finset κ) (v : κ → ℂ)
    (F : ℂ → (A.domainCouple hA h hpos hker).SumSpace) (z : ℂ) : ℂ :=
  ∑ k ∈ s, conj (v k) * (lam k : ℂ) ^ z *
    ⟪b k, (A.domainCouple hA h hpos hker).sumSpaceEmbed (F z)⟫_ℂ

omit hb [CompleteSpace H] in
/-- On the imaginary axis the pairing is bounded by `‖v|_s‖ ‖x‖`. -/
private theorem norm_sum_mul_cpow_mul_inner_le (hlam : ∀ k, 0 < lam k) (s : Finset κ)
    (v : κ → ℂ) (t : ℝ) (x : H) :
    ‖∑ k ∈ s, conj (v k) * (lam k : ℂ) ^ ((t : ℂ) * I) * ⟪b k, x⟫_ℂ‖ ≤
      √(∑ k ∈ s, ‖v k‖ ^ 2) * ‖x‖ := by
  have hsum : ∑ k ∈ s, conj (v k) * (lam k : ℂ) ^ ((t : ℂ) * I) * ⟪b k, x⟫_ℂ =
      ⟪∑ k ∈ s, (v k * conj ((lam k : ℂ) ^ ((t : ℂ) * I))) • b k, x⟫_ℂ := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [inner_smul_left, map_mul, conj_conj]
  rw [hsum]
  refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (le_of_eq ?_) (norm_nonneg _))
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sum_smul_sq]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [norm_mul, RCLike.norm_conj, norm_cpow_mul_I (hlam k), mul_one]

omit hb in
private theorem diffContOnCl_stripPairing (s : Finset κ) (v : κ → ℂ)
    {F : ℂ → (A.domainCouple hA h hpos hker).SumSpace}
    (hF : DiffContOnCl ℂ F (verticalStrip 0 1)) (hlam : ∀ k, 0 < lam k) :
    DiffContOnCl ℂ (stripPairing hA h hpos hker (b := b) (lam := lam) s v F)
      (verticalStrip 0 1) := by
  have hE : DiffContOnCl ℂ (fun z ↦ (A.domainCouple hA h hpos hker).sumSpaceEmbed (F z))
      (verticalStrip 0 1) :=
    (A.domainCouple hA h hpos hker).sumSpaceEmbed.differentiable.comp_diffContOnCl hF
  have hterm : ∀ k ∈ s, DiffContOnCl ℂ (fun z ↦ conj (v k) * (lam k : ℂ) ^ z *
      ⟪b k, (A.domainCouple hA h hpos hker).sumSpaceEmbed (F z)⟫_ℂ) (verticalStrip 0 1) :=
    fun k _ ↦ ((differentiable_const _).mul (differentiable_id.const_cpow
      (Or.inl (by exact_mod_cast (hlam k).ne')))).diffContOnCl.smul
        ((innerSL ℂ (b k)).differentiable.comp_diffContOnCl hE)
  exact ⟨DifferentiableOn.fun_sum fun k hk ↦ (hterm k hk).differentiableOn,
    continuousOn_finsetSum _ fun k hk ↦ (hterm k hk).continuousOn⟩

omit hb in
private theorem bddAbove_stripPairing (s : Finset κ) (v : κ → ℂ)
    {F : ℂ → (A.domainCouple hA h hpos hker).SumSpace}
    {g : C₀(ℝ, H) × C₀(ℝ, H)} (hF : (A.domainCouple hA h hpos hker).IsStripFunction F g)
    (hlam : ∀ k, 0 < lam k) :
    BddAbove ((norm ∘ stripPairing hA h hpos hker (b := b) (lam := lam) s v F) ''
      verticalClosedStrip 0 1) := by
  obtain ⟨K, hK⟩ := hF.exists_norm_le
  set E := (A.domainCouple hA h hpos hker).sumSpaceEmbed
  refine ⟨∑ k ∈ s, ‖v k‖ * max 1 (lam k) * (‖E‖ * K), ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [norm_mul, norm_mul, RCLike.norm_conj]
  refine mul_le_mul
    (mul_le_mul_of_nonneg_left (norm_ofReal_cpow_le_max_one (hlam k).le hz) (norm_nonneg _))
    ((norm_inner_le_norm _ _).trans ?_) (norm_nonneg _) (by positivity)
  rw [b.orthonormal.norm_eq_one, one_mul]
  exact (E.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hK z hz) (norm_nonneg _))

/-- **The three-lines step.** For an admissible function `F` with traces `g`, the pairing at `θ`
is bounded by `‖v|_s‖ ‖g‖`. -/
private theorem norm_stripPairing_le (hθ : θ ≤ 1) (hlam : ∀ k, 0 < lam k) (s : Finset κ)
    (v : κ → ℂ) {F : ℂ → (A.domainCouple hA h hpos hker).SumSpace} {g : C₀(ℝ, H) × C₀(ℝ, H)}
    (hF : (A.domainCouple hA h hpos hker).IsStripFunction F g) :
    ‖stripPairing hA h hpos hker (b := b) (lam := lam) s v F θ‖ ≤
      √(∑ k ∈ s, ‖v k‖ ^ 2) * ‖g‖ := by
  set N := √(∑ k ∈ s, ‖v k‖ ^ 2) * ‖g‖
  have ha : ∀ z ∈ re ⁻¹' {0}, ‖stripPairing hA h hpos hker (b := b) (lam := lam) s v F z‖ ≤ N :=
    fun z hz ↦ by
    obtain ⟨t, rfl⟩ : ∃ t : ℝ, z = t * I :=
      ⟨z.im, Complex.ext (by simpa using hz) (by simp)⟩
    rw [stripPairing, hF.apply_mul_I, sumSpaceEmbed_fstToSum, domainCouple_embed₀,
      ContinuousLinearMap.id_apply]
    exact (norm_sum_mul_cpow_mul_inner_le hlam s v _ _).trans (mul_le_mul_of_nonneg_left
      ((ZeroAtInftyContinuousMap.norm_coe_le_norm _ _).trans (norm_fst_le g)) (by positivity))
  have hb' : ∀ z ∈ re ⁻¹' {1}, ‖stripPairing hA h hpos hker (b := b) (lam := lam) s v F z‖ ≤ N :=
    fun z hz ↦ by
    obtain ⟨t, rfl⟩ : ∃ t : ℝ, z = 1 + t * I :=
      ⟨z.im, Complex.ext (by simpa using hz) (by simp)⟩
    -- On `re z = 1` the value is `A^{-1} (g₁ t)`, and `λₖ ^ (1 + i t) ⟪bₖ, A^{-1} x⟫` is
    -- `λₖ ^ (i t) ⟪bₖ, x⟫`.
    have hval : stripPairing hA h hpos hker (b := b) (lam := lam) s v F (1 + t * I) =
        ∑ k ∈ s, conj (v k) * (lam k : ℂ) ^ ((t : ℂ) * I) * ⟪b k, g.2 t⟫_ℂ := by
      rw [stripPairing, hF.apply_one_add_mul_I, sumSpaceEmbed_sndToSum, domainCouple_embed₁]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hl : (lam k : ℂ) ≠ 0 := by exact_mod_cast (hlam k).ne'
      rw [inner_negPow hA h hb, cpow_add _ _ hl, cpow_one]
      have hinv : ((lam k ^ (-((1 : ℝ≥0) : ℝ)) : ℝ) : ℂ) = (lam k : ℂ)⁻¹ := by
        rw [NNReal.coe_one, Real.rpow_neg_one, ofReal_inv]
      rw [hinv]
      field_simp
    rw [hval]
    exact (norm_sum_mul_cpow_mul_inner_le hlam s v _ _).trans (mul_le_mul_of_nonneg_left
      ((ZeroAtInftyContinuousMap.norm_coe_le_norm _ _).trans (norm_snd_le g)) (by positivity))
  have h3 := norm_le_interp_of_mem_verticalClosedStrip₀₁'
    (stripPairing hA h hpos hker (b := b) (lam := lam) s v F) (z := θ)
    (by simpa [verticalClosedStrip] using mem_Icc_coe hθ)
    (diffContOnCl_stripPairing hA h hpos hker s v hF.diffContOnCl hlam)
    (bddAbove_stripPairing hA h hpos hker s v hF hlam) ha hb'
  refine h3.trans_eq ?_
  rw [ofReal_re, ← Real.rpow_add' (by positivity) (by norm_num), sub_add_cancel, Real.rpow_one]

/-- The coordinates `λₖ ^ θ ⟪bₖ, a⟫` of an element `a` of `[H, dom A]_θ` are square-summable,
with `ℓ²` norm at most its interpolation norm. -/
private theorem sum_norm_sq_le (hθ : θ ≤ 1) (hlam : ∀ k, 0 < lam k)
    (u : (A.domainCouple hA h hpos hker).ComplexMethodSpace θ) (s : Finset κ) :
    ∑ k ∈ s, ‖(lam k : ℂ) ^ (θ : ℂ) * ⟪b k, (A.domainCouple hA h hpos hker).sumSpaceEmbed
      (ComplexMethodSpace.toSum u)⟫_ℂ‖ ^ 2 ≤ ‖u‖ ^ 2 := by
  set v : κ → ℂ := fun k ↦ (lam k : ℂ) ^ (θ : ℂ) *
    ⟪b k, (A.domainCouple hA h hpos hker).sumSpaceEmbed (ComplexMethodSpace.toSum u)⟫_ℂ
  set S := ∑ k ∈ s, ‖v k‖ ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun k _ ↦ by positivity
  -- Every trace `g` representing `u` gives `√S ≤ ‖g‖`.
  have key (g) (hg : ComplexMethodSpace.mk θ g = u) : √S ≤ ‖g‖ := by
    have hF := (A.domainCouple hA h hpos hker).isStripFunction_stripFunction g
    have hFθ : (A.domainCouple hA h hpos hker).stripFunction g θ =
        ComplexMethodSpace.toSum u := by
      rw [← hg, ComplexMethodSpace.toSum_mk, stripEval_apply]
    have hval : stripPairing hA h hpos hker (b := b) (lam := lam) s v
        ((A.domainCouple hA h hpos hker).stripFunction g) θ = (S : ℂ) := by
      rw [stripPairing, hFθ]
      push_cast [S]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_assoc, ← conj_mul']
    have h3 := norm_stripPairing_le hA h hpos hker hb θ hθ hlam s v hF
    rw [hval, norm_real, Real.norm_of_nonneg hS] at h3
    rcases hS.eq_or_lt with hS0 | hSpos
    · rw [← hS0, Real.sqrt_zero]
      exact norm_nonneg _
    · have hsq : 0 < √S := Real.sqrt_pos.2 hSpos
      refine le_of_mul_le_mul_left ?_ hsq
      rwa [Real.mul_self_sqrt hS]
  have hle : √S ≤ ‖u‖ := by
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    obtain ⟨g, hg, hgε⟩ := ComplexMethodSpace.norm_lt_iff.1 (lt_add_of_pos_right ‖u‖ hε)
    exact (key g hg).trans_lt hgε
  calc S = √S ^ 2 := (Real.sq_sqrt hS).symm
    _ ≤ ‖u‖ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2

/-- Every element of `[H, dom A]_θ` is `A^{-θ} y` for some `y` with `‖y‖ ≤ ‖u‖`. -/
private theorem exists_negPow_eq_and_norm_le (hθ : θ ≤ 1) (hlam : ∀ k, 0 < lam k)
    (u : (A.domainCouple hA h hpos hker).ComplexMethodSpace θ) :
    ∃ y : H, A.negPow hA h θ y =
        (A.domainCouple hA h hpos hker).sumSpaceEmbed (ComplexMethodSpace.toSum u) ∧
      ‖y‖ ≤ ‖u‖ := by
  set a := (A.domainCouple hA h hpos hker).sumSpaceEmbed (ComplexMethodSpace.toSum u)
  set v : κ → ℂ := fun k ↦ (lam k : ℂ) ^ (θ : ℂ) * ⟪b k, a⟫_ℂ
  have hsum := sum_norm_sq_le hA h hpos hker hb θ hθ hlam u
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hsum' : ∀ s : Finset κ, ∑ k ∈ s, ‖v k‖ ^ (2 : ℝ≥0∞).toReal ≤ ‖u‖ ^ (2 : ℝ≥0∞).toReal :=
    fun s ↦ by
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    exact hsum s
  have hv : Memℓp v 2 := memℓp_gen' hsum'
  refine ⟨b.repr.symm ⟨v, hv⟩, ?_, ?_⟩
  · refine b.repr.injective (lp.ext (funext fun k ↦ ?_))
    have hvk : (⟨v, hv⟩ : ℓ²(κ, ℂ)) k = (lam k : ℂ) ^ (θ : ℂ) * ⟪b k, a⟫_ℂ := rfl
    rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply, inner_negPow hA h hb,
      ← HilbertBasis.repr_apply_apply, LinearIsometryEquiv.apply_symm_apply, hvk, ← mul_assoc,
      ofReal_cpow (hlam k).le, ← cpow_add _ _ (by exact_mod_cast (hlam k).ne')]
    simp
  · rw [LinearIsometryEquiv.norm_map]
    exact lp.norm_le_of_forall_sum_le hp (norm_nonneg _) hsum'

end Eigen

/-! ### The identification `[H, dom A]_θ = dom A^θ` -/

variable (θ : ℝ≥0)

/-- An isometry `[H, dom A]_θ ≃ H` whose composition with `A^{-θ}` is the inclusion of
`[H, dom A]_θ` into `H + dom A`, read in `H`. -/
private theorem exists_linearIsometryEquiv (hθ : θ ≤ 1) :
    ∃ e : (A.domainCouple hA h hpos hker).ComplexMethodSpace θ ≃ₗᵢ[ℂ] H,
      ∀ u, A.negPow hA h θ (e u) =
        (A.domainCouple hA h hpos hker).sumSpaceEmbed (ComplexMethodSpace.toSum u) := by
  obtain ⟨κ, b, lam, hbA⟩ :=
    hA.isFormalAdjoint.exists_hilbertBasis_forall_apply_eq_smul_of_hasCompactResolvent h
  have hlam : ∀ k, 0 < lam k := fun k ↦ by
    obtain ⟨hk, hAk⟩ := hbA k
    exact pos_of_apply_eq_smul hpos hker (u := ⟨b k, hk⟩) (b.orthonormal.ne_zero k) hAk
  simp only [RCLike.ofReal_eq_complex_ofReal] at hbA
  have hb : ∀ (k : κ) (s : ℝ≥0),
      A.negPow hA h s (b k) = ((lam k ^ (-(s : ℝ)) : ℝ) : ℂ) • b k := fun k s ↦ by
    obtain ⟨hk, hAk⟩ := hbA k
    exact negPow_apply_of_apply_eq_smul hpos s ⟨b k, hk⟩ hAk
  set T := toComplexMethod hA h hpos hker hb θ hθ hlam
  have hT := sumSpaceEmbed_toSum_toComplexMethod hA h hpos hker hb θ hθ hlam
  have hnorm : ∀ y, ‖T y‖ = ‖y‖ := fun y ↦ by
    refine le_antisymm (norm_toComplexMethod_le hA h hpos hker hb θ hθ hlam y) ?_
    obtain ⟨y', hy', hle⟩ := exists_negPow_eq_and_norm_le hA h hpos hker hb θ hθ hlam (T y)
    rw [hT] at hy'
    exact (congrArg norm (negPow_injective hpos hker θ hy')).symm.le.trans hle
  have hsurj : Function.Surjective T := fun u ↦ by
    obtain ⟨y, hy, -⟩ := exists_negPow_eq_and_norm_le hA h hpos hker hb θ hθ hlam u
    exact ⟨y, ComplexMethodSpace.ext <| (A.domainCouple hA h hpos hker).sumSpace_ext <| by
      rw [hT, hy]⟩
  let e₀ : H ≃ₗᵢ[ℂ] (A.domainCouple hA h hpos hker).ComplexMethodSpace θ :=
    LinearIsometryEquiv.ofSurjective { toLinearMap := T.toLinearMap, norm_map' := hnorm } hsurj
  refine ⟨e₀.symm, fun u ↦ ?_⟩
  conv_rhs => rw [← e₀.apply_symm_apply u]
  exact (hT _).symm

/-- **Complex interpolation of the domains of the powers of a positive operator.** For a strictly
positive self-adjoint operator `A` with compact resolvent and `0 ≤ θ ≤ 1`, the complex
interpolation space `[H, dom A]_θ` of the couple `(H, dom A)` is the domain of `A^θ`, with the
norm `‖A^θ u‖`: this isometry `[H, dom A]_θ ≃ H` sends `u` to `A^θ u`
(`LinearPMap.posPow_sumSpaceEmbed_toSum`), and its inverse sends `y` to `A^{-θ} y`
(`LinearPMap.sumSpaceEmbed_toSum_domainCoupleComplexMethodEquiv_symm_apply`). -/
def domainCoupleComplexMethodEquiv (hθ : θ ≤ 1) :
    (A.domainCouple hA h hpos hker).ComplexMethodSpace θ ≃ₗᵢ[ℂ] H :=
  (exists_linearIsometryEquiv hA h hpos hker θ hθ).choose

/-- `A^{-θ}` maps the image of `u ∈ [H, dom A]_θ` under the isometry back to `u`. -/
@[simp]
theorem negPow_domainCoupleComplexMethodEquiv_apply (hθ : θ ≤ 1)
    (u : (A.domainCouple hA h hpos hker).ComplexMethodSpace θ) :
    A.negPow hA h θ (A.domainCoupleComplexMethodEquiv hA h hpos hker θ hθ u) =
      (A.domainCouple hA h hpos hker).sumSpaceEmbed (ComplexMethodSpace.toSum u) :=
  (exists_linearIsometryEquiv hA h hpos hker θ hθ).choose_spec u

/-- The inverse of the isometry `[H, dom A]_θ ≃ H` is `A^{-θ}`. -/
@[simp]
theorem sumSpaceEmbed_toSum_domainCoupleComplexMethodEquiv_symm_apply (hθ : θ ≤ 1) (y : H) :
    (A.domainCouple hA h hpos hker).sumSpaceEmbed
        (ComplexMethodSpace.toSum
          ((A.domainCoupleComplexMethodEquiv hA h hpos hker θ hθ).symm y)) =
      A.negPow hA h θ y := by
  rw [← negPow_domainCoupleComplexMethodEquiv_apply hA h hpos hker θ hθ,
    LinearIsometryEquiv.apply_symm_apply]

/-- **`[H, dom A]_θ = dom A^θ`.** An element of the sum `H + dom A` lies in the complex
interpolation space `[H, dom A]_θ` exactly when it lies in the domain of `A^θ`. -/
theorem exists_complexMethodSpace_toSum_eq_iff_mem_domain_posPow (hθ : θ ≤ 1)
    {w : (A.domainCouple hA h hpos hker).SumSpace} :
    (∃ v : (A.domainCouple hA h hpos hker).ComplexMethodSpace θ,
        ComplexMethodSpace.toSum v = w) ↔
      (A.domainCouple hA h hpos hker).sumSpaceEmbed w ∈ (A.posPow hA h θ).domain := by
  rw [posPow_domain]
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨_, negPow_domainCoupleComplexMethodEquiv_apply hA h hpos hker θ hθ v⟩
  · rintro ⟨y, hy⟩
    refine ⟨(A.domainCoupleComplexMethodEquiv hA h hpos hker θ hθ).symm y,
      (A.domainCouple hA h hpos hker).sumSpace_ext ?_⟩
    rw [sumSpaceEmbed_toSum_domainCoupleComplexMethodEquiv_symm_apply]
    exact hy

/-- Every element of `[H, dom A]_θ`, read in `H`, lies in the domain of `A^θ`. -/
theorem sumSpaceEmbed_toSum_mem_domain_posPow (hθ : θ ≤ 1)
    (u : (A.domainCouple hA h hpos hker).ComplexMethodSpace θ) :
    (A.domainCouple hA h hpos hker).sumSpaceEmbed (ComplexMethodSpace.toSum u) ∈
      (A.posPow hA h θ).domain :=
  (exists_complexMethodSpace_toSum_eq_iff_mem_domain_posPow hA h hpos hker θ hθ).1 ⟨u, rfl⟩

/-- On `[H, dom A]_θ`, the isometry `[H, dom A]_θ ≃ H` is `A^θ`. In particular the interpolation
norm of `u` is `‖A^θ u‖`. -/
theorem posPow_sumSpaceEmbed_toSum (hθ : θ ≤ 1)
    (u : (A.domainCouple hA h hpos hker).ComplexMethodSpace θ) :
    A.posPow hA h θ ⟨_, A.sumSpaceEmbed_toSum_mem_domain_posPow hA h hpos hker θ hθ u⟩ =
      A.domainCoupleComplexMethodEquiv hA h hpos hker θ hθ u :=
  (posPow_apply_eq_iff hpos hker θ _ _).2
    (negPow_domainCoupleComplexMethodEquiv_apply hA h hpos hker θ hθ u).symm

/-! ### Couples identified with `(H, dom A)` -/

section Couple

variable {X₀ X₁ V : Type*} [NormedAddCommGroup X₀] [NormedSpace ℂ X₀] [NormedAddCommGroup X₁]
  [NormedSpace ℂ X₁] [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [ContinuousAdd V]
  [T1Space V]

variable {θ}

include hpos hker in
/-- **Interpolation spaces of a couple identified with `(H, dom A)`.** Let `(X₀, X₁)` be a
compatible couple in `V`, read in `H` through an injective linear map `j : V → H`, and let
`e₀ : H ≃ X₀` and `e₁ : H ≃ X₁` be isomorphisms through which `X₀` reads as `H`,
`j (e₀ f) = f`, and `X₁` as `dom A`, `j (e₁ f) = A^{-1} f`. Then for `0 ≤ θ ≤ 1`, `A^{-θ}` is an
isomorphism of `H` onto `[X₀, X₁]_θ`, read in `H` through `j`. For an elliptic operator of order
`m` whose domain is `H^m`, with `(X₀, X₁) = (H⁰, H^m)`, this identifies the domain of `A^θ` with
`[H⁰, H^m]_θ`. -/
theorem exists_continuousLinearEquiv_complexMethodSpace_eq_negPow
    (S : CompatibleCouple ℂ X₀ X₁ V) {j : V →ₗ[ℂ] H} (hj : Function.Injective j)
    (e₀ : H ≃L[ℂ] X₀) (e₁ : H ≃L[ℂ] X₁) (h₀ : ∀ f, j (S.embed₀ (e₀ f)) = f)
    (h₁ : ∀ f, j (S.embed₁ (e₁ f)) = A.negPow hA h 1 f) (hθ : θ ≤ 1) :
    ∃ Φ : H ≃L[ℂ] S.ComplexMethodSpace θ, ∀ f,
      j (S.sumSpaceEmbed (ComplexMethodSpace.toSum (Φ f))) = A.negPow hA h θ f := by
  -- `e₀` and `e₁` identify the couple `(H, dom A)` with `(X₀, X₁)`.
  have hD : ∀ x : (A.domainCouple hA h hpos hker).inter,
      S.fstToSum (e₀ ((A.domainCouple hA h hpos hker).interFst x)) =
        S.sndToSum (e₁ ((A.domainCouple hA h hpos hker).interSnd x)) := fun x ↦ by
    have hx := (A.domainCouple hA h hpos hker).embed₀_interFst x
    rw [domainCouple_embed₀, domainCouple_embed₁, ContinuousLinearMap.id_apply] at hx
    refine S.sumSpace_ext (hj ?_)
    rw [S.sumSpaceEmbed_fstToSum, S.sumSpaceEmbed_sndToSum, h₀, h₁, hx]
  have hD' : ∀ x : (A.domainCouple hA h hpos hker).inter,
      S.fstToSum.comp (e₀ : H →L[ℂ] X₀) ((A.domainCouple hA h hpos hker).interFst x) =
        S.sndToSum.comp (e₁ : H →L[ℂ] X₁) ((A.domainCouple hA h hpos hker).interSnd x) :=
    fun x ↦ by simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] using hD x
  have hDsymm : ∀ y : S.inter,
      (A.domainCouple hA h hpos hker).fstToSum (e₀.symm (S.interFst y)) =
        (A.domainCouple hA h hpos hker).sndToSum (e₁.symm (S.interSnd y)) := fun y ↦ by
    refine (A.domainCouple hA h hpos hker).sumSpace_ext ?_
    rw [sumSpaceEmbed_fstToSum, sumSpaceEmbed_sndToSum, domainCouple_embed₀, domainCouple_embed₁,
      ContinuousLinearMap.id_apply, ← h₀ (e₀.symm (S.interFst y)), ← h₁ (e₁.symm (S.interSnd y)),
      e₀.apply_symm_apply, e₁.apply_symm_apply, S.embed₀_interFst]
  -- `[H, dom A]_θ ≃ [X₀, X₁]_θ` lies over `e₀ + e₁`, which reads as the identity in `H`.
  have hlift (w : (A.domainCouple hA h hpos hker).SumSpace) :
      j (S.sumSpaceEmbed ((A.domainCouple hA h hpos hker).sumLift
        (S.fstToSum.comp (e₀ : H →L[ℂ] X₀)) (S.sndToSum.comp (e₁ : H →L[ℂ] X₁)) hD' w)) =
        (A.domainCouple hA h hpos hker).sumSpaceEmbed w := by
    obtain ⟨a, b, rfl⟩ := (A.domainCouple hA h hpos hker).exists_fstToSum_add_sndToSum_eq w
    -- These additions carry the instances of the couples, which the generic `map_add` does not
    -- unify with, so `map_add` is instantiated with each map given explicitly.
    rw [ContinuousLinearMap.map_add ((A.domainCouple hA h hpos hker).sumLift
        (S.fstToSum.comp (e₀ : H →L[ℂ] X₀)) (S.sndToSum.comp (e₁ : H →L[ℂ] X₁)) hD'),
      S.sumSpaceEmbed.map_add, (A.domainCouple hA h hpos hker).sumSpaceEmbed.map_add, j.map_add]
    simp only [sumLift_fstToSum, sumLift_sndToSum, ContinuousLinearMap.comp_apply,
      sumSpaceEmbed_fstToSum, sumSpaceEmbed_sndToSum, ContinuousLinearEquiv.coe_coe, h₀, h₁,
      domainCouple_embed₀, domainCouple_embed₁, ContinuousLinearMap.id_apply]
  have hmap (u : (A.domainCouple hA h hpos hker).ComplexMethodSpace θ) :
      j (S.sumSpaceEmbed (ComplexMethodSpace.toSum
        (ComplexMethodSpace.mapEquiv θ e₀ e₁ hD hDsymm u))) =
        (A.domainCouple hA h hpos hker).sumSpaceEmbed (ComplexMethodSpace.toSum u) := by
    rw [ComplexMethodSpace.toSum_mapEquiv]
    exact hlift _
  -- `H ≃ [H, dom A]_θ` is `A^{-θ}`.
  refine ⟨(A.domainCoupleComplexMethodEquiv hA h hpos hker θ hθ).symm.toContinuousLinearEquiv.trans
    (ComplexMethodSpace.mapEquiv θ e₀ e₁ hD hDsymm), fun f ↦ ?_⟩
  rw [ContinuousLinearEquiv.trans_apply, hmap, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    sumSpaceEmbed_toSum_domainCoupleComplexMethodEquiv_symm_apply]

end Couple

end LinearPMap
