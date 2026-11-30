/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Extend
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ClosedForm.Basic
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Power

/-!
# The square root of the operator of a closed form

Let `q` be a bounded sesquilinear form on a complex Hilbert space `V`, coercive in the sense that
`c ‖u‖ ^ 2 ≤ re (q u u)` for some `c > 0`, and let `j : V → H` be a continuous injective linear map
with dense range into a complex Hilbert space `H`. By the first representation theorem, `q`
represents a closed operator `A = j.closedFormOperator hj hdense q` on `H`
(`ContinuousLinearMap.closedFormOperator`), with `⟪A (j u), j v⟫ = q u v` on its domain. When `A`
is self-adjoint, as it is for Hermitian `q`, and has compact resolvent, as it does when `j` is
compact, it is strictly positive, and its spectral square root `A^{1/2}`
(`LinearPMap.posPow`) is defined.

**Kato's second representation theorem** identifies the domain of `A^{1/2}` with the form domain:

`dom A^{1/2} = j(V)` (`ContinuousLinearMap.domain_posPow_half_closedFormOperator`),

and `A^{1/2}` represents the form:

`⟪A^{1/2} (j u), A^{1/2} (j v)⟫ = q u v` for all `u v : V`
(`ContinuousLinearMap.inner_posPow_half_closedFormOperator`).

So the domain of `A` is in general strictly smaller than `j(V)`, but the domain of its square root
is exactly `j(V)`, and `v ↦ A^{1/2} (j v)` is an isometry from `V` with the norm `(re q v v)^{1/2}`
into `H`. This is how the first Sobolev domain of a form-realized operator is identified: for an
energy form on a first-order Sobolev space `V = H¹`, such as `⟪∇u, ∇v⟫ + ⟪u, v⟫` for `1 + ∇*∇`, it
identifies the domain of the square root with `H¹`.

## The argument

Write `K = A^{-1/2}` (`LinearPMap.negPow`) and `S : H → V` for the Lax--Milgram solution map,
`q (S h) v = ⟪h, j v⟫`, so that `j (S h)` lies in the domain of `A` with `A (j (S h)) = h`. Then
`K (K h) = A⁻¹ h = j (S h)`, hence

`⟪K h, K h'⟫ = ⟪h, j (S h')⟫ = q (S h) (S h')`,

and in particular `‖K h‖ ^ 2 ≤ ‖q‖ ‖S h‖ ^ 2`. Since `S` has dense range
(`InnerProductSpace.denseRange_formSolutionMap`), `K` therefore factors as `F ∘ S` for a bounded
operator `F : V → H`, the continuous extension of `S h ↦ K h`, and by density `K (F v) = j v` and
`⟪F u, F v⟫ = q u v`. The first identity places `j v` in the domain `range K` of `A^{1/2}`, with
`A^{1/2} (j v) = F v`. By coercivity `F` is bounded below, so its range is closed; it contains the
dense range of `K`, so `F` is surjective, and every `K y = K (F v) = j v` lies in `j(V)`.

## Main results

* `ContinuousLinearMap.domain_posPow_half_closedFormOperator`: the domain of `A^{1/2}` is `j(V)`.
* `ContinuousLinearMap.apply_mem_domain_posPow_half_closedFormOperator`: `j v` lies in the domain
  of `A^{1/2}` for every `v : V`.
* `ContinuousLinearMap.inner_posPow_half_closedFormOperator`:
  `⟪A^{1/2} (j u), A^{1/2} (j v)⟫ = q u v`.

## References

* T. Kato, *Perturbation Theory for Linear Operators*, Springer (1995), Chapter VI, §2.6,
  Theorem 2.23 (the second representation theorem).
-/

public section

noncomputable section

open scoped InnerProductSpace NNReal

namespace ContinuousLinearMap

open InnerProductSpace LinearPMap

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {j : V →L[ℂ] H} {hj : Function.Injective j} {hdense : DenseRange j} {q : V →L⋆[ℂ] V →L[ℂ] ℂ}
  {c : ℝ} (hc : 0 < c) (hcoercive : ∀ u, c * ‖u‖ ^ 2 ≤ RCLike.re (q u u))

include hc hcoercive

/-- A coercive form has an invertible Fréchet--Riesz operator. -/
private theorem isUnit_shiftedForm_zero [CompleteSpace V] :
    IsUnit (continuousLinearMapOfBilin (shiftedForm j q 0)) :=
  isUnit_continuousLinearMapOfBilin_shiftedForm j hc le_rfl fun u ↦ by simpa using hcoercive u

/-- The operator of a coercive form has nonnegative quadratic form. -/
private theorem re_inner_closedFormOperator_nonneg (x : (closedFormOperator j hj hdense q).domain) :
    0 ≤ RCLike.re ⟪closedFormOperator j hj hdense q x, (x : H)⟫_ℂ := by
  simpa using mul_norm_sq_le_re_inner_closedFormOperator j hj hdense q (γ := 0)
    (fun u ↦ by simpa using (mul_nonneg hc.le (sq_nonneg ‖u‖)).trans (hcoercive u)) x

/-- A coercive form has no nonzero isotropic vectors. -/
private theorem eq_zero_of_apply_self_eq_zero {u : V} (hu : q u u = 0) : u = 0 := by
  have h0 : c * ‖u‖ ^ 2 ≤ 0 := by simpa [hu] using hcoercive u
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
    (le_antisymm (nonpos_of_mul_nonpos_right h0 hc) (sq_nonneg _)))

variable [CompleteSpace V] [CompleteSpace H]
  (hA : IsSelfAdjoint (closedFormOperator j hj hdense q))
  (h : (closedFormOperator j hj hdense q).HasCompactResolvent)

/-- The square root `A^{-1/2}` of the inverse of the operator of a coercive form composes with
itself to the solution operator: `A^{-1/2} (A^{-1/2} f) = j (S f)`, where `S f` solves
`q (S f) v = ⟪f, j v⟫`. -/
private theorem negPow_half_negPow_half_apply (f : H) :
    (closedFormOperator j hj hdense q).negPow hA h (1 / 2)
        ((closedFormOperator j hj hdense q).negPow hA h (1 / 2) f) =
      j (formSolutionMap (shiftedForm j q 0) (isUnit_shiftedForm_zero hc hcoercive) j f) := by
  have hpos := re_inner_closedFormOperator_nonneg (hj := hj) (hdense := hdense) hc hcoercive
  have hunit := isUnit_shiftedForm_zero (j := j) hc hcoercive
  have hmem := formSolutionOperator_shiftedForm_mem_domain j hj hdense q hunit f
  -- `x = j (S f)` lies in the domain of `A` with `A x = f`, so `A⁻¹ f = x`.
  have hAx : closedFormOperator j hj hdense q ⟨_, hmem⟩ = f := by
    rw [closedFormOperator_formSolutionOperator_shiftedForm]
    simp
  rw [← mul_apply_eq_comp, ← negPow_add hpos, add_halves, negPow_one hpos]
  calc (closedFormOperator j hj hdense q).greenOperator hA h f
      = (closedFormOperator j hj hdense q).greenOperator hA h
          (closedFormOperator j hj hdense q ⟨_, hmem⟩) := by rw [hAx]
    _ = j (formSolutionMap (shiftedForm j q 0) hunit j f) := by
        rw [(closedFormOperator j hj hdense q).greenOperator_apply_apply_of_ker_eq_bot hA h
          (ker_closedFormOperator_eq_bot j hj hdense q fun _ ↦
            eq_zero_of_apply_self_eq_zero hc hcoercive)]
        exact formSolutionOperator_apply _ _ _ _

/-- The square root `A^{-1/2}` of the inverse represents the form on the range of the solution
map: `⟪A^{-1/2} f, A^{-1/2} f'⟫ = q (S f) (S f')`. -/
private theorem inner_negPow_half_apply (f f' : H) :
    ⟪(closedFormOperator j hj hdense q).negPow hA h (1 / 2) f,
        (closedFormOperator j hj hdense q).negPow hA h (1 / 2) f'⟫_ℂ =
      q (formSolutionMap (shiftedForm j q 0) (isUnit_shiftedForm_zero hc hcoercive) j f)
        (formSolutionMap (shiftedForm j q 0) (isUnit_shiftedForm_zero hc hcoercive) j f') := by
  have hK := isSelfAdjoint_iff_isSymmetric.mp (isSelfAdjoint_negPow (hA := hA) (h := h) (1 / 2))
    f ((closedFormOperator j hj hdense q).negPow hA h (1 / 2) f')
  refine hK.trans ?_
  rw [coe_coe, negPow_half_negPow_half_apply hc hcoercive hA h,
    ← apply_formSolutionMap (shiftedForm j q 0) (isUnit_shiftedForm_zero hc hcoercive) j f]
  simp

/-- The square root of the operator of a coercive form, read on the form domain: a bounded
operator `F : V → H` with `A^{-1/2} (F v) = j v` and `⟪F u, F v⟫ = q u v`, whose range contains
that of `A^{-1/2}`. It is the continuous extension of `S f ↦ A^{-1/2} f` along the solution map
`S`, whose range is dense. -/
private theorem exists_negPow_half_comp_eq :
    ∃ F : V →L[ℂ] H,
      (∀ v, (closedFormOperator j hj hdense q).negPow hA h (1 / 2) (F v) = j v) ∧
        (∀ u v, ⟪F u, F v⟫_ℂ = q u v) ∧
          ∀ f, ∃ v, F v = (closedFormOperator j hj hdense q).negPow hA h (1 / 2) f := by
  set K := (closedFormOperator j hj hdense q).negPow hA h (1 / 2)
  set S := formSolutionMap (shiftedForm j q 0) (isUnit_shiftedForm_zero hc hcoercive) j
  have hS : DenseRange S := denseRange_formSolutionMap _ _ hj
  -- `‖K f‖ ≤ √‖q‖ ‖S f‖`, since `‖K f‖ ^ 2 = re (q (S f) (S f)) ≤ ‖q‖ ‖S f‖ ^ 2`.
  have hbound (f : H) : ‖K f‖ ≤ √‖q‖ * ‖S f‖ := by
    have hsq : ‖K f‖ ^ 2 ≤ ‖q‖ * ‖S f‖ ^ 2 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_negPow_half_apply hc hcoercive hA h, sq,
        ← mul_assoc]
      exact (RCLike.re_le_norm _).trans (q.le_opNorm₂ _ _)
    rw [← Real.sqrt_sq (norm_nonneg (K f)), ← Real.sqrt_sq (norm_nonneg (S f)),
      ← Real.sqrt_mul (norm_nonneg q)]
    exact Real.sqrt_le_sqrt hsq
  set F := (K : H →ₗ[ℂ] H).extendOfNorm (S : H →ₗ[ℂ] V)
  have hFS (f : H) : F (S f) = K f :=
    LinearMap.extendOfNorm_eq (f := (K : H →ₗ[ℂ] H)) (e := (S : H →ₗ[ℂ] V)) hS
      ⟨_, hbound⟩ f
  refine ⟨F, fun v ↦ ?_, fun u v ↦ ?_, fun f ↦ ⟨S f, hFS f⟩⟩
  · -- Both sides are continuous in `v` and agree on the dense range of `S`.
    refine congrFun (hS.equalizer (K.continuous.comp F.continuous) j.continuous
      (funext fun f ↦ ?_)) v
    simp only [Function.comp_apply, hFS]
    exact negPow_half_negPow_half_apply hc hcoercive hA h f
  · refine hS.induction_on₂ (p := fun u v ↦ ⟪F u, F v⟫_ℂ = q u v)
      (isClosed_eq (by fun_prop)
        ((q.continuous.comp continuous_fst).clm_apply continuous_snd)) (fun f f' ↦ ?_) u v
    simp only [hFS]
    exact inner_negPow_half_apply hc hcoercive hA h f f'

/-- **Kato's second representation theorem: the domain of the square root.** Let `q` be a coercive
bounded sesquilinear form on a complex Hilbert space `V`, `c ‖u‖ ^ 2 ≤ re (q u u)` with `c > 0`,
and `j : V → H` a continuous injective linear map with dense range into a complex Hilbert space
`H`. If the operator `A` represented by `q` along `j` is self-adjoint and has compact resolvent,
the domain of its square root `A^{1/2}` is the form domain `j(V)`. -/
theorem domain_posPow_half_closedFormOperator :
    ((closedFormOperator j hj hdense q).posPow hA h (1 / 2)).domain =
      LinearMap.range (j : V →ₗ[ℂ] H) := by
  obtain ⟨F, hKF, hF, hKrange⟩ := exists_negPow_half_comp_eq hc hcoercive hA h
  have hpos := re_inner_closedFormOperator_nonneg (hj := hj) (hdense := hdense) hc hcoercive
  have hker := ker_closedFormOperator_eq_bot j hj hdense q fun _ ↦
    eq_zero_of_apply_self_eq_zero hc hcoercive
  -- The range of `F` contains that of `A^{-1/2}`, which is the dense domain of `A^{1/2}`.
  have hdenseF : Dense (Set.range F) := by
    refine ((isSelfAdjoint_posPow (hA := hA) (h := h) hpos hker (1 / 2)).dense_domain).mono ?_
    intro x hx
    rw [SetLike.mem_coe, posPow_domain] at hx
    obtain ⟨g, rfl⟩ := hx
    exact hKrange g
  rw [posPow_domain]
  refine le_antisymm (fun x ⟨y, hy⟩ ↦ ?_) fun x ⟨v, hv⟩ ↦ ⟨F v, (hKF v).trans hv⟩
  -- `F` is bounded below, `c ‖v‖ ^ 2 ≤ ‖F v‖ ^ 2`, so its range is closed.
  have hbelow (v : V) : ‖v‖ ≤ (√c)⁻¹.toNNReal * ‖F v‖ := by
    have hsq : c * ‖v‖ ^ 2 ≤ ‖F v‖ ^ 2 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ) (F v), hF]
      exact hcoercive v
    rw [Real.coe_toNNReal _ (by positivity), le_inv_mul_iff₀ (by positivity),
      ← Real.sqrt_sq (norm_nonneg v), ← Real.sqrt_sq (norm_nonneg (F v)), ← Real.sqrt_mul hc.le]
    exact Real.sqrt_le_sqrt hsq
  have hclosed : IsClosed (Set.range F) :=
    (F.antilipschitz_of_bound hbelow).isClosed_range F.uniformContinuous
  obtain ⟨v, hv⟩ := (hclosed.closure_eq ▸ hdenseF.closure_eq) ▸ Set.mem_univ y
  exact ⟨v, by rw [← hy, ← hv]; exact (hKF v).symm⟩

/-- Every vector `j v` of the form domain lies in the domain of the square root `A^{1/2}` of the
operator represented by a coercive form `q` along `j`. -/
theorem apply_mem_domain_posPow_half_closedFormOperator (v : V) :
    j v ∈ ((closedFormOperator j hj hdense q).posPow hA h (1 / 2)).domain := by
  rw [domain_posPow_half_closedFormOperator hc hcoercive hA h]
  exact LinearMap.mem_range_self _ v

/-- **Kato's second representation theorem: the square root represents the form.** For the
operator `A` represented by a coercive form `q` along `j`, self-adjoint with compact resolvent,
`⟪A^{1/2} (j u), A^{1/2} (j v)⟫ = q u v` for all `u v : V`. In particular
`‖A^{1/2} (j v)‖ ^ 2 = re (q v v)`. -/
theorem inner_posPow_half_closedFormOperator (u v : V)
    (hu : j u ∈ ((closedFormOperator j hj hdense q).posPow hA h (1 / 2)).domain)
    (hv : j v ∈ ((closedFormOperator j hj hdense q).posPow hA h (1 / 2)).domain) :
    ⟪(closedFormOperator j hj hdense q).posPow hA h (1 / 2) ⟨j u, hu⟩,
        (closedFormOperator j hj hdense q).posPow hA h (1 / 2) ⟨j v, hv⟩⟫_ℂ = q u v := by
  obtain ⟨F, hKF, hF, -⟩ := exists_negPow_half_comp_eq hc hcoercive hA h
  have hpos := re_inner_closedFormOperator_nonneg (hj := hj) (hdense := hdense) hc hcoercive
  have hker := ker_closedFormOperator_eq_bot j hj hdense q fun _ ↦
    eq_zero_of_apply_self_eq_zero hc hcoercive
  -- `A^{1/2} (j w) = F w`, since `A^{-1/2} (F w) = j w`.
  have hB (w : V) (hw) :
      (closedFormOperator j hj hdense q).posPow hA h (1 / 2) ⟨j w, hw⟩ = F w :=
    (posPow_apply_eq_iff hpos hker _ _ _).2 (hKF w).symm
  rw [hB u hu, hB v hv, hF]

end ContinuousLinearMap
