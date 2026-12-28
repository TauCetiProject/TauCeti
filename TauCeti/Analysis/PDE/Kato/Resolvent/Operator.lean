/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Kato.Operator
public import TauCeti.Analysis.PDE.Kato.Resolvent.Basic

/-!
# The resolvent of `-div A∇` and the operators `θ_t` of the Kato square root problem

Let `A` be a uniformly elliptic field of complex matrices on an open set `Ω ⊆ ℝ^ι`, with constants
`λ ≤ Λ`, let `J(u, v) = ∫_Ω ⟪A ∇u, ∇v⟫` be its form on `W^{1,2}(Ω; ℂ)`
(`TauCeti.PDE.energyFormComplexW12L`) and `L = -div A∇` the operator of this form in `L²(Ω; ℂ)`
(`TauCeti.PDE.neumannOperatorComplex`). For real `t ≠ 0` the form `⟪u, v⟫ + t² J(u, v)` is coercive
on `W^{1,2}(Ω; ℂ)`. It is `t²` times the shifted form `J(u, v) + t⁻² ⟪u, v⟫` of `L + t⁻²`, for which
the Lax–Milgram theorem gives two bounded operators:

* the resolvent `(1 + t² L)⁻¹`, defined on `L²(Ω; ℂ)`;
* the operator `θ_t = -(1 + t² L)⁻¹ t div A`, defined on `L²(Ω; ℂ^ι)`, where the divergence is taken
  in the weak sense, against all of `W^{1,2}(Ω; ℂ)`.

Both have their values in `W^{1,2}(Ω; ℂ)`. Their composites with
`TauCeti.ComplexW12.value` are the corresponding operators into `L²(Ω; ℂ)`.

The identity `θ_t ∇u = t⁻¹ (u - (1 + t² L)⁻¹ u)` reduces quadratic estimates for `L` to quadratic
estimates for `θ_t`.

## Main declarations

* `TauCeti.PDE.IsUniformlyEllipticComplex.neumannResolventComplex`: the resolvent `(1 + t² L)⁻¹`,
  with its weak equation (`IsUniformlyEllipticComplex.inner_value_neumannResolventComplex_add`),
  which characterizes it (`IsUniformlyEllipticComplex.eq_neumannResolventComplex_iff`). It is the
  inverse of `1 + t² L` (`IsUniformlyEllipticComplex.value_neumannResolventComplex_eq_iff`,
  `IsUniformlyEllipticComplex.isResolventAt_neumannOperatorComplex`).
* `TauCeti.PDE.IsUniformlyEllipticComplex.neumannThetaComplex`: the operator `θ_t`, with its weak
  equation (`IsUniformlyEllipticComplex.inner_value_neumannThetaComplex_add`), which characterizes
  it (`IsUniformlyEllipticComplex.eq_neumannThetaComplex_iff`).
* `TauCeti.PDE.IsUniformlyEllipticComplex.neumannThetaComplex_gradient`: the identity
  `θ_t ∇u = t⁻¹ (u - (1 + t² L)⁻¹ u)`, and for `u` in the domain of `L`
  `IsUniformlyEllipticComplex.neumannThetaComplex_gradient_eq_smul_neumannResolventComplex`:
  `θ_t ∇u = t (1 + t² L)⁻¹ L u`.
* `TauCeti.PDE.IsUniformlyEllipticComplex.norm_value_comp_neumannResolventComplex_le` and
  `IsUniformlyEllipticComplex.norm_value_comp_neumannThetaComplex_le`: on `L²`, the norms are at
  most `1` and `Λ / (2 √λ)`, for all `t ≠ 0`.
* `TauCeti.PDE.IsUniformlyEllipticComplex.setIntegral_neumannResolventComplex_le_exp_neg_mul` and
  `IsUniformlyEllipticComplex.setIntegral_neumannThetaComplex_le_exp_neg_mul`: the off-diagonal
  (Davies–Gaffney) estimates for `t > 0`.

## References

* P. Auscher, S. Hofmann, M. Lacey, A. McIntosh, Ph. Tchamitchian, *The solution of the Kato square
  root problem for second order elliptic operators on `ℝⁿ`*, Ann. of Math. (2) 156 (2002), 633–654.
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace
open scoped InnerProductSpace

namespace TauCeti.PDE.IsUniformlyEllipticComplex

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure (EuclideanSpace ℝ ι)}
  [μ.IsAddHaarMeasure] {Ω : Opens (EuclideanSpace ℝ ι)} {A : EuclideanSpace ℝ ι → Matrix ι ι ℂ}
  {lam Lam t : ℝ}

/-! ### The two operators -/

/-- For `t ≠ 0`, the form `J(u, v) + t⁻² ⟪u, v⟫` is invertible on `W^{1,2}(Ω; ℂ)`. -/
private theorem isUnit_shiftedForm (hA : IsUniformlyEllipticComplex (μ.restrict Ω) A lam Lam)
    (ht : t ≠ 0) :
    IsUnit (InnerProductSpace.continuousLinearMapOfBilin (ContinuousLinearMap.scalarShiftedForm
      ComplexW12.value (energyFormComplexW12L hA.memLp_top_toEuclideanCLM) ((t : ℂ) ^ 2)⁻¹)) := by
  refine ContinuousLinearMap.isUnit_continuousLinearMapOfBilin_scalarShiftedForm_of_neg_lt_re _
    (γ := 0) hA.pos hA.mul_norm_sq_le_re_energyFormComplexW12L_self_add_mul_norm_value_sq
    (fun u => (zero_mul _).trans_le (hA.re_energyFormComplexW12L_self_nonneg u)) ?_
  rw [neg_zero, ← Complex.ofReal_pow, ← Complex.ofReal_inv, RCLike.re_eq_complex_re,
    Complex.ofReal_re]
  positivity

/-- The weak equation of `t⁻²` times the solution map of `J(u, v) + t⁻² ⟪u, v⟫` along `j`. -/
private theorem eq_smul_formSolutionMap_iff {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] (hA : IsUniformlyEllipticComplex (μ.restrict Ω) A lam Lam) (ht : t ≠ 0)
    (j : ComplexW12 μ Ω →L[ℂ] K) {h : K} {u : ComplexW12 μ Ω} :
    u = ((t : ℂ) ^ 2)⁻¹ • InnerProductSpace.formSolutionMap _ (hA.isUnit_shiftedForm ht) j h ↔
      ∀ v : ComplexW12 μ Ω, ⟪ComplexW12.value u, ComplexW12.value v⟫_ℂ +
        (t : ℂ) ^ 2 * energyFormComplexW12L hA.memLp_top_toEuclideanCLM u v = ⟪h, j v⟫_ℂ := by
  have ht' : (t : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.2 ht)
  have hB (u v : ComplexW12 μ Ω) : ContinuousLinearMap.scalarShiftedForm ComplexW12.value
      (energyFormComplexW12L hA.memLp_top_toEuclideanCLM) ((t : ℂ) ^ 2)⁻¹ u v =
        ((t : ℂ) ^ 2)⁻¹ * (⟪ComplexW12.value u, ComplexW12.value v⟫_ℂ +
          (t : ℂ) ^ 2 * energyFormComplexW12L hA.memLp_top_toEuclideanCLM u v) := by
    rw [ContinuousLinearMap.scalarShiftedForm_apply, inner_smul_left, map_inv₀, map_pow,
      Complex.conj_ofReal, mul_add, inv_mul_cancel_left₀ ht', add_comm]
  have hh (v : ComplexW12 μ Ω) :
      ⟪((t : ℂ) ^ 2)⁻¹ • h, j v⟫_ℂ = ((t : ℂ) ^ 2)⁻¹ * ⟪h, j v⟫_ℂ := by
    rw [inner_smul_left, map_inv₀, map_pow, Complex.conj_ofReal]
  rw [← map_smul]
  refine ⟨?_, fun hu => InnerProductSpace.eq_formSolutionMap _ _ j fun v => by rw [hB, hh, hu v]⟩
  rintro rfl v
  refine mul_left_cancel₀ (inv_ne_zero ht') ?_
  rw [← hB, ← hh, InnerProductSpace.apply_formSolutionMap]

/-- The **resolvent** `(1 + t² L)⁻¹` of `L = -div A∇`, for `A` uniformly elliptic on `Ω` and
`t ≠ 0`, as a bounded operator from `L²(Ω; ℂ)` to `W^{1,2}(Ω; ℂ)`: it sends `f` to the unique `u`
with `⟪u, v⟫ + t² J(u, v) = ⟪f, v⟫` for all `v ∈ W^{1,2}(Ω; ℂ)`. -/
def neumannResolventComplex (hA : IsUniformlyEllipticComplex (μ.restrict Ω) A lam Lam)
    (ht : t ≠ 0) : Lp ℂ 2 (μ.restrict Ω) →L[ℂ] ComplexW12 μ Ω :=
  ((t : ℂ) ^ 2)⁻¹ •
    InnerProductSpace.formSolutionMap _ (hA.isUnit_shiftedForm ht) ComplexW12.value

/-- The operator **`θ_t = -(1 + t² L)⁻¹ t div A`** of the Kato square root problem for
`L = -div A∇`, for `A` uniformly elliptic on `Ω` and `t ≠ 0`, as a bounded operator from
`L²(Ω; ℂ^ι)` to `W^{1,2}(Ω; ℂ)`: it sends `G` to the unique `u` with
`⟪u, v⟫ + t² J(u, v) = t ⟪A G, ∇v⟫` for all `v ∈ W^{1,2}(Ω; ℂ)`. -/
def neumannThetaComplex (hA : IsUniformlyEllipticComplex (μ.restrict Ω) A lam Lam)
    (ht : t ≠ 0) : Lp (EuclideanSpace ℂ ι) 2 (μ.restrict Ω) →L[ℂ] ComplexW12 μ Ω :=
  ((t : ℂ) ^ 2)⁻¹ •
    InnerProductSpace.formSolutionMap _ (hA.isUnit_shiftedForm ht)
      ((t : ℂ) • ComplexW12.gradient) ∘L
        Lp.operatorMultiplication 2 (hA.memLp_top_toEuclideanCLM.toLp _)

/-- **Weak equation of the resolvent.** For `A` uniformly elliptic on `Ω` and `t ≠ 0`,
`u = (1 + t² L)⁻¹ f` exactly when `⟪u, v⟫ + t² J(u, v) = ⟪f, v⟫` for all `v ∈ W^{1,2}(Ω; ℂ)`. -/
theorem eq_neumannResolventComplex_iff
    (hA : IsUniformlyEllipticComplex (μ.restrict Ω) A lam Lam) (ht : t ≠ 0)
    {f : Lp ℂ 2 (μ.restrict Ω)} {u : ComplexW12 μ Ω} :
    u = hA.neumannResolventComplex ht f ↔
      ∀ v : ComplexW12 μ Ω, ⟪ComplexW12.value u, ComplexW12.value v⟫_ℂ +
        (t : ℂ) ^ 2 * energyFormComplexW12L hA.memLp_top_toEuclideanCLM u v =
          ⟪f, ComplexW12.value v⟫_ℂ :=
  hA.eq_smul_formSolutionMap_iff ht _

/-- **Weak equation of `θ_t`.** For `A` uniformly elliptic on `Ω` and `t ≠ 0`, `u = θ_t G` exactly
when `⟪u, v⟫ + t² J(u, v) = t ⟪A G, ∇v⟫` for all `v ∈ W^{1,2}(Ω; ℂ)`. -/
theorem eq_neumannThetaComplex_iff
    (hA : IsUniformlyEllipticComplex (μ.restrict Ω) A lam Lam) (ht : t ≠ 0)
    {G : Lp (EuclideanSpace ℂ ι) 2 (μ.restrict Ω)} {u : ComplexW12 μ Ω} :
    u = hA.neumannThetaComplex ht G ↔
      ∀ v : ComplexW12 μ Ω, ⟪ComplexW12.value u, ComplexW12.value v⟫_ℂ +
        (t : ℂ) ^ 2 * energyFormComplexW12L hA.memLp_top_toEuclideanCLM u v =
          t * ⟪Lp.operatorMultiplication 2 (hA.memLp_top_toEuclideanCLM.toLp _) G,
            ComplexW12.gradient v⟫_ℂ := by
  refine (hA.eq_smul_formSolutionMap_iff ht ((t : ℂ) • ComplexW12.gradient)).trans ?_
  simp only [smul_apply, inner_smul_right, ContinuousLinearMap.coe_coe]

/-- For `A` uniformly elliptic on `Ω` and `t ≠ 0`, the function `u = (1 + t² L)⁻¹ f` satisfies
`⟪u, v⟫ + t² J(u, v) = ⟪f, v⟫` for every `v ∈ W^{1,2}(Ω; ℂ)`. -/
theorem inner_value_neumannResolventComplex_add
    (hA : IsUniformlyEllipticComplex (μ.restrict Ω) A lam Lam) (ht : t ≠ 0)
    (f : Lp ℂ 2 (μ.restrict Ω)) (v : ComplexW12 μ Ω) :
    ⟪ComplexW12.value (hA.neumannResolventComplex ht f), ComplexW12.value v⟫_ℂ +
      (t : ℂ) ^ 2 * energyFormComplexW12L hA.memLp_top_toEuclideanCLM
        (hA.neumannResolventComplex ht f) v = ⟪f, ComplexW12.value v⟫_ℂ :=
  (hA.eq_neumannResolventComplex_iff ht).1 rfl v

/-- For `A` uniformly elliptic on `Ω` and `t ≠ 0`, the function `u = θ_t G` satisfies
`⟪u, v⟫ + t² J(u, v) = t ⟪A G, ∇v⟫` for every `v ∈ W^{1,2}(Ω; ℂ)`. -/
theorem inner_value_neumannThetaComplex_add
    (hA : IsUniformlyEllipticComplex (μ.restrict Ω) A lam Lam) (ht : t ≠ 0)
    (G : Lp (EuclideanSpace ℂ ι) 2 (μ.restrict Ω)) (v : ComplexW12 μ Ω) :
    ⟪ComplexW12.value (hA.neumannThetaComplex ht G), ComplexW12.value v⟫_ℂ +
      (t : ℂ) ^ 2 * energyFormComplexW12L hA.memLp_top_toEuclideanCLM
        (hA.neumannThetaComplex ht G) v =
          t * ⟪Lp.operatorMultiplication 2 (hA.memLp_top_toEuclideanCLM.toLp _) G,
            ComplexW12.gradient v⟫_ℂ :=
  (hA.eq_neumannThetaComplex_iff ht).1 rfl v

/-! ### The resolvent as an inverse -/

/-- For `A` uniformly elliptic on `Ω` and `t ≠ 0`, the number `-t⁻²` lies in the resolvent set of
`L = -div A∇`, and `(-t⁻² - L)⁻¹ = -t² (1 + t² L)⁻¹`. -/
theorem isResolventAt_neumannOperatorComplex
    (hA : IsUniformlyEllipticComplex (μ.restrict Ω) A lam Lam) (ht : t ≠ 0) :
    (neumannOperatorComplex (Ω := Ω) hA.memLp_top_toEuclideanCLM).IsResolventAt
      (-((t : ℂ) ^ 2)⁻¹)
      (-(t : ℂ) ^ 2 • (ComplexW12.value ∘L hA.neumannResolventComplex ht)) := by
  have ht' : (t : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.2 ht)
  have h : -(t : ℂ) ^ 2 • (ComplexW12.value ∘L hA.neumannResolventComplex ht) =
      -InnerProductSpace.formSolutionOperator _ (hA.isUnit_shiftedForm ht) ComplexW12.value := by
    ext1 f
    rw [neumannResolventComplex, smul_apply, ContinuousLinearMap.comp_apply, smul_apply, map_smul,
      neg_smul, smul_inv_smul₀ ht', _root_.neg_apply, InnerProductSpace.formSolutionOperator_apply]
  rw [h, neumannOperatorComplex_eq_closedFormOperator]
  exact ContinuousLinearMap.isResolventAt_closedFormOperator_neg _ _ _ _ _

/-- **The resolvent inverts `1 + t² L`.** For `A` uniformly elliptic on `Ω` and `t ≠ 0`, the
function `(1 + t² L)⁻¹ f` in `L²(Ω; ℂ)` is the only `x` in the domain of `L = -div A∇` with
`x + t² L x = f`. -/
theorem value_neumannResolventComplex_eq_iff
    (hA : IsUniformlyEllipticComplex (μ.restrict Ω) A lam Lam) (ht : t ≠ 0)
    {f x : Lp ℂ 2 (μ.restrict Ω)} :
    ComplexW12.value (hA.neumannResolventComplex ht f) = x ↔
      ∃ hx : x ∈ (neumannOperatorComplex (Ω := Ω) hA.memLp_top_toEuclideanCLM).domain,
        x + (t : ℂ) ^ 2 • neumannOperatorComplex (Ω := Ω) hA.memLp_top_toEuclideanCLM ⟨x, hx⟩ =
          f := by
  have ht' : (t : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.2 ht)
  have h := hA.isResolventAt_neumannOperatorComplex ht
  have hf (g : Lp ℂ 2 (μ.restrict Ω)) : ComplexW12.value (hA.neumannResolventComplex ht g) =
      (-(t : ℂ) ^ 2 • (ComplexW12.value ∘L hA.neumannResolventComplex ht))
        (-((t : ℂ) ^ 2)⁻¹ • g) := by
    rw [map_smul, smul_apply, ContinuousLinearMap.comp_apply, smul_smul, neg_mul_neg,
      inv_mul_cancel₀ ht', one_smul]
  have hsub (a b : Lp ℂ 2 (μ.restrict Ω)) :
      a + (t : ℂ) ^ 2 • (-((t : ℂ) ^ 2)⁻¹ • a - -((t : ℂ) ^ 2)⁻¹ • b) = b := by
    rw [← smul_sub, neg_smul, smul_neg, smul_inv_smul₀ ht', neg_sub, add_sub_cancel]
  rw [hf]
  constructor
  · rintro rfl
    exact ⟨h.mem_domain _, by rw [h.apply_eq_smul_sub, hsub]⟩
  · rintro ⟨hx, rfl⟩
    rw [smul_add, neg_smul _ ((t : ℂ) ^ 2 • _), inv_smul_smul₀ ht', ← sub_eq_add_neg]
    exact h.apply_smul_sub ⟨x, hx⟩

/-! ### The reduction identity -/

/-- **Reduction to `θ_t`.** For `A` uniformly elliptic on `Ω`, `t ≠ 0` and `u ∈ W^{1,2}(Ω; ℂ)`,
`θ_t ∇u = t⁻¹ (u - (1 + t² L)⁻¹ u)` in `W^{1,2}(Ω; ℂ)`. -/
theorem neumannThetaComplex_gradient (hA : IsUniformlyEllipticComplex (μ.restrict Ω) A lam Lam)
    (ht : t ≠ 0) (u : ComplexW12 μ Ω) :
    hA.neumannThetaComplex ht (ComplexW12.gradient u) =
      (t : ℂ)⁻¹ • (u - hA.neumannResolventComplex ht (ComplexW12.value u)) := by
  refine ((hA.eq_neumannThetaComplex_iff ht).2 fun v => ?_).symm
  have h := hA.inner_value_neumannResolventComplex_add ht (ComplexW12.value u) v
  have ht' : (t : ℂ) ^ 2 * (t : ℂ)⁻¹ = t := by
    rw [sq, mul_inv_cancel_right₀ (Complex.ofReal_ne_zero.2 ht)]
  rw [← energyFormComplexW12L_apply_eq_inner]
  simp only [map_smulₛₗ, map_sub, inner_smul_left, inner_sub_left, smul_apply, sub_apply,
    smul_eq_mul, map_inv₀, Complex.conj_ofReal, RingHom.id_apply]
  linear_combination (-(t : ℂ)⁻¹) * h +
    energyFormComplexW12L hA.memLp_top_toEuclideanCLM u v * ht'

/-- **Reduction to `θ_t` on the domain of `L`.** Let `A` be uniformly elliptic on `Ω`, `t ≠ 0` and
`L = -div A∇`. If `x` in the domain of `L` is the value of `u ∈ W^{1,2}(Ω; ℂ)`, then
`θ_t ∇u = t (1 + t² L)⁻¹ L x` in `W^{1,2}(Ω; ℂ)`. -/
theorem neumannThetaComplex_gradient_eq_smul_neumannResolventComplex
    (hA : IsUniformlyEllipticComplex (μ.restrict Ω) A lam Lam) (ht : t ≠ 0)
    {x : (neumannOperatorComplex (Ω := Ω) hA.memLp_top_toEuclideanCLM).domain}
    {u : ComplexW12 μ Ω} (hx : ComplexW12.value u = x) :
    hA.neumannThetaComplex ht (ComplexW12.gradient u) =
      (t : ℂ) • hA.neumannResolventComplex ht
        (neumannOperatorComplex hA.memLp_top_toEuclideanCLM x) := by
  refine ((hA.eq_neumannThetaComplex_iff ht).2 fun v => ?_).symm
  rw [← energyFormComplexW12L_apply_eq_inner, ← inner_neumannOperatorComplex _ hx v,
    ← hA.inner_value_neumannResolventComplex_add ht (neumannOperatorComplex _ x) v]
  simp only [map_smulₛₗ, inner_smul_left, smul_apply, smul_eq_mul, Complex.conj_ofReal,
    RingHom.id_apply]
  ring

/-! ### Bounds uniform in `t` -/

/-- The real part of `⟪u, u⟫ + t² J(u, u)` is at least `‖u‖² + λ t² ‖∇u‖²`. -/
private theorem norm_sq_add_le_re (hA : IsUniformlyEllipticComplex (μ.restrict Ω) A lam Lam)
    (t : ℝ) (u : ComplexW12 μ Ω) :
    ‖ComplexW12.value u‖ ^ 2 + lam * t ^ 2 * ‖ComplexW12.gradient u‖ ^ 2 ≤
      (⟪ComplexW12.value u, ComplexW12.value u⟫_ℂ +
        (t : ℂ) ^ 2 * energyFormComplexW12L hA.memLp_top_toEuclideanCLM u u).re := by
  have hself : (⟪ComplexW12.value u, ComplexW12.value u⟫_ℂ).re = ‖ComplexW12.value u‖ ^ 2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) _
  have hgrad := mul_le_mul_of_nonneg_left (mul_norm_gradient_sq_le_re_energyFormComplexW12L_self
    hA.memLp_top_toEuclideanCLM hA.accretive u) (sq_nonneg t)
  rw [Complex.add_re, ← Complex.ofReal_pow, Complex.re_ofReal_mul, hself]
  linarith

/-- **Energy estimate for the resolvent.** For `A` uniformly elliptic on `Ω`, with lower constant
`λ`, and `t ≠ 0`, the function `u = (1 + t² L)⁻¹ f` satisfies `‖u‖² + 2 λ t² ‖∇u‖² ≤ ‖f‖²`, with
norms of `L²`. -/
theorem norm_sq_neumannResolventComplex_add_le
    (hA : IsUniformlyEllipticComplex (μ.restrict Ω) A lam Lam) (ht : t ≠ 0)
    (f : Lp ℂ 2 (μ.restrict Ω)) :
    ‖ComplexW12.value (hA.neumannResolventComplex ht f)‖ ^ 2 +
      2 * lam * t ^ 2 * ‖ComplexW12.gradient (hA.neumannResolventComplex ht f)‖ ^ 2 ≤
        ‖f‖ ^ 2 := by
  have h := hA.norm_sq_add_le_re t (hA.neumannResolventComplex ht f)
  rw [hA.inner_value_neumannResolventComplex_add ht] at h
  have hf := h.trans (re_inner_le_norm (𝕜 := ℂ) _ _)
  linarith [two_mul_le_add_sq ‖f‖ ‖ComplexW12.value (hA.neumannResolventComplex ht f)‖]

/-- For `A` uniformly elliptic on `Ω` and `t ≠ 0`, the resolvent `(1 + t² L)⁻¹` is a contraction of
`L²(Ω; ℂ)`. -/
theorem norm_value_comp_neumannResolventComplex_le
    (hA : IsUniformlyEllipticComplex (μ.restrict Ω) A lam Lam) (ht : t ≠ 0) :
    ‖ComplexW12.value ∘L hA.neumannResolventComplex ht‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_
  rw [one_mul, ContinuousLinearMap.comp_apply]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
    (le_trans (le_add_of_nonneg_right ?_) (hA.norm_sq_neumannResolventComplex_add_le ht f))
  have := hA.pos
  positivity

/-- The energy inequality of `u = θ_t G`: `‖u‖² + λ t² ‖∇u‖² ≤ Λ ‖G‖ |t| ‖∇u‖`. -/
private theorem norm_sq_neumannThetaComplex_add_le_mul
    (hA : IsUniformlyEllipticComplex (μ.restrict Ω) A lam Lam) (ht : t ≠ 0)
    (G : Lp (EuclideanSpace ℂ ι) 2 (μ.restrict Ω)) :
    ‖ComplexW12.value (hA.neumannThetaComplex ht G)‖ ^ 2 +
      lam * (|t| * ‖ComplexW12.gradient (hA.neumannThetaComplex ht G)‖) ^ 2 ≤
        Lam * ‖G‖ * (|t| * ‖ComplexW12.gradient (hA.neumannThetaComplex ht G)‖) := by
  have h := hA.norm_sq_add_le_re t (hA.neumannThetaComplex ht G)
  rw [hA.inner_value_neumannThetaComplex_add ht] at h
  have hsq : lam * (|t| * ‖ComplexW12.gradient (hA.neumannThetaComplex ht G)‖) ^ 2 =
      lam * t ^ 2 * ‖ComplexW12.gradient (hA.neumannThetaComplex ht G)‖ ^ 2 := by
    rw [mul_pow, sq_abs, mul_assoc]
  rw [hsq]
  refine h.trans ((Complex.re_le_norm _).trans ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_left_comm]
  gcongr
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (hA.norm_operatorMultiplication_apply_le G) (norm_nonneg _))

/-- **Energy estimate for `θ_t`.** For `A` uniformly elliptic on `Ω`, with constants `λ ≤ Λ`, and
`t ≠ 0`, the function `u = θ_t G` satisfies `2 λ ‖u‖² + λ² t² ‖∇u‖² ≤ Λ² ‖G‖²`, with norms of
`L²`. -/
theorem norm_sq_neumannThetaComplex_add_le
    (hA : IsUniformlyEllipticComplex (μ.restrict Ω) A lam Lam) (ht : t ≠ 0)
    (G : Lp (EuclideanSpace ℂ ι) 2 (μ.restrict Ω)) :
    2 * lam * ‖ComplexW12.value (hA.neumannThetaComplex ht G)‖ ^ 2 +
      lam ^ 2 * t ^ 2 * ‖ComplexW12.gradient (hA.neumannThetaComplex ht G)‖ ^ 2 ≤
        Lam ^ 2 * ‖G‖ ^ 2 := by
  have h := mul_le_mul_of_nonneg_left (hA.norm_sq_neumannThetaComplex_add_le_mul ht G) hA.pos.le
  have hsq := two_mul_le_add_sq (Lam * ‖G‖)
    (lam * (|t| * ‖ComplexW12.gradient (hA.neumannThetaComplex ht G)‖))
  rw [← sq_abs t]
  linarith

/-- For `A` uniformly elliptic on `Ω`, with constants `λ ≤ Λ`, and `t ≠ 0`, the operator `θ_t` from
`L²(Ω; ℂ^ι)` to `L²(Ω; ℂ)` has norm at most `Λ / (2 √λ)`. -/
theorem norm_value_comp_neumannThetaComplex_le
    (hA : IsUniformlyEllipticComplex (μ.restrict Ω) A lam Lam) (ht : t ≠ 0) :
    ‖ComplexW12.value ∘L hA.neumannThetaComplex ht‖ ≤ Lam / (2 * Real.sqrt lam) := by
  have hlam := hA.pos
  have hLam := hA.upper_pos
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun G => ?_
  rw [ContinuousLinearMap.comp_apply, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  refine (sq_le_sq₀ (by positivity) (by positivity)).1 ?_
  rw [mul_pow, mul_pow (2 : ℝ), Real.sq_sqrt hlam.le]
  have h := mul_le_mul_of_nonneg_left (hA.norm_sq_neumannThetaComplex_add_le_mul ht G) hlam.le
  linarith [two_mul_le_add_sq (Lam * ‖G‖)
    (2 * (lam * (|t| * ‖ComplexW12.gradient (hA.neumannThetaComplex ht G)‖)))]

/-! ### Off-diagonal estimates -/

/-- **Off-diagonal estimate for the resolvent.** Let `A` be uniformly elliptic on `Ω`, with
constants `λ ≤ Λ`, let `c = √λ / (4 Λ)` and `t > 0`. If `f` vanishes almost everywhere off `F`, and
the points of `E` have distance at least `d` from those of `F`, then `u = (1 + t² L)⁻¹ f` satisfies
`∫_{E ∩ Ω} (‖u‖² + λ t² ‖∇u‖²) ≤ 4 exp (-(2 c d / t)) ‖f‖²`. -/
theorem setIntegral_neumannResolventComplex_le_exp_neg_mul
    (hA : IsUniformlyEllipticComplex (μ.restrict Ω) A lam Lam) (ht : 0 < t)
    {f : Lp ℂ 2 (μ.restrict Ω)} {E F : Set (EuclideanSpace ℝ ι)} {d : ℝ}
    (hEF : ∀ x ∈ E, ∀ y ∈ F, d ≤ dist x y) (hf : ∀ᵐ x ∂μ.restrict Ω, x ∉ F → f x = 0) :
    ∫ x in E, (‖ComplexW12.value (hA.neumannResolventComplex ht.ne' f) x‖ ^ 2 +
        lam * t ^ 2 * ‖ComplexW12.gradient (hA.neumannResolventComplex ht.ne' f) x‖ ^ 2)
          ∂μ.restrict Ω ≤
      4 * Real.exp (-(2 * daviesGaffneyRate lam Lam * d / t)) * ‖f‖ ^ 2 := by
  refine (hA.setIntegral_norm_sq_add_le_exp_neg_mul ht.le (f := f) (G := 0) (fun v => ?_) hEF hf
    ((Lp.coeFn_zero _ _ _).mono fun x hx _ => hx)).trans_eq ?_
  · rw [inner_zero_left, mul_zero, sub_zero]
    exact hA.inner_value_neumannResolventComplex_add ht.ne' f v
  · rw [norm_zero]
    ring

/-- **Off-diagonal estimate for `θ_t`.** Let `A` be uniformly elliptic on `Ω`, with constants
`λ ≤ Λ`, let `c = √λ / (4 Λ)` and `t > 0`. If `G` vanishes almost everywhere off `F`, and the points
of `E` have distance at least `d` from those of `F`, then `u = θ_t G` satisfies
`∫_{E ∩ Ω} (‖u‖² + λ t² ‖∇u‖²) ≤ 3 (Λ² / λ) exp (-(2 c d / t)) ‖G‖²`. -/
theorem setIntegral_neumannThetaComplex_le_exp_neg_mul
    (hA : IsUniformlyEllipticComplex (μ.restrict Ω) A lam Lam) (ht : 0 < t)
    {G : Lp (EuclideanSpace ℂ ι) 2 (μ.restrict Ω)} {E F : Set (EuclideanSpace ℝ ι)} {d : ℝ}
    (hEF : ∀ x ∈ E, ∀ y ∈ F, d ≤ dist x y) (hG : ∀ᵐ x ∂μ.restrict Ω, x ∉ F → G x = 0) :
    ∫ x in E, (‖ComplexW12.value (hA.neumannThetaComplex ht.ne' G) x‖ ^ 2 +
        lam * t ^ 2 * ‖ComplexW12.gradient (hA.neumannThetaComplex ht.ne' G) x‖ ^ 2)
          ∂μ.restrict Ω ≤
      3 * Lam ^ 2 / lam * Real.exp (-(2 * daviesGaffneyRate lam Lam * d / t)) * ‖G‖ ^ 2 := by
  set T := Lp.operatorMultiplication 2 (hA.memLp_top_toEuclideanCLM.toLp _)
  have hTG : ∀ᵐ x ∂μ.restrict Ω, x ∉ F → (-T G) x = 0 := by
    have hae : T G =ᵐ[μ.restrict Ω] fun x =>
        hA.memLp_top_toEuclideanCLM.toLp _ x (G x) := Lp.operatorMultiplication_ae _ G
    filter_upwards [Lp.coeFn_neg (T G), hae, hG] with x hneg hx hGx hxF
    rw [hneg, Pi.neg_apply, hx, hGx hxF, map_zero, neg_zero]
  refine (hA.setIntegral_norm_sq_add_le_exp_neg_mul ht.le (f := 0) (G := -T G) (fun v => ?_) hEF
    ((Lp.coeFn_zero _ _ _).mono fun x hx _ => hx) hTG).trans ?_
  · rw [inner_zero_left, zero_sub, inner_neg_left, mul_neg, neg_neg]
    exact hA.inner_value_neumannThetaComplex_add ht.ne' G v
  · have hlam := hA.pos
    calc _ = Real.exp (-(2 * daviesGaffneyRate lam Lam * d / t)) * (3 / lam * ‖T G‖ ^ 2) := by
          rw [norm_zero, norm_neg]
          ring
      _ ≤ Real.exp (-(2 * daviesGaffneyRate lam Lam * d / t)) *
          (3 / lam * (Lam * ‖G‖) ^ 2) := by
          gcongr
          exact hA.norm_operatorMultiplication_apply_le G
      _ = _ := by ring

end TauCeti.PDE.IsUniformlyEllipticComplex
