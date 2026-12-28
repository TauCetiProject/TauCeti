/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import TauCeti.MeasureTheory.Function.Lp.Operator.LpMultiplication
import TauCeti.Analysis.InnerProductSpace.LinearMap
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.EuclideanLin.Measurable
import TauCeti.MeasureTheory.Function.L2Space.Integral

/-!
# Uniform ellipticity for complex coefficient fields

`TauCeti.PDE.IsUniformlyEllipticComplex μ A λ Λ` is the ellipticity hypothesis on the complex
coefficients `A` of a divergence-form operator `-div A∇`, as in Kato's square root problem
(P. Auscher, S. Hofmann, M. Lacey, A. McIntosh, Ph. Tchamitchian, Ann. of Math. (2) 156 (2002),
633–654). For real coefficients see `TauCeti.PDE.UniformlyEllipticOn` (at every point of a set)
and `TauCeti.PDE.IsUniformlyEllipticAE` (almost everywhere).

## Main declarations

* `TauCeti.PDE.IsUniformlyEllipticComplex`: the predicate. It survives lowering `λ` and raising `Λ`
  (`mono_constants`), passing to an absolutely continuous measure such as a restriction (`mono_ac`),
  and changing the field on a null set (`congr_ae`).
* `TauCeti.PDE.IsUniformlyEllipticComplex.ae_div_mul_norm_inner_le_re`: for almost every `x`, the
  numerical range of `A(x)` lies in the sector of half-angle `arccos (λ / Λ) < π / 2`.
* `TauCeti.PDE.IsUniformlyEllipticComplex.ae_norm_toEuclideanCLM_le`: `‖A(x)‖ ≤ Λ` a.e.
* `TauCeti.PDE.IsUniformlyEllipticComplex.norm_toLp_toEuclideanCLM_le`: the norm of `A` in `L^∞(μ)`
  is at most `Λ`.
* `TauCeti.PDE.IsUniformlyEllipticComplex.norm_operatorMultiplication_apply_le`: multiplication by
  `A` multiplies the norm of `L^p(μ; ℂ^ι)`, `1 ≤ p ≤ ∞`, by at most the factor `Λ`.
* `TauCeti.PDE.mul_norm_sq_le_re_inner_operatorMultiplication_of_ae`: if `A` is essentially bounded
  and `c ‖ξ‖² ≤ Re ⟪A(x) ξ, ξ⟫` for almost every `x` and all `ξ`, then `c ‖F‖² ≤ Re ⟪A F, F⟫` on
  `L²(μ; ℂ^ι)`.
* `TauCeti.PDE.IsUniformlyEllipticComplex.mul_norm_sq_le_re_inner_operatorMultiplication`:
  multiplication by `A` is coercive on `L²(μ; ℂ^ι)`, that is `λ ‖F‖² ≤ Re ⟪A F, F⟫`. Here `A` acts
  as `MeasureTheory.Lp.operatorMultiplication`, which takes an essentially bounded field
  (`TauCeti.PDE.IsUniformlyEllipticComplex.memLp_top_toEuclideanCLM`).
* `TauCeti.PDE.isUniformlyEllipticComplex_conjTranspose_iff`: `A` may be replaced by `Aᴴ`.
* `TauCeti.PDE.isUniformlyEllipticComplex_const_one_one`: the identity field is uniformly elliptic.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal InnerProductSpace

namespace TauCeti.PDE

variable {X ι : Type*} [MeasurableSpace X] [Fintype ι] [DecidableEq ι]
  {μ ν : Measure X} {A B : X → Matrix ι ι ℂ} {lam Lam lam' Lam' : ℝ}

/-- Uniform ellipticity, with constants `0 < λ ≤ Λ`, of a complex matrix field `A` on a measure
space: `A` is a.e. strongly measurable, and `λ ‖ξ‖² ≤ Re ⟪A(x) ξ, ξ⟫` and
`‖⟪A(x) ξ, ζ⟫‖ ≤ Λ ‖ξ‖ ‖ζ‖` for almost every `x` and all `ξ, ζ ∈ ℂ^ι`. No symmetry is assumed.
Here `⟪A(x) ξ, ζ⟫` is the conjugate of `A(x) ξ · conj ζ`, with the same real part and modulus. -/
structure IsUniformlyEllipticComplex (μ : Measure X) (A : X → Matrix ι ι ℂ) (lam Lam : ℝ) :
    Prop where
  /-- The coefficient field is a.e. strongly measurable. -/
  aestronglyMeasurable : AEStronglyMeasurable A μ
  /-- The lower ellipticity constant is positive. -/
  pos : 0 < lam
  /-- The constants are ordered. This is automatic if `ι` is nonempty and `μ ≠ 0`. -/
  le : lam ≤ Lam
  /-- The lower bound `λ ‖ξ‖² ≤ Re ⟪A(x) ξ, ξ⟫`, for almost every `x` and all `ξ`. -/
  accretive : ∀ᵐ x ∂μ, ∀ ξ : EuclideanSpace ℂ ι,
    lam * ‖ξ‖ ^ 2 ≤ (⟪toEuclideanCLM (𝕜 := ℂ) (A x) ξ, ξ⟫_ℂ).re
  /-- The upper bound `‖⟪A(x) ξ, ζ⟫‖ ≤ Λ ‖ξ‖ ‖ζ‖`, for almost every `x` and all `ξ`, `ζ`. -/
  bounded : ∀ᵐ x ∂μ, ∀ ξ ζ : EuclideanSpace ℂ ι,
    ‖⟪toEuclideanCLM (𝕜 := ℂ) (A x) ξ, ζ⟫_ℂ‖ ≤ Lam * ‖ξ‖ * ‖ζ‖

attribute [grind →] IsUniformlyEllipticComplex.pos IsUniformlyEllipticComplex.le

/-- If the field `A` is essentially bounded and `c ‖ξ‖² ≤ Re ⟪A(x) ξ, ξ⟫` for almost every `x` and
all `ξ`, then multiplication by `A` on `L²(μ; ℂ^ι)` satisfies `c ‖F‖² ≤ Re ⟪A F, F⟫` for every `F`.
The real number `c` may have any sign. -/
theorem mul_norm_sq_le_re_inner_operatorMultiplication_of_ae
    (hA : MemLp (fun x => toEuclideanCLM (𝕜 := ℂ) (A x)) ∞ μ) {c : ℝ}
    (hc : ∀ᵐ x ∂μ, ∀ ξ : EuclideanSpace ℂ ι,
      c * ‖ξ‖ ^ 2 ≤ (⟪toEuclideanCLM (𝕜 := ℂ) (A x) ξ, ξ⟫_ℂ).re)
    (F : Lp (EuclideanSpace ℂ ι) 2 μ) :
    c * ‖F‖ ^ 2 ≤ (⟪Lp.operatorMultiplication 2 (hA.toLp _) F, F⟫_ℂ).re := by
  rw [← RCLike.re_eq_complex_re]
  refine L2.mul_norm_sq_le_re_inner_of_ae ?_
  filter_upwards [hc, hA.coeFn_toLp, Lp.operatorMultiplication_ae (hA.toLp _) F] with x hx hT hF
  rw [hF, hT, RCLike.re_eq_complex_re]
  exact hx (F x)

namespace IsUniformlyEllipticComplex

/-- The upper ellipticity constant is positive. -/
@[grind →]
theorem upper_pos (hA : IsUniformlyEllipticComplex μ A lam Lam) : 0 < Lam :=
  hA.pos.trans_le hA.le

/-- The angle `arccos (λ / Λ)` of a uniformly elliptic field is less than `π / 2`. -/
theorem arccos_div_lt_pi_div_two (hA : IsUniformlyEllipticComplex μ A lam Lam) :
    Real.arccos (lam / Lam) < Real.pi / 2 :=
  Real.arccos_lt_pi_div_two.2 (div_pos hA.pos hA.upper_pos)

/-- The numerical range of a uniformly elliptic field lies almost everywhere in the sector of
half-angle `arccos (λ / Λ)`: `(λ / Λ) ‖⟪A(x) ξ, ξ⟫‖ ≤ Re ⟪A(x) ξ, ξ⟫` for all `ξ`. -/
theorem ae_div_mul_norm_inner_le_re (hA : IsUniformlyEllipticComplex μ A lam Lam) :
    ∀ᵐ x ∂μ, ∀ ξ : EuclideanSpace ℂ ι, lam / Lam * ‖⟪toEuclideanCLM (𝕜 := ℂ) (A x) ξ, ξ⟫_ℂ‖ ≤
      (⟪toEuclideanCLM (𝕜 := ℂ) (A x) ξ, ξ⟫_ℂ).re := by
  filter_upwards [hA.accretive, hA.bounded] with x hre hnorm ξ
  calc lam / Lam * ‖⟪toEuclideanCLM (𝕜 := ℂ) (A x) ξ, ξ⟫_ℂ‖
    _ ≤ lam / Lam * (Lam * ‖ξ‖ * ‖ξ‖) :=
      mul_le_mul_of_nonneg_left (hnorm ξ ξ) (div_nonneg hA.pos.le hA.upper_pos.le)
    _ = lam * ‖ξ‖ ^ 2 := by
      rw [mul_assoc Lam, ← mul_assoc (lam / Lam), div_mul_cancel₀ _ hA.upper_pos.ne', ← sq]
    _ ≤ (⟪toEuclideanCLM (𝕜 := ℂ) (A x) ξ, ξ⟫_ℂ).re := hre ξ

/-- The operators `A(x)` of a uniformly elliptic field have norm at most `Λ` almost everywhere. -/
theorem ae_norm_toEuclideanCLM_le (hA : IsUniformlyEllipticComplex μ A lam Lam) :
    ∀ᵐ x ∂μ, ‖toEuclideanCLM (𝕜 := ℂ) (A x)‖ ≤ Lam := by
  filter_upwards [hA.bounded] with x hx
  refine ContinuousLinearMap.opNorm_le_of_norm_inner_le hA.upper_pos.le fun ξ ζ => ?_
  rw [norm_inner_symm]
  exact hx ξ ζ

/-- The operators `A(x)` of a uniformly elliptic field form an essentially bounded field. -/
theorem memLp_top_toEuclideanCLM (hA : IsUniformlyEllipticComplex μ A lam Lam) :
    MemLp (fun x => toEuclideanCLM (𝕜 := ℂ) (A x)) ∞ μ :=
  memLp_top_of_bound (aestronglyMeasurable_toEuclideanCLM_iff.2 hA.aestronglyMeasurable) Lam
    hA.ae_norm_toEuclideanCLM_le

/-- The norm in `L^∞(μ)` of a uniformly elliptic field, for the operator norm of the matrices, is at
most the upper ellipticity constant `Λ`. -/
theorem norm_toLp_toEuclideanCLM_le (hA : IsUniformlyEllipticComplex μ A lam Lam) :
    ‖hA.memLp_top_toEuclideanCLM.toLp _‖ ≤ Lam := by
  refine Lp.norm_le_of_ae_bound_top hA.upper_pos.le ?_
  filter_upwards [hA.memLp_top_toEuclideanCLM.coeFn_toLp, hA.ae_norm_toEuclideanCLM_le]
    with x hT hx
  rw [hT]
  exact hx

/-- Multiplication by a uniformly elliptic field `A` on `L^p(μ; ℂ^ι)`, for `1 ≤ p ≤ ∞`, has norm at
most the upper ellipticity constant of `A`: `‖A F‖ ≤ Λ ‖F‖` for every `F`. -/
theorem norm_operatorMultiplication_apply_le (hA : IsUniformlyEllipticComplex μ A lam Lam)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (F : Lp (EuclideanSpace ℂ ι) p μ) :
    ‖Lp.operatorMultiplication p (hA.memLp_top_toEuclideanCLM.toLp _) F‖ ≤ Lam * ‖F‖ :=
  (Lp.norm_operatorMultiplication_apply_le _ _).trans
    (mul_le_mul_of_nonneg_right hA.norm_toLp_toEuclideanCLM_le (norm_nonneg _))

/-- Multiplication by a uniformly elliptic field `A` is coercive on `L²(μ; ℂ^ι)`, with the lower
ellipticity constant of `A`: `λ ‖F‖² ≤ Re ⟪A F, F⟫` for every `F`. -/
theorem mul_norm_sq_le_re_inner_operatorMultiplication
    (hA : IsUniformlyEllipticComplex μ A lam Lam) (F : Lp (EuclideanSpace ℂ ι) 2 μ) :
    lam * ‖F‖ ^ 2 ≤
      (⟪Lp.operatorMultiplication 2 (hA.memLp_top_toEuclideanCLM.toLp _) F, F⟫_ℂ).re :=
  mul_norm_sq_le_re_inner_operatorMultiplication_of_ae hA.memLp_top_toEuclideanCLM hA.accretive F

/-- Uniform ellipticity is preserved if `λ` is lowered, staying positive, and `Λ` is raised. -/
theorem mono_constants (hA : IsUniformlyEllipticComplex μ A lam Lam) (hlam' : 0 < lam')
    (hlam : lam' ≤ lam) (hLam : Lam ≤ Lam') : IsUniformlyEllipticComplex μ A lam' Lam' := by
  refine ⟨hA.aestronglyMeasurable, hlam', hlam.trans (hA.le.trans hLam), ?_, ?_⟩
  · filter_upwards [hA.accretive] with x hx ξ
    exact (mul_le_mul_of_nonneg_right hlam (sq_nonneg _)).trans (hx ξ)
  · filter_upwards [hA.bounded] with x hx ξ ζ using (hx ξ ζ).trans (by gcongr)

/-- Uniform ellipticity passes to every measure `ν ≪ μ`, for example to a restriction of `μ`. -/
theorem mono_ac (hA : IsUniformlyEllipticComplex μ A lam Lam) (h : ν ≪ μ) :
    IsUniformlyEllipticComplex ν A lam Lam :=
  ⟨hA.aestronglyMeasurable.mono_ac h, hA.pos, hA.le,
    hA.accretive.filter_mono h.ae_le, hA.bounded.filter_mono h.ae_le⟩

/-- Changing the coefficient field on a null set preserves uniform ellipticity. -/
theorem congr_ae (hA : IsUniformlyEllipticComplex μ A lam Lam) (h : A =ᵐ[μ] B) :
    IsUniformlyEllipticComplex μ B lam Lam := by
  refine ⟨hA.aestronglyMeasurable.congr h, hA.pos, hA.le, ?_, ?_⟩
  · filter_upwards [hA.accretive, h] with x hx hAB using by rwa [← hAB]
  · filter_upwards [hA.bounded, h] with x hx hAB using by rwa [← hAB]

/-- If `A` is uniformly elliptic, then so is `Aᴴ`, with the same constants. -/
theorem conjTranspose (hA : IsUniformlyEllipticComplex μ A lam Lam) :
    IsUniformlyEllipticComplex μ (fun x => (A x)ᴴ) lam Lam := by
  refine ⟨continuous_id.matrix_conjTranspose.comp_aestronglyMeasurable hA.aestronglyMeasurable,
    hA.pos, hA.le, ?_, ?_⟩
  · filter_upwards [hA.accretive] with x hx ξ
    rw [← adjoint_toEuclideanCLM, ContinuousLinearMap.adjoint_inner_left, ← inner_conj_symm,
      Complex.conj_re]
    exact hx ξ
  · filter_upwards [hA.bounded] with x hx ξ ζ
    rw [← adjoint_toEuclideanCLM, ContinuousLinearMap.adjoint_inner_left, norm_inner_symm]
    exact (hx ζ ξ).trans_eq (mul_right_comm _ _ _)

end IsUniformlyEllipticComplex

/-- The field `Aᴴ` is uniformly elliptic exactly when `A` is, with the same constants. -/
@[simp] theorem isUniformlyEllipticComplex_conjTranspose_iff :
    IsUniformlyEllipticComplex μ (fun x => (A x)ᴴ) lam Lam ↔
      IsUniformlyEllipticComplex μ A lam Lam :=
  ⟨fun h => by simpa only [conjTranspose_conjTranspose] using h.conjTranspose, (·.conjTranspose)⟩

/-- The identity field, the Laplacian's coefficients, is uniformly elliptic with `λ = Λ = 1`. -/
theorem isUniformlyEllipticComplex_const_one_one (μ : Measure X) :
    IsUniformlyEllipticComplex μ (fun _ => (1 : Matrix ι ι ℂ)) 1 1 := by
  refine ⟨aestronglyMeasurable_const, one_pos, le_rfl, .of_forall fun _ ξ => ?_,
    .of_forall fun _ ξ ζ => ?_⟩
  · simpa only [map_one, one_apply_eq_self, one_mul, RCLike.re_eq_complex_re] using
      (inner_self_eq_norm_sq (𝕜 := ℂ) ξ).symm.le
  · simpa only [map_one, one_apply_eq_self, one_mul] using norm_inner_le_norm (𝕜 := ℂ) ξ ζ

end TauCeti.PDE
