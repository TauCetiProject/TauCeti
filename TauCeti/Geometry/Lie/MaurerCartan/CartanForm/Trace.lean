/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.MaurerCartan.CartanForm
import TauCeti.Geometry.Lie.MaurerCartan.Equation
import TauCeti.Geometry.Lie.MaurerCartan.Representation
import TauCeti.Geometry.Lie.Tangent.Commutator
import TauCeti.Geometry.Manifold.DifferentialForm.Gauge.Transgression.Trace
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Algebra
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# The Cartan form of a trace

Let `ρ : G → 𝔸` be a smooth homomorphism from a Lie group to the multiplicative monoid of a normed
algebra, such as the inclusion of a matrix group in the matrices, and let `τ` be a trace on `𝔸`, a
continuous linear map with `τ(xy) = τ(yx)`. The differential `dρ₁` at the identity carries the right
Maurer–Cartan form `θ_R` to the `𝔸`-valued one-form `R = dρ ρ⁻¹`
(`TauCeti.mvfderiv_rightMaurerCartanForm_apply`), which is `dg g⁻¹` for a matrix group.

For the invariant polynomial `f(X, Y) = τ(dρ₁ X * dρ₁ Y)`
(`TauCeti.Lie.traceInvariantPolynomial`), the Cartan form is

`ω_f = ⅓ τ(R ∧ R ∧ R)`

(`TauCeti.Lie.cartanForm_traceInvariantPolynomial`). Its value on three tangent vectors is
`τ(R(u) (R(v) R(w) - R(w) R(v)))`
(`TauCeti.Lie.cartanForm_traceInvariantPolynomial_apply`), and the pullback of `ω_f` along a smooth
map `Φ : M → G` is given by the same formula with `R = d(ρ ∘ Φ) (ρ ∘ Φ)⁻¹`
(`TauCeti.Lie.mpullback_cartanForm_traceInvariantPolynomial_apply`).

## References

* S.-J. Oh, D. Tataru, *The hyperbolic Yang–Mills equation for connections in an arbitrary
  topological class*, Comm. Math. Phys. 365 (2019), arXiv:1709.08604 (the Cartan form `T_f(-θ_R)`).
-/

public section

noncomputable section

open Manifold
open scoped ContDiff

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

namespace Lie

variable [FiniteDimensional ℝ E] [CompleteSpace 𝔸]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  {β : E →L[ℝ] E →L[ℝ] E} (hβ : ∀ a b : GroupLieAlgebra I G, β a b = ⁅a, b⁆)
  {ρ : G →* 𝔸} (hρ : ContMDiff I 𝓘(ℝ, 𝔸) 2 ρ) (τ : 𝔸 →L[ℝ] W) (hτ : ∀ x y, τ (x * y) = τ (y * x))

include hβ hρ

/-- **The Cartan form of a trace** is `ω_f = ⅓ τ(R ∧ R ∧ R)`, for `f(X, Y) = τ(dρ₁ X * dρ₁ Y)` and
the `𝔸`-valued one-form `R = dρ₁ ∘ θ_R`, which is `dg g⁻¹` for a matrix group
(`TauCeti.mvfderiv_rightMaurerCartanForm_apply`). -/
theorem cartanForm_traceInvariantPolynomial :
    -- The Lie algebra is the model space `E` only by definition, so `dρ₁` is retyped.
    let L : E →L[ℝ] 𝔸 := mvfderiv I ρ 1
    cartanForm (k := 1) β (traceInvariantPolynomial (I := I) ρ τ hτ 2) =
      (3 : ℝ)⁻¹ • SmoothForm.mapCoeff (k := 3) τ
        (SmoothForm.wedgeWith (k := 2) (l := 1) (.mul ℝ 𝔸)
          (SmoothForm.wedgeWith (.mul ℝ 𝔸)
            (SmoothForm.mapCoeff L (rightMaurerCartanForm I G))
            (SmoothForm.mapCoeff L (rightMaurerCartanForm I G)))
          (SmoothForm.mapCoeff L (rightMaurerCartanForm I G))) := by
  have : LieGroup I (minSmoothness ℝ 3) G :=
    have : LieGroup I 3 G := .of_le (n := ∞) (by norm_cast)
    LieGroup.minSmoothness_of_isRCLikeNormedField
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  intro L
  -- `dρ₁` carries the Lie bracket to the commutator.
  have hL (x y : E) : L (β x y) = L x * L y - L y * L x :=
    (congrArg (mvfderiv I ρ 1) (hβ x y)).trans
      ((ρ.mvfderiv_lie (I := I) (by simpa using hρ) x y).trans (Ring.lie_def _ _))
  rw [cartanForm_def, gaugeTransgression_eq_mapCoeff_trace_of_gaugeCurvature_eq_zero
    L hL τ hτ (fun v ↦ ?_) (gaugeCurvature_neg_rightMaurerCartanForm hβ)]
  · simp only [map_neg, LinearMap.neg_apply, neg_neg, smul_neg, neg_smul]
  · rw [show v = ![v 0, v 1] from (FinVec.etaExpand_eq v).symm]
    exact traceInvariantPolynomial_two_apply ρ τ hτ (v 0) (v 1)

/-- **The Cartan form of a trace, evaluated**: `ω_f(u, v, w) = τ(R(u) (R(v) R(w) - R(w) R(v)))`, for
`f(X, Y) = τ(dρ₁ X * dρ₁ Y)` and `R(v) = dρ_g v * ρ(g⁻¹)`. -/
theorem cartanForm_traceInvariantPolynomial_apply (g : G) (u v w : TangentSpace I g) :
    (cartanForm (k := 1) β (traceInvariantPolynomial (I := I) ρ τ hτ 2)).val g ![u, v, w] =
      τ (mvfderiv I ρ g u * ρ g⁻¹ *
        (mvfderiv I ρ g v * ρ g⁻¹ * (mvfderiv I ρ g w * ρ g⁻¹) -
          mvfderiv I ρ g w * ρ g⁻¹ * (mvfderiv I ρ g v * ρ g⁻¹))) := by
  let L : E →L[ℝ] 𝔸 := mvfderiv I ρ 1
  have hR (z : TangentSpace I g) :
      (SmoothForm.mapCoeff L (rightMaurerCartanForm I G)).val g ![z] =
        mvfderiv I ρ g z * ρ g⁻¹ := by
    rw [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply]
    exact mvfderiv_rightMaurerCartanForm_apply (hρ.mdifferentiable two_ne_zero) g z
  rw [cartanForm_traceInvariantPolynomial hβ hρ τ hτ, Submodule.coe_smul, Pi.smul_apply,
    _root_.smul_apply]
  refine (congrArg _ (SmoothForm.mapCoeff_wedgeWith_wedgeWith_self_apply τ hτ _ g u v w)).trans ?_
  rw [hR, hR, hR, smul_smul, inv_mul_cancel₀ three_ne_zero, one_smul]

/-- **The pullback of the Cartan form of a trace**: along a smooth map `Φ : M → G` its value on
three tangent vectors is `τ(R(u) (R(v) R(w) - R(w) R(v)))`, for `R(v) = d(ρ ∘ Φ)_x v * ρ(Φ(x)⁻¹)`,
which is `dΦ Φ⁻¹` for a matrix group. -/
theorem mpullback_cartanForm_traceInvariantPolynomial_apply
    {E' H' M : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J 1 M]
    {Φ : M → G} (hΦ : ContMDiff J I ∞ Φ) (x : M) (u v w : TangentSpace J x) :
    (SmoothForm.mpullback Φ hΦ
        (cartanForm (k := 1) β (traceInvariantPolynomial (I := I) ρ τ hτ 2))).val x ![u, v, w] =
      τ (mvfderiv J (ρ ∘ Φ) x u * ρ (Φ x)⁻¹ *
        (mvfderiv J (ρ ∘ Φ) x v * ρ (Φ x)⁻¹ * (mvfderiv J (ρ ∘ Φ) x w * ρ (Φ x)⁻¹) -
          mvfderiv J (ρ ∘ Φ) x w * ρ (Φ x)⁻¹ * (mvfderiv J (ρ ∘ Φ) x v * ρ (Φ x)⁻¹))) := by
  have hd (z : TangentSpace J x) :
      mvfderiv I ρ (Φ x) (mfderiv J I Φ x z) = mvfderiv J (ρ ∘ Φ) x z :=
    (mvfderiv_comp_apply x (hρ.mdifferentiable two_ne_zero (Φ x))
      (hΦ.mdifferentiable (by simp) x) z).symm
  rw [SmoothForm.mpullback_apply, ← hd, ← hd, ← hd,
    ← cartanForm_traceInvariantPolynomial_apply hβ hρ τ hτ]
  congr 1
  ext i
  fin_cases i <;> rfl

end Lie

end TauCeti
