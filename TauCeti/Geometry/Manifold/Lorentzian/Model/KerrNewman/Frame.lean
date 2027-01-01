/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Lorentzian.Model.KerrNewman.BoyerLindquist
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Frame
import TauCeti.Geometry.Manifold.VectorBundle.FrameTrivialization
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Regularity
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Manifold.VectorField.Opens

/-!
# The Levi-Civita connection of the Kerr–Newman–(anti-)de Sitter metric in an orthogonal frame

The vector fields

`e₀ = Ξ((r² + a²) ∂_t + a ∂_φ)`, `e₁ = ∂_r`, `e₂ = ∂_θ`, `e₃ = Ξ(a sin² θ ∂_t + ∂_φ)`

are orthogonal for the Kerr–Newman–(anti-)de Sitter metric in Boyer–Lindquist coordinates, with

`g(e₀, e₀) = -ρ²Δ_r`, `g(e₁, e₁) = ρ²/Δ_r`, `g(e₂, e₂) = ρ²/Δ_θ`, `g(e₃, e₃) = ρ²Δ_θ sin² θ`.

Up to factors they are dual to the coframe `α`, `dr`, `dθ`, `β` of `KerrNewman.Coframe`, with
`α(e₀) = Ξρ²`, `dr(e₁) = 1`, `dθ(e₂) = 1` and `β(e₃) = -Ξρ²`; note the sign of the last one. They
need no square roots: the coefficients `Γᵢⱼˡ` of the Levi-Civita connection,
`∇_{eᵢ} eⱼ = ∑ₗ Γᵢⱼˡ eₗ`, are rational functions of `r`, `sin θ`, `cos θ`, `Δ_r`, `Δ_θ` and the
first derivatives of `Δ_r` and `Δ_θ`. The factor `Ξ` in `e₀` and `e₃` removes the
constant `Ξ` from the metric coefficients.

The results hold for every nondegenerate metric on an open subset of `ℝ⁴` with the values
`TauCeti.Manifold.knadsMetric`, in every regularity class; its nondegeneracy already says that `Ξ`,
`ρ²`, `Δ_r`, `Δ_θ` and `sin θ` do not vanish there. This includes
`TauCeti.Manifold.knadsLorentzianMetric`.

## Main definitions

* `TauCeti.Manifold.knadsFrame`, `TauCeti.Manifold.knadsFrameField`: the frame, at a point of `ℝ⁴`
  and as vector fields on an open subset.
* `TauCeti.Manifold.knadsFrameSq`: the functions `g(eᵢ, eᵢ)`.
* `TauCeti.Manifold.knadsConnectionCoeff`: the functions `Γᵢⱼˡ`.

## Main results

* `TauCeti.Manifold.knadsMetric_knadsFrame`: the frame is orthogonal.
* `TauCeti.Manifold.isLocalFrameOn_knadsFrameField`: the fields are a smooth frame.
* `TauCeti.Manifold.cov_knadsFrameField`: `∇_{eᵢ} eⱼ = ∑ₗ Γᵢⱼˡ eₗ`.
* `TauCeti.Manifold.contMDiffCovariantDerivative_of_forall_apply_eq_knadsMetric`: the Levi-Civita
  connections are smooth, so their curvature is defined.

## References

* P. Hintz, *Non-linear stability of the Kerr–Newman–de Sitter family of charged black holes*,
  Ann. PDE **4** (2018), §3.2.
* B. Carter, *Hamilton–Jacobi and Schrödinger separable solutions of Einstein's equations*,
  Comm. Math. Phys. **10** (1968), 280–310.
-/

public section

noncomputable section

open Bundle CovariantDerivative Manifold Real TopologicalSpace VectorField
open scoped ContDiff Manifold

namespace TauCeti.Manifold

open ContMDiffNondegenerateMetric

local notation "E₄" => EuclideanSpace ℝ (Fin 4)

/-! ### The frame at a point -/

/-- The **orthogonal frame** of the Kerr–Newman–(anti-)de Sitter metric at the point
`x = (t, r, θ, φ)`:
`e₀ = Ξ((r² + a²) ∂_t + a ∂_φ)`, `e₁ = ∂_r`, `e₂ = ∂_θ`, `e₃ = Ξ(a sin² θ ∂_t + ∂_φ)`. -/
def knadsFrame (a Λ : ℝ) (i : Fin 4) (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  ![knadsXi a Λ • knadsCarterVector a x, EuclideanSpace.single 1 1, EuclideanSpace.single 2 1,
    knadsXi a Λ • knadsCarterAngularVector a x] i

/-- The values `g(eᵢ, eᵢ)` of the Kerr–Newman–(anti-)de Sitter metric on the frame `knadsFrame`, as
functions of `r` and `θ`: `-ρ²Δ_r`, `ρ²/Δ_r`, `ρ²/Δ_θ` and `ρ²Δ_θ sin² θ`. -/
def knadsFrameSq (M a e Λ : ℝ) (i : Fin 4) (r θ : ℝ) : ℝ :=
  ![-(knadsRhoSq a r θ * knadsDeltaR M a e Λ r), knadsRhoSq a r θ / knadsDeltaR M a e Λ r,
    knadsRhoSq a r θ / knadsDeltaTheta a Λ θ,
    knadsRhoSq a r θ * knadsDeltaTheta a Λ θ * sin θ ^ 2] i

variable {M a e Λ : ℝ}

section Point

variable (a Λ) (x : EuclideanSpace ℝ (Fin 4))

@[simp] theorem knadsFrame_zero :
    knadsFrame a Λ 0 x = knadsXi a Λ • knadsCarterVector a x := (rfl)

@[simp] theorem knadsFrame_one : knadsFrame a Λ 1 x = EuclideanSpace.single 1 1 := (rfl)

@[simp] theorem knadsFrame_two : knadsFrame a Λ 2 x = EuclideanSpace.single 2 1 := (rfl)

@[simp] theorem knadsFrame_three :
    knadsFrame a Λ 3 x = knadsXi a Λ • knadsCarterAngularVector a x := (rfl)

/-- Only `e₁` has an `r`-component. -/
theorem knadsFrame_apply_one (i : Fin 4) : knadsFrame a Λ i x 1 = if i = 1 then 1 else 0 := by
  fin_cases i <;> simp

/-- Only `e₂` has a `θ`-component. -/
theorem knadsFrame_apply_two (i : Fin 4) : knadsFrame a Λ i x 2 = if i = 2 then 1 else 0 := by
  fin_cases i <;> simp

@[fun_prop]
theorem contDiff_knadsFrame {k : ℕ∞ω} (i : Fin 4) : ContDiff ℝ k (knadsFrame a Λ i) := by
  fin_cases i
  · simp only [Fin.zero_eta, funext (knadsFrame_zero a Λ)]
    exact contDiff_knadsCarterVector.const_smul _
  · simp only [Fin.mk_one, funext (knadsFrame_one a Λ)]
    exact contDiff_const
  · simp only [Fin.reduceFinMk, funext (knadsFrame_two a Λ)]
    exact contDiff_const
  · simp only [Fin.reduceFinMk, funext (knadsFrame_three a Λ)]
    exact contDiff_knadsCarterAngularVector.const_smul _

/-- The frame `knadsFrame` is linearly independent where `Ξ` and `ρ²` do not vanish. -/
theorem linearIndependent_knadsFrame (hΞ : knadsXi a Λ ≠ 0)
    (hρ : knadsRhoSq a (x 1) (x 2) ≠ 0) : LinearIndependent ℝ (knadsFrame a Λ · x) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  simp only [Fin.sum_univ_four, knadsFrame_zero, knadsFrame_one, knadsFrame_two,
    knadsFrame_three] at hc
  have h0 := congr(knadsAlpha a x $hc)
  have h1 := congr($hc 1)
  have h2 := congr($hc 2)
  have h3 := congr(knadsBeta a x $hc)
  simp only [map_add, map_smul, knadsAlpha_knadsCarterVector, knadsAlpha_knadsCarterAngularVector,
    knadsBeta_knadsCarterVector, knadsBeta_knadsCarterAngularVector] at h0 h3
  simp [hΞ, hρ] at h0 h1 h2 h3
  intro i
  fin_cases i <;> simpa

/-- The coefficients of a vector in the frame `knadsFrame`, where `Ξ` and `ρ²` do not vanish. -/
theorem eq_sum_smul_knadsFrame {x : EuclideanSpace ℝ (Fin 4)} (hΞ : knadsXi a Λ ≠ 0)
    (hρ : knadsRhoSq a (x 1) (x 2) ≠ 0) (v : EuclideanSpace ℝ (Fin 4)) :
    v = ∑ i, ![knadsAlpha a x v / (knadsXi a Λ * knadsRhoSq a (x 1) (x 2)), v 1, v 2,
      -knadsBeta a x v / (knadsXi a Λ * knadsRhoSq a (x 1) (x 2))] i • knadsFrame a Λ i x := by
  have hQ := sq_add_sq_eq_knadsRhoSq_add a (x 1) (x 2)
  ext m
  fin_cases m <;> simp [Fin.sum_univ_four, hQ] <;> field_simp <;> ring

end Point

variable (M a e Λ) in
theorem knadsFrameSq_def (i : Fin 4) (r θ : ℝ) : knadsFrameSq M a e Λ i r θ =
    ![-(knadsRhoSq a r θ * knadsDeltaR M a e Λ r), knadsRhoSq a r θ / knadsDeltaR M a e Λ r,
      knadsRhoSq a r θ / knadsDeltaTheta a Λ θ,
      knadsRhoSq a r θ * knadsDeltaTheta a Λ θ * sin θ ^ 2] i := (rfl)

variable (M a e Λ) in
@[simp] theorem knadsFrameSq_zero (r θ : ℝ) :
    knadsFrameSq M a e Λ 0 r θ = -(knadsRhoSq a r θ * knadsDeltaR M a e Λ r) := (rfl)

variable (M a e Λ) in
@[simp] theorem knadsFrameSq_one (r θ : ℝ) :
    knadsFrameSq M a e Λ 1 r θ = knadsRhoSq a r θ / knadsDeltaR M a e Λ r := (rfl)

variable (M a e Λ) in
@[simp] theorem knadsFrameSq_two (r θ : ℝ) :
    knadsFrameSq M a e Λ 2 r θ = knadsRhoSq a r θ / knadsDeltaTheta a Λ θ := (rfl)

variable (M a e Λ) in
@[simp] theorem knadsFrameSq_three (r θ : ℝ) :
    knadsFrameSq M a e Λ 3 r θ = knadsRhoSq a r θ * knadsDeltaTheta a Λ θ * sin θ ^ 2 := (rfl)

/-- **The frame is orthogonal**, and `g(eᵢ, eᵢ)` is `knadsFrameSq i`. Only `Ξ ≠ 0` is needed, since
a coefficient with a vanishing denominator is `0` on both sides. -/
theorem knadsMetric_knadsFrame (hΞ : knadsXi a Λ ≠ 0) (x : EuclideanSpace ℝ (Fin 4)) (i j : Fin 4) :
    knadsMetric M a e Λ x (knadsFrame a Λ i x) (knadsFrame a Λ j x) =
      if i = j then knadsFrameSq M a e Λ i (x 1) (x 2) else 0 := by
  have h1 : knadsAlpha a x (EuclideanSpace.single 1 1) = 0 := by simp
  have h2 : knadsAlpha a x (EuclideanSpace.single 2 1) = 0 := by simp
  have h3 : knadsBeta a x (EuclideanSpace.single 1 1) = 0 := by simp
  have h4 : knadsBeta a x (EuclideanSpace.single 2 1) = 0 := by simp
  by_cases hρ : knadsRhoSq a (x 1) (x 2) = 0 <;> fin_cases i <;> fin_cases j <;>
    simp [knadsMetric_apply, hρ, knadsFrameSq, -knadsAlpha_apply, -knadsBeta_apply, h1, h2, h3,
      h4] <;> field_simp

/-! ### The connection coefficients -/

/-- The **connection coefficients** `Γᵢⱼˡ` of the Kerr–Newman–(anti-)de Sitter metric in the frame
`knadsFrame`, as functions of `r` and `θ`: `∇_{eᵢ} eⱼ = ∑ₗ Γᵢⱼˡ eₗ`. The entries of the table are
indexed by `i`, `j` and `l`, in this order. -/
def knadsConnectionCoeff (M a e Λ : ℝ) (i j l : Fin 4) (r θ : ℝ) : ℝ :=
  letI X := knadsDeltaR M a e Λ r
  letI X' := deriv (knadsDeltaR M a e Λ) r
  letI Y := knadsDeltaTheta a Λ θ
  letI Y' := deriv (knadsDeltaTheta a Λ) θ
  letI S := sin θ
  letI C := cos θ
  letI u := r / knadsRhoSq a r θ
  letI w := sin θ * cos θ / knadsRhoSq a r θ
  ![![![0, X * X' / 2 - X ^ 2 * u, -(a ^ 2 * (X * Y * w)), 0],
      ![X' / (2 * X) - u, 0, 0, a * u],
      ![-(a ^ 2 * w), 0, 0, a * X * C / (S * Y * knadsRhoSq a r θ)],
      ![0, -(a * S ^ 2 * Y * (X * u)), -(a * X * (Y * w)), 0]],
    ![![X' / (2 * X) + u, 0, 0, -(a * u)],
      ![0, u - X' / (2 * X), a ^ 2 * (Y * w) / X, 0],
      ![0, -(a ^ 2 * w), u, 0],
      ![-(a * S ^ 2 * Y * u / X), 0, 0, u]],
    ![![-(a ^ 2 * w), 0, 0, a * X * C / (S * Y * knadsRhoSq a r θ)],
      ![0, -(a ^ 2 * w), u, 0],
      ![0, -(X * u / Y), -(Y' / (2 * Y)) - a ^ 2 * w, 0],
      ![a * w, 0, 0, C / S + Y' / (2 * Y) - a ^ 2 * w]],
    ![![0, -(a * S ^ 2 * Y * (X * u)), -(a * X * (Y * w)), 0],
      ![-(a * S ^ 2 * Y * u / X), 0, 0, u],
      ![-(a * w), 0, 0, C / S + Y' / (2 * Y) + a ^ 2 * w],
      ![0, -(S ^ 2 * Y * (X * u)),
        -(S * C * Y ^ 2 + S ^ 2 * (Y * Y') / 2 + a ^ 2 * (S ^ 2 * Y ^ 2 * w)), 0]]] i j l

/-- The table of the connection coefficients. -/
theorem knadsConnectionCoeff_def (M a e Λ : ℝ) (i j l : Fin 4) (r θ : ℝ) :
    knadsConnectionCoeff M a e Λ i j l r θ =
      letI X := knadsDeltaR M a e Λ r
      letI X' := deriv (knadsDeltaR M a e Λ) r
      letI Y := knadsDeltaTheta a Λ θ
      letI Y' := deriv (knadsDeltaTheta a Λ) θ
      letI S := sin θ
      letI C := cos θ
      letI u := r / knadsRhoSq a r θ
      letI w := sin θ * cos θ / knadsRhoSq a r θ
      ![![![0, X * X' / 2 - X ^ 2 * u, -(a ^ 2 * (X * Y * w)), 0],
          ![X' / (2 * X) - u, 0, 0, a * u],
          ![-(a ^ 2 * w), 0, 0, a * X * C / (S * Y * knadsRhoSq a r θ)],
          ![0, -(a * S ^ 2 * Y * (X * u)), -(a * X * (Y * w)), 0]],
        ![![X' / (2 * X) + u, 0, 0, -(a * u)],
          ![0, u - X' / (2 * X), a ^ 2 * (Y * w) / X, 0],
          ![0, -(a ^ 2 * w), u, 0],
          ![-(a * S ^ 2 * Y * u / X), 0, 0, u]],
        ![![-(a ^ 2 * w), 0, 0, a * X * C / (S * Y * knadsRhoSq a r θ)],
          ![0, -(a ^ 2 * w), u, 0],
          ![0, -(X * u / Y), -(Y' / (2 * Y)) - a ^ 2 * w, 0],
          ![a * w, 0, 0, C / S + Y' / (2 * Y) - a ^ 2 * w]],
        ![![0, -(a * S ^ 2 * Y * (X * u)), -(a * X * (Y * w)), 0],
          ![-(a * S ^ 2 * Y * u / X), 0, 0, u],
          ![-(a * w), 0, 0, C / S + Y' / (2 * Y) + a ^ 2 * w],
          ![0, -(S ^ 2 * Y * (X * u)),
            -(S * C * Y ^ 2 + S ^ 2 * (Y * Y') / 2 + a ^ 2 * (S ^ 2 * Y ^ 2 * w)), 0]]] i j l :=
  (rfl)

/-! ### The frame as vector fields -/

variable {U : Opens (EuclideanSpace ℝ (Fin 4))}

/-- The member `eᵢ` of the frame `knadsFrame` as a vector field on an open subset `U` of `ℝ⁴`. -/
def knadsFrameField (U : Opens (EuclideanSpace ℝ (Fin 4))) (a Λ : ℝ) (i : Fin 4) (x : U) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x :=
  (tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) x).symm (knadsFrame a Λ i x)

/-- The value of the vector field `knadsFrameField U a Λ i` is the vector `knadsFrame a Λ i x` of
`ℝ⁴`, which is the tangent space of `U` at each of its points by definition. -/
@[simp] theorem knadsFrameField_apply (i : Fin 4) (x : U) :
    knadsFrameField U a Λ i x = knadsFrame a Λ i x :=
  tangentSpaceOpenEquiv_symm_apply ..

theorem contMDiff_knadsFrameField (i : Fin 4) :
    CMDiff ∞ (T% (knadsFrameField U a Λ i)) :=
  -- By definition `knadsFrameField U a Λ i` is the restriction
  -- `y ↦ (tangentSpaceOpenEquiv y).symm (knadsFrame a Λ i y)` to `U` of a vector field on `ℝ⁴`.
  contMDiff_restrictOpen_vectorField
    (contMDiff_vectorSpace_iff_contDiff.mpr (contDiff_knadsFrame a Λ i)) U

/-- The fields `knadsFrameField U a Λ` are a smooth frame of the tangent bundle of `U` if `Ξ ≠ 0`
and `ρ²` does not vanish on `U`. -/
theorem isLocalFrameOn_knadsFrameField (hΞ : knadsXi a Λ ≠ 0)
    (hU : ∀ x ∈ U, knadsRhoSq a (x 1) (x 2) ≠ 0) :
    IsLocalFrameOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4)) ∞
      (knadsFrameField U a Λ) Set.univ := by
  refine .of_linearIndependent_of_card_eq_finrank (by simp)
    (fun i ↦ (contMDiff_knadsFrameField i).contMDiffOn) fun x _ ↦ ?_
  simp only [knadsFrameField_apply]
  exact linearIndependent_knadsFrame a Λ x hΞ (hU x x.property)

/-- The derivative along `eₘ` of a function of `r` and `θ` on an open subset of `ℝ⁴`: it is the
derivative with respect to `r` for `m = 1`, that with respect to `θ` for `m = 2`, and `0`
otherwise. -/
theorem mvfderiv_comp_apply_knadsFrameField {f : ℝ → ℝ → ℝ} {x : U}
    (hf : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ f p.1 p.2)
      ((x : EuclideanSpace ℝ (Fin 4)) 1, (x : EuclideanSpace ℝ (Fin 4)) 2)) (m : Fin 4) :
    mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (fun y : U ↦ f ((y : EuclideanSpace ℝ (Fin 4)) 1)
        ((y : EuclideanSpace ℝ (Fin 4)) 2)) x (knadsFrameField U a Λ m x) =
      deriv (fun r ↦ f r ((x : EuclideanSpace ℝ (Fin 4)) 2)) ((x : EuclideanSpace ℝ (Fin 4)) 1) *
          (if m = 1 then 1 else 0) +
        deriv (f ((x : EuclideanSpace ℝ (Fin 4)) 1)) ((x : EuclideanSpace ℝ (Fin 4)) 2) *
          (if m = 2 then 1 else 0) := by
  refine (mvfderiv_comp_apply_apply hf _).trans ?_
  rw [knadsFrameField_apply, knadsFrame_apply_one, knadsFrame_apply_two, smul_eq_mul, smul_eq_mul]
  ring

/-! ### The brackets of the frame -/

/-- The derivative of a vector field on `ℝ⁴` whose components are a function `f`, `0`, `0` and a
constant, as for the vector fields `e₀` and `e₃` of the frame. -/
private theorem fderiv_apply_of_forall_apply_eq {F : E₄ → E₄} {f : E₄ → ℝ} {f' : E₄ →L[ℝ] ℝ}
    {c : ℝ} {x : E₄} (h0 : ∀ y, F y 0 = f y) (h1 : ∀ y, F y 1 = 0) (h2 : ∀ y, F y 2 = 0)
    (h3 : ∀ y, F y 3 = c) (hf : HasFDerivAt f f' x) (v : E₄) :
    fderiv ℝ F x v = f' v • EuclideanSpace.single 0 1 := by
  have hF : F = fun y ↦ f y • EuclideanSpace.single (0 : Fin 4) (1 : ℝ) +
      c • EuclideanSpace.single (3 : Fin 4) (1 : ℝ) := by
    ext y m
    fin_cases m <;> simp [h0, h1, h2, h3]
  rw [hF, ((hf.smul_const _).add_const _).fderiv, ContinuousLinearMap.smulRight_apply]

private theorem fderiv_knadsFrame (i : Fin 4) (x v : E₄) :
    fderiv ℝ (knadsFrame a Λ i) x v =
      ![knadsXi a Λ * (2 * x 1 * v 1), 0, 0,
        knadsXi a Λ * (a * (2 * (sin (x 2) * cos (x 2))) * v 2)] i • EuclideanSpace.single 0 1 := by
  have h1 : HasFDerivAt (fun y : E₄ ↦ y 1) (EuclideanSpace.proj 1 : E₄ →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj 1 : E₄ →L[ℝ] ℝ).hasFDerivAt
  have h2 : HasFDerivAt (fun y : E₄ ↦ y 2) (EuclideanSpace.proj 2 : E₄ →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj 2 : E₄ →L[ℝ] ℝ).hasFDerivAt
  fin_cases i
  · have hd := (((hasDerivAt_pow 2 (x 1)).comp_hasFDerivAt x h1).add_const
      (a ^ 2)).const_mul (knadsXi a Λ)
    refine (fderiv_apply_of_forall_apply_eq (c := knadsXi a Λ * a) (by simp) (by simp) (by simp)
      (by simp) hd v).trans ?_
    simp [mul_assoc]
  · simp [funext (knadsFrame_one a Λ)]
  · simp [funext (knadsFrame_two a Λ)]
  · have hd := ((((hasDerivAt_sin (x 2)).pow 2).comp_hasFDerivAt x h2).const_mul
      a).const_mul (knadsXi a Λ)
    refine (fderiv_apply_of_forall_apply_eq (c := knadsXi a Λ) (by simp) (by simp) (by simp)
      (by simp) hd v).trans ?_
    simp [mul_assoc]

/-- The frame has the structure coefficients `Γᵢⱼˡ - Γⱼᵢˡ`. -/
private theorem fderiv_knadsFrame_sub {x : E₄} (hρ : knadsRhoSq a (x 1) (x 2) ≠ 0) (i j : Fin 4) :
    fderiv ℝ (knadsFrame a Λ j) x (knadsFrame a Λ i x) -
        fderiv ℝ (knadsFrame a Λ i) x (knadsFrame a Λ j x) =
      ∑ l, (knadsConnectionCoeff M a e Λ i j l (x 1) (x 2) -
        knadsConnectionCoeff M a e Λ j i l (x 1) (x 2)) • knadsFrame a Λ l x := by
  have hQ := sq_add_sq_eq_knadsRhoSq_add a (x 1) (x 2)
  rw [fderiv_knadsFrame, fderiv_knadsFrame, knadsFrame_apply_one, knadsFrame_apply_two,
    knadsFrame_apply_one, knadsFrame_apply_two]
  ext m
  fin_cases i <;> fin_cases j <;> fin_cases m <;>
    simp [Fin.sum_univ_four, knadsConnectionCoeff, hQ] <;> field_simp <;> ring_nf

/-- The Lie brackets of the frame: `[eᵢ, eⱼ] = ∑ₗ (Γᵢⱼˡ - Γⱼᵢˡ) eₗ`. -/
private theorem mlieBracket_knadsFrameField {x : U}
    (hρ : knadsRhoSq a ((x : E₄) 1) ((x : E₄) 2) ≠ 0) (i j : Fin 4) :
    mlieBracket 𝓘(ℝ, E₄) (knadsFrameField U a Λ i) (knadsFrameField U a Λ j) x =
      ∑ l, (knadsConnectionCoeff M a e Λ i j l ((x : E₄) 1) ((x : E₄) 2) -
        knadsConnectionCoeff M a e Λ j i l ((x : E₄) 1) ((x : E₄) 2)) •
          knadsFrameField U a Λ l x := by
  have : IsManifold 𝓘(ℝ, E₄) (minSmoothness ℝ 2) E₄ := .of_le (n := ∞) (by simp)
  have hs (i : Fin 4) : ContMDiffAt 𝓘(ℝ, E₄) 𝓘(ℝ, E₄).tangent 1
      (fun y ↦ (⟨y, knadsFrame a Λ i y⟩ : TangentBundle 𝓘(ℝ, E₄) E₄)) (x : E₄) :=
    (contMDiff_vectorSpace_iff_contDiff.mpr (contDiff_knadsFrame a Λ i)) _
  -- By definition `knadsFrameField U a Λ i` is the restriction
  -- `y ↦ (tangentSpaceOpenEquiv y).symm (knadsFrame a Λ i y)` to `U` of a vector field on `ℝ⁴`.
  -- The tangent spaces at `x` in `U` and at `(x : E₄)` in `E₄` are both the model space `E₄`.
  refine (mlieBracket_restrictOpen_vectorField (hs i) (hs j)).trans ?_
  rw [tangentSpaceOpenEquiv_symm_apply]
  refine (congrFun mlieBracket_eq_lieBracket (x : E₄)).trans ?_
  simp only [lieBracket_eq, knadsFrameField_apply]
  exact fderiv_knadsFrame_sub hρ i j

/-! ### The connection -/

/-- The derivatives of `g(eⱼ, eⱼ)` with respect to `r`. -/
private theorem hasDerivAt_knadsFrameSq_radius {r θ : ℝ} (hΔ : knadsDeltaR M a e Λ r ≠ 0)
    (j : Fin 4) :
    HasDerivAt (fun r ↦ knadsFrameSq M a e Λ j r θ)
      (![-(2 * r * knadsDeltaR M a e Λ r + knadsRhoSq a r θ * deriv (knadsDeltaR M a e Λ) r),
        (2 * r * knadsDeltaR M a e Λ r - knadsRhoSq a r θ * deriv (knadsDeltaR M a e Λ) r) /
          knadsDeltaR M a e Λ r ^ 2,
        2 * r / knadsDeltaTheta a Λ θ, 2 * r * knadsDeltaTheta a Λ θ * sin θ ^ 2] j) r := by
  have hX := (hasDerivAt_knadsDeltaR M a e Λ r).differentiableAt.hasDerivAt
  have hQ := hasDerivAt_knadsRhoSq_radius a r θ
  simp only [knadsFrameSq_def]
  fin_cases j
  all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]
  · exact (hQ.mul hX).neg
  · exact hQ.div hX hΔ
  · exact hQ.div_const _
  · exact (hQ.mul_const _).mul_const _

/-- The derivatives of `g(eⱼ, eⱼ)` with respect to `θ`. -/
private theorem hasDerivAt_knadsFrameSq_angle {r θ : ℝ} (hΔ : knadsDeltaTheta a Λ θ ≠ 0)
    (j : Fin 4) :
    HasDerivAt (knadsFrameSq M a e Λ j r)
      (![2 * a ^ 2 * (sin θ * cos θ) * knadsDeltaR M a e Λ r,
        -(2 * a ^ 2 * (sin θ * cos θ)) / knadsDeltaR M a e Λ r,
        (-(2 * a ^ 2 * (sin θ * cos θ)) * knadsDeltaTheta a Λ θ -
          knadsRhoSq a r θ * deriv (knadsDeltaTheta a Λ) θ) / knadsDeltaTheta a Λ θ ^ 2,
        (-(2 * a ^ 2 * (sin θ * cos θ)) * knadsDeltaTheta a Λ θ +
          knadsRhoSq a r θ * deriv (knadsDeltaTheta a Λ) θ) * sin θ ^ 2 +
            knadsRhoSq a r θ * knadsDeltaTheta a Λ θ * (2 * sin θ * cos θ)] j) θ := by
  have hY := (hasDerivAt_knadsDeltaTheta a Λ θ).differentiableAt.hasDerivAt
  have hQ := hasDerivAt_knadsRhoSq_angle a r θ
  have hS : HasDerivAt (fun θ ↦ sin θ ^ 2) (2 * sin θ * cos θ) θ := by
    exact ((hasDerivAt_sin θ).pow 2).congr_deriv (by simp)
  rw [funext (knadsFrameSq_def M a e Λ j r)]
  fin_cases j
  all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]
  · exact ((hQ.mul_const _).neg).congr_deriv (by simp)
  · exact hQ.div_const _
  · exact hQ.div hY hΔ
  · exact (hQ.mul hY).mul hS

/-- The coefficients `knadsConnectionCoeff` satisfy the equations of a metric connection. -/
private theorem knadsConnectionCoeff_mul_add {r θ : ℝ} (hρ : knadsRhoSq a r θ ≠ 0)
    (hΔ : knadsDeltaR M a e Λ r ≠ 0) (hΔθ : knadsDeltaTheta a Λ θ ≠ 0) (hθ : sin θ ≠ 0)
    (i j m : Fin 4) :
    knadsConnectionCoeff M a e Λ i j m r θ * knadsFrameSq M a e Λ m r θ +
        knadsConnectionCoeff M a e Λ i m j r θ * knadsFrameSq M a e Λ j r θ =
      if j = m then deriv (fun r ↦ knadsFrameSq M a e Λ j r θ) r * (if i = 1 then 1 else 0) +
        deriv (knadsFrameSq M a e Λ j r) θ * (if i = 2 then 1 else 0) else 0 := by
  rw [(hasDerivAt_knadsFrameSq_radius hΔ j).deriv, (hasDerivAt_knadsFrameSq_angle hΔθ j).deriv]
  fin_cases i <;> fin_cases j <;> fin_cases m <;>
    simp [knadsConnectionCoeff, knadsFrameSq] <;> field_simp <;> ring

variable {k : ℕ∞ω}
  {g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (M := U) k}
  {cov : CovariantDerivative 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4))
    (fun x : U ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x)}

/-- If a nondegenerate metric on an open subset of `ℝ⁴` has the values `knadsMetric`, then `Ξ`,
`ρ²`, `Δ_r`, `Δ_θ` and `sin θ` do not vanish there. -/
theorem ne_zero_of_forall_apply_eq_knadsMetric
    (hg : ∀ (x : U) (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x),
      g x v w = knadsMetric M a e Λ x v w) (x : U) :
    knadsXi a Λ ≠ 0 ∧
      knadsRhoSq a ((x : EuclideanSpace ℝ (Fin 4)) 1) ((x : EuclideanSpace ℝ (Fin 4)) 2) ≠ 0 ∧
      knadsDeltaR M a e Λ ((x : EuclideanSpace ℝ (Fin 4)) 1) ≠ 0 ∧
      knadsDeltaTheta a Λ ((x : EuclideanSpace ℝ (Fin 4)) 2) ≠ 0 ∧
      sin ((x : EuclideanSpace ℝ (Fin 4)) 2) ≠ 0 := by
  have h : g x = knadsMetric M a e Λ x := by
    ext v w
    exact hg x v w
  exact nondegenerate_toBilinForm_knadsMetric_iff.mp (h ▸ g.nondegenerate x)

/-- The frame is orthogonal for every nondegenerate metric with the values `knadsMetric`. -/
theorem apply_knadsFrameField_of_forall_apply_eq_knadsMetric
    (hg : ∀ (x : U) (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x),
      g x v w = knadsMetric M a e Λ x v w) (x : U) (i j : Fin 4) :
    g x (knadsFrameField U a Λ i x) (knadsFrameField U a Λ j x) =
      if i = j then knadsFrameSq M a e Λ i ((x : EuclideanSpace ℝ (Fin 4)) 1)
        ((x : EuclideanSpace ℝ (Fin 4)) 2) else 0 := by
  rw [hg, knadsFrameField_apply, knadsFrameField_apply]
  exact knadsMetric_knadsFrame (ne_zero_of_forall_apply_eq_knadsMetric hg x).1 x i j

/-- If a nondegenerate metric on `U` has the values `knadsMetric`, then the fields
`knadsFrameField U a Λ` are a smooth frame of the tangent bundle of `U`. -/
theorem isLocalFrameOn_knadsFrameField_of_forall_apply_eq_knadsMetric
    (hg : ∀ (x : U) (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x),
      g x v w = knadsMetric M a e Λ x v w) :
    IsLocalFrameOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4)) ∞
      (knadsFrameField U a Λ) Set.univ := by
  cases isEmpty_or_nonempty U
  · exact ⟨fun {x} _ ↦ isEmptyElim x, fun {x} _ ↦ isEmptyElim x, fun _ x ↦ isEmptyElim x⟩
  · obtain ⟨x⟩ := ‹Nonempty U›
    exact isLocalFrameOn_knadsFrameField (ne_zero_of_forall_apply_eq_knadsMetric hg x).1
      fun y hy ↦ (ne_zero_of_forall_apply_eq_knadsMetric hg ⟨y, hy⟩).2.1

/-- Every Levi-Civita connection of a nondegenerate metric with the values `knadsMetric` is smooth,
whatever the class `C^k` of the metric. -/
theorem contMDiffCovariantDerivative_of_forall_apply_eq_knadsMetric
    (hg : ∀ (x : U) (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x),
      g x v w = knadsMetric M a e Λ x v w) (hcov : g.IsLeviCivitaConnection cov) :
    ContMDiffCovariantDerivative cov ∞ := by
  have h (x) (hx : x ∈ U) := ne_zero_of_forall_apply_eq_knadsMetric hg ⟨x, hx⟩
  exact hcov.contMDiffCovariantDerivative_of_forall_apply_eq
    (g' := .ofContDiffOn U (knadsMetric M a e Λ)
      (contDiffOn_knadsMetric fun x hx ↦ ⟨(h x hx).2.1, (h x hx).2.2.1, (h x hx).2.2.2.1⟩)
      (fun _ _ ↦ isSymm_toBilinForm_knadsMetric)
      fun x hx ↦ nondegenerate_toBilinForm_knadsMetric_iff.mpr (h x hx))
    fun x v w ↦ (hg x v w).trans (ofContDiffOn_apply ..).symm

/-- **The Levi-Civita connection of the Kerr–Newman–(anti-)de Sitter metric** in the orthogonal
frame `knadsFrame`: `∇_{eᵢ} eⱼ = ∑ₗ Γᵢⱼˡ eₗ` with the coefficients `knadsConnectionCoeff`. -/
theorem cov_knadsFrameField
    (hg : ∀ (x : U) (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x),
      g x v w = knadsMetric M a e Λ x v w) (hcov : g.IsLeviCivitaConnection cov) (i j : Fin 4)
    (x : U) :
    cov (knadsFrameField U a Λ j) x (knadsFrameField U a Λ i x) =
      ∑ l, knadsConnectionCoeff M a e Λ i j l ((x : EuclideanSpace ℝ (Fin 4)) 1)
        ((x : EuclideanSpace ℝ (Fin 4)) 2) • knadsFrameField U a Λ l x := by
  obtain ⟨_, hρ, hΔ, hΔθ, hθ⟩ := ne_zero_of_forall_apply_eq_knadsMetric hg x
  have hframe := isLocalFrameOn_knadsFrameField_of_forall_apply_eq_knadsMetric hg
  refine hcov.cov_eq_sum_smul_of_frame
    (fun i ↦ (contMDiff_knadsFrameField i).mdifferentiable (by simp) x)
    (hframe.generating (Set.mem_univ x)) (mlieBracket_knadsFrameField hρ) (fun i j m ↦ ?_) i j
  simp only [apply_knadsFrameField_of_forall_apply_eq_knadsMetric hg, mul_ite, mul_zero,
    Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [knadsConnectionCoeff_mul_add hρ hΔ hΔθ hθ]
  by_cases hjm : j = m
  · simp only [ite_eq_left hjm]
    have hd : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ knadsFrameSq M a e Λ j p.1 p.2)
        ((x : E₄) 1, (x : E₄) 2) := by
      fin_cases j <;> simp only [knadsFrameSq, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Fin.isValue, Matrix.cons_val] <;> fun_prop (disch := assumption)
    exact mvfderiv_comp_apply_knadsFrameField hd i
  · simp only [ite_eq_right hjm]
    exact congr($(mvfderiv_const (0 : ℝ)) _)

end TauCeti.Manifold
