/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.ExteriorPower.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ContinuousAlternatingMap
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Trivial
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
import TauCeti.Topology.Algebra.Module.Alternating.Basic

/-!
# Exterior differentiation and the torsion correction

For a connection `∇` on the tangent bundle, a fixed-coefficient differential form has an induced
covariant derivative: the connection induced on the bundle of alternating maps, with ordinary
differentiation on the coefficients. The exterior derivative is the alternation of this covariant
derivative, corrected by evaluating the form on the torsion `T` of `∇`. For a one-form,

`dα(u,v) = (∇_u α)(v) - (∇_v α)(u) + α(T(u,v))`

(`CovariantDerivative.mextDeriv_ofSubsingleton`), with the one-form read as a section of the Hom
bundle, connection `cov.hom (trivial F)`. For a two-form, with connection
`cov.continuousAlternatingMap (Fin 2) (trivial F)`,

`dφ(u,v,w) = (∇_u φ)(v,w) - (∇_v φ)(u,w) + (∇_w φ)(u,v)
  + φ(T(u,v),w) - φ(T(u,w),v) + φ(T(v,w),u)`

(`CovariantDerivative.mextDeriv_apply_fin_three`).

These comparisons apply at a single differentiability point, so local coframes are allowed. They
give the scalar torsion comparison in Cartan's first structure equation. In particular, for a
torsion-free connection the exterior derivative is the alternating sum of the covariant
derivative, so a form is closed exactly when that sum vanishes, and a parallel form is closed. No
metric or regularity of the connection is required.

For a real two-form whose covariant derivative is recorded by two-vectors `θ` of a Euclidean space
mapped to the tangent space, the alternating sum `TauCeti.twoVectorAlternatingSum θ` is the
exterior derivative (`CovariantDerivative.twoVectorAlternatingSum_eq_mextDeriv`). This is the
input `dω = 0` of the pointwise computation of the Dirac operator of the canonical spinor of an
almost Kähler four-manifold
(`TauCeti.SeibergWitten.sum_ι_apply_eq_zero_of_twoVectorAlternatingSum_eq_zero`), where `ω` is
the Kähler form and `∇` the Levi-Civita connection.

## Main results

* `CovariantDerivative.mextDeriv_ofSubsingleton`,
  `CovariantDerivative.mextDeriv_ofSubsingleton_eq_zero_iff`: the one-form comparison and the
  closedness criterion at a torsion-free point.
* `CovariantDerivative.mextDeriv_apply_fin_three`,
  `CovariantDerivative.mextDeriv_apply_fin_three_of_torsion_eq_zero`: the two-form comparison,
  with and without torsion.
* `CovariantDerivative.mextDeriv_eq_zero_iff_of_torsion_eq_zero`,
  `CovariantDerivative.mextDeriv_eq_zero_of_continuousAlternatingMap_eq_zero`: a two-form is
  closed at a torsion-free point exactly when the alternating sum of its covariant derivative
  vanishes, in particular when it is parallel there.
* `CovariantDerivative.twoVectorAlternatingSum_eq_mextDeriv`: the same alternating sum read
  through two-vectors.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, second edition, Chapters 4 and 7
  (induced connections and torsion).
* C. H. Taubes, *SW ⇒ Gr: From the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, §1(c) (the canonical connection and `D_{A₀} u₀ = 0`).
-/

public noncomputable section

open Bundle FiberBundle
open scoped ContDiff Manifold

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  {α : (x : M) → TangentSpace I x →L[ℝ] F} {x : M}

/-- The exterior derivative of a differentiable fixed-coefficient one-form is the
antisymmetric induced covariant derivative plus its evaluation on torsion. -/
theorem mextDeriv_ofSubsingleton
    (hα : MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] F))
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] F) y (α y)) x)
    (u v : TangentSpace I x) :
    TauCeti.mextDeriv (fun y ↦
      ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I y) F (0 : Fin 1) (α y))
        x ![u, v] =
      cov.hom (trivial F) α x u v - cov.hom (trivial F) α x v u +
        α x (cov.torsion x u v) := by
  have hU := mdifferentiableAt_extend I E u
  have hV := mdifferentiableAt_extend I E v
  have hd := TauCeti.mextDeriv_apply_one
    (TauCeti.mdifferentiableAt_ofSubsingleton_iff.mpr hα) hU hV
  have h₁ := cov.hom_apply (trivial F) hα hV u
  have h₂ := cov.hom_apply (trivial F) hα hU v
  have hT := cov.torsion_apply hU hV
  simp only [extend_apply_self, ContinuousAlternatingMap.ofSubsingleton_apply_apply,
    Matrix.cons_val_zero] at hd h₁ h₂ hT
  rw [hd, h₁, h₂, hT]
  simp only [trivial_apply, map_sub]
  abel

/-- For a torsion-free tangent connection, exterior differentiation of a differentiable
one-form is exactly antisymmetrization of the induced Hom connection. -/
theorem mextDeriv_ofSubsingleton_of_torsion_eq_zero (ht : cov.torsion x = 0)
    (hα : MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] F))
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] F) y (α y)) x)
    (u v : TangentSpace I x) :
    TauCeti.mextDeriv (fun y ↦
      ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I y) F (0 : Fin 1) (α y))
        x ![u, v] =
      cov.hom (trivial F) α x u v - cov.hom (trivial F) α x v u := by
  simp [cov.mextDeriv_ofSubsingleton hα, ht]

/-- A differentiable fixed-coefficient one-form is closed at a torsion-free point exactly
when its induced covariant derivative is symmetric there. -/
theorem mextDeriv_ofSubsingleton_eq_zero_iff (ht : cov.torsion x = 0)
    (hα : MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] F))
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] F) y (α y)) x) :
    TauCeti.mextDeriv (fun y ↦
      ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I y) F (0 : Fin 1) (α y)) x = 0 ↔
      ∀ u v : TangentSpace I x,
        cov.hom (trivial F) α x u v = cov.hom (trivial F) α x v u := by
  constructor
  · intro h u v
    have huv := congrArg (fun form ↦ form ![u, v]) h
    simpa [cov.mextDeriv_ofSubsingleton_of_torsion_eq_zero ht hα, sub_eq_zero] using huv
  · intro h
    ext v
    have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
    rw [hv, cov.mextDeriv_ofSubsingleton_of_torsion_eq_zero ht hα, h]
    simp

/-! ### Two-forms -/

section TwoForm

variable {φ : TauCeti.RoughForm I M F 2}

/-- The covariant derivative of a two-form, induced on the bundle of alternating maps, evaluated
on two vector fields: `(∇_a φ)(X, Y) = a(φ(X, Y)) - φ(∇_a X, Y) - φ(X, ∇_a Y)`. -/
private theorem continuousAlternatingMap_apply_vecCons
    (hφ : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] F))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] F) y (φ y)) x)
    {X Y : Π y : M, TangentSpace I y} (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x)
    (a : TangentSpace I x) :
    cov.continuousAlternatingMap (Fin 2) (trivial F) φ x a ![X x, Y x] =
      mvfderiv I (fun y ↦ φ y ![X y, Y y]) x a - φ x ![cov X x a, Y x] -
        φ x ![X x, cov Y x a] := by
  have h := cov.continuousAlternatingMap_apply (trivial F) hφ (s := ![X, Y])
    (fun i ↦ by fin_cases i <;> assumption) a
  have htuple (y : M) : (fun i ↦ ![X, Y] i y) = ![X y, Y y] := by
    funext i; fin_cases i <;> rfl
  simp only [htuple, trivial_apply, Fin.sum_univ_two] at h
  rw [h, sub_sub]
  congr 2 <;> exact congrArg (φ x) (by funext i; fin_cases i <;> rfl)

/-- The exterior derivative of a differentiable fixed-coefficient two-form is the alternation of
its induced covariant derivative plus its evaluations on torsion:
`dφ(u, v, w) = (∇_u φ)(v, w) - (∇_v φ)(u, w) + (∇_w φ)(u, v)
  + φ(T(u, v), w) - φ(T(u, w), v) + φ(T(v, w), u)`. -/
theorem mextDeriv_apply_fin_three
    (hφ : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] F))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] F) y (φ y)) x)
    (u v w : TangentSpace I x) :
    TauCeti.mextDeriv φ x ![u, v, w] =
      cov.continuousAlternatingMap (Fin 2) (trivial F) φ x u ![v, w] -
        cov.continuousAlternatingMap (Fin 2) (trivial F) φ x v ![u, w] +
        cov.continuousAlternatingMap (Fin 2) (trivial F) φ x w ![u, v] +
        φ x ![cov.torsion x u v, w] - φ x ![cov.torsion x u w, v] +
        φ x ![cov.torsion x v w, u] := by
  have hU := mdifferentiableAt_extend I E u
  have hV := mdifferentiableAt_extend I E v
  have hW := mdifferentiableAt_extend I E w
  have hd := TauCeti.mextDeriv_apply_two hφ hU hV hW
  have h₁ := cov.continuousAlternatingMap_apply_vecCons hφ hV hW u
  have h₂ := cov.continuousAlternatingMap_apply_vecCons hφ hU hW v
  have h₃ := cov.continuousAlternatingMap_apply_vecCons hφ hU hV w
  have hUV := cov.torsion_apply hU hV
  have hUW := cov.torsion_apply hU hW
  have hVW := cov.torsion_apply hV hW
  simp only [extend_apply_self] at hd h₁ h₂ h₃ hUV hUW hVW
  rw [hd, h₁, h₂, h₃, hUV, hUW, hVW]
  -- The covariant derivatives of the extended fields cancel against the Lie brackets.
  simp only [ContinuousAlternatingMap.map_vecCons_sub]
  rw [(φ x).apply_vecCons_swap (cov (extend E w) x u) v,
    (φ x).apply_vecCons_swap (cov (extend E w) x v) u,
    (φ x).apply_vecCons_swap (cov (extend E v) x w) u]
  abel

/-- For a torsion-free tangent connection, the exterior derivative of a differentiable
two-form is the alternation of its induced covariant derivative:
`dφ(u, v, w) = (∇_u φ)(v, w) - (∇_v φ)(u, w) + (∇_w φ)(u, v)`. -/
theorem mextDeriv_apply_fin_three_of_torsion_eq_zero (ht : cov.torsion x = 0)
    (hφ : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] F))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] F) y (φ y)) x)
    (u v w : TangentSpace I x) :
    TauCeti.mextDeriv φ x ![u, v, w] =
      cov.continuousAlternatingMap (Fin 2) (trivial F) φ x u ![v, w] -
        cov.continuousAlternatingMap (Fin 2) (trivial F) φ x v ![u, w] +
        cov.continuousAlternatingMap (Fin 2) (trivial F) φ x w ![u, v] := by
  have h₀ (a : TangentSpace I x) : φ x ![0, a] = 0 := (φ x).map_coord_zero 0 rfl
  simp [cov.mextDeriv_apply_fin_three hφ, ht, h₀]

/-- A differentiable two-form is closed at a torsion-free point exactly when the alternation of
its induced covariant derivative vanishes there. -/
theorem mextDeriv_eq_zero_iff_of_torsion_eq_zero (ht : cov.torsion x = 0)
    (hφ : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] F))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] F) y (φ y)) x) :
    TauCeti.mextDeriv φ x = 0 ↔ ∀ u v w : TangentSpace I x,
      cov.continuousAlternatingMap (Fin 2) (trivial F) φ x u ![v, w] -
        cov.continuousAlternatingMap (Fin 2) (trivial F) φ x v ![u, w] +
        cov.continuousAlternatingMap (Fin 2) (trivial F) φ x w ![u, v] = 0 := by
  constructor
  · intro h u v w
    rw [← cov.mextDeriv_apply_fin_three_of_torsion_eq_zero ht hφ, h]
    rfl
  · intro h
    ext v
    have hv : v = ![v 0, v 1, v 2] := by ext i; fin_cases i <;> rfl
    rw [hv, cov.mextDeriv_apply_fin_three_of_torsion_eq_zero ht hφ, h]
    rfl

/-- A differentiable two-form that is parallel at a torsion-free point is closed there. -/
theorem mextDeriv_eq_zero_of_continuousAlternatingMap_eq_zero (ht : cov.torsion x = 0)
    (hφ : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] F))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] F) y (φ y)) x)
    (hpar : cov.continuousAlternatingMap (Fin 2) (trivial F) φ x = 0) :
    TauCeti.mextDeriv φ x = 0 :=
  (cov.mextDeriv_eq_zero_iff_of_torsion_eq_zero ht hφ).2 fun u v w ↦ by simp [hpar]

/-- **The alternating sum of a covariant derivative of a two-form is its exterior derivative.**
Let `τ : V → T_x M` be a linear map from a Euclidean space, such as the inverse of an orthonormal
frame, and let `θ : V → ⋀²V` record the covariant derivative of a real two-form `φ` at a
torsion-free point: `⟪θ a, b ∧ c⟫ = (∇_{τ a} φ)(τ b, τ c)`. Then the alternating sum
`θ(a)(b, c) - θ(b)(a, c) + θ(c)(a, b)` (`TauCeti.twoVectorAlternatingSum`) is `dφ(τ a, τ b, τ c)`.
In particular it vanishes when `φ` is closed, such as the Kähler form of an almost Kähler
manifold with `∇` the Levi-Civita connection. -/
theorem twoVectorAlternatingSum_eq_mextDeriv {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (ht : cov.torsion x = 0)
    {φ : TauCeti.RoughForm I M ℝ 2}
    (hφ : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] ℝ) y (φ y)) x)
    (τ : V →ₗ[ℝ] TangentSpace I x) {θ : V → ⋀[ℝ]^2 V}
    (hθ : ∀ a b c, inner ℝ (θ a) (exteriorPower.ιMulti ℝ 2 ![b, c]) =
      cov.continuousAlternatingMap (Fin 2) (trivial ℝ) φ x (τ a) ![τ b, τ c])
    (a b c : V) :
    TauCeti.twoVectorAlternatingSum θ a b c = TauCeti.mextDeriv φ x ![τ a, τ b, τ c] := by
  rw [TauCeti.twoVectorAlternatingSum_def, hθ, hθ, hθ,
    cov.mextDeriv_apply_fin_three_of_torsion_eq_zero ht hφ]

end TwoForm

end CovariantDerivative
