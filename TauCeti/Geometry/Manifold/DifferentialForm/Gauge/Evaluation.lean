/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Gauge.Stabilizer
import TauCeti.Geometry.Manifold.DifferentialForm.LinearUniqueness

/-!
# Parallel sections and based gauge transformations are determined by one value

Let `𝔨` be a real normed space with a continuous bilinear bracket `β`, for instance a Lie algebra,
and let `A` be a `𝔨`-valued one-form on a preconnected manifold `M`, the connection `d + A` of the
trivial bundle. A `𝔨`-valued function `ξ` is parallel for the covariant derivative
`d_A ξ = dξ + [A, ξ]` (`TauCeti.gaugeCovariantDeriv`) when `d_A ξ = 0`, that is, when it solves the
linear first-order equation `dξ = -[A, ξ]`. By uniqueness for such equations
(`TauCeti.eq_of_mvfderiv_eq_clm_apply`), a parallel section is determined by its value at any
single point `x₀` (`TauCeti.eq_of_gaugeCovariantDeriv_eq_zero`). So evaluation at `x₀`
(`TauCeti.kerGaugeCovariantDerivEval`) embeds the space `H⁰_A` of parallel sections in `𝔨`: for
finite-dimensional `𝔨`, the space `H⁰_A` is finite-dimensional
(`TauCeti.finiteDimensional_ker_gaugeCovariantDeriv`) with `dim H⁰_A ≤ dim 𝔨`
(`TauCeti.finrank_ker_gaugeCovariantDeriv_le`), however large `M` is.

For the gauge group `C^∞(M, 𝔸)ˣ` of a normed algebra `𝔸`, acting on connections by
`g · A = g A g⁻¹ - (dg) g⁻¹` (`TauCeti.mgaugeAction`), the stabilizer of `A` consists of the gauge
transformations that are parallel for the commutator bracket
(`TauCeti.mgaugeAction_eq_self_iff`), and the constant gauge transformation `1` is one of them.
Hence a **based** gauge transformation, one with `g x₀ = 1`, fixing a connection is the identity
(`TauCeti.eq_one_of_mgaugeAction_eq_self`). Equivalently, two gauge transformations with the same
value at `x₀` that move `A` to the same connection are equal
(`TauCeti.eq_of_mgaugeAction_eq_mgaugeAction`): the based gauge group acts freely on the
connections, and evaluation at `x₀` embeds the stabilizer of every connection in `𝔸ˣ`. This
freeness does not depend on flatness or irreducibility of the connection.

## Main results

* `TauCeti.eq_of_gaugeCovariantDeriv_eq_zero`: two parallel sections agreeing at a point are equal.
* `TauCeti.kerGaugeCovariantDerivEval`, `TauCeti.kerGaugeCovariantDerivEval_injective`: evaluation
  at a point, an injective linear map from `H⁰_A` to `𝔨`.
* `TauCeti.finiteDimensional_ker_gaugeCovariantDeriv`,
  `TauCeti.finrank_ker_gaugeCovariantDeriv_le`: evaluation at a point embeds the parallel sections
  in `𝔨`, so `H⁰_A` is finite-dimensional with `dim H⁰_A ≤ dim 𝔨`.
* `TauCeti.eq_one_of_mgaugeAction_eq_self`: a based gauge transformation fixing a connection is the
  identity.
* `TauCeti.eq_of_mgaugeAction_eq_mgaugeAction`: the based gauge group acts freely on connections.

## References

* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. I. The
  local model*, Math. Z. 220 (1995), 595–609, arXiv:dg-ga/9411006, §2, p. 8 (a based gauge
  transformation fixing a connection is the identity).
* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615, Section 6 (stabilizers of connections and the
  based gauge group).
-/

public section

noncomputable section

open scoped Manifold ContDiff

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 2 M]

/-! ### Parallel sections -/

section Parallel

variable {𝔨 : Type*} [NormedAddCommGroup 𝔨] [NormedSpace ℝ 𝔨] (β : 𝔨 →L[ℝ] 𝔨 →L[ℝ] 𝔨)
  {A : SmoothForm I M 𝔨 1}

/-- A parallel section `ξ` of `d_A` solves the linear equation `dξ = -β(A)ξ`, whose coefficient is
the one-form `-β(A)` with values in the endomorphisms of `𝔨`. -/
private theorem mvfderiv_eq_of_gaugeCovariantDeriv_eq_zero {ξ : SmoothForm I M 𝔨 0}
    (hξ : gaugeCovariantDeriv β A ξ = 0) (x : M) (v : TangentSpace I x) :
    mvfderiv I (fun y ↦ ξ.val y 0) x v = RoughForm.mapCoeff (-β) A.val x ![v] (ξ.val x 0) := by
  have h := congrArg (fun φ : SmoothForm I M 𝔨 1 ↦ φ.val x ![v]) hξ
  rw [gaugeCovariantDeriv_val, SmoothBundleForm.val_zero_apply, ← mextDerivₗ_apply,
    mextDerivₗ_zero_apply] at h
  rw [RoughForm.mapCoeff_apply, neg_apply, neg_apply,
    eq_neg_iff_add_eq_zero, h]

/-- **Parallel sections are determined by one value.** On a preconnected manifold, two `𝔨`-valued
functions that are parallel for the covariant derivative `d_A ξ = dξ + [A, ξ]` and agree at one
point are equal. -/
theorem eq_of_gaugeCovariantDeriv_eq_zero [PreconnectedSpace M] {ξ η : SmoothForm I M 𝔨 0}
    (hξ : gaugeCovariantDeriv β A ξ = 0) (hη : gaugeCovariantDeriv β A η = 0) {x₀ : M}
    (h₀ : ξ.val x₀ 0 = η.val x₀ 0) : ξ = η := by
  have hfun := eq_of_mvfderiv_eq_clm_apply ((A.isSmoothForm.mapCoeff (-β)).of_le (by simp))
    (ξ.contMDiff_apply_zero.mdifferentiable (by simp))
    (η.contMDiff_apply_zero.mdifferentiable (by simp))
    (mvfderiv_eq_of_gaugeCovariantDeriv_eq_zero β hξ)
    (mvfderiv_eq_of_gaugeCovariantDeriv_eq_zero β hη) h₀
  rw [ξ.eq_ofFunction, η.eq_ofFunction]
  congr 1
  exact ContMDiffMap.ext fun x ↦ congr_fun hfun x

/-- **Evaluation of parallel sections at a point.** The linear map sending a section `ξ` in the
space `H⁰_A` of parallel sections of `d_A` to its value `ξ(x₀) ∈ 𝔨`. -/
@[expose] def kerGaugeCovariantDerivEval (A : SmoothForm I M 𝔨 1) (x₀ : M) :
    LinearMap.ker (gaugeCovariantDeriv β A) →ₗ[ℝ] 𝔨 where
  toFun ξ := (ξ : SmoothForm I M 𝔨 0).val x₀ 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem kerGaugeCovariantDerivEval_apply (A : SmoothForm I M 𝔨 1) (x₀ : M)
    (ξ : LinearMap.ker (gaugeCovariantDeriv β A)) :
    kerGaugeCovariantDerivEval β A x₀ ξ = (ξ : SmoothForm I M 𝔨 0).val x₀ 0 :=
  rfl

/-- **Evaluation at a point embeds the parallel sections in `𝔨`.** On a preconnected manifold,
evaluation at any point `x₀` is injective on the space `H⁰_A` of parallel sections of `d_A`. -/
theorem kerGaugeCovariantDerivEval_injective [PreconnectedSpace M] (A : SmoothForm I M 𝔨 1)
    (x₀ : M) : Function.Injective (kerGaugeCovariantDerivEval β A x₀) := fun ξ η h ↦
  Subtype.ext <| eq_of_gaugeCovariantDeriv_eq_zero β ξ.property η.property h

/-- **The parallel sections form a finite-dimensional space.** On a preconnected manifold, the
space `H⁰_A` of sections parallel for `d_A` is finite-dimensional when `𝔨` is, since evaluation at
a point embeds it in `𝔨`. -/
instance finiteDimensional_ker_gaugeCovariantDeriv [PreconnectedSpace M]
    [FiniteDimensional ℝ 𝔨] : FiniteDimensional ℝ (LinearMap.ker (gaugeCovariantDeriv β A)) := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x₀⟩⟩
  · -- On the empty manifold every form is zero, so the zero map is injective.
    exact Module.Finite.of_injective (0 : LinearMap.ker (gaugeCovariantDeriv β A) →ₗ[ℝ] 𝔨)
      fun ξ η _ ↦ Subtype.ext <| Subtype.ext <| funext fun x ↦ isEmptyElim x
  · exact Module.Finite.of_injective _ (kerGaugeCovariantDerivEval_injective β A x₀)

/-- **The parallel sections form a space of dimension at most `dim 𝔨`.** On a preconnected
manifold, the space `H⁰_A` of sections parallel for `d_A` embeds in `𝔨` by evaluation at a
point. -/
theorem finrank_ker_gaugeCovariantDeriv_le [PreconnectedSpace M] [FiniteDimensional ℝ 𝔨] :
    Module.finrank ℝ (LinearMap.ker (gaugeCovariantDeriv β A)) ≤ Module.finrank ℝ 𝔨 := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x₀⟩⟩
  · -- On the empty manifold every form is zero, so `H⁰_A` is trivial.
    have : Subsingleton (LinearMap.ker (gaugeCovariantDeriv β A)) :=
      ⟨fun ξ η ↦ Subtype.ext <| Subtype.ext <| funext fun x ↦ isEmptyElim x⟩
    rw [Module.finrank_zero_of_subsingleton]
    exact Nat.zero_le _
  · exact LinearMap.finrank_le_finrank_of_injective (kerGaugeCovariantDerivEval_injective β A x₀)

end Parallel

/-! ### Based gauge transformations -/

section Based

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [ContMDiffRing 𝓘(ℝ, 𝔸) ∞ 𝔸]

/-- **A based gauge transformation fixing a connection is the identity.** On a preconnected
manifold, a gauge transformation `g` with `g · A = A` and `g x₀ = 1` is `1`. -/
theorem eq_one_of_mgaugeAction_eq_self [PreconnectedSpace M] {g : (C^∞⟮I, M; 𝓘(ℝ, 𝔸), 𝔸⟯)ˣ}
    {A : SmoothForm I M 𝔸 1} (hg : mgaugeAction g A = A) {x₀ : M}
    (h₀ : (g : C^∞⟮I, M; 𝓘(ℝ, 𝔸), 𝔸⟯) x₀ = 1) : g = 1 := by
  -- Both `g` and the constant `1` are parallel for the commutator bracket, and they agree at `x₀`.
  have h := eq_of_gaugeCovariantDeriv_eq_zero _ ((mgaugeAction_eq_self_iff g A).1 hg)
    ((mgaugeAction_eq_self_iff 1 A).1 (mgaugeAction_one A)) (x₀ := x₀)
    (by rw [SmoothForm.coe_ofFunction, SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply,
      RoughForm.ofFunction_apply, h₀, Units.val_one, ContMDiffMap.coe_one, Pi.one_apply])
  refine Units.ext (ContMDiffMap.ext fun x ↦ ?_)
  simpa only [SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply] using
    congrArg (fun φ : SmoothForm I M 𝔸 0 ↦ φ.val x 0) h

/-- **The based gauge group acts freely on connections.** On a preconnected manifold, two gauge
transformations that agree at a point `x₀` and send a connection `A` to the same connection are
equal. In particular evaluation at `x₀` is injective on the stabilizer of `A`. -/
theorem eq_of_mgaugeAction_eq_mgaugeAction [PreconnectedSpace M]
    {g h : (C^∞⟮I, M; 𝓘(ℝ, 𝔸), 𝔸⟯)ˣ} {A : SmoothForm I M 𝔸 1}
    (hgh : mgaugeAction g A = mgaugeAction h A) {x₀ : M}
    (h₀ : (g : C^∞⟮I, M; 𝓘(ℝ, 𝔸), 𝔸⟯) x₀ = (h : C^∞⟮I, M; 𝓘(ℝ, 𝔸), 𝔸⟯) x₀) : g = h := by
  -- `h⁻¹ g` is a based gauge transformation fixing `A`.
  have hfix : mgaugeAction (h⁻¹ * g) A = A := by
    rw [mgaugeAction_mul, hgh, ← mgaugeAction_mul, inv_mul_cancel, mgaugeAction_one]
  have hbased : ((h⁻¹ * g : (C^∞⟮I, M; 𝓘(ℝ, 𝔸), 𝔸⟯)ˣ) : C^∞⟮I, M; 𝓘(ℝ, 𝔸), 𝔸⟯) x₀ = 1 := by
    rw [Units.val_mul, ContMDiffMap.coe_mul, Pi.mul_apply, h₀,
      ContMDiffMap.coe_inv_mul_coe_apply]
  exact (inv_mul_eq_one.1 (eq_one_of_mgaugeAction_eq_self hfix hbased)).symm

end Based

end TauCeti
