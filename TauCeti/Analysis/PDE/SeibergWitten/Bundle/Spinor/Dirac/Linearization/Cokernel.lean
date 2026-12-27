/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Spinor.Dirac.Linearization.Basic
import TauCeti.Analysis.PDE.SeibergWitten.Bundle.DifferentialForm.SelfDual
import TauCeti.Analysis.PDE.SeibergWitten.Bundle.SmoothHalfSpinor
import TauCeti.Geometry.Manifold.Riemannian.FormMetric
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# The cokernel of the gauge-fixed linearized Seiberg–Witten equations at a large spinor

Let `B` be a closed Riemannian four-manifold with its Levi-Civita connection, `s` a smooth `Spinᶜ`
structure on `TB` with half-spinor bundles `W⁺` and `W⁻` of rank two, `A` a connection on the
determinant circle bundle of `s` and `ψ` a smooth section of `W⁺`. The gauge-fixed linearization `L`
of the Seiberg–Witten equations at `(A, ψ)` (`TauCeti.SpinCStructure.gaugeFixedLinearization`) sends
a smooth variation `(θ, φ)`, a real one-form and a positive spinor, to a triple consisting of a
function, a self-dual two-form and a negative spinor. This file proves that no nonzero smooth triple
`(f, β, χ)` is `L²`-orthogonal to the image of `L` once `|ψ|²` is large compared with `|∇_A ψ|`.

The operator `L` is elliptic, so the orthogonal complement of its image in a Sobolev space consists
of smooth triples. The vanishing proved here is therefore the statement about smooth sections on
which the surjectivity of `L` rests; ellipticity and the Sobolev completions do not enter.

## The proof

For a given triple there is an explicit variation on which the pairing with `L` is positive. If `ψ`
has no zeros, Clifford multiplication `v ↦ c(v) (i ψ)` identifies `TB` with `W⁻`, so there is a
unique smooth one-form `θ` with `c(θ♯) (i ψ) = χ`
(`TauCeti.SpinCStructure.exists_forall_cliffordMul_metricDual_eq`). Let

`φ = |ψ|⁻² (2 f i ψ - C(β) ψ / 2)`,

where `C` is the Clifford map of two-forms. As `C(β) ψ` is orthogonal to `i ψ` and the self-dual
forms act conformally on `ψ`, one has `Re⟪i ψ, φ⟫ = 2 f` and `Re⟪φ, C(α) ψ⟫ = -⟪β, α⟫` for every
self-dual `α`. By the formula for `D_A⁻ (c(θ♯) (i ψ)) = D_A⁻ χ`, all terms of the pairing containing
a derivative of `θ` or `φ` combine to `Re⟪D_A⁺ φ, χ⟫ - Re⟪φ, D_A⁻ χ⟫`, whose integral is zero, and
an error of size at most `6 κ |θ| |φ|`, for `κ` a bound of `|∇_A ψ|`. What remains is
`2 f² + |β|² / 2 + |χ|² / 2`. If `|ψ|² ≥ m` the pairing is therefore at least

`(1 / 2 - 3 κ / m) ∫ (4 f² + |β|² / 2 + |χ|²)`.

No equation is imposed on `(A, ψ)`. For `ψ = √r u` with `u` nowhere zero, `m` grows like `r` and `κ`
like `√r`, so the constant is positive for large `r`.

## Main results

* `TauCeti.SpinCStructure.exists_mul_integral_norm_sq_le_integral_inner_gaugeFixedLinearization`:
  for every smooth triple, a smooth variation on which the pairing with the linearization is bounded
  below.
* `TauCeti.SpinCStructure.eq_zero_of_forall_integral_inner_gaugeFixedLinearization_eq_zero`: a
  smooth triple orthogonal to the image of the linearization vanishes if `6 κ < m`.
* `TauCeti.SpinCStructure.`
  `exists_forall_eq_zero_of_forall_integral_inner_gaugeFixedLinearization_sqrt_smul_eq_zero`: the
  same at `√r u` for all large `r`.

## References

* C. H. Taubes, *The Seiberg–Witten invariants and symplectic forms*, Math. Res. Lett. 1 (1994),
  809–822.
* C. H. Taubes, *SW ⇒ Gr: From the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, §1(c)–(d).
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §4.6.
-/

public section

noncomputable section

open Bundle Manifold Module MeasureTheory CliffordAlgebra CliffordAlgebra.spinCGroup
  TauCeti.CliffordAlgebra TauCeti.PrincipalBundle TauCeti.OrthonormalFrameBundle
open CovariantDerivative (leviCivitaConnection isMetricCompatible_leviCivitaConnection)
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open scoped ContDiff Manifold InnerProductSpace

namespace TauCeti.SpinCStructure

/-- The proof that the standard form on `ℝ⁴` is nonzero, on which `Spinᶜ(4)` depends. -/
local notation "hpos" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm 4 0)
local notation "SpinC" => spinCGroup (realCliffordForm 4 0) hpos

local notation "EuclideanOrthogonal" =>
  unitary (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))

local notation "IO" => Unitary.model (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))

local notation "IC" => ModelWithCorners.prod 𝓘(ℝ, realSpinLieModel 4) (𝓡 1)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]
  {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)} {hQ : ∀ v, Q v = -‖v‖ ^ 2}
  {b : OrthonormalBasis (Fin 4) ℝ V}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)}

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  [RiemannianBundle (fun x : B ↦ TangentSpace IB x)]
  (s : SpinCStructure EB (fun x : B ↦ TangentSpace IB x) 4)

/-- Smoothness of a section of `W^ε`. -/
local notation "Smooth[" ε "] " ψ => ContMDiff IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ ε)) ∞
  (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ ε) y (ψ y))

variable [FiniteDimensional ℝ EB] [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EB)]

-- The tangent spaces have the dimension of the model space.
local instance instFactFinrankTangentSpaceCokernel (x : B) :
    Fact (finrank ℝ (TangentSpace IB x) = 4) :=
  ⟨(Fact.out : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EB).symm.trans
    finrank_euclideanSpace_fin⟩

/-- The Hodge star of two-vectors of the tangent space at `x`, for the orientation induced by
`s`. -/
local notation "⋆[" s ", " x "]" =>
  Orientation.hodgeStar (OrthonormalFrameLift.fiberOrientation (s : SpinCStructure _ _ 4)
    (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x)
    (Eq.symm (Fact.out : finrank ℝ (TangentSpace IB x) = 4) :
      2 + 2 = finrank ℝ (TangentSpace IB x))

/-- The exterior derivative `dθ` of a smooth one-form at `x`, as a two-vector. -/
local notation "d♯[" θ ", " x "]" => LinearEquiv.symm (alternatingFormEquiv (TangentSpace IB x) 2)
  (Subtype.val (mextDerivₗ IB 1 θ) x)

/-- A smooth two-form `β` at `x`, as a two-vector. -/
local notation "b♯[" β ", " x "]" => LinearEquiv.symm (alternatingFormEquiv (TangentSpace IB x) 2)
  (Subtype.val β x)

/-! ### The spinor component of the test variation -/

/-- The spinor `φ = |ψ|⁻² (2 f i ψ - C(β) ψ / 2)` on which the triple `(f, β, χ)` is tested. -/
private def testSpinor (ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y) (f : B → ℝ)
    (β : SmoothForm IB B ℝ 2) (x : B) : s.halfSpinorBundle o hQ b ρ hρ 1 x :=
  (‖ψ x‖ ^ 2)⁻¹ • ((2 * f x) • Complex.I • ψ x -
    (2 : ℝ)⁻¹ • s.cliffordRestriction o hQ b ρ hρ x b♯[β, x] (ψ x))

omit [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EB)] in
/-- The real pairing of the test spinor with a positive spinor `ξ`. -/
private theorem re_inner_testSpinor_left (ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y) (f : B → ℝ)
    (β : SmoothForm IB B ℝ 2) {x : B} (ξ : s.halfSpinorBundle o hQ b ρ hρ 1 x) :
    (⟪testSpinor s ψ f β x, ξ⟫_ℂ).re = (‖ψ x‖ ^ 2)⁻¹ * (2 * f x * (⟪Complex.I • ψ x, ξ⟫_ℂ).re -
      2⁻¹ * (⟪s.cliffordRestriction o hQ b ρ hρ x b♯[β, x] (ψ x), ξ⟫_ℂ).re) := by
  simp only [testSpinor, inner_smul_left_eq_smul, inner_sub_left, Complex.smul_re, Complex.sub_re,
    smul_eq_mul]

omit [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EB)] in
/-- `Re⟪i ψ, φ⟫ = 2 f` for the test spinor `φ`. -/
private theorem re_inner_I_smul_testSpinor {ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y}
    (f : B → ℝ) (β : SmoothForm IB B ℝ 2) {x : B} (hψ₀ : ψ x ≠ 0) :
    (⟪Complex.I • ψ x, testSpinor s ψ f β x⟫_ℂ).re = 2 * f x := by
  have hx : ‖ψ x‖ ^ 2 ≠ 0 := by simpa using hψ₀
  have h₁ : (⟪Complex.I • ψ x, Complex.I • ψ x⟫_ℂ).re = ‖ψ x‖ ^ 2 := by
    refine (inner_self_eq_norm_sq (𝕜 := ℂ) _).trans ?_
    rw [norm_smul, Complex.norm_I, one_mul]
  have h₂ : (⟪s.cliffordRestriction o hQ b ρ hρ x b♯[β, x] (ψ x), Complex.I • ψ x⟫_ℂ).re = 0 :=
    (inner_re_symm (𝕜 := ℂ) _ _).trans (s.re_inner_I_smul_cliffordRestriction_apply _ _)
  refine (inner_re_symm (𝕜 := ℂ) _ _).trans ((re_inner_testSpinor_left s ψ f β _).trans ?_)
  rw [h₁, h₂, mul_zero, sub_zero, mul_comm (2 * f x), inv_mul_cancel_left₀ hx]

/-- `Re⟪φ, C(α) ψ⟫ = -⟪β, α⟫` for the test spinor `φ` and self-dual `α` and `β`. -/
private theorem re_inner_testSpinor_cliffordRestriction
    {ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y} (f : B → ℝ) {β : SmoothForm IB B ℝ 2} {x : B}
    (hψ₀ : ψ x ≠ 0) (hβ : b♯[β, x] ∈ s.selfDualForms o b x) {α : ⋀[ℝ]^2 (TangentSpace IB x)}
    (hα : α ∈ s.selfDualForms o b x) :
    (⟪testSpinor s ψ f β x, s.cliffordRestriction o hQ b ρ hρ x α (ψ x)⟫_ℂ).re =
      -⟪b♯[β, x], α⟫_ℝ := by
  rw [re_inner_testSpinor_left, s.re_inner_I_smul_cliffordRestriction_apply,
    s.re_inner_cliffordRestriction_apply_of_mem_selfDualForms hβ hα]
  field_simp
  ring

/-- `|ψ|² |φ|² = 4 f² + |β|² / 2` for the test spinor `φ` and self-dual `β`. -/
private theorem norm_sq_mul_norm_testSpinor_sq
    {ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y} (f : B → ℝ) {β : SmoothForm IB B ℝ 2} {x : B}
    (hψ₀ : ψ x ≠ 0) (hβ : b♯[β, x] ∈ s.selfDualForms o b x) :
    ‖ψ x‖ ^ 2 * ‖testSpinor s ψ f β x‖ ^ 2 = 4 * f x ^ 2 + ‖b♯[β, x]‖ ^ 2 / 2 := by
  have hx : ‖ψ x‖ ^ 2 ≠ 0 := by simpa using hψ₀
  have h := re_inner_testSpinor_left s ψ f β (testSpinor s ψ f β x)
  have h' : (⟪testSpinor s ψ f β x, testSpinor s ψ f β x⟫_ℂ).re = ‖testSpinor s ψ f β x‖ ^ 2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) _
  have hC : (⟪s.cliffordRestriction o hQ b ρ hρ x b♯[β, x] (ψ x), testSpinor s ψ f β x⟫_ℂ).re =
      -⟪b♯[β, x], b♯[β, x]⟫_ℝ :=
    (inner_re_symm (𝕜 := ℂ) _ _).trans (re_inner_testSpinor_cliffordRestriction s f hψ₀ hβ hβ)
  rw [h', re_inner_I_smul_testSpinor s f β hψ₀, hC, real_inner_self_eq_norm_sq] at h
  rw [h, mul_inv_cancel_left₀ hx]
  ring

/-- The pairing of a self-dual two-form `β` with the curvature row on a variation whose spinor
component is the test spinor. -/
private theorem inner_curvatureRow_testSpinor
    {ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y} (f : B → ℝ) {β : SmoothForm IB B ℝ 2} {x : B}
    (hψ₀ : ψ x ≠ 0) (hβ : b♯[β, x] ∈ s.selfDualForms o b x) (θ : SmoothForm IB B ℝ 1) :
    ⟪b♯[β, x], s.curvatureRow ψ (θ, testSpinor s ψ f β) x⟫_ℝ = ‖b♯[β, x]‖ ^ 2 / 2 -
      (⟪testSpinor s ψ f β x, s.cliffordRestriction o hQ b ρ hρ x d♯[θ, x] (ψ x)⟫_ℂ).re := by
  have hd := s.smul_add_hodgeStar_mem_selfDualForms (o := o) (b := b) d♯[θ, x]
  have hq := (real_inner_comm _ _).trans
    (s.inner_twoFormEquiv_symm_quadraticTwoFormPolarBundle b♯[β, x] (ψ x) (testSpinor s ψ f β x))
  rw [curvatureRow_apply, inner_sub_right, hq,
    re_inner_testSpinor_cliffordRestriction s f hψ₀ hβ hβ, ← cliffordRestriction_selfDualPart,
    re_inner_testSpinor_cliffordRestriction s f hψ₀ hβ hd, real_inner_self_eq_norm_sq]
  ring

variable [T2Space B] [SigmaCompactSpace B] [ContinuousFiberNorm EB (fun x : B ↦ TangentSpace IB x)]
  [IsContMDiffRiemannianBundle IB ∞ EB (fun x : B ↦ TangentSpace IB x)]
  [ContMDiffFiberBundle ∞ SpinC s.P IB IC]
  (hs : ContMDiff (IB.prod IC) (IB.prod IO) ∞
    (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal) s.frameFiber))
  {A' : SmoothForm (IB.prod (𝓡 1))
    (ManifoldTotalSpace Circle (spinCDetCircleBundle 4 hpos s.P)) (EuclideanSpace ℝ (Fin 1)) 1}

-- The Levi-Civita connection is defined for a continuous metric, which the smooth one is.
local instance instIsContinuousRiemannianBundleTangentSpaceCokernel :
    IsContinuousRiemannianBundle EB (fun x : B ↦ TangentSpace IB x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := IB) (n := ∞) (F := EB) (V := fun x : B ↦ TangentSpace IB x)

/-- The `Spinᶜ` connection `∇_A` on `W⁺`, over the Levi-Civita connection. -/
local notation "∇⁺" => AssociatedBundle.covariantDerivative (F := o.HalfSpinModel hQ b ρ hρ 1)
  (SpinCStructure.connectionForm s hs (CovariantDerivative.orthonormalFrameConnectionForm
    (EuclideanSpace ℝ (Fin 4)) (leviCivitaConnection IB B)
      (isMetricCompatible_leviCivitaConnection IB)) A')

/-- The chiral Dirac operator `D_A⁺ : Γ(W⁺) → Γ(W⁻)`, over the Levi-Civita connection. -/
local notation "D⁺" => SpinCStructure.halfSpinorDiracOperator o hQ b ρ hρ s hs A'
  (leviCivitaConnection IB B) (Eq.refl (-(1 : ℂ))) (isMetricCompatible_leviCivitaConnection IB)

/-- The chiral Dirac operator `D_A⁻ : Γ(W⁻) → Γ(W⁺)`, over the Levi-Civita connection. -/
local notation "D⁻" => SpinCStructure.halfSpinorDiracOperator o hQ b ρ hρ s hs A'
  (leviCivitaConnection IB B) (Eq.symm (neg_neg (1 : ℂ)))
    (isMetricCompatible_leviCivitaConnection IB)

/-- Clifford multiplication `c(v) : W⁺ → W⁻` at `x`. -/
local notation "c⁺[" x "]" => SpinCStructure.cliffordMul s o hQ b ρ hρ (Eq.refl (-(1 : ℂ))) x

/-- The metric dual `θ♯` of a smooth one-form. -/
local notation:max θ "♯" => RoughForm.metricDual (Subtype.val θ)

/-! ### The pointwise estimate -/

omit [T2Space B] [SigmaCompactSpace B] [ContMDiffFiberBundle ∞ SpinC s.P IB IC] in
include hs in
/-- The test spinor of smooth data is smooth. -/
private theorem contMDiff_testSpinor {ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y}
    (hψ : Smooth[1] ψ) (hψ₀ : ∀ x, ψ x ≠ 0) {f : B → ℝ} (hf : ContMDiff IB 𝓘(ℝ) ∞ f)
    (β : SmoothForm IB B ℝ 2) : Smooth[1] (testSpinor s ψ f β) :=
  (s.contMDiff_inv_norm_sq_halfSpinorBundle hψ hψ₀).smul_section
    (((contMDiff_const.mul hf).smul_section
      (s.contMDiff_I_smul_halfSpinorBundle hψ)).sub_section
      ((s.contMDiff_cliffordRestriction_alternatingFormEquiv_symm hs β hψ).const_smul_section
        (a := (2 : ℝ)⁻¹)))

/-- **The pointwise estimate.** Let `c(θ♯) (i ψ) = χ` and let `φ` be the test spinor of `(f, β)`. At
a point `x` where `|ψ|² ≥ m > 0` and `‖∇_(A, v) ψ‖ ≤ κ ‖v‖` for every tangent vector `v`, the
pairing of `(f, β, χ)` with the gauge-fixed linearization on `(θ, φ)` is at least

`(1 / 2 - 3 κ / m) (4 f² + ‖β‖² / 2 + ‖χ‖²) + Re⟪D_A⁺ φ, χ⟫ - Re⟪φ, D_A⁻ χ⟫`. -/
private theorem pointwise_pairing_estimate (hA' : IsConnectionForm A')
    {ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y} {x : B}
    (hψ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1))
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ 1) y (ψ y)) x) {m κ : ℝ} (hm₀ : 0 < m)
    (hm : m ≤ ‖ψ x‖ ^ 2) (hκ : ∀ v, ‖(∇⁺) ψ x v‖ ≤ κ * ‖v‖) (f : B → ℝ) {β : SmoothForm IB B ℝ 2}
    (hβ : b♯[β, x] ∈ s.selfDualForms o b x) {χ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ (-1) y}
    {θ : SmoothForm IB B ℝ 1} (hθ : ∀ y, c⁺[y] (θ♯ y) (Complex.I • ψ y) = χ y) :
    (1 / 2 - 3 * κ / m) * (4 * f x ^ 2 + ‖b♯[β, x]‖ ^ 2 / 2 + ‖χ x‖ ^ 2) +
        ((⟪(D⁺) (testSpinor s ψ f β) x, χ x⟫_ℂ).re -
          (⟪testSpinor s ψ f β x, (D⁻) χ x⟫_ℂ).re) ≤
      f x * (s.gaugeFixedLinearization hs A' ψ (θ, testSpinor s ψ f β) x).1 +
        ⟪b♯[β, x], (s.gaugeFixedLinearization hs A' ψ (θ, testSpinor s ψ f β) x).2.1⟫_ℝ +
          (⟪χ x, (s.gaugeFixedLinearization hs A' ψ (θ, testSpinor s ψ f β) x).2.2⟫_ℂ).re := by
  have hψ₀ : ψ x ≠ 0 := fun h ↦ (hm₀.trans_le hm).ne' (by simp [h])
  have hκ₀ := s.nonneg_of_forall_norm_covariantDerivative_le hs hκ
  have hE := s.abs_re_inner_halfSpinorDiracOperator_cliffordMul_I_smul_sub_le hs hA' θ hψ hκ
    (testSpinor s ψ f β x)
  simp only [funext hθ, re_inner_I_smul_testSpinor s f β hψ₀] at hE
  -- The zeroth-order term of the Dirac row is `χ / 2`.
  have hD : (⟪χ x, s.diracRow hs A' ψ (θ, testSpinor s ψ f β) x⟫_ℂ).re =
      (⟪(D⁺) (testSpinor s ψ f β) x, χ x⟫_ℂ).re + ‖χ x‖ ^ 2 / 2 := by
    have h : (Complex.I / 2) • c⁺[x] (θ♯ x) (ψ x) = ((2⁻¹ : ℝ) : ℂ) • χ x := by
      rw [← hθ x, _root_.map_smul, smul_smul]
      congr 1
      push_cast
      ring
    have h' : (⟪χ x, χ x⟫_ℂ).re = ‖χ x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
    rw [diracRow_apply, h, inner_add_right, inner_smul_right, Complex.add_re, Complex.re_ofReal_mul,
      h']
    congr 1
    · exact inner_re_symm (𝕜 := ℂ) _ _
    · ring
  have hχ : ‖χ x‖ = ‖θ♯ x‖ * ‖ψ x‖ := by
    rw [← hθ x, norm_cliffordMul, norm_smul, Complex.norm_I, one_mul]
  have hφ := norm_sq_mul_norm_testSpinor_sq s f hψ₀ hβ
  -- The error is at most `(3 κ / m) (4 f² + ‖β‖² / 2 + ‖χ‖²)`.
  have hE' : 6 * κ * (‖θ♯ x‖ * ‖testSpinor s ψ f β x‖) ≤
      3 * κ / m * (4 * f x ^ 2 + ‖b♯[β, x]‖ ^ 2 / 2 + ‖χ x‖ ^ 2) := by
    rw [← hφ, hχ, div_mul_eq_mul_div, le_div_iff₀ hm₀]
    calc _ = 3 * κ * (m * (2 * ‖θ♯ x‖ * ‖testSpinor s ψ f β x‖)) := by ring
      _ ≤ 3 * κ * (‖ψ x‖ ^ 2 * (‖θ♯ x‖ ^ 2 + ‖testSpinor s ψ f β x‖ ^ 2)) := by
          gcongr
          exact two_mul_le_add_sq _ _
      _ = _ := by ring
  simp only [gaugeFixedLinearization_apply, SeibergWitten.gaugeAdjoint_apply]
  rw [re_inner_I_smul_testSpinor s f β hψ₀, inner_curvatureRow_testSpinor s f hψ₀ hβ θ, hD]
  linarith [(abs_le.1 (hE.trans hE')).2, sq_nonneg ‖b♯[β, x]‖]

/-! ### The estimate and the cokernel on a closed manifold -/

variable [IB.Boundaryless] [CompactSpace B] [MeasurableSpace B] [BorelSpace B]

omit [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EB)] [T2Space B] [SigmaCompactSpace B]
  [ContinuousFiberNorm EB (fun x : B ↦ TangentSpace IB x)] [IB.Boundaryless] [CompactSpace B]
  [MeasurableSpace B] [BorelSpace B] in
/-- The squared norm of a smooth two-form, read as a field of two-vectors, is continuous. -/
private theorem continuous_norm_alternatingFormEquiv_symm_sq (β : SmoothForm IB B ℝ 2) :
    Continuous fun x ↦ ‖b♯[β, x]‖ ^ 2 := by
  have hβ : IsSmoothForm IB 0 β.val := β.isSmoothForm.of_le (by simp)
  exact (hβ.continuous_alternatingFormInner hβ).congr fun x ↦ by
    rw [alternatingFormInner_apply, real_inner_self_eq_norm_sq]

omit [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EB)] [T2Space B] [SigmaCompactSpace B]
  [ContinuousFiberNorm EB (fun x : B ↦ TangentSpace IB x)] [IB.Boundaryless] [CompactSpace B]
  [MeasurableSpace B] [BorelSpace B] [ContMDiffFiberBundle ∞ SpinC s.P IB IC] in
/-- The function `4 f² + ‖β‖² / 2 + ‖χ‖²` of a smooth triple is continuous. -/
private theorem continuous_norm_sq_triple {f : B → ℝ} (hf : ContMDiff IB 𝓘(ℝ) ∞ f)
    (β : SmoothForm IB B ℝ 2) {χ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ (-1) y}
    (hχ : Smooth[-1] χ) : Continuous fun x ↦ 4 * f x ^ 2 + ‖b♯[β, x]‖ ^ 2 / 2 + ‖χ x‖ ^ 2 :=
  ((continuous_const.mul (hf.continuous.pow 2)).add
    ((continuous_norm_alternatingFormEquiv_symm_sq β).div_const 2)).add
      (s.continuous_norm_sq_halfSpinorBundle hχ)

omit [IB.Boundaryless] in
/-- The pairing of a smooth triple with the linearization on its test variation is integrable. -/
private theorem integrable_inner_gaugeFixedLinearization (hA' : IsConnectionForm A')
    {ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y} (hψ : Smooth[1] ψ) (hψ₀ : ∀ x, ψ x ≠ 0)
    {f : B → ℝ} (hf : ContMDiff IB 𝓘(ℝ) ∞ f) {β : SmoothForm IB B ℝ 2}
    (hβ : ∀ x, b♯[β, x] ∈ s.selfDualForms o b x)
    {χ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ (-1) y} (hχ : Smooth[-1] χ) (θ : SmoothForm IB B ℝ 1) :
    Integrable (fun x ↦ f x * (s.gaugeFixedLinearization hs A' ψ (θ, testSpinor s ψ f β) x).1 +
      ⟪b♯[β, x], (s.gaugeFixedLinearization hs A' ψ (θ, testSpinor s ψ f β) x).2.1⟫_ℝ +
        (⟪χ x, (s.gaugeFixedLinearization hs A' ψ (θ, testSpinor s ψ f β) x).2.2⟫_ℂ).re)
      (riemannianVolume IB B) := by
  have hφ := contMDiff_testSpinor s hs hψ hψ₀ hf β
  simp only [gaugeFixedLinearization_apply, SeibergWitten.gaugeAdjoint_apply,
    re_inner_I_smul_testSpinor s f β (hψ₀ _), inner_curvatureRow_testSpinor s f (hψ₀ _) (hβ _) θ]
  have hdiv : Continuous (Manifold.divergence IB θ♯) :=
    Manifold.continuous_divergence (θ.contMDiff_metricDual.of_le (by simp))
  exact (((hf.continuous.mul ((continuous_const.mul hdiv).add
    (continuous_const.mul hf.continuous))).add
      (((continuous_norm_alternatingFormEquiv_symm_sq β).div_const 2).sub
        (s.continuous_re_inner_halfSpinorBundle hφ
          (s.contMDiff_cliffordRestriction_alternatingFormEquiv_symm hs
            (mextDerivₗ IB 1 θ) hψ)))).add
            (s.continuous_re_inner_halfSpinorBundle hχ
              (s.contMDiff_diracRow hs hA' θ hψ hφ))).integrable_of_compactSpace

/-- **The dual `L²` estimate for the gauge-fixed linearized Seiberg–Witten equations.** On a closed
Riemannian four-manifold let `ψ` be a smooth positive spinor with `|ψ|² ≥ m > 0` and
`|∇_(A, v) ψ| ≤ κ |v|` for every tangent vector `v`. For every smooth function `f`, smooth self-dual
two-form `β` and smooth negative spinor `χ` there is a smooth variation `(θ, φ)` with

`|ψ|² (|θ♯|² + |φ|²) = 4 f² + |β|² / 2 + |χ|²`,

on which the `L²` pairing of `(f, β, χ)` with the gauge-fixed linearization at `(A, ψ)` is at least

`(1 / 2 - 3 κ / m) ∫ (4 f² + |β|² / 2 + |χ|²)`.

The pair `(A, ψ)` need not solve any equation. -/
theorem exists_mul_integral_norm_sq_le_integral_inner_gaugeFixedLinearization
    (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2) (hA' : IsConnectionForm A')
    {ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y} (hψ : Smooth[1] ψ) {m κ : ℝ} (hm₀ : 0 < m)
    (hm : ∀ x, m ≤ ‖ψ x‖ ^ 2) (hκ : ∀ x v, ‖(∇⁺) ψ x v‖ ≤ κ * ‖v‖)
    {f : B → ℝ} (hf : ContMDiff IB 𝓘(ℝ) ∞ f) {β : SmoothForm IB B ℝ 2}
    (hβ : ∀ x, b♯[β, x] ∈ s.selfDualForms o b x)
    {χ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ (-1) y} (hχ : Smooth[-1] χ) :
    ∃ (θ : SmoothForm IB B ℝ 1) (φ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y), (Smooth[1] φ) ∧
      (∀ x, ‖ψ x‖ ^ 2 * (‖θ♯ x‖ ^ 2 + ‖φ x‖ ^ 2) =
        4 * f x ^ 2 + ‖b♯[β, x]‖ ^ 2 / 2 + ‖χ x‖ ^ 2) ∧
      (1 / 2 - 3 * κ / m) * ∫ x, (4 * f x ^ 2 + ‖b♯[β, x]‖ ^ 2 / 2 + ‖χ x‖ ^ 2)
          ∂riemannianVolume IB B ≤
        ∫ x, (f x * (s.gaugeFixedLinearization hs A' ψ (θ, φ) x).1 +
          ⟪b♯[β, x], (s.gaugeFixedLinearization hs A' ψ (θ, φ) x).2.1⟫_ℝ +
            (⟪χ x, (s.gaugeFixedLinearization hs A' ψ (θ, φ) x).2.2⟫_ℂ).re)
          ∂riemannianVolume IB B := by
  have hψ₀ (x : B) : ψ x ≠ 0 := fun h ↦ (hm₀.trans_le (hm x)).ne' (by simp [h])
  obtain ⟨θ, hθ⟩ := s.exists_forall_cliffordMul_metricDual_eq hs (Eq.refl (-(1 : ℂ)))
    (by rwa [← positiveHalfSpinors_eq_eigenspace]) (s.contMDiff_I_smul_halfSpinorBundle hψ)
    (fun x ↦ smul_ne_zero Complex.I_ne_zero (hψ₀ x)) hχ
  have hφ := contMDiff_testSpinor s hs hψ hψ₀ hf β
  refine ⟨θ, testSpinor s ψ f β, hφ, fun x ↦ ?_, ?_⟩
  · rw [mul_add, norm_sq_mul_norm_testSpinor_sq s f (hψ₀ x) (hβ x), ← hθ x, norm_cliffordMul,
      norm_smul, Complex.norm_I]
    ring
  have hD := s.integrable_re_inner_halfSpinorDiracOperator_left hs A' rfl hA' hφ hχ
  have hD' := s.integrable_re_inner_halfSpinorDiracOperator_right hs A' (neg_neg (1 : ℂ)).symm hA'
    hφ hχ
  have hT := hD.sub' hD'
  have hN := (continuous_norm_sq_triple s hf β hχ).integrable_of_compactSpace
    (μ := riemannianVolume IB B)
  have h := integral_mono ((hN.const_mul (1 / 2 - 3 * κ / m)).add hT)
    (integrable_inner_gaugeFixedLinearization s hs hA' hψ hψ₀ hf hβ hχ θ) fun x ↦
      pointwise_pairing_estimate s hs hA' ((hψ x).mdifferentiableAt (by simp)) hm₀ (hm x) (hκ x) f
        (hβ x) hθ
  rwa [integral_add' (hN.const_mul _) hT, integral_sub hD hD',
    s.integral_re_inner_halfSpinorDiracOperator_left_eq_right_of_compactSpace hs A' rfl hA' hφ hχ,
    sub_self, add_zero, integral_const_mul] at h

/-- **The smooth `L²`-orthogonal complement of the image vanishes at a large spinor.** On a closed
Riemannian four-manifold let `ψ` be a smooth positive spinor with `|ψ|² ≥ m` and
`|∇_(A, v) ψ| ≤ κ |v|`, where `6 κ < m`. If a smooth function `f`, a smooth self-dual two-form `β`
and a smooth negative spinor `χ` are together `L²`-orthogonal to the gauge-fixed linearization at
`(A, ψ)` of every smooth variation `(θ, φ)`, then they all vanish. -/
theorem eq_zero_of_forall_integral_inner_gaugeFixedLinearization_eq_zero
    (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2) (hA' : IsConnectionForm A')
    {ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y} (hψ : Smooth[1] ψ) {m κ : ℝ}
    (hm : ∀ x, m ≤ ‖ψ x‖ ^ 2) (hκ : ∀ x v, ‖(∇⁺) ψ x v‖ ≤ κ * ‖v‖) (hκm : 6 * κ < m)
    {f : B → ℝ} (hf : ContMDiff IB 𝓘(ℝ) ∞ f) {β : SmoothForm IB B ℝ 2}
    (hβ : ∀ x, b♯[β, x] ∈ s.selfDualForms o b x)
    {χ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ (-1) y} (hχ : Smooth[-1] χ)
    (horth : ∀ (θ : SmoothForm IB B ℝ 1) (φ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y),
      (Smooth[1] φ) →
        ∫ x, (f x * (s.gaugeFixedLinearization hs A' ψ (θ, φ) x).1 +
          ⟪b♯[β, x], (s.gaugeFixedLinearization hs A' ψ (θ, φ) x).2.1⟫_ℝ +
            (⟪χ x, (s.gaugeFixedLinearization hs A' ψ (θ, φ) x).2.2⟫_ℂ).re)
          ∂riemannianVolume IB B = 0) :
    f = 0 ∧ β = 0 ∧ χ = 0 := by
  cases isEmpty_or_nonempty B with
  | inl _ =>
    exact ⟨Subsingleton.elim _ _, Subtype.ext (Subsingleton.elim _ _), Subsingleton.elim _ _⟩
  | inr hB =>
  have hκ₀ := s.nonneg_of_forall_norm_covariantDerivative_le hs (hκ hB.some)
  have hm₀ : 0 < m := by linarith
  obtain ⟨θ, φ, hφ, -, hle⟩ :=
    s.exists_mul_integral_norm_sq_le_integral_inner_gaugeFixedLinearization hs h₂ hA' hψ hm₀ hm hκ
      hf hβ hχ
  rw [horth θ φ hφ] at hle
  have hc : 0 < 1 / 2 - 3 * κ / m := by
    rw [sub_pos, div_lt_iff₀ hm₀]
    linarith
  have hN := continuous_norm_sq_triple s hf β hχ
  have hN₀ : 0 ≤ fun x ↦ 4 * f x ^ 2 + ‖b♯[β, x]‖ ^ 2 / 2 + ‖χ x‖ ^ 2 := fun x ↦ by positivity
  have hint := le_antisymm (nonpos_of_mul_nonpos_right hle hc) (integral_nonneg hN₀)
  have := isOpenPosMeasure_riemannianVolume (I := IB) (M := B)
  have hN₁ := (hN.ae_eq_iff_eq (riemannianVolume IB B) continuous_const).1
    ((integral_eq_zero_iff_of_nonneg hN₀ hN.integrable_of_compactSpace).1 hint)
  have h (x : B) : f x = 0 ∧ b♯[β, x] = 0 ∧ χ x = 0 := by
    have hx : 4 * f x ^ 2 + ‖b♯[β, x]‖ ^ 2 / 2 + ‖χ x‖ ^ 2 = 0 := congrFun hN₁ x
    refine ⟨sq_eq_zero_iff.1 ?_, norm_eq_zero.1 (sq_eq_zero_iff.1 ?_),
      norm_eq_zero.1 (sq_eq_zero_iff.1 ?_)⟩ <;>
    nlinarith [sq_nonneg (f x), sq_nonneg ‖b♯[β, x]‖, sq_nonneg ‖χ x‖]
  exact ⟨funext fun x ↦ (h x).1,
    Subtype.ext (funext fun x ↦ (LinearEquiv.map_eq_zero_iff _).1 (h x).2.1),
    funext fun x ↦ (h x).2.2⟩

/-- **The smooth `L²`-orthogonal complement of the image at `√r u` vanishes for large `r`.** Let
`u` be a nowhere-vanishing smooth positive spinor on a closed Riemannian four-manifold. For every
sufficiently large `r`, a smooth function `f`, a smooth self-dual two-form `β` and a smooth negative
spinor `χ` that are together `L²`-orthogonal to the gauge-fixed linearization at `(A, √r u)` of
every smooth variation all vanish. -/
theorem exists_forall_eq_zero_of_forall_integral_inner_gaugeFixedLinearization_sqrt_smul_eq_zero
    (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2) (hA' : IsConnectionForm A')
    {u : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y} (hu : Smooth[1] u) (hu₀ : ∀ x, u x ≠ 0) :
    ∃ R, ∀ r ≥ R, ∀ (f : B → ℝ) (β : SmoothForm IB B ℝ 2)
      (χ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ (-1) y), ContMDiff IB 𝓘(ℝ) ∞ f →
      (∀ x, b♯[β, x] ∈ s.selfDualForms o b x) → (Smooth[-1] χ) →
      (∀ (θ : SmoothForm IB B ℝ 1) (φ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y), (Smooth[1] φ) →
        ∫ x, (f x * (s.gaugeFixedLinearization hs A' (√r • u) (θ, φ) x).1 +
          ⟪b♯[β, x], (s.gaugeFixedLinearization hs A' (√r • u) (θ, φ) x).2.1⟫_ℝ +
            (⟪χ x, (s.gaugeFixedLinearization hs A' (√r • u) (θ, φ) x).2.2⟫_ℂ).re)
          ∂riemannianVolume IB B = 0) →
      f = 0 ∧ β = 0 ∧ χ = 0 := by
  obtain ⟨m, hm₀, K, hmK⟩ :=
    s.exists_forall_le_norm_sqrt_smul_sq_and_norm_covariantDerivative_sqrt_smul_le hs hA' hu hu₀
  refine ⟨max 1 ((6 * K / m + 1) ^ 2), fun r hr f β χ hf hβ hχ horth ↦ ?_⟩
  have hr₀ : 0 < r := zero_lt_one.trans_le ((le_max_left _ _).trans hr)
  have hsqrt : 6 * K / m + 1 ≤ √r := Real.le_sqrt_of_sq_le ((le_max_right _ _).trans hr)
  refine s.eq_zero_of_forall_integral_inner_gaugeFixedLinearization_eq_zero hs h₂ hA'
    (hu.const_smul_section (a := √r)) (hmK r hr₀.le).1 (hmK r hr₀.le).2 ?_ hf hβ
      hχ horth
  have h : 6 * K < √r * m := (div_lt_iff₀ hm₀).1 (by linarith)
  calc 6 * (√r * K) = √r * (6 * K) := by ring
    _ < √r * (√r * m) := mul_lt_mul_of_pos_left h (Real.sqrt_pos.2 hr₀)
    _ = r * m := by rw [← mul_assoc, Real.mul_self_sqrt hr₀.le]

end TauCeti.SpinCStructure
