/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Dirac.Energy
public import TauCeti.Geometry.Manifold.Riemannian.SelfDual.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Interior
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.TopForm
import TauCeti.Geometry.Manifold.Riemannian.SelfDual.Contraction.Volume

/-!
# The integrated energy identity of the unperturbed Seiberg–Witten equations on a product

Let `M` be an oriented Riemannian four-manifold without boundary with a parallel unit vector field
`T`; on a product `S¹ × Y` with the product metric, `T = ∂ₛ`. Let `V` be a Clifford module bundle
over `M` with a metric connection `∇` compatible with Clifford multiplication `c` and with the
Levi-Civita connection. Its Dirac operator splits as `D = c(T) ∇_T + B_T`, with `B_T` the
transverse Dirac operator. Let `J` be a field of endomorphisms of `V`, such as multiplication by `i`
on the spinor bundle of a `Spinᶜ` structure, let `F` be a smooth real two-form and let `σ` be a
section of `V` with

`R(T, v) σ = (1 / 2) F(T, v) J σ` for every tangent vector `v`,

where `R` is the curvature of `∇`. This is the curvature along `T` of the spin connection of a
unitary connection `A` on the determinant line of a `Spinᶜ` structure, with `F_A = i F`: the
curvature of that connection is `ρ(R_LC) + F_A / 2`, with `ρ` the spin representation, and the
Riemann curvature `R_LC(T, ·)` vanishes since `T` is parallel
(`TauCeti.SpinCStructure.`
`curvatureTensor_halfSpinorBundle_eq_circleCurvature_smul_of_cov_eq_zero`).
The connection `A` is arbitrary. In particular the determinant line need not have a reference
connection whose curvature vanishes along `T`; on `S¹ × Y` such a reference exists only when the
line is pulled back from `Y`, the case in which there is nothing to exclude.

The curvature equation `F_A⁺ = q(σ)` reads `F⁺ = q(σ)` with `F⁺ = (F + ⋆F) / 2`. The quadratic map
`q` is characterized by `⟨q(σ), ω⟩ = ⟪σ, c₂(ω) J σ⟫ / 4`
(`TauCeti.SeibergWitten.inner_quadraticTwoForm_eq_re_inner`), and `c₂(ds ∧ v♭) = c(T) c(v)` for `v`
orthogonal to `T`, where `ds = ⟪T, ·⟫`. The self-dual parts of the two-forms `ds ∧ v♭` with `v ⊥ T`
are all the self-dual two-forms, so for the self-dual forms `F⁺` and `q(σ)` the curvature equation
is equivalent to

`⟪σ, c(T) c(v) J σ⟫ = 4 ⟨ds ∧ v♭, F⁺⟩` for every `v ⊥ T`,

which is the form of the curvature equation used here.

This file combines the energy identity of the split Dirac operator
(`CovariantDerivative.IsMetricCompatible.integral_norm_diracOperator_sq_eq_sum_curvatureTensor`)
with the integrated energy identity of a two-form split along `T`
(`TauCeti.SmoothForm.two_mul_integral_sum_apply_mul_eq`): by the curvature equation, the curvature
term of the former is `2 ∑ᵢ F(T, eᵢ) ⟨ds ∧ eᵢ♭, F⁺⟩`. For every compactly supported
smooth section `σ` satisfying the curvature equation with a compactly supported smooth two-form
`F`,

`∫ ‖D σ‖² = ∫ ‖∇_T σ‖² + ∫ ‖B_T σ‖² + ∫ |ι_T F|² + (∫_M F ∧ F) / 2`

(`TauCeti.SeibergWitten.integral_norm_diracOperator_sq_eq_add_integralTopForm_wedge`). For a
solution of the unperturbed Seiberg–Witten equations `D σ = 0` as well, and the left side
vanishes. So if `∫_M F ∧ F ≥ 0`, then `ι_T F = 0` and `∫_M F ∧ F = 0`
(`TauCeti.SeibergWitten.`
`interior_eq_zero_and_integralTopForm_wedge_eq_zero_of_diracOperator_eq_zero`, from
`TauCeti.SmoothForm.`
`interior_eq_zero_and_integralTopForm_wedge_eq_zero_of_integral_add_nonpos`). When `F` is the
curvature of a connection on the determinant line `L` over a closed manifold, `[F] = -2π c₁(L)`,
so `(∫_M F ∧ F) / 2 = 2π² ⟨c₁(L)², [M]⟩`, and this is the identity
`0 = ‖∇_T ψ‖² + ‖B_A ψ‖² + ‖ι_T F_A‖² + 2π² ⟨c₁(L)², [M]⟩` for unperturbed solutions on `S¹ × Y`.

## Main results

* `TauCeti.SeibergWitten.integral_norm_diracOperator_sq_eq_add_integralTopForm_wedge`: the
  integrated energy identity.
* `TauCeti.SeibergWitten.`
  `interior_eq_zero_and_integralTopForm_wedge_eq_zero_of_diracOperator_eq_zero`: for a solution
  of the Dirac equation with `∫_M F ∧ F ≥ 0`, `ι_T F = 0` and `∫_M F ∧ F = 0`.

## References

* S. Baldridge, *Seiberg–Witten invariants, orbifolds, and circle actions*, Trans. Amer. Math.
  Soc. 355 (2003), 1669–1697, Theorem 15.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §5.2.
-/

public section

noncomputable section

open MeasureTheory Bundle CovariantDerivative TauCeti.Manifold
open scoped ContDiff Manifold RealInnerProductSpace Topology

namespace TauCeti.SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {V : M → Type*} [TopologicalSpace (TotalSpace G V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle G V] [VectorBundle ℝ G V]
  {c : Π x : M, TangentSpace I x →L[ℝ] V x →L[ℝ] V x} {T : Π x : M, TangentSpace I x}
  {J : Π x : M, V x →L[ℝ] V x}
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

section Integral

variable [FiniteDimensional ℝ G] [ContMDiffVectorBundle ∞ G V I]
  [IsContMDiffRiemannianBundle I ∞ G V] [T2Space M] [I.Boundaryless] [SigmaCompactSpace M]
  [MeasurableSpace M] [BorelSpace M]
  {cov : _root_.CovariantDerivative I G V} [ContMDiffCovariantDerivative cov ∞]
  (hc : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] G →L[ℝ] G)) ∞
    (fun x ↦ TotalSpace.mk' (E →L[ℝ] G →L[ℝ] G)
      (E := fun y ↦ TangentSpace I y →L[ℝ] V y →L[ℝ] V y) x (c x)))
  (hskew : ∀ x (v : TangentSpace I x) (s t : V x), ⟪c x v s, t⟫ = -⟪s, c x v t⟫)
  (hcomp : ∀ (Y : Π y : M, TangentSpace I y) (τ : Π y : M, V y), CMDiff ∞ (T% Y) →
    CMDiff ∞ (T% τ) → ∀ x u, cov (fun y ↦ c y (Y y) (τ y)) x u =
      c x (leviCivitaConnection I M Y x u) (τ x) + c x (Y x) (cov τ x u))
  (hcov : cov.IsMetricCompatible)
  (hcl : ∀ x (v : TangentSpace I x) (s : V x), c x v (c x v s) = -⟪v, v⟫ • s)
  (hTs : CMDiff ∞ (T% T)) (hTpar : ∀ x, leviCivitaConnection I M T x = 0)
  (hT1 : ∀ x, ‖T x‖ = 1)
  {σ : Π y : M, V y} (hσ : CMDiff ∞ (T% σ)) (hσc : IsCompact (closure {x | σ x ≠ 0}))
  (o : Manifold.Orientation I M (Fin (2 + 2))) {F : SmoothForm I M ℝ 2}
  (hF : F ∈ compactlySupportedForms I M 2)
  (hR : ∀ x (v : TangentSpace I x),
    cov.curvatureTensor x (T x) v (σ x) = (2⁻¹ * F.val x ![T x, v]) • J x (σ x))
  (hq : ∀ x (v : TangentSpace I x), ⟪v, T x⟫ = 0 →
    ⟪σ x, c x (T x) (c x v (J x (σ x)))⟫ = 4 * alternatingFormInner (TangentSpace I x) 2
      ((ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ (0 : Fin 1)
        (innerSL ℝ (T x))).wedge
        (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ (0 : Fin 1)
          (innerSL ℝ v)))
      ((SmoothForm.selfDualPart o F).val x))

local instance diracEnergyIsContinuousRiemannianBundle :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)

omit [IsContMDiffRiemannianBundle I ∞ G V] [I.Boundaryless] in
include hTs hT1 hF hR hq in
/-- **The integrated curvature term.** Under the curvature equation, the curvature term of the
energy identity integrates to `∫ |ι_T F|² + (∫_M F ∧ F) / 2`. -/
private theorem integral_inner_clifford_sum_curvatureTensor_eq {ι : Type*} [Fintype ι]
    (b : ∀ x, OrthonormalBasis ι ℝ (TangentSpace I x)) :
    ∫ x, ⟪σ x, c x (T x) (∑ i, c x (b x i) (cov.curvatureTensor x (T x) (b x i) (σ x)))⟫
        ∂riemannianVolume I M =
      ∫ x, alternatingFormInner (TangentSpace I x) 1 (RoughForm.interior T F.val x)
          (RoughForm.interior T F.val x) ∂riemannianVolume I M +
        integralTopForm o (RoughForm.wedge F.val F.val) / 2 := by
  -- The functional `v ↦ ⟪σ, c(T) c(v) J σ⟫ / 4` on the tangent space.
  let ℓ (x : M) : TangentSpace I x →ₗ[ℝ] ℝ := (4 : ℝ)⁻¹ •
    (innerSL ℝ (σ x) ∘L c x (T x) ∘L (c x).flip (J x (σ x))).toLinearMap
  have hℓ (x : M) (v : TangentSpace I x) :
      ℓ x v = 4⁻¹ * ⟪σ x, c x (T x) (c x v (J x (σ x)))⟫ := by
    simp [ℓ]
  rw [← SmoothForm.two_mul_integral_sum_apply_mul_eq o hT1 hTs hF (ℓ := ℓ)
    (fun x v hv ↦ by rw [hℓ, hq x v hv, inv_mul_cancel_left₀ four_ne_zero]) b, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [hR, hℓ, map_smul, map_sum, inner_sum, real_inner_smul_right, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

include hc hskew hcomp hcov hcl hTs hTpar hT1 hσ hσc hF hR hq

/-- **The integrated energy identity of the unperturbed Seiberg–Witten equations on a product.**
Let `∇` be a Dirac connection on a Clifford module bundle over an oriented Riemannian four-manifold
with a parallel unit field `T`, and let `F` be a compactly supported smooth two-form. Let the
compactly supported smooth section `σ` satisfy `R(T, v) σ = (1 / 2) F(T, v) J σ` for the curvature
`R` of `∇`, as for the spin connection of a connection on the determinant line with real curvature
`F`, and the curvature equation `F⁺ = q(σ)`, in the form
`⟪σ, c(T) c(v) J σ⟫ = 4 ⟨ds ∧ v♭, F⁺⟩` for `v ⊥ T`, where `ds = ⟪T, ·⟫`. Then

`∫ ‖D σ‖² = ∫ ‖∇_T σ‖² + ∫ ‖B_T σ‖² + ∫ |ι_T F|² + (∫_M F ∧ F) / 2`

for the Riemannian volume. -/
theorem integral_norm_diracOperator_sq_eq_add_integralTopForm_wedge :
    ∫ x, ‖cov.diracOperator c σ x‖ ^ 2 ∂riemannianVolume I M =
      ∫ x, ‖cov σ x (T x)‖ ^ 2 ∂riemannianVolume I M +
        ∫ x, ‖cov.transverseDiracOperator c T σ x‖ ^ 2 ∂riemannianVolume I M +
        ∫ x, alternatingFormInner (TangentSpace I x) 1 (RoughForm.interior T F.val x)
          (RoughForm.interior T F.val x) ∂riemannianVolume I M +
        integralTopForm o (RoughForm.wedge F.val F.val) / 2 := by
  rw [IsMetricCompatible.integral_norm_diracOperator_sq_eq_sum_curvatureTensor hc hskew hcomp hcov
      hcl hTs hTpar hT1 hσ hσc fun x ↦ (stdOrthonormalBasis ℝ (TangentSpace I x)).reindex
        (finCongr (TauCeti.finrank_tangentSpace (I := I) x)),
    integral_inner_clifford_sum_curvatureTensor_eq hTs hT1 o hF hR hq]
  ring

/-- **Vanishing from the integrated energy identity.** Under the hypotheses of
`TauCeti.SeibergWitten.integral_norm_diracOperator_sq_eq_add_integralTopForm_wedge`, if moreover
`σ` solves the Dirac equation `D σ = 0` and `∫_M F ∧ F ≥ 0`, then `ι_T F = 0` and
`∫_M F ∧ F = 0`. -/
theorem interior_eq_zero_and_integralTopForm_wedge_eq_zero_of_diracOperator_eq_zero
    (hD : ∀ x, cov.diracOperator c σ x = 0)
    (hpos : 0 ≤ integralTopForm o (RoughForm.wedge F.val F.val)) :
    RoughForm.interior T F.val = 0 ∧ integralTopForm o (RoughForm.wedge F.val F.val) = 0 := by
  -- With `D σ = 0`, the curvature term is `-(∫ ‖∇_T σ‖² + ∫ ‖B_T σ‖²) ≤ 0`.
  have h := integral_norm_diracOperator_sq_eq_add_integralTopForm_wedge hc hskew hcomp hcov hcl
    hTs hTpar hT1 hσ hσc o hF hR hq
  simp only [hD, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    integral_zero] at h
  have h₁ : 0 ≤ ∫ x, ‖cov σ x (T x)‖ ^ 2 ∂riemannianVolume I M :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have h₂ : 0 ≤ ∫ x, ‖cov.transverseDiracOperator c T σ x‖ ^ 2 ∂riemannianVolume I M :=
    integral_nonneg fun _ ↦ sq_nonneg _
  exact SmoothForm.interior_eq_zero_and_integralTopForm_wedge_eq_zero_of_integral_add_nonpos o
    hT1 hTs hF (by linarith) hpos

end Integral

end TauCeti.SeibergWitten
