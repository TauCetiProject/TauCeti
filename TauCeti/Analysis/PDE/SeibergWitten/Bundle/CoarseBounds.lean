/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Clifford.Projection
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Spinor.Dirac.Basic
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Curvature.Central.Circle
public import TauCeti.Geometry.Manifold.Riemannian.SelfDual.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Basic
import TauCeti.Analysis.Normed.Module.Basic
import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Spinor.Metric.Connection
import TauCeti.Analysis.InnerProductSpace.Comass
import TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.TwoFormEquations
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Affine.Circle
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Bound
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian.DifferentialOperator
import TauCeti.Topology.VectorBundle.ContinuousSection
import TauCeti.Topology.VectorBundle.Riemannian.OperatorNorm

/-!
# The coarse bounds for solutions of the large-parameter Seiberg–Witten equations

Let `M` be a closed oriented Riemannian four-manifold with a closed self-dual two-form `ω₀` of norm
`√2`; the symplectic form of a closed symplectic four-manifold is one, for every compatible metric.
Let `s` be a smooth `Spinᶜ` structure on the tangent bundle, with positive half-spinor bundle `W⁺`,
and `A₀` a reference connection on its determinant circle bundle. Taubes studies, for large `r`, the
perturbed Seiberg–Witten equations

`D_A⁺ ψ = 0`,   `F_A⁺ = q(ψ) + F_{A₀}⁺ - (r / 4) ω₀ + μ`

for a connection `A` on the determinant circle bundle and a section `ψ` of `W⁺`, where the forcing
`μ` is bounded independently of `r`. The curvatures are here real two-forms, `F_A` standing for the
curvature `i F_A`.

This file proves the coarse bounds for the solutions
(`TauCeti.SpinCStructure.exists_forall_coarse_bounds_of_halfSpinorDiracOperator_eq_zero`). Let `P_x`
be the Clifford projection of `ω₀` on `W⁺_x`, which for the canonical `Spinᶜ` structure of a
symplectic manifold is the projection to the canonical line. Put `F_a = (F_A - F_{A₀}) / 2` and
`w₊ = max (1 - |P ψ|² / r) 0`. There are constants `C` and `r₀`, depending only on the Riemannian
manifold `M`, `ω₀`, `s`, `A₀` and a bound for `μ` and `d d* μ`, such that for `r ≥ r₀` every
solution satisfies

* `|ψ|² ≤ r + C` and `|ψ - P ψ|² ≤ C w₊ + C / r`;
* `|F_a⁺| ≤ (r / (4 √2)) w₊ + C` and `|F_a⁻| ≤ (r / (4 √2)) (1 + C / √r) w₊ + C`;
* `∫ |r - |ψ|²| ≤ C`.

## The argument

The bounds on `ψ` and on `F_a⁻` are those of
`TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.TwoFormEquations`, for a Riemannian bundle of
Clifford modules with a connection `∇ + a ⊗ J` and the curvature equation
`da + ⋆da = (r / 4) (σ_χ - ω₀) + μ`. They are applied to the spinor bundle `W⁺ ⊕ W⁻` with the
orthogonal sum of the metrics of its summands and the `Spinᶜ` connection of `A₀`
(`TauCeti.SpinCStructure.metricSpinorBundle`, `TauCeti.SpinCStructure.metricSpinorConnection`).

* Two connections on a circle bundle differ by an imaginary one-form, so `A = A₀ + i θ` for a real
  one-form `θ`. The `Spinᶜ` connection of `A` is that of `A₀` plus `a ⊗ i` for `a = θ / 2`, and
  `F_a = da`.
* The spinor is `ψ = √r χ`. The Clifford two-form `σ_χ` of a positive spinor is `4 q(χ)`, so the
  curvature equation is the one above.
* The frames in which the Clifford module is read are those of the points of the principal bundle.

The bound on `F_a⁺` follows from those on `ψ` at each point. The curvature equation expresses `F_a⁺`
through `q(χ)`, `ω₀` and `μ`, and in the frame of a point of the principal bundle over `x` it is the
equation of `TauCeti.SeibergWitten.norm_smul_add_hodgeStar_le`.

## Main results

* `TauCeti.SpinCStructure.exists_forall_coarse_bounds_of_halfSpinorDiracOperator_eq_zero`: the
  coarse bounds, with constants independent of `r` and of the solution.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, §1(d) and Section 2 (Propositions 2.1, 2.3 and 2.4,
  Lemma 2.6).
-/

public section

noncomputable section

open Bundle Manifold Module CliffordAlgebra CliffordAlgebra.spinCGroup MeasureTheory
  TauCeti.CliffordAlgebra TauCeti.PrincipalBundle TauCeti.OrthonormalFrameBundle
  CovariantDerivative
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open scoped ContDiff Manifold InnerProductSpace

/-- The real inner product `Re ⟪·, ·⟫` of the model half-spinors, through which the half-spinor
fibres carry their real inner products. -/
local instance instInnerProductSpaceRealHalfSpinModelCoarseBounds {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]
    {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)} {hQ : ∀ v, Q v = -‖v‖ ^ 2}
    {b : OrthonormalBasis (Fin 4) ℝ V} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
    {hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)} {ε : ℂ} :
    InnerProductSpace ℝ (o.HalfSpinModel hQ b ρ hρ ε) :=
  InnerProductSpace.complexToReal

namespace TauCeti.SpinCStructure

open TauCeti.Manifold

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

/-- The dimension `Fact` makes the oriented four-space finite-dimensional. -/
local instance finiteDimensional_coarseBoundsModel : FiniteDimensional ℝ V :=
  .of_fact_finrank_eq_succ 3

/-! ### Scaling on the fibres -/

section Fibre

variable {X : Type*} [TopologicalSpace X] {F : Type*} {E : X → Type*}
  [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)] (s : SpinCStructure F E 4)

/-- The quadratic map of the curvature equation at `χ = ψ / √r`: `r q(χ) = q(ψ)`. -/
private theorem smul_quadraticTwoForm_inv_sqrt_smul {r : ℝ} (hr : 0 < r) {x : X}
    (ψ : s.halfSpinorBundle o hQ b ρ hρ 1 x) :
    r • s.quadraticTwoForm o hQ b ρ hρ x ((√r)⁻¹ • ψ) = s.quadraticTwoForm o hQ b ρ hρ x ψ := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ) (√r)⁻¹ ψ, quadraticTwoForm_smul, RCLike.norm_ofReal,
    sq_abs, inv_pow, Real.sq_sqrt hr.le, smul_inv_smul₀ hr.ne']

variable [∀ x, Fact (finrank ℝ (E x) = 4)]

/-- The frame of a point `p` carries self-dual two-vectors to self-dual two-vectors of the model. -/
private theorem hodgeStar_map_vectorFrame {x : X} (p : s.P x) {Ω : ⋀[ℝ]^2 (E x)}
    (hΩ : Ω ∈ s.selfDualForms o b x) :
    o.hodgeStar (Fact.out : finrank ℝ V = 4).symm
        (exteriorPower.map 2 (s.vectorFrame b p).toLinearMap Ω) =
      exteriorPower.map 2 (s.vectorFrame b p).toLinearMap Ω := by
  rw [← map_vectorFrame_hodgeStar, (mem_selfDualForms_iff s).1 hΩ]

/-- **The self-dual curvature bound on a fibre.** Let `Ω` be a self-dual two-vector of norm `√2` and
`P` its Clifford projection. If `Z` is self-dual with `2 Z = r q(χ) - (r / 4) Ω + μ`, and
`|χ|² ≤ 1 + K / r` and `|χ - P χ|² ≤ (K / r) w₊ + K / r²` for `w₊ = max (1 - |P χ|²) 0`, then
`|Z| ≤ (r / (4 √2)) w₊ + (K + 1) / (2 √2) + |μ| / 2`. -/
private theorem norm_le_of_two_smul_eq (hW : finrank ℂ (positiveHalfSpinors o ρ) = 2) {x : X}
    {Ω Z μ : ⋀[ℝ]^2 (E x)} (hΩ : Ω ∈ s.selfDualForms o b x) (hΩ₂ : ‖Ω‖ ^ 2 = 2)
    (hZ : Z ∈ s.selfDualForms o b x) (χ : s.halfSpinorBundle o hQ b ρ hρ 1 x) {r K : ℝ}
    (hr : 1 ≤ r) (hχ : ‖χ‖ ^ 2 ≤ 1 + K / r)
    (hβ : ‖χ - s.cliffordProjection o hQ b ρ hρ x Ω χ‖ ^ 2 ≤
      K / r * max (1 - ‖s.cliffordProjection o hQ b ρ hρ x Ω χ‖ ^ 2) 0 + K / r ^ 2)
    (hF : (2 : ℝ) • Z = r • s.quadraticTwoForm o hQ b ρ hρ x χ - (r / 4) • Ω + μ) :
    ‖Z‖ ≤ r / (4 * √2) * max (1 - ‖s.cliffordProjection o hQ b ρ hρ x Ω χ‖ ^ 2) 0 +
      (K + 1) / (2 * √2) + ‖μ‖ / 2 := by
  have hkl : 2 + 2 = finrank ℝ V := (Fact.out : finrank ℝ V = 4).symm
  obtain ⟨p, φ, rfl⟩ := AssociatedBundle.exists_mk χ
  -- Read the two-vectors and the spinor in the frame of `p`.
  set L := exteriorPower.map 2 (s.vectorFrame b p).toLinearMap
  set χ₀ := Orientation.HalfSpinModel.toPositiveHalfSpinors o hQ b ρ hρ φ
  have hL (y : ⋀[ℝ]^2 (E x)) : ‖L y‖ = ‖y‖ :=
    (exteriorPower.norm_map (s.vectorFrame b p).toLinearIsometry y)
  have hLΩ : o.hodgeStar hkl (L Ω) = L Ω := s.hodgeStar_map_vectorFrame p hΩ
  have hLZ : o.hodgeStar hkl (L Z) = L Z := s.hodgeStar_map_vectorFrame p hZ
  have hP : ‖s.cliffordProjection o hQ b ρ hρ x Ω (AssociatedBundle.mk SpinC p φ)‖ =
      ‖SeibergWitten.cliffordProjection o ρ (L Ω) χ₀‖ := by
    rw [cliffordProjection_mk, AssociatedBundle.norm_mk, LinearIsometryEquiv.norm_map]
  have hPβ : ‖AssociatedBundle.mk SpinC p φ -
      s.cliffordProjection o hQ b ρ hρ x Ω (AssociatedBundle.mk SpinC p φ)‖ =
      ‖χ₀ - SeibergWitten.cliffordProjection o ρ (L Ω) χ₀‖ := by
    rw [cliffordProjection_mk, ← AssociatedBundle.mk_sub, AssociatedBundle.norm_mk,
      ← LinearIsometryEquiv.norm_map (Orientation.HalfSpinModel.toPositiveHalfSpinors o hQ b ρ hρ),
      map_sub, LinearIsometryEquiv.apply_symm_apply]
  have hLΩ₂ : ‖L Ω‖ ^ 2 = 2 := by rw [hL, hΩ₂]
  have hφ := SeibergWitten.cliffordProjection_cliffordProjection_apply o ρ hQ hkl hLΩ hLΩ₂ χ₀
  have hβ₀ : SeibergWitten.cliffordProjection o ρ (L Ω)
      (χ₀ - SeibergWitten.cliffordProjection o ρ (L Ω) χ₀) = 0 := by rw [map_sub, hφ, sub_self]
  have hF' : -L Z + o.hodgeStar hkl (-L Z) = (r / 4) • L Ω -
      (SeibergWitten.quadraticTwoForm o ρ hkl (((√r : ℝ) : ℂ) •
        (SeibergWitten.cliffordProjection o ρ (L Ω) χ₀ +
          (χ₀ - SeibergWitten.cliffordProjection o ρ (L Ω) χ₀))) : ⋀[ℝ]^2 V) - L μ := by
    have h := congrArg L hF
    rw [quadraticTwoForm_mk, map_add, map_sub, _root_.map_smul, _root_.map_smul, _root_.map_smul,
      LinearIsometryEquiv.toLinearEquiv_symm, exteriorPower.map_map_symm, two_smul] at h
    rw [add_sub_cancel, SeibergWitten.quadraticTwoForm_sqrt_smul o ρ hkl (by linarith),
      Submodule.coe_smul, map_neg, hLZ, ← neg_add, h]
    abel
  have h := SeibergWitten.norm_smul_add_hodgeStar_le hQ hkl hLΩ hLΩ₂ hφ hβ₀ hρ hW hr
    (by rwa [hP, hPβ] at hβ) (by
      rwa [← SeibergWitten.norm_add_sq_of_cliffordProjection o hρ hφ hβ₀, add_sub_cancel,
        LinearIsometryEquiv.norm_map, ← AssociatedBundle.norm_mk (G := SpinC) p φ]) hF'
  rwa [map_neg, hLZ, ← two_smul ℝ, inv_smul_smul₀ two_ne_zero, norm_neg, hL, hL, ← hP] at h

end Fibre

/-- The two-vector representing a two-form `α` has the norm of `α`. -/
private theorem norm_alternatingFormEquiv_symm_sq {T : Type*} [NormedAddCommGroup T]
    [InnerProductSpace ℝ T] [FiniteDimensional ℝ T] (α : T [⋀^Fin 2]→L[ℝ] ℝ) :
    ‖(alternatingFormEquiv T 2).symm α‖ ^ 2 = alternatingFormInner T 2 α α := by
  rw [alternatingFormInner_apply, real_inner_self_eq_norm_sq]

/-! ### Solutions on a closed four-manifold -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [ContinuousFiberNorm E (fun x : M ↦ TangentSpace I x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ E)]

-- The Levi-Civita connection is defined for a continuous metric, which the smooth one is.
attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

-- The tangent spaces have the dimension of the model space.
local instance fact_finrank_tangentSpace_coarseBounds (x : M) :
    Fact (finrank ℝ (TangentSpace I x) = 4) :=
  ⟨(Fact.out : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ E).symm.trans
    finrank_euclideanSpace_fin⟩

omit [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ E)] in
/-- On a compact manifold the derivatives `∇P` and `∇*∇P` of a smooth field of endomorphisms and the
curvature of a smooth connection are bounded. -/
private theorem exists_norm_hom_le_and_norm_curvatureTensor_le
    {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
    {S : M → Type*} [TopologicalSpace (TotalSpace F' S)]
    [∀ x, NormedAddCommGroup (S x)] [∀ x, InnerProductSpace ℝ (S x)]
    [FiberBundle F' S] [VectorBundle ℝ F' S] [ContMDiffVectorBundle ∞ F' S I]
    [IsContMDiffRiemannianBundle I ∞ F' S]
    (cov : _root_.CovariantDerivative I F' S) [ContMDiffCovariantDerivative cov ∞]
    {P : Π x : M, S x →L[ℝ] S x}
    (hP : ContMDiff I (I.prod 𝓘(ℝ, F' →L[ℝ] F')) ∞
      (fun x ↦ TotalSpace.mk' (F' →L[ℝ] F') (E := fun y ↦ S y →L[ℝ] S y) x (P x))) :
    ∃ c₁ ≥ 0, ∃ c₂ ≥ 0, ∃ C_V ≥ 0, (∀ x, ‖cov.hom cov P x‖ ≤ c₁) ∧
      (∀ x, ‖(cov.hom cov).roughLaplacian (leviCivitaConnection I M) P x‖ ≤ c₂) ∧
      ∀ x (u w : TangentSpace I x) (σ : S x),
        ‖cov.curvatureTensor x u w σ‖ ≤ C_V * ‖u‖ * ‖w‖ * ‖σ‖ := by
  have : IsContinuousRiemannianBundle F' S :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  have : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  obtain ⟨c₁, hc₁, h₁⟩ := isCompact_univ.exists_forall_norm_section_le
    ((cov.hom cov).contMDiff_covariantDerivative (n := ∞)
      (by simpa using hP)).continuous.continuousOn
  obtain ⟨c₂, hc₂, h₂⟩ := isCompact_univ.exists_forall_norm_section_le
    ((cov.hom cov).contMDiff_roughLaplacian (leviCivitaConnection I M) P).continuous.continuousOn
  obtain ⟨C_V, hC_V, h₃⟩ := cov.exists_norm_curvatureTensor_le_of_isCompact isCompact_univ
  exact ⟨c₁, hc₁, c₂, hc₂, C_V, hC_V, fun x ↦ h₁ x (Set.mem_univ x), fun x ↦ h₂ x (Set.mem_univ x),
    fun x ↦ h₃ x (Set.mem_univ x)⟩

variable (s : SpinCStructure E (fun x : M ↦ TangentSpace I x) 4)
  [ContMDiffFiberBundle ∞ SpinC s.P I IC]
  (hs : ContMDiff (I.prod IC) (I.prod IO) ∞
    (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal) s.frameFiber))
  {A₀ : SmoothForm (I.prod (𝓡 1))
    (ManifoldTotalSpace Circle (spinCDetCircleBundle 4 hpos s.P)) (EuclideanSpace ℝ (Fin 1)) 1}
  (oX : Manifold.Orientation I M (Fin (2 + 2))) {ω₀ : SmoothForm I M ℝ 2}

/-- The chiral Dirac operator `D_A⁺`, over the Levi-Civita connection. -/
local notation "D⁺[" A "]" => SpinCStructure.halfSpinorDiracOperator o hQ b ρ hρ s hs A
  (leviCivitaConnection I M) rfl (isMetricCompatible_leviCivitaConnection I)

/-- The two-vector `Ω_x` representing `ω₀` at `x`. -/
local notation "Ω[" x "]" =>
  LinearEquiv.symm (alternatingFormEquiv (TangentSpace I x) 2) (Subtype.val ω₀ x)

/-- The Clifford projection `P_x(ω₀)` of the positive half-spinors at `x`: the orthogonal projection
of `W⁺_x` to the `2`-eigenspace of the Clifford map of `ω₀`, which is the canonical line when `s` is
the canonical `Spinᶜ` structure. -/
local notation "P[" x "]" => SpinCStructure.cliffordProjection o hQ b ρ hρ s x Ω[x]

/-- **Solutions in normalized form.** For the spinor `χ = ψ / √r` and the real one-form `θ` with
`A = A₀ + i θ`, the Seiberg–Witten equations read `D_A⁺ χ = 0` and
`(dθ)⁺ = r q(χ) - (r / 4) ω₀ + μ`. The forcing is bounded by `Λ`. -/
private structure IsNormalizedSolution (A₀ : SmoothForm (I.prod (𝓡 1))
      (ManifoldTotalSpace Circle (spinCDetCircleBundle 4 hpos s.P)) (EuclideanSpace ℝ (Fin 1)) 1)
    (ω₀ : SmoothForm I M ℝ 2) (Λ r : ℝ) (θ : SmoothForm I M ℝ 1)
    (χ : ∀ x, s.halfSpinorBundle o hQ b ρ hρ 1 x) (μ : SmoothForm I M ℝ 2) : Prop where
  contMDiff : ContMDiff I (I.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1)) ∞
    (fun x ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ 1) x (χ x))
  dirac : ∀ x, D⁺[A₀ + SmoothForm.mpullback _ (ManifoldTotalSpace.contMDiff_proj ∞ Circle _ I (𝓡 1))
    (SmoothForm.mapCoeff realToCircleLieAlgebra θ)] χ x = 0
  curvature : ∀ x, (SmoothForm.selfDualPart oX (mextDerivₗ I 1 θ)).val x =
    r • alternatingFormEquiv (TangentSpace I x) 2 (s.quadraticTwoForm o hQ b ρ hρ x (χ x)) -
      (r / 4) • ω₀.val x + μ.val x
  forcing : ∀ x (u w : TangentSpace I x), |μ.val x ![u, w]| ≤ Λ * ‖u‖ * ‖w‖

omit [Fact (finrank ℝ V = 4)] [CompactSpace M]
  [ContinuousFiberNorm E (fun x : M ↦ TangentSpace I x)]
  [ContMDiffFiberBundle ∞ SpinC s.P I IC] in
/-- The two-vectors representing a self-dual form of `M` are self-dual for `s`. -/
private theorem mem_selfDualForms_symm
    (hoX : ∀ x, s.fiberOrientation (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x =
      oX.orientationAt x) {α : SmoothForm I M ℝ 2} (hα : α ∈ SmoothForm.selfDualForms oX) (x : M) :
    (alternatingFormEquiv (TangentSpace I x) 2).symm (α.val x) ∈ s.selfDualForms o b x := by
  rw [mem_selfDualForms_iff, hoX x]
  exact SmoothForm.hodgeStar_alternatingFormEquiv_symm_of_mem_selfDualForms oX hα x

variable {s hs oX} in
/-- A normalized solution solves the equations of the abstract coarse bounds, on the spinor bundle
with the orthogonal sum metric, for the one-form `θ / 2`. -/
private theorem IsNormalizedSolution.equations {Λ r : ℝ}
    {θ : SmoothForm I M ℝ 1} {χ : ∀ x, s.halfSpinorBundle o hQ b ρ hρ 1 x} {μ : SmoothForm I M ℝ 2}
    (h : s.IsNormalizedSolution (o := o) (hQ := hQ) (b := b) (ρ := ρ) (hρ := hρ) hs oX A₀ ω₀ Λ r
      θ χ μ) :
    (∀ x, ((s.metricSpinorConnection o hQ b ρ hρ hs A₀ (leviCivitaConnection I M)
        (isMetricCompatible_leviCivitaConnection I)).addOneForm (smulRightOneForm ((2 : ℝ)⁻¹ • θ)
          (s.spinorComplexStructure o hQ b ρ hρ I))).diracOperator
        (s.metricCliffordMul o hQ b ρ hρ I) (fun y ↦ s.positiveSpinor o hQ b ρ hρ I y (χ y)) x =
          0) ∧
    ∀ x (u w : TangentSpace I x),
      (mextDerivₗ I 1 ((2 : ℝ)⁻¹ • θ) +
        SmoothForm.hodgeStar oX rfl (mextDerivₗ I 1 ((2 : ℝ)⁻¹ • θ))).val x ![u, w] =
      r / 4 * (cliffordTwoForm (s.metricCliffordMul o hQ b ρ hρ I)
        (s.spinorComplexStructure o hQ b ρ hρ I)
        (fun y ↦ s.positiveSpinor o hQ b ρ hρ I y (χ y)) x u w - ω₀.val x ![u, w]) +
          μ.val x ![u, w] := by
  refine ⟨fun x ↦ ?_, fun x u w ↦ ?_⟩
  · rw [← metricSpinorConnection_add_mpullback_proj_mapCoeff]
    apply metricSpinorBundle_ext <;>
      rw [spinorComponents_diracOperator_metricSpinorConnection_positiveSpinor, h.dirac x,
        map_zero] <;> rfl
  · rw [_root_.map_smul, _root_.map_smul, ← smul_add, ← SmoothForm.selfDualPart_apply,
      h.curvature x, cliffordTwoForm_positiveSpinor]
    simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]
    ring

variable {s hs oX} in
/-- The coarse bound on `F_a⁺` at a point, for a normalized solution whose spinor satisfies the
coarse bounds there. -/
private theorem IsNormalizedSolution.selfDualPart_le (hW : finrank ℂ (positiveHalfSpinors o ρ) = 2)
    (hoX : ∀ x, s.fiberOrientation (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x =
      oX.orientationAt x) (hωsd : ω₀ ∈ SmoothForm.selfDualForms oX)
    (hω₂ : ∀ x, alternatingFormInner (TangentSpace I x) 2 (ω₀.val x) (ω₀.val x) = 2)
    {Λ r K : ℝ} (hΛ : 0 ≤ Λ) (hr : 1 ≤ r) {θ : SmoothForm I M ℝ 1}
    {χ : ∀ x, s.halfSpinorBundle o hQ b ρ hρ 1 x} {μ : SmoothForm I M ℝ 2}
    (h : s.IsNormalizedSolution (o := o) (hQ := hQ) (b := b) (ρ := ρ) (hρ := hρ) hs oX A₀ ω₀ Λ r
      θ χ μ) {x : M} (hχ : ‖χ x‖ ^ 2 ≤ 1 + K / r)
    (hβ : ‖χ x - P[x] (χ x)‖ ^ 2 ≤ K / r * max (1 - ‖P[x] (χ x)‖ ^ 2) 0 + K / r ^ 2) :
    √(alternatingFormInner (TangentSpace I x) 2
        ((SmoothForm.selfDualPart oX (mextDerivₗ I 1 ((2 : ℝ)⁻¹ • θ))).val x)
        ((SmoothForm.selfDualPart oX (mextDerivₗ I 1 ((2 : ℝ)⁻¹ • θ))).val x)) ≤
      r / (4 * √2) * max (1 - ‖P[x] (χ x)‖ ^ 2) 0 + (K + 1) / (2 * √2) + √6 * Λ / 2 := by
  have hnorm (α : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
      √(alternatingFormInner (TangentSpace I x) 2 α α) =
        ‖(alternatingFormEquiv (TangentSpace I x) 2).symm α‖ := by
    rw [← norm_alternatingFormEquiv_symm_sq, Real.sqrt_sq (norm_nonneg _)]
  have hμ := ContinuousAlternatingMap.sqrt_alternatingFormInner_self_le_of_forall_abs_apply_le
    hΛ (h.forcing x)
  rw [(Fact.out : finrank ℝ (TangentSpace I x) = 4), show Nat.choose 4 2 = 6 by decide,
    Nat.cast_ofNat, hnorm] at hμ
  rw [hnorm]
  refine (s.norm_le_of_two_smul_eq hW (s.mem_selfDualForms_symm oX hoX hωsd x) ?_
    (s.mem_selfDualForms_symm oX hoX (SmoothForm.selfDualPart_mem_selfDualForms oX even_two _) x)
    (χ x) hr hχ hβ
    (μ := (alternatingFormEquiv (TangentSpace I x) 2).symm (μ.val x)) ?_).trans (by gcongr)
  · rw [norm_alternatingFormEquiv_symm_sq, hω₂]
  · apply (alternatingFormEquiv (TangentSpace I x) 2).injective
    simp only [_root_.map_smul, map_add, map_sub, LinearEquiv.apply_symm_apply]
    rw [← h.curvature x]
    simp

variable [I.Boundaryless] [MeasurableSpace M] [BorelSpace M]

/-- The coarse bounds on the spinor of a normalized solution, with constants independent of `r` and
of the solution. -/
private theorem exists_forall_spinor_bounds_normalized
    (hW : finrank ℂ (positiveHalfSpinors o ρ) = 2)
    (hoX : ∀ x, s.fiberOrientation (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x =
      oX.orientationAt x)
    (hω : ω₀.IsClosed) (hωsd : ω₀ ∈ SmoothForm.selfDualForms oX)
    (hω₂ : ∀ x, alternatingFormInner (TangentSpace I x) 2 (ω₀.val x) (ω₀.val x) = 2)
    (hA₀ : IsConnectionForm A₀) {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    ∃ K, ∃ r₀ ≥ 1, ∀ r, r₀ ≤ r → ∀ θ χ μ,
      s.IsNormalizedSolution (o := o) (hQ := hQ) (b := b) (ρ := ρ) (hρ := hρ) hs oX A₀ ω₀ Λ r
        θ χ μ →
      (∀ x, ‖χ x‖ ^ 2 ≤ 1 + K / r) ∧
      (∀ x, ‖χ x - P[x] (χ x)‖ ^ 2 ≤ K / r * max (1 - ‖P[x] (χ x)‖ ^ 2) 0 + K / r ^ 2) ∧
      r * ∫ x, |1 - ‖χ x‖ ^ 2| ∂riemannianVolume I M ≤ K := by
  have hLC := isMetricCompatible_leviCivitaConnection I (M := M)
  let p (x : M) : s.P x := Classical.arbitrary _
  have hΩ := s.mem_selfDualForms_symm oX hoX hωsd
  have hΩ₂ (x : M) : ‖Ω[x]‖ ^ 2 = 2 := by rw [norm_alternatingFormEquiv_symm_sq, hω₂]
  have := s.contMDiffCovariantDerivative_metricSpinorConnection (o := o) (hQ := hQ) (b := b)
    (ρ := ρ) (hρ := hρ) hs (leviCivitaConnection I M) hLC hA₀
  have hP := s.contMDiff_spinorProjection (o := o) (hQ := hQ) (b := b) (ρ := ρ) (hρ := hρ) hs ω₀
  obtain ⟨p₁, hp₁, p₂, hp₂, C_V, hC_V₀, hP₁, hP₂, hC_V⟩ :=
    exists_norm_hom_le_and_norm_curvatureTensor_le
      (s.metricSpinorConnection o hQ b ρ hρ hs A₀ (leviCivitaConnection I M) hLC) hP
  set C := 2 * finrank ℝ E * p₁ + p₂ + (8 * C_V + √2 / 2 * (√6 * Λ))
  have : 0 ≤ C := by positivity
  set A := (2 * (C ^ 2 + 8 * C) + 2 * √2 * (√6 * Λ)) * riemannianTotalVolume I M
  obtain ⟨K, hK₁, hK₂, hK₃⟩ : ∃ K, C ^ 2 + 8 * C ≤ K ∧ 64 * (C + 1) ^ 6 ≤ K ∧ A ≤ K :=
    ⟨max (C ^ 2 + 8 * C) (max (64 * (C + 1) ^ 6) A), by simp, by simp, by simp⟩
  refine ⟨K, max 1 (max (32 * C) (C ^ 2 + 8 * C)), le_max_left _ _, fun r hr θ χ μ h ↦ ?_⟩
  obtain ⟨hr₁, hr₂, hr₃⟩ := by simpa only [max_le_iff] using hr
  have hr₀ : 0 < r := zero_lt_one.trans_le hr₁
  obtain ⟨h₁, h₂, -, h₃⟩ := SeibergWitten.coarse_bounds_of_diracOperator_eq_zero o hQ hρ hW oX
      (s.isMetricCompatible_metricSpinorConnection hs (leviCivitaConnection I M) hLC hA₀)
      (isCliffordCompatible_iff _ _ _ |>.1
        (s.isCliffordCompatible_metricSpinorConnection hs A₀ (leviCivitaConnection I M) hLC))
      (s.mdifferentiableAt_metricCliffordMul hs) s.contMDiff_spinorComplexStructure
      (s.hom_metricSpinorConnection_spinorComplexStructure_eq_zero hs A₀ _ hLC)
      (τ := fun x ↦ s.vectorFrame b (p x))
      (fun x ↦ hoX x ▸ s.map_vectorFrame_fiberOrientation (p x))
      (κ := fun x ↦ s.spinorFrame o hQ b ρ hρ I (p x))
      (fun x ↦ s.spinorFrame_metricCliffordMul (p x))
      (fun x ↦ s.spinorFrame_spinorComplexStructure (p x)) hP
      (fun x ↦ s.inner_spinorProjection_left_eq_right fun x ↦ Ω[x])
      (fun x ↦ s.spinorProjection_spinorProjection (hΩ x) (hΩ₂ x))
      (s.spinorProjection_comp_spinorComplexStructure fun x ↦ Ω[x])
      ((SmoothForm.codifferential_eq_zero_iff_mextDeriv_eq_zero_of_mem_selfDualForms oX hωsd).2
        ((SmoothForm.isClosed_iff_mextDerivₗ_eq_zero ω₀).1 hω))
      (Ω := fun x ↦ exteriorPower.map 2 (s.vectorFrame b (p x)).toLinearMap Ω[x])
      (fun x ↦ s.inner_map_vectorFrame_alternatingFormEquiv_symm_ιMulti (p x) (ω₀.val x))
      (Fact.out : finrank ℝ V = 4).symm
      (fun x ↦ s.hodgeStar_map_vectorFrame (p x) (hΩ x))
      (fun x ↦ (congrArg (· ^ 2) (exteriorPower.norm_map
        (s.vectorFrame b (p x)).toLinearIsometry Ω[x])).trans (hΩ₂ x))
      (fun x ψ φ h ↦ s.spinorFrame_spinorProjection (p x) (fun x ↦ Ω[x]) h)
      hP₁ hP₂ hC_V hΛ le_rfl hr₀ (s.contMDiff_positiveSpinor h.contMDiff)
      (fun x ↦ (s.spinorFrame_positiveSpinor (IB := I) (p x) (χ x)).symm ▸
        s.halfSpinorFrame_mem_positiveHalfSpinors (p x) _) h.equations.1 h.equations.2 h.forcing
  simp only [spinorProjection_positiveSpinor, ← map_sub, LinearIsometry.norm_map] at h₁ h₂ h₃
  exact ⟨fun x ↦ (h₁ x).trans (by gcongr), fun x ↦ (h₂ hr₁ hr₂ hr₃ x).trans (by gcongr),
    h₃.trans hK₃⟩

/-- The coarse bound on `F_a⁻` for normalized solutions, with constants independent of `r` and of
the solution. -/
private theorem exists_forall_antiSelfDualPart_le_normalized [IsRiemannianManifold I M]
    (hW : finrank ℂ (positiveHalfSpinors o ρ) = 2)
    (hoX : ∀ x, s.fiberOrientation (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x =
      oX.orientationAt x)
    (hω : ω₀.IsClosed) (hωsd : ω₀ ∈ SmoothForm.selfDualForms oX)
    (hω₂ : ∀ x, alternatingFormInner (TangentSpace I x) 2 (ω₀.val x) (ω₀.val x) = 2)
    (hA₀ : IsConnectionForm A₀) {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    ∃ C > 0, ∃ r₀ > 0, ∀ r, r₀ ≤ r → ∀ θ χ μ,
      s.IsNormalizedSolution (o := o) (hQ := hQ) (b := b) (ρ := ρ) (hρ := hρ) hs oX A₀ ω₀ Λ r
        θ χ μ →
      (∀ x (u w : TangentSpace I x),
        |(mextDerivₗ I 1 (SmoothForm.codifferential oX rfl μ)).val x ![u, w]| ≤
          Λ * ‖u‖ * ‖w‖) →
      ∀ x, √(alternatingFormInner (TangentSpace I x) 2
          ((SmoothForm.antiSelfDualPart oX (mextDerivₗ I 1 ((2 : ℝ)⁻¹ • θ))).val x)
          ((SmoothForm.antiSelfDualPart oX (mextDerivₗ I 1 ((2 : ℝ)⁻¹ • θ))).val x)) ≤
        r / (4 * √2) * (1 + C / √r) * max (1 - ‖P[x] (χ x)‖ ^ 2) 0 + C := by
  have hLC := isMetricCompatible_leviCivitaConnection I (M := M)
  let p (x : M) : s.P x := Classical.arbitrary _
  have hΩ := s.mem_selfDualForms_symm oX hoX hωsd
  have hΩ₂ (x : M) : ‖Ω[x]‖ ^ 2 = 2 := by rw [norm_alternatingFormEquiv_symm_sq, hω₂]
  have := s.contMDiffCovariantDerivative_metricSpinorConnection (o := o) (hQ := hQ) (b := b)
    (ρ := ρ) (hρ := hρ) hs (leviCivitaConnection I M) hLC hA₀
  have hP := s.contMDiff_spinorProjection (o := o) (hQ := hQ) (b := b) (ρ := ρ) (hρ := hρ) hs ω₀
  obtain ⟨C, hC, r₀, hr₀, H⟩ :=
  SeibergWitten.exists_forall_sqrt_alternatingFormInner_antiSelfDualPart_le_of_diracOperator_eq_zero
      o hQ hρ hW oX
      (s.isMetricCompatible_metricSpinorConnection hs (leviCivitaConnection I M) hLC hA₀)
      (isCliffordCompatible_iff _ _ _ |>.1
        (s.isCliffordCompatible_metricSpinorConnection hs A₀ (leviCivitaConnection I M) hLC))
      (s.mdifferentiableAt_metricCliffordMul hs) s.contMDiff_spinorComplexStructure
      (s.hom_metricSpinorConnection_spinorComplexStructure_eq_zero hs A₀ _ hLC)
      (τ := fun x ↦ s.vectorFrame b (p x))
      (fun x ↦ hoX x ▸ s.map_vectorFrame_fiberOrientation (p x))
      (κ := fun x ↦ s.spinorFrame o hQ b ρ hρ I (p x))
      (fun x ↦ s.spinorFrame_metricCliffordMul (p x))
      (fun x ↦ s.spinorFrame_spinorComplexStructure (p x)) hP
      (fun x ↦ s.inner_spinorProjection_left_eq_right fun x ↦ Ω[x])
      (fun x ↦ s.spinorProjection_spinorProjection (hΩ x) (hΩ₂ x))
      (s.spinorProjection_comp_spinorComplexStructure fun x ↦ Ω[x])
      ((SmoothForm.codifferential_eq_zero_iff_mextDeriv_eq_zero_of_mem_selfDualForms oX hωsd).2
        ((SmoothForm.isClosed_iff_mextDerivₗ_eq_zero ω₀).1 hω))
      (Ω := fun x ↦ exteriorPower.map 2 (s.vectorFrame b (p x)).toLinearMap Ω[x])
      (fun x ↦ s.inner_map_vectorFrame_alternatingFormEquiv_symm_ιMulti (p x) (ω₀.val x))
      (Fact.out : finrank ℝ V = 4).symm
      (fun x ↦ s.hodgeStar_map_vectorFrame (p x) (hΩ x))
      (fun x ↦ (congrArg (· ^ 2) (exteriorPower.norm_map
        (s.vectorFrame b (p x)).toLinearIsometry Ω[x])).trans (hΩ₂ x))
      (fun x ψ φ h ↦ s.spinorFrame_spinorProjection (p x) (fun x ↦ Ω[x]) h) hΛ
  refine ⟨C, hC, r₀, hr₀, fun r hr θ χ μ h hdμ ↦ ?_⟩
  have h' := H r hr ((2 : ℝ)⁻¹ • θ) μ (fun x ↦ s.positiveSpinor o hQ b ρ hρ I x (χ x))
    (s.contMDiff_positiveSpinor h.contMDiff)
    (fun x ↦ (s.spinorFrame_positiveSpinor (IB := I) (p x) (χ x)).symm ▸
      s.halfSpinorFrame_mem_positiveHalfSpinors (p x) _) h.equations.1 h.equations.2 h.forcing hdμ
  simpa only [spinorProjection_positiveSpinor, LinearIsometry.norm_map] using h'


/-- **Taubes's coarse bounds for solutions of the Seiberg–Witten equations.** Let `M` be a closed
oriented Riemannian four-manifold with a closed self-dual two-form `ω₀` of norm `√2`, such as the
symplectic form for a compatible metric. Let `s` be a smooth `Spinᶜ` structure on `TM` inducing the
orientation of `M`, and `A₀` a connection on its determinant circle bundle. For every `Λ ≥ 0` there
are constants `C` and `r₀` such that for `r ≥ r₀` every connection `A` and smooth section `ψ` of
`W⁺` with

`D_A⁺ ψ = 0`,   `F_A⁺ = q(ψ) + F_{A₀}⁺ - (r / 4) ω₀ + μ`,   `|μ| ≤ Λ`,   `|d d* μ| ≤ Λ`

satisfy the following, where `P` is the Clifford projection of `ω₀`, `F_a = (F_A - F_{A₀}) / 2` and
`w₊ = max (1 - |P ψ|² / r) 0`:

* `|ψ|² ≤ r + C` and `|ψ - P ψ|² ≤ C w₊ + C / r`;
* `|F_a⁺| ≤ (r / (4 √2)) w₊ + C` and `|F_a⁻| ≤ (r / (4 √2)) (1 + C / √r) w₊ + C`;
* `∫ |r - |ψ|²| ≤ C`.

The constants do not depend on `r`, `A`, `ψ` and `μ`. -/
theorem exists_forall_coarse_bounds_of_halfSpinorDiracOperator_eq_zero [IsRiemannianManifold I M]
    (hW : finrank ℂ (positiveHalfSpinors o ρ) = 2)
    (hoX : ∀ x, s.fiberOrientation (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x =
      oX.orientationAt x)
    (hω : ω₀.IsClosed) (hωsd : ω₀ ∈ SmoothForm.selfDualForms oX)
    (hω₂ : ∀ x, alternatingFormInner (TangentSpace I x) 2 (ω₀.val x) (ω₀.val x) = 2)
    (hA₀ : IsConnectionForm A₀) {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    ∃ C > 0, ∃ r₀ > 0, ∀ r, r₀ ≤ r →
      ∀ (A : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle
          (spinCDetCircleBundle 4 hpos s.P)) (EuclideanSpace ℝ (Fin 1)) 1)
        (hA : IsConnectionForm A) (ψ : ∀ x, s.halfSpinorBundle o hQ b ρ hρ 1 x)
        (μ : SmoothForm I M ℝ 2),
      ContMDiff I (I.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1)) ∞
        (fun x ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ 1) x (ψ x)) →
      (∀ x, D⁺[A] ψ x = 0) →
      (∀ x, (SmoothForm.selfDualPart oX hA.circleCurvature).val x =
        alternatingFormEquiv (TangentSpace I x) 2 (s.quadraticTwoForm o hQ b ρ hρ x (ψ x)) +
          (SmoothForm.selfDualPart oX hA₀.circleCurvature - (r / 4) • ω₀ + μ).val x) →
      (∀ x (u w : TangentSpace I x), |μ.val x ![u, w]| ≤ Λ * ‖u‖ * ‖w‖) →
      (∀ x (u w : TangentSpace I x),
        |(mextDerivₗ I 1 (SmoothForm.codifferential oX rfl μ)).val x ![u, w]| ≤
          Λ * ‖u‖ * ‖w‖) →
      (∀ x, ‖ψ x‖ ^ 2 ≤ r + C) ∧
      (∀ x, ‖ψ x - P[x] (ψ x)‖ ^ 2 ≤ C * max (1 - ‖P[x] (ψ x)‖ ^ 2 / r) 0 + C / r) ∧
      (∀ x, √(alternatingFormInner (TangentSpace I x) 2
          ((SmoothForm.selfDualPart oX
            ((2 : ℝ)⁻¹ • (hA.circleCurvature - hA₀.circleCurvature))).val x)
          ((SmoothForm.selfDualPart oX
            ((2 : ℝ)⁻¹ • (hA.circleCurvature - hA₀.circleCurvature))).val x)) ≤
        r / (4 * √2) * max (1 - ‖P[x] (ψ x)‖ ^ 2 / r) 0 + C) ∧
      (∀ x, √(alternatingFormInner (TangentSpace I x) 2
          ((SmoothForm.antiSelfDualPart oX
            ((2 : ℝ)⁻¹ • (hA.circleCurvature - hA₀.circleCurvature))).val x)
          ((SmoothForm.antiSelfDualPart oX
            ((2 : ℝ)⁻¹ • (hA.circleCurvature - hA₀.circleCurvature))).val x)) ≤
        r / (4 * √2) * (1 + C / √r) * max (1 - ‖P[x] (ψ x)‖ ^ 2 / r) 0 + C) ∧
      ∫ x, |r - ‖ψ x‖ ^ 2| ∂riemannianVolume I M ≤ C := by
  obtain ⟨K, r₁, hr₁, H⟩ := s.exists_forall_spinor_bounds_normalized (o := o) (hQ := hQ)
    (b := b) (ρ := ρ) (hρ := hρ) hs oX hW hoX hω hωsd hω₂ hA₀ hΛ
  obtain ⟨C', hC', r₂, -, H'⟩ := s.exists_forall_antiSelfDualPart_le_normalized (o := o)
    (hQ := hQ) (b := b) (ρ := ρ) (hρ := hρ) hs oX hW hoX hω hωsd hω₂ hA₀ hΛ
  obtain ⟨C, hKC, hC'C, hC⟩ :
      ∃ C, K ≤ C ∧ C' ≤ C ∧ (K + 1) / (2 * √2) + √6 * Λ / 2 ≤ C :=
    ⟨max K (max C' ((K + 1) / (2 * √2) + √6 * Λ / 2)), by simp, by simp, by simp⟩
  refine ⟨C, hC'.trans_le hC'C, max r₁ r₂, by positivity, fun r hr A hA ψ μ hψ hD hF hμ hdμ ↦ ?_⟩
  obtain ⟨hrr₁, hrr₂⟩ := max_le_iff.1 hr
  have hr' : 0 < r := zero_lt_one.trans_le (hr₁.trans hrr₁)
  -- Write `A = A₀ + i θ`, so that `F_A - F_{A₀} = dθ`, and `ψ = √r χ`.
  obtain ⟨θ, rfl, -⟩ := hA₀.existsUnique_eq_add_mpullback_proj_mapCoeff hA
  rw [hA₀.circleCurvature_add_mpullback_proj_mapCoeff θ hA] at hF ⊢
  have hP (x : M) : P[x] ((√r)⁻¹ • ψ x) = (√r)⁻¹ • P[x] (ψ x) := by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), _root_.map_smul,
      ← RCLike.real_smul_eq_coe_smul (K := ℂ)]
  have h : s.IsNormalizedSolution hs oX A₀ ω₀ Λ r θ (fun x ↦ (√r)⁻¹ • ψ x) μ :=
    { contMDiff := hψ.const_smul_section (a := (√r)⁻¹)
      dirac := fun x ↦ (s.halfSpinorDiracOperator_const_smul hs _ _ rfl _ (√r)⁻¹
        ((hψ x).mdifferentiableAt (by simp))).trans (by rw [hD x, smul_zero])
      curvature := fun x ↦ by
        rw [← _root_.map_smul, s.smul_quadraticTwoForm_inv_sqrt_smul hr']
        have h := hF x
        simp only [map_add, Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul,
          Pi.add_apply, Pi.sub_apply, Pi.smul_apply] at h
        rw [eq_sub_of_add_eq' h]
        abel
      forcing := hμ }
  obtain ⟨h₁, h₂, h₅⟩ := H r hrr₁ _ _ _ h
  have h₃ (x : M) := h.selfDualPart_le hW hoX hωsd hω₂ hΛ (hr₁.trans hrr₁) (h₁ x) (h₂ x)
  have h₄ := H' r hrr₂ _ _ _ h hdμ
  simp only [hP, ← smul_sub, TauCeti.norm_inv_sqrt_smul_sq hr'.le] at h₁ h₂ h₃ h₄ h₅
  rw [add_sub_cancel_left, ← _root_.map_smul (mextDerivₗ I 1)]
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun x ↦ (h₃ x).trans (by rw [add_assoc]; gcongr),
    fun x ↦ (h₄ x).trans (by gcongr), ?_⟩
  · refine ((div_le_iff₀ hr').1 (h₁ x)).trans ?_
    rw [add_mul, one_mul, div_mul_cancel₀ _ hr'.ne']
    gcongr
  · refine ((div_le_iff₀ hr').1 (h₂ x)).trans ?_
    rw [show (K / r * max (1 - ‖P[x] (ψ x)‖ ^ 2 / r) 0 + K / r ^ 2) * r =
      K * max (1 - ‖P[x] (ψ x)‖ ^ 2 / r) 0 + K / r by field_simp]
    gcongr
  · refine le_of_eq_of_le ?_ (h₅.trans hKC)
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only
    rw [show r - ‖ψ x‖ ^ 2 = r * (1 - ‖ψ x‖ ^ 2 / r) by field_simp, abs_mul, abs_of_pos hr']

end TauCeti.SpinCStructure
