/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Canonical.Line
public import TauCeti.Geometry.Manifold.DifferentialForm.Closed.Basic
public import TauCeti.Geometry.Manifold.Riemannian.AlmostComplex
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.CliffordCompatible
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ComplexStructure.DBar
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.HermitianLine
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Projected
import TauCeti.Analysis.InnerProductSpace.SkewSymmetric.Basic
import TauCeti.Analysis.PDE.SeibergWitten.Canonical.Manifold
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.HermitianLine.ScalarOneForm
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.HermitianLine.UnitFrame
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.FrameCoord
import TauCeti.Geometry.Manifold.VectorBundle.UnitSection

/-!
# The canonical component of a solution as a section of a Hermitian line

On a symplectic four-manifold the positive spinors of a `Spin^c` structure split as
`(ℂ ⊕ K⁻¹) ⊗ E`, for a Hermitian line `E`. Taubes writes a solution of the Seiberg–Witten equations
as a spinor `χ = φ + β` with `φ = P χ` in the canonical summand `ℂ ⊗ E`, and studies `φ` as a
section `α` of `E`, for the connection of `E` which the solution defines. The estimates of
`TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.Solution.Symplectic` concern the spinor, and the
curvature currents of `TauCeti.Analysis.PDE.SeibergWitten.Bundle.CutoffCurrent` concern `α`. This
file relates the two.

**The inclusion of the line.** Let `V` be the bundle of Clifford modules with connection `∇` and
complex structure `J`, and let `(L, J_L, ∇^L)` be a Hermitian line. The predicate
`TauCeti.SeibergWitten.IsCanonicalLineInclusion` says that the bundle map `ν : L → V` is an
isometric complex linear embedding into the canonical line `P V` of positive spinors, and that
`∇^L` is the connection which `∇` induces on it, `P ((∇ν) a) = 0`. For `V = S ⊗ E`, with the
canonical section `u₀` of `S⁺`, it is `ν z = u₀ ⊗ z`. The covariant derivative of `u₀` has no
component along `u₀`, so the induced connection is that of `E`.

**The Dirac equation.** Let `ν α = P χ` and `β = χ - P χ`, let `θ` be a real one-form and
`∇' = ∇ + θ ⊗ J`. Then `ν (∇^L_v α + θ(v) J_L α) = P (∇'_v (P χ))`. If moreover the Kähler form is
closed and `χ` solves the Dirac equation `D' χ = 0` at `x`, then at `x`

`|∂bar α| ≤ (∑ₖ |∇'_{eₖ} β|²)^(1/2)`

in every orthonormal frame `e` of the tangent space, where `∂bar` is the antilinear part of
`∇^L + θ ⊗ J_L`. In a local unit section `e` of `L` this is
`TauCeti.SeibergWitten.norm_le_sqrt_sum_norm_sq_of_diracOperator_add_eq_zero_of_mextDeriv_eq_zero`,
for the unit section `ν e` of the canonical line.

## Main definitions

* `TauCeti.SeibergWitten.IsCanonicalLineInclusion`: the inclusion of a Hermitian line as the
  canonical line of a bundle of Clifford modules.

## Main results

* `TauCeti.SeibergWitten.IsCanonicalLineInclusion.apply_covariantDerivative`: the covariant
  derivative on the line is the projection of that of the spinors.
* `TauCeti.SeibergWitten.norm_covariantDBar_le_sqrt_sum_norm_sq`: the Dirac equation bounds
  `∂bar α` by `∇' β`.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 2.
-/

public section

noncomputable section

open Bundle CliffordAlgebra Module TauCeti.Manifold CovariantDerivative Filter
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

namespace TauCeti.SeibergWitten

attribute [local instance] finiteDimensional_of_finrank_four

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [Fact (finrank ℝ U = 4)]
  {Q : QuadraticForm ℝ U} (o : Orientation ℝ U (Fin 4))
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  (ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W)
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {L : M → Type*} [TopologicalSpace (TotalSpace F' L)]
  [∀ x, NormedAddCommGroup (L x)] [∀ x, InnerProductSpace ℝ (L x)]
  [FiberBundle F' L] [VectorBundle ℝ F' L] [ContMDiffVectorBundle ∞ F' L I]

/-- **The inclusion of a Hermitian line as the canonical line of a bundle of Clifford modules.**
Let `(V, ∇, J)` be a bundle with a connection and a complex structure, read through isometries `κ`
in the model Clifford module `W`, and let `P` be the projection to its canonical line. The bundle
map `ν : L → V` identifies the line `(L, ∇^L, J_L)` with the canonical line: it is smooth, isometric
and complex linear, with values in the positive spinors in the image of `P`, and `∇^L` is the
connection which `∇` induces through `ν` and `P`. In the application `V = S ⊗ E`, `L = E` and
`ν z = u₀ ⊗ z` for the canonical section `u₀` of `S⁺`. -/
structure IsCanonicalLineInclusion (cov : _root_.CovariantDerivative I F V)
    (covL : _root_.CovariantDerivative I F' L) (J P : Π x : M, V x →L[ℝ] V x)
    (JL : Π x : M, L x →L[ℝ] L x) (κ : Π x : M, V x ≃ₗᵢ[ℝ] W) (ν : Π x : M, L x →L[ℝ] V x) :
    Prop where
  /-- The bundle map is smooth. -/
  contMDiff : ContMDiff I (I.prod 𝓘(ℝ, F' →L[ℝ] F)) ∞
    (fun x ↦ TotalSpace.mk' (F' →L[ℝ] F) (E := fun y ↦ L y →L[ℝ] V y) x (ν x))
  /-- The bundle map is isometric. -/
  norm_apply : ∀ x a, ‖ν x a‖ = ‖a‖
  /-- The bundle map is complex linear. -/
  apply_comm : ∀ x a, ν x (JL x a) = J x (ν x a)
  /-- The line consists of positive spinors. -/
  mem_positiveHalfSpinors : ∀ x a, κ x (ν x a) ∈ positiveHalfSpinors o ρ
  /-- The line lies in the image of `P`. -/
  proj_apply : ∀ x a, P x (ν x a) = ν x a
  /-- The covariant derivative of `ν` has no component in the image of `P`, so `∇^L` is the
  connection induced by `∇`. -/
  proj_hom_apply : ∀ x v a, P x (covL.hom cov ν x v a) = 0

variable {o ρ}
  {c : Π x : M, TangentSpace I x →L[ℝ] V x →L[ℝ] V x} {J P : Π x : M, V x →L[ℝ] V x}
  {cov : _root_.CovariantDerivative I F V} {covL : _root_.CovariantDerivative I F' L}
  {JL : Π x : M, L x →L[ℝ] L x} {κ : Π x : M, V x ≃ₗᵢ[ℝ] W} {ν : Π x : M, L x →L[ℝ] V x}

namespace IsCanonicalLineInclusion

/-- The inclusion of the line preserves inner products. -/
theorem inner_apply_apply (hν : IsCanonicalLineInclusion o ρ cov covL J P JL κ ν) (x : M)
    (a b : L x) : ⟪ν x a, ν x b⟫_ℝ = ⟪a, b⟫_ℝ :=
  LinearIsometry.inner_map_map (⟨(ν x).toLinearMap, hν.norm_apply x⟩ : L x →ₗᵢ[ℝ] V x) a b

/-- **The covariant derivative on the line is the projected one**: for a real one-form `θ`,
`ν ((∇^L + θ ⊗ J_L)_v α) = P ((∇ + θ ⊗ J)_v (ν α))`. -/
theorem apply_covariantDerivative (hν : IsCanonicalLineInclusion o ρ cov covL J P JL κ ν)
    (θ : SmoothForm I M ℝ 1) {α : Π x : M, L x} {x : M} (hα : MDiffAt (T% α) x)
    (v : TangentSpace I x) :
    ν x (covL.addOneForm (smulRightOneForm θ JL) α x v) =
      P x (cov.addOneForm (smulRightOneForm θ J) (fun y ↦ ν y (α y)) x v) := by
  have h := covariantDerivative_clm_apply covL cov
    ((hν.contMDiff x).mdifferentiableAt (by simp)) hα v
  rw [addOneForm_smulRightOneForm_apply, addOneForm_smulRightOneForm_apply, h, map_add, map_smul,
    hν.apply_comm, map_add, map_add, hν.proj_hom_apply, zero_add, hν.proj_apply, map_smul,
    ← hν.apply_comm, hν.proj_apply]

/-- The phase form `⟪J (ν e), ∇(ν e)⟫` of the image of a section `e` of the line is that of `e`. -/
theorem phaseForm_apply_eq (hν : IsCanonicalLineInclusion o ρ cov covL J P JL κ ν)
    (hPadj : ∀ x u v, ⟪P x u, v⟫_ℝ = ⟪u, P x v⟫_ℝ)
    {e : Π x : M, L x} {x : M} (he : MDiffAt (T% e) x) :
    cov.phaseForm J (fun y ↦ ν y (e y)) x = covL.phaseForm JL e x := by
  ext v
  rw [phaseForm_apply, phaseForm_apply, covariantDerivative_clm_apply covL cov
    ((hν.contMDiff x).mdifferentiableAt (by simp)) he v, ← hν.apply_comm, inner_add_right,
    ← hν.proj_apply x (JL x (e x)), hPadj, hν.proj_hom_apply, inner_zero_right, zero_add,
    hν.proj_apply, hν.inner_apply_apply]

end IsCanonicalLineInclusion

/-! ### The line in a local unit section -/

section Line

variable [IsContMDiffRiemannianBundle I ∞ F' L]
  {j : SmoothAlmostComplexStructure I M}
  (hPadj : ∀ x u v, ⟪P x u, v⟫_ℝ = ⟪u, P x v⟫_ℝ) (hL : covL.IsHermitianLine JL)
  (hν : IsCanonicalLineInclusion o ρ cov covL J P JL κ ν)

include hL hν in
/-- In a unit vector `e` of the line, `ν a = ⟪e, a⟫ ν e + ⟪J_L e, a⟫ J (ν e)`. -/
private theorem apply_eq_inner_smul_add_inner_smul {y : M} {e : L y} (he : ‖e‖ = 1) (a : L y) :
    ν y a = ⟪e, a⟫_ℝ • ν y e + ⟪JL y e, a⟫_ℝ • J y (ν y e) := by
  have h := congrArg (ν y) ((orthonormal_self_apply_of_skew_of_sq_neg_id (hL.inner_apply_left y)
    (hL.apply_apply y) he).eq_inner_smul_add_inner_smul (hL.finrank_fiber y) a)
  rwa [map_add, map_smul, map_smul, hν.apply_comm] at h

include hL in
/-- The covariant derivative of `α` in a local unit section `e` of the line, for the coordinates
`f = ⟪e, α⟫` and `g = ⟪J_L e, α⟫`: it is `d(f + i g) + i b (f + i g)` for the phase form `b`. -/
private theorem frameCoordCLM_covariantDerivative_apply {e α : Π y : M, L y} {x : M}
    (he : MDiffAt (T% e) x) (he₁ : ∀ᶠ y in 𝓝 x, ‖e y‖ = 1) (hα : MDiffAt (T% α) x)
    (w : TangentSpace I x) :
    frameCoordCLM (JL x) (e x) (covL α x w) =
      ⟨mvfderiv I (fun y ↦ ⟪e y, α y⟫_ℝ) x w - covL.phaseForm JL e x w * ⟪JL x (e x), α x⟫_ℝ,
        mvfderiv I (fun y ↦ ⟪JL y (e y), α y⟫_ℝ) x w +
          covL.phaseForm JL e x w * ⟪e x, α x⟫_ℝ⟩ := by
  have : IsContMDiffRiemannianBundle I 1 F' L := .of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle 1 F' L I := .of_le (n := ∞) (by simp)
  have hJe : MDiffAt (T% fun y ↦ JL y (e y)) x :=
    ((hL.contMDiff x).mdifferentiableAt (by simp)).clm_bundle_apply he
  have h := hL.frameCoord_apply_eq_mvfderiv_add he hα he₁ w
  have hc := he.frameCoord_bundle hJe hα
  have hre := Complex.reCLM.mvfderiv_comp_apply hc w
  have him := Complex.imCLM.mvfderiv_comp_apply hc w
  simp only [Function.comp_def, Complex.reCLM_apply, Complex.imCLM_apply, re_frameCoord,
    im_frameCoord] at hre him
  rw [frameCoordCLM_apply, h]
  apply Complex.ext
  · simp [← hre, sub_eq_add_neg]
  · simp [← him]

include hL in
/-- The antilinear part of `∇^L α` in the coordinate of a vector `e` of the line. -/
private theorem frameCoordCLM_covariantDBar_apply (α : Π y : M, L y) (x : M) (e : L x)
    (w : TangentSpace I x) :
    frameCoordCLM (JL x) e (covL.covariantDBar JL j α x w) =
      (frameCoordCLM (JL x) e (covL α x w) +
        Complex.I * frameCoordCLM (JL x) e (covL α x (j x w))) / 2 := by
  simp only [covariantDBar_apply, map_smul, map_add, frameCoordCLM_apply,
    frameCoord_apply_right (hL.inner_apply_left x) (hL.apply_apply x), Complex.real_smul]
  push_cast
  ring

include hPadj hL hν in
/-- `∇ + θ ⊗ J` is the connection adapted to the unit section `ν e` of the canonical line, twisted
by the phase form of `e` for `∇^L + θ ⊗ J_L`. -/
private theorem addOneForm_apply_eq_unitSectionConnection_add (θ : SmoothForm I M ℝ 1)
    {e : Π y : M, L y} {x : M} (he : MDiffAt (T% e) x) (he₁ : ‖e x‖ = 1) (σ : Π y : M, V y)
    (w : TangentSpace I x) :
    cov.addOneForm (smulRightOneForm θ J) σ x w =
      cov.unitSectionConnection J (fun y ↦ ν y (e y)) σ x w +
        (covL.addOneForm (smulRightOneForm θ JL)).phaseForm JL e x w • J x (σ x) := by
  have hJLe : ‖JL x (e x)‖ = 1 := (hL.norm_apply x _).trans he₁
  have hph := DFunLike.congr_fun (hν.phaseForm_apply_eq hPadj he) w
  rw [phaseForm_apply] at hph
  rw [unitSectionConnection_apply, hph, addOneForm_smulRightOneForm_apply,
    phaseForm_addOneForm_smulRightOneForm, hJLe]
  module

end Line

/-! ### The Dirac equation -/

section Dirac

variable [FiniteDimensional ℂ W] [FiniteDimensional ℝ E]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {j : SmoothAlmostComplexStructure I M} {oM : Manifold.Orientation I M (Fin (2 + 2))}
  (hQ : ∀ v, Q v = -‖v‖ ^ 2) {τ : Π x : M, TangentSpace I x ≃ₗᵢ[ℝ] U}
  (hκc : ∀ x v s, κ x (c x v s) = ρ (ι Q (τ x v)) (κ x s))
  (hκJ : ∀ x s, κ x (J x s) = Complex.I • κ x s)
  (hjo : j.IsCompatibleOrientation oM) {Ω : M → ⋀[ℝ]^2 U}
  (hΩω : ∀ x u w, ⟪Ω x, exteriorPower.ιMulti ℝ 2 ![τ x u, τ x w]⟫_ℝ =
    (j.kahlerTwoForm hjo.inner_apply_apply).val x ![u, w])
  (hPκ : ∀ x (s : V x) (ψ : positiveHalfSpinors o ρ), κ x s = ψ →
    κ x (P x s) = cliffordProjection o ρ (Ω x) ψ)

include hκc hκJ hΩω hPκ hQ in
/-- On the canonical line, Clifford multiplication by `j v` is `J` composed with Clifford
multiplication by `v`. -/
private theorem clifford_apply_apply_eq (hν : IsCanonicalLineInclusion o ρ cov covL J P JL κ ν)
    (x : M) (v : TangentSpace I x) (a : L x) :
    c x (j x v) (ν x a) = J x (c x v (ν x a)) := by
  set J₀ := (j.almostComplexStructureAt x).transport (τ x).toLinearEquiv
  have hτJ (w : TangentSpace I x) : τ x (j x w) = J₀ (τ x w) := by
    simp [J₀]
  have hJ₀ (u w : U) : ⟪J₀ u, J₀ w⟫_ℝ = ⟪u, w⟫_ℝ := by
    obtain ⟨u, rfl⟩ := (τ x).surjective u
    obtain ⟨w, rfl⟩ := (τ x).surjective w
    rw [← hτJ, ← hτJ, LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.inner_map_map,
      hjo.inner_apply_apply]
  have hΩ : Ω x = J₀.kahlerForm := exteriorPower.ext_inner_ιMulti_two fun u w ↦ by
    obtain ⟨u, rfl⟩ := (τ x).surjective u
    obtain ⟨w, rfl⟩ := (τ x).surjective w
    rw [hΩω, SmoothAlmostComplexStructure.kahlerTwoForm_apply_two,
      AlmostComplexStructure.inner_kahlerForm_ιMulti hJ₀, ← hτJ, LinearIsometryEquiv.inner_map_map]
  have hψ : cliffordProjection o ρ J₀.kahlerForm ⟨_, hν.mem_positiveHalfSpinors x a⟩ =
      ⟨_, hν.mem_positiveHalfSpinors x a⟩ := by
    apply Subtype.ext
    rw [← hΩ, ← hPκ x _ ⟨_, hν.mem_positiveHalfSpinors x a⟩ rfl, hν.proj_apply]
  apply (κ x).injective
  rw [hκc, hκJ, hκc, hτJ]
  exact ι_apply_apply_of_cliffordProjection_apply_eq_self hQ hJ₀ hψ (τ x v)

variable [T2Space M] [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V] [IsContMDiffRiemannianBundle I ∞ F' L]
  (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
  (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2) (hcov : cov.IsMetricCompatible)
  (hcomp : ∀ x, cov.IsCliffordCompatibleAt (leviCivitaConnection I M) c x)
  (hcd : ∀ {x : M} {Y : Π y : M, TangentSpace I y} {s : Π y : M, V y}, MDiffAt (T% Y) x →
    MDiffAt (T% s) x → MDiffAt (T% (fun y ↦ c y (Y y) (s y))) x)
  (hJs : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
    (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (J y)))
  (hJp : ∀ x, cov.hom cov J x = 0)
  (hτo : ∀ x, Orientation.map (Fin (2 + 2)) (τ x).toLinearEquiv (oM.orientationAt x) = o)
  (hPadj : ∀ x u v, ⟪P x u, v⟫_ℝ = ⟪u, P x v⟫_ℝ)
  (hω : (j.kahlerTwoForm hjo.inner_apply_apply).IsClosed) (hL : covL.IsHermitianLine JL)
  (hν : IsCanonicalLineInclusion o ρ cov covL J P JL κ ν)

include hκc hκJ hΩω hPκ hQ hρ h₂ hcov hcomp hcd hJs hJp hτo hPadj hω hL hν

/-- The bound on `∂bar α`, read in a local unit section `e` of the line. -/
private theorem norm_frameCoordCLM_comp_covariantDBar_le (θ : SmoothForm I M ℝ 1)
    {χ : Π y : M, V y} {α e : Π y : M, L y} {x : M} (hχ : MDiffAt (T% χ) x) (hα : MDiffAt (T% α) x)
    (he : MDiffAt (T% e) x) (he₁ : ∀ᶠ y in 𝓝 x, ‖e y‖ = 1) (hαχ : ∀ y, ν y (α y) = P y (χ y))
    (hD : (cov.addOneForm (smulRightOneForm θ J)).diracOperator c χ x = 0)
    (e' : OrthonormalBasis (Fin 4) ℝ (TangentSpace I x)) :
    ‖frameCoordCLM (JL x) (e x) ∘L
        (covL.addOneForm (smulRightOneForm θ JL)).covariantDBar JL j α x‖ ≤
      √(∑ k, ‖cov.addOneForm (smulRightOneForm θ J) (fun y ↦ χ y - P y (χ y)) x (e' k)‖ ^ 2) := by
  have : ContMDiffVectorBundle 1 F V I := .of_le (n := ∞) (by simp)
  have : IsContMDiffRiemannianBundle I 1 F V := .of_le (n := ∞) (by simp)
  have : IsContMDiffRiemannianBundle I 1 F' L := .of_le (n := ∞) (by simp)
  have : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    .of_le (n := ∞) (by simp)
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  have : IsManifold I 2 M := .of_le (n := ∞) (by simp)
  have hLθ := hL.addOneForm_smulRightOneForm θ
  have hJd := (hJs x).mdifferentiableAt (by simp)
  have hu : MDiffAt (T% fun y ↦ ν y (e y)) x :=
    ((hν.contMDiff x).mdifferentiableAt (by simp)).clm_bundle_apply he
  -- The coordinates `f + i g` of `α` in the frame `e`.
  have hf : MDiffAt (fun y ↦ ⟪e y, α y⟫_ℝ) x := MDifferentiableAt.inner_bundle he hα
  have hg : MDiffAt (fun y ↦ ⟪JL y (e y), α y⟫_ℝ) x := MDifferentiableAt.inner_bundle
    (((hL.contMDiff x).mdifferentiableAt (by simp)).clm_bundle_apply he) hα
  set φ : Π y : M, V y := (fun y ↦ ⟪e y, α y⟫_ℝ) • (fun y ↦ ν y (e y)) +
    (fun y ↦ ⟪JL y (e y), α y⟫_ℝ) • fun y ↦ J y (ν y (e y))
  have hβ : MDiffAt (T% fun y ↦ χ y - φ y) x := mdifferentiableAt_sub_section hχ
    (mdifferentiableAt_add_section (hf.smul_section hu) (hg.smul_section (hJd.clm_bundle_apply hu)))
  have hgerm := (cov.addOneForm (smulRightOneForm θ J)).isCovariantDerivativeOnUniv
    |>.congr_of_eventuallyEq_of_mem (σ' := fun y ↦ χ y - P y (χ y)) hβ (he₁.mono fun y hy ↦ by
      simp only [← hαχ, apply_eq_inner_smul_add_inner_smul hL hν hy (α y)]
      rfl)
  -- The model at `x`.
  obtain ⟨e₀, he₀, h₀, h₂₃⟩ := hjo.exists_frame x
  set J₀ := (j.almostComplexStructureAt x).transport (τ x).toLinearEquiv
  have key := norm_le_sqrt_sum_norm_sq_of_diracOperator_add_eq_zero_of_mextDeriv_eq_zero
    (e := e₀.map (τ x)) (J₀ := J₀) (JT := fun y ↦ j.toEndomorphism y)
    (covT := leviCivitaConnection I M) hQ
    (Fact.out : finrank ℝ U = 4).symm (by simpa [J₀] using congrArg (τ x) h₀)
    (by simpa [J₀] using congrArg (τ x) h₂₃)
    (by rw [← hτo x, ← he₀]; exact e₀.toBasis.orientation_map (τ x).toLinearEquiv)
    hρ h₂ hcov (isMetricCompatible_leviCivitaConnection I)
    (by rw [torsion_leviCivitaConnection_eq_zero]; rfl) (hcomp x) hcd hJd (hJp x)
    ((j.toEndomorphism.contMDiff x).mdifferentiableAt (by simp)) j.square_neg
    (φ := (j.kahlerTwoForm hjo.inner_apply_apply).val)
    (((j.kahlerTwoForm hjo.inner_apply_apply).isSmoothForm.contMDiff x).mdifferentiableAt (by simp))
    (.of_forall fun y a b ↦ j.kahlerTwoForm_apply_two _ y a b)
    (congrFun ((SmoothForm.isClosed_def _).1 hω) x) hu
    (he₁.mono fun y hy ↦ (hν.norm_apply y _).trans hy)
    (.of_forall fun y v ↦ clifford_apply_apply_eq hQ hκc hκJ hjo hΩω hPκ hν y v (e y))
    (τ x) (κ x) (hκc x) (hκJ x) (fun w ↦ by simp [J₀]) (hν.mem_positiveHalfSpinors x _)
    (addOneForm_apply_eq_unitSectionConnection_add hPadj hL hν θ he he₁.self_of_nhds) hf hg hβ
    (by
      rw [show φ + (fun y ↦ χ y - φ y) = χ from funext fun y ↦ add_sub_cancel _ _]
      exact hD)
    (frameCoordCLM_covariantDerivative_apply hLθ he he₁ hα)
    (L := frameCoordCLM (JL x) (e x) ∘L covL.addOneForm (smulRightOneForm θ JL) α x)
    (D := frameCoordCLM (JL x) (e x) ∘L
      (covL.addOneForm (smulRightOneForm θ JL)).covariantDBar JL j α x)
    (frameCoordCLM_covariantDBar_apply hLθ α x (e x)) e'
  rwa [hgerm] at key

/-- **The Dirac equation bounds `∂bar α` by the derivative of the other component.** On an almost
Kähler four-manifold, let `V` be a bundle of Clifford modules with a metric Clifford connection `∇`
and a parallel complex structure `J`, and let `ν` include the Hermitian line `(L, J_L, ∇^L)` as its
canonical line, the image of `P` on the positive spinors. Let `χ` be a spinor with `P χ = ν α` which
solves the Dirac equation of `∇' = ∇ + θ ⊗ J` at `x`, and `β = χ - P χ`. Then at `x`

`|∂bar α|² ≤ ∑ₖ |∇'_{eₖ} β|²`

in every orthonormal frame `e` of the tangent space, for the antilinear part `∂bar` of
`∇^L + θ ⊗ J_L`. The constant is `1`, and the covariant derivative of the canonical section does not
contribute, because the Kähler form is closed. -/
theorem norm_covariantDBar_le_sqrt_sum_norm_sq (θ : SmoothForm I M ℝ 1) {χ : Π y : M, V y}
    {α : Π y : M, L y} {x : M} (hχ : MDiffAt (T% χ) x) (hα : MDiffAt (T% α) x)
    (hαχ : ∀ y, ν y (α y) = P y (χ y))
    (hD : (cov.addOneForm (smulRightOneForm θ J)).diracOperator c χ x = 0)
    (e' : OrthonormalBasis (Fin 4) ℝ (TangentSpace I x)) :
    ‖(covL.addOneForm (smulRightOneForm θ JL)).covariantDBar JL j α x‖ ≤
      √(∑ k, ‖cov.addOneForm (smulRightOneForm θ J) (fun y ↦ χ y - P y (χ y)) x (e' k)‖ ^ 2) := by
  obtain ⟨e, he, N, hN, hxN, he₁⟩ := VectorBundle.exists_contMDiff_section_norm_eq_one I F' L
    (by rw [hL.finrank_eq_two]; norm_num) x
  have key := norm_frameCoordCLM_comp_covariantDBar_le hQ hκc hκJ hjo hΩω hPκ hρ h₂ hcov hcomp hcd
    hJs hJp hτo hPadj hω hL hν θ hχ hα (he.mdifferentiableAt (by simp))
    (eventually_of_mem (hN.mem_nhds hxN) he₁) hαχ hD e'
  -- The coordinate in the unit vector `e x` is isometric.
  have hz (a : L x) : ‖frameCoordCLM (JL x) (e x) a‖ = ‖a‖ := by
    rw [frameCoordCLM_apply, norm_frameCoord (hL.inner_apply_left x) (hL.apply_apply x)
      (hL.finrank_fiber x), he₁ x hxN, one_mul]
  set D := (covL.addOneForm (smulRightOneForm θ JL)).covariantDBar JL j α x
  refine (ContinuousLinearMap.opNorm_le_bound D
    (norm_nonneg (frameCoordCLM (JL x) (e x) ∘L D)) fun v ↦ ?_).trans key
  rw [← hz]
  exact (frameCoordCLM (JL x) (e x) ∘L D).le_opNorm v

end Dirac

end TauCeti.SeibergWitten
