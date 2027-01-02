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
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.HermitianLine.UnitFrame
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
* `TauCeti.SeibergWitten.IsCanonicalLineInclusion.innerCovariantDerivative_eq`: so the
  derivative of `α` has the Hilbert–Schmidt norm of the projected derivative of `P χ`.
* `TauCeti.SeibergWitten.IsCanonicalLineInclusion.norm_covariantDerivative_sq_le`: so the
  derivative of `α` is bounded by the projected derivative of `P χ`.
* `TauCeti.SeibergWitten.IsCanonicalLineInclusion.exists_apply_eq`: the canonical component of a
  positive spinor lies in the image of the line.
* `TauCeti.SeibergWitten.IsCanonicalLineInclusion.exists_contMDiff_apply_eq`: a smooth positive
  spinor `χ` defines a smooth section `α` of the line with `ν α = P χ`.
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

/-- The inclusion of the line is injective, since it is isometric. -/
theorem injective (hν : IsCanonicalLineInclusion o ρ cov covL J P JL κ ν) (x : M) :
    Function.Injective (ν x) :=
  (⟨(ν x).toLinearMap, hν.norm_apply x⟩ : L x →ₗᵢ[ℝ] V x).injective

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

section Projected

variable [FiniteDimensional ℝ F] [ContMDiffVectorBundle 1 F V I]

/-- **The covariant derivative of the section of the line is the projected one.** For
`ν α = P χ`, `ν (∇ᵃ_v α) = ∇ᴾ_v (P χ)` for `∇ᵃ = ∇^L + θ ⊗ J_L` and the projected connection `∇ᴾ`
of `∇ + θ ⊗ J`. -/
theorem apply_covariantDerivative_eq_projected
    (hν : IsCanonicalLineInclusion o ρ cov covL J P JL κ ν) (θ : SmoothForm I M ℝ 1)
    {χ : Π y : M, V y} {α : Π y : M, L y} (hαχ : ∀ y, ν y (α y) = P y (χ y)) {x : M}
    (hP : MDiffAt (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (P y)) x)
    (hχ : MDiffAt (T% χ) x) (hα : MDiffAt (T% α) x) (v : TangentSpace I x) :
    ν x (covL.addOneForm (smulRightOneForm θ JL) α x v) =
      (cov.addOneForm (smulRightOneForm θ J)).projected P (fun y ↦ P y (χ y)) x v := by
  rw [hν.apply_covariantDerivative θ hα v,
    projected_apply_of_apply_eq_self _ (fun y ↦ by rw [← hαχ, hν.proj_apply]) hP
      (hP.clm_bundle_apply hχ)]
  simp only [hαχ]

variable [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- **The derivative of the section of the line has the norm of its image.** For `ν α = P χ`,
`|∇ᵃα|² = |∇ᴾ(P χ)|²` in the Hilbert–Schmidt norm, for `∇ᵃ = ∇^L + θ ⊗ J_L` and the projected
connection `∇ᴾ` of `∇ + θ ⊗ J`. -/
theorem innerCovariantDerivative_eq (hν : IsCanonicalLineInclusion o ρ cov covL J P JL κ ν)
    (θ : SmoothForm I M ℝ 1) {χ : Π y : M, V y} {α : Π y : M, L y}
    (hαχ : ∀ y, ν y (α y) = P y (χ y)) {x : M}
    (hP : MDiffAt (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (P y)) x)
    (hχ : MDiffAt (T% χ) x) (hα : MDiffAt (T% α) x) :
    (covL.addOneForm (smulRightOneForm θ JL)).innerCovariantDerivative α α x =
      ((cov.addOneForm (smulRightOneForm θ J)).projected P).innerCovariantDerivative
        (fun y ↦ P y (χ y)) (fun y ↦ P y (χ y)) x := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [innerCovariantDerivative_eq_sum _ _ _ x b, innerCovariantDerivative_eq_sum _ _ _ x b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← hν.apply_covariantDerivative_eq_projected θ hαχ hP hχ hα, hν.inner_apply_apply]

/-- **The derivative of the section of the line is bounded by that of its image.** For
`ν α = P χ`, `|∇ᵃα|² ≤ |∇ᴾ(P χ)|²` for `∇ᵃ = ∇^L + θ ⊗ J_L` and the projected connection `∇ᴾ` of
`∇ + θ ⊗ J`, with the operator norm on the left and the Hilbert–Schmidt norm on the right. -/
theorem norm_covariantDerivative_sq_le (hν : IsCanonicalLineInclusion o ρ cov covL J P JL κ ν)
    (θ : SmoothForm I M ℝ 1) {χ : Π y : M, V y} {α : Π y : M, L y}
    (hαχ : ∀ y, ν y (α y) = P y (χ y)) {x : M}
    (hP : MDiffAt (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (P y)) x)
    (hχ : MDiffAt (T% χ) x) (hα : MDiffAt (T% α) x) :
    ‖covL.addOneForm (smulRightOneForm θ JL) α x‖ ^ 2 ≤
      ((cov.addOneForm (smulRightOneForm θ J)).projected P).innerCovariantDerivative
        (fun y ↦ P y (χ y)) (fun y ↦ P y (χ y)) x := by
  rw [← hν.innerCovariantDerivative_eq θ hαχ hP hχ hα]
  exact (Real.le_sqrt (norm_nonneg (covL.addOneForm (smulRightOneForm θ JL) α x))
    (innerCovariantDerivative_self_nonneg _ _ _)).1 (norm_le_sqrt_innerCovariantDerivative _ _ x)

end Projected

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

include hL hν in
/-- The coordinates `f + i g` of `α` in a local unit section `e` of the line are differentiable, and
so is `χ - φ` for `φ = f ν e + g J (ν e)`. Near `x`, `φ = P χ`, so `χ - φ` and `χ - P χ` have the
same covariant derivative at `x`. -/
private theorem mdifferentiableAt_coordinates_and_apply_sub_eq (θ : SmoothForm I M ℝ 1)
    {χ φ : Π y : M, V y} {α e : Π y : M, L y} {x : M} (hχ : MDiffAt (T% χ) x)
    (hα : MDiffAt (T% α) x) (he : MDiffAt (T% e) x) (he₁ : ∀ᶠ y in 𝓝 x, ‖e y‖ = 1)
    (hJ : MDiffAt (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (J y)) x)
    (hαχ : ∀ y, ν y (α y) = P y (χ y))
    (hφ : φ = (fun y ↦ ⟪e y, α y⟫_ℝ) • (fun y ↦ ν y (e y)) +
      (fun y ↦ ⟪JL y (e y), α y⟫_ℝ) • fun y ↦ J y (ν y (e y))) :
    MDiffAt (T% fun y ↦ ν y (e y)) x ∧ MDiffAt (fun y ↦ ⟪e y, α y⟫_ℝ) x ∧
      MDiffAt (fun y ↦ ⟪JL y (e y), α y⟫_ℝ) x ∧ MDiffAt (T% fun y ↦ χ y - φ y) x ∧
      cov.addOneForm (smulRightOneForm θ J) (fun y ↦ χ y - φ y) x =
        cov.addOneForm (smulRightOneForm θ J) (fun y ↦ χ y - P y (χ y)) x := by
  have : IsContMDiffRiemannianBundle I 1 F' L := .of_le (n := ∞) (by simp)
  have hu : MDiffAt (T% fun y ↦ ν y (e y)) x :=
    ((hν.contMDiff x).mdifferentiableAt (by simp)).clm_bundle_apply he
  have hf : MDiffAt (fun y ↦ ⟪e y, α y⟫_ℝ) x := MDifferentiableAt.inner_bundle he hα
  have hg : MDiffAt (fun y ↦ ⟪JL y (e y), α y⟫_ℝ) x := MDifferentiableAt.inner_bundle
    (((hL.contMDiff x).mdifferentiableAt (by simp)).clm_bundle_apply he) hα
  have hβ : MDiffAt (T% fun y ↦ χ y - φ y) x := by
    rw [hφ]
    exact mdifferentiableAt_sub_section hχ (mdifferentiableAt_add_section (hf.smul_section hu)
      (hg.smul_section (hJ.clm_bundle_apply hu)))
  refine ⟨hu, hf, hg, hβ, (cov.addOneForm (smulRightOneForm θ J)).isCovariantDerivativeOnUniv
    |>.congr_of_eventuallyEq_of_mem hβ (he₁.mono fun y hy ↦ ?_)⟩
  simp only [← hαχ, apply_eq_inner_smul_add_inner_smul hL hν hy (α y), hφ]
  rfl

end Line

/-! ### The section of the line defined by a spinor -/

section Section

variable [FiniteDimensional ℂ W] {Ω : M → ⋀[ℝ]^2 U} (hQ : ∀ v, Q v = -‖v‖ ^ 2)
  (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
  (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2) (hkl : 2 + 2 = finrank ℝ U)
  (hΩ : ∀ y, o.hodgeStar hkl (Ω y) = Ω y) (hκJ : ∀ y s, κ y (J y s) = Complex.I • κ y s)
  (hPκ : ∀ y (s : V y) (ψ : positiveHalfSpinors o ρ), κ y s = ψ →
    κ y (P y s) = cliffordProjection o ρ (Ω y) ψ)
  (hν : IsCanonicalLineInclusion o ρ cov covL J P JL κ ν)

include hQ hρ h₂ hΩ hκJ hPκ hν in
/-- In a unit vector `e` of the line, the canonical component of a positive spinor `s` is
`P s = ν (⟪ν e, s⟫ e + ⟪ν (J_L e), s⟫ J_L e)`. -/
private theorem proj_apply_eq_apply_inner_smul_add_inner_smul {y : M} {e : L y} (he : ‖e‖ = 1)
    {s : V y} (hs : κ y s ∈ positiveHalfSpinors o ρ) :
    P y s = ν y (⟪ν y e, s⟫_ℝ • e + ⟪ν y (JL y e), s⟫_ℝ • JL y e) := by
  set u₀ : positiveHalfSpinors o ρ := ⟨κ y (ν y e), hν.mem_positiveHalfSpinors y e⟩
  have hu₀ : cliffordProjection o ρ (Ω y) u₀ = u₀ :=
    Subtype.ext (by rw [← hPκ y _ u₀ rfl, hν.proj_apply])
  have hu₁ : ‖u₀‖ = 1 := by
    rw [← he, ← hν.norm_apply y e, ← (κ y).norm_map]
    rfl
  have h := cliffordProjection_apply_eq_inner_smul o hQ hkl (hΩ y) hρ h₂ hu₀ hu₁ ⟨κ y s, hs⟩
  -- `κ` carries real inner products to the real parts of complex ones.
  have hκ (a b : V y) : ⟪a, b⟫_ℝ = (⟪κ y a, κ y b⟫_ℂ).re := by
    rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
      ← RCLike.re_to_complex,
      re_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two, ← map_add,
      (κ y).norm_map, (κ y).norm_map, (κ y).norm_map]
  have him : ⟪ν y (JL y e), s⟫_ℝ = (⟪κ y (ν y e), κ y s⟫_ℂ).im := by
    rw [hκ, hν.apply_comm, hκJ, inner_smul_left]
    simp
  apply (κ y).injective
  rw [hPκ y s ⟨_, hs⟩ rfl, h, him, map_add, map_smul, map_smul, hν.apply_comm, map_add,
    map_smul, map_smul, hκJ, Submodule.coe_smul, Submodule.coe_inner, hκ]
  conv_lhs => rw [← Complex.re_add_im ⟪_, _⟫_ℂ]
  rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]

variable [IsContMDiffRiemannianBundle I ∞ F' L]

include hQ hρ h₂ hΩ hκJ hPκ hν in
/-- The canonical component `P s` of a positive spinor `s` lies in the image of the Hermitian line
`L` under the inclusion `ν`. -/
theorem IsCanonicalLineInclusion.exists_apply_eq (hL : covL.IsHermitianLine JL) {y : M} {s : V y}
    (hs : κ y s ∈ positiveHalfSpinors o ρ) : ∃ a, ν y a = P y s := by
  have : Nontrivial (L y) := Module.nontrivial_of_finrank_pos (R := ℝ) (by
    rw [hL.finrank_fiber y]
    norm_num)
  obtain ⟨e, he⟩ := exists_norm_eq (L y) zero_le_one
  exact ⟨_, (proj_apply_eq_apply_inner_smul_add_inner_smul hQ hρ h₂ hkl hΩ hκJ hPκ hν he hs).symm⟩

variable [FiniteDimensional ℝ E] [T2Space M] [IsContMDiffRiemannianBundle I ∞ F V]

include hQ hρ h₂ hΩ hκJ hPκ hν in
/-- **A smooth positive spinor defines a smooth section of the line.** If `ν` includes the
Hermitian line `L` as the canonical line, then for every smooth spinor `χ` with values in the
positive spinors there is a smooth section `α` of `L` with `ν α = P χ`. It is unique, by
`TauCeti.SeibergWitten.IsCanonicalLineInclusion.injective`. -/
theorem IsCanonicalLineInclusion.exists_contMDiff_apply_eq (hL : covL.IsHermitianLine JL)
    {χ : Π y : M, V y} (hχ : CMDiff ∞ (T% χ))
    (hχP : ∀ y, κ y (χ y) ∈ positiveHalfSpinors o ρ) :
    ∃ α : Π y : M, L y, CMDiff ∞ (T% α) ∧ ∀ y, ν y (α y) = P y (χ y) := by
  -- Near every point the line has a smooth section of unit length.
  have hloc := VectorBundle.exists_contMDiff_section_norm_eq_one I F' L
    (by rw [hL.finrank_eq_two]; norm_num)
  choose α hα using fun y ↦ hν.exists_apply_eq hQ hρ h₂ hkl hΩ hκJ hPκ hL (hχP y)
  refine ⟨α, fun x ↦ ?_, hα⟩
  -- Near `x`, `α` is given by the formula in a local unit section `e`.
  obtain ⟨e, he, N, hN, hxN, he₁⟩ := hloc x
  have hJe : CMDiffAt ∞ (T% fun y ↦ JL y (e y)) x := (hL.contMDiff x).clm_bundle_apply (he x)
  have hg : CMDiffAt ∞ (T% ((fun y ↦ ⟪ν y (e y), χ y⟫_ℝ) • e +
      (fun y ↦ ⟪ν y (JL y (e y)), χ y⟫_ℝ) • fun y ↦ JL y (e y))) x :=
    ((((hν.contMDiff x).clm_bundle_apply (he x)).inner_bundle (hχ x)).smul_section
      (he x)).add_section
      ((((hν.contMDiff x).clm_bundle_apply hJe).inner_bundle (hχ x)).smul_section hJe)
  refine hg.congr_of_eventuallyEq ?_
  filter_upwards [hN.mem_nhds hxN] with y hy
  rw [hν.injective y ((hα y).trans (proj_apply_eq_apply_inner_smul_add_inner_smul hQ hρ h₂ hkl hΩ
    hκJ hPκ hν (he₁ y hy) (hχP y)))]
  rfl

end Section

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
  -- The coordinates of `α` in the frame `e`, and the germ of `β`.
  obtain ⟨hu, hf, hg, hβ, hgerm⟩ := mdifferentiableAt_coordinates_and_apply_sub_eq (cov := cov) hL
    hν θ hχ hα he he₁ hJd hαχ rfl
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
      rw [show (_ + fun y ↦ χ y - _) = χ from funext fun y ↦ add_sub_cancel _ _]
      exact hD)
    (hLθ.frameCoordCLM_covariantDerivative_apply he he₁ hα)
    (L := frameCoordCLM (JL x) (e x) ∘L covL.addOneForm (smulRightOneForm θ JL) α x)
    (D := frameCoordCLM (JL x) (e x) ∘L
      (covL.addOneForm (smulRightOneForm θ JL)).covariantDBar JL j α x)
    (frameCoordCLM_covariantDBar_apply _ JL j α (hLθ.inner_apply_left x) (hLθ.apply_apply x) (e x))
    e'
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
