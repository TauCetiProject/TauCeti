/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.DegreeTwo
public import TauCeti.Geometry.Manifold.DifferentialOperator.LaplaceType.Section
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Exterior.One
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.FormalAdjoint.DifferentialOperator
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom
public import TauCeti.Topology.Algebra.Module.FiniteDimension
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# The exterior covariant derivative of one-forms as a differential operator

Let `∇` be a smooth connection on a vector bundle `V` over a manifold `M`. The exterior covariant
derivative `d_∇ α (X, Y) = ∇_X (α Y) - ∇_Y (α X) - α [X, Y]` of `V`-valued one-forms
(`CovariantDerivative.exteriorCovDerivOne`) is here an operator

`d_∇ : Γ(Hom(TM, V)) → Γ(Λ² T*M ⊗ V)`

between spaces of smooth sections (`CovariantDerivative.smoothExteriorCovDeriv`). It satisfies the
Leibniz rule `d_∇ (f α) = df ∧ α + f d_∇ α`, so it has order at most one, and its geometric
principal symbol is `σ(d_∇)(ξ) α = ξ ∧ α`.

Let `M` carry a smooth Riemannian metric and `∇ᵀ` be a smooth connection on `TM`. The negative
metric trace `d_∇* ω = -tr_g (∇ ω)` of `V`-valued two-forms `ω`, read as sections of
`Hom(TM, Hom(TM, V))`, is an operator `Γ(Λ² T*M ⊗ V) → Γ(Hom(TM, V))` of order at most one
(`CovariantDerivative.smoothExteriorCodifferential`), with symbol `σ(d_∇*)(ξ) ω = -ω(ξ^♯, ·)`.
Together with the formal adjoint `∇*` of the connection
(`CovariantDerivative.smoothFormalAdjoint`) it gives the second-order operator

`d_∇* d_∇ + ∇ ∇* : Γ(Hom(TM, V)) → Γ(Hom(TM, V))`

(`CovariantDerivative.smoothOneFormLaplacian`). Since
`-(ξ ∧ α)(ξ^♯, ·) - ξ ⊗ α(ξ^♯) = -‖ξ‖² α`, it is of Laplace type
(`CovariantDerivative.isSectionLaplaceType_smoothOneFormLaplacian`), hence elliptic. This is the
ellipticity of the system `d_∇ α = ω`, `∇* α = σ` formed by the linearized curvature and the
Coulomb gauge condition. No compatibility of `∇` with a fibre metric, and no relation between `∇ᵀ`
and the metric, is needed for this.

## Main definitions

* `CovariantDerivative.smoothExteriorCovDeriv`: `d_∇` on smooth `V`-valued one-forms.
* `CovariantDerivative.smoothExteriorCodifferential`: `d_∇*` on smooth `V`-valued two-forms.
* `CovariantDerivative.smoothOneFormLaplacian`: the operator `d_∇* d_∇ + ∇ ∇*`.

## Main results

* `CovariantDerivative.smoothExteriorCovDeriv_apply_eq_hom_sub_hom`: `d_∇` as the antisymmetrization
  of the covariant derivative, for a torsion-free connection on the tangent bundle.
* `CovariantDerivative.smoothExteriorCovDeriv_smoothCovariantDerivative_apply`: `d_∇ ∘ ∇` is the
  curvature.
* `CovariantDerivative.smoothExteriorCovDeriv_comp_smoothCovariantDerivative_eq_zero`: for a flat
  connection `d_∇ ∘ ∇ = 0`.
* `CovariantDerivative.smoothExteriorCovDeriv_smul_apply`: the Leibniz rule.
* `CovariantDerivative.smoothExteriorCovDeriv_mem_differentialOperators_one`,
  `CovariantDerivative.smoothExteriorCodifferential_mem_differentialOperators_one`: `d_∇` and
  `d_∇*` have order at most one.
* `CovariantDerivative.sectionPrincipalSymbol_smoothExteriorCovDeriv_apply`,
  `CovariantDerivative.sectionPrincipalSymbol_smoothExteriorCodifferential_apply`: their symbols.
* `CovariantDerivative.isSectionLaplaceType_smoothOneFormLaplacian`: `d_∇* d_∇ + ∇ ∇*` is of
  Laplace type with constant `1`.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter II, §5 (exterior covariant differentiation).
* S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford University Press,
  1990, §2.1 (the operators `d_A` and `d_A*`) and §2.3 (ellipticity of the Coulomb gauge equations).
-/

public section

open Bundle FiberBundle Riemannian.Tensor TauCeti
open scoped ContDiff Manifold

noncomputable section

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  (cov : _root_.CovariantDerivative I F V) [ContMDiffCovariantDerivative cov ∞]

/-! ### The exterior covariant derivative -/

/-- The **exterior covariant derivative** `d_∇` of `V`-valued one-forms
(`CovariantDerivative.exteriorCovDerivOne`), as a real-linear operator from the smooth sections of
`Hom(TM, V)` to the smooth sections of the bundle of `V`-valued alternating two-forms. -/
def smoothExteriorCovDeriv :
    Cₛ^∞⟮I; E →L[ℝ] F, fun x : M ↦ TangentSpace I x →L[ℝ] V x⟯ →ₗ[ℝ]
      Cₛ^∞⟮I; E [⋀^Fin 2]→L[ℝ] F, fun x : M ↦ TangentSpace I x [⋀^Fin 2]→L[ℝ] V x⟯ :=
  (SmoothBundleForm.toContMDiffSectionEquiv I F V 2).toLinearMap ∘ₗ cov.exteriorCovDerivOne ∘ₗ
    SmoothBundleForm.degreeOneEquiv.symm.toLinearMap

/-- `d_∇` on sections is the exterior covariant derivative of the associated one-form. -/
theorem smoothExteriorCovDeriv_apply
    (α : Cₛ^∞⟮I; E →L[ℝ] F, fun x : M ↦ TangentSpace I x →L[ℝ] V x⟯) (x : M) :
    cov.smoothExteriorCovDeriv α x =
      (cov.exteriorCovDerivOne (SmoothBundleForm.degreeOneEquiv.symm α)).val x := by
  simp [smoothExteriorCovDeriv]

/-- The vector-field formula `d_∇ α (X, Y) = ∇_X (α Y) - ∇_Y (α X) - α [X, Y]`. The fields need
only be differentiable at the point of evaluation. -/
theorem smoothExteriorCovDeriv_apply_pair
    (α : Cₛ^∞⟮I; E →L[ℝ] F, fun x : M ↦ TangentSpace I x →L[ℝ] V x⟯)
    {X Y : Π x : M, TangentSpace I x} {x : M} (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    cov.smoothExteriorCovDeriv α x ![X x, Y x] =
      cov (fun y ↦ α y (Y y)) x (X x) - cov (fun y ↦ α y (X y)) x (Y x) -
        α x (VectorField.mlieBracket I X Y x) := by
  simpa [smoothExteriorCovDeriv_apply] using
    cov.exteriorCovDerivOne_apply (SmoothBundleForm.degreeOneEquiv.symm α) hX hY

/-- **The exterior covariant derivative is the antisymmetrized covariant derivative**: for a
torsion-free connection `∇ᵀ` on the tangent bundle, `d_∇ α (u, v) = (∇_u α) v - (∇_v α) u`, for the
connection on `Hom(TM, V)` induced by `∇ᵀ` and `∇`. -/
theorem smoothExteriorCovDeriv_apply_eq_hom_sub_hom
    {covT : _root_.CovariantDerivative I E (TangentSpace I : M → Type _)} (ht : covT.torsion = 0)
    (α : Cₛ^∞⟮I; E →L[ℝ] F, fun x : M ↦ TangentSpace I x →L[ℝ] V x⟯) (x : M)
    (u v : TangentSpace I x) :
    cov.smoothExteriorCovDeriv α x ![u, v] = covT.hom cov α x u v - covT.hom cov α x v u := by
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  have hX' := hX.mdifferentiableAt (x := x) (by simp)
  have hY' := hY.mdifferentiableAt (x := x) (by simp)
  have hα := α.contMDiff.mdifferentiableAt (x := x) (by simp)
  rw [cov.smoothExteriorCovDeriv_apply_pair α hX' hY', hom_apply covT cov hα hY',
    hom_apply covT cov hα hX', ← (torsion_eq_zero_iff covT).1 ht hX' hY', map_sub]
  abel

/-- **The square of the exterior covariant derivative is the curvature**:
`d_∇ (∇σ) (u, v) = R(u, v) σ`. This is `CovariantDerivative.exteriorCovDerivOne_covariantOneForm`
for smooth sections of bundles of forms. -/
theorem smoothExteriorCovDeriv_smoothCovariantDerivative_apply [FiniteDimensional ℝ F]
    (σ : Cₛ^∞⟮I; F, V⟯) (x : M) (u v : TangentSpace I x) :
    cov.smoothExteriorCovDeriv (cov.smoothCovariantDerivative σ) x ![u, v] =
      cov.curvatureTensor x u v (σ x) := by
  have h : SmoothBundleForm.degreeOneEquiv.symm (cov.smoothCovariantDerivative σ) =
      cov.covariantOneForm σ := by
    refine (LinearEquiv.symm_apply_eq _).2 (ContMDiffSection.ext fun y ↦ ?_)
    ext w
    simp
  rw [← cov.exteriorCovDerivOne_covariantOneForm σ x u v, SmoothBundleForm.eval₂_apply,
    smoothExteriorCovDeriv_apply, h]

/-- For a flat connection `d_∇ ∘ ∇ = 0`. -/
theorem smoothExteriorCovDeriv_comp_smoothCovariantDerivative_eq_zero [FiniteDimensional ℝ F]
    (hflat : ∀ x, cov.curvatureTensor x = 0) :
    cov.smoothExteriorCovDeriv ∘ₗ cov.smoothCovariantDerivative = 0 := by
  refine LinearMap.ext fun σ ↦ ContMDiffSection.ext fun x ↦ ContinuousAlternatingMap.ext fun w ↦ ?_
  obtain ⟨u, v, rfl⟩ : ∃ u v, w = ![u, v] := ⟨w 0, w 1, by ext i; fin_cases i <;> rfl⟩
  simp [smoothExteriorCovDeriv_smoothCovariantDerivative_apply, hflat x]

/-- **The Leibniz rule** `d_∇ (f α) = f d_∇ α + df ∧ α` for a smooth function `f` and a smooth
`V`-valued one-form `α`, evaluated on two tangent vectors. -/
theorem smoothExteriorCovDeriv_smul_apply (f : C^∞⟮I, M; ℝ⟯)
    (α : Cₛ^∞⟮I; E →L[ℝ] F, fun x : M ↦ TangentSpace I x →L[ℝ] V x⟯) (x : M)
    (u v : TangentSpace I x) :
    cov.smoothExteriorCovDeriv (f • α) x ![u, v] =
      f x • cov.smoothExteriorCovDeriv α x ![u, v] +
        (mvfderiv I f x u • α x v - mvfderiv I f x v • α x u) := by
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  have hX' := hX.mdifferentiableAt (x := x) (by simp)
  have hY' := hY.mdifferentiableAt (x := x) (by simp)
  have hf := f.contMDiff.mdifferentiableAt (x := x) (by simp)
  have hα (Z : Π x : M, TangentSpace I x) (hZ : MDiffAt (T% Z) x) (w : TangentSpace I x) :
      cov (fun y ↦ (f • α) y (Z y)) x w =
        f x • cov (fun y ↦ α y (Z y)) x w + mvfderiv I f x w • α x (Z x) := by
    have h := cov.isCovariantDerivativeOnUniv.leibniz
      ((α.contMDiff.mdifferentiableAt (x := x) (by simp)).clm_bundle_apply hZ) hf
    have hfα : (fun y ↦ (f • α) y (Z y)) = ⇑f • fun y ↦ α y (Z y) := by
      ext y
      simp [ContMDiffSection.smul_apply]
    rw [hfα, h]
    simp
  rw [cov.smoothExteriorCovDeriv_apply_pair _ hX' hY',
    cov.smoothExteriorCovDeriv_apply_pair _ hX' hY', hα Y hY', hα X hX',
    ContMDiffSection.smul_apply, smul_apply]
  module

/-- The exterior covariant derivative `d_∇` of one-forms is a differential operator of order at most
one. -/
theorem smoothExteriorCovDeriv_mem_differentialOperators_one :
    cov.smoothExteriorCovDeriv ∈
      differentialOperators ℝ C^∞⟮I, M; ℝ⟯
        Cₛ^∞⟮I; E →L[ℝ] F, fun x : M ↦ TangentSpace I x →L[ℝ] V x⟯
        Cₛ^∞⟮I; E [⋀^Fin 2]→L[ℝ] F, fun x : M ↦ TangentSpace I x [⋀^Fin 2]→L[ℝ] V x⟯ 1 := by
  refine mem_differentialOperators_succ_iff.2 fun a ↦
    mem_differentialOperators_zero_iff.2 fun b α ↦ ContMDiffSection.ext fun x ↦ ?_
  ext v
  obtain ⟨u, w, rfl⟩ : ∃ u w, v = ![u, w] := ⟨v 0, v 1, by ext i; fin_cases i <;> rfl⟩
  simp only [smulCommutator_apply_apply, ContMDiffSection.coe_sub, Pi.sub_apply,
    ContMDiffSection.smul_apply, _root_.sub_apply, _root_.smul_apply,
    smoothExteriorCovDeriv_smul_apply]
  module

/-- **The principal symbol of `d_∇`** at a covector `ξ` is exterior multiplication by `ξ`:
`(σ_geom(d_∇)(ξ) α)(u, v) = ξ(u) α(v) - ξ(v) α(u)`. It does not depend on the connection. -/
@[simp]
theorem sectionPrincipalSymbol_smoothExteriorCovDeriv_apply [FiniteDimensional ℝ F] {x : M}
    (hx : I.IsInteriorPoint x) (ξ : TangentSpace I x →L[ℝ] ℝ) (α : TangentSpace I x →L[ℝ] V x)
    (u v : TangentSpace I x) :
    sectionPrincipalSymbol I hx
        ⟨cov.smoothExteriorCovDeriv, cov.smoothExteriorCovDeriv_mem_differentialOperators_one⟩
        ξ α ![u, v] = ξ u • α v - ξ v • α u := by
  obtain ⟨f, rfl⟩ : ∃ f : C^∞⟮I, M; ℝ⟯, mvfderiv I f x = ξ := ⟨_, mvfderiv_covectorLift hx ξ⟩
  obtain ⟨α, rfl⟩ := ContMDiffSection.evalLinearMap_surjective (I := I) (F := E →L[ℝ] F)
    (V := fun x : M ↦ TangentSpace I x →L[ℝ] V x) ∞ x α
  rw [ContMDiffSection.evalLinearMap_apply, sectionPrincipalSymbol_mvfderiv_of_order_one,
    _root_.sub_apply, _root_.smul_apply, smoothExteriorCovDeriv_smul_apply, add_sub_cancel_left]

/-! ### The exterior codifferential of two-forms -/

section Codifferential

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  (covT : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative covT ∞]

/-- The **exterior codifferential** `d_∇* ω = -tr_g (∇ ω)` of `V`-valued two-forms, built with a
smooth connection `∇ᵀ` on the tangent bundle, as a real-linear operator into the smooth sections of
`Hom(TM, V)`. It is the formal adjoint `CovariantDerivative.smoothFormalAdjoint` of the connection
induced on `Hom(TM, V)`, applied to `ω` read as a section of `Hom(TM, Hom(TM, V))`
(`TauCeti.SmoothBundleForm.toBilinearSection`). -/
def smoothExteriorCodifferential :
    Cₛ^∞⟮I; E [⋀^Fin 2]→L[ℝ] F, fun x : M ↦ TangentSpace I x [⋀^Fin 2]→L[ℝ] V x⟯ →ₗ[ℝ]
      Cₛ^∞⟮I; E →L[ℝ] F, fun x : M ↦ TangentSpace I x →L[ℝ] V x⟯ :=
  (covT.hom cov).smoothFormalAdjoint covT ∘ₗ SmoothBundleForm.toBilinearSection ∘ₗ
    (SmoothBundleForm.toContMDiffSectionEquiv I F V 2).symm.toLinearMap

/-- `d_∇*` on sections is the formal adjoint of the induced connection on `Hom(TM, V)`, applied to
the section of bilinear maps of the two-form. -/
theorem smoothExteriorCodifferential_apply
    (η : Cₛ^∞⟮I; E [⋀^Fin 2]→L[ℝ] F, fun x : M ↦ TangentSpace I x [⋀^Fin 2]→L[ℝ] V x⟯) :
    cov.smoothExteriorCodifferential covT η = (covT.hom cov).smoothFormalAdjoint covT
      (SmoothBundleForm.toBilinearSection (SmoothBundleForm.ofContMDiffSection η)) := by
  simp [smoothExteriorCodifferential]

/-- **The Leibniz rule** `d_∇* (f η) = f d_∇* η - η(grad f, ·)` for a smooth function `f` and a
smooth `V`-valued two-form `η`. -/
theorem smoothExteriorCodifferential_smul_apply (f : C^∞⟮I, M; ℝ⟯)
    (η : Cₛ^∞⟮I; E [⋀^Fin 2]→L[ℝ] F, fun x : M ↦ TangentSpace I x [⋀^Fin 2]→L[ℝ] V x⟯) (x : M)
    (v : TangentSpace I x) :
    cov.smoothExteriorCodifferential covT (f • η) x v =
      f x • cov.smoothExteriorCodifferential covT η x v -
        η x ![TauCeti.Manifold.mgradient I f x, v] := by
  have h : SmoothBundleForm.toBilinearSection (SmoothBundleForm.ofContMDiffSection (f • η)) =
      f • SmoothBundleForm.toBilinearSection (SmoothBundleForm.ofContMDiffSection η) := by
    ext y u w
    simp [ContMDiffSection.smul_apply]
  rw [smoothExteriorCodifferential_apply, smoothExteriorCodifferential_apply, h,
    smoothFormalAdjoint_smul]
  simp

/-- The exterior codifferential `d_∇*` of two-forms is a differential operator of order at most
one. -/
theorem smoothExteriorCodifferential_mem_differentialOperators_one :
    cov.smoothExteriorCodifferential covT ∈
      differentialOperators ℝ C^∞⟮I, M; ℝ⟯
        Cₛ^∞⟮I; E [⋀^Fin 2]→L[ℝ] F, fun x : M ↦ TangentSpace I x [⋀^Fin 2]→L[ℝ] V x⟯
        Cₛ^∞⟮I; E →L[ℝ] F, fun x : M ↦ TangentSpace I x →L[ℝ] V x⟯ 1 := by
  refine mem_differentialOperators_succ_iff.2 fun a ↦
    mem_differentialOperators_zero_iff.2 fun b η ↦ ContMDiffSection.ext fun x ↦ ?_
  ext v
  simp only [smulCommutator_apply_apply, ContMDiffSection.coe_sub, Pi.sub_apply,
    ContMDiffSection.smul_apply, _root_.sub_apply, _root_.smul_apply,
    smoothExteriorCodifferential_smul_apply]
  module

/-- **The principal symbol of `d_∇*`** on two-forms at a covector `ξ` is minus the contraction with
the metric dual `ξ^♯` of `ξ`: `(σ_geom(d_∇*)(ξ) η)(v) = -η(ξ^♯, v)`. -/
@[simp]
theorem sectionPrincipalSymbol_smoothExteriorCodifferential_apply [FiniteDimensional ℝ F] {x : M}
    (hx : I.IsInteriorPoint x) (ξ : TangentSpace I x →L[ℝ] ℝ)
    (η : TangentSpace I x [⋀^Fin 2]→L[ℝ] V x) (v : TangentSpace I x) :
    sectionPrincipalSymbol I hx
        ⟨cov.smoothExteriorCodifferential covT,
          cov.smoothExteriorCodifferential_mem_differentialOperators_one covT⟩
        ξ η v = -η ![rieszDual x ξ, v] := by
  obtain ⟨f, rfl⟩ : ∃ f : C^∞⟮I, M; ℝ⟯, mvfderiv I f x = ξ := ⟨_, mvfderiv_covectorLift hx ξ⟩
  obtain ⟨η, rfl⟩ := ContMDiffSection.evalLinearMap_surjective (I := I) (F := E [⋀^Fin 2]→L[ℝ] F)
    (V := fun x : M ↦ TangentSpace I x [⋀^Fin 2]→L[ℝ] V x) ∞ x η
  rw [ContMDiffSection.evalLinearMap_apply, sectionPrincipalSymbol_mvfderiv_of_order_one,
    _root_.sub_apply, _root_.smul_apply, smoothExteriorCodifferential_smul_apply,
    TauCeti.Manifold.mgradient_def]
  abel

/-! ### The Laplacian on one-forms -/

/-- The operator `d_∇* d_∇ + ∇ ∇*` on smooth `V`-valued one-forms, built with a smooth connection
`∇ᵀ` on the tangent bundle. -/
def smoothOneFormLaplacian :
    Cₛ^∞⟮I; E →L[ℝ] F, fun x : M ↦ TangentSpace I x →L[ℝ] V x⟯ →ₗ[ℝ]
      Cₛ^∞⟮I; E →L[ℝ] F, fun x : M ↦ TangentSpace I x →L[ℝ] V x⟯ :=
  cov.smoothExteriorCodifferential covT ∘ₗ cov.smoothExteriorCovDeriv +
    cov.smoothCovariantDerivative ∘ₗ cov.smoothFormalAdjoint covT

/-- Unfolding `CovariantDerivative.smoothOneFormLaplacian`. -/
theorem smoothOneFormLaplacian_def :
    cov.smoothOneFormLaplacian covT =
      cov.smoothExteriorCodifferential covT ∘ₗ cov.smoothExteriorCovDeriv +
        cov.smoothCovariantDerivative ∘ₗ cov.smoothFormalAdjoint covT :=
  (rfl)

/-- The value of `d_∇* d_∇ + ∇ ∇*` on a one-form. -/
theorem smoothOneFormLaplacian_apply
    (α : Cₛ^∞⟮I; E →L[ℝ] F, fun x : M ↦ TangentSpace I x →L[ℝ] V x⟯) :
    cov.smoothOneFormLaplacian covT α =
      cov.smoothExteriorCodifferential covT (cov.smoothExteriorCovDeriv α) +
        cov.smoothCovariantDerivative (cov.smoothFormalAdjoint covT α) :=
  (rfl)

/-- `d_∇* d_∇ + ∇ ∇*` is a differential operator of order at most two. -/
theorem smoothOneFormLaplacian_mem_differentialOperators_two :
    cov.smoothOneFormLaplacian covT ∈
      differentialOperators ℝ C^∞⟮I, M; ℝ⟯
        Cₛ^∞⟮I; E →L[ℝ] F, fun x : M ↦ TangentSpace I x →L[ℝ] V x⟯
        Cₛ^∞⟮I; E →L[ℝ] F, fun x : M ↦ TangentSpace I x →L[ℝ] V x⟯ 2 :=
  Submodule.add_mem _
    (comp_mem_differentialOperators (cov.smoothExteriorCodifferential_mem_differentialOperators_one
      covT) cov.smoothExteriorCovDeriv_mem_differentialOperators_one)
    (comp_mem_differentialOperators cov.smoothCovariantDerivative_mem_differentialOperators_one
      (cov.smoothFormalAdjoint_mem_differentialOperators_one covT))

/-- **The operator `d_∇* d_∇ + ∇ ∇*` on one-forms is of Laplace type** with constant `1`: its
geometric principal symbol is `-‖ξ‖² Id`. In particular it is elliptic
(`TauCeti.IsSectionLaplaceType.isSectionElliptic`). -/
theorem isSectionLaplaceType_smoothOneFormLaplacian [FiniteDimensional ℝ F] :
    IsSectionLaplaceType ⟨cov.smoothOneFormLaplacian covT,
      cov.smoothOneFormLaplacian_mem_differentialOperators_two covT⟩ 1 := by
  refine isSectionLaplaceType_iff.2 ⟨one_pos, fun x hx ξ ↦ ?_⟩
  let D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ _ _ 1 :=
    ⟨cov.smoothExteriorCovDeriv, cov.smoothExteriorCovDeriv_mem_differentialOperators_one⟩
  let D' : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ _ _ 1 :=
    ⟨cov.smoothExteriorCodifferential covT,
      cov.smoothExteriorCodifferential_mem_differentialOperators_one covT⟩
  let N : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ _ _ 1 :=
    ⟨cov.smoothCovariantDerivative, cov.smoothCovariantDerivative_mem_differentialOperators_one⟩
  let N' : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ _ _ 1 :=
    ⟨cov.smoothFormalAdjoint covT, cov.smoothFormalAdjoint_mem_differentialOperators_one covT⟩
  have h := sectionPrincipalSymbol_add hx
    ⟨_, comp_mem_differentialOperators D'.property D.property⟩
    ⟨_, comp_mem_differentialOperators N.property N'.property⟩ ξ
  rw [sectionPrincipalSymbol_comp, sectionPrincipalSymbol_comp] at h
  refine h.trans (LinearMap.ext fun α ↦ ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [D, D', N, N', LinearMap.add_apply, LinearMap.comp_apply, _root_.add_apply,
    sectionPrincipalSymbol_smoothExteriorCodifferential_apply,
    sectionPrincipalSymbol_smoothExteriorCovDeriv_apply,
    sectionPrincipalSymbol_smoothCovariantDerivative_apply,
    sectionPrincipalSymbol_smoothFormalAdjoint_apply, ContinuousLinearMap.smulRight_apply,
    LinearMap.smul_apply, _root_.smul_apply, LinearMap.id_apply, norm_sq_eq_apply_rieszDual]
  module

end Codifferential

end CovariantDerivative
