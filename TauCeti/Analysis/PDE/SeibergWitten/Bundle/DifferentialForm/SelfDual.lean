/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.DifferentialForm
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.SpinCConnection
public import TauCeti.Geometry.Lie.FundamentalVectorField.Character
public import TauCeti.Geometry.Lie.Subgroup.Commutative
public import TauCeti.Geometry.Manifold.DifferentialOperator.ExteriorDerivative
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Curvature.Central
import TauCeti.Geometry.Manifold.VectorBundle.Associated.LinearMap
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.ChartGram
import TauCeti.LinearAlgebra.ExteriorPower.Square

/-!
# Self-dual parts of forms and curvatures in the bundle `Λ⁺` of a `Spinᶜ` structure

Let `s` be a `Spinᶜ` structure of rank four, with bundles of two-vectors `Λ²_s` and of self-dual
two-forms `Λ⁺_s ⊆ Λ²_s` (`TauCeti.SpinCStructure.selfDualTwoFormBundle`). The quadratic map `q` of
the Seiberg–Witten equations takes values in `Λ⁺_s`, while the exterior derivative of a one-form and
the curvature of a connection are differential forms on the base. This file puts both in `Λ⁺_s`.

On the fibres, the self-dual part of an alternating two-form `η` is the element
`η⁺ = (α + ⋆α) / 2` of `Λ⁺_s x`, for the two-vector `α` of `η`
(`TauCeti.SpinCStructure.selfDualPartForm`). For a smooth `Spinᶜ` structure on the tangent bundle of
a Riemannian four-manifold `M`, the self-dual part of a smooth two-form is a smooth section of
`Λ⁺_s`. The proof writes the two-vector of `η` near a point as `½ ∑ᵢⱼ η(Dᵢ, Dⱼ) Fᵢ ∧ Fⱼ`, for the
chart frame `Fᵢ` and its metric-dual frame `Dᵢ`. This gives two objects on `M`.

* The operator `d⁺θ = (dθ)⁺` from smooth one-forms to smooth sections of `Λ⁺_s`, a differential
  operator of order one.
* The self-dual curvature `F_A⁺` of a connection `A` on the determinant circle bundle, a smooth
  section of `Λ⁺_s`, for a connection form of curvature `i F`. If the connection is translated by
  the imaginary one-form `i θ`, then `F_{A + iθ}⁺ = F_A⁺ + d⁺θ`.

As in `TauCeti.SpinCStructure.quadraticTwoFormSelfDual`, a real self-dual form `α` stands for the
imaginary form `i α`.

## Main definitions

* `TauCeti.SpinCStructure.selfDualPartForm`: the self-dual part `⋀²(E x)* → Λ⁺_s x`.
* `TauCeti.SpinCStructure.selfDualPartSection`: the self-dual part of smooth two-forms.
* `TauCeti.SpinCStructure.selfDualDerivSection`: the operator `d⁺`.
* `TauCeti.SpinCStructure.selfDualCurvatureSection`: the self-dual curvature `F_A⁺`.

## Main results

* `TauCeti.SpinCStructure.contMDiff_twoFormBundleEquivAlternatingForm_symm`: the two-vector of a
  smooth two-form is a smooth section of `Λ²_s`.
* `TauCeti.SpinCStructure.selfDualDerivSection_mem_differentialOperators_one`: `d⁺` has order one.
* `TauCeti.SpinCStructure.selfDualCurvatureSection_add_mpullback_proj_mapCoeff`:
  `F_{A + iθ}⁺ = F_A⁺ + d⁺θ`.
* `TauCeti.SpinCStructure.twoFormBundleEquivAlternatingForm_selfDualPartForm`: if `s` induces the
  orientation of `M`, the self-dual part in `Λ⁺_s` is the self-dual part of forms on `M`.

## References

* S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford University Press,
  1990, §1.1.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, Chapter 4.
-/

public section

noncomputable section

open Bundle Module CliffordAlgebra CliffordAlgebra.spinCGroup TauCeti.CliffordAlgebra
  TauCeti.PrincipalBundle
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open scoped ContDiff Manifold InnerProductSpace

universe w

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

/-- The dimension `Fact` makes the model four-space finite-dimensional. -/
local instance : FiniteDimensional ℝ V :=
  .of_fact_finrank_eq_succ 3

/-! ### The model maps -/

namespace TwoFormModel

variable (hQ b) in
/-- The wedge `(v, w) ↦ v ∧ w` of the model vectors, as a continuous real-bilinear map. -/
def wedgeL : VectorModel hQ b →L[ℝ] VectorModel hQ b →L[ℝ] TwoFormModel hQ b :=
  LinearMap.toContinuousBilinearMap <|
    ((TensorProduct.mk ℝ V V).compr₂
      ((toExteriorPower (hQ := hQ) (b := b)).symm.toLinearEquiv.toLinearMap ∘ₗ
        exteriorPower.wedgeTwo)).compl₁₂
      (VectorModel.toVector (hQ := hQ) (b := b)).toLinearEquiv.toLinearMap
      (VectorModel.toVector (hQ := hQ) (b := b)).toLinearEquiv.toLinearMap

/-- The model wedge is `v ∧ w` in `⋀² V`. -/
@[simp]
theorem toExteriorPower_wedgeL_apply_apply (v w : VectorModel hQ b) :
    toExteriorPower (wedgeL hQ b v w) =
      exteriorPower.ιMulti ℝ 2 ![VectorModel.toVector v, VectorModel.toVector w] := by
  simp [wedgeL]

/-- The model wedge is `Spinᶜ(4)`-equivariant. -/
theorem wedgeL_smul_smul (g : SpinC) (v w : VectorModel hQ b) :
    wedgeL hQ b (g • v) (g • w) = g • wedgeL hQ b v w :=
  toExteriorPower.injective <| by
    simp only [toExteriorPower_smul, toExteriorPower_wedgeL_apply_apply,
      VectorModel.toVector_smul, exteriorPower.map_apply_ιMulti_two]

variable (o hQ b) in
/-- **The self-dual part of the model two-vectors**, `α ↦ (α + ⋆α) / 2`, with values in the
self-dual model `Λ⁺`. -/
def selfDualPartL : TwoFormModel hQ b →L[ℝ] selfDual o hQ b :=
  ((2⁻¹ : ℝ) • (ContinuousLinearMap.id ℝ (TwoFormModel hQ b) +
    (hodgeStar o hQ b).toContinuousLinearEquiv.toContinuousLinearMap)).codRestrict _ fun α ↦ by
      simp [add_comm]

/-- The self-dual part is `(α + ⋆α) / 2`. -/
@[simp]
theorem coe_selfDualPartL_apply (α : TwoFormModel hQ b) :
    (selfDualPartL o hQ b α : TwoFormModel hQ b) = (2⁻¹ : ℝ) • (α + hodgeStar o hQ b α) := by
  simp [selfDualPartL]

/-- The self-dual part is `Spinᶜ(4)`-equivariant. -/
theorem selfDualPartL_smul (g : SpinC) (α : TwoFormModel hQ b) :
    selfDualPartL o hQ b (g • α) = g • selfDualPartL o hQ b α :=
  Subtype.ext <| by
    simp only [coe_smul_selfDual, coe_selfDualPartL_apply, hodgeStar_smul, smul_add,
      smul_comm g (2⁻¹ : ℝ)]

end TwoFormModel

open TwoFormModel

/-! ### The self-dual part on the fibres -/

section Fibre

variable {X : Type*} [TopologicalSpace X] {F : Type*} {E : X → Type w}
  [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]

/-- **The wedge in the associated bundles**: the two-vector `v ∧ w` of `E x`, as an element of
`Λ²_s x`, is the descent of the model wedge evaluated on the classes of `v` and `w` in `Λ¹_s x`. -/
theorem bilinearMap_wedgeL_vectorEquiv (s : SpinCStructure F E 4) {x : X} (v w : E x) :
    AssociatedBundle.bilinearMap (P := s.P) (wedgeL hQ b) wedgeL_smul_smul x
        (s.vectorEquiv hQ b x v) (s.vectorEquiv hQ b x w) =
      s.twoFormEquiv hQ b x (exteriorPower.ιMulti ℝ 2 ![v, w]) := by
  obtain ⟨p⟩ := s.nonempty_P x
  rw [vectorEquiv_apply s p, vectorEquiv_apply s p, AssociatedBundle.bilinearMap_mk,
    twoFormEquiv_apply s p]
  congr 1
  apply (toExteriorPower (hQ := hQ) (b := b)).injective
  rw [toExteriorPower_wedgeL_apply_apply, LinearIsometryEquiv.apply_symm_apply,
    LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply,
    exteriorPower.map_apply_ιMulti_two]
  rfl

variable (o hQ b) in
/-- **The self-dual part of a two-form in `Λ⁺_s`**: the linear map `⋀²(E x)* → Λ⁺_s x` that sends
an alternating two-form on `E x` to the self-dual part of its two-vector. -/
def selfDualPartForm (s : SpinCStructure F E 4) (x : X) [FiniteDimensional ℝ (E x)] :
    (E x [⋀^Fin 2]→L[ℝ] ℝ) →ₗ[ℝ] s.selfDualTwoFormBundle o hQ b x :=
  (AssociatedBundle.continuousLinearMap (P := s.P) (selfDualPartL o hQ b) selfDualPartL_smul
    x).toLinearMap ∘ₗ (s.twoFormBundleEquivAlternatingForm hQ b x).symm.toLinearMap

/-- The self-dual part of a two-form, included in `Λ²_s`, is the self-dual part of its
two-vector. -/
@[simp]
theorem selfDualTwoFormBundleInclusion_selfDualPartForm (s : SpinCStructure F E 4) {x : X}
    [FiniteDimensional ℝ (E x)] (η : E x [⋀^Fin 2]→L[ℝ] ℝ) :
    s.selfDualTwoFormBundleInclusion o hQ b (s.selfDualPartForm o hQ b x η) =
      s.selfDualPartTwoFormBundle o hQ b x
        ((s.twoFormBundleEquivAlternatingForm hQ b x).symm η) := by
  rw [selfDualPartForm, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  obtain ⟨p, α, h⟩ := AssociatedBundle.exists_mk
    ((s.twoFormBundleEquivAlternatingForm hQ b x).symm η)
  rw [← h, ContinuousLinearMap.coe_coe, AssociatedBundle.continuousLinearMap_mk,
    selfDualTwoFormBundleInclusion_mk, selfDualPartTwoFormBundle_mk, coe_selfDualPartL_apply]

/-- **A two-form in dual frames.** If `Fᵢ` and `Dᵢ` are finite families of vectors of `E x` with
`v = ∑ᵢ ⟪Fᵢ, v⟫ Dᵢ` for all `v`, then the two-vector of `η` is
`½ ∑ᵢⱼ η(Dᵢ, Dⱼ) Fᵢ ∧ Fⱼ`. -/
theorem twoFormBundleEquivAlternatingForm_symm_eq_sum (s : SpinCStructure F E 4) {x : X}
    [FiniteDimensional ℝ (E x)] {ι : Type*} [Fintype ι] {f d : ι → E x}
    (hfd : ∀ v, ∑ i, ⟪f i, v⟫_ℝ • d i = v) (η : E x [⋀^Fin 2]→L[ℝ] ℝ) :
    (s.twoFormBundleEquivAlternatingForm hQ b x).symm η =
      (2⁻¹ : ℝ) • ∑ i, ∑ j, η ![d i, d j] •
        s.twoFormEquiv hQ b x (exteriorPower.ιMulti ℝ 2 ![f i, f j]) := by
  rw [LinearEquiv.symm_apply_eq]
  ext v
  -- Expand `η(v₀, v₁)` and `η(v₁, v₀)` in the vectors `dᵢ`.
  have h (u w : E x) : ∑ i, ∑ j, η ![d i, d j] * (⟪f i, u⟫_ℝ * ⟪f j, w⟫_ℝ) = η ![u, w] := by
    rw [← ContinuousAlternatingMap.flatL_apply_apply (𝕜 := ℝ) η u w]
    conv_rhs => rw [← hfd u, ← hfd w]
    simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply,
      ContinuousAlternatingMap.flatL_apply_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  have hswap : η ![v 1, v 0] = -η ![v 0, v 1] := by
    simpa using ((ContinuousAlternatingMap.isAlt_toLinearMap₁₂_flatL η).neg (v 0) (v 1)).symm
  rw [hv]
  simp only [map_smul, map_sum, twoFormBundleEquivAlternatingForm_twoFormEquiv,
    _root_.smul_apply, _root_.sum_apply, alternatingFormEquiv_apply,
    exteriorPower.inner_ιMulti_two, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, h, hswap]
  ring

end Fibre

/-! ### Smoothness on the tangent bundle -/

section Smooth

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ EM H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ EM (fun x : M ↦ TangentSpace I x)]
  [ContinuousFiberNorm EM (fun x : M ↦ TangentSpace I x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EM)]
  (s : SpinCStructure EM (fun x : M ↦ TangentSpace I x) 4)
  (hs : ContMDiff (I.prod IC) (I.prod IO) ∞
    (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal) s.frameFiber))

include hs in
/-- **The two-vector of a smooth two-form is smooth.** For a smooth `Spinᶜ` structure on the tangent
bundle of a Riemannian four-manifold and a smooth two-form `η`, the section of `Λ²_s` whose form is
`η` (`TauCeti.SpinCStructure.twoFormBundleEquivAlternatingForm`) is smooth. -/
theorem contMDiff_twoFormBundleEquivAlternatingForm_symm (η : SmoothForm I M ℝ 2) :
    ContMDiff I (I.prod 𝓘(ℝ, TwoFormModel hQ b)) ∞
      (fun x ↦ TotalSpace.mk' (TwoFormModel hQ b) x
        ((s.twoFormBundleEquivAlternatingForm hQ b x).symm (η.val x))) := by
  have : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  intro x
  have hx : x ∈ (trivializationAt EM (TangentSpace I) x).baseSet :=
    mem_baseSet_trivializationAt EM _ x
  -- The classes in `Λ¹_s` of the vectors of the chart frame are smooth, hence so are their wedges.
  have hF (i : Fin (finrank ℝ EM)) :
      ContMDiffAt I (I.prod 𝓘(ℝ, VectorModel hQ b)) ∞
        (fun y ↦ TotalSpace.mk' (VectorModel hQ b) (E := s.vectorBundle hQ b) y
          (s.vectorEquiv hQ b y (Riemannian.Tensor.chartLocalFrame (I := I) x i y))) x :=
    (s.contMDiff_totalSpace_vectorEquiv (hQ := hQ) (b := b) hs _).comp x
      (Riemannian.Tensor.contMDiffAt_chartLocalFrame (n := ∞) x i)
  have hD (i : Fin (finrank ℝ EM)) :=
    Riemannian.Tensor.contMDiffAt_chartDualFrame (I := I) (n := ∞) x hx i
  have hη (i j : Fin (finrank ℝ EM)) : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
      (fun y ↦ η.val y ![Riemannian.Tensor.chartDualFrame (I := I) x i y,
        Riemannian.Tensor.chartDualFrame (I := I) x j y]) x := by
    have h := SmoothBundleForm.contMDiffAt_eval₂ η (hD i) (hD j)
    rw [contMDiffAt_section_iff] at h
    simpa only [Trivial.eq_trivialization M ℝ, Trivial.trivialization_apply,
      SmoothBundleForm.eval₂_apply] using h
  have hsum : ContMDiffAt I (I.prod 𝓘(ℝ, TwoFormModel hQ b)) ∞
      (fun y ↦ TotalSpace.mk' (TwoFormModel hQ b) (E := s.twoFormBundle hQ b) y
        ((2⁻¹ : ℝ) • ∑ i, ∑ j,
          η.val y ![Riemannian.Tensor.chartDualFrame (I := I) x i y,
            Riemannian.Tensor.chartDualFrame (I := I) x j y] •
          AssociatedBundle.bilinearMap (P := s.P) (wedgeL hQ b) wedgeL_smul_smul y
            (s.vectorEquiv hQ b y (Riemannian.Tensor.chartLocalFrame (I := I) x i y))
            (s.vectorEquiv hQ b y (Riemannian.Tensor.chartLocalFrame (I := I) x j y)))) x :=
    (ContMDiffAt.sum_section fun i _ ↦ ContMDiffAt.sum_section fun j _ ↦
      ContMDiffAt.smul_section (hη i j)
        ((hF i).associatedBundleBilinearMap (wedgeL hQ b) wedgeL_smul_smul
          (hF j))).const_smul_section
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [(chartAt H x).open_source.mem_nhds (mem_chart_source H x)] with y hy
  congr 1
  rw [s.twoFormBundleEquivAlternatingForm_symm_eq_sum fun v ↦
    (Riemannian.Tensor.sum_inner_chartDualFrame_smul (I := I) x hy v).2]
  simp only [bilinearMap_wedgeL_vectorEquiv]

local notation "Λ⁺" => selfDual o hQ b

variable (o hQ b) in
/-- **The self-dual part of smooth two-forms**, `η ↦ η⁺`, as a linear map from the smooth sections
of `Λ² T*M` to those of the self-dual two-form bundle `Λ⁺_s` of a smooth `Spinᶜ` structure. -/
def selfDualPartSection :
    Cₛ^∞⟮I; EM [⋀^Fin 2]→L[ℝ] ℝ, fun x : M ↦ TangentSpace I x [⋀^Fin 2]→L[ℝ] Trivial M ℝ x⟯ →ₗ[ℝ]
      Cₛ^∞⟮I; Λ⁺, s.selfDualTwoFormBundle o hQ b⟯ where
  toFun η := ⟨fun x ↦ s.selfDualPartForm o hQ b x (η x),
    (ContMDiff.associatedBundleContinuousLinearMap (selfDualPartL o hQ b) selfDualPartL_smul
      (s.contMDiff_twoFormBundleEquivAlternatingForm_symm (hQ := hQ) (b := b) hs
        (SmoothBundleForm.ofContMDiffSection η))).congr fun x ↦ by
          rw [SmoothBundleForm.coe_ofContMDiffSection]
          rfl⟩
  map_add' η θ := ContMDiffSection.ext fun x ↦ (s.selfDualPartForm o hQ b x).map_add (η x) (θ x)
  map_smul' c η := ContMDiffSection.ext fun x ↦ (s.selfDualPartForm o hQ b x).map_smul c (η x)

/-- The self-dual part of a section is taken pointwise. -/
@[simp]
theorem selfDualPartSection_apply
    (η : Cₛ^∞⟮I; EM [⋀^Fin 2]→L[ℝ] ℝ, fun x : M ↦ TangentSpace I x [⋀^Fin 2]→L[ℝ] Trivial M ℝ x⟯)
    (x : M) : s.selfDualPartSection o hQ b hs η x = s.selfDualPartForm o hQ b x (η x) :=
  (rfl)

/-- The self-dual part is linear over the smooth functions, a differential operator of order
zero. -/
theorem selfDualPartSection_mem_differentialOperators_zero :
    s.selfDualPartSection o hQ b hs ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯
      Cₛ^∞⟮I; EM [⋀^Fin 2]→L[ℝ] ℝ, fun x : M ↦ TangentSpace I x [⋀^Fin 2]→L[ℝ] Trivial M ℝ x⟯
      Cₛ^∞⟮I; Λ⁺, s.selfDualTwoFormBundle o hQ b⟯ 0 :=
  mem_differentialOperators_zero_iff.2 fun f η ↦ ContMDiffSection.ext fun x ↦ by
    rw [selfDualPartSection_apply, ContMDiffSection.smul_apply, ContMDiffSection.smul_apply,
      selfDualPartSection_apply]
    exact (s.selfDualPartForm o hQ b x).map_smul (f x) (η x)

variable (o hQ b) in
/-- **The self-dual exterior derivative** `d⁺ : Γ(Λ¹ T*M) → Γ(Λ⁺_s)`, `d⁺θ = (dθ)⁺`, with values in
the self-dual two-form bundle of a smooth `Spinᶜ` structure on the tangent bundle. -/
def selfDualDerivSection :
    Cₛ^∞⟮I; EM [⋀^Fin 1]→L[ℝ] ℝ, fun x : M ↦ TangentSpace I x [⋀^Fin 1]→L[ℝ] Trivial M ℝ x⟯ →ₗ[ℝ]
      Cₛ^∞⟮I; Λ⁺, s.selfDualTwoFormBundle o hQ b⟯ :=
  s.selfDualPartSection o hQ b hs ∘ₗ mextDerivSection I M 1

/-- `d⁺θ` is the self-dual part of `dθ`. -/
theorem selfDualDerivSection_apply
    (θ : Cₛ^∞⟮I; EM [⋀^Fin 1]→L[ℝ] ℝ, fun x : M ↦ TangentSpace I x [⋀^Fin 1]→L[ℝ] Trivial M ℝ x⟯) :
    s.selfDualDerivSection o hQ b hs θ =
      s.selfDualPartSection o hQ b hs (mextDerivSection I M 1 θ) :=
  (rfl)

/-- `d⁺` is a differential operator of order at most one. -/
theorem selfDualDerivSection_mem_differentialOperators_one :
    s.selfDualDerivSection o hQ b hs ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯
      Cₛ^∞⟮I; EM [⋀^Fin 1]→L[ℝ] ℝ, fun x : M ↦ TangentSpace I x [⋀^Fin 1]→L[ℝ] Trivial M ℝ x⟯
      Cₛ^∞⟮I; Λ⁺, s.selfDualTwoFormBundle o hQ b⟯ 1 := by
  rw [selfDualDerivSection]
  simpa only [zero_add] using comp_mem_differentialOperators
    (s.selfDualPartSection_mem_differentialOperators_zero (o := o) (hQ := hQ) (b := b) hs)
    (mextDerivSection_mem_differentialOperators_one I M 1)

/-! ### The self-dual part of the curvature of the determinant connection -/

variable [I.Boundaryless] [ContMDiffFiberBundle ∞ SpinC s.P I IC]
  {A' : SmoothForm (I.prod (𝓡 1))
    (ManifoldTotalSpace Circle (spinCDetCircleBundle 4 hpos s.P)) (EuclideanSpace ℝ (Fin 1)) 1}

/-- The bracket of the Lie algebra of the circle, read on the model space, is zero. -/
private theorem zero_apply_eq_lie (x y : GroupLieAlgebra (𝓡 1) Circle) :
    (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1))
      x y = ⁅x, y⁆ :=
  (trivial_lie_zero (GroupLieAlgebra (𝓡 1) Circle) _ x y).symm

variable (o hQ b) in
/-- **The self-dual curvature of the determinant connection**, `F_A⁺` as a smooth section of `Λ⁺_s`:
the self-dual part of the real two-form `F` on the base for which the curvature of the connection
form `A'` on the determinant circle bundle is `i F`. The bracket of the Lie algebra of the circle
vanishes, and that algebra is read as `ℝ` through the weight of the identity character. -/
def selfDualCurvatureSection (hA' : IsConnectionForm A') :
    Cₛ^∞⟮I; Λ⁺, s.selfDualTwoFormBundle o hQ b⟯ :=
  s.selfDualPartSection o hQ b hs (SmoothBundleForm.toContMDiffSection
    (hA'.curvaturePairing zero_apply_eq_lie
      (ContinuousMonoidHom.groupLieAlgebraWeight_adjointContinuousLinearMap
        (ContinuousMonoidHom.id Circle))))

/-- `F_A⁺` is the self-dual part of the central curvature form of `A'`, for the bracket `β` of the
Lie algebra of the circle read on the model space. -/
theorem selfDualCurvatureSection_apply (hA' : IsConnectionForm A')
    {β : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)}
    (hβ : ∀ x y : GroupLieAlgebra (𝓡 1) Circle, β x y = ⁅x, y⁆) (x : M) :
    s.selfDualCurvatureSection o hQ b hs hA' x =
      s.selfDualPartForm o hQ b x ((hA'.curvaturePairing hβ
        (ContinuousMonoidHom.groupLieAlgebraWeight_adjointContinuousLinearMap
          (ContinuousMonoidHom.id Circle))).val x) := by
  obtain rfl := Lie.eq_zero_of_forall_eq_lie_of_isMulCommutative hβ
  rw [selfDualCurvatureSection, selfDualPartSection_apply,
    SmoothBundleForm.toContMDiffSection_apply]

/-- **The curvature of a translated connection**: translating the determinant connection by the
imaginary one-form `i θ` adds `d⁺θ` to its self-dual curvature. -/
theorem selfDualCurvatureSection_add_mpullback_proj_mapCoeff
    (hA' : IsConnectionForm A') (θ : SmoothForm I M ℝ 1)
    (hA'' : IsConnectionForm
      (A' + SmoothForm.mpullback _ (ManifoldTotalSpace.contMDiff_proj ∞ Circle _ I (𝓡 1))
        (SmoothForm.mapCoeff realToCircleLieAlgebra θ))) :
    s.selfDualCurvatureSection o hQ b hs hA'' =
      s.selfDualCurvatureSection o hQ b hs hA' +
        s.selfDualDerivSection o hQ b hs (SmoothBundleForm.toContMDiffSection θ) := by
  have ha := isAdTensorialForm_mpullback_proj (G := Circle)
    (P := spinCDetCircleBundle 4 hpos s.P) (IG := 𝓡 1)
    (SmoothForm.mapCoeff realToCircleLieAlgebra θ)
  -- The descended form of `π^* (i θ)` is `θ`, as the weight takes the value one at the generator.
  have hθ : descendedPairing
      (ContinuousMonoidHom.groupLieAlgebraWeight_adjointContinuousLinearMap
          (ContinuousMonoidHom.id Circle))
      ⟨_, mem_adTensorialForms.2 ha⟩ = θ := by
    have hL : ((ContinuousMonoidHom.id Circle).groupLieAlgebraWeight (𝓡 1)).comp
        realToCircleLieAlgebra = ContinuousLinearMap.id ℝ ℝ :=
      ContinuousLinearMap.ext_ring <| by
        rw [ContinuousLinearMap.comp_apply, realToCircleLieAlgebra_apply]
        exact (ContinuousMonoidHom.groupLieAlgebraWeight_id_apply _).trans
          imCircleLieAlgebra_mfderiv_circleExp
    rw [eq_comm, eq_descendedPairing_iff, ← SmoothForm.mpullback_mapCoeff,
      SmoothForm.mapCoeff_mapCoeff, hL, SmoothForm.mapCoeff_id, LinearMap.id_apply]
  rw [selfDualCurvatureSection, selfDualCurvatureSection, selfDualDerivSection_apply, ← map_add,
    IsConnectionForm.curvaturePairing_add hA' ha, hθ]
  have hval : ⇑(SmoothBundleForm.toContMDiffSection θ) = θ.val :=
    funext (SmoothBundleForm.toContMDiffSection_apply θ)
  congr 1
  ext x : 1
  simp [mextDerivₗ_apply, hval]

end Smooth

/-! ### Comparison with the self-dual forms of an oriented four-manifold -/

section Oriented

variable {EM H M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace H]
  {I : ModelWithCorners ℝ EM H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ EM] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {om : Manifold.Orientation I M (Fin (2 + 2))}
  {s : SpinCStructure EM (fun x : M ↦ TangentSpace I x) 4}

/-- **The self-dual part in `Λ⁺_s` is the self-dual part of forms**: when `s` induces the
orientation of `M` at `x`, the two-form of `η⁺ ∈ Λ⁺_s x` is the self-dual part `(η + ⋆η) / 2`. -/
theorem twoFormBundleEquivAlternatingForm_selfDualPartForm {x : M}
    (hs : OrthonormalFrameLift.fiberOrientation s (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x
      = om.orientationAt x) (η : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    s.twoFormBundleEquivAlternatingForm hQ b x
        (s.selfDualTwoFormBundleInclusion o hQ b (s.selfDualPartForm o hQ b x η)) =
      selfDualProjCLM om x η := by
  rw [selfDualTwoFormBundleInclusion_selfDualPartForm,
    ← selfDualProjCLM_twoFormBundleEquivAlternatingForm hs, LinearEquiv.apply_symm_apply]

end Oriented

end TauCeti.SpinCStructure
