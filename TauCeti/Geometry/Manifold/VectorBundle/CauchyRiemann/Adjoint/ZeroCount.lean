/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Adjoint.UniqueContinuation
public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.ZeroOne.EulerClass
import TauCeti.Analysis.Complex.Wirtinger.SmulInequality
import TauCeti.Geometry.Manifold.Complex.FundamentalClass
import TauCeti.Geometry.Manifold.ContMDiff.Atlas
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization
import TauCeti.Topology.VectorBundle.ModelFiber
import TauCeti.Topology.VectorBundle.Orientation.Complex.FiberwiseEquiv
import TauCeti.Topology.VectorBundle.Orientation.SectionIndex.AntiCauchyRiemann

/-!
# The zero count for the kernel of the formal adjoint on a line bundle

Let `L` be a complex line bundle over a compact Riemann surface `M`, smooth as a real vector bundle,
with metrics on `TM` and `L` for which `i` is orthogonal, and let `D` be a smooth real
Cauchy–Riemann operator on `L` with formal adjoint `D*`
(`TauCeti.IsRealCauchyRiemannOperator.formalAdjoint`, built from a smooth connection). For a metric
connection the smooth `(0,1)`-forms `η` with `D* η = 0`
(`TauCeti.IsRealCauchyRiemannOperator.kerFormalAdjoint`) represent the cokernel of `D`. This file
counts their zeros against the first Chern number of the bundle `Λ^{0,1} ⊗ L` of `(0,1)`-forms,
which is `c₁(L)[M] + χ(M)` (`TauCeti.evalFundamentalClass_complexEulerClass_zeroOneFormSubmodule`):

* a smooth `(0,1)`-form `η` with `D* η = 0` and finitely many zeros has at most
  `-(c₁(L)[M] + χ(M))` of them
  (`TauCeti.IsRealCauchyRiemannOperator.`
  `ncard_le_neg_evalFundamentalClass_complexEulerClass_add_eulerChar_of_mem_kerFormalAdjoint`);
* on a connected `M`, one vanishing at more than `-(c₁(L)[M] + χ(M))` points is zero
  (`TauCeti.IsRealCauchyRiemannOperator.`
  `eq_zero_of_mem_kerFormalAdjoint_of_neg_evalFundamentalClass_add_eulerChar_lt_ncard`), so the
  kernel of `D*` is zero when `c₁(L)[M] + χ(M) > 0`
  (`TauCeti.IsRealCauchyRiemannOperator.`
  `kerFormalAdjoint_eq_bot_of_evalFundamentalClass_complexEulerClass_add_eulerChar_pos`).

This is the cokernel half of the vanishing theorem of McDuff–Salamon, Theorem C.1.10 (iii), in the
closed case; the kernel half is
`TauCeti.IsRealCauchyRiemannOperator.eq_zero_of_evalFundamentalClass_complexEulerClass_neg`.

## The argument

Each `η` is a section of `Λ^{0,1} ⊗ L` (`TauCeti.SmoothAlmostComplexStructure.zeroOneFormSubmodule`
with its bundle structure `TauCeti.SmoothAlmostComplexStructure.zeroOneFiberBundle`), a complex
line bundle whose model fibre is the one-dimensional coordinate space
`Fin (finrank ℝ ℂ / 2 * finrank ℂ ℂ) → ℂ`. Transporting the bundle structure along a complex-linear
isomorphism of model fibres (`FiberBundle.ofModelFiberHomeomorph`,
`VectorBundle.ofModelFiberContinuousLinearEquiv`) gives it model fibre `ℂ`, without changing its
first Chern class (`TauCeti.complexEulerClass_eq_of_fiberwise`). Read in a chart `i` of a finite
bundle atlas of `L` whose chart domains lie in base sets of trivializations of `Λ^{0,1} ⊗ L`
(`TauCeti.FiniteBundleAtlas.exists_closure_dom_subset_baseSet`), `η` is `(r / b) • σ`, where `r`
is the value at `1` of the reading of `η` in the chart, `σ` a form of the chart frame of
`(0,1)`-forms (`TauCeti.FiniteBundleAtlas.zeroOneFrame`) and `b ≠ 0` the value at `1` of its
reading. So the reading of `η` in the trivialization of `Λ^{0,1} ⊗ L` is `g r`, with `g` the
reading of `σ` divided by `b`, smooth and nowhere zero. The adjoint equation gives
`‖∂r‖ ≤ C ‖r‖` (`TauCeti.FiniteBundleAtlas.`
`norm_complexLinearPartL_fderiv_coord_apply_one_le_of_mem_kerFormalAdjoint`), and the product
rule for the Wirtinger derivative gives `‖∂(g r)‖ ≤ (C + ‖∂g‖ / ‖g‖) ‖g r‖`. This is the
hypothesis of the zero count for sections solving an anti-Cauchy–Riemann inequality
(`TauCeti.Topology.VectorBundle.Orientation.SectionIndex.AntiCauchyRiemann`). The holomorphic charts
carry the complex orientation of `M` to that of `ℂ`
(`TauCeti.localHomologyMap_complexHomologicalOrientation_of_mem_maximalAtlas`), and the
complex-linear trivializations of `Λ^{0,1} ⊗ L` read its complex orientation as that of `ℂ`
(`TauCeti.VectorBundleOrientation.mapOrientation_reindex_complex_eq_orientation`).

## References

* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition, AMS
  Colloquium Publications 52 (2012), Theorem C.1.10 (iii) and its proof (p. 603).
-/

public section

noncomputable section

open Bundle Filter Module Set Topology
open ContinuousLinearMap (antilinearOfOneL)
open scoped Manifold ContDiff RealInnerProductSpace TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure

namespace FiniteBundleAtlas

variable {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ∞ M]
  {L : M → Type} [TopologicalSpace (TotalSpace ℂ L)] [∀ x, AddCommGroup (L x)]
  [∀ x, Module ℝ (L x)] [∀ x, Module ℂ (L x)] [∀ x, IsScalarTower ℝ ℂ (L x)]
  [∀ x, TopologicalSpace (L x)] [∀ x, IsTopologicalAddGroup (L x)] [∀ x, ContinuousSMul ℝ (L x)]
  [FiberBundle ℂ L] [VectorBundle ℂ ℂ L]

local instance instVectorBundleRealAdjointZeroCount : VectorBundle ℝ ℂ L :=
  VectorBundle.restrictScalars ℝ ℂ ℂ L

variable [RiemannianBundle L] [∀ x, ContinuousSMul ℂ (L x)] (A : FiniteBundleAtlas ℂ M ℂ L)
  (i : Fin A.n)

/-- **A `(0,1)`-form on a line bundle in the chart frame.** At a point of the base set of the
trivialization of one-forms where `θ` is a `(0,1)`-form, `θ` is the complex multiple
`(r / bₖ) • eₖ` of any form `eₖ` of the chart frame (`TauCeti.FiniteBundleAtlas.zeroOneFrame`),
where `r` is the value at `1` of the reading of `θ` at the chart point and `bₖ` the value at `1` of
the reading of `eₖ`. -/
private theorem eq_coord_apply_one_div_smul_zeroOneFrame
    {θ : Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] L x} {x : M}
    (hθ : (ofComplexManifold ℂ M).IsZeroOneForm (θ x)) (hx : x ∈ (A.tangentHom.triv i).baseSet)
    (k : Fin (finrank ℝ ℂ)) :
    θ x = (A.tangentHom.coord i θ (A.chart i x) 1 / finBasis ℝ ℂ k) • A.zeroOneFrame i k x := by
  have hx' := A.mem_tangentHom_triv_baseSet_iff.1 hx
  have hxy : (A.chart i).symm (A.chart i x) = x := (A.chart i).left_inv hx'.1
  have hb := (finBasis ℝ ℂ).ne_zero k
  set c := A.tangentHom.coord i θ (A.chart i x) 1 / finBasis ℝ ℂ k
  have hc : A.tangentHom.coord i θ (A.chart i x) =
      A.tangentHom.coord i (c • A.zeroOneFrame i k) (A.chart i x) := by
    rw [coord_tangentHom_smul, coord_zeroOneFrame A i k (hxy.symm ▸ hx),
      coord_tangentHom_eq_antilinearOfOneL A i (hxy.symm ▸ hx) (hxy.symm ▸ hθ)]
    ext v
    simp only [ContinuousLinearMap.antilinearOfOneL_apply_apply, smul_apply,
      smul_eq_mul, c]
    field_simp
  calc θ x = (A.tangentHom.triv i).symmL ℝ x (A.tangentHom.coord i θ (A.chart i x)) :=
        (A.tangentHom.symmL_coord_chart (i := i) hx'.1 hx θ).symm
    _ = (c • A.zeroOneFrame i k) x := by
        rw [hc]; exact A.tangentHom.symmL_coord_chart (i := i) hx'.1 hx _

end FiniteBundleAtlas

/-! ### The bundle of `(0,1)`-forms with model fibre `ℂ` -/

section ZeroOneBundle

variable {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ∞ M]
  {L : M → Type} [TopologicalSpace (TotalSpace ℂ L)] [∀ x, AddCommGroup (L x)]
  [∀ x, Module ℝ (L x)] [∀ x, Module ℂ (L x)] [∀ x, IsScalarTower ℝ ℂ (L x)]
  [∀ x, TopologicalSpace (L x)] [∀ x, IsTopologicalAddGroup (L x)] [∀ x, ContinuousSMul ℝ (L x)]
  [∀ x, ContinuousSMul ℂ (L x)] [FiberBundle ℂ L] [VectorBundle ℂ ℂ L]

local instance instVectorBundleRealZeroOneBundleAdjointZeroCount : VectorBundle ℝ ℂ L :=
  VectorBundle.restrictScalars ℝ ℂ ℂ L

variable [ContMDiffVectorBundle ∞ ℂ L 𝓘(ℝ, ℂ)]

/-- The total space of `Λ^{0,1} ⊗ L` carries the topology induced from the one-forms. -/
local instance instTopologicalSpaceZeroOneAdjointZeroCount :
    TopologicalSpace (TotalSpace (Fin (finrank ℝ ℂ / 2 * finrank ℂ ℂ) → ℂ)
      fun x : M ↦ (ofComplexManifold ℂ M).zeroOneFormSubmodule (V := L) x) :=
  subbundleTopology (ℂ →L[ℝ] ℂ) ((ofComplexManifold ℂ M).zeroOneFormSubmodule (V := L))

/-- `Λ^{0,1} ⊗ L` with its bundle structure from local smooth frames. -/
local instance instFiberBundleZeroOneAdjointZeroCount :
    FiberBundle (Fin (finrank ℝ ℂ / 2 * finrank ℂ ℂ) → ℂ)
      fun x : M ↦ (ofComplexManifold ℂ M).zeroOneFormSubmodule (V := L) x :=
  (ofComplexManifold ℂ M).zeroOneFiberBundle (F := ℂ) (V := L) ∞ le_rfl

local instance instVectorBundleZeroOneAdjointZeroCount :
    VectorBundle ℂ (Fin (finrank ℝ ℂ / 2 * finrank ℂ ℂ) → ℂ)
      fun x : M ↦ (ofComplexManifold ℂ M).zeroOneFormSubmodule (V := L) x :=
  (ofComplexManifold ℂ M).zeroOneVectorBundle (F := ℂ) (V := L) ∞ le_rfl

local instance instVectorBundleRealZeroOneAdjointZeroCount :
    VectorBundle ℝ (Fin (finrank ℝ ℂ / 2 * finrank ℂ ℂ) → ℂ)
      fun x : M ↦ (ofComplexManifold ℂ M).zeroOneFormSubmodule (V := L) x :=
  VectorBundle.restrictScalars ℝ ℂ _ _

local instance instContMDiffVectorBundleZeroOneAdjointZeroCount :
    ContMDiffVectorBundle ∞ (Fin (finrank ℝ ℂ / 2 * finrank ℂ ℂ) → ℂ)
      (fun x : M ↦ (ofComplexManifold ℂ M).zeroOneFormSubmodule (V := L) x) 𝓘(ℝ, ℂ) :=
  (ofComplexManifold ℂ M).zeroOneContMDiffVectorBundle (F := ℂ) (V := L) ∞ le_rfl

/-- A complex-linear identification of the model fibre of `Λ^{0,1} ⊗ L` with `ℂ`. -/
private def zeroOneModelEquiv : (Fin (finrank ℝ ℂ / 2 * finrank ℂ ℂ) → ℂ) ≃L[ℂ] ℂ :=
  ContinuousLinearEquiv.ofFinrankEq
    (by rw [finrank_zeroOneFormSubmodule_model_eq_one, finrank_self])

/-- The total space of `Λ^{0,1} ⊗ L` with model fibre `ℂ` carries the topology induced from the
original total space. -/
local instance instTopologicalSpaceZeroOneModelAdjointZeroCount :
    TopologicalSpace
      (TotalSpace ℂ fun x : M ↦ (ofComplexManifold ℂ M).zeroOneFormSubmodule (V := L) x) :=
  totalSpaceModelFiberInduced (Fin (finrank ℝ ℂ / 2 * finrank ℂ ℂ) → ℂ) ℂ _

omit [ContMDiffVectorBundle ∞ ℂ L 𝓘(ℝ, ℂ)] in
/-- The topology of `Λ^{0,1} ⊗ L` with model fibre `ℂ` is induced from the original one. -/
private theorem isInducing_zeroOneModel :
    IsInducing fun p : TotalSpace ℂ
        (fun x : M ↦ (ofComplexManifold ℂ M).zeroOneFormSubmodule (V := L) x) ↦
      TotalSpace.mk' (Fin (finrank ℝ ℂ / 2 * finrank ℂ ℂ) → ℂ)
        (E := fun x : M ↦ (ofComplexManifold ℂ M).zeroOneFormSubmodule (V := L) x) p.proj p.snd :=
  isInducing_totalSpaceModelFiberInduced _ _ _

/-- `Λ^{0,1} ⊗ L` with model fibre `ℂ`, through `zeroOneModelEquiv`. -/
private local instance instFiberBundleZeroOneModelAdjointZeroCount :
    FiberBundle ℂ fun x : M ↦ (ofComplexManifold ℂ M).zeroOneFormSubmodule (V := L) x :=
  FiberBundle.ofModelFiberHomeomorph _ zeroOneModelEquiv.toHomeomorph isInducing_zeroOneModel

private local instance instVectorBundleZeroOneModelAdjointZeroCount :
    VectorBundle ℂ ℂ fun x : M ↦ (ofComplexManifold ℂ M).zeroOneFormSubmodule (V := L) x :=
  VectorBundle.ofModelFiberContinuousLinearEquiv _ zeroOneModelEquiv isInducing_zeroOneModel

private local instance instVectorBundleRealZeroOneModelAdjointZeroCount :
    VectorBundle ℝ ℂ fun x : M ↦ (ofComplexManifold ℂ M).zeroOneFormSubmodule (V := L) x :=
  VectorBundle.restrictScalars ℝ ℂ ℂ
    fun x : M ↦ (ofComplexManifold ℂ M).zeroOneFormSubmodule (V := L) x

/-- The preferred trivializations of `Λ^{0,1} ⊗ L` for the two model fibres have the same base
set. -/
private theorem baseSet_trivializationAt_zeroOneModel (b : M) :
    (trivializationAt ℂ (fun x : M ↦ (ofComplexManifold ℂ M).zeroOneFormSubmodule (V := L) x)
      b).baseSet =
    (trivializationAt (Fin (finrank ℝ ℂ / 2 * finrank ℂ ℂ) → ℂ)
      (fun x : M ↦ (ofComplexManifold ℂ M).zeroOneFormSubmodule (V := L) x) b).baseSet := by
  rw [FiberBundle.trivializationAt_ofModelFiberHomeomorph, Trivialization.transModelFiber_baseSet]

/-- The preferred trivialization of `Λ^{0,1} ⊗ L` with model fibre `ℂ` reads through
`zeroOneModelEquiv` the coordinate of the original one. -/
private theorem snd_trivializationAt_zeroOneModel (b : M)
    (p : TotalSpace ℂ (fun x : M ↦ (ofComplexManifold ℂ M).zeroOneFormSubmodule (V := L) x)) :
    (trivializationAt ℂ (fun x : M ↦ (ofComplexManifold ℂ M).zeroOneFormSubmodule (V := L) x)
      b p).2 =
    zeroOneModelEquiv (trivializationAt (Fin (finrank ℝ ℂ / 2 * finrank ℂ ℂ) → ℂ)
      (fun x : M ↦ (ofComplexManifold ℂ M).zeroOneFormSubmodule (V := L) x) b
        ⟨p.proj, p.snd⟩).2 :=
  FiberBundle.trivializationAt_ofModelFiberHomeomorph_snd _ _ _ b p

/-- The first Chern class of `Λ^{0,1} ⊗ L` does not depend on the model fibre. -/
private theorem complexEulerClass_zeroOneModel :
    complexEulerClass ℂ (fun x : M ↦ (ofComplexManifold ℂ M).zeroOneFormSubmodule (V := L) x)
        (finrank_self ℂ) =
      complexEulerClass (Fin (finrank ℝ ℂ / 2 * finrank ℂ ℂ) → ℂ)
        (fun x : M ↦ (ofComplexManifold ℂ M).zeroOneFormSubmodule (V := L) x)
        finrank_zeroOneFormSubmodule_model_eq_one :=
  complexEulerClass_eq_of_fiberwise finrank_zeroOneFormSubmodule_model_eq_one (finrank_self ℂ)
    (φ := fun _ ↦ ContinuousLinearEquiv.refl ℂ _) isInducing_zeroOneModel.continuous

/-- A `(0,1)`-form, as a section of the bundle `Λ^{0,1} ⊗ L` of `(0,1)`-forms. -/
private def zeroOneSection (θ : Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] L x)
    (hθ : ∀ x, (ofComplexManifold ℂ M).IsZeroOneForm (θ x)) (x : M) :
    (ofComplexManifold ℂ M).zeroOneFormSubmodule (V := L) x :=
  ⟨θ x, ((ofComplexManifold ℂ M).mem_zeroOneFormSubmodule_iff x _).2 (hθ x)⟩

/-- A `(0,1)`-form smooth on `U` as a one-form is smooth on `U` as a section of `Λ^{0,1} ⊗ L`. -/
private theorem contMDiffOn_zeroOneSection {θ : Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] L x}
    (hθ : ∀ x, (ofComplexManifold ℂ M).IsZeroOneForm (θ x)) {U : Set M}
    (hs : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ →L[ℝ] ℂ)) ∞
      (fun x ↦ TotalSpace.mk' (ℂ →L[ℝ] ℂ) (E := fun y ↦ TangentSpace 𝓘(ℝ, ℂ) y →L[ℝ] L y) x
        (θ x)) U) :
    ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, Fin (finrank ℝ ℂ / 2 * finrank ℂ ℂ) → ℂ)) ∞
      (fun x ↦ TotalSpace.mk' (Fin (finrank ℝ ℂ / 2 * finrank ℂ ℂ) → ℂ) x
        (zeroOneSection θ hθ x)) U := by
  refine ((ofComplexManifold ℂ M).contMDiff_zeroOneFormProjection (F := ℂ) (V := L) ∞ le_rfl
    |>.comp_contMDiffOn hs).congr fun x _ ↦ ?_
  simp only [Function.comp_apply, zeroOneFormProjection_apply]
  exact congrArg (TotalSpace.mk x) (zeroOnePartToRange_coe _ x (zeroOneSection θ hθ x)).symm

/-- A smooth `(0,1)`-form is a continuous section of `Λ^{0,1} ⊗ L` with model fibre `ℂ`. -/
private theorem continuous_zeroOneSection {η : Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] L x}
    (hη01 : ∀ x, (ofComplexManifold ℂ M).IsZeroOneForm (η x))
    (hηs : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ →L[ℝ] ℂ)) ∞
      (fun x ↦ TotalSpace.mk' (ℂ →L[ℝ] ℂ) (E := fun y ↦ TangentSpace 𝓘(ℝ, ℂ) y →L[ℝ] L y) x
        (η x))) :
    Continuous fun x ↦ TotalSpace.mk' ℂ
      (E := fun x : M ↦ (ofComplexManifold ℂ M).zeroOneFormSubmodule (V := L) x) x
        (zeroOneSection η hη01 x) :=
  isInducing_zeroOneModel.continuous_iff.2
    (contMDiffOn_univ.1 (contMDiffOn_zeroOneSection hη01 hηs.contMDiffOn)).continuous

omit [TopologicalSpace (TotalSpace ℂ L)] [FiberBundle ℂ L] [VectorBundle ℂ ℂ L]
  [ContMDiffVectorBundle ∞ ℂ L 𝓘(ℝ, ℂ)] in
private theorem zeroOneSection_eq_zero_iff
    {η : Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] L x}
    (hη01 : ∀ x, (ofComplexManifold ℂ M).IsZeroOneForm (η x)) (x : M) :
    zeroOneSection η hη01 x = 0 ↔ η x = 0 :=
  Submodule.mk_eq_zero _ _

/-- `c₁(Λ^{0,1} ⊗ L)[M] = c₁(L)[M] + χ(M)`, for the bundle of `(0,1)`-forms with model fibre `ℂ`. -/
private theorem evalFundamentalClass_complexEulerClass_zeroOneModel [T2Space M] [CompactSpace M] :
    ((complexHomologicalOrientation M).evalFundamentalClass Complex.finrank_real_complex
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id M)
        (complexEulerClass ℂ
          (fun x : M ↦ (ofComplexManifold ℂ M).zeroOneFormSubmodule (V := L) x) (r := 0)
          (finrank_self ℂ))).down =
      ((complexHomologicalOrientation M).evalFundamentalClass Complex.finrank_real_complex
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id M)
        (complexEulerClass ℂ L (r := 0) (finrank_self ℂ))).down + eulerChar M := by
  rw [complexEulerClass_zeroOneModel]
  exact evalFundamentalClass_complexEulerClass_zeroOneFormSubmodule

/-! ### The reading of a solution of the adjoint equation -/

variable [T2Space M] [RiemannianBundle L] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, ℂ) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, ℂ) ∞ ℂ (fun x : M ↦ TangentSpace 𝓘(ℝ, ℂ) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, ℂ) ∞ ℂ L]
  {D : (Π x : M, L x) → Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] L x}
  (hD : IsRealCauchyRiemannOperator ℂ (ofComplexManifold ℂ M) D)
  (cov : _root_.CovariantDerivative 𝓘(ℝ, ℂ) ℂ L)
  [_root_.CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
  (hDs : ContMDiffCovariantDerivativeOn ℂ ∞ D univ)
  (hJ : ∀ x (u v : TangentSpace 𝓘(ℝ, ℂ) x),
    ⟪ofComplexManifold ℂ M x u, ofComplexManifold ℂ M x v⟫ = ⟪u, v⟫)
  (hV : ∀ x (u v : L x), ⟪Complex.I • u, Complex.I • v⟫ = ⟪u, v⟫)
  (A : FiniteBundleAtlas ℂ M ℂ L) (i : Fin A.n)
  {η : Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] L x}

omit [T2Space M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, ℂ) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, ℂ) ∞ ℂ (fun x : M ↦ TangentSpace 𝓘(ℝ, ℂ) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, ℂ) ∞ ℂ L] in
/-- **The reading of a `(0,1)`-form in `Λ^{0,1} ⊗ L` is a nonvanishing multiple of its chart
reading.** Let the domain of chart `i` lie in the base set of the preferred trivialization of
`Λ^{0,1} ⊗ L` (with model fibre `ℂ`) at the centre of the chart. On the chart image, the reading
of a `(0,1)`-form `θ` in that trivialization is `g • r`, where `r` is the value at `1` of the
reading of `θ` in chart `i` and `g` is smooth and vanishes nowhere.

In chart `i`, `θ` is `(r / b) • σ`, with `σ` a form of the chart frame of `(0,1)`-forms and `b ≠ 0`
the value at `1` of its reading, so `g` is the reading of `σ` divided by `b`. -/
private theorem FiniteBundleAtlas.exists_eqOn_reading_smul
    (hΛ : A.dom i ⊆ (trivializationAt ℂ
      (fun x : M ↦ (ofComplexManifold ℂ M).zeroOneFormSubmodule (V := L) x) (A.center i)).baseSet)
    (hθ : ∀ x, (ofComplexManifold ℂ M).IsZeroOneForm (η x)) :
    ∃ g : ℂ → ℂ, ContDiffOn ℝ ∞ g (A.image i) ∧ (∀ y ∈ A.image i, g y ≠ 0) ∧
      EqOn (fun y ↦ (trivializationAt ℂ
        (fun x : M ↦ (ofComplexManifold ℂ M).zeroOneFormSubmodule (V := L) x) (A.center i)
          (TotalSpace.mk' ℂ ((A.chart i).symm y) (zeroOneSection η hθ ((A.chart i).symm y)))).2)
        (fun y ↦ g y • A.tangentHom.coord i η y 1) (A.image i) := by
  set e₁ := trivializationAt (Fin (finrank ℝ ℂ / 2 * finrank ℂ ℂ) → ℂ)
    (fun x : M ↦ (ofComplexManifold ℂ M).zeroOneFormSubmodule (V := L) x) (A.center i)
  set e := trivializationAt ℂ
    (fun x : M ↦ (ofComplexManifold ℂ M).zeroOneFormSubmodule (V := L) x) (A.center i)
  set k₀ : Fin (finrank ℝ ℂ) := ⟨0, finrank_pos⟩
  have hb : finBasis ℝ ℂ k₀ ≠ 0 := (finBasis ℝ ℂ).ne_zero k₀
  set σ := zeroOneSection (A.zeroOneFrame i k₀) (A.isZeroOneForm_zeroOneFrame i k₀)
  set G : ℂ → ℂ := fun y ↦ (e (TotalSpace.mk' ℂ ((A.chart i).symm y) (σ ((A.chart i).symm y)))).2
  have hdom {y : ℂ} (hy : y ∈ A.image i) : (A.chart i).symm y ∈ A.dom i := A.symm_mem_dom hy
  have hΛ₁ : A.dom i ⊆ e₁.baseSet := hΛ.trans (baseSet_trivializationAt_zeroOneModel _).subset
  refine ⟨fun y ↦ (finBasis ℝ ℂ k₀)⁻¹ * G y, contDiffOn_const.mul ?_, fun y hy ↦ ?_,
    fun y hy ↦ ?_⟩
  · -- `G` is smooth on the chart image: `σ` is smooth as a section of `Λ^{0,1} ⊗ L`.
    have : IsManifold 𝓘(ℝ, ℂ) ∞ M := IsManifold.restrictScalars ℝ ‹_›
    have hS : IsOpen ((A.tangentHom.triv i).baseSet ∩ e₁.baseSet) :=
      (A.tangentHom.triv i).open_baseSet.inter e₁.open_baseSet
    have h1 := (e₁.contMDiffOn_section_iff hS inter_subset_right).1
      ((contMDiffOn_zeroOneSection (A.isZeroOneForm_zeroOneFrame i k₀)
        (A.contMDiffOn_zeroOneFrame i k₀)).mono inter_subset_left)
    have h2 :=
      ((zeroOneModelEquiv.toContinuousLinearMap.restrictScalars ℝ).contDiff.comp_contDiffOn
        (h1.contDiffOn_comp_symm_of_mem_maximalAtlas
          (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, ℂ)) (n := ∞) (A.center i))))
    refine (h2.mono fun y hy ↦ ⟨(A.image_subset_target_inter_preimage_baseSet i hy).1,
      A.tangentHom.dom_subset_baseSet i (hdom hy), hΛ₁ (hdom hy)⟩).congr fun y _ ↦
        snd_trivializationAt_zeroOneModel _ _
  · -- `G` vanishes nowhere, since `σ` does not.
    have hx := hdom hy
    refine mul_ne_zero (inv_ne_zero hb) fun h ↦ ?_
    have h' : e₁.continuousLinearEquivAt ℂ _ (hΛ₁ hx) (σ ((A.chart i).symm y)) = 0 :=
      zeroOneModelEquiv.injective (((snd_trivializationAt_zeroOneModel _ _).symm.trans h).trans
        (map_zero _).symm)
    rw [map_eq_zero_iff _ (e₁.continuousLinearEquivAt ℂ _ (hΛ₁ hx)).injective] at h'
    exact A.zeroOneFrame_ne_zero i k₀ hx (congrArg Subtype.val h')
  · -- `θ` is `(r / b) • σ`.
    have hx := hdom hy
    have hxy : A.chart i ((A.chart i).symm y) = y :=
      (A.chart i).right_inv (A.image_subset_target_inter_preimage_baseSet i hy).1
    have hs : zeroOneSection η hθ ((A.chart i).symm y) =
        (A.tangentHom.coord i η y 1 / finBasis ℝ ℂ k₀) • σ ((A.chart i).symm y) := by
      apply Subtype.ext
      have h := A.eq_coord_apply_one_div_smul_zeroOneFrame i (hθ ((A.chart i).symm y))
        (A.tangentHom.dom_subset_baseSet i hx) k₀
      rw [hxy] at h
      exact h
    simp only [G, hs]
    rw [(e.linear ℂ (hΛ hx)).map_smul, smul_eq_mul, smul_eq_mul]
    ring

include hD hDs hJ hV in
/-- **The reading of a solution of the adjoint equation solves an anti-Cauchy–Riemann inequality.**
Let `η` be a smooth `(0,1)`-form with `D* η = 0`, and let the domain of chart `i` lie in the base
set of the preferred trivialization of `Λ^{0,1} ⊗ L` (with model fibre `ℂ`) at the centre of the
chart. Then the reading `f` of `η` in that trivialization and chart is `C¹` on the chart image and
satisfies `‖∂f‖ ≤ K ‖f‖` there, for a locally bounded `K`.

The reading is `g • r` (`TauCeti.FiniteBundleAtlas.exists_eqOn_reading_smul`), with `r` the value
at `1` of the reading of `η` in chart `i`. The adjoint equation gives `‖∂r‖ ≤ C ‖r‖`
(`TauCeti.FiniteBundleAtlas.`
`norm_complexLinearPartL_fderiv_coord_apply_one_le_of_mem_kerFormalAdjoint`), and multiplying by
`g` keeps such an inequality (`TauCeti.exists_continuousOn_norm_wirtingerDeriv_smul_le`). -/
private theorem FiniteBundleAtlas.contDiffOn_reading_and_norm_wirtingerDeriv_le
    (hΛ : A.dom i ⊆ (trivializationAt ℂ
      (fun x : M ↦ (ofComplexManifold ℂ M).zeroOneFormSubmodule (V := L) x) (A.center i)).baseSet)
    (hη : η ∈ hD.kerFormalAdjoint cov) :
    let hη01 := ((hD.mem_kerFormalAdjoint cov).1 hη).2.1
    let f : ℂ → ℂ := fun y ↦ (trivializationAt ℂ
      (fun x : M ↦ (ofComplexManifold ℂ M).zeroOneFormSubmodule (V := L) x) (A.center i)
        (TotalSpace.mk' ℂ ((A.chart i).symm y) (zeroOneSection η hη01 ((A.chart i).symm y)))).2
    ContDiffOn ℝ 1 f (A.image i) ∧ ∃ K : ℂ → ℝ, (∀ y ∈ A.image i, ∃ B, ∀ᶠ w in 𝓝 y, K w ≤ B) ∧
      ∀ y ∈ A.image i, ‖wirtingerDeriv f y‖ ≤ K y * ‖f y‖ := by
  intro hη01 f
  obtain ⟨g, hg, hg0, hfeq⟩ := A.exists_eqOn_reading_smul i hΛ hη01
  have hU : IsOpen (A.image i : Set ℂ) := (A.image i).isOpen
  -- The value `r` at `1` of the chart reading of `η` is smooth on the chart image.
  have hr : ContDiffOn ℝ ∞ (fun y ↦ A.tangentHom.coord i η y 1) (A.image i) := by
    have h := A.tangentHom.contDiffOn_coord_image ((hD.mem_kerFormalAdjoint cov).1 hη).1 i
    rw [image_tangentHom] at h
    exact h.clm_apply contDiffOn_const
  -- The coefficient `C` of the adjoint equation is continuous on the chart image.
  have hsub : (A.image i : Set ℂ) ⊆
      (A.chart i).target ∩ (A.chart i).symm ⁻¹' (A.tangentHom.triv i).baseSet :=
    fun y hy ↦ ⟨(A.image_subset_target_inter_preimage_baseSet i hy).1,
      A.tangentHom.dom_subset_baseSet i (A.symm_mem_dom hy)⟩
  have hC : ContinuousOn (fun y ↦ A.chartConformalFactor i y *
      ‖A.chartZeroOneZeroOrder i (hD.formalAdjoint cov) y‖ / 2) (A.image i) :=
    (((A.contDiffOn_chartConformalFactor i).continuousOn.mono fun y hy ↦ (hsub hy).1).mul
      ((A.contDiffOn_chartZeroOneZeroOrder i hD cov hDs hJ hV).continuousOn.mono
        hsub).norm).div_const 2
  obtain ⟨K, hK, hfK⟩ := exists_continuousOn_norm_wirtingerDeriv_smul_le hU
    (hg.of_le (by simp)) hg0 (hr.differentiableOn (by simp)) hC fun y hy ↦ by
      have h := A.norm_complexLinearPartL_fderiv_coord_apply_one_le_of_mem_kerFormalAdjoint hD cov
        hJ hη i hy
      rwa [ContinuousLinearMap.complexLinearPartL_apply, ← wirtingerDeriv_eq_complexLinearPart] at h
  refine ⟨((hg.smul hr).of_le (by simp)).congr hfeq,
    K, fun y hy ↦ ⟨_, ((hK.continuousAt (hU.mem_nhds hy)).eventually
      (Iio_mem_nhds (lt_add_one _))).mono fun _ h ↦ h.le⟩, fun y hy ↦ ?_⟩
  -- The reading agrees with `g • r` near `y`, hence so do their Wirtinger derivatives.
  have hW : wirtingerDeriv f y = wirtingerDeriv (fun w ↦ g w • A.tangentHom.coord i η w 1) y := by
    simp only [wirtingerDeriv_eq_complexLinearPart]
    rw [Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hU.mem_nhds hy) hfeq)]
  have hfy : f y = g y • A.tangentHom.coord i η y 1 := hfeq hy
  rw [hW, hfy]
  exact hfK y hy

/-! ### The zero count -/

/-- Chart data at a point `z` for the zero count of a `(0,1)`-form `θ`: a centre `c` whose
preferred chart and preferred trivialization of `Λ^{0,1} ⊗ L` contain `z`, and an open set
`Ω ∋ φ_c z` on which the reading `f` of `θ` is `C¹` and satisfies `‖∂f‖ ≤ K ‖f‖`, for a locally
bounded `K`. -/
private structure ChartData (θ : Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] L x)
    (hθ : ∀ x, (ofComplexManifold ℂ M).IsZeroOneForm (θ x)) (z : M) where
  /-- The centre of the preferred chart and trivialization. -/
  c : M
  /-- The open set of the chart target on which the inequality holds. -/
  Ω : Set ℂ
  /-- The coefficient of the inequality. -/
  K : ℂ → ℝ
  mem_source : z ∈ (chartAt ℂ c).source
  mem_baseSet : z ∈ (trivializationAt ℂ
    (fun x : M ↦ (ofComplexManifold ℂ M).zeroOneFormSubmodule (V := L) x) c).baseSet
  isOpen : IsOpen Ω
  mem : chartAt ℂ c z ∈ Ω
  contDiffOn : ContDiffOn ℝ 1 (fun y ↦ (trivializationAt ℂ
    (fun x : M ↦ (ofComplexManifold ℂ M).zeroOneFormSubmodule (V := L) x) c
      (TotalSpace.mk' ℂ ((chartAt ℂ c).symm y) (zeroOneSection θ hθ ((chartAt ℂ c).symm y)))).2) Ω
  bddAbove : ∀ y ∈ Ω, ∃ B, ∀ᶠ w in 𝓝 y, K w ≤ B
  norm_le : ∀ y ∈ Ω, ‖wirtingerDeriv (fun y ↦ (trivializationAt ℂ
    (fun x : M ↦ (ofComplexManifold ℂ M).zeroOneFormSubmodule (V := L) x) c
      (TotalSpace.mk' ℂ ((chartAt ℂ c).symm y) (zeroOneSection θ hθ ((chartAt ℂ c).symm y)))).2)
        y‖ ≤ K y * ‖(trivializationAt ℂ
    (fun x : M ↦ (ofComplexManifold ℂ M).zeroOneFormSubmodule (V := L) x) c
      (TotalSpace.mk' ℂ ((chartAt ℂ c).symm y) (zeroOneSection θ hθ ((chartAt ℂ c).symm y)))).2‖

include hD hDs hJ hV in
/-- Around every point, a smooth `(0,1)`-form with `D* η = 0` has chart data for the zero count. -/
private theorem nonempty_chartData [CompactSpace M] (hη : η ∈ hD.kerFormalAdjoint cov) :
    Nonempty (∀ z, ChartData η ((hD.mem_kerFormalAdjoint cov).1 hη).2.1 z) := by
  obtain ⟨A, hA⟩ := FiniteBundleAtlas.exists_closure_dom_subset_baseSet (E := ℂ) (F := ℂ) (V := L)
    (F' := ℂ) (V' := fun x : M ↦ (ofComplexManifold ℂ M).zeroOneFormSubmodule (V := L) x)
  choose i hi using A.exists_mem_dom
  choose hf K hK hfK using fun j ↦
    A.contDiffOn_reading_and_norm_wirtingerDeriv_le hD cov hDs hJ hV j (subset_closure.trans (hA j))
      hη
  exact ⟨fun z ↦ ⟨A.center (i z), A.image (i z), K (i z), A.dom_subset_chart_source _ (hi z),
    hA (i z) (subset_closure (hi z)), (A.image _).isOpen, A.mem_image.2 ⟨z, hi z, rfl⟩,
    hf (i z), hK (i z), hfK (i z)⟩⟩

variable [CompactSpace M]

namespace IsRealCauchyRiemannOperator

open VectorBundleOrientation in
include hD hDs hJ hV in
/-- **The zero count for the kernel of the formal adjoint.** On a compact Riemann surface, let `D`
be a smooth real Cauchy–Riemann operator on a complex line bundle `L`, with formal adjoint `D*` for
metrics for which `i` is orthogonal. A smooth `(0,1)`-form `η` with `D* η = 0` and finitely many
zeros has at most `-(c₁(L)[M] + χ(M))` of them. -/
theorem ncard_le_neg_evalFundamentalClass_complexEulerClass_add_eulerChar_of_mem_kerFormalAdjoint
    (hη : η ∈ hD.kerFormalAdjoint cov) (hZ : {x | η x = 0}.Finite) :
    ({x | η x = 0}.ncard : ℤ) ≤
      -(((complexHomologicalOrientation M).evalFundamentalClass Complex.finrank_real_complex
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id M)
        (complexEulerClass ℂ L (r := 0) (finrank_self ℂ))).down + eulerChar M) := by
  obtain ⟨d⟩ := nonempty_chartData hD cov hDs hJ hV hη
  obtain ⟨hηs, hη01, -⟩ := (hD.mem_kerFormalAdjoint cov).1 hη
  have hset : {x | zeroOneSection η hη01 x = 0} = {x | η x = 0} :=
    Set.ext fun x ↦ zeroOneSection_eq_zero_iff hη01 x
  rw [← evalFundamentalClass_complexEulerClass_zeroOneModel, complexEulerClass_def, ← hset]
  exact ncard_le_neg_evalFundamentalClass_eulerClass_of_norm_wirtingerDeriv_le _
    Complex.finrank_real_complex _ (continuous_zeroOneSection hη01 hηs)
    (fun z ↦ chartAt ℂ (d z).c)
    (fun z ↦ trivializationAt ℂ
      (fun x : M ↦ (ofComplexManifold ℂ M).zeroOneFormSubmodule (V := L) x) (d z).c)
    (fun _ ↦ Complex.orientation) (fun z _ ↦ (d z).mem_source) (fun z ↦ (d z).Ω)
    (fun z ↦ (d z).K) (hset ▸ hZ) (fun z _ ↦ (d z).mem_baseSet)
    (fun z _ ↦ Eventually.of_forall fun _ hx ↦
      VectorBundleOrientation.mapOrientation_reindex_complex_eq_orientation _ _ hx)
    (fun z _ ↦ localHomologyMap_complexHomologicalOrientation_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (n := 1) (d z).c) (d z).mem_source)
    (fun z _ ↦ (d z).isOpen) (fun z _ ↦ (d z).mem) (fun z _ ↦ (d z).contDiffOn)
    (fun z _ ↦ (d z).bddAbove) (fun z _ ↦ (d z).norm_le)

open VectorBundleOrientation in
include hD hDs hJ hV in
/-- **A solution of the adjoint equation vanishing at more than `-(c₁(L)[M] + χ(M))` points
vanishes identically.** On a compact connected Riemann surface, let `D` be a smooth real
Cauchy–Riemann operator on a complex line bundle `L`, with formal adjoint `D*` for metrics for which
`i` is orthogonal. A smooth `(0,1)`-form `η` with `D* η = 0` which vanishes on a set `S` with more
than `-(c₁(L)[M] + χ(M))` elements is zero. The condition is `-(c₁(L)[M] + χ(M)) < S.ncard`, and
`Set.ncard` is `0` for an infinite set. -/
theorem eq_zero_of_mem_kerFormalAdjoint_of_neg_evalFundamentalClass_add_eulerChar_lt_ncard
    [ConnectedSpace M] (hη : η ∈ hD.kerFormalAdjoint cov) {S : Set M} (hS : ∀ x ∈ S, η x = 0)
    (hlt : -(((complexHomologicalOrientation M).evalFundamentalClass Complex.finrank_real_complex
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id M)
        (complexEulerClass ℂ L (r := 0) (finrank_self ℂ))).down + eulerChar M) < S.ncard) :
    η = 0 := by
  obtain ⟨d⟩ := nonempty_chartData hD cov hDs hJ hV hη
  obtain ⟨hηs, hη01, -⟩ := (hD.mem_kerFormalAdjoint cov).1 hη
  rw [← evalFundamentalClass_complexEulerClass_zeroOneModel, complexEulerClass_def] at hlt
  funext x
  refine (zeroOneSection_eq_zero_iff hη01 x).1 ?_
  exact eq_zero_of_neg_evalFundamentalClass_eulerClass_lt_ncard_of_norm_wirtingerDeriv_le _
    Complex.finrank_real_complex _ (continuous_zeroOneSection hη01 hηs)
    (fun z ↦ chartAt ℂ (d z).c)
    (fun z ↦ trivializationAt ℂ
      (fun x : M ↦ (ofComplexManifold ℂ M).zeroOneFormSubmodule (V := L) x) (d z).c)
    (fun _ ↦ Complex.orientation) (fun z ↦ (d z).mem_source) (fun z ↦ (d z).Ω)
    (fun z ↦ (d z).K) (fun z ↦ (d z).mem_baseSet)
    (fun z ↦ Eventually.of_forall fun _ hx ↦
      VectorBundleOrientation.mapOrientation_reindex_complex_eq_orientation _ _ hx)
    (fun z ↦ localHomologyMap_complexHomologicalOrientation_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (n := 1) (d z).c) (d z).mem_source)
    (fun z ↦ (d z).isOpen) (fun z ↦ (d z).mem) (fun z ↦ (d z).contDiffOn)
    (fun z ↦ (d z).bddAbove) (fun z ↦ (d z).norm_le)
    (fun y hy ↦ (zeroOneSection_eq_zero_iff hη01 y).2 (hS y hy)) hlt x

include hD hDs hJ hV in
/-- **Vanishing of the kernel of the formal adjoint.** On a compact connected Riemann surface, let
`D` be a smooth real Cauchy–Riemann operator on a complex line bundle `L`, with formal adjoint `D*`
for metrics for which `i` is orthogonal. If `c₁(L)[M] + χ(M) > 0`, the only smooth `(0,1)`-form `η`
with `D* η = 0` is zero. -/
theorem kerFormalAdjoint_eq_bot_of_evalFundamentalClass_complexEulerClass_add_eulerChar_pos
    [ConnectedSpace M]
    (hpos : 0 < ((complexHomologicalOrientation M).evalFundamentalClass Complex.finrank_real_complex
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id M)
        (complexEulerClass ℂ L (r := 0) (finrank_self ℂ))).down + eulerChar M) :
    hD.kerFormalAdjoint cov = ⊥ :=
  (Submodule.eq_bot_iff _).2 fun _ hη ↦
    eq_zero_of_mem_kerFormalAdjoint_of_neg_evalFundamentalClass_add_eulerChar_lt_ncard
      hD cov hDs hJ hV hη (S := ∅) (fun _ h ↦ h.elim) (by rw [ncard_empty]; omega)

end IsRealCauchyRiemannOperator

end ZeroOneBundle

end TauCeti
