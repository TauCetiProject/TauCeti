/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import TauCeti.Analysis.Complex.AppellHumbert.AlternatingForm
public import TauCeti.Analysis.Complex.AppellHumbert.InvariantMetric
public import TauCeti.Algebra.Group.AutomorphyFactor.Map
public import TauCeti.Geometry.Manifold.Algebra.Quotient
public import TauCeti.Geometry.Manifold.Quotient.AutomorphyBundle.Metric
public import TauCeti.Geometry.Manifold.VectorBundle.Holomorphic.ChernConnection.LineBundle
public import TauCeti.Topology.Covering.Quotient.Submodule
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Algebra.GroupAction.TypeTags
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.InnerProductSpace.Complex.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic

/-!
# The Hermitian line bundle of an Appell–Humbert datum

Let `D = (B, χ)` be an Appell–Humbert datum for a discrete subgroup `L` of a finite-dimensional
complex vector space `V` (`TauCeti.AppellHumbertData`), for instance the datum of a Hermitian form
`H`, where `B (u, z) = π H (z, u)` (`TauCeti.AppellHumbertData.ofHermitian`). Its factor of
automorphy `e_l (z) = χ l * exp (B (l, z) + B (l, l) / 2)` defines a holomorphic line bundle
`L(H, χ)` on the complex torus `V / L`, the quotient of `V × ℂ` by
`l • (z, w) = (z + l, e_l (z) w)`. This file constructs this bundle
(`TauCeti.AppellHumbertData.LineBundle`), as the bundle of the automorphy factor `e`, and its
Hermitian metric `exp (-Re B (z, z)) |w|²`, which is `exp (-π H (z, z)) |w|²` for the datum of `H`.

The sections of `L(H, χ)` are the functions `f` on `V` with `f (z + l) = e_l (z) f (z)`
(`TauCeti.AppellHumbertData.lineBundleSectionEquiv`), with the same regularity
(`TauCeti.AppellHumbertData.contMDiffAt_lineBundle_iff` and
`TauCeti.AppellHumbertData.contMDiffAt_lineBundle_iff_real`). So the holomorphic sections are the
theta functions of `D` (`TauCeti.AppellHumbertData.contMDiff_lineBundle_iff_mem_thetaSpace`). The
length of a section `σ` with function `f` is

`‖σ (z mod L)‖² = exp (-Re B (z, z)) |f z|²`

(`TauCeti.AppellHumbertData.norm_sq_lineBundle`).

## Main definitions

* `TauCeti.AppellHumbertData.LineBundle`: the holomorphic line bundle `L(H, χ)` on `V / L`.
* `TauCeti.AppellHumbertData.lineBundleSectionEquiv`: its sections as functions on `V`.
* `TauCeti.AppellHumbertData.lineBundleMetric`: its smooth Hermitian metric.

## References

* Stanford VIGRE notes, *Complex theory of abelian varieties* (2004), Theorems 1.17–1.18 and
  Corollary 1.20.
* C. Birkenhake, H. Lange, *Complex Abelian Varieties*, Chapter 2.
-/

public section

noncomputable section

open Bundle Complex Multiplicative
open TauCeti.AutomorphicBundles (AutomorphyFactor)
open scoped ContDiff Manifold Topology TauCeti.ComplexManifold

namespace TauCeti.AppellHumbertData

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {L : Submodule ℤ V}
  (D : AppellHumbertData L)

/-- The factor of automorphy of an Appell–Humbert datum, with values in the linear automorphisms of
`ℂ`: `e_l (z)` acts on `ℂ` by multiplication. -/
def linearFactor : AutomorphyFactor (Multiplicative L) V (ℂ →L[ℂ] ℂ)ˣ :=
  D.automorphyFactor.map (Units.map (algebraMap ℂ (ℂ →L[ℂ] ℂ)).toMonoidHom)

/-- The linear factor of automorphy is multiplication by `e_l (z)`. -/
@[simp]
theorem coe_linearFactor_apply (g : Multiplicative L) (z : V) (w : ℂ) :
    (D.linearFactor g z).val w = D.factor (toAdd g) z * w := by
  simp [linearFactor, Algebra.algebraMap_eq_smul_one]

/-- The linear factor of automorphy is holomorphic. -/
theorem contDiff_linearFactor (g : Multiplicative L) {n : ℕ∞ω} :
    ContDiff ℂ n fun z ↦ (D.linearFactor g z).val := by
  have h : (fun z ↦ (D.linearFactor g z).val) =
      fun z ↦ D.factor (toAdd g) z • ContinuousLinearMap.id ℂ ℂ := by
    funext z
    ext
    simp
  rw [h]
  simp only [factor_def]
  exact (contDiff_const.mul (((D.form (toAdd g : L)).contDiff.add contDiff_const).cexp)).smul
    contDiff_const

/-- The sections of the linear factor of automorphy are the functions `f` on `V` with
`f (z + l) = e_l (z) f (z)`. -/
theorem mem_sections_linearFactor_iff {f : V → ℂ} :
    f ∈ D.linearFactor.sections ℂ ℂ ↔ ∀ (l : L) (z : V), f (z + l) = D.factor l z * f z := by
  rw [AutomorphyFactor.mem_sections_iff, Multiplicative.forall]
  refine forall₂_congr fun l z ↦ ?_
  rw [Submodule.multiplicative_smul_eq_add, add_comm, Units.smul_def, ContinuousLinearMap.smul_def,
    coe_linearFactor_apply, toAdd_ofAdd]

/-- The Hermitian metric `exp (-Re B (z, z)) Re (conj v w)` on the trivial line bundle on `V`, as a
family of real inner products on `ℂ`. -/
def fiberMetric (z : V) : ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
  Real.exp (-(D.form z z).re) • (innerSL ℝ : ℂ →L[ℝ] ℂ →L[ℝ] ℝ)

/-- The metric `exp (-Re B (z, z)) Re (conj v w)` on the trivial line bundle, evaluated. -/
@[simp]
theorem fiberMetric_apply (z : V) (v w : ℂ) :
    D.fiberMetric z v w = Real.exp (-(D.form z z).re) * inner ℝ v w := by
  simp only [fiberMetric, smul_apply, smul_eq_mul]
  -- `simp` does not apply this lemma, whose left side is conjugate-linear in `v`, over `ℝ`.
  exact congrArg _ (innerSL_apply_apply ℝ v w)

/-- The function `z ↦ B (z, z)` of an Appell–Humbert datum is real smooth. -/
theorem contDiff_form_apply_self {n : ℕ∞ω} : ContDiff ℝ n fun z ↦ D.form z z := by
  simpa using
    ((ContinuousLinearMap.restrictScalarsL ℂ V ℂ ℝ ℝ).comp D.form).contDiff_apply_self (n := n)

/-- The metric `exp (-Re B (z, z)) Re (conj v w)` depends smoothly on `z`. -/
theorem contDiff_fiberMetric : ContDiff ℝ ∞ D.fiberMetric := by
  refine contDiff_clm_apply_iff.2 fun v ↦ contDiff_clm_apply_iff.2 fun w ↦ ?_
  simp only [fiberMetric_apply]
  exact (reCLM.contDiff.comp D.contDiff_form_apply_self).neg.exp.mul contDiff_const

/-- The metric is invariant under the factor of automorphy. -/
theorem fiberMetric_add_factor_mul_factor_mul (l : L) (z : V) (v w : ℂ) :
    D.fiberMetric (z + l) (D.factor l z * v) (D.factor l z * w) = D.fiberMetric z v w := by
  have h := real_inner_smul_smul (D.factor l z) v w
  rw [smul_eq_mul, smul_eq_mul] at h
  rw [fiberMetric_apply, fiberMetric_apply, h, norm_factor_eq_exp_sub, ← mul_assoc,
    ← Real.exp_natCast_mul, ← Real.exp_add]
  congr 2
  push_cast
  ring

variable [FiniteDimensional ℂ V] [DiscreteTopology L]

/-- The core of the line bundle of an Appell–Humbert datum: the vector bundle core on `V ⧸ L` whose
transition functions are the factors of automorphy `e_l`. -/
def lineBundleCore : VectorBundleCore ℂ (AddAction.orbitRel.Quotient L V) ℂ V :=
  L.isQuotientCoveringMap_orbitRelQuotient_mk.automorphyCore D.linearFactor
    fun g ↦ (D.contDiff_linearFactor g (n := 0)).continuous

omit [FiniteDimensional ℂ V] in
/-- The core of the line bundle of an Appell–Humbert datum is that of the automorphy bundle of its
linear factor of automorphy, for the covering `V → V ⧸ L`. -/
theorem lineBundleCore_def : D.lineBundleCore =
    L.isQuotientCoveringMap_orbitRelQuotient_mk.automorphyCore D.linearFactor
      fun g ↦ (D.contDiff_linearFactor g (n := 0)).continuous :=
  (rfl)

/-- The transition functions of the line bundle of an Appell–Humbert datum are holomorphic. -/
instance isContMDiff_lineBundleCore {n : ℕ∞ω} : D.lineBundleCore.IsContMDiff 𝓘(ℂ, V) n :=
  L.isQuotientCoveringMap_orbitRelQuotient_mk.isContMDiff_automorphyCore _ _
    (isLocalDiffeomorph_addQuotientMk (I := 𝓘(ℂ, V)))
    fun g ↦ (D.contDiff_linearFactor g).contMDiff

/-- **The line bundle `L(H, χ)`** of an Appell–Humbert datum on the complex torus `V ⧸ L`. -/
@[expose]
def LineBundle (x : AddAction.orbitRel.Quotient L V) : Type :=
  D.lineBundleCore.Fiber x

omit [FiniteDimensional ℂ V] in
/-- The fibres of `L(H, χ)` are those of its core. -/
theorem lineBundle_def : D.LineBundle = D.lineBundleCore.Fiber :=
  rfl

section Instances

variable (x : AddAction.orbitRel.Quotient L V)

instance instTopologicalSpaceLineBundle :
    TopologicalSpace (D.LineBundle x) :=
  inferInstanceAs (TopologicalSpace ℂ)
instance instAddCommGroupLineBundle :
    AddCommGroup (D.LineBundle x) :=
  inferInstanceAs (AddCommGroup ℂ)
instance instModuleComplexLineBundle :
    Module ℂ (D.LineBundle x) :=
  inferInstanceAs (Module ℂ ℂ)
instance instModuleRealLineBundle :
    Module ℝ (D.LineBundle x) :=
  inferInstanceAs (Module ℝ ℂ)
instance instIsScalarTowerLineBundle :
    IsScalarTower ℝ ℂ (D.LineBundle x) :=
  inferInstanceAs (IsScalarTower ℝ ℂ ℂ)
instance instIsTopologicalAddGroupLineBundle :
    IsTopologicalAddGroup (D.LineBundle x) :=
  inferInstanceAs (IsTopologicalAddGroup ℂ)
instance instContinuousSMulComplexLineBundle :
    ContinuousSMul ℂ (D.LineBundle x) :=
  inferInstanceAs (ContinuousSMul ℂ ℂ)
instance instContinuousSMulRealLineBundle :
    ContinuousSMul ℝ (D.LineBundle x) :=
  inferInstanceAs (ContinuousSMul ℝ ℂ)
instance instTopologicalSpaceTotalSpaceLineBundle :
    TopologicalSpace (TotalSpace ℂ D.LineBundle) :=
  inferInstanceAs (TopologicalSpace D.lineBundleCore.TotalSpace)
instance instFiberBundleLineBundle :
    FiberBundle ℂ D.LineBundle :=
  inferInstanceAs (FiberBundle ℂ D.lineBundleCore.Fiber)
/-- `L(H, χ)` is a complex vector bundle, with fibre `ℂ`: a line bundle. -/
instance instVectorBundleComplexLineBundle :
    VectorBundle ℂ ℂ D.LineBundle :=
  inferInstanceAs (VectorBundle ℂ ℂ D.lineBundleCore.Fiber)
instance instVectorBundleRealLineBundle :
    VectorBundle ℝ ℂ D.LineBundle :=
  VectorBundle.restrictScalars ℝ ℂ ℂ D.LineBundle
/-- `L(H, χ)` is a holomorphic line bundle. -/
instance instContMDiffVectorBundleLineBundle {n : ℕ∞ω} :
    ContMDiffVectorBundle n ℂ D.LineBundle 𝓘(ℂ, V) :=
  inferInstanceAs (ContMDiffVectorBundle n ℂ D.lineBundleCore.Fiber 𝓘(ℂ, V))

end Instances

/-! ### Sections

By definition, the fibres of `LineBundle` are those of `lineBundleCore`, which is the core
`IsQuotientCoveringMap.automorphyCore` of the linear factor of automorphy. So the results on
automorphy bundles apply directly to the sections of `L(H, χ)` and to its metric.
-/

/-- **The sections of `L(H, χ)`** are the functions `f` on `V` with `f (z + l) = e_l (z) f (z)`
(`TauCeti.AppellHumbertData.mem_sections_linearFactor_iff`): the function of `σ` gives at `z` the
coordinate of `σ (z mod L)` in the chart through `z`. -/
def lineBundleSectionEquiv : (∀ x, D.LineBundle x) ≃ₗ[ℂ] D.linearFactor.sections ℂ ℂ :=
  L.isQuotientCoveringMap_orbitRelQuotient_mk.automorphySectionEquiv D.linearFactor
    fun g ↦ (D.contDiff_linearFactor g (n := 0)).continuous

omit [FiniteDimensional ℂ V] in
/-- The function on `V` of a section `σ` of `L(H, χ)` gives at `z` the coordinate of `σ (z mod L)`
in the chart through `z`. -/
theorem lineBundleSectionEquiv_apply (σ : ∀ x, D.LineBundle x) (z : V) :
    (D.lineBundleSectionEquiv σ : V → ℂ) z =
      (D.lineBundleCore.localTriv z ⟨_root_.Quotient.mk (AddAction.orbitRel L V) z, σ _⟩).2 :=
  L.isQuotientCoveringMap_orbitRelQuotient_mk.automorphySectionEquiv_apply_coe _ _ σ z

omit [FiniteDimensional ℂ V] in
/-- The function on `V` of a section of `L(H, χ)` is multiplied by `e_l (z)` when `z` is translated
by `l`. -/
theorem lineBundleSectionEquiv_apply_add (σ : ∀ x, D.LineBundle x) (l : L) (z : V) :
    (D.lineBundleSectionEquiv σ : V → ℂ) (z + l) =
      D.factor l z * (D.lineBundleSectionEquiv σ : V → ℂ) z :=
  D.mem_sections_linearFactor_iff.1 (D.lineBundleSectionEquiv σ).property l z

omit [FiniteDimensional ℂ V] in
/-- A section of `L(H, χ)` vanishes at `z mod L` exactly when its function vanishes at `z`. -/
theorem lineBundleSectionEquiv_apply_eq_zero_iff (σ : ∀ x, D.LineBundle x) (z : V) :
    (D.lineBundleSectionEquiv σ : V → ℂ) z = 0 ↔
      σ (_root_.Quotient.mk (AddAction.orbitRel L V) z) = 0 :=
  L.isQuotientCoveringMap_orbitRelQuotient_mk.automorphySectionEquiv_apply_eq_zero_iff _ _ σ z

omit [FiniteDimensional ℂ V] in
/-- Every function on `V` agrees near `z` with the function of a section of `L(H, χ)`. -/
theorem exists_lineBundleSectionEquiv_eventuallyEq (f : V → ℂ) (z : V) :
    ∃ σ : ∀ x, D.LineBundle x, (D.lineBundleSectionEquiv σ : V → ℂ) =ᶠ[𝓝 z] f :=
  L.isQuotientCoveringMap_orbitRelQuotient_mk.exists_automorphySectionEquiv_eventuallyEq _ _ f z

/-- A section of `L(H, χ)` is complex `C^n` at `z mod L` exactly when its function is complex `C^n`
at `z`. -/
theorem contMDiffAt_lineBundle_iff {n : ℕ∞ω} {σ : ∀ x, D.LineBundle x} {z : V} :
    ContMDiffAt 𝓘(ℂ, V) (𝓘(ℂ, V).prod 𝓘(ℂ, ℂ)) n (fun x ↦ TotalSpace.mk' ℂ x (σ x))
        (_root_.Quotient.mk (AddAction.orbitRel L V) z) ↔
      ContDiffAt ℂ n (D.lineBundleSectionEquiv σ : V → ℂ) z := by
  -- Instance search does not unfold `lineBundleCore` to find the instance on `automorphyCore`.
  have : (L.isQuotientCoveringMap_orbitRelQuotient_mk.automorphyCore D.linearFactor
      fun g ↦ (D.contDiff_linearFactor g (n := 0)).continuous).IsContMDiff 𝓘(ℂ, V) n :=
    D.isContMDiff_lineBundleCore
  rw [← contMDiffAt_iff_contDiffAt]
  exact L.isQuotientCoveringMap_orbitRelQuotient_mk.contMDiffAt_section_automorphyCore_iff
    D.linearFactor _ (isLocalDiffeomorph_addQuotientMk (I := 𝓘(ℂ, V)) z) le_rfl

/-- **The holomorphic sections of `L(H, χ)` are the theta functions** of the datum. -/
theorem contMDiff_lineBundle_iff_mem_thetaSpace {σ : ∀ x, D.LineBundle x} :
    ContMDiff 𝓘(ℂ, V) (𝓘(ℂ, V).prod 𝓘(ℂ, ℂ)) ω (fun x ↦ TotalSpace.mk' ℂ x (σ x)) ↔
      (D.lineBundleSectionEquiv σ : V → ℂ) ∈ D.thetaSpace := by
  rw [mem_thetaSpace_iff, and_iff_left (D.lineBundleSectionEquiv_apply_add σ)]
  exact ⟨fun h z ↦ (D.contMDiffAt_lineBundle_iff.1 (h _)).differentiableAt (by simp), fun h ↦
    _root_.Quotient.mk_surjective.forall.2 fun z ↦
      D.contMDiffAt_lineBundle_iff.2 h.contDiff_of_finiteDimensional.contDiffAt⟩

section Real

-- The real structure of the fibres of the core, used to state the real regularity of sections and
-- the descent of the metric, is the restriction of their complex structure. It must be found before
-- `Module.complexToReal`.
attribute [local instance 1100] VectorBundleCore.moduleFiberRestrictScalars
  VectorBundleCore.vectorBundleRestrictScalars VectorBundleCore.scalarTowerFiberRestrictScalars

/-- The real smooth structure of `L(H, χ)`, on the fibres of its core. The results on automorphy
bundles are stated for the fibres of `IsQuotientCoveringMap.automorphyCore`, and instance search
does not unfold `LineBundle` and `lineBundleCore` to recognise them. -/
private instance contMDiffVectorBundle_real_automorphyCore {n : ℕ∞ω} :
    ContMDiffVectorBundle n ℂ (L.isQuotientCoveringMap_orbitRelQuotient_mk.automorphyCore
      D.linearFactor fun g ↦ (D.contDiff_linearFactor g (n := 0)).continuous).Fiber 𝓘(ℝ, V) :=
  inferInstanceAs (ContMDiffVectorBundle n ℂ D.LineBundle 𝓘(ℝ, V))

/-- A section of `L(H, χ)` is real `C^n` at `z mod L` exactly when its function is real `C^n` at
`z`. -/
theorem contMDiffAt_lineBundle_iff_real {n : ℕ∞ω} {σ : ∀ x, D.LineBundle x} {z : V} :
    ContMDiffAt 𝓘(ℝ, V) (𝓘(ℝ, V).prod 𝓘(ℝ, ℂ)) n (fun x ↦ TotalSpace.mk' ℂ x (σ x))
        (_root_.Quotient.mk (AddAction.orbitRel L V) z) ↔
      ContDiffAt ℝ n (D.lineBundleSectionEquiv σ : V → ℂ) z := by
  rw [← contMDiffAt_iff_contDiffAt]
  exact L.isQuotientCoveringMap_orbitRelQuotient_mk
    |>.contMDiffAt_section_automorphyCore_iff_restrictScalars D.linearFactor _
      (isLocalDiffeomorph_addQuotientMk (I := 𝓘(ℝ, V)) z) le_rfl

/-! ### The Hermitian metric -/

/-- **The Hermitian metric of `L(H, χ)`**: the descent of the invariant metric
`exp (-Re B (z, z)) |w|²` of the trivial line bundle on `V`, given by its real part. -/
def lineBundleMetric : ContMDiffRiemannianMetric 𝓘(ℝ, V) ∞ ℂ D.LineBundle :=
  L.isQuotientCoveringMap_orbitRelQuotient_mk.automorphyMetric (IE := 𝓘(ℝ, V)) D.linearFactor
    (fun g ↦ (D.contDiff_linearFactor g (n := 0)).continuous) D.fiberMetric
    (hpd := isLocalDiffeomorph_addQuotientMk (I := 𝓘(ℝ, V)))
    (hinv := fun g z v w ↦ by
      rw [coe_linearFactor_apply, coe_linearFactor_apply, Submodule.multiplicative_smul_eq_add,
        add_comm, fiberMetric_add_factor_mul_factor_mul])
    (hsymm := fun z v w ↦ by rw [fiberMetric_apply, fiberMetric_apply, real_inner_comm])
    (hpos := fun z v hv ↦ by
      rw [fiberMetric_apply]
      have := real_inner_self_pos.2 hv
      positivity)
    (hh := D.contDiff_fiberMetric.contMDiff)

/-- The metric of `L(H, χ)` on two sections, in terms of their functions on `V`. -/
theorem lineBundleMetric_inner_section (σ τ : ∀ x, D.LineBundle x) (z : V) :
    D.lineBundleMetric.inner (_root_.Quotient.mk (AddAction.orbitRel L V) z) (σ _) (τ _) =
      D.fiberMetric z ((D.lineBundleSectionEquiv σ : V → ℂ) z)
        ((D.lineBundleSectionEquiv τ : V → ℂ) z) :=
  L.isQuotientCoveringMap_orbitRelQuotient_mk.automorphyMetric_inner_section _ _ _ _ _ _ _ _ σ τ z

end Real

/-- The fibres of `L(H, χ)` carry the norms and inner products of the metric
`TauCeti.AppellHumbertData.lineBundleMetric`. -/
instance instRiemannianBundleLineBundle : RiemannianBundle D.LineBundle :=
  ⟨D.lineBundleMetric.toRiemannianMetric⟩

/-- The norm of the fibres of `L(H, χ)`, a shortcut to that of a Riemannian bundle. -/
instance instNormedAddCommGroupLineBundle (x : AddAction.orbitRel.Quotient L V) :
    NormedAddCommGroup (D.LineBundle x) :=
  inferInstance

/-- The metric of `L(H, χ)` is smooth. -/
instance instIsContMDiffRiemannianBundleLineBundle :
    IsContMDiffRiemannianBundle 𝓘(ℝ, V) ∞ ℂ D.LineBundle :=
  inferInstance

/-- The real inner product of two sections of `L(H, χ)`, in terms of their functions on `V`. -/
theorem inner_lineBundle (σ τ : ∀ x, D.LineBundle x) (z : V) :
    inner ℝ (σ (_root_.Quotient.mk (AddAction.orbitRel L V) z)) (τ _) =
      Real.exp (-(D.form z z).re) * inner ℝ ((D.lineBundleSectionEquiv σ : V → ℂ) z)
        ((D.lineBundleSectionEquiv τ : V → ℂ) z) :=
  (D.lineBundleMetric.inner_eq _ _ _).trans <|
    (D.lineBundleMetric_inner_section σ τ z).trans (D.fiberMetric_apply z _ _)

/-- **The length of a section of `L(H, χ)`** with function `f` on `V`:
`‖σ (z mod L)‖² = exp (-Re B (z, z)) |f z|²`. -/
theorem norm_sq_lineBundle (σ : ∀ x, D.LineBundle x) (z : V) :
    ‖σ (_root_.Quotient.mk (AddAction.orbitRel L V) z)‖ ^ 2 =
      Real.exp (-(D.form z z).re) * ‖(D.lineBundleSectionEquiv σ : V → ℂ) z‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_lineBundle, real_inner_self_eq_norm_sq]

/-- The metric of `L(H, χ)` is Hermitian: multiplication by `i` is an isometry. -/
theorem inner_I_smul_I_smul_lineBundle (x : AddAction.orbitRel.Quotient L V)
    (v w : D.LineBundle x) : inner ℝ (I • v) (I • w) = inner ℝ v w := by
  classical
  obtain ⟨z, rfl⟩ := _root_.Quotient.mk_surjective x
  have h := D.inner_lineBundle (I • Pi.single _ v) (I • Pi.single _ w) z
  have h' := D.inner_lineBundle (Pi.single _ v) (Pi.single _ w) z
  simp only [Pi.smul_apply, Pi.single_eq_same, map_smul, Submodule.coe_smul] at h h'
  rw [h, h']
  simp [Complex.inner]

end TauCeti.AppellHumbertData
