/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.CoordinateDeriv
public import TauCeti.Analysis.PDE.SeibergWitten.ASDDeformation.Hodge.Basic
public import TauCeti.Analysis.PDE.SeibergWitten.ASDDeformation.Section
public import TauCeti.Geometry.Manifold.DifferentialOperator.FormalAdjoint.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.AlternatingForm
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Prod
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.WithFiberMetric
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.RealCokernel
import TauCeti.Geometry.Manifold.DifferentialOperator.PrincipalSymbol.BundleMap
import TauCeti.Geometry.Manifold.Riemannian.FormMetric
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.SmoothDensity
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Geometry.Manifold.Riemannian.VolumeForm.Measure
import TauCeti.Geometry.Manifold.VectorBundle.Section.Inner

/-!
# The Fredholm alternative for operators with the symbol of the Atiyah–Hitchin–Singer operator

On a closed oriented Riemannian four-manifold `(M, g, o)`, let `L : Ω¹(M) → Ω⁰(M) × Ω⁺(M)` be an
operator such that `L - δ₀` commutes with multiplication by functions, where
`δ₀ = (-d*, √2 d⁺)` (`TauCeti.SeibergWitten.HasAsdDeformationCommutator`), and let
`L' : Ω⁰(M) × Ω⁺(M) → Ω¹(M)` be a formal adjoint of `L` for the Gram inner products of forms,
given by Green's formula

`∫ ⟨(L a)₀, f⟩ vol + ∫ ⟨(L a)₊, γ⟩ vol = ∫ ⟨a, L' (f, γ)⟩ vol`

(`TauCeti.SeibergWitten.IsGramFormalAdjoint`). Examples are `δ₀` with its formal adjoint
`δ₀*(f, γ) = -df + √2 d*γ` and the operators `δ_t` of the homotopy from `δ₀` to Taubes's
complex-linear operator `δ_ω`. This file proves the Hodge decomposition

`Ω⁰(M) × Ω⁺(M) = L Ω¹(M) ⊕ ker L'`

(`TauCeti.SeibergWitten.HasAsdDeformationCommutator.isCompl_range_ker_of_isGramFormalAdjoint`),
with `ker L` and `ker L'` finite-dimensional, by reading `L` and `L'` on sections of Riemannian
bundles and applying the Fredholm alternative for real elliptic operators
(`TauCeti.IsSectionElliptic.isCompl_range_ker_of_isFormalAdjoint`). That reading is public: it is
the form of `L` and `L'` to which the theory of elliptic operators on sections of Riemannian bundles
applies.

* **The Gram metrics.** The bundles of forms carry their Gram inner products: `Λ¹` the metric
  `TauCeti.SeibergWitten.oneFormGramMetric`, and the target bundle `Λ⁰ ⊕ Λ⁺` the orthogonal sum
  `TauCeti.SeibergWitten.deformationTargetGramMetric` of the Gram metrics of `Λ⁰` and `Λ⁺`
  (`Bundle.ContMDiffRiemannianMetric.prod`). They are installed on copies of the bundles
  (`TauCeti.WithFiberMetric`), whose smooth sections are identified with the smooth forms by
  `TauCeti.SeibergWitten.oneFormGramSectionEquiv` and
  `TauCeti.SeibergWitten.deformationTargetGramSectionEquiv`.
* **The operators.** `L` read on these copies,
  `TauCeti.SeibergWitten.deformationOperatorGramSection o L`, is a first-order differential
  operator (`TauCeti.SeibergWitten.deformationOperatorGramSection_mem_differentialOperators_one`)
  and elliptic (`TauCeti.SeibergWitten.isSectionElliptic_deformationOperatorGramSection`): it is
  the elliptic operator `TauCeti.SeibergWitten.deformationOperatorSection o L` composed with the
  identifications of sections with the copies, which are operators of order zero acting through
  bijections of the fibres (`TauCeti.isSectionEllipticAt_of_apply_eq`).
* **The formal adjoint.** Green's formula makes `L'` read on the copies,
  `TauCeti.SeibergWitten.deformationAdjointGramSection o L'`, a formal adjoint of
  `deformationOperatorGramSection o L` for the Riemannian volume measure
  (`TauCeti.SeibergWitten.isFormalAdjoint_deformationOperatorGramSection`), since on a closed
  manifold the integrals of top forms in Green's formula are integrals against that measure
  (`TauCeti.integralTopForm_smul_riemannianVolumeForm`). Formal adjoints for that measure are
  unique, so `L` has at most one Gram formal adjoint
  (`TauCeti.SeibergWitten.IsGramFormalAdjoint.unique`).

## Main definitions

* `TauCeti.SeibergWitten.oneFormGramMetric`, `TauCeti.SeibergWitten.deformationTargetGramMetric`:
  the Gram metrics of `Λ¹` and `Λ⁰ ⊕ Λ⁺`.
* `TauCeti.SeibergWitten.oneFormGramSectionEquiv`,
  `TauCeti.SeibergWitten.deformationTargetGramSectionEquiv`: the smooth forms as the smooth
  sections of the copies of the bundles carrying these metrics.
* `TauCeti.SeibergWitten.deformationOperatorGramSection`,
  `TauCeti.SeibergWitten.deformationAdjointGramSection`: an operator `Ω¹ → Ω⁰ × Ω⁺` and an
  operator `Ω⁰ × Ω⁺ → Ω¹` read on these sections.
* `TauCeti.SeibergWitten.IsGramFormalAdjoint`: Green's formula, which makes `L'` a formal adjoint
  of `L` for the Gram inner products of forms.

## Main results

* `TauCeti.SeibergWitten.isSectionElliptic_deformationOperatorGramSection`: for `L` with the
  commutator of `δ₀`, `L` read on the copies is elliptic.
* `TauCeti.SeibergWitten.isFormalAdjoint_deformationOperatorGramSection`: Green's formula makes
  `L'` read on the copies a formal adjoint of `L` read on the copies.
* `TauCeti.SeibergWitten.IsGramFormalAdjoint.unique`: the Gram formal adjoint is unique.
* `TauCeti.SeibergWitten.HasAsdDeformationCommutator.isCompl_range_ker_of_isGramFormalAdjoint`:
  `Ω⁰ × Ω⁺ = L Ω¹ ⊕ ker L'`.
* `TauCeti.SeibergWitten.HasAsdDeformationCommutator.finiteDimensional_ker`,
  `HasAsdDeformationCommutator.finiteDimensional_ker_of_isGramFormalAdjoint`, in
  `TauCeti.SeibergWitten`: `ker L` and `ker L'` are finite-dimensional.

## References

* M. F. Atiyah, N. J. Hitchin and I. M. Singer, *Self-duality in four-dimensional Riemannian
  geometry*, Proc. R. Soc. Lond. A 362 (1978), 425–461, §6.
* S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford University Press,
  1990, §4.2 and §7.1.6.
* C. H. Taubes, *GR = SW: Counting curves and connections*, J. Differential Geom. 52 (1999),
  453–609: the normalized deformation operator and its canonical orientation.
-/

public section

noncomputable section

open Bundle LinearMap MeasureTheory
open scoped Manifold ContDiff RealInnerProductSpace

namespace TauCeti.SeibergWitten

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin (2 + 2)))

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

attribute [local instance] selfDualFiberBundleTwo selfDualVectorBundleTwo
  selfDualContMDiffVectorBundleTwo

/-- The Riemannian volume needs only a continuous metric. -/
local instance instIsContinuousRiemannianBundleTangentSpaceGramSection :
    IsContinuousRiemannianBundle (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, CoordinateSpace n))
    (n := ∞) (F := CoordinateSpace n) (V := fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)

/-! ### The Gram metrics of the source and target bundles -/

-- The metrics are definitions rather than abbreviations: instance search on the copies of the
-- bundles carrying them would otherwise unfold them.
variable (n M) in
/-- The Gram metric on one-forms, the smooth Riemannian metric
`TauCeti.alternatingFormRiemannianMetric` of `Λ¹ T*M`. -/
def oneFormGramMetric :
    ContMDiffRiemannianMetric I₀ ∞ (CoordinateSpace n [⋀^Fin 1]→L[ℝ] ℝ)
      (fun x : M ↦ TangentSpace I₀ x [⋀^Fin 1]→L[ℝ] Trivial M ℝ x) :=
  alternatingFormRiemannianMetric (CoordinateSpace n) I₀ (fun x : M ↦ TangentSpace I₀ x) ∞ 1

omit [T2Space M] in
@[simp]
theorem oneFormGramMetric_inner (x : M) (v w : TangentSpace I₀ x [⋀^Fin 1]→L[ℝ] ℝ) :
    (oneFormGramMetric n M).inner x v w = alternatingFormInner (TangentSpace I₀ x) 1 v w :=
  alternatingFormRiemannianMetric_inner x v w

-- The fibres of `Λ⁰ ⊕ Λ⁺` are products; naming their topological structures keeps instance search
-- on the copy carrying `deformationTargetGramMetric` short.
local instance instIsTopologicalAddGroupDeformationTargetGramFiber (x : M) :
    IsTopologicalAddGroup (((fun x : M ↦ TangentSpace I₀ x [⋀^Fin 0]→L[ℝ] Trivial M ℝ x) ×ᵇ
      (fun x ↦ selfDualSubspace o x)) x) :=
  Prod.instIsTopologicalAddGroup

local instance instContinuousConstSMulDeformationTargetGramFiber (x : M) :
    ContinuousConstSMul ℝ (((fun x : M ↦ TangentSpace I₀ x [⋀^Fin 0]→L[ℝ] Trivial M ℝ x) ×ᵇ
      (fun x ↦ selfDualSubspace o x)) x) :=
  Prod.continuousConstSMul

/-- The Gram metric on the target bundle `Λ⁰ ⊕ Λ⁺` of `δ₀`: the orthogonal sum of the Gram
metrics of functions and of self-dual two-forms. -/
def deformationTargetGramMetric :
    ContMDiffRiemannianMetric I₀ ∞ ((CoordinateSpace n [⋀^Fin 0]→L[ℝ] ℝ) × (Fin 3 → ℝ))
      ((fun x : M ↦ TangentSpace I₀ x [⋀^Fin 0]→L[ℝ] Trivial M ℝ x) ×ᵇ
        (fun x ↦ selfDualSubspace o x)) :=
  (alternatingFormRiemannianMetric (CoordinateSpace n) I₀ (fun x : M ↦ TangentSpace I₀ x) ∞ 0).prod
    (alternatingFormSubbundleRiemannianMetric
      (hasLocalContMDiffSubbundleFrames_selfDualSubspace_two (n := ∞) o))

@[simp]
theorem deformationTargetGramMetric_inner (x : M)
    (v w : ((fun x : M ↦ TangentSpace I₀ x [⋀^Fin 0]→L[ℝ] Trivial M ℝ x) ×ᵇ
      (fun x ↦ selfDualSubspace o x)) x) :
    (deformationTargetGramMetric o).inner x v w =
      alternatingFormInner (TangentSpace I₀ x) 0 v.1 w.1 +
        alternatingFormInner (TangentSpace I₀ x) 2 v.2 w.2 := by
  rw [deformationTargetGramMetric, ContMDiffRiemannianMetric.prod_inner,
    alternatingFormRiemannianMetric_inner, alternatingFormSubbundleRiemannianMetric_inner]

variable (n M) in
/-- The smooth one-forms, identified with the smooth sections of the copy of `Λ¹` carrying its Gram
metric. -/
def oneFormGramSectionEquiv :
    SmoothForm I₀ M ℝ 1 ≃ₗ[ℝ] Cₛ^∞⟮I₀; CoordinateSpace n [⋀^Fin 1]→L[ℝ] ℝ,
      WithFiberMetric (oneFormGramMetric n M).toContinuousRiemannianMetric⟯ :=
  (SmoothBundleForm.toContMDiffSectionEquiv I₀ ℝ (Trivial M ℝ) 1).trans
    (WithFiberMetric.contMDiffSectionEquiv _)

/-- The pairs of a smooth function and a smooth self-dual form, identified with the smooth sections
of the copy of `Λ⁰ ⊕ Λ⁺` carrying the orthogonal sum of the Gram metrics. -/
def deformationTargetGramSectionEquiv :
    (SmoothForm I₀ M ℝ 0 × SmoothForm.selfDualForms (I := I₀) (M := M) o) ≃ₗ[ℝ]
      Cₛ^∞⟮I₀; (CoordinateSpace n [⋀^Fin 0]→L[ℝ] ℝ) × (Fin 3 → ℝ),
        WithFiberMetric (deformationTargetGramMetric o).toContinuousRiemannianMetric⟯ :=
  (deformationTargetSectionEquiv o).trans (WithFiberMetric.contMDiffSectionEquiv _)

omit [T2Space M] in
/-- The section of the copy of `Λ¹` given by a one-form takes the values of the form. -/
@[simp]
theorem oneFormGramSectionEquiv_apply (a : SmoothForm I₀ M ℝ 1) (x : M) :
    oneFormGramSectionEquiv n M a x =
      WithFiberMetric.toWithFiberMetric (oneFormGramMetric n M).toContinuousRiemannianMetric x
        (a.val x) := by
  rw [oneFormGramSectionEquiv, LinearEquiv.trans_apply, WithFiberMetric.contMDiffSectionEquiv_apply,
    SmoothForm.toContMDiffSectionEquiv_apply, SmoothForm.toContMDiffSection_apply]

omit [T2Space M] in
/-- The one-form of a section of the copy of `Λ¹` takes the values of the section. -/
@[simp]
theorem oneFormGramSectionEquiv_symm_apply
    (s : Cₛ^∞⟮I₀; CoordinateSpace n [⋀^Fin 1]→L[ℝ] ℝ,
      WithFiberMetric (oneFormGramMetric n M).toContinuousRiemannianMetric⟯) (x : M) :
    ((oneFormGramSectionEquiv n M).symm s).val x =
      (WithFiberMetric.toWithFiberMetric (oneFormGramMetric n M).toContinuousRiemannianMetric
        x).symm (s x) := by
  obtain ⟨a, rfl⟩ := (oneFormGramSectionEquiv n M).surjective s
  rw [LinearEquiv.symm_apply_apply, oneFormGramSectionEquiv_apply,
    ContinuousLinearEquiv.symm_apply_apply]

/-- The section of the copy of `Λ⁰ ⊕ Λ⁺` given by a pair of forms takes the values of the two
forms. -/
@[simp]
theorem deformationTargetGramSectionEquiv_apply
    (p : SmoothForm I₀ M ℝ 0 × SmoothForm.selfDualForms (I := I₀) (M := M) o) (x : M) :
    deformationTargetGramSectionEquiv o p x =
      WithFiberMetric.toWithFiberMetric (deformationTargetGramMetric o).toContinuousRiemannianMetric
        x (deformationTargetSectionEquiv o p x) := by
  rw [deformationTargetGramSectionEquiv, LinearEquiv.trans_apply,
    WithFiberMetric.contMDiffSectionEquiv_apply]

/-- The function of a section of the copy of `Λ⁰ ⊕ Λ⁺` takes the values of its first component. -/
@[simp]
theorem deformationTargetGramSectionEquiv_symm_apply_fst
    (s : Cₛ^∞⟮I₀; (CoordinateSpace n [⋀^Fin 0]→L[ℝ] ℝ) × (Fin 3 → ℝ),
      WithFiberMetric (deformationTargetGramMetric o).toContinuousRiemannianMetric⟯) (x : M) :
    ((deformationTargetGramSectionEquiv o).symm s).1.val x =
      ((WithFiberMetric.toWithFiberMetric
        (deformationTargetGramMetric o).toContinuousRiemannianMetric x).symm (s x)).1 := by
  obtain ⟨p, rfl⟩ := (deformationTargetGramSectionEquiv o).surjective s
  rw [LinearEquiv.symm_apply_apply, deformationTargetGramSectionEquiv_apply,
    ContinuousLinearEquiv.symm_apply_apply, deformationTargetSectionEquiv_apply]

/-- The self-dual two-form of a section of the copy of `Λ⁰ ⊕ Λ⁺` takes the values of its second
component. -/
@[simp]
theorem deformationTargetGramSectionEquiv_symm_apply_snd
    (s : Cₛ^∞⟮I₀; (CoordinateSpace n [⋀^Fin 0]→L[ℝ] ℝ) × (Fin 3 → ℝ),
      WithFiberMetric (deformationTargetGramMetric o).toContinuousRiemannianMetric⟯) (x : M) :
    (((deformationTargetGramSectionEquiv o).symm s).2 : SmoothForm I₀ M ℝ 2).val x =
      ((WithFiberMetric.toWithFiberMetric
        (deformationTargetGramMetric o).toContinuousRiemannianMetric x).symm (s x)).2 := by
  obtain ⟨p, rfl⟩ := (deformationTargetGramSectionEquiv o).surjective s
  rw [LinearEquiv.symm_apply_apply, deformationTargetGramSectionEquiv_apply,
    ContinuousLinearEquiv.symm_apply_apply, deformationTargetSectionEquiv_apply]

omit [T2Space M] in
/-- The fibre inner product of the copy of `Λ¹` is the Gram inner product of one-forms. -/
theorem inner_oneFormGramSectionEquiv_apply (a b : SmoothForm I₀ M ℝ 1) (x : M) :
    ⟪oneFormGramSectionEquiv n M a x, oneFormGramSectionEquiv n M b x⟫ =
      alternatingFormInner (TangentSpace I₀ x) 1 (a.val x) (b.val x) := by
  simp

/-- The fibre inner product of the copy of `Λ⁰ ⊕ Λ⁺` is the sum of the Gram inner products of the
functions and of the self-dual forms. -/
theorem inner_deformationTargetGramSectionEquiv_apply
    (p q : SmoothForm I₀ M ℝ 0 × SmoothForm.selfDualForms (I := I₀) (M := M) o) (x : M) :
    ⟪deformationTargetGramSectionEquiv o p x, deformationTargetGramSectionEquiv o q x⟫ =
      alternatingFormInner (TangentSpace I₀ x) 0 (p.1.val x) (q.1.val x) +
        alternatingFormInner (TangentSpace I₀ x) 2 ((p.2 : SmoothForm I₀ M ℝ 2).val x)
          ((q.2 : SmoothForm I₀ M ℝ 2).val x) := by
  simp

/-! ### Operators `Ω¹ → Ω⁰ × Ω⁺` read on the copies -/

/-- An operator `L : Ω¹ → Ω⁰ × Ω⁺` on smooth forms, read on the smooth sections of the copies of
`Λ¹` and `Λ⁰ ⊕ Λ⁺` carrying the Gram metrics. -/
def deformationOperatorGramSection
    (L : SmoothForm I₀ M ℝ 1 →ₗ[ℝ]
      SmoothForm I₀ M ℝ 0 × SmoothForm.selfDualForms (I := I₀) (M := M) o) :
    Cₛ^∞⟮I₀; CoordinateSpace n [⋀^Fin 1]→L[ℝ] ℝ,
        WithFiberMetric (oneFormGramMetric n M).toContinuousRiemannianMetric⟯ →ₗ[ℝ]
      Cₛ^∞⟮I₀; (CoordinateSpace n [⋀^Fin 0]→L[ℝ] ℝ) × (Fin 3 → ℝ),
        WithFiberMetric (deformationTargetGramMetric o).toContinuousRiemannianMetric⟯ :=
  (deformationTargetGramSectionEquiv o).toLinearMap ∘ₗ L ∘ₗ
    (oneFormGramSectionEquiv n M).symm.toLinearMap

/-- An operator `L' : Ω⁰ × Ω⁺ → Ω¹` on smooth forms, read on the smooth sections of the copies of
`Λ⁰ ⊕ Λ⁺` and `Λ¹` carrying the Gram metrics. -/
def deformationAdjointGramSection
    (L' : (SmoothForm I₀ M ℝ 0 × SmoothForm.selfDualForms (I := I₀) (M := M) o) →ₗ[ℝ]
      SmoothForm I₀ M ℝ 1) :
    Cₛ^∞⟮I₀; (CoordinateSpace n [⋀^Fin 0]→L[ℝ] ℝ) × (Fin 3 → ℝ),
        WithFiberMetric (deformationTargetGramMetric o).toContinuousRiemannianMetric⟯ →ₗ[ℝ]
      Cₛ^∞⟮I₀; CoordinateSpace n [⋀^Fin 1]→L[ℝ] ℝ,
        WithFiberMetric (oneFormGramMetric n M).toContinuousRiemannianMetric⟯ :=
  (oneFormGramSectionEquiv n M).toLinearMap ∘ₗ L' ∘ₗ
    (deformationTargetGramSectionEquiv o).symm.toLinearMap

variable {o}

@[simp]
theorem deformationOperatorGramSection_oneFormGramSectionEquiv
    (L : SmoothForm I₀ M ℝ 1 →ₗ[ℝ]
      SmoothForm I₀ M ℝ 0 × SmoothForm.selfDualForms (I := I₀) (M := M) o)
    (a : SmoothForm I₀ M ℝ 1) :
    deformationOperatorGramSection o L (oneFormGramSectionEquiv n M a) =
      deformationTargetGramSectionEquiv o (L a) := by
  simp [deformationOperatorGramSection]

@[simp]
theorem deformationAdjointGramSection_deformationTargetGramSectionEquiv
    (L' : (SmoothForm I₀ M ℝ 0 × SmoothForm.selfDualForms (I := I₀) (M := M) o) →ₗ[ℝ]
      SmoothForm I₀ M ℝ 1)
    (p : SmoothForm I₀ M ℝ 0 × SmoothForm.selfDualForms (I := I₀) (M := M) o) :
    deformationAdjointGramSection o L' (deformationTargetGramSectionEquiv o p) =
      oneFormGramSectionEquiv n M (L' p) := by
  simp [deformationAdjointGramSection]

/-- `L` read on the copies is the operator `deformationOperatorSection o L` on sections composed
with the transports to and from the copies. -/
theorem deformationOperatorGramSection_eq
    (L : SmoothForm I₀ M ℝ 1 →ₗ[ℝ]
      SmoothForm I₀ M ℝ 0 × SmoothForm.selfDualForms (I := I₀) (M := M) o) :
    deformationOperatorGramSection o L =
      (WithFiberMetric.contMDiffSectionEquiv
          (deformationTargetGramMetric o).toContinuousRiemannianMetric).toLinearMap ∘ₗ
        deformationOperatorSection o L ∘ₗ
          (WithFiberMetric.contMDiffSectionEquiv
            (oneFormGramMetric n M).toContinuousRiemannianMetric).symm.toLinearMap := by
  ext s : 1
  simp [deformationOperatorGramSection, deformationTargetGramSectionEquiv, oneFormGramSectionEquiv,
    deformationOperatorSection_apply]

/-- For `L` with the commutator of `δ₀`, `L` read on the copies is a differential operator of order
at most one. -/
theorem deformationOperatorGramSection_mem_differentialOperators_one
    {L : SmoothForm I₀ M ℝ 1 →ₗ[ℝ]
      SmoothForm I₀ M ℝ 0 × SmoothForm.selfDualForms (I := I₀) (M := M) o}
    (hL : HasAsdDeformationCommutator L) :
    deformationOperatorGramSection o L ∈ differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯
      Cₛ^∞⟮I₀; CoordinateSpace n [⋀^Fin 1]→L[ℝ] ℝ,
        WithFiberMetric (oneFormGramMetric n M).toContinuousRiemannianMetric⟯
      Cₛ^∞⟮I₀; (CoordinateSpace n [⋀^Fin 0]→L[ℝ] ℝ) × (Fin 3 → ℝ),
        WithFiberMetric (deformationTargetGramMetric o).toContinuousRiemannianMetric⟯ 1 := by
  rw [deformationOperatorGramSection_eq]
  exact comp_mem_differentialOperators
    (WithFiberMetric.contMDiffSectionEquiv_mem_differentialOperators _)
    (comp_mem_differentialOperators (deformationOperatorSection_mem_differentialOperators_one hL)
      (WithFiberMetric.contMDiffSectionEquiv_symm_mem_differentialOperators _))

/-- **Ellipticity on the copies.** For `L` with the commutator of `δ₀`, `L` read on the copies of
`Λ¹` and `Λ⁰ ⊕ Λ⁺` carrying the Gram metrics is elliptic. -/
theorem isSectionElliptic_deformationOperatorGramSection
    {L : SmoothForm I₀ M ℝ 1 →ₗ[ℝ]
      SmoothForm I₀ M ℝ 0 × SmoothForm.selfDualForms (I := I₀) (M := M) o}
    (hL : HasAsdDeformationCommutator L) :
    IsSectionElliptic ⟨deformationOperatorGramSection o L,
      deformationOperatorGramSection_mem_differentialOperators_one hL⟩ := by
  have h := (WithFiberMetric.isSectionElliptic_contMDiffSectionEquiv (I := I₀)
      (deformationTargetGramMetric o).toContinuousRiemannianMetric).comp
    ((isSectionElliptic_deformationOperatorSection hL).comp
      (WithFiberMetric.isSectionElliptic_contMDiffSectionEquiv_symm
        (oneFormGramMetric n M).toContinuousRiemannianMetric))
  convert h using 2
  exact deformationOperatorGramSection_eq L

/-- **Green's formula for an operator `Ω¹ → Ω⁰ × Ω⁺`.** `L'` is a formal adjoint of `L` for the
Gram inner products of forms and the Riemannian volume form:
`∫ ⟨(L a)₀, f⟩ vol + ∫ ⟨(L a)₊, γ⟩ vol = ∫ ⟨a, L' (f, γ)⟩ vol` for every smooth one-form `a` and
every pair `(f, γ)` of a smooth function and a smooth self-dual form. -/
def IsGramFormalAdjoint
    (L : SmoothForm I₀ M ℝ 1 →ₗ[ℝ]
      SmoothForm I₀ M ℝ 0 × SmoothForm.selfDualForms (I := I₀) (M := M) o)
    (L' : (SmoothForm I₀ M ℝ 0 × SmoothForm.selfDualForms (I := I₀) (M := M) o) →ₗ[ℝ]
      SmoothForm I₀ M ℝ 1) : Prop :=
  ∀ (a : SmoothForm I₀ M ℝ 1)
    (p : SmoothForm I₀ M ℝ 0 × SmoothForm.selfDualForms (I := I₀) (M := M) o),
    integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I₀ x) 0
      ((L a).1.val x) (p.1.val x) • riemannianVolumeForm o x) +
    integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I₀ x) 2
      (((L a).2 : SmoothForm I₀ M ℝ 2).val x)
      ((p.2 : SmoothForm I₀ M ℝ 2).val x) • riemannianVolumeForm o x) =
    integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I₀ x) 1
      (a.val x) ((L' p).val x) • riemannianVolumeForm o x)

omit [T2Space M] in
/-- Unfolds `TauCeti.SeibergWitten.IsGramFormalAdjoint` to Green's formula. -/
theorem isGramFormalAdjoint_iff
    {L : SmoothForm I₀ M ℝ 1 →ₗ[ℝ]
      SmoothForm I₀ M ℝ 0 × SmoothForm.selfDualForms (I := I₀) (M := M) o}
    {L' : (SmoothForm I₀ M ℝ 0 × SmoothForm.selfDualForms (I := I₀) (M := M) o) →ₗ[ℝ]
      SmoothForm I₀ M ℝ 1} :
    IsGramFormalAdjoint L L' ↔
      ∀ (a : SmoothForm I₀ M ℝ 1)
        (p : SmoothForm I₀ M ℝ 0 × SmoothForm.selfDualForms (I := I₀) (M := M) o),
        integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I₀ x) 0
          ((L a).1.val x) (p.1.val x) • riemannianVolumeForm o x) +
        integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I₀ x) 2
          (((L a).2 : SmoothForm I₀ M ℝ 2).val x)
          ((p.2 : SmoothForm I₀ M ℝ 2).val x) • riemannianVolumeForm o x) =
        integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I₀ x) 1
          (a.val x) ((L' p).val x) • riemannianVolumeForm o x) :=
  Iff.rfl

/-- **Green's formula makes `L'` a formal adjoint of `L`** read on the copies carrying the Gram
metrics, for the Riemannian volume measure. -/
theorem isFormalAdjoint_deformationOperatorGramSection [CompactSpace M] [MeasurableSpace M]
    [BorelSpace M]
    {L : SmoothForm I₀ M ℝ 1 →ₗ[ℝ]
      SmoothForm I₀ M ℝ 0 × SmoothForm.selfDualForms (I := I₀) (M := M) o}
    {L' : (SmoothForm I₀ M ℝ 0 × SmoothForm.selfDualForms (I := I₀) (M := M) o) →ₗ[ℝ]
    SmoothForm I₀ M ℝ 1}
    (hLL' : IsGramFormalAdjoint L L') :
    (deformationOperatorGramSection o L).IsFormalAdjoint (deformationAdjointGramSection o L')
      (riemannianVolume I₀ M) := by
  -- On a closed manifold every continuous function has compact support and is integrable.
  have hG {k : ℕ} (α β : SmoothForm I₀ M ℝ k) :
      Continuous fun x ↦ alternatingFormInner (TangentSpace I₀ x) k (α.val x) (β.val x) :=
    IsSmoothForm.continuous_alternatingFormInner (α.isSmoothForm.of_le bot_le)
      (β.isSmoothForm.of_le bot_le)
  have hc (f : M → ℝ) : HasCompactSupport f := (isClosed_tsupport f).isCompact
  refine LinearMap.isFormalAdjoint_iff.2 fun s t _ ↦ ?_
  obtain ⟨a, rfl⟩ := (oneFormGramSectionEquiv n M).surjective s
  obtain ⟨p, rfl⟩ := (deformationTargetGramSectionEquiv o).surjective t
  simp only [deformationOperatorGramSection_oneFormGramSectionEquiv,
    deformationAdjointGramSection_deformationTargetGramSectionEquiv,
    inner_deformationTargetGramSectionEquiv_apply, inner_oneFormGramSectionEquiv_apply]
  rw [integral_add ((hG _ _).integrable_of_hasCompactSupport (hc _))
      ((hG _ _).integrable_of_hasCompactSupport (hc _)),
    ← integralTopForm_smul_riemannianVolumeForm o (hG _ _) (hc _),
    ← integralTopForm_smul_riemannianVolumeForm o (hG _ _) (hc _),
    ← integralTopForm_smul_riemannianVolumeForm o (hG _ _) (hc _), isGramFormalAdjoint_iff.1 hLL']

/-- **Uniqueness of the Gram formal adjoint.** On a closed oriented Riemannian four-manifold, an
operator `L : Ω¹ → Ω⁰ × Ω⁺` on smooth forms has at most one formal adjoint for the Gram inner
products of forms: Green's formula determines `L'`. -/
theorem IsGramFormalAdjoint.unique [CompactSpace M]
    {L : SmoothForm I₀ M ℝ 1 →ₗ[ℝ]
      SmoothForm I₀ M ℝ 0 × SmoothForm.selfDualForms (I := I₀) (M := M) o}
    {L₁ L₂ : (SmoothForm I₀ M ℝ 0 × SmoothForm.selfDualForms (I := I₀) (M := M) o) →ₗ[ℝ]
      SmoothForm I₀ M ℝ 1}
    (h₁ : IsGramFormalAdjoint L L₁) (h₂ : IsGramFormalAdjoint L L₂) : L₁ = L₂ := by
  -- Read on the copies, `L₁` and `L₂` are formal adjoints of the same operator for the
  -- Riemannian volume, which is positive on open sets.
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  have : IsLocallyFiniteMeasure (riemannianVolume I₀ M) := isLocallyFiniteMeasure_riemannianVolume
  have h := (isFormalAdjoint_deformationOperatorGramSection h₁).unique
    (isFormalAdjoint_deformationOperatorGramSection h₂)
  refine LinearMap.ext fun p ↦ (oneFormGramSectionEquiv n M).injective ?_
  simpa using LinearMap.congr_fun h (deformationTargetGramSectionEquiv o p)

/-- The range of `L` read on the copies is the image of the range of `L`. -/
theorem range_deformationOperatorGramSection
    (L : SmoothForm I₀ M ℝ 1 →ₗ[ℝ]
      SmoothForm I₀ M ℝ 0 × SmoothForm.selfDualForms (I := I₀) (M := M) o) :
    range (deformationOperatorGramSection o L) =
      (range L).map (deformationTargetGramSectionEquiv o).toLinearMap := by
  rw [deformationOperatorGramSection, range_comp, range_comp, LinearEquiv.range,
    Submodule.map_top]

/-- The kernel of `L` read on the copies is the image of the kernel of `L`. -/
theorem ker_deformationOperatorGramSection
    (L : SmoothForm I₀ M ℝ 1 →ₗ[ℝ]
      SmoothForm I₀ M ℝ 0 × SmoothForm.selfDualForms (I := I₀) (M := M) o) :
    ker (deformationOperatorGramSection o L) =
      (ker L).map (oneFormGramSectionEquiv n M).toLinearMap := by
  rw [deformationOperatorGramSection, LinearEquiv.ker_comp, ker_comp,
    Submodule.comap_equiv_eq_map_symm, LinearEquiv.symm_symm]

/-- The kernel of `L'` read on the copies is the image of the kernel of `L'`. -/
theorem ker_deformationAdjointGramSection
    (L' : (SmoothForm I₀ M ℝ 0 × SmoothForm.selfDualForms (I := I₀) (M := M) o) →ₗ[ℝ]
      SmoothForm I₀ M ℝ 1) :
    ker (deformationAdjointGramSection o L') =
      (ker L').map (deformationTargetGramSectionEquiv o).toLinearMap := by
  rw [deformationAdjointGramSection, LinearEquiv.ker_comp, ker_comp,
    Submodule.comap_equiv_eq_map_symm, LinearEquiv.symm_symm]

/-! ### The Hodge decomposition -/

variable [CompactSpace M]

/-- **The kernel of an operator with the commutator of `δ₀` is finite-dimensional.** On a closed
oriented Riemannian four-manifold, an operator `L : Ω¹ → Ω⁰ × Ω⁺` such that `L - δ₀` commutes with
multiplication by functions is elliptic, so its smooth kernel is finite-dimensional. -/
theorem HasAsdDeformationCommutator.finiteDimensional_ker
    {L : SmoothForm I₀ M ℝ 1 →ₗ[ℝ]
      SmoothForm I₀ M ℝ 0 × SmoothForm.selfDualForms (I := I₀) (M := M) o}
    (hL : HasAsdDeformationCommutator L) : FiniteDimensional ℝ (ker L) := by
  have h := IsSectionElliptic.finiteDimensional_ker
    (deformationOperatorGramSection_mem_differentialOperators_one hL)
    (isSectionElliptic_deformationOperatorGramSection hL)
  rw [ker_deformationOperatorGramSection] at h
  exact LinearEquiv.finiteDimensional
    ((ker L).equivMapOfInjective _ (oneFormGramSectionEquiv n M).injective).symm

/-- **The Fredholm alternative on the copies.** For `L` with the commutator of `δ₀` and a formal
adjoint `L'`, read on the copies of the bundles, the range of `L` and the kernel of `L'` are
complementary, and the kernel of `L'` is finite-dimensional. -/
private theorem isCompl_range_deformationOperatorGramSection_ker_deformationAdjointGramSection
    {L : SmoothForm I₀ M ℝ 1 →ₗ[ℝ]
      SmoothForm I₀ M ℝ 0 × SmoothForm.selfDualForms (I := I₀) (M := M) o}
    {L' : (SmoothForm I₀ M ℝ 0 × SmoothForm.selfDualForms (I := I₀) (M := M) o) →ₗ[ℝ]
      SmoothForm I₀ M ℝ 1}
    (hL : HasAsdDeformationCommutator L) (hLL' : IsGramFormalAdjoint L L') :
    IsCompl (range (deformationOperatorGramSection o L))
        (ker (deformationAdjointGramSection o L')) ∧
      FiniteDimensional ℝ (ker (deformationAdjointGramSection o L')) := by
  -- The Riemannian volume is a measure for the Borel σ-algebra, with a smooth positive density.
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  have hμ : HasSmoothPositiveDensity (CoordinateSpace n) (riemannianVolume I₀ M) :=
    hasSmoothPositiveDensity_riemannianVolume
  exact ⟨IsSectionElliptic.isCompl_range_ker_of_isFormalAdjoint hμ
      (deformationOperatorGramSection_mem_differentialOperators_one hL)
      (isSectionElliptic_deformationOperatorGramSection hL)
      (isFormalAdjoint_deformationOperatorGramSection hLL'),
    IsSectionElliptic.finiteDimensional_ker_of_isFormalAdjoint hμ
      (deformationOperatorGramSection_mem_differentialOperators_one hL)
      (isSectionElliptic_deformationOperatorGramSection hL)
      (isFormalAdjoint_deformationOperatorGramSection hLL')⟩

/-- **The Hodge decomposition for an operator with the commutator of `δ₀`.** On a closed oriented
Riemannian four-manifold, let `L : Ω¹ → Ω⁰ × Ω⁺` be an operator such that `L - δ₀` commutes with
multiplication by functions, and `L'` a formal adjoint of `L` for the Gram inner products of forms:
`∫ ⟨(L a)₀, f⟩ vol + ∫ ⟨(L a)₊, γ⟩ vol = ∫ ⟨a, L' (f, γ)⟩ vol` for all smooth `a` and `(f, γ)`.
Then the range of `L` and the kernel of `L'` are complementary:
`Ω⁰ × Ω⁺ = L Ω¹ ⊕ ker L'`. -/
theorem HasAsdDeformationCommutator.isCompl_range_ker_of_isGramFormalAdjoint
    {L : SmoothForm I₀ M ℝ 1 →ₗ[ℝ]
      SmoothForm I₀ M ℝ 0 × SmoothForm.selfDualForms (I := I₀) (M := M) o}
    {L' : (SmoothForm I₀ M ℝ 0 × SmoothForm.selfDualForms (I := I₀) (M := M) o) →ₗ[ℝ]
      SmoothForm I₀ M ℝ 1}
    (hL : HasAsdDeformationCommutator L) (hLL' : IsGramFormalAdjoint L L') :
    IsCompl (range L) (ker L') := by
  have h :=
    (isCompl_range_deformationOperatorGramSection_ker_deformationAdjointGramSection hL hLL').1
  rw [range_deformationOperatorGramSection, ker_deformationAdjointGramSection] at h
  exact (Submodule.orderIsoMapComap (deformationTargetGramSectionEquiv o)).isCompl_iff.2 h

/-- **The kernel of the formal adjoint is finite-dimensional.** Under the hypotheses of
`TauCeti.SeibergWitten.HasAsdDeformationCommutator.isCompl_range_ker_of_isGramFormalAdjoint`,
the smooth solutions of `L' p = 0` form a finite-dimensional space, which represents the cokernel
of `L`. -/
theorem HasAsdDeformationCommutator.finiteDimensional_ker_of_isGramFormalAdjoint
    {L : SmoothForm I₀ M ℝ 1 →ₗ[ℝ]
      SmoothForm I₀ M ℝ 0 × SmoothForm.selfDualForms (I := I₀) (M := M) o}
    {L' : (SmoothForm I₀ M ℝ 0 × SmoothForm.selfDualForms (I := I₀) (M := M) o) →ₗ[ℝ]
      SmoothForm I₀ M ℝ 1}
    (hL : HasAsdDeformationCommutator L) (hLL' : IsGramFormalAdjoint L L') :
    FiniteDimensional ℝ (ker L') := by
  have h :=
    (isCompl_range_deformationOperatorGramSection_ker_deformationAdjointGramSection hL hLL').2
  rw [ker_deformationAdjointGramSection] at h
  exact LinearEquiv.finiteDimensional
    ((ker L').equivMapOfInjective _ (deformationTargetGramSectionEquiv o).injective).symm

end TauCeti.SeibergWitten
