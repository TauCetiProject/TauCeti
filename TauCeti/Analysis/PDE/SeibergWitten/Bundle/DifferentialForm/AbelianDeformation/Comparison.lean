/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.AbelianDeformation
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.DifferentialForm.AbelianDeformation
public import TauCeti.Geometry.Manifold.DifferentialForm.DegreeZero
import TauCeti.Geometry.Manifold.Riemannian.Codifferential.Basic

/-!
# The abelian deformation operator of a `Spinᶜ` structure on smooth forms

Let `M` be a Riemannian four-manifold with a smooth `Spinᶜ` structure `s`, and suppose that the
orientation of `M` is the one induced by `s`. The abelian deformation operator of `s`,
`T θ = (2 div θ♯, d⁺θ)` (`TauCeti.SpinCStructure.abelianDeformationSection`), takes its values in
the smooth sections of `ℝ ⊕ Λ⁺_s`, whereas the operator `T a = (-2 d*a, (da)⁺)` of the oriented
manifold (`TauCeti.SeibergWitten.abelianDeformationOperator`) takes them in the pairs of a smooth
zero-form and a smooth self-dual two-form. This file identifies the two.

The identification of smooth zero-forms and smooth functions
(`TauCeti.SmoothBundleForm.degreeZeroEquiv`) and that of self-dual two-forms with sections of
`Λ⁺_s` (`TauCeti.SpinCStructure.selfDualFormsEquivSection`) give a linear equivalence from the pairs
of forms onto the sections of `ℝ ⊕ Λ⁺_s`
(`TauCeti.SpinCStructure.deformationTargetEquivSection`), and `T_s` read on smooth forms is `T`
followed by this equivalence
(`TauCeti.SpinCStructure.abelianDeformationSection_toContMDiffSection`). The function components
agree because `d* = -div` on one-forms
(`TauCeti.SmoothForm.codifferential_apply_eq_neg_divergence_metricDual`), and the self-dual
components because the self-dual part in `Λ⁺_s` of `dθ` only sees its self-dual part `(dθ)⁺`
(`TauCeti.SpinCStructure.selfDualPartForm_selfDualProjCLM`).

## Main definitions

* `TauCeti.SpinCStructure.deformationTargetTwoVector`: a vector of `ℝ ⊕ Λ⁺_s`, with the vector of
  `Λ⁺_s` read as a two-vector.
* `TauCeti.SpinCStructure.deformationTargetEquivSection`: the pairs of a function and a self-dual
  two-form as sections of `ℝ ⊕ Λ⁺_s`.

## Main results

* `TauCeti.SpinCStructure.abelianDeformationSection_toContMDiffSection`: `T_s` is `T` read through
  this identification.

## References

* S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford University Press,
  1990, §4.2.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, Chapter 4.
-/

public section

noncomputable section

open Bundle Manifold Module CliffordAlgebra CliffordAlgebra.spinCGroup exteriorPower
  TauCeti.CliffordAlgebra TauCeti.PrincipalBundle TauCeti.OrthonormalFrameBundle
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open scoped ContDiff Manifold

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
local instance finiteDimensional_abelianDeformationComparisonModel : FiniteDimensional ℝ V :=
  .of_fact_finrank_eq_succ 3

open TwoFormModel

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ EM H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ EM (fun x : M ↦ TangentSpace I x)]
  [ContinuousFiberNorm EM (fun x : M ↦ TangentSpace I x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EM)]
  {s : SpinCStructure EM (fun x : M ↦ TangentSpace I x) 4}
  [ContMDiffFiberBundle ∞ SpinC s.P I IC]
  (hs : ContMDiff (I.prod IC) (I.prod IO) ∞
    (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal) s.frameFiber))
  {om : Manifold.Orientation I M (Fin (2 + 2))}

-- The tangent spaces have the dimension of the model space.
local instance instFactFinrankTangentSpaceAbelianDeformationComparison (x : M) :
    Fact (finrank ℝ (TangentSpace I x) = 4) :=
  ⟨(finrank_tangentSpace x).trans
    ((Fact.out : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EM).symm.trans
      finrank_euclideanSpace_fin)⟩

/-- The orientation of `T_x M` induced by `s`. -/
local notation "o[" s ", " x "]" => OrthonormalFrameLift.fiberOrientation
  (s : SpinCStructure _ _ 4) (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x

/-- The smooth sections of `ℝ ⊕ Λ⁺_s`. -/
local notation "Γ(ℝ⊕Λ⁺)" => Cₛ^∞⟮I; ℝ × selfDual o hQ b,
  Trivial M ℝ ×ᵇ SpinCStructure.selfDualTwoFormBundle o hQ b s⟯

/-! ### The fibre of the target -/

variable (o hQ b s) in
/-- A vector of `ℝ ⊕ Λ⁺_s` at `x`, with the vector of `Λ⁺_s` read as a two-vector of `T_x M`. -/
def deformationTargetTwoVector (x : M) :
    (Trivial M ℝ x × s.selfDualTwoFormBundle o hQ b x) →ₗ[ℝ] ℝ × ⋀[ℝ]^2 (TangentSpace I x) :=
  (LinearMap.id : ℝ →ₗ[ℝ] ℝ).prodMap (s.selfDualTwoVector o hQ b x).toLinearMap

omit [FiniteDimensional ℝ EM] [ContMDiffFiberBundle ∞ SpinC s.P I IC]
  [IsContMDiffRiemannianBundle I ∞ EM (fun x : M ↦ TangentSpace I x)]
  [ContinuousFiberNorm EM (fun x : M ↦ TangentSpace I x)] in
@[simp]
theorem deformationTargetTwoVector_apply (x : M)
    (q : Trivial M ℝ x × s.selfDualTwoFormBundle o hQ b x) :
    s.deformationTargetTwoVector o hQ b x q = (q.1, s.selfDualTwoVector o hQ b x q.2) :=
  (rfl)

omit [FiniteDimensional ℝ EM] [ContMDiffFiberBundle ∞ SpinC s.P I IC]
  [IsContMDiffRiemannianBundle I ∞ EM (fun x : M ↦ TangentSpace I x)]
  [ContinuousFiberNorm EM (fun x : M ↦ TangentSpace I x)] in
/-- A vector of `ℝ ⊕ Λ⁺_s` is determined by its number and its two-vector. -/
theorem deformationTargetTwoVector_injective (x : M) :
    Function.Injective (s.deformationTargetTwoVector o hQ b x) :=
  Function.injective_id.prodMap (s.selfDualTwoVector o hQ b x).injective

variable [T2Space M]

/-! ### Functions and self-dual two-forms as sections -/

variable (o hQ b) in
/-- **The pairs of a function and a self-dual two-form are the sections of `ℝ ⊕ Λ⁺_s`**, when `s`
induces the orientation of `M`. -/
def deformationTargetEquivSection (hso : ∀ x, o[s, x] = om.orientationAt x) :
    (SmoothForm I M ℝ 0 × SmoothForm.selfDualForms (I := I) (M := M) om) ≃ₗ[ℝ] Γ(ℝ⊕Λ⁺) :=
  ((SmoothBundleForm.degreeZeroEquiv (I := I) (F := ℝ) (V := Trivial M ℝ)).prodCongr
    (s.selfDualFormsEquivSection o hQ b hs hso)).trans
      (ContMDiffSection.prodLinearEquiv ℝ I ℝ (selfDual o hQ b) ∞ (Trivial M ℝ)
        (s.selfDualTwoFormBundle o hQ b)).symm

/-- The section of a pair of forms at a point: the value of the function, and the self-dual part in
`Λ⁺_s` of the value of the two-form. -/
@[simp]
theorem deformationTargetEquivSection_apply (hso : ∀ x, o[s, x] = om.orientationAt x)
    (p : SmoothForm I M ℝ 0 × SmoothForm.selfDualForms (I := I) (M := M) om) (x : M) :
    s.deformationTargetEquivSection o hQ b hs hso p x =
      (p.1.val x 0, s.selfDualFormsEquivSection o hQ b hs hso p.2 x) := by
  simp only [deformationTargetEquivSection, LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
    ContMDiffSection.prodLinearEquiv_symm_apply, ContMDiffSection.coe_add, Pi.add_apply,
    ContMDiffSection.inlLinearMap_apply, ContMDiffSection.inrLinearMap_apply, Prod.mk_add_mk,
    add_zero, zero_add, SmoothBundleForm.degreeZeroEquiv_apply]

/-- The zero-form of a section of `ℝ ⊕ Λ⁺_s` takes the values of its first component. -/
@[simp]
theorem deformationTargetEquivSection_symm_apply_fst_apply
    (hso : ∀ x, o[s, x] = om.orientationAt x) (q : Γ(ℝ⊕Λ⁺)) (x : M)
    (v : Fin 0 → TangentSpace I x) :
    ((s.deformationTargetEquivSection o hQ b hs hso).symm q).1.val x v = (q x).1 := by
  simp [deformationTargetEquivSection]

/-- The self-dual form of a section of `ℝ ⊕ Λ⁺_s` has at every point the two-form of the second
component of the section. -/
@[simp]
theorem deformationTargetEquivSection_symm_apply_snd_apply
    (hso : ∀ x, o[s, x] = om.orientationAt x) (q : Γ(ℝ⊕Λ⁺)) (x : M) :
    (((s.deformationTargetEquivSection o hQ b hs hso).symm q).2 : SmoothForm I M ℝ 2).val x =
      s.twoFormBundleEquivAlternatingForm hQ b x
        (s.selfDualTwoFormBundleInclusion o hQ b (q x).2) := by
  simp [deformationTargetEquivSection]

/-! ### The comparison of the operators -/

/-- **The abelian deformation operator of `s` is that of the oriented manifold**: when `s` induces
the orientation of `M`, the operator `T_s θ = (2 div θ♯, d⁺θ)` at a smooth one-form `θ` is the
section of `ℝ ⊕ Λ⁺_s` given by the pair `T θ` of the function `-2 d*θ` and the self-dual form
`(dθ)⁺` (`TauCeti.SeibergWitten.abelianDeformationOperator`). -/
theorem abelianDeformationSection_toContMDiffSection
    (hso : ∀ x, o[s, x] = om.orientationAt x) (θ : SmoothForm I M ℝ 1) :
    s.abelianDeformationSection o hQ b hs (SmoothBundleForm.toContMDiffSection θ) =
      s.deformationTargetEquivSection o hQ b hs hso
        (SeibergWitten.abelianDeformationOperator om θ) := by
  have hθ : ⇑(SmoothBundleForm.toContMDiffSection θ) = θ.val :=
    funext (SmoothBundleForm.toContMDiffSection_apply θ)
  ext x : 1
  refine Prod.ext ?_ ?_
  · -- The function components: `d* = -div` on one-forms.
    have h := SmoothForm.codifferential_apply_eq_neg_divergence_metricDual om
      (show 0 + 1 + 3 = 2 + 2 from rfl) θ x
    rw [show (0 : Fin 0 → TangentSpace I x) = ![] from Subsingleton.elim _ _] at h
    simp [h]
  · -- The self-dual components: the self-dual part in `Λ⁺_s` of `dθ` is that of `(dθ)⁺`.
    simp [hθ, selfDualDerivSection_apply, RoughForm.selfDualPart_eq_selfDualProjCLM,
      selfDualPartForm_selfDualProjCLM (hso x)]

end TauCeti.SpinCStructure
