/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.ASDDeformation.Hodge.Index
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.DifferentialForm.AbelianDeformation
import TauCeti.Geometry.Manifold.VectorBundle.Section.Trivial

/-!
# The kernel and cokernel of the abelian deformation operator of a `Spinᶜ` structure

Let `X` be a closed Riemannian four-manifold oriented by a smooth `Spinᶜ` structure `s`. The
abelian deformation operator `T θ = (2 div θ♯, d⁺θ)` of `s`
(`TauCeti.SpinCStructure.abelianDeformationSection`) has its values in the smooth sections of
`ℝ ⊕ Λ⁺_s`, where `Λ⁺_s` is a bundle associated with `s`. The corresponding operator of the
oriented manifold `X` (`TauCeti.SeibergWitten.abelianDeformationOperator`) is `a ↦ (-2 d*a, d⁺a)`,
with values in the pairs of a smooth function and a smooth self-dual two-form.

A smooth section of `Λ⁺_s` is the self-dual part of a unique smooth self-dual two-form of `X`, and
`div θ♯ = -d*θ`, so the two operators are the same up to an isomorphism of their targets. Hodge
theory for the second one therefore computes the kernel and the cokernel of the first:

`dim ker T = b₁` and `dim coker T = b₀ + b₂⁺`,

where `b₀` and `b₁` are Betti numbers of de Rham cohomology and `b₂⁺` is the dimension of the
space of harmonic self-dual two-forms. These are the two dimensions which enter the sign by which
charge conjugation acts on the determinant line of the linearized Seiberg–Witten equations.

## Main results

* `TauCeti.SpinCStructure.finrank_ker_abelianDeformationSection`: `dim ker T = b₁`.
* `TauCeti.SpinCStructure.finrank_quotient_range_abelianDeformationSection`:
  `dim coker T = b₀ + b₂⁺`.

## References

* S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford University Press,
  1990, §4.2.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, Chapter 4.
-/

public section

noncomputable section

open Bundle Manifold Module CliffordAlgebra CliffordAlgebra.spinCGroup exteriorPower
  TauCeti.CliffordAlgebra TauCeti.PrincipalBundle
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open scoped ContDiff Manifold InnerProductSpace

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
local instance finiteDimensional_abelianDeformationIndexModel : FiniteDimensional ℝ V :=
  .of_fact_finrank_eq_succ 3

open TwoFormModel

local notation "Λ⁺" => selfDual o hQ b

/-! ### Smooth functions as zero-forms -/

section Functions

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ EM H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Smooth functions on `M`, as sections of the trivial line bundle, are smooth zero-forms. -/
private def functionSectionEquiv : Cₛ^∞⟮I; ℝ, Trivial M ℝ⟯ ≃ₗ[ℝ] SmoothForm I M ℝ 0 where
  toFun f := SmoothForm.ofFunction (ContMDiffSection.trivialEquiv f)
  map_add' f g := Subtype.ext (funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ by
    simp [RoughForm.ofFunction_apply])
  map_smul' c f := Subtype.ext (funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ by
    simp [RoughForm.ofFunction_apply])
  invFun β := ⟨fun x ↦ β.val x 0,
    Bundle.Trivial.contMDiff_mk_iff.2 ⟨contMDiff_id, β.contMDiff_apply_zero⟩⟩
  left_inv f := ContMDiffSection.ext fun x ↦ by simp [RoughForm.ofFunction_apply]
  right_inv β := Subtype.ext (funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ by
    simp [RoughForm.ofFunction_apply, Subsingleton.elim v 0])

/-- The section of a smooth zero-form takes its values. -/
private theorem functionSectionEquiv_symm_apply (β : SmoothForm I M ℝ 0) (x : M) :
    functionSectionEquiv.symm β x = β.val x 0 :=
  rfl

end Functions

/-! ### Comparison with the operator of the oriented manifold -/

section Comparison

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ EM H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ EM (fun x : M ↦ TangentSpace I x)]
  [ContinuousFiberNorm EM (fun x : M ↦ TangentSpace I x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EM)]
  (s : SpinCStructure EM (fun x : M ↦ TangentSpace I x) 4)
  [ContMDiffFiberBundle ∞ SpinC s.P I IC]
  (hs : ContMDiff (I.prod IC) (I.prod IO) ∞
    (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal) s.frameFiber))
  (om : Manifold.Orientation I M (Fin (2 + 2)))
  (hom : ∀ x, OrthonormalFrameLift.fiberOrientation s
    (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x = om.orientationAt x)

-- The tangent spaces have the dimension of the model space.
local instance instFactFinrankTangentSpaceAbelianDeformationIndex (x : M) :
    Fact (finrank ℝ (TangentSpace I x) = 4) :=
  ⟨(finrank_tangentSpace x).trans
    ((Fact.out : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EM).symm.trans
      finrank_euclideanSpace_fin)⟩

omit [T2Space M] [ContinuousFiberNorm EM (fun x : M ↦ TangentSpace I x)]
  [ContMDiffFiberBundle ∞ SpinC s.P I IC] in
include hom in
/-- The two-vector of the self-dual part of `η` in `Λ⁺_s` is that of the self-dual form `η⁺`. -/
private theorem selfDualTwoVector_selfDualPartForm_eq (η : SmoothForm I M ℝ 2) (x : M) :
    s.selfDualTwoVector o hQ b x (s.selfDualPartForm o hQ b x (η.val x)) =
      (alternatingFormEquiv (TangentSpace I x) 2).symm ((SmoothForm.selfDualPart om η).val x) := by
  rw [selfDualTwoVector_selfDualPartForm, hom x]
  exact (SmoothForm.alternatingFormEquiv_symm_selfDualPart om η x).symm

/-- The self-dual part in `Λ⁺_s` of a smooth self-dual two-form of `M`. -/
private def selfDualFormsToSection :
    SmoothForm.selfDualForms (I := I) (M := M) om →ₗ[ℝ]
      Cₛ^∞⟮I; Λ⁺, s.selfDualTwoFormBundle o hQ b⟯ :=
  s.selfDualPartSection o hQ b hs ∘ₗ
    (SmoothBundleForm.toContMDiffSectionEquiv I ℝ (Trivial M ℝ) 2).toLinearMap ∘ₗ
      (SmoothForm.selfDualForms om).subtype

omit [T2Space M] [ContMDiffFiberBundle ∞ SpinC s.P I IC] in
include hom in
/-- A smooth self-dual two-form and the section of `Λ⁺_s` it defines have the same two-vectors. -/
private theorem selfDualTwoVector_selfDualFormsToSection
    (η : SmoothForm.selfDualForms (I := I) (M := M) om) (x : M) :
    s.selfDualTwoVector o hQ b x (s.selfDualFormsToSection (hQ := hQ) hs om η x) =
      (alternatingFormEquiv (TangentSpace I x) 2).symm ((η : SmoothForm I M ℝ 2).val x) := by
  have h := s.selfDualTwoVector_selfDualPartForm_eq (hQ := hQ) om hom (η : SmoothForm I M ℝ 2) x
  rw [(SmoothForm.isProj_selfDualPart om even_two).map_id _ η.property] at h
  simpa [selfDualFormsToSection] using h

include hom in
/-- Smooth sections of `Λ⁺_s` are smooth self-dual two-forms of `M`. -/
private theorem bijective_selfDualFormsToSection :
    Function.Bijective (s.selfDualFormsToSection (o := o) (hQ := hQ) (b := b) hs om) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun η hη ↦ ?_, fun w ↦ ?_⟩
  · refine Subtype.ext (Subtype.ext (funext fun x ↦ ?_))
    have h := s.selfDualTwoVector_selfDualFormsToSection (hQ := hQ) hs om hom η x
    rw [hη, ContMDiffSection.coe_zero, Pi.zero_apply, map_zero] at h
    exact (LinearEquiv.map_eq_zero_iff _).1 h.symm
  · obtain ⟨β, hβ⟩ := s.exists_smoothForm_eq_selfDualTwoVector hs w
    -- The two-vectors of `β` are those of `w`, so they are self-dual.
    have hsd : SmoothForm.selfDualPart om β = β := Subtype.ext <| funext fun x ↦ by
      refine (alternatingFormEquiv (TangentSpace I x) 2).symm.injective ?_
      have h := (s.mem_selfDualForms_iff).1 (s.selfDualTwoVector_mem_selfDualForms (w x))
      rw [← s.selfDualTwoVector_selfDualPartForm_eq (hQ := hQ) om hom,
        selfDualTwoVector_selfDualPartForm, hβ, h, ← two_smul ℝ, smul_smul,
        inv_mul_cancel₀ two_ne_zero, one_smul]
    refine ⟨⟨β, hsd ▸ SmoothForm.selfDualPart_mem_selfDualForms om even_two β⟩,
      ContMDiffSection.ext fun x ↦ (s.selfDualTwoVector o hQ b x).injective ?_⟩
    rw [s.selfDualTwoVector_selfDualFormsToSection hs om hom, hβ]

/-- The pairs of a smooth function and a smooth self-dual two-form of `M`, as smooth sections of
`ℝ ⊕ Λ⁺_s`. -/
private def deformationTargetEquiv :
    (SmoothForm I M ℝ 0 × SmoothForm.selfDualForms (I := I) (M := M) om) ≃ₗ[ℝ]
      Cₛ^∞⟮I; ℝ × Λ⁺, Trivial M ℝ ×ᵇ s.selfDualTwoFormBundle o hQ b⟯ :=
  (functionSectionEquiv.symm.prodCongr
    (.ofBijective _ (s.bijective_selfDualFormsToSection hs om hom))).trans
      (ContMDiffSection.prodLinearEquiv ℝ I ℝ Λ⁺ ∞ (Trivial M ℝ)
        (s.selfDualTwoFormBundle o hQ b)).symm

/-- The abelian deformation operator of `s` is that of the oriented manifold `M`, followed by the
identification of the targets. -/
private theorem abelianDeformationSection_eq :
    s.abelianDeformationSection o hQ b hs =
      (s.deformationTargetEquiv hs om hom).toLinearMap ∘ₗ
        SeibergWitten.abelianDeformationOperator om ∘ₗ
          (SmoothBundleForm.toContMDiffSectionEquiv I ℝ (Trivial M ℝ) 1).symm.toLinearMap := by
  refine LinearMap.ext fun θ ↦ ContMDiffSection.ext fun x ↦ Prod.ext ?_ ?_
  · simp only [deformationTargetEquiv, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply, abelianDeformationSection_apply,
      ContMDiffSection.prodLinearEquiv_symm_apply, ContMDiffSection.coe_add, Pi.add_apply,
      ContMDiffSection.inlLinearMap_apply, ContMDiffSection.inrLinearMap_apply, Prod.mk_add_mk,
      add_zero, functionSectionEquiv_symm_apply,
      SeibergWitten.abelianDeformationOperator_apply_fst]
    have h := SmoothForm.codifferential_apply_eq_neg_divergence_metricDual om
      (show 0 + 1 + 3 = 2 + 2 from rfl) (SmoothBundleForm.ofContMDiffSection θ) x
    rw [Submodule.coe_smul, Pi.smul_apply, _root_.smul_apply,
      SmoothBundleForm.toContMDiffSectionEquiv_symm_apply, h,
      SmoothBundleForm.coe_ofContMDiffSection, smul_eq_mul, neg_mul_neg]
  · refine (s.selfDualTwoVector o hQ b x).injective ?_
    have h := s.selfDualTwoVector_selfDualPartForm_eq (hQ := hQ) om hom
      (mextDerivₗ I 1 (SmoothBundleForm.ofContMDiffSection θ)) x
    simpa [deformationTargetEquiv, s.selfDualTwoVector_selfDualFormsToSection hs om hom,
      selfDualDerivSection_apply, mextDerivₗ_apply] using h

end Comparison

/-! ### The kernel and the cokernel on a closed manifold -/

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (CoordinateSpace n) X]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ X] [T2Space X] [CompactSpace X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [ContinuousFiberNorm (CoordinateSpace n)
    (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ (CoordinateSpace n))]
  (s : SpinCStructure (CoordinateSpace n)
    (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) 4)
  [ContMDiffFiberBundle ∞ SpinC s.P 𝓘(ℝ, CoordinateSpace n) IC]
  (hs : ContMDiff (𝓘(ℝ, CoordinateSpace n).prod IC) (𝓘(ℝ, CoordinateSpace n).prod IO) ∞
    (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal) s.frameFiber))
  (om : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) X (Fin (2 + 2)))
  (hom : ∀ x, OrthonormalFrameLift.fiberOrientation s
    (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x = om.orientationAt x)

include hom in
/-- **The kernel of the abelian deformation operator has dimension `b₁`.** On a closed Riemannian
four-manifold oriented by the smooth `Spinᶜ` structure `s`, the kernel of `T θ = (2 div θ♯, d⁺θ)`
on smooth one-forms has the dimension of the first de Rham cohomology. -/
theorem finrank_ker_abelianDeformationSection :
    finrank ℝ (LinearMap.ker (s.abelianDeformationSection o hQ b hs)) =
      finrank ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) X 1) := by
  rw [s.abelianDeformationSection_eq hs om hom, LinearEquiv.ker_comp, LinearMap.ker_comp,
    Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq,
    SeibergWitten.finrank_ker_abelianDeformationOperator]

include hom in
/-- **The cokernel of the abelian deformation operator has dimension `b₀ + b₂⁺`.** On a closed
Riemannian four-manifold oriented by the smooth `Spinᶜ` structure `s`, the cokernel of
`T θ = (2 div θ♯, d⁺θ)` on smooth sections has the dimension of the zeroth de Rham cohomology plus
that of the space of harmonic self-dual two-forms. -/
theorem finrank_quotient_range_abelianDeformationSection :
    finrank ℝ (Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); ℝ × Λ⁺,
        Trivial X ℝ ×ᵇ s.selfDualTwoFormBundle o hQ b⟯ ⧸
          LinearMap.range (s.abelianDeformationSection o hQ b hs)) =
      finrank ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) X 0) +
        finrank ℝ ((harmonicForms om (show 2 + 2 = 2 + 2 from rfl)).comap
          (SmoothForm.selfDualForms om).subtype) := by
  rw [← SeibergWitten.finrank_quotient_range_abelianDeformationOperator om]
  refine (Submodule.Quotient.equiv _ _
    (s.deformationTargetEquiv (o := o) (hQ := hQ) (b := b) hs om hom) ?_).finrank_eq.symm
  rw [s.abelianDeformationSection_eq hs om hom, ← LinearMap.range_comp, ← LinearMap.comp_assoc,
    LinearEquiv.range_comp]

end TauCeti.SpinCStructure
