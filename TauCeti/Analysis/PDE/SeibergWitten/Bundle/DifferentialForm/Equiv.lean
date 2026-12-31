/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.DifferentialForm.AbelianDeformation.ComplexLinear
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.DifferentialForm.TwoVector
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.SelfDualQuadraticTwoForm
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.Equiv
public import TauCeti.Geometry.Manifold.VectorBundle.OrthonormalFrame.LiftEquiv

/-!
# Equivalences of `Spinᶜ` structures on self-dual two-forms

Let `φ : s ≃ t` be an equivalence of `Spinᶜ` structures of rank four. It induces the isomorphism
`Φ : Λ⁺_s ≃ Λ⁺_t`, `[p, α] ↦ [φ p, α]`, of bundles of self-dual two-forms. Since `φ` covers the
identity on frames, `Φ` is the identity on two-vectors of the underlying bundle
(`TauCeti.OrthonormalFrameLift.Equiv.selfDualTwoVector_associatedContinuousLinearEquiv`). So it
carries the self-dual part of a two-form for `s` to its self-dual part for `t`, and the quadratic
two-form `q(ψ)` to `q(Φ ψ)`.

On the tangent bundle of a Riemannian four-manifold, and for smooth `φ`, the isomorphism
`(f, ω) ↦ (f, Φ ω)` of smooth sections carries the abelian deformation operator
`T θ = (2 div θ♯, d⁺θ)` of `s` to that of `t`. If the manifold is almost Hermitian and `s` induces
the orientation of the almost complex structure, it also carries the complex structure `J_S` of the
target, for which the symbol of Taubes's deformation of `T` is complex linear, to that of `t`.

## Main definitions

* `TauCeti.OrthonormalFrameLift.Equiv.abelianDeformationTargetEquiv`: the isomorphism
  `(f, ω) ↦ (f, Φ ω)` of the targets of the abelian deformation operators.

## Main results

* `TauCeti.OrthonormalFrameLift.Equiv.selfDualPartForm_eq_associatedContinuousLinearEquiv`: `η⁺`
  for `t` is `Φ η⁺`.
* `TauCeti.OrthonormalFrameLift.Equiv.quadraticTwoFormSelfDual_associatedContinuousLinearEquiv`:
  `q(Φ ψ) = Φ q(ψ)`.
* `TauCeti.OrthonormalFrameLift.Equiv.abelianDeformationSection_eq_abelianDeformationTargetEquiv`:
  the operators `T` correspond.
* `abelianDeformationTargetComplexStructure_abelianDeformationTargetEquiv`, in the same namespace:
  the complex structures `J_S` correspond.
* The lemmas `abelianDeformationTargetEquiv_refl`, `abelianDeformationTargetEquiv_symm` and
  `abelianDeformationTargetEquiv_trans`: functoriality in `φ`.

## References

* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, Chapters 3 and 6.
* C. H. Taubes, *The Seiberg–Witten and Gromov invariants*, Math. Res. Lett. 2 (1995), 221–238.
-/

public section

noncomputable section

open Bundle Manifold Module CliffordAlgebra CliffordAlgebra.spinCGroup TauCeti.CliffordAlgebra
  TauCeti.PrincipalBundle
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open scoped ContDiff Manifold

namespace TauCeti.OrthonormalFrameLift.Equiv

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
local instance finiteDimensional_equivFormModel : FiniteDimensional ℝ V :=
  .of_fact_finrank_eq_succ 3

local notation "Λ⁺" => SpinCStructure.TwoFormModel.selfDual o hQ b

/-! ### Self-dual two-forms at a point -/

section Fibre

variable {X : Type*} [TopologicalSpace X] {F : Type*} {E : X → Type*}
  [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  {s t : SpinCStructure F E 4} (φ : s.Equiv t)

/-- **The isomorphism `Φ : Λ⁺_s ≃ Λ⁺_t` is the identity on two-vectors**: `α` and `Φ α` are the same
element of `⋀² E x`. -/
@[simp]
theorem selfDualTwoVector_associatedContinuousLinearEquiv [∀ x, FiniteDimensional ℝ (E x)] {x : X}
    (α : s.selfDualTwoFormBundle o hQ b x) :
    t.selfDualTwoVector o hQ b x (φ.associatedContinuousLinearEquiv ℝ Λ⁺ x α) =
      s.selfDualTwoVector o hQ b x α := by
  obtain ⟨p, α, rfl⟩ := AssociatedBundle.exists_mk α
  rw [SpinCStructure.selfDualTwoVector_apply, SpinCStructure.selfDualTwoVector_apply,
    LinearEquiv.symm_apply_eq, ← φ.associatedContinuousLinearEquiv_twoFormEquiv,
    LinearEquiv.apply_symm_apply, PrincipalBundle.Equiv.associatedContinuousLinearEquiv_mk,
    SpinCStructure.selfDualTwoFormBundleInclusion_mk,
    SpinCStructure.selfDualTwoFormBundleInclusion_mk,
    PrincipalBundle.Equiv.associatedContinuousLinearEquiv_mk]

/-- **Self-dual parts correspond**: the self-dual part of a two-form `η` on `E x` for `t` is the
image under `Φ : Λ⁺_s ≃ Λ⁺_t` of its self-dual part for `s`. -/
theorem selfDualPartForm_eq_associatedContinuousLinearEquiv {x : X} [FiniteDimensional ℝ (E x)]
    (η : E x [⋀^Fin 2]→L[ℝ] ℝ) :
    t.selfDualPartForm o hQ b x η =
      φ.associatedContinuousLinearEquiv ℝ Λ⁺ x (s.selfDualPartForm o hQ b x η) := by
  obtain ⟨p, α, h⟩ := AssociatedBundle.exists_mk
    ((s.twoFormBundleEquivAlternatingForm hQ b x).symm η)
  -- The two-vector of `η` in the frame `φ p` is its two-vector in the frame `p`.
  have h' : (t.twoFormBundleEquivAlternatingForm hQ b x).symm η =
      AssociatedBundle.mk SpinC (φ.toEquiv x p) α := by
    rw [SpinCStructure.twoFormBundleEquivAlternatingForm_symm_apply,
      ← φ.associatedContinuousLinearEquiv_twoFormEquiv,
      ← SpinCStructure.twoFormBundleEquivAlternatingForm_symm_apply, ← h,
      PrincipalBundle.Equiv.associatedContinuousLinearEquiv_mk]
  rw [SpinCStructure.selfDualPartForm_apply, SpinCStructure.selfDualPartForm_apply, h', ← h,
    AssociatedBundle.continuousLinearMap_mk, AssociatedBundle.continuousLinearMap_mk,
    PrincipalBundle.Equiv.associatedContinuousLinearEquiv_mk]

/-- **The quadratic map of the curvature equation is natural**: `q(Φ ψ) = Φ q(ψ)`. -/
@[simp]
theorem quadraticTwoFormSelfDual_associatedContinuousLinearEquiv
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
    {hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)} {x : X}
    (ψ : s.halfSpinorBundle o hQ b ρ hρ 1 x) :
    t.quadraticTwoFormSelfDual o hQ b ρ hρ
        (φ.associatedContinuousLinearEquiv ℝ (o.HalfSpinModel hQ b ρ hρ 1) x ψ) =
      φ.associatedContinuousLinearEquiv ℝ Λ⁺ x (s.quadraticTwoFormSelfDual o hQ b ρ hρ ψ) := by
  obtain ⟨p, ψ, rfl⟩ := AssociatedBundle.exists_mk ψ
  simp only [PrincipalBundle.Equiv.associatedContinuousLinearEquiv_mk,
    SpinCStructure.quadraticTwoFormSelfDual_mk]

/-- **The polarized quadratic map is natural**: `q'(Φ ψ, Φ χ) = Φ q'(ψ, χ)`. -/
@[simp]
theorem quadraticTwoFormSelfDualPolar_associatedContinuousLinearEquiv
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
    {hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)} {x : X}
    (ψ χ : s.halfSpinorBundle o hQ b ρ hρ 1 x) :
    t.quadraticTwoFormSelfDualPolar o hQ b ρ hρ x
        (φ.associatedContinuousLinearEquiv ℝ (o.HalfSpinModel hQ b ρ hρ 1) x ψ)
        (φ.associatedContinuousLinearEquiv ℝ (o.HalfSpinModel hQ b ρ hρ 1) x χ) =
      φ.associatedContinuousLinearEquiv ℝ Λ⁺ x
        (s.quadraticTwoFormSelfDualPolar o hQ b ρ hρ x ψ χ) := by
  obtain ⟨p, ψ, rfl⟩ := AssociatedBundle.exists_mk ψ
  obtain ⟨χ, rfl⟩ := (AssociatedBundle.mk_bijective (F := o.HalfSpinModel hQ b ρ hρ 1) p).2 χ
  simp only [PrincipalBundle.Equiv.associatedContinuousLinearEquiv_mk,
    SpinCStructure.quadraticTwoFormSelfDualPolar_mk]

end Fibre

/-! ### The abelian deformation operator -/

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  [RiemannianBundle (fun x : B ↦ TangentSpace IB x)]
  {s t : SpinCStructure EB (fun x : B ↦ TangentSpace IB x) 4} (φ : s.Equiv t)
  (hφ : ContMDiff (IB.prod IC) (IB.prod IC) ∞
    (fiberwiseMap (F := SpinC) (F' := SpinC) fun x ↦ φ.toEquiv x))

/-- The bundle of one-forms `Λ¹ T*B`. -/
local notation "Λ¹B" => fun x : B ↦ TangentSpace IB x [⋀^Fin 1]→L[ℝ] Trivial B ℝ x

variable (o hQ b) in
/-- The isomorphism `(f, ω) ↦ (f, Φ ω)` of the smooth sections of `ℝ ⊕ Λ⁺_s` and of `ℝ ⊕ Λ⁺_t`
induced by a smooth equivalence of `Spinᶜ` structures. -/
def abelianDeformationTargetEquiv :
    Cₛ^∞⟮IB; ℝ × Λ⁺, Trivial B ℝ ×ᵇ s.selfDualTwoFormBundle o hQ b⟯ ≃ₗ[C^∞⟮IB, B; ℝ⟯]
      Cₛ^∞⟮IB; ℝ × Λ⁺, Trivial B ℝ ×ᵇ t.selfDualTwoFormBundle o hQ b⟯ :=
  ContMDiffSection.prodCongr (.refl _ _) (φ.associatedSectionEquiv Λ⁺ hφ)

/-- The isomorphism `(f, ω) ↦ (f, Φ ω)` is the direct sum of the identity on functions and of the
action of `φ` on smooth self-dual two-forms. -/
theorem abelianDeformationTargetEquiv_def :
    φ.abelianDeformationTargetEquiv o hQ b hφ =
      ContMDiffSection.prodCongr (.refl _ _) (φ.associatedSectionEquiv Λ⁺ hφ) :=
  (rfl)

/-- The value of `(f, ω) ↦ (f, Φ ω)` at a point. -/
@[simp]
theorem abelianDeformationTargetEquiv_apply
    (u : Cₛ^∞⟮IB; ℝ × Λ⁺, Trivial B ℝ ×ᵇ s.selfDualTwoFormBundle o hQ b⟯) (x : B) :
    φ.abelianDeformationTargetEquiv o hQ b hφ u x =
      ((u x).1, φ.associatedContinuousLinearEquiv ℝ Λ⁺ x (u x).2) := by
  simp [abelianDeformationTargetEquiv]

/-- The value of the inverse `(f, ω) ↦ (f, Φ⁻¹ ω)` at a point. -/
@[simp]
theorem abelianDeformationTargetEquiv_symm_apply
    (u : Cₛ^∞⟮IB; ℝ × Λ⁺, Trivial B ℝ ×ᵇ t.selfDualTwoFormBundle o hQ b⟯) (x : B) :
    (φ.abelianDeformationTargetEquiv o hQ b hφ).symm u x =
      ((u x).1, (φ.associatedContinuousLinearEquiv ℝ Λ⁺ x).symm (u x).2) := by
  simp [abelianDeformationTargetEquiv]

/-- The function of `(f, Φ ω)` is `f`. -/
@[simp]
theorem fstLinearMap_abelianDeformationTargetEquiv
    (u : Cₛ^∞⟮IB; ℝ × Λ⁺, Trivial B ℝ ×ᵇ s.selfDualTwoFormBundle o hQ b⟯) :
    ContMDiffSection.fstLinearMap ℝ IB ℝ Λ⁺ ∞ (Trivial B ℝ) (t.selfDualTwoFormBundle o hQ b)
        (φ.abelianDeformationTargetEquiv o hQ b hφ u) =
      ContMDiffSection.fstLinearMap ℝ IB ℝ Λ⁺ ∞ (Trivial B ℝ) (s.selfDualTwoFormBundle o hQ b)
        u := by
  simp [abelianDeformationTargetEquiv]

/-- The self-dual two-form of `(f, Φ ω)` is `Φ ω`. -/
@[simp]
theorem sndLinearMap_abelianDeformationTargetEquiv
    (u : Cₛ^∞⟮IB; ℝ × Λ⁺, Trivial B ℝ ×ᵇ s.selfDualTwoFormBundle o hQ b⟯) :
    ContMDiffSection.sndLinearMap ℝ IB ℝ Λ⁺ ∞ (Trivial B ℝ) (t.selfDualTwoFormBundle o hQ b)
        (φ.abelianDeformationTargetEquiv o hQ b hφ u) =
      φ.associatedSectionEquiv Λ⁺ hφ (ContMDiffSection.sndLinearMap ℝ IB ℝ Λ⁺ ∞ (Trivial B ℝ)
        (s.selfDualTwoFormBundle o hQ b) u) := by
  simp [abelianDeformationTargetEquiv]

/-- The isomorphism of targets induced by the identity equivalence is the identity. -/
@[simp]
theorem abelianDeformationTargetEquiv_refl :
    (Equiv.refl s).abelianDeformationTargetEquiv (IB := IB) o hQ b contMDiff_fiberwiseMap_refl =
      LinearEquiv.refl _ _ := by
  ext u x : 2
  simp

/-- The isomorphism of targets induced by the inverse equivalence is the inverse isomorphism. -/
theorem abelianDeformationTargetEquiv_symm :
    φ.symm.abelianDeformationTargetEquiv o hQ b (φ.contMDiff_fiberwiseMap_symm hφ) =
      (φ.abelianDeformationTargetEquiv o hQ b hφ).symm := by
  ext u x : 2
  simp

/-- The isomorphism of targets induced by a composite equivalence is the composite isomorphism. -/
theorem abelianDeformationTargetEquiv_trans
    {u : SpinCStructure EB (fun x : B ↦ TangentSpace IB x) 4} (ψ : t.Equiv u)
    (hψ : ContMDiff (IB.prod IC) (IB.prod IC) ∞
      (fiberwiseMap (F := SpinC) (F' := SpinC) fun x ↦ ψ.toEquiv x)) :
    (φ.trans ψ).abelianDeformationTargetEquiv o hQ b (φ.contMDiff_fiberwiseMap_trans ψ hφ hψ) =
      (φ.abelianDeformationTargetEquiv o hQ b hφ).trans
        (ψ.abelianDeformationTargetEquiv o hQ b hψ) := by
  ext w x : 2
  simp

variable [FiniteDimensional ℝ EB] [T2Space B]
  [IsContMDiffRiemannianBundle IB ∞ EB (fun x : B ↦ TangentSpace IB x)]
  [ContinuousFiberNorm EB (fun x : B ↦ TangentSpace IB x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EB)]
  (hs : ContMDiff (IB.prod IC) (IB.prod IO) ∞
    (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal) s.frameFiber))
  (ht : ContMDiff (IB.prod IC) (IB.prod IO) ∞
    (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal) t.frameFiber))

-- The tangent spaces have the dimension of the model space.
local instance instFactFinrankTangentSpaceEquivForm (x : B) :
    Fact (finrank ℝ (TangentSpace IB x) = 4) :=
  ⟨(finrank_tangentSpace x).trans
    ((Fact.out : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EB).symm.trans
      finrank_euclideanSpace_fin)⟩

-- The Levi-Civita connection is defined for a continuous metric, which the smooth one is.
local instance instIsContinuousRiemannianBundleTangentSpaceEquivForm :
    IsContinuousRiemannianBundle EB (fun x : B ↦ TangentSpace IB x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := IB) (n := ∞) (F := EB) (V := fun x : B ↦ TangentSpace IB x)

omit [T2Space B] in
/-- **The abelian deformation operators correspond**: `T_t θ = (2 div θ♯, Φ d⁺θ)`. -/
theorem abelianDeformationSection_eq_abelianDeformationTargetEquiv
    (θ : Cₛ^∞⟮IB; EB [⋀^Fin 1]→L[ℝ] ℝ, Λ¹B⟯) :
    t.abelianDeformationSection o hQ b ht θ =
      φ.abelianDeformationTargetEquiv o hQ b hφ (s.abelianDeformationSection o hQ b hs θ) := by
  ext x : 1
  simp only [abelianDeformationTargetEquiv_apply, SpinCStructure.abelianDeformationSection_apply,
    SpinCStructure.selfDualDerivSection_apply, SpinCStructure.selfDualPartSection_apply,
    φ.selfDualPartForm_eq_associatedContinuousLinearEquiv]

variable [ContMDiffFiberBundle ∞ SpinC s.P IB IC] [ContMDiffFiberBundle ∞ SpinC t.P IB IC]
  {oB : Manifold.Orientation IB B (Fin (2 + 2))} {j : SmoothAlmostComplexStructure IB B}
  (hso : ∀ x, OrthonormalFrameLift.fiberOrientation s
    (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x = oB.orientationAt x)
  (hto : ∀ x, OrthonormalFrameLift.fiberOrientation t
    (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x = oB.orientationAt x)
  (hjo : j.IsCompatibleOrientation oB)

/-- **The complex structures `J_S` correspond** under `(f, ω) ↦ (f, Φ ω)`. -/
theorem abelianDeformationTargetComplexStructure_abelianDeformationTargetEquiv
    (w : Cₛ^∞⟮IB; ℝ × Λ⁺, Trivial B ℝ ×ᵇ s.selfDualTwoFormBundle o hQ b⟯) :
    t.abelianDeformationTargetComplexStructure o hQ b ht hto hjo
        (φ.abelianDeformationTargetEquiv o hQ b hφ w) =
      φ.abelianDeformationTargetEquiv o hQ b hφ
        (s.abelianDeformationTargetComplexStructure o hQ b hs hso hjo w) := by
  refine ContMDiffSection.ext fun x ↦ ?_
  have h := t.abelianDeformationTargetComplexStructure_apply_eq_rescaledDeformationComplexStructure
    (hQ := hQ) ht hto hjo (φ.abelianDeformationTargetEquiv o hQ b hφ w) x
  rw [abelianDeformationTargetEquiv_apply, selfDualTwoVector_associatedContinuousLinearEquiv,
    ← s.abelianDeformationTargetComplexStructure_apply_eq_rescaledDeformationComplexStructure hs hso
      hjo w x, Prod.mk.injEq] at h
  rw [abelianDeformationTargetEquiv_apply]
  exact Prod.ext h.1 ((t.selfDualTwoVector o hQ b x).injective
    (h.2.trans (φ.selfDualTwoVector_associatedContinuousLinearEquiv _).symm))

end TauCeti.OrthonormalFrameLift.Equiv
