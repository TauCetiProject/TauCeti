/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.DifferentialForm.AbelianDeformation.ComplexLinear
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.DifferentialForm.ChargeConjugation

/-!
# The abelian deformation operator of the charge conjugate

Let `s` be a smooth `Spinᶜ` structure on a Riemannian four-manifold `M`, with charge conjugate `s'`.
The self-dual two-forms of `s` and `s'` are identified by `κ : Λ⁺_s ≃ Λ⁺_{s'}`, which is the
identity on two-forms (`TauCeti.SpinCStructure.selfDualTwoVector_chargeConj`), and
`(f, ω) ↦ (f, κ ω)` identifies the targets of the abelian deformation operators of `s` and `s'`.
Through it the abelian deformation operators `T θ = (2 div θ♯, d⁺θ)` of `s` and `s'` agree.

Now let `M` be almost Hermitian with almost complex structure `j`, and let `s` induce the
orientation of `j`. Then `s'` induces the same orientation
(`TauCeti.SpinCStructure.fiberOrientation_chargeConj`). Taubes's homotopy `T_t` from `T` to a
complex-linear operator, and the complex structure `J_S` of its target, are defined by `j` and the
metric. So `(f, ω) ↦ (f, κ ω)` carries them to the homotopy and to the complex structure of `s'`. In
particular the two complex-linear operators `T₁`, and the complex orientations which they give to
determinant lines, correspond. In contrast, charge conjugation of spinors is conjugate linear.

## Main definitions

* `TauCeti.SpinCStructure.abelianDeformationTargetChargeConjEquiv`: the isomorphism
  `(f, ω) ↦ (f, κ ω)` of the sections of `ℝ ⊕ Λ⁺_s` and `ℝ ⊕ Λ⁺_{s'}`, the targets of the abelian
  deformation operators.

## Main results

* `TauCeti.SpinCStructure.abelianDeformationSection_chargeConj`: the abelian deformation operators
  of `s` and `s'` agree through `κ`.
* `TauCeti.SpinCStructure.abelianDeformationHomotopySection_chargeConj`: `T_t` for `s'`.
* `TauCeti.SpinCStructure.abelianDeformationTargetComplexStructure_chargeConj`: `J_S` for `s'`.

## References

* C. H. Taubes, *SW ⇒ Gr: From the Seiberg–Witten equations to pseudo-holomorphic curves*, J. Amer.
  Math. Soc. 9 (1996), 845–918, §1–2.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §6.8.
-/

public section

noncomputable section

open Bundle Manifold Module CliffordAlgebra CliffordAlgebra.spinCGroup
  TauCeti.CliffordAlgebra TauCeti.PrincipalBundle TauCeti.OrthonormalFrameBundle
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
local instance finiteDimensional_abelianDeformationChargeConjModel : FiniteDimensional ℝ V :=
  .of_fact_finrank_eq_succ 3

variable {EB : Type} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B] [T2Space B]
  [RiemannianBundle (fun x : B ↦ TangentSpace IB x)]
  (s : SpinCStructure EB (fun x : B ↦ TangentSpace IB x) 4)

local notation "Λ⁺" => TwoFormModel.selfDual o hQ b

/-- The bundle of one-forms `Λ¹ T*B`. -/
local notation "Λ¹B" => fun x : B ↦ TangentSpace IB x [⋀^Fin 1]→L[ℝ] Trivial B ℝ x

/-! ### The identification of the targets -/

variable (o hQ b) in
/-- The isomorphism `(f, ω) ↦ (f, κ ω)` of the smooth sections of `ℝ ⊕ Λ⁺_s` and of
`ℝ ⊕ Λ⁺_{s'}`, for the charge conjugate `s'` of `s`. -/
def abelianDeformationTargetChargeConjEquiv :
    Cₛ^∞⟮IB; ℝ × Λ⁺, Trivial B ℝ ×ᵇ s.selfDualTwoFormBundle o hQ b⟯ ≃ₗ[C^∞⟮IB, B; ℝ⟯]
      Cₛ^∞⟮IB; ℝ × Λ⁺, Trivial B ℝ ×ᵇ s.chargeConj.selfDualTwoFormBundle o hQ b⟯ :=
  ContMDiffSection.prodCongr (.refl _ _) (s.selfDualChargeConjSectionLinearEquiv o hQ b)

omit [FiniteDimensional ℝ EB] [T2Space B] in
/-- The isomorphism `(f, ω) ↦ (f, κ ω)` is the direct sum of the identity on functions and of the
identification `κ` of smooth self-dual two-forms. -/
theorem abelianDeformationTargetChargeConjEquiv_def :
    s.abelianDeformationTargetChargeConjEquiv o hQ b =
      ContMDiffSection.prodCongr (.refl _ _) (s.selfDualChargeConjSectionLinearEquiv o hQ b) :=
  (rfl)

omit [FiniteDimensional ℝ EB] [T2Space B] in
/-- The value of `(f, ω) ↦ (f, κ ω)` at a point. -/
@[simp]
theorem abelianDeformationTargetChargeConjEquiv_apply
    (u : Cₛ^∞⟮IB; ℝ × Λ⁺, Trivial B ℝ ×ᵇ s.selfDualTwoFormBundle o hQ b⟯) (x : B) :
    s.abelianDeformationTargetChargeConjEquiv o hQ b u x =
      ((u x).1, s.selfDualTwoFormBundleChargeConjEquiv o hQ b x (u x).2) := by
  simp [abelianDeformationTargetChargeConjEquiv]

omit [FiniteDimensional ℝ EB] [T2Space B] in
/-- The value of the inverse `(f, ω) ↦ (f, κ⁻¹ ω)` at a point. -/
@[simp]
theorem abelianDeformationTargetChargeConjEquiv_symm_apply
    (u : Cₛ^∞⟮IB; ℝ × Λ⁺, Trivial B ℝ ×ᵇ s.chargeConj.selfDualTwoFormBundle o hQ b⟯) (x : B) :
    (s.abelianDeformationTargetChargeConjEquiv o hQ b).symm u x =
      ((u x).1, (s.selfDualTwoFormBundleChargeConjEquiv o hQ b x).symm (u x).2) := by
  simp [abelianDeformationTargetChargeConjEquiv]

/-! ### The abelian deformation operator and Taubes's homotopy -/

variable [IsContMDiffRiemannianBundle IB ∞ EB (fun x : B ↦ TangentSpace IB x)]
  [ContinuousFiberNorm EB (fun x : B ↦ TangentSpace IB x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EB)]
  (hs : ContMDiff (IB.prod IC) (IB.prod IO) ∞
    (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal) s.frameFiber))

-- The tangent spaces have the dimension of the model space.
local instance instFactFinrankTangentSpaceAbelianDeformationChargeConj (x : B) :
    Fact (finrank ℝ (TangentSpace IB x) = 4) :=
  ⟨(finrank_tangentSpace x).trans
    ((Fact.out : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EB).symm.trans
      finrank_euclideanSpace_fin)⟩

-- The Levi-Civita connection is defined for a continuous metric, which the smooth one is.
local instance instIsContinuousRiemannianBundleTangentSpaceAbelianDeformationChargeConj :
    IsContinuousRiemannianBundle EB (fun x : B ↦ TangentSpace IB x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := IB) (n := ∞) (F := EB) (V := fun x : B ↦ TangentSpace IB x)

omit [T2Space B] in
/-- **The abelian deformation operator of the charge conjugate** is that of `s`, through the
identification of the self-dual two-forms: `T_{s'} θ = (2 div θ♯, κ d⁺θ)`. -/
theorem abelianDeformationSection_chargeConj
    (θ : Cₛ^∞⟮IB; EB [⋀^Fin 1]→L[ℝ] ℝ, Λ¹B⟯) :
    s.chargeConj.abelianDeformationSection o hQ b
        (s.contMDiff_fiberwiseMap_frameFiber_chargeConj hs) θ =
      s.abelianDeformationTargetChargeConjEquiv o hQ b
        (s.abelianDeformationSection o hQ b hs θ) := by
  ext x : 1
  simp only [abelianDeformationTargetChargeConjEquiv_apply, abelianDeformationSection_apply,
    selfDualDerivSection_apply, selfDualPartSection_apply, selfDualPartForm_chargeConj]

variable [ContMDiffFiberBundle ∞ SpinC s.P IB IC]
  {oB : Manifold.Orientation IB B (Fin (2 + 2))} {j : SmoothAlmostComplexStructure IB B}
  (hso : ∀ x, OrthonormalFrameLift.fiberOrientation s
    (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x = oB.orientationAt x)
  (hjo : j.IsCompatibleOrientation oB)

/-- **Taubes's homotopy of the charge conjugate** is that of `s`, through the identification of the
self-dual two-forms: `T_t θ` for `s'` is `(f, κ ω)` for `(f, ω) = T_t θ`. -/
theorem abelianDeformationHomotopySection_chargeConj (t : ℝ)
    (θ : Cₛ^∞⟮IB; EB [⋀^Fin 1]→L[ℝ] ℝ,
      fun x : B ↦ TangentSpace IB x [⋀^Fin 1]→L[ℝ] Trivial B ℝ x⟯) :
    s.chargeConj.abelianDeformationHomotopySection o hQ b
        (s.contMDiff_fiberwiseMap_frameFiber_chargeConj hs)
        (fun x ↦ (s.fiberOrientation_chargeConj _ x).trans (hso x)) hjo t θ =
      s.abelianDeformationTargetChargeConjEquiv o hQ b
        (s.abelianDeformationHomotopySection o hQ b hs hso hjo t θ) := by
  refine ContMDiffSection.ext fun x ↦ ?_
  have h := (s.chargeConj.abelianDeformationHomotopySection_apply_eq_deformationTargetEval
    (hQ := hQ) (s.contMDiff_fiberwiseMap_frameFiber_chargeConj hs)
    (fun x ↦ (s.fiberOrientation_chargeConj _ x).trans (hso x)) hjo t θ x).trans
      (s.abelianDeformationHomotopySection_apply_eq_deformationTargetEval
        (hQ := hQ) hs hso hjo t θ x).symm
  rw [Prod.mk.injEq] at h
  rw [abelianDeformationTargetChargeConjEquiv_apply]
  exact Prod.ext h.1 ((s.chargeConj.selfDualTwoVector o hQ b x).injective
    (h.2.trans (s.selfDualTwoVector_chargeConj _).symm))

/-- **The complex structure `J_S` of the charge conjugate** is that of `s`, through the
identification `(f, ω) ↦ (f, κ ω)`. -/
theorem abelianDeformationTargetComplexStructure_chargeConj
    (w : Cₛ^∞⟮IB; ℝ × TwoFormModel.selfDual o hQ b,
      Trivial B ℝ ×ᵇ s.selfDualTwoFormBundle o hQ b⟯) :
    s.chargeConj.abelianDeformationTargetComplexStructure o hQ b
        (s.contMDiff_fiberwiseMap_frameFiber_chargeConj hs)
        (fun x ↦ (s.fiberOrientation_chargeConj _ x).trans (hso x)) hjo
        (s.abelianDeformationTargetChargeConjEquiv o hQ b w) =
      s.abelianDeformationTargetChargeConjEquiv o hQ b
        (s.abelianDeformationTargetComplexStructure o hQ b hs hso hjo w) := by
  refine ContMDiffSection.ext fun x ↦ ?_
  have h := s.chargeConj
    |>.abelianDeformationTargetComplexStructure_apply_eq_rescaledDeformationComplexStructure
      (hQ := hQ) (s.contMDiff_fiberwiseMap_frameFiber_chargeConj hs)
      (fun x ↦ (s.fiberOrientation_chargeConj _ x).trans (hso x)) hjo
      (s.abelianDeformationTargetChargeConjEquiv o hQ b w) x
  rw [abelianDeformationTargetChargeConjEquiv_apply, selfDualTwoVector_chargeConj,
    ← s.abelianDeformationTargetComplexStructure_apply_eq_rescaledDeformationComplexStructure hs hso
      hjo w x, Prod.mk.injEq] at h
  rw [abelianDeformationTargetChargeConjEquiv_apply]
  exact Prod.ext h.1 ((s.chargeConj.selfDualTwoVector o hQ b x).injective
    (h.2.trans (s.selfDualTwoVector_chargeConj _).symm))

end TauCeti.SpinCStructure
