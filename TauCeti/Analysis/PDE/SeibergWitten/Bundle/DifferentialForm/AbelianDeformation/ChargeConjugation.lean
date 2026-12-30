/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.DifferentialForm.AbelianDeformation.ComplexLinear
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Spinor.Dirac.Linearization.ChargeConjugation

/-!
# The complex-linear abelian deformation operator of the charge conjugate

Let `M` be an almost Hermitian four-manifold with almost complex structure `j`, and let `s` be a
smooth `Spinᶜ` structure on `M` inducing the orientation of `j`. Its charge conjugate `s'` induces
the same orientation (`TauCeti.SpinCStructure.fiberOrientation_chargeConj`), and the self-dual
two-forms of `s` and `s'` are identified by `κ : Λ⁺_s ≃ Λ⁺_{s'}`, which is the identity on two-forms
(`TauCeti.SpinCStructure.selfDualTwoVector_chargeConj`).

Taubes's homotopy `T_t` from the abelian deformation operator `T θ = (2 div θ♯, d⁺θ)` to a
complex-linear operator, and the complex structure `J_S` of its target, are defined by `j` and the
metric. So `(f, ω) ↦ (f, κ ω)` carries them to the homotopy and to the complex structure of `s'`. In
particular the two complex-linear operators `T₁`, and the complex orientations which they give to
determinant lines, correspond. In contrast, charge conjugation of spinors is conjugate linear.

## Main results

* `TauCeti.SpinCStructure.selfDualTwoVector_chargeConj`: `κ` is the identity on two-vectors.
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

section Fibre

variable {X : Type*} [TopologicalSpace X] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]

/-- **The identification `κ` of self-dual two-forms is the identity on two-vectors**: `α` in `Λ⁺_s`
and `κ α` in `Λ⁺_{s'}` are the same element of `⋀² E x`. -/
@[simp]
theorem selfDualTwoVector_chargeConj (s : SpinCStructure F E 4) {x : X}
    [∀ x, FiniteDimensional ℝ (E x)] (α : s.selfDualTwoFormBundle o hQ b x) :
    s.chargeConj.selfDualTwoVector o hQ b x (s.selfDualTwoFormBundleChargeConjEquiv o hQ b x α) =
      s.selfDualTwoVector o hQ b x α := by
  obtain ⟨p, α, rfl⟩ := AssociatedBundle.exists_mk α
  -- The two-vector of a vector `v` of the two-form bundle is that of its alternating form.
  have key (s : SpinCStructure F E 4) (v : s.twoFormBundle hQ b x) :
      (s.twoFormEquiv hQ b x).symm v =
        (alternatingFormEquiv (E x) 2).symm (s.twoFormBundleEquivAlternatingForm hQ b x v) := by
    rw [LinearEquiv.symm_apply_eq, ← twoFormBundleEquivAlternatingForm_symm_apply,
      LinearEquiv.symm_apply_apply]
  rw [selfDualTwoFormBundleChargeConjEquiv_mk, selfDualTwoVector_apply, selfDualTwoVector_apply,
    selfDualTwoFormBundleInclusion_mk, selfDualTwoFormBundleInclusion_mk, key, key,
    twoFormBundleEquivAlternatingForm_chargeConj_mk_chargeConjInl]

end Fibre

variable {EB : Type} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B] [T2Space B]
  [RiemannianBundle (fun x : B ↦ TangentSpace IB x)]
  [IsContMDiffRiemannianBundle IB ∞ EB (fun x : B ↦ TangentSpace IB x)]
  [ContinuousFiberNorm EB (fun x : B ↦ TangentSpace IB x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EB)]
  (s : SpinCStructure EB (fun x : B ↦ TangentSpace IB x) 4)
  [ContMDiffFiberBundle ∞ SpinC s.P IB IC]
  (hs : ContMDiff (IB.prod IC) (IB.prod IO) ∞
    (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal) s.frameFiber))
  {oB : Manifold.Orientation IB B (Fin (2 + 2))} {j : SmoothAlmostComplexStructure IB B}
  (hso : ∀ x, OrthonormalFrameLift.fiberOrientation s
    (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x = oB.orientationAt x)
  (hjo : j.IsCompatibleOrientation oB)

-- The tangent spaces have the dimension of the model space.
local instance instFactFinrankTangentSpaceAbelianDeformationChargeConj (x : B) :
    Fact (finrank ℝ (TangentSpace IB x) = 4) :=
  ⟨(finrank_tangentSpace x).trans
    ((Fact.out : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EB).symm.trans
      finrank_euclideanSpace_fin)⟩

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
