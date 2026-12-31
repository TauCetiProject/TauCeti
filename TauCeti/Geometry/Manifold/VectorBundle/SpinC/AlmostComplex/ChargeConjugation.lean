/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.SpinC.AlmostComplex
public import TauCeti.Geometry.Manifold.VectorBundle.SpinC.Twist.ChargeConjugation
public import TauCeti.Topology.VectorBundle.SpinStructure.AlmostComplex.ChargeConjugation
import TauCeti.Geometry.Lie.CliffordAlgebra.SpinC.UnitaryLift
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Tensor
import TauCeti.Geometry.Manifold.FiberBundle.Principal.SmoothOfComp

/-!
# Smoothness of Taubes's charge conjugation isomorphism

Let `s_ω` be the canonical `Spinᶜ` structure of a rank-four bundle with an orthogonal complex
structure `J` over a manifold, `K` its canonical circle bundle
(`TauCeti.OrthonormalFrameBundle.canonicalBundle`), and `E` a principal `U(1)`-bundle. Taubes's
isomorphism

`conj (s_ω ⊗ E) ≃ s_ω ⊗ (K ⊗ E⁻¹)`

(`TauCeti.OrthonormalFrameBundle.chargeConjTwistEquivTwistCanonicalBundle`) compares the
Seiberg–Witten equations of the labels `E` and `K ⊗ E⁻¹`. It is constructed as an equivalence of
topological principal `Spinᶜ(4)`-bundles. This file shows that it is smooth, which is
what is needed to transport smooth spinors and connections along it, and that `K` is a smooth bundle
when the vector bundle, its metric and `J` are smooth.

Taubes's isomorphism is the equivalence `conj (s ⊗ E) ≃ s ⊗ (L⁻¹ ⊗ E⁻¹)`, smooth for every `Spinᶜ`
structure `s` (`TauCeti.SpinCStructure.contMDiff_fiberwiseMap_chargeConjTwistEquivTwist`),
followed by the twist of `s_ω` by `L⁻¹ ⊗ E⁻¹ ≃ K ⊗ E⁻¹`. Twisting and extending the structure group
preserve smooth equivalences, so it remains to see that `L⁻¹ ≃ K` is smooth. In the unitary frame
bundle `P` of `J`, it is `[[p, 1], 1] ↦ [p, 1]`. Both sides are smooth in `p`, since `P` is a
principal bundle for the Lie group `U(2)` and the homomorphisms defining `s_ω`, `L⁻¹` and `K` are
smooth. An equivariant map is smooth when its composite with one smooth map of fibres is
(`TauCeti.PrincipalBundle.contMDiff_fiberwiseMap_of_comp`). The inverses are smooth by
`TauCeti.PrincipalBundle.contMDiff_symm_of_equivariant`.

Smoothness of the equivalences refers to the charts of the total spaces through the fibres and
needs no smoothness of `J`. When the vector bundle, its metric, `J` and `E` are smooth, the bundles
compared are smooth.

## Main results

* `TauCeti.OrthonormalFrameBundle.contMDiffFiberBundle_canonicalBundle`: the canonical circle bundle
  of a `C^n` complex structure `J` is `C^n`, `n ≤ ∞`.
* `TauCeti.OrthonormalFrameBundle.contMDiff_fiberwiseMap_inverseDeterminantBundleEquivCanonicalBundle`:
  the equivalence `L⁻¹ ≃ K` is smooth.
* `TauCeti.OrthonormalFrameBundle.contMDiff_fiberwiseMap_chargeConjEquivTwistCanonicalBundle`:
  the equivalence `conj s_ω ≃ s_ω ⊗ K` is smooth.
* `TauCeti.OrthonormalFrameBundle.contMDiff_fiberwiseMap_chargeConjTwistEquivTwistCanonicalBundle`:
  Taubes's isomorphism `conj (s_ω ⊗ E) ≃ s_ω ⊗ (K ⊗ E⁻¹)` is smooth.
* `TauCeti.OrthonormalFrameBundle.contMDiff_fiberwiseMap_twistTensorInverseTensorInverseEquiv`:
  the equivalence `s_ω ⊗ (K ⊗ (K ⊗ E⁻¹)⁻¹) ≃ s_ω ⊗ E`, through which Taubes's isomorphism is
  involutive, is smooth.
* `TauCeti.SmoothAlmostComplexStructure.contMDiffFiberBundle_canonicalBundle`: the canonical circle
  bundle of an almost Hermitian four-manifold is smooth.

## References

* C. H. Taubes, *GR = SW: counting curves and connections*, J. Differential Geom. 52 (1999),
  453–609.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §3.4.
-/

public section

noncomputable section

open Bundle Manifold Module MulOpposite CliffordAlgebra CliffordAlgebra.spinCGroup
  TauCeti.CliffordAlgebra TauCeti.PrincipalBundle
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open scoped ContDiff Manifold RealInnerProductSpace

namespace TauCeti

/-- The Euclidean space `ℝ⁴`. -/
local notation "ℝ⁴" => EuclideanSpace ℝ (Fin 4)
/-- The proof that the standard form on `ℝ⁴` is nonzero, on which `Spinᶜ(4)` depends. -/
local notation "hpos" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm 4 0)
local notation "SpinC" => spinCGroup (realCliffordForm 4 0) hpos
local notation "IO" => Unitary.model (ℝ⁴ →L[ℝ] ℝ⁴)
local notation "IC" => ModelWithCorners.prod 𝓘(ℝ, realSpinLieModel 4) (𝓡 1)

/-- The inverse determinant character `Spinᶜ(4) → U(1)`, `g ↦ (det g)⁻¹`, is continuous. -/
local notation "hδ" => spinCGroup.continuous_inv_det (realCliffordForm 4 0) hpos

namespace OrthonormalFrameBundle

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {X : Type*} [TopologicalSpace X] [ChartedSpace HB X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContinuousFiberNorm F E]
  {J : ∀ x, E x ≃ₗᵢ[ℝ] E x} {J₀ : unitary (ℝ⁴ →L[ℝ] ℝ⁴)}
  (hJ : Continuous fun v : TotalSpace F E ↦ (⟨v.proj, J v.proj v.snd⟩ : TotalSpace F E))
  (hJ₂ : ∀ x v, J x (J x v) = -v)
  (hJ₀ : ∀ v, (J₀ : ℝ⁴ →L[ℝ] ℝ⁴) ((J₀ : ℝ⁴ →L[ℝ] ℝ⁴) v) = -v) (hF : finrank ℝ F = 4)
  (e : OrthonormalBasis (Fin 4) ℝ ℝ⁴)
  (h₀ : (J₀ : ℝ⁴ →L[ℝ] ℝ⁴) (e 0) = e 1) (h₂ : (J₀ : ℝ⁴ →L[ℝ] ℝ⁴) (e 2) = e 3)

/-- The inverse complex determinant `κ : U(ℝ⁴, J₀) → U(1)`
(`TauCeti.canonicalLineCharacter`). -/
local notation "κ" => ContinuousMonoidHom.toMonoidHom (canonicalLineCharacter hJ₀ e h₀ h₂)

/-- The inverse complex determinant is continuous. -/
local notation "hκ" => map_continuous (canonicalLineCharacter hJ₀ e h₀ h₂)

/-! ### The canonical circle bundle -/

/-- **The canonical circle bundle of a `C^n` complex structure is `C^n`**, `n ≤ ∞`, when the vector
bundle, its metric and `J` are `C^n`. -/
theorem contMDiffFiberBundle_canonicalBundle {n : ℕ∞ω} [ENat.LEInfty n]
    [ContMDiffVectorBundle n F E IB] [IsContMDiffRiemannianBundle IB n F E]
    (hJs : ContMDiff (IB.prod 𝓘(ℝ, F)) (IB.prod 𝓘(ℝ, F)) n
      fun v : TotalSpace F E ↦ (⟨v.proj, J v.proj v.snd⟩ : TotalSpace F E)) :
    ContMDiffFiberBundle n Circle (canonicalBundle hJ hJ₂ hJ₀ hF e h₀ h₂) IB (𝓡 1) := by
  let d := centralizerEmbeddedLieSubgroupData J₀
  let := d.chartedSpace
  have := d.lieGroup
  have := contMDiffFiberBundle_unitaryFrameLift hJ hJ₂ hJ₀ hF hJs d
  exact Extend.contMDiffFiberBundle _
    ((contMDiff_canonicalLineCharacter hJ₀ e h₀ h₂ d).of_le ENat.LEInfty.out)

/-- The canonical map `p ↦ [p, 1]` from the unitary frame bundle to the canonical circle bundle is
smooth, for any data of `U(ℝ⁴, J₀)` as an embedded Lie subgroup. -/
theorem contMDiff_fiberwiseMap_inl_canonicalBundle {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] (d : Lie.EmbeddedLieSubgroupData IO (Subgroup.centralizer {J₀}) E') :
    letI := d.chartedSpace
    ContMDiff (IB.prod 𝓘(ℝ, E')) (IB.prod (𝓡 1)) ∞
      (fiberwiseMap (F := Subgroup.centralizer {J₀}) (F' := Circle)
        fun x (p : (unitaryFrameLift hJ hJ₂ hJ₀ hF).P x) ↦ Extend.inl κ hκ p) := by
  let := d.chartedSpace
  exact Extend.contMDiff_fiberwiseMap_inl hκ (contMDiff_canonicalLineCharacter hJ₀ e h₀ h₂ d)

/-- **The equivalence `L⁻¹ ≃ K` is smooth**, from the inverse determinant bundle of the canonical
`Spinᶜ` structure to the canonical circle bundle. -/
theorem contMDiff_fiberwiseMap_inverseDeterminantBundleEquivCanonicalBundle :
    ContMDiff (IB.prod (𝓡 1)) (IB.prod (𝓡 1)) ∞ (fiberwiseMap (F := Circle) (F' := Circle) fun x ↦
      (inverseDeterminantBundleEquivCanonicalBundle hJ hJ₂ hJ₀ hF e h₀ h₂).toEquiv x) := by
  let d := centralizerEmbeddedLieSubgroupData J₀
  let := d.chartedSpace
  have := d.lieGroup
  -- On `[[p, 1], 1]` the equivalence is `p ↦ [p, 1]`.
  refine contMDiff_fiberwiseMap_of_comp contMDiff_id
    (fun x q g ↦
      (inverseDeterminantBundleEquivCanonicalBundle hJ hJ₂ hJ₀ hF e h₀ h₂).map_smul x q g)
    ((Extend.contMDiff_fiberwiseMap_inl (P := (canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).P)
      hδ (contMDiff_real_inv_det 4 hpos)).fiberwiseMap_comp
        (contMDiff_fiberwiseMap_canonicalSpinCStructureInl hJ hJ₂ hJ₀ hF e h₀ h₂ d)) ?_
  convert contMDiff_fiberwiseMap_inl_canonicalBundle hJ hJ₂ hJ₀ hF e h₀ h₂ d using 2
  funext x p
  exact inverseDeterminantBundleEquivCanonicalBundle_toEquiv_inl hJ hJ₂ hJ₀ hF e h₀ h₂ p

/-! ### Charge conjugation of the canonical `Spinᶜ` structure -/

/-- **The equivalence `conj s_ω ≃ s_ω ⊗ K` is smooth.** -/
theorem contMDiff_fiberwiseMap_chargeConjEquivTwistCanonicalBundle :
    ContMDiff (IB.prod IC) (IB.prod IC) ∞ (fiberwiseMap (F := SpinC) (F' := SpinC) fun x ↦
      (chargeConjEquivTwistCanonicalBundle hJ hJ₂ hJ₀ hF e h₀ h₂).toEquiv x) := by
  rw [chargeConjEquivTwistCanonicalBundle_def]
  simp only [OrthonormalFrameLift.Equiv.trans_toEquiv, _root_.Equiv.coe_trans]
  refine (SpinCStructure.contMDiff_fiberwiseMap_twistEquiv ?_
    (contMDiff_fiberwiseMap_inverseDeterminantBundleEquivCanonicalBundle hJ hJ₂ hJ₀ hF e h₀ h₂)
    ).fiberwiseMap_comp
      (canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).contMDiff_fiberwiseMap_chargeConjEquivTwist
  simpa only [OrthonormalFrameLift.Equiv.refl_toEquiv] using
    ManifoldTotalSpace.contMDiff_fiberwiseMap_refl

variable (Q : X → Type) [TopologicalSpace (TotalSpace Circle Q)] [∀ x, TopologicalSpace (Q x)]
  [FiberBundle Circle Q] [∀ x, MulAction Circleᵐᵒᵖ (Q x)] [PrincipalBundle Circle Q]

/-- **Taubes's isomorphism `conj (s_ω ⊗ E) ≃ s_ω ⊗ (K ⊗ E⁻¹)` is smooth.** -/
theorem contMDiff_fiberwiseMap_chargeConjTwistEquivTwistCanonicalBundle :
    ContMDiff (IB.prod IC) (IB.prod IC) ∞ (fiberwiseMap (F := SpinC) (F' := SpinC) fun x ↦
      (chargeConjTwistEquivTwistCanonicalBundle hJ hJ₂ hJ₀ hF e h₀ h₂ Q).toEquiv x) := by
  rw [chargeConjTwistEquivTwistCanonicalBundle_def]
  simp only [OrthonormalFrameLift.Equiv.trans_toEquiv, _root_.Equiv.coe_trans]
  -- The second factor is the twist by the tensor product of `L⁻¹ ≃ K` with the identity of `E⁻¹`.
  refine (SpinCStructure.contMDiff_fiberwiseMap_twistEquiv ?_
    (PrincipalBundle.Equiv.contMDiff_fiberwiseMap_extend
      (PrincipalBundle.Equiv.contMDiff_fiberwiseMap_fiberProd
        (contMDiff_fiberwiseMap_inverseDeterminantBundleEquivCanonicalBundle hJ hJ₂ hJ₀ hF e h₀ h₂)
        ManifoldTotalSpace.contMDiff_fiberwiseMap_refl) _ (contMDiff_mul (𝓡 1) ∞))
    ).fiberwiseMap_comp
      (SpinCStructure.contMDiff_fiberwiseMap_chargeConjTwistEquivTwist Q
        (canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂))
  simpa only [OrthonormalFrameLift.Equiv.refl_toEquiv] using
    ManifoldTotalSpace.contMDiff_fiberwiseMap_refl

/-- **The equivalence `s_ω ⊗ (K ⊗ (K ⊗ E⁻¹)⁻¹) ≃ s_ω ⊗ E` is smooth.** -/
theorem contMDiff_fiberwiseMap_twistTensorInverseTensorInverseEquiv :
    ContMDiff (IB.prod IC) (IB.prod IC) ∞ (fiberwiseMap (F := SpinC) (F' := SpinC) fun x ↦
      (twistTensorInverseTensorInverseEquiv hJ hJ₂ hJ₀ hF e h₀ h₂ Q).toEquiv x) := by
  rw [twistTensorInverseTensorInverseEquiv_def]
  refine SpinCStructure.contMDiff_fiberwiseMap_twistEquiv ?_
    (contMDiff_fiberwiseMap_tensorInverseTensorInverseEquiv
      (P := canonicalBundle hJ hJ₂ hJ₀ hF e h₀ h₂) (Q := Q))
  simpa only [OrthonormalFrameLift.Equiv.refl_toEquiv] using
    ManifoldTotalSpace.contMDiff_fiberwiseMap_refl

end OrthonormalFrameBundle

/-! ### Almost Hermitian four-manifolds -/

namespace SmoothAlmostComplexStructure

variable {EB : Type} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  [RiemannianBundle (fun x : B ↦ TangentSpace IB x)]
  [IsContMDiffRiemannianBundle IB ∞ EB (fun x : B ↦ TangentSpace IB x)]
  [ContinuousFiberNorm EB (fun x : B ↦ TangentSpace IB x)]
  (j : SmoothAlmostComplexStructure IB B)
  (hj : ∀ (x : B) (u v : TangentSpace IB x), ⟪j x u, j x v⟫ = ⟪u, v⟫)
  {J₀ : unitary (ℝ⁴ →L[ℝ] ℝ⁴)}
  (hJ₀ : ∀ v, (J₀ : ℝ⁴ →L[ℝ] ℝ⁴) ((J₀ : ℝ⁴ →L[ℝ] ℝ⁴) v) = -v) (hF : finrank ℝ EB = 4)
  (e : OrthonormalBasis (Fin 4) ℝ ℝ⁴)
  (h₀ : (J₀ : ℝ⁴ →L[ℝ] ℝ⁴) (e 0) = e 1) (h₂ : (J₀ : ℝ⁴ →L[ℝ] ℝ⁴) (e 2) = e 3)

/-- **The canonical circle bundle of an almost Hermitian four-manifold is smooth.** -/
instance contMDiffFiberBundle_canonicalBundle :
    ContMDiffFiberBundle ∞ Circle
      (OrthonormalFrameBundle.canonicalBundle (F := EB)
        (j.contMDiff_totalSpaceMk_tangentLinearIsometryEquiv hj).continuous
        (j.tangentLinearIsometryEquiv_apply_apply hj) hJ₀ hF e h₀ h₂) IB (𝓡 1) :=
  OrthonormalFrameBundle.contMDiffFiberBundle_canonicalBundle _ _ hJ₀ hF e h₀ h₂
    (j.contMDiff_totalSpaceMk_tangentLinearIsometryEquiv hj)

end SmoothAlmostComplexStructure

end TauCeti
