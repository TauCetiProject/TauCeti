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
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Equiv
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
when `J` is smooth.

In the unitary frame bundle `P` of `J`, the isomorphism is
`[[([p, 1], q), 1], 1] ↦ [([p, 1], [p, 1] ⊗ [q, 1]), 1]`. Both sides are smooth in
`(p, q) ∈ P ×_X E`, since `P` is a principal bundle for the Lie group `U(2)` and the characters
defining `s_ω` and `K` are smooth. An equivariant map is smooth when its composite with one smooth
map of fibres is (`TauCeti.PrincipalBundle.contMDiff_fiberwiseMap_of_comp`). The inverse is smooth
by `TauCeti.PrincipalBundle.contMDiff_symm_of_equivariant`.

Smoothness of the equivalences refers to the charts of the total spaces through the fibres and
needs no smoothness of `J`. When `J` is smooth, the bundles compared are smooth.

## Main results

* `TauCeti.OrthonormalFrameBundle.contMDiffFiberBundle_canonicalBundle`: the canonical circle bundle
  of a `C^n` complex structure `J` is `C^n`, `n ≤ ∞`.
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
  let d := centralizerLieSubgroupData J₀
  let := d.chartedSpace
  have := d.lieGroup
  have := contMDiffFiberBundle_unitaryFrameLift hJ hJ₂ hJ₀ hF hJs d
  exact Extend.contMDiffFiberBundle _
    ((contMDiff_canonicalLineCharacter hJ₀ e h₀ h₂ d).of_le ENat.LEInfty.out)

/-! ### Charge conjugation of the canonical `Spinᶜ` structure -/

section UnitaryFrames

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  (d : Lie.EmbeddedLieSubgroupData IO (Subgroup.centralizer {J₀}) E')

/-- The canonical map `p ↦ [p, 1]` from the unitary frame bundle to the principal bundle of the
canonical `Spinᶜ` structure is smooth. -/
theorem contMDiff_fiberwiseMap_canonicalSpinCStructureInl :
    letI := d.chartedSpace
    ContMDiff (IB.prod 𝓘(ℝ, E')) (IB.prod IC) ∞
      (fiberwiseMap (F := Subgroup.centralizer {J₀}) (F' := SpinC)
        fun x (p : (unitaryFrameLift hJ hJ₂ hJ₀ hF).P x) ↦
          canonicalSpinCStructureInl hJ hJ₂ hJ₀ hF e h₀ h₂ p) := by
  let := d.chartedSpace
  exact Extend.contMDiff_fiberwiseMap_inl (continuous_unitarySpinCLift hJ₀ e h₀ h₂)
    (contMDiff_unitarySpinCLift hJ₀ e h₀ h₂ d)

/-- The canonical map `p ↦ [p, 1]` from the unitary frame bundle to the canonical circle bundle is
smooth. -/
theorem contMDiff_fiberwiseMap_canonicalBundleInl :
    letI := d.chartedSpace
    ContMDiff (IB.prod 𝓘(ℝ, E')) (IB.prod (𝓡 1)) ∞
      (fiberwiseMap (F := Subgroup.centralizer {J₀}) (F' := Circle)
        fun x (p : (unitaryFrameLift hJ hJ₂ hJ₀ hF).P x) ↦ Extend.inl κ hκ p) := by
  let := d.chartedSpace
  exact Extend.contMDiff_fiberwiseMap_inl hκ (contMDiff_canonicalLineCharacter hJ₀ e h₀ h₂ d)

end UnitaryFrames

/-- **The equivalence `conj s_ω ≃ s_ω ⊗ K` is smooth.** -/
theorem contMDiff_fiberwiseMap_chargeConjEquivTwistCanonicalBundle :
    ContMDiff (IB.prod IC) (IB.prod IC) ∞ (fiberwiseMap (F := SpinC) (F' := SpinC) fun x ↦
      (chargeConjEquivTwistCanonicalBundle hJ hJ₂ hJ₀ hF e h₀ h₂).toEquiv x) := by
  let d := centralizerLieSubgroupData J₀
  let := d.chartedSpace
  have := d.lieGroup
  let s := canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂
  have hσ := contMDiff_fiberwiseMap_canonicalSpinCStructureInl (IB := IB) hJ hJ₂ hJ₀ hF e h₀ h₂ d
  refine contMDiff_fiberwiseMap_of_comp contMDiff_id
    (fun x q g ↦ (chargeConjEquivTwistCanonicalBundle hJ hJ₂ hJ₀ hF e h₀ h₂).map_smul x q g)
    (s.contMDiff_fiberwiseMap_chargeConjInl.fiberwiseMap_comp hσ) ?_
  -- On `[[p, 1], 1]` the equivalence is `p ↦ [([p, 1], [p, 1]), 1]`.
  convert (s.contMDiff_fiberwiseMap_twistInl
    (L := canonicalBundle hJ hJ₂ hJ₀ hF e h₀ h₂)).fiberwiseMap_comp
    (FiberProd.contMDiff_fiberwiseMap_mk_iff.2
      ⟨hσ, contMDiff_fiberwiseMap_canonicalBundleInl hJ hJ₂ hJ₀ hF e h₀ h₂ d⟩) using 2
  funext x p
  simp only [Function.comp_apply, SpinCStructure.twistInl_def, SpinCStructure.chargeConjInl_def]
  exact chargeConjEquivTwistCanonicalBundle_toEquiv_inl hJ hJ₂ hJ₀ hF e h₀ h₂ p

variable (Q : X → Type) [TopologicalSpace (TotalSpace Circle Q)] [∀ x, TopologicalSpace (Q x)]
  [FiberBundle Circle Q] [∀ x, MulAction Circleᵐᵒᵖ (Q x)] [PrincipalBundle Circle Q]

/-- **Taubes's isomorphism `conj (s_ω ⊗ E) ≃ s_ω ⊗ (K ⊗ E⁻¹)` is smooth.** -/
theorem contMDiff_fiberwiseMap_chargeConjTwistEquivTwistCanonicalBundle :
    ContMDiff (IB.prod IC) (IB.prod IC) ∞ (fiberwiseMap (F := SpinC) (F' := SpinC) fun x ↦
      (chargeConjTwistEquivTwistCanonicalBundle hJ hJ₂ hJ₀ hF e h₀ h₂ Q).toEquiv x) := by
  let d := centralizerLieSubgroupData J₀
  let := d.chartedSpace
  have := d.lieGroup
  let s := canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂
  let I₀ := 𝓘(ℝ, (Lie.lieSubalgebraOfSubgroup (I := IO) (Subgroup.centralizer {J₀})).toSubmodule)
  -- The canonical maps from the fibre product of the unitary frame bundle and `Q` to `s_ω` and `K`.
  have hp := FiberProd.contMDiff_fiberwiseMap_fst (n := ∞) (IB := IB) (IG := I₀)
    (IH := 𝓡 1) (G := Subgroup.centralizer {J₀}) (H := Circle)
    (P := (unitaryFrameLift hJ hJ₂ hJ₀ hF).P) (Q := Q)
  have hq := FiberProd.contMDiff_fiberwiseMap_snd (n := ∞) (IB := IB) (IG := I₀)
    (IH := 𝓡 1) (G := Subgroup.centralizer {J₀}) (H := Circle)
    (P := (unitaryFrameLift hJ hJ₂ hJ₀ hF).P) (Q := Q)
  have hσ := (contMDiff_fiberwiseMap_canonicalSpinCStructureInl hJ hJ₂ hJ₀ hF e h₀ h₂
    d).fiberwiseMap_comp hp
  have hK := (contMDiff_fiberwiseMap_canonicalBundleInl hJ hJ₂ hJ₀ hF e h₀ h₂
    d).fiberwiseMap_comp hp
  refine contMDiff_fiberwiseMap_of_comp contMDiff_id
    (fun x q g ↦
      (chargeConjTwistEquivTwistCanonicalBundle hJ hJ₂ hJ₀ hF e h₀ h₂ Q).map_smul x q g)
    ((s.twist Q).contMDiff_fiberwiseMap_chargeConjInl.fiberwiseMap_comp
      (s.contMDiff_fiberwiseMap_twistInl.fiberwiseMap_comp
        (FiberProd.contMDiff_fiberwiseMap_mk_iff.2 ⟨hσ, hq⟩))) ?_
  -- On `[[([p, 1], q), 1], 1]` it is `(p, q) ↦ [([p, 1], [p, 1] ⊗ [q, 1]), 1]`.
  convert (s.contMDiff_fiberwiseMap_twistInl
    (L := Tensor Circle (canonicalBundle hJ hJ₂ hJ₀ hF e h₀ h₂) (Inverse Circle Q))
    ).fiberwiseMap_comp (FiberProd.contMDiff_fiberwiseMap_mk_iff.2 ⟨hσ,
      contMDiff_fiberwiseMap_tensorMk.fiberwiseMap_comp (FiberProd.contMDiff_fiberwiseMap_mk_iff.2
        ⟨hK, contMDiff_fiberwiseMap_inverseInl.fiberwiseMap_comp hq⟩)⟩) using 2
  funext x z
  simp only [Function.comp_apply, SpinCStructure.twistInl_def, Tensor.mk_def, FiberProd.fst_mk,
    FiberProd.snd_mk]
  refine (congrArg _ (SpinCStructure.chargeConjInl_def (s.twist Q) x _)).trans ?_
  exact chargeConjTwistEquivTwistCanonicalBundle_toEquiv_inl hJ hJ₂ hJ₀ hF e h₀ h₂ Q z.fst z.snd

/-- **The equivalence `s_ω ⊗ (K ⊗ (K ⊗ E⁻¹)⁻¹) ≃ s_ω ⊗ E` is smooth.** -/
theorem contMDiff_fiberwiseMap_twistTensorInverseTensorInverseEquiv :
    ContMDiff (IB.prod IC) (IB.prod IC) ∞ (fiberwiseMap (F := SpinC) (F' := SpinC) fun x ↦
      (twistTensorInverseTensorInverseEquiv hJ hJ₂ hJ₀ hF e h₀ h₂ Q).toEquiv x) := by
  let s := canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂
  let K := canonicalBundle hJ hJ₂ hJ₀ hF e h₀ h₂
  refine contMDiff_fiberwiseMap_of_comp contMDiff_id
    (fun x q g ↦ (twistTensorInverseTensorInverseEquiv hJ hJ₂ hJ₀ hF e h₀ h₂ Q).map_smul x q g)
    (s.contMDiff_fiberwiseMap_twistInl
      (L := Tensor Circle K (Inverse Circle (Tensor Circle K (Inverse Circle Q))))) ?_
  -- On `[(y, t), 1]` it is `(y, t) ↦ [(y, ε t), 1]`, for `ε : K ⊗ (K ⊗ E⁻¹)⁻¹ ≃ E`.
  convert (s.contMDiff_fiberwiseMap_twistInl (L := Q)).fiberwiseMap_comp
    (PrincipalBundle.Equiv.contMDiff_fiberwiseMap_fiberProd (φ := .refl SpinC s.P)
      ManifoldTotalSpace.contMDiff_fiberwiseMap_refl
      (contMDiff_fiberwiseMap_tensorInverseTensorInverseEquiv (Q := K) (R := Q))) using 2
  funext x z
  -- Write `t = k ⊗ [k ⊗ [q, 1], 1]` for a point `k` of `K`, with `q = ε t`.
  obtain ⟨k⟩ : Nonempty (K x) := nonempty_fiber_of_nonempty Circle K x
  obtain ⟨y, t, rfl⟩ : ∃ y t, z = FiberProd.mk y t := ⟨z.fst, z.snd, (FiberProd.mk_fst_snd z).symm⟩
  obtain ⟨q, rfl⟩ := ((tensorInverseTensorInverseEquiv K Q).toEquiv x).symm.surjective t
  simp only [Function.comp_apply, SpinCStructure.twistInl_def,
    PrincipalBundle.Equiv.fiberProd_toEquiv_mk, _root_.Equiv.apply_symm_apply]
  rw [tensorInverseTensorInverseEquiv_toEquiv_symm_apply k q]
  exact twistTensorInverseTensorInverseEquiv_toEquiv_inl hJ hJ₂ hJ₀ hF e h₀ h₂ Q y k q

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
