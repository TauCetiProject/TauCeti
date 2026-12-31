/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.SpinC.Connection.Twist.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.SpinC.SmoothConjugate
public import TauCeti.Topology.VectorBundle.SpinStructure.Twist.ChargeConjugation
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Equiv
import TauCeti.Geometry.Manifold.FiberBundle.Principal.SmoothOfComp

/-!
# Smoothness of the equivalences between twists and charge conjugates

Let `s` be a `Spinᶜ(n)` structure with principal bundle `P` over a manifold, and `E` a principal
`U(1)`-bundle. The charge conjugates of `s` and of the twist `s ⊗ E` are twists:

* `conj s ≃ s ⊗ (P ×_{det⁻¹} U(1))` (`TauCeti.SpinCStructure.chargeConjEquivTwist`),
* `conj (s ⊗ E) ≃ conj s ⊗ E⁻¹` (`TauCeti.SpinCStructure.chargeConjTwistEquivInverse`),
* `conj (s ⊗ E) ≃ s ⊗ ((P ×_{det⁻¹} U(1)) ⊗ E⁻¹)`
  (`TauCeti.SpinCStructure.chargeConjTwistEquivTwist`).

These are equivalences of topological principal bundles. This file shows that they are smooth on
the total spaces, charted through the fibres, and that twisting preserves smooth equivalences. In
each case the equivalence is equivariant, and its composite with the smooth canonical map from `P`
or `P ×_B E` is given by an explicit formula in smooth maps. Inverses are smooth by
`TauCeti.PrincipalBundle.contMDiff_symm_of_equivariant`.

## Main results

* `TauCeti.SpinCStructure.contMDiff_fiberwiseMap_twistEquiv`: twists of smoothly equivalent
  `Spinᶜ` structures by smoothly equivalent bundles are smoothly equivalent.
* `TauCeti.SpinCStructure.contMDiff_fiberwiseMap_chargeConjEquivTwist`,
  `TauCeti.SpinCStructure.contMDiff_fiberwiseMap_chargeConjTwistEquiv`,
  `TauCeti.SpinCStructure.contMDiff_fiberwiseMap_chargeConjTwistEquivInverse`,
  `TauCeti.SpinCStructure.contMDiff_fiberwiseMap_chargeConjTwistEquivTwist`: the equivalences above
  are smooth.
* `TauCeti.SpinCStructure.contMDiffFiberBundle_inverseDeterminantBundle`: the inverse determinant
  bundle `P ×_{det⁻¹} U(1)` of a smooth `Spinᶜ` structure is smooth.

## References

* H. B. Lawson, M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989, Appendix D.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §3.1.
-/

public section

noncomputable section

open Bundle Manifold MulOpposite CliffordAlgebra CliffordAlgebra.spinCGroup
  TauCeti.CliffordAlgebra TauCeti.PrincipalBundle
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open scoped ContDiff Manifold

namespace TauCeti.SpinCStructure

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : B → Type} [TopologicalSpace (TotalSpace F V)]
  [∀ b, NormedAddCommGroup (V b)] [∀ b, InnerProductSpace ℝ (V b)]
  [FiberBundle F V] [VectorBundle ℝ F V] {n : ℕ} [NeZero n]
  {L L' : B → Type}
  [TopologicalSpace (TotalSpace Circle L)] [∀ b, TopologicalSpace (L b)] [FiberBundle Circle L]
  [∀ b, MulAction Circleᵐᵒᵖ (L b)] [PrincipalBundle Circle L]
  [TopologicalSpace (TotalSpace Circle L')] [∀ b, TopologicalSpace (L' b)] [FiberBundle Circle L']
  [∀ b, MulAction Circleᵐᵒᵖ (L' b)] [PrincipalBundle Circle L']

/-- The proof that the standard form on `ℝⁿ`, `n ≥ 1`, is nonzero, on which `Spinᶜ(n)` depends. -/
local notation "hQ" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0)
local notation "SpinC" => spinCGroup (realCliffordForm n 0) hQ
local notation "IC" => ModelWithCorners.prod 𝓘(ℝ, realSpinLieModel n) (𝓡 1)

/-- Charge conjugation of `Spinᶜ(n)` as a homomorphism. -/
local notation "χ" => MonoidHom.ofClass (spinCGroup.chargeConj (realCliffordForm n 0) hQ)

/-- Charge conjugation is continuous. -/
local notation "hχ" => spinCGroup.continuous_chargeConj (realCliffordForm n 0) hQ

/-- Multiplication by the central circle, `μ (a, w) = a [1, w]`. -/
local notation "μ" => spinCGroup.mulCircle (realCliffordForm n 0) hQ

/-- Multiplication by the central circle is continuous. -/
local notation "hμ" => spinCGroup.continuous_mulCircle (realCliffordForm n 0) hQ

/-- The inverse determinant character `Spinᶜ(n) → U(1)`, `g ↦ (det g)⁻¹`. -/
local notation "δ" => (spinCGroup.det (realCliffordForm n 0) hQ)⁻¹

/-- The inverse determinant character is continuous. -/
local notation "hδ" => spinCGroup.continuous_inv_det (realCliffordForm n 0) hQ

/-! ### Twists of smooth equivalences -/

/-- **Twisting preserves smooth equivalences**: if the equivalences `φ : s ≃ t` of `Spinᶜ`
structures and `ψ : L ≃ L'` of principal `U(1)`-bundles are smooth, so is the equivalence of
twists `[(p, l), a] ↦ [(φ p, ψ l), a]`. -/
theorem contMDiff_fiberwiseMap_twistEquiv {s t : SpinCStructure F V n} {φ : s.Equiv t}
    {ψ : PrincipalBundle.Equiv Circle L L'}
    (hφ : ContMDiff (IB.prod IC) (IB.prod IC) ∞
      (fiberwiseMap (F := SpinC) (F' := SpinC) fun x ↦ φ.toEquiv x))
    (hψ : ContMDiff (IB.prod (𝓡 1)) (IB.prod (𝓡 1)) ∞
      (fiberwiseMap (F := Circle) (F' := Circle) fun x ↦ ψ.toEquiv x)) :
    ContMDiff (IB.prod IC) (IB.prod IC) ∞
      (fiberwiseMap (F := SpinC) (F' := SpinC) fun x ↦ (twistEquiv φ ψ).toEquiv x) := by
  refine contMDiff_fiberwiseMap_of_comp contMDiff_id
    (fun b q g ↦ (twistEquiv φ ψ).map_smul b q g) s.contMDiff_fiberwiseMap_twistInl ?_
  convert (t.contMDiff_fiberwiseMap_twistInl (L := L')).fiberwiseMap_comp
    (PrincipalBundle.Equiv.contMDiff_fiberwiseMap_fiberProd
      (φ := φ.toPrincipalBundleEquiv) hφ hψ) using 2
  funext x z
  simp only [Function.comp_apply, twistInl_def]
  exact OrthonormalFrameLift.twistEquiv_toEquiv_inl _ _ _ _ _ φ ψ x z.fst z.snd

/-! ### The inverse determinant bundle -/

/-- The inverse determinant character of `Spinᶜ(n)` is smooth. -/
private theorem contMDiff_inv_det : ContMDiff IC (𝓡 1) ∞ δ :=
  (contMDiff_realDet n hQ).inv

/-- **The inverse determinant bundle of a smooth `Spinᶜ` structure is smooth.** -/
instance contMDiffFiberBundle_inverseDeterminantBundle (s : SpinCStructure F V n)
    [ContMDiffFiberBundle ∞ SpinC s.P IB IC] :
    ContMDiffFiberBundle ∞ Circle s.inverseDeterminantBundle IB (𝓡 1) :=
  Extend.contMDiffFiberBundle IC contMDiff_inv_det

/-! ### Charge conjugates as twists -/

/-- **The equivalence `conj s ≃ s ⊗ (P ×_{det⁻¹} U(1))` is smooth.** -/
theorem contMDiff_fiberwiseMap_chargeConjEquivTwist (s : SpinCStructure F V n) :
    ContMDiff (IB.prod IC) (IB.prod IC) ∞
      (fiberwiseMap (F := SpinC) (F' := SpinC) fun x ↦ s.chargeConjEquivTwist.toEquiv x) := by
  refine contMDiff_fiberwiseMap_of_comp contMDiff_id
    (fun b q g ↦ s.chargeConjEquivTwist.map_smul b q g) s.contMDiff_fiberwiseMap_chargeConjInl ?_
  -- On `[p, 1]` the equivalence is `p ↦ [(p, [p, 1]), 1]`.
  convert (s.contMDiff_fiberwiseMap_twistInl (L := s.inverseDeterminantBundle)).fiberwiseMap_comp
    (FiberProd.contMDiff_fiberwiseMap_mk_iff.2
      ⟨contMDiff_id.congr (congrFun ManifoldTotalSpace.fiberwiseMap_id),
        Extend.contMDiff_fiberwiseMap_inl hδ contMDiff_inv_det⟩) using 2
  funext x p
  simp only [Function.comp_apply, twistInl_def, chargeConjInl_def]
  exact s.chargeConjEquivTwist_toEquiv_inl x p

/-- An equivalence `Ψ : conj (s ⊗ L) ≃ t` is smooth when the map `(p, l) ↦ Ψ [[(p, l), 1], 1]` on
the fibre product `P ×_B L` is, because `(p, l) ↦ [[(p, l), 1], 1]` is smooth. -/
theorem contMDiff_fiberwiseMap_of_chargeConj_twist {s t : SpinCStructure F V n}
    {Ψ : (s.twist L).chargeConj.Equiv t} {φ : ∀ x, FiberProd s.P L x → t.P x}
    (hφ : ContMDiff (IB.prod (ModelWithCorners.prod IC (𝓡 1))) (IB.prod IC) ∞
      (fiberwiseMap (F := SpinC × Circle) (F' := SpinC) φ))
    (hΨ : ∀ x (p : s.P x) (l : L x),
      Ψ.toEquiv x (Extend.inl χ hχ (Extend.inl μ hμ (P := FiberProd s.P L) (FiberProd.mk p l))) =
        φ x (FiberProd.mk p l)) :
    ContMDiff (IB.prod IC) (IB.prod IC) ∞
      (fiberwiseMap (F := SpinC) (F' := SpinC) fun x ↦ Ψ.toEquiv x) := by
  refine contMDiff_fiberwiseMap_of_comp contMDiff_id (fun b q g ↦ Ψ.map_smul b q g)
    ((s.twist L).contMDiff_fiberwiseMap_chargeConjInl.fiberwiseMap_comp
      s.contMDiff_fiberwiseMap_twistInl) ?_
  convert hφ using 2
  funext x z
  refine (congrArg (Ψ.toEquiv x) ((chargeConjInl_def _ x _).trans
    (congrArg (Extend.inl χ hχ) (s.twistInl_def L x z)))).trans ?_
  exact hΨ x z.fst z.snd

/-- **The equivalence `conj (s ⊗ L) ≃ conj s ⊗ L'` is smooth** for a principal `U(1)`-bundle `L'`
inverse to `L` through a smooth map `ψ : L → L'` inverting the action. -/
theorem contMDiff_fiberwiseMap_chargeConjTwistEquiv (s : SpinCStructure F V n)
    {ψ : ∀ x, L x → L' x} (hψ : ∀ x (l : L x) (w : Circle), ψ x (op w • l) = op w⁻¹ • ψ x l)
    (hψc : Continuous fun l : TotalSpace Circle L ↦
      (⟨l.proj, ψ l.proj l.snd⟩ : TotalSpace Circle L'))
    (hψs : ContMDiff (IB.prod (𝓡 1)) (IB.prod (𝓡 1)) ∞
      (fiberwiseMap (F := Circle) (F' := Circle) ψ)) :
    ContMDiff (IB.prod IC) (IB.prod IC) ∞
      (fiberwiseMap (F := SpinC) (F' := SpinC)
        fun x ↦ (s.chargeConjTwistEquiv ψ hψ hψc).toEquiv x) := by
  refine contMDiff_fiberwiseMap_of_chargeConj_twist
    ((s.chargeConj.contMDiff_fiberwiseMap_twistInl (L := L')).fiberwiseMap_comp
      (FiberProd.contMDiff_fiberwiseMap_mk_iff.2
        ⟨s.contMDiff_fiberwiseMap_chargeConjInl.fiberwiseMap_comp
            FiberProd.contMDiff_fiberwiseMap_fst,
          hψs.fiberwiseMap_comp FiberProd.contMDiff_fiberwiseMap_snd⟩)) fun x p l ↦ ?_
  simp only [Function.comp_apply, twistInl_def, chargeConjInl_def, FiberProd.fst_mk,
    FiberProd.snd_mk]
  exact s.chargeConjTwistEquiv_toEquiv_inl ψ hψ hψc x p l

variable (L)

/-- **The equivalence `conj (s ⊗ L) ≃ conj s ⊗ L⁻¹` is smooth.** -/
theorem contMDiff_fiberwiseMap_chargeConjTwistEquivInverse (s : SpinCStructure F V n) :
    ContMDiff (IB.prod IC) (IB.prod IC) ∞
      (fiberwiseMap (F := SpinC) (F' := SpinC)
        fun x ↦ (s.chargeConjTwistEquivInverse L).toEquiv x) := by
  refine contMDiff_fiberwiseMap_of_chargeConj_twist
    ((s.chargeConj.contMDiff_fiberwiseMap_twistInl (L := Inverse Circle L)).fiberwiseMap_comp
      (FiberProd.contMDiff_fiberwiseMap_mk_iff.2
        ⟨s.contMDiff_fiberwiseMap_chargeConjInl.fiberwiseMap_comp
            FiberProd.contMDiff_fiberwiseMap_fst,
          contMDiff_fiberwiseMap_inverseInl.fiberwiseMap_comp
            FiberProd.contMDiff_fiberwiseMap_snd⟩)) fun x p l ↦ ?_
  simp only [Function.comp_apply, twistInl_def, chargeConjInl_def, FiberProd.fst_mk,
    FiberProd.snd_mk]
  exact s.chargeConjTwistEquivInverse_toEquiv_inl L x p l

/-- **The equivalence `conj (s ⊗ L) ≃ s ⊗ ((P ×_{det⁻¹} U(1)) ⊗ L⁻¹)` is smooth.** -/
theorem contMDiff_fiberwiseMap_chargeConjTwistEquivTwist (s : SpinCStructure F V n) :
    ContMDiff (IB.prod IC) (IB.prod IC) ∞
      (fiberwiseMap (F := SpinC) (F' := SpinC)
        fun x ↦ (s.chargeConjTwistEquivTwist L).toEquiv x) := by
  refine contMDiff_fiberwiseMap_of_chargeConj_twist
    ((s.contMDiff_fiberwiseMap_twistInl
      (L := Tensor Circle s.inverseDeterminantBundle (Inverse Circle L))).fiberwiseMap_comp
      (FiberProd.contMDiff_fiberwiseMap_mk_iff.2
        ⟨FiberProd.contMDiff_fiberwiseMap_fst,
          contMDiff_fiberwiseMap_tensorMk.fiberwiseMap_comp
            (FiberProd.contMDiff_fiberwiseMap_mk_iff.2
              ⟨(Extend.contMDiff_fiberwiseMap_inl hδ contMDiff_inv_det).fiberwiseMap_comp
                  FiberProd.contMDiff_fiberwiseMap_fst,
                contMDiff_fiberwiseMap_inverseInl.fiberwiseMap_comp
                  FiberProd.contMDiff_fiberwiseMap_snd⟩)⟩)) fun x p l ↦ ?_
  simp only [Function.comp_apply, twistInl_def, Tensor.mk_def, FiberProd.fst_mk, FiberProd.snd_mk]
  exact s.chargeConjTwistEquivTwist_toEquiv_inl L x p l

end TauCeti.SpinCStructure
