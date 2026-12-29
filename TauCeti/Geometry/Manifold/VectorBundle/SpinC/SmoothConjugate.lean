/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Extension
public import TauCeti.Geometry.Manifold.VectorBundle.SpinC.Connection.Form
public import TauCeti.Geometry.Manifold.VectorBundle.SpinC.HalfSpinor
public import TauCeti.Topology.VectorBundle.SpinStructure.ChargeConjugation
import TauCeti.Geometry.Manifold.VectorBundle.OrthonormalFrame.Extension
import TauCeti.Geometry.Manifold.VectorBundle.Associated.EquivariantMap

/-!
# Smoothness of the charge conjugate of a `Spinᶜ` structure

Let `s` be a smooth `Spinᶜ(n)` structure with principal bundle `P`. Its charge conjugate
`s' = s.chargeConj` has principal bundle `P ×_χ Spinᶜ(n)`, the extension of `P` along charge
conjugation `χ`, and the canonical map `p ↦ [p, 1]` preserves the orthonormal frames. This file
shows that `s'` is again smooth: its principal bundle is a smooth bundle, and its map to the
orthonormal frame bundle is smooth when that of `s` is.

In rank four, a conjugate-linear isometry `j` of the model Clifford modules commuting with Clifford
multiplication gives charge conjugation of spinors, `[p, ψ] ↦ [[p, 1], j ψ]`. It preserves
smoothness of sections in both directions, so it is a real-linear equivalence
`Γ(W^ε(s)) ≃ Γ(W'^ε'(s'))` of spaces of smooth spinors, with `ε' = conj ε`.

## Main definitions

* `TauCeti.SpinCStructure.halfSpinorSectionChargeConjEquiv`: charge conjugation of smooth spinors.
* `TauCeti.SpinCStructure.halfSpinorSectionChargeConjLinearEquiv`: the same map, as an equivalence
  linear over the smooth real functions.

## Main results

* `TauCeti.SpinCStructure.contMDiff_fiberwiseMap_chargeConjInl`: `p ↦ [p, 1]` is smooth.
* `TauCeti.SpinCStructure.contMDiff_fiberwiseMap_ofChargeConj`: the canonical map
  `[p, h] ↦ p · χ(h)` back to the principal bundle of `s` is smooth.
* `TauCeti.SpinCStructure.contMDiffFiberBundle_chargeConj`: the principal bundle of `s'` is smooth.
* `TauCeti.SpinCStructure.contMDiff_fiberwiseMap_frameFiber_chargeConj`: the frame map of `s'` is
  smooth.
* `TauCeti.SpinCStructure.contMDiffAt_halfSpinorBundleChargeConjEquiv_iff`: a spinor field is
  smooth at a point exactly when its charge conjugate is.

## References

* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §6.8.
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
  {E : B → Type} [TopologicalSpace (TotalSpace F E)]
  [∀ b, NormedAddCommGroup (E b)] [∀ b, InnerProductSpace ℝ (E b)]
  [FiberBundle F E] [VectorBundle ℝ F E] {n : ℕ} [NeZero n]

/-- The proof that the standard form on `ℝⁿ`, `n ≥ 1`, is nonzero, on which `Spinᶜ(n)` depends. -/
local notation "hQ" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0)
local notation "SpinC" => spinCGroup (realCliffordForm n 0) hQ
local notation "IC" => ModelWithCorners.prod 𝓘(ℝ, realSpinLieModel n) (𝓡 1)

/-- Charge conjugation of `Spinᶜ(n)` as a homomorphism. -/
local notation "χ" => MonoidHom.ofClass (spinCGroup.chargeConj (realCliffordForm n 0) hQ)

/-- Charge conjugation is continuous. -/
local notation "hχ" => spinCGroup.continuous_chargeConj (realCliffordForm n 0) hQ

local notation "EuclideanOrthogonal" =>
  unitary (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))

local notation "IO" => Unitary.model (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))

/-- **The canonical map to the charge conjugate is smooth.** The fibrewise map `p ↦ [p, 1]` from
the principal bundle `P` of a smooth `Spinᶜ` structure to the principal bundle `P ×_χ Spinᶜ(n)` of
its charge conjugate is smooth. -/
theorem contMDiff_fiberwiseMap_chargeConjInl (s : SpinCStructure F E n) :
    ContMDiff (IB.prod IC) (IB.prod IC) ∞
      (fiberwiseMap (F := SpinC) (F' := SpinC) (E' := s.chargeConj.P)
        s.chargeConjInl) := by
  -- `ι_χ` is `p ↦ [p, 1]`, whose map of total spaces is smooth.
  rw [show s.chargeConjInl = fun x p ↦ Extend.inl χ hχ p from
    funext fun x ↦ funext (s.chargeConjInl_def x)]
  exact (Extend.contMDiff_inl _ (contMDiff_realChargeConj n hQ)).congr
    (congrFun (ManifoldTotalSpace.fiberwiseMap_eq _))

/-- **The canonical map from the charge conjugate is smooth.** The fibrewise map `[p, h] ↦ p · χ(h)`
from the principal bundle of the charge conjugate of a smooth `Spinᶜ` structure to that of the
structure is smooth. -/
theorem contMDiff_fiberwiseMap_ofChargeConj (s : SpinCStructure F E n) :
    ContMDiff (IB.prod IC) (IB.prod IC) ∞
      (fiberwiseMap (F := SpinC) (F' := SpinC) (E := s.chargeConj.P) s.ofChargeConj) := by
  refine Extend.contMDiff_fiberwiseMap_of_apply_mk (IG := IC) (hρ := hχ)
    (contMDiff_realChargeConj n hQ) (φ := fun _ p ↦ p) ?_ fun x p h ↦ s.ofChargeConj_mk x p h
  exact contMDiff_id.congr (congrFun ManifoldTotalSpace.fiberwiseMap_id)

/-- **The charge conjugate of a smooth `Spinᶜ` structure is smooth**: its principal bundle is the
extension of a smooth principal bundle along the smooth automorphism `χ`. -/
instance contMDiffFiberBundle_chargeConj (s : SpinCStructure F E n)
    [ContMDiffFiberBundle ∞ SpinC s.P IB IC] :
    ContMDiffFiberBundle ∞ SpinC s.chargeConj.P IB IC :=
  Extend.contMDiffFiberBundle IC (contMDiff_realChargeConj n hQ)

variable [FiniteDimensional ℝ F] [ContinuousFiberNorm F E]
  [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Module.finrank ℝ F)]

/-- **The frame map of the charge conjugate is smooth** when that of `s` is: the case of
charge conjugation of `TauCeti.OrthonormalFrameLift.contMDiff_fiberwiseMap_frameFiber_extend`. -/
theorem contMDiff_fiberwiseMap_frameFiber_chargeConj (s : SpinCStructure F E n)
    (hs : ContMDiff (IB.prod IC) (IB.prod IO) ∞
      (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal) s.frameFiber)) :
    ContMDiff (IB.prod IC) (IB.prod IO) ∞
      (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal) s.chargeConj.frameFiber) :=
  OrthonormalFrameLift.contMDiff_fiberwiseMap_frameFiber_extend s hχ
    (spinCGroup.subtype_comp_toSpecialOrthogonal_comp_chargeConj (realCliffordForm n 0) hQ)
    spinCGroup.norm_toLp_toSpecialOrthogonal_apply spinCGroup.continuous_toSpecialOrthogonal_apply
    (contMDiff_realChargeConj n hQ)
    (contMDiff_realCliffordSpecialOrthogonalToOrthogonal_comp_realToSpecialOrthogonalRange n hQ)
    (fun g _ ↦ coe_realCliffordSpecialOrthogonalToOrthogonal_realToSpecialOrthogonalRange_apply
      n hQ g _) hs

end TauCeti.SpinCStructure

/-! ### Charge conjugation of smooth spinors -/

namespace TauCeti.SpinCStructure

/-- The proof that the standard form on `ℝ⁴` is nonzero, on which `Spinᶜ(4)` depends. -/
local notation "hpos" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm 4 0)
local notation "SpinC" => spinCGroup (realCliffordForm 4 0) hpos
local notation "IC" => ModelWithCorners.prod 𝓘(ℝ, realSpinLieModel 4) (𝓡 1)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Fact (Module.finrank ℝ V = 4)] {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)}
  {hQ : ∀ v, Q v = -‖v‖ ^ 2} {b : OrthonormalBasis (Fin 4) ℝ V}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)}
  {W' : Type*} [NormedAddCommGroup W'] [InnerProductSpace ℂ W'] [FiniteDimensional ℂ W']
  {ρ' : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W'}
  {hρ' : ∀ v, LinearMap.adjoint (ρ' (ι Q v)) = -ρ' (ι Q v)}
  {j : W ≃ₗᵢ⋆[ℂ] W'} {hj : ∀ v w, j (ρ (ι Q v) w) = ρ' (ι Q v) (j w)} {ε ε' : ℂ}

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type} [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [FiberBundle F E] [VectorBundle ℝ F E]
  (s : SpinCStructure F E 4)

/-- **A spinor field is smooth exactly when its charge conjugate is.** -/
theorem contMDiffAt_halfSpinorBundleChargeConjEquiv_iff (hε : starRingEnd ℂ ε = ε')
    {ψ : ∀ x, s.halfSpinorBundle o hQ b ρ hρ ε x} {x : B} :
    ContMDiffAt IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ' hρ' ε')) ∞
        (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ' hρ' ε') y
          (s.halfSpinorBundleChargeConjEquiv o hQ b hρ hρ' j hj hε y (ψ y))) x ↔
      ContMDiffAt IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ ε)) ∞
        (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ ε) y (ψ y)) x := by
  -- `j`, as a real-linear equivalence of the model half-spinors.
  let L : o.HalfSpinModel hQ b ρ hρ ε ≃L[ℝ] o.HalfSpinModel hQ b ρ' hρ' ε' :=
    LinearEquiv.toContinuousLinearEquiv ((Orientation.HalfSpinModel.conjEquiv hρ hρ' j hj hε)
      |>.toLinearEquiv.restrictScalarsₛₗ ℝ)
  refine AssociatedBundle.contMDiffAt_comp_iff_of_apply_mk_eq_mk
    (Ψ := fun y ↦ s.halfSpinorBundleChargeConjEquiv o hQ b hρ hρ' j hj hε y)
    s.contMDiff_fiberwiseMap_chargeConjInl L fun y p φ ↦ ?_
  refine (s.halfSpinorBundleChargeConjEquiv_mk o hQ b hρ hρ' j hj hε p φ).trans ?_
  simp [L]

variable (IB) in
/-- **Charge conjugation of smooth spinors** `Γ(W^ε(s)) ≃ Γ(W'^ε'(s'))`, `ψ ↦ j ψ`. -/
def halfSpinorSectionChargeConjEquiv (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
    (hρ' : ∀ v, LinearMap.adjoint (ρ' (ι Q v)) = -ρ' (ι Q v)) (j : W ≃ₗᵢ⋆[ℂ] W')
    (hj : ∀ v w, j (ρ (ι Q v) w) = ρ' (ι Q v) (j w)) (hε : starRingEnd ℂ ε = ε') :
    Cₛ^∞⟮IB; o.HalfSpinModel hQ b ρ hρ ε, s.halfSpinorBundle o hQ b ρ hρ ε⟯ ≃ₗ[ℝ]
      Cₛ^∞⟮IB; o.HalfSpinModel hQ b ρ' hρ' ε', s.chargeConj.halfSpinorBundle o hQ b ρ' hρ' ε'⟯ where
  toFun ψ := ⟨fun x ↦ s.halfSpinorBundleChargeConjEquiv o hQ b hρ hρ' j hj hε x (ψ x),
    fun _ ↦ (s.contMDiffAt_halfSpinorBundleChargeConjEquiv_iff hε).2 (ψ.contMDiff _)⟩
  invFun φ := ⟨fun x ↦ (s.halfSpinorBundleChargeConjEquiv o hQ b hρ hρ' j hj hε x).symm (φ x),
    fun _ ↦ (s.contMDiffAt_halfSpinorBundleChargeConjEquiv_iff (hρ' := hρ') (hj := hj) hε).1 <| by
      simpa only [LinearIsometryEquiv.apply_symm_apply] using φ.contMDiff _⟩
  map_add' ψ φ := ContMDiffSection.ext fun x ↦
    (s.halfSpinorBundleChargeConjEquiv o hQ b hρ hρ' j hj hε x).map_add (ψ x) (φ x)
  map_smul' c ψ := ContMDiffSection.ext fun x ↦
    map_real_smul (s.halfSpinorBundleChargeConjEquiv o hQ b hρ hρ' j hj hε x)
      (s.halfSpinorBundleChargeConjEquiv o hQ b hρ hρ' j hj hε x).continuous c (ψ x)
  left_inv ψ := ContMDiffSection.ext fun x ↦
    (s.halfSpinorBundleChargeConjEquiv o hQ b hρ hρ' j hj hε x).symm_apply_apply (ψ x)
  right_inv φ := ContMDiffSection.ext fun x ↦
    (s.halfSpinorBundleChargeConjEquiv o hQ b hρ hρ' j hj hε x).apply_symm_apply (φ x)

/-- Charge conjugation of smooth spinors is taken pointwise. -/
@[simp]
theorem halfSpinorSectionChargeConjEquiv_apply (hε : starRingEnd ℂ ε = ε')
    (ψ : Cₛ^∞⟮IB; o.HalfSpinModel hQ b ρ hρ ε, s.halfSpinorBundle o hQ b ρ hρ ε⟯) (x : B) :
    s.halfSpinorSectionChargeConjEquiv IB hρ hρ' j hj hε ψ x =
      s.halfSpinorBundleChargeConjEquiv o hQ b hρ hρ' j hj hε x (ψ x) :=
  (rfl)

/-- The inverse of charge conjugation of smooth spinors is taken pointwise. -/
@[simp]
theorem halfSpinorSectionChargeConjEquiv_symm_apply (hε : starRingEnd ℂ ε = ε')
    (φ : Cₛ^∞⟮IB; o.HalfSpinModel hQ b ρ' hρ' ε',
      s.chargeConj.halfSpinorBundle o hQ b ρ' hρ' ε'⟯) (x : B) :
    (s.halfSpinorSectionChargeConjEquiv IB hρ hρ' j hj hε).symm φ x =
      (s.halfSpinorBundleChargeConjEquiv o hQ b hρ hρ' j hj hε x).symm (φ x) :=
  (rfl)

/-- Charge conjugation of smooth spinors is linear over the smooth real functions. -/
@[simp]
theorem halfSpinorSectionChargeConjEquiv_smul_function (hε : starRingEnd ℂ ε = ε')
    (f : C^∞⟮IB, B; ℝ⟯)
    (ψ : Cₛ^∞⟮IB; o.HalfSpinModel hQ b ρ hρ ε, s.halfSpinorBundle o hQ b ρ hρ ε⟯) :
    s.halfSpinorSectionChargeConjEquiv IB hρ hρ' j hj hε (f • ψ) =
      f • s.halfSpinorSectionChargeConjEquiv IB hρ hρ' j hj hε ψ := by
  ext x : 1
  rw [halfSpinorSectionChargeConjEquiv_apply, ContMDiffSection.smul_apply,
    ContMDiffSection.smul_apply, halfSpinorSectionChargeConjEquiv_apply]
  exact map_real_smul _ (s.halfSpinorBundleChargeConjEquiv o hQ b hρ hρ' j hj hε x).continuous _ _

variable (IB) in
/-- **Charge conjugation of smooth spinors, linear over the smooth functions**: the equivalence
`TauCeti.SpinCStructure.halfSpinorSectionChargeConjEquiv` as an isomorphism of modules over the
smooth real functions. -/
def halfSpinorSectionChargeConjLinearEquiv
    (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
    (hρ' : ∀ v, LinearMap.adjoint (ρ' (ι Q v)) = -ρ' (ι Q v)) (j : W ≃ₗᵢ⋆[ℂ] W')
    (hj : ∀ v w, j (ρ (ι Q v) w) = ρ' (ι Q v) (j w)) (hε : starRingEnd ℂ ε = ε') :
    Cₛ^∞⟮IB; o.HalfSpinModel hQ b ρ hρ ε, s.halfSpinorBundle o hQ b ρ hρ ε⟯ ≃ₗ[C^∞⟮IB, B; ℝ⟯]
      Cₛ^∞⟮IB; o.HalfSpinModel hQ b ρ' hρ' ε', s.chargeConj.halfSpinorBundle o hQ b ρ' hρ' ε'⟯ :=
  (s.halfSpinorSectionChargeConjEquiv IB hρ hρ' j hj hε).toAddEquiv.toLinearEquiv
    (s.halfSpinorSectionChargeConjEquiv_smul_function hε)

/-- The equivalence linear over the smooth functions is charge conjugation of smooth spinors. -/
@[simp]
theorem halfSpinorSectionChargeConjLinearEquiv_apply (hε : starRingEnd ℂ ε = ε')
    (ψ : Cₛ^∞⟮IB; o.HalfSpinModel hQ b ρ hρ ε, s.halfSpinorBundle o hQ b ρ hρ ε⟯) :
    s.halfSpinorSectionChargeConjLinearEquiv IB hρ hρ' j hj hε ψ =
      s.halfSpinorSectionChargeConjEquiv IB hρ hρ' j hj hε ψ :=
  (rfl)

/-- The inverse of the equivalence linear over the smooth functions is the inverse of charge
conjugation of smooth spinors. -/
@[simp]
theorem halfSpinorSectionChargeConjLinearEquiv_symm_apply (hε : starRingEnd ℂ ε = ε')
    (φ : Cₛ^∞⟮IB; o.HalfSpinModel hQ b ρ' hρ' ε',
      s.chargeConj.halfSpinorBundle o hQ b ρ' hρ' ε'⟯) :
    (s.halfSpinorSectionChargeConjLinearEquiv IB hρ hρ' j hj hε).symm φ =
      (s.halfSpinorSectionChargeConjEquiv IB hρ hρ' j hj hε).symm φ :=
  (rfl)

end TauCeti.SpinCStructure
