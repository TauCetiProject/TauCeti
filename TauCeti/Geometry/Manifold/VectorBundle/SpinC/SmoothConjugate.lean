/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.SpinC.Connection.ChargeConjugation
public import TauCeti.Geometry.Manifold.VectorBundle.SpinC.HalfSpinor
import TauCeti.Geometry.Manifold.FiberBundle.Principal.SmoothOfComp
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

## Main results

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

local notation "EuclideanOrthogonal" =>
  unitary (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))

local notation "IO" => Unitary.model (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))

/-- **The charge conjugate of a smooth `Spinᶜ` structure is smooth**: its principal bundle is the
extension of a smooth principal bundle along the smooth automorphism `χ`. -/
instance contMDiffFiberBundle_chargeConj (s : SpinCStructure F E n)
    [ContMDiffFiberBundle ∞ SpinC s.P IB IC] :
    ContMDiffFiberBundle ∞ SpinC s.chargeConj.P IB IC :=
  Extend.contMDiffFiberBundle IC (contMDiff_realChargeConj n hQ)

/-- The frame of `[p, 1]` in the charge conjugate is the frame of `p`, as points of the orthonormal
frame bundle. -/
@[simp]
theorem frameFiber_chargeConjInl (s : SpinCStructure F E n) {x : B} (p : s.P x) :
    s.chargeConj.frameFiber x (s.chargeConjInl x p) = s.frameFiber x p :=
  OrthonormalFrameBundle.Fiber.ext ((s.chargeConj.frame_frameFiber _).trans
    ((s.frameAt_chargeConjInl p).trans (s.frame_frameFiber p).symm))

variable [FiniteDimensional ℝ F] [ContinuousFiberNorm F E]
  [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Module.finrank ℝ F)]

/-- **The frame map of the charge conjugate is smooth** when that of `s` is. -/
theorem contMDiff_fiberwiseMap_frameFiber_chargeConj (s : SpinCStructure F E n)
    (hs : ContMDiff (IB.prod IC) (IB.prod IO) ∞
      (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal) s.frameFiber)) :
    ContMDiff (IB.prod IC) (IB.prod IO) ∞
      (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal) s.chargeConj.frameFiber) := by
  have (x : B) := nonempty_fiber_of_nonempty SpinC s.P x
  refine contMDiff_fiberwiseMap_of_comp
    (contMDiff_realCliffordSpecialOrthogonalToOrthogonal_comp_realToSpecialOrthogonalRange n hQ)
    s.chargeConj.frameFiber_op_smul s.contMDiff_fiberwiseMap_chargeConjInl ?_
  rwa [show (fun b ↦ s.chargeConj.frameFiber b ∘ s.chargeConjInl b) = s.frameFiber from
    funext fun b ↦ funext fun p ↦ s.frameFiber_chargeConjInl p]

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

end TauCeti.SpinCStructure
