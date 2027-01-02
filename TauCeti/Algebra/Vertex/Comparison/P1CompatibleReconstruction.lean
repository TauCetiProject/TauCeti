/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under the Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo Rastelli, Fedor K. Popov, Jin-Cheng Guu, The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Vertex.Comparison.P1LogarithmicReconstruction.NativeEquivalence
public import TauCeti.Algebra.Vertex.Comparison.P1LogarithmicReconstruction.RestrictedBidual

/-!
# P(1) compatible logarithmic reconstruction

This file completes the natural linear correspondence between full P(1)-compatible maps out of
the actual restricted dual of the output module and polynomial-valued logarithmic intertwining
fields. The forward direction selects the source weight `a + b - n - 1`, applies the three-term
nilpotent weight defect, and reconstructs log degree `k` with the divided power `D^k / k!`.
Integer-translate lower truncation gives both Laurent truncation and finite log support without a
global real lower bound or a semisimplicity assumption. The reverse direction pairs every genuine
field coefficient with the restricted dual, recovers all opposite modes, and uses weightwise
finite-dimensional biduality for both inverse laws. The final equivalences are natural in the two
inputs and in the output through its restricted transpose.

The mathematical sources are Huang--Lepowsky--Zhang I, Definition 2.32 and Theorem 2.34 on printed
pages 65--67; HLZ II, Definition 3.10, Proposition 3.20, Lemma 3.21 and equation (3.41) on printed
pages 7--16; HLZ III, Definition 4.2 and Proposition 4.8 on printed pages 3--9; and HLZ IV,
Proposition 5.24 and Remark 5.26 on printed pages 31--34. The construction adapts the Apache-2.0
Lean_VOA implementation by Leonardo Rastelli and Fedor K. Popov, pinned at commit
`72b113f91d3cf4a9e9ea24ea5ab9a711db2a36a1`.

The principal entry points are `compatibleHomNativeFieldEquiv`,
`compatibleHomNativeFieldOfOriginalEquiv`, `logBlockNativeFieldEquiv`,
`nativeFieldCompletedPointEquiv`, `nativeReconstructedFieldLinear`, and
`nativePairedField_transport`.
-/

/- Native logarithmic field naturality and the two P(1) correspondence entry points. -/

public section

noncomputable section

open scoped DirectSum
open TauCeti.VertexOperator.LogCoefficientBridge
open TauCeti.VertexOperator.P1
open TauCeti.FormalVertexAxioms.WeakModule

namespace TauCeti.VertexOperator.WeightCompletion

variable {V M N P M' N' P' : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  [AddCommGroup P] [Module ℂ P] [AddCommGroup M'] [Module ℂ M']
  [AddCommGroup N'] [Module ℂ N'] [AddCommGroup P'] [Module ℂ P']
  {A : TauCeti.VertexOperatorAlgebraAxioms ℂ V}
  {B : A.WeakModule M} {C : A.WeakModule N} {D : A.WeakModule P}
  {B' : A.WeakModule M'} {C' : A.WeakModule N'} {E : A.WeakModule P'} [DecidableEq ℂ]
  (hB : DirectSum.IsInternal (Weight B)) (hC : DirectSum.IsInternal (Weight C))
  (hB' : DirectSum.IsInternal (Weight B')) (hC' : DirectSum.IsInternal (Weight C'))

/-- Reconstruction is linear on genuine polynomial-valued fields. -/
def nativeReconstructedFieldLinear : Blocks B C D →ₗ[ℂ] Fields M N P where
  toFun := nativeReconstructedField hB hC
  map_add' F G := by
    refine Submodule.hom_ext_of_iSup_eq_top hB.submodule_iSup_eq_top fun a x hx ↦ ?_
    refine Submodule.hom_ext_of_iSup_eq_top hC.submodule_iSup_eq_top fun b y hy ↦ ?_
    funext r
    apply Finsupp.ext
    intro k
    let X : Weight B a := ⟨x, hx⟩
    let Y : Weight C b := ⟨y, hy⟩
    change nativeReconstructedField hB hC (F + G) (X : M) (Y : N) r k =
      (nativeReconstructedField hB hC F + nativeReconstructedField hB hC G) (X : M) (Y : N) r k
    simp only [LinearMap.add_apply, Pi.add_apply, add_apply,
      nativeReconstructedField_apply, nativeReconstructedCoefficient_weight, Submodule.coe_add]
  map_smul' s F := by
    refine Submodule.hom_ext_of_iSup_eq_top hB.submodule_iSup_eq_top fun a x hx ↦ ?_
    refine Submodule.hom_ext_of_iSup_eq_top hC.submodule_iSup_eq_top fun b y hy ↦ ?_
    funext r
    apply Finsupp.ext
    intro k
    let X : Weight B a := ⟨x, hx⟩
    let Y : Weight C b := ⟨y, hy⟩
    change nativeReconstructedField hB hC (s • F) (X : M) (Y : N) r k =
      (s • nativeReconstructedField hB hC F) (X : M) (Y : N) r k
    simp only [LinearMap.smul_apply, Pi.smul_apply, smul_apply,
      nativeReconstructedField_apply, nativeReconstructedCoefficient_weight, Submodule.coe_smul]

/-- Evaluation of the linear reconstruction gives the same native field. -/
theorem nativeReconstructedFieldLinear_apply (F : Blocks B C D) :
    nativeReconstructedFieldLinear hB hC F = nativeReconstructedField hB hC F := by
  unfold nativeReconstructedFieldLinear
  rfl

/-- Weightwise naturality implies naturality at every mode on the two original modules. -/
theorem nativeReconstructedField_natural (F : Blocks B C D) (G : Blocks B' C' E)
    (f : B'.Hom B) (g : C'.Hom C) (h : D.Hom E)
    (hn : ∀ a b c k (x : Weight B' a) (y : Weight C' b),
      G a b c k x y = weightMap h c (F a b c k (weightMap f a x) (weightMap g b y)))
    (r : ℂ) (k : ℕ) (x : M') (y : N') :
    nativeReconstructedField hB' hC' G x y r k =
      h (nativeReconstructedField hB hC F (f x) (g y) r k) := by
  simp only [nativeReconstructedField_apply]
  let L := nativeReconstructedCoefficient hB' hC' G r k
  let R := ((nativeReconstructedCoefficient hB hC F r k).compl₁₂
    f.toLinearMap g.toLinearMap).compr₂ h.toLinearMap
  have he : L = R := by
    refine Submodule.hom_ext_of_iSup_eq_top hB'.submodule_iSup_eq_top fun a x hx ↦ ?_
    refine Submodule.hom_ext_of_iSup_eq_top hC'.submodule_iSup_eq_top fun b y hy ↦ ?_
    let X : Weight B' a := ⟨x, hx⟩
    let Y : Weight C' b := ⟨y, hy⟩
    change nativeReconstructedCoefficient hB' hC' G r k (X : M') (Y : N') =
      h (nativeReconstructedCoefficient hB hC F r k (f X) (g Y))
    rw [← weightMap_coe f a X, ← weightMap_coe g b Y, nativeReconstructedCoefficient_weight,
      nativeReconstructedCoefficient_weight, hn, weightMap_coe]
  exact LinearMap.congr_fun (LinearMap.congr_fun he x) y

variable [∀ a, FiniteDimensional ℂ (Weight B a)] [∀ b, FiniteDimensional ℂ (Weight C b)]
  [∀ c, FiniteDimensional ℂ (Weight D c)] [∀ a, FiniteDimensional ℂ (Weight B' a)]
  [∀ b, FiniteDimensional ℂ (Weight C' b)] [∀ c, FiniteDimensional ℂ (Weight E c)]

/-- Transport on the paired map commutes with evaluating the actual logarithmic field. -/
theorem nativePairedField_transport (f : B'.Hom B) (g : C'.Hom C) (h : D.Hom E)
    (J : PairedMap (M := M) (N := N) D) (r : ℂ) (k : ℕ) (x : M') (y : N') :
    nativeReconstructedField hB' hC' (pairedLogBlocks (pairedMapTransport f g h J)) x y r k =
      h (nativeReconstructedField hB hC (pairedLogBlocks J) (f x) (g y) r k) :=
  nativeReconstructedField_natural hB hC hB' hC' _ _ f g h
    (pairedLogBlocks_transport hB hC hB' hC' f g h J) r k x y

/-- The native compatible Hom corresponds to genuine logarithmic fields on the original target. -/
def compatibleHomNativeFieldEquiv (D' : A.WeakModule (RestrictedDual D))
    (hop : HasOppositeTransposeModes D D') (hD : WeightCosetsLowerTruncated D) :
    D'.Hom (compatibleCarrierWeakModule B C) ≃ {Y : Fields M N P // FieldLaws B C D Y} :=
  (compatibleHomLogBlocksEquiv hB hC D' hop hD).trans (logBlockNativeFieldEquiv hB hC hD)

/-- With the compatible Hom on the original source, the logarithmic field takes values in its
actual contragredient. -/
def compatibleHomNativeFieldOfOriginalEquiv (D' : A.WeakModule (RestrictedDual D))
    (D'' : A.WeakModule (RestrictedDual D')) (hop : HasOppositeTransposeModes D D')
    (hop' : HasOppositeTransposeModes D' D'') (hD : DirectSum.IsInternal (Weight D))
    (hD' : DirectSum.IsInternal (Weight D'))
    (piece : ∀ c, Weight D' c ≃ₗ[ℂ] Module.Dual ℂ (Weight D c))
    (hpiece : ∀ (c : ℂ) (g : Weight D' c), (g : RestrictedDual D) =
      DirectSum.lof ℂ ℂ (fun w ↦ Module.Dual ℂ (Weight D w)) c (piece c g))
    [∀ c, FiniteDimensional ℂ (Weight D' c)] (hcoset : WeightCosetsLowerTruncated D') :
    D.Hom (compatibleCarrierWeakModule B C) ≃
      {Y : Fields M N (RestrictedDual D) // FieldLaws B C D' Y} :=
  (compatibleHomLogBlocksOfOriginalEquiv hB hC D' D'' hop hop' hD hD' piece hpiece hcoset).trans
    (logBlockNativeFieldEquiv hB hC hcoset)

end TauCeti.VertexOperator.WeightCompletion
