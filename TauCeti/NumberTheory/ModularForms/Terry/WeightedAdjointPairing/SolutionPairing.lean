/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.Complex.System
public import TauCeti.NumberTheory.ModularForms.Terry.WeightedAdjointPairing.Companion
public import TauCeti.NumberTheory.ModularForms.Terry.WeightedAdjointPairing.Continuation

/-!
# Perfect scalar-solution pairings and continuation

This file upgrades native existence and uniqueness to the perfect concomitant pairing and derives
the contragredient continuation law for actual scalar solution bases.
-/

public section

open Complex UpperHalfPlane Derivative Module
open scoped Manifold Matrix MatrixGroups ModularForm Topology

namespace TauCeti

noncomputable section

local notation "𝒟" => ModularForm.serreJet

/-! ### Natural-coordinate concomitant forms -/

/-- The natural-coordinate initial-jet form of a monic operator is nondegenerate. -/
theorem _root_.ModularForm.ChangingSerreOperator.concomitantJetPairingBilinForm_nondegenerate
    {s : ℕ} (L : Fin (s + 1) → ℍ → ℂ) (hLmonic : L ⟨s, Nat.lt_add_one s⟩ = 1)
    (k : ℂ) (x : ℍ) : (ModularForm.ChangingSerreOperator.concomitantJetPairingBilinForm
      L k x).Nondegenerate := by
  let u := Pi.basisFun ℂ (Fin s)
  let v := u.reindex Fin.revPerm
  apply (LinearMap.nondegenerate_toMatrix₂_iff u v).mp
  have hmat : LinearMap.toMatrix₂ u v
      (ModularForm.ChangingSerreOperator.concomitantJetPairingBilinForm L k x) =
      ModularForm.ChangingSerreOperator.concomitantJetMatrix L k x := by
    ext i j
    simp [u, v, LinearMap.toMatrix₂_apply, Basis.reindex_apply,
      ModularForm.ChangingSerreOperator.concomitantJetMatrix]
  rw [hmat]
  exact Matrix.nondegenerate_iff_det_ne_zero.mpr
    (ModularForm.ChangingSerreOperator.concomitantJetMatrix_det_ne_zero L hLmonic k x)

/-! ### Perfect pairing of the complete actual local scalar solution spaces -/

/-- The actual local weighted-adjoint pairing, defined by the analytic concomitant's exact
initial-jet form on the two complete native scalar solution spaces. -/
def weightedAdjointLocalScalarSolutionPairing {s : ℕ}
    (L : Fin (s + 1) → ℍ → ℂ) (hLmonic : L ⟨s, Nat.lt_add_one s⟩ = 1) (k : ℂ) (x : ℍ)
    (y : ModularForm.ChangingSerreOperator.localScalarSolutions L hLmonic k x)
    (z : ModularForm.ChangingSerreOperator.localScalarSolutions
      (ModularForm.ChangingSerreOperator.normalizedWeightedAdjointCoefficient L)
      (ModularForm.ChangingSerreOperator.normalizedWeightedAdjointCoefficient_top L hLmonic)
      (ModularForm.weightedAdjointWeight s k) x) : ℂ :=
  ModularForm.ChangingSerreOperator.concomitantJetPairingBilinForm L k x
    (ModularForm.ChangingSerreOperator.localScalarInitialJet L hLmonic k x y)
    (ModularForm.ChangingSerreOperator.localScalarInitialJet
      (ModularForm.ChangingSerreOperator.normalizedWeightedAdjointCoefficient L)
      (ModularForm.ChangingSerreOperator.normalizedWeightedAdjointCoefficient_top L hLmonic)
      (ModularForm.weightedAdjointWeight s k) x z)

/-- The actual concomitant gives a perfect pairing of the full original and weighted-adjoint
local scalar solution spaces.  Surjectivity and injectivity are consequences of native analytic
ODE existence and uniqueness, not hypotheses. -/
theorem weightedAdjointLocalScalarSolutionPairing_perfect {s : ℕ}
    (L : Fin (s + 1) → ℍ → ℂ) (hLmonic : L ⟨s, Nat.lt_add_one s⟩ = 1)
    (hL : ∀ l, MDiff (L l)) (k : ℂ) (x : ℍ) :
    (∀ y, (∀ z, weightedAdjointLocalScalarSolutionPairing L hLmonic k x y z = 0) → y = 0) ∧
      ∀ z, (∀ y, weightedAdjointLocalScalarSolutionPairing L hLmonic k x y z = 0) → z = 0 := by
  have hAdj : ∀ l, MDiff
      (ModularForm.ChangingSerreOperator.normalizedWeightedAdjointCoefficient L l) :=
    fun l ↦ ModularForm.ChangingSerreOperator.normalizedWeightedAdjointCoefficient_mdifferentiable
      L hL l
  let e := ModularForm.ChangingSerreOperator.localScalarInitialJetEquiv L hLmonic hL k x
  let eAdj := ModularForm.ChangingSerreOperator.localScalarInitialJetEquiv
    (ModularForm.ChangingSerreOperator.normalizedWeightedAdjointCoefficient L)
    (ModularForm.ChangingSerreOperator.normalizedWeightedAdjointCoefficient_top L hLmonic)
    hAdj (ModularForm.weightedAdjointWeight s k) x
  exact LinearMap.Nondegenerate.congr e.symm eAdj.symm
    (ModularForm.ChangingSerreOperator.concomitantJetPairingBilinForm_nondegenerate
      L hLmonic k x)

/-- For arbitrary representatives holomorphic near the base point and satisfying the two
equations there, the complete local scalar pairing equals the analytic concomitant. -/
theorem weightedAdjointLocalScalarSolutionPairing_of_actual {s : ℕ}
    (L : Fin (s + 1) → ℍ → ℂ) (hLmonic : L ⟨s, Nat.lt_add_one s⟩ = 1)
    (hL : ∀ l, MDiff (L l)) (k : ℂ) (x : ℍ) (y z : ℍ → ℂ)
    (hy : AnalyticAt ℂ (y ∘ ofComplex) (x : ℂ))
    (hz : AnalyticAt ℂ (z ∘ ofComplex) (x : ℂ))
    (hySol : ((∑ l : Fin (s + 1), L l * 𝒟 k l y) ∘ ofComplex) =ᶠ[𝓝 (x : ℂ)] 0)
    (hzSol : (ModularForm.ChangingSerreOperator.weightedAdjoint L k z ∘ ofComplex)
      =ᶠ[𝓝 (x : ℂ)] 0) :
    weightedAdjointLocalScalarSolutionPairing L hLmonic k x
      ⟨ModularForm.changingSerreJetState s k y,
        ModularForm.ChangingSerreOperator.changingSerreJetState_mem_localScalarSolutions
          hLmonic x hy hySol⟩
      ⟨ModularForm.changingSerreJetState s (ModularForm.weightedAdjointWeight s k) z,
        ModularForm.ChangingSerreOperator.weightedAdjointJetState_mem_localScalarSolutions
          hLmonic hL x hz hzSol⟩ =
      ModularForm.ChangingSerreOperator.concomitant L k y z x := by
  rw [ModularForm.ChangingSerreOperator.concomitant_apply_eq_jetPairing_local L k hL x hz]
  change ModularForm.ChangingSerreOperator.concomitantJetPairingBilinForm L k x
    (ModularForm.changingSerreJetState s k y (x : ℂ))
    (ModularForm.changingSerreJetState s
      (ModularForm.weightedAdjointWeight s k) z (x : ℂ)) = _
  apply congrArg₂ (fun u v ↦
    ModularForm.ChangingSerreOperator.concomitantJetPairingBilinForm L k x u v)
  · funext i
    change 𝒟 k i y (ofComplex (x : ℂ)) = 𝒟 k i y x
    rw [ofComplex_apply]
  · funext i
    change 𝒟 (ModularForm.weightedAdjointWeight s k) i z (ofComplex (x : ℂ)) =
      𝒟 (ModularForm.weightedAdjointWeight s k) i z x
    rw [ofComplex_apply]

/-- The signed antidiagonal form on two order-`s` initial-jet spaces. -/
def alternatingAntidiagonalPairing (s : ℕ) : LinearMap.BilinForm ℂ (Fin s → ℂ) :=
  ∑ i : Fin s, (-1 : ℂ) ^ (i : ℕ) •
    LinearMap.BilinForm.linMulLin (LinearMap.proj i) (LinearMap.proj i.rev)

@[simp]
theorem alternatingAntidiagonalPairing_apply (s : ℕ) (u v : Fin s → ℂ) :
    alternatingAntidiagonalPairing s u v =
      ∑ i : Fin s, (-1 : ℂ) ^ (i : ℕ) * u i * v i.rev := by
  simp only [alternatingAntidiagonalPairing, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.BilinForm.linMulLin_apply, LinearMap.proj_apply, smul_eq_mul, mul_assoc]

/-- The signed antidiagonal jet form separates both coordinate spaces. -/
theorem alternatingAntidiagonalPairing_nondegenerate (s : ℕ) :
    (alternatingAntidiagonalPairing s).Nondegenerate := by
  constructor
  · intro u hu
    funext i
    have hi : (-1 : ℂ) ^ (i : ℕ) * u i = 0 := by
      simpa [Pi.single_apply, eq_comm] using hu (Pi.single i.rev 1)
    exact (mul_eq_zero.mp hi).resolve_left (pow_ne_zero _ (by norm_num))
  · intro v hv
    funext i
    have hi : (-1 : ℂ) ^ (i.rev : ℕ) * v i = 0 := by
      simpa [Pi.single_apply, eq_comm] using hv (Pi.single i.rev 1)
    exact (mul_eq_zero.mp hi).resolve_left (pow_ne_zero _ (by norm_num))

/-- The signed antidiagonal pairing on two formal homogeneous-system coefficient spaces. -/
def homogeneousLinearSystemTaylorSolutionPairing (s : ℕ)
    (As Bs : ℕ → (Fin s → ℂ) →L[ℂ] (Fin s → ℂ))
    (y : homogeneousLinearSystemTaylorSolutions As)
    (z : homogeneousLinearSystemTaylorSolutions Bs) : ℂ :=
  alternatingAntidiagonalPairing s
    (homogeneousLinearSystemTaylorEvaluation As y)
    (homogeneousLinearSystemTaylorEvaluation Bs z)

/-- The formal coefficient-space pairing is perfect on both sides. -/
theorem homogeneousLinearSystemTaylorSolutionPairing_perfect (s : ℕ)
    (As Bs : ℕ → (Fin s → ℂ) →L[ℂ] (Fin s → ℂ)) :
    (∀ y, (∀ z, homogeneousLinearSystemTaylorSolutionPairing s As Bs y z = 0) → y = 0) ∧
      ∀ z, (∀ y, homogeneousLinearSystemTaylorSolutionPairing s As Bs y z = 0) → z = 0 := by
  exact LinearMap.Nondegenerate.congr
    (homogeneousLinearSystemTaylorSolutionEquiv As).symm
    (homogeneousLinearSystemTaylorSolutionEquiv Bs).symm
    (alternatingAntidiagonalPairing_nondegenerate s)

/-- The exact concomitant pairing pulled back to two formal coefficient spaces by their
initial-value equivalences. -/
def weightedAdjointTaylorSolutionPairing {s : ℕ}
    (L : (Fin (s + 1) → ℍ → ℂ)) (k : ℂ) (x : ℍ)
    (As Bs : ℕ → (Fin s → ℂ) →L[ℂ] (Fin s → ℂ))
    (y : homogeneousLinearSystemTaylorSolutions As)
    (z : homogeneousLinearSystemTaylorSolutions Bs) : ℂ :=
  ModularForm.ChangingSerreOperator.concomitantJetPairingBilinForm L k x
    (homogeneousLinearSystemTaylorEvaluation As y)
    (homogeneousLinearSystemTaylorEvaluation Bs z)

/-- Initial-coefficient uniqueness upgrades the exact concomitant jet form to a perfect pairing of
the two `s`-dimensional formal coefficient spaces. -/
theorem weightedAdjointTaylorSolutionPairing_perfect {s : ℕ}
    (L : (Fin (s + 1) → ℍ → ℂ)) (hLmonic : L ⟨s, Nat.lt_add_one s⟩ = 1)
    (k : ℂ) (x : ℍ) (As Bs : ℕ → (Fin s → ℂ) →L[ℂ] (Fin s → ℂ)) :
    (∀ y, (∀ z, weightedAdjointTaylorSolutionPairing L k x As Bs y z = 0) → y = 0) ∧
      ∀ z, (∀ y, weightedAdjointTaylorSolutionPairing L k x As Bs y z = 0) → z = 0 := by
  exact LinearMap.Nondegenerate.congr
    (homogeneousLinearSystemTaylorSolutionEquiv As).symm
    (homogeneousLinearSystemTaylorSolutionEquiv Bs).symm
    (ModularForm.ChangingSerreOperator.concomitantJetPairingBilinForm_nondegenerate
      L hLmonic k x)

/-- The pairing matrix of the two canonical formal coefficient bases.  The adjoint basis is indexed
in reverse order, matching the triangular convention for the concomitant matrix. -/
def weightedAdjointTaylorSolutionBasisMatrix {s : ℕ}
    (L : (Fin (s + 1) → ℍ → ℂ)) (k : ℂ) (x : ℍ)
    (As Bs : ℕ → (Fin s → ℂ) →L[ℂ] (Fin s → ℂ)) : Matrix (Fin s) (Fin s) ℂ :=
  fun i j ↦ weightedAdjointTaylorSolutionPairing L k x As Bs
    (homogeneousLinearSystemTaylorSolutionBasis s As i)
    (homogeneousLinearSystemTaylorSolutionBasis s Bs j.rev)

/-- The native Taylor-solution basis matrix is exactly the explicit triangular concomitant
matrix. -/
theorem weightedAdjointTaylorSolutionBasisMatrix_eq {s : ℕ}
    (L : (Fin (s + 1) → ℍ → ℂ)) (k : ℂ) (x : ℍ)
    (As Bs : ℕ → (Fin s → ℂ) →L[ℂ] (Fin s → ℂ)) :
    weightedAdjointTaylorSolutionBasisMatrix L k x As Bs =
      ModularForm.ChangingSerreOperator.concomitantJetMatrix L k x := by
  ext i j
  simp [weightedAdjointTaylorSolutionBasisMatrix, weightedAdjointTaylorSolutionPairing,
    homogeneousLinearSystemTaylorSolutionBasis, homogeneousLinearSystemTaylorSolutionEquiv,
    ModularForm.ChangingSerreOperator.concomitantJetMatrix]

/-- If analytic continuation carries the two actual Taylor-solution bases by matrices `A` and
`B` and preserves the concomitant pairing, then the partner continuation is the precise
contragredient of the original continuation through the constant pairing matrix. -/
theorem weightedAdjointTaylorContinuation_contragredient {s : ℕ}
    (L : (Fin (s + 1) → ℍ → ℂ)) (hLmonic : L ⟨s, Nat.lt_add_one s⟩ = 1)
    (k : ℂ) (x : ℍ) (As Bs : ℕ → (Fin s → ℂ) →L[ℂ] (Fin s → ℂ))
    (A B : Matrix (Fin s) (Fin s) ℂ)
    (yγ : Fin s → homogeneousLinearSystemTaylorSolutions As)
    (zγ : Fin s → homogeneousLinearSystemTaylorSolutions Bs)
    (hA : A.det ≠ 0)
    (hyγ : ∀ i, yγ i = ∑ a, A a i • homogeneousLinearSystemTaylorSolutionBasis s As a)
    (hzγ : ∀ j, zγ j =
      ∑ b, B b j • homogeneousLinearSystemTaylorSolutionBasis s Bs b.rev)
    (hpair : ∀ i j, weightedAdjointTaylorSolutionPairing L k x As Bs (yγ i) (zγ j) =
      weightedAdjointTaylorSolutionPairing L k x As Bs
        (homogeneousLinearSystemTaylorSolutionBasis s As i)
        (homogeneousLinearSystemTaylorSolutionBasis s Bs j.rev)) :
    B = (weightedAdjointTaylorSolutionBasisMatrix L k x As Bs)⁻¹ * Matrix.transpose (A⁻¹) *
      weightedAdjointTaylorSolutionBasisMatrix L k x As Bs := by
  let β := ModularForm.ChangingSerreOperator.concomitantJetPairingBilinForm L k x
  let u : Fin s → (Fin s → ℂ) := fun i ↦ Pi.single i 1
  let v : Fin s → (Fin s → ℂ) := fun j ↦ Pi.single j.rev 1
  have hInv : ∀ i j, β (∑ a, A a i • u a) (∑ b, B b j • v b) = β (u i) (v j) := by
    intro i j
    have h := hpair i j
    rw [hyγ i, hzγ j] at h
    simpa [weightedAdjointTaylorSolutionPairing,
      homogeneousLinearSystemTaylorSolutionBasis,
      homogeneousLinearSystemTaylorSolutionEquiv, β, u, v] using h
  have hMatrix :=
    LinearMap.BilinForm.transpose_mul_basisPairingMatrix_mul_eq β u v A B hInv
  have hP : LinearMap.toMatrix₂Aux ℂ u v β =
      weightedAdjointTaylorSolutionBasisMatrix L k x As Bs := by
    rw [weightedAdjointTaylorSolutionBasisMatrix_eq]
    ext i j
    simp [β, u, v, ModularForm.ChangingSerreOperator.concomitantJetMatrix]
  rw [hP] at hMatrix
  apply ModularForm.contragredientMatrix_eq_of_pairing_invariant A B _ hA _ hMatrix
  rw [weightedAdjointTaylorSolutionBasisMatrix_eq]
  exact ModularForm.ChangingSerreOperator.concomitantJetMatrix_det_ne_zero
    L hLmonic k x

/-- The constant concomitant matrix of two indexed families of actual scalar solutions. -/
def weightedAdjointActualSolutionBasisMatrix {s : ℕ}
    (L : (Fin (s + 1) → ℍ → ℂ)) (k : ℂ) (x : ℍ)
    (y z : Fin s → ℍ → ℂ) : Matrix (Fin s) (Fin s) ℂ :=
  fun i j ↦ ModularForm.ChangingSerreOperator.concomitant L k (y i) (z j) x

/-- Actual `Γ` continuation is contragredient for arbitrary initial-jet bases.  The pairing
matrix is nonsingular because the native concomitant jet form is nondegenerate; neither pairing
invariance nor nonsingularity is an extra hypothesis. -/
theorem weightedAdjointActualBasisContinuation_contragredient {s : ℕ}
    (L : (Fin (s + 1) → ℍ → ℂ)) (hLmonic : L ⟨s, Nat.lt_add_one s⟩ = 1)
    (hL : ∀ l, MDiff (L l)) (k : ℤ) (x : ℍ) (γ : SL(2, ℤ))
    (y z : Fin s → ℍ → ℂ)
    (hy : ∀ i, MDiff (y i)) (hz : ∀ j, MDiff (z j))
    (hySol : ∀ i, (∑ l : Fin (s + 1), L l * 𝒟 k l (y i)) = 0)
    (hzSol : ∀ j, ModularForm.ChangingSerreOperator.weightedAdjoint L k (z j) = 0)
    (hLInv : ∀ l : Fin (s + 1),
      L l ∣[((2 * (s - (l : ℕ)) : ℕ) : ℤ)] γ = L l)
    (u v : Basis (Fin s) ℂ (Fin s → ℂ))
    (A B : Matrix (Fin s) (Fin s) ℂ) (hA : A.det ≠ 0)
    (hyInit : ∀ i, (fun r : Fin s ↦ 𝒟 k r (y i) x) = u i)
    (hzInit : ∀ j, (fun r : Fin s ↦ 𝒟
      (ModularForm.weightedAdjointWeight s k) r (z j) x) = v j)
    (hyγ : ∀ i, (fun r : Fin s ↦ 𝒟 k r
      (y i ∣[k] γ) x) = ∑ a, A a i • u a)
    (hzγ : ∀ j, (fun r : Fin s ↦ 𝒟
      (ModularForm.weightedAdjointWeight s k) r
      (z j ∣[2 - k - 2 * s] γ) x) = ∑ b, B b j • v b) :
    B = (weightedAdjointActualSolutionBasisMatrix L k x y z)⁻¹ *
      Matrix.transpose (A⁻¹) * weightedAdjointActualSolutionBasisMatrix L k x y z := by
  let β := ModularForm.ChangingSerreOperator.concomitantJetPairingBilinForm L (k : ℂ) x
  have hInv : ∀ i j,
      β (∑ a, A a i • u a) (∑ b, B b j • v b) = β (u i) (v j) := by
    intro i j
    have hpair := ModularForm.ChangingSerreOperator.concomitant_slash_eq_of_solutions
      L k hL (hy i) (hz j) (hySol i) (hzSol j) hLInv x
    have hzslash : MDiff (z j ∣[2 - k - 2 * s] γ) := (hz j).slash _ _
    rw [ModularForm.ChangingSerreOperator.concomitant_apply_eq_jetPairing L
        (y := y i ∣[k] γ) (z := z j ∣[2 - k - 2 * s] γ) (k : ℂ) hL hzslash x,
      ModularForm.ChangingSerreOperator.concomitant_apply_eq_jetPairing L
        (y := y i) (z := z j) (k : ℂ) hL (hz j) x] at hpair
    simpa only [hyγ i, hzγ j, hyInit i, hzInit j] using hpair
  have hMatrix :=
    LinearMap.BilinForm.transpose_mul_basisPairingMatrix_mul_eq
      β u v A B hInv
  have hPactual : weightedAdjointActualSolutionBasisMatrix L k x y z =
      LinearMap.toMatrix₂ u v β := by
    ext i j
    rw [weightedAdjointActualSolutionBasisMatrix,
      ModularForm.ChangingSerreOperator.concomitant_apply_eq_jetPairing L
        (k : ℂ) hL (hz j) x,
      hyInit i, hzInit j]
    exact (LinearMap.toMatrix₂_apply u v β i j).symm
  have hP : LinearMap.toMatrix₂Aux ℂ u v β =
      weightedAdjointActualSolutionBasisMatrix L k x y z := by
    rw [hPactual]
    ext i j
    simp
  rw [hP] at hMatrix
  apply ModularForm.contragredientMatrix_eq_of_pairing_invariant A B _ hA _ hMatrix
  rw [hPactual]
  apply Matrix.nondegenerate_iff_det_ne_zero.mp
  exact (LinearMap.nondegenerate_toMatrix₂_iff u v).mpr
    (ModularForm.ChangingSerreOperator.concomitantJetPairingBilinForm_nondegenerate
      L hLmonic k x)

/-- Actual `Γ` continuation of a scalar solution basis and its weighted-adjoint basis is
contragredient through their constant concomitant matrix.  Pairing invariance is derived here
from the scalar equations and coefficient slash laws; it is not an independent hypothesis. -/
theorem weightedAdjointActualContinuation_contragredient {s : ℕ}
    (L : (Fin (s + 1) → ℍ → ℂ)) (hLmonic : L ⟨s, Nat.lt_add_one s⟩ = 1)
    (hL : ∀ l, MDiff (L l)) (k : ℤ) (x : ℍ) (γ : SL(2, ℤ))
    (y z : Fin s → ℍ → ℂ)
    (hy : ∀ i, MDiff (y i)) (hz : ∀ j, MDiff (z j))
    (hySol : ∀ i, (∑ l : Fin (s + 1), L l * 𝒟 k l (y i)) = 0)
    (hzSol : ∀ j, ModularForm.ChangingSerreOperator.weightedAdjoint L k (z j) = 0)
    (hLInv : ∀ l : Fin (s + 1),
      L l ∣[((2 * (s - (l : ℕ)) : ℕ) : ℤ)] γ = L l)
    (A B : Matrix (Fin s) (Fin s) ℂ) (hA : A.det ≠ 0)
    (hyInit : ∀ i, (fun r : Fin s ↦ 𝒟 k r (y i) x) =
      Pi.single i 1)
    (hzInit : ∀ j, (fun r : Fin s ↦ 𝒟
      (ModularForm.weightedAdjointWeight s k) r (z j) x) = Pi.single j.rev 1)
    (hyγ : ∀ i, (fun r : Fin s ↦ 𝒟 k r
      (y i ∣[k] γ) x) = ∑ a, A a i • Pi.single a 1)
    (hzγ : ∀ j, (fun r : Fin s ↦ 𝒟
      (ModularForm.weightedAdjointWeight s k) r
      (z j ∣[2 - k - 2 * s] γ) x) = ∑ b, B b j • Pi.single b.rev 1) :
    B = (weightedAdjointActualSolutionBasisMatrix L k x y z)⁻¹ *
      Matrix.transpose (A⁻¹) * weightedAdjointActualSolutionBasisMatrix L k x y z := by
  let u : Basis (Fin s) ℂ (Fin s → ℂ) := Pi.basisFun ℂ (Fin s)
  let v : Basis (Fin s) ℂ (Fin s → ℂ) := u.reindex Fin.revPerm
  have hu (i : Fin s) : u i = Pi.single i 1 := Pi.basisFun_apply _ _ _
  have hv (j : Fin s) : v j = Pi.single j.rev 1 := by
    simp [v, Basis.reindex_apply, hu]
  exact weightedAdjointActualBasisContinuation_contragredient
    L hLmonic hL k x γ y z hy hz hySol hzSol hLInv u v A B hA
    (fun i ↦ by simpa only [hu] using hyInit i)
    (fun j ↦ by simpa only [hv] using hzInit j)
    (fun i ↦ by simpa only [hu] using hyγ i)
    (fun j ↦ by simpa only [hv] using hzγ j)

/-- At every ordinary point, the actual operator and its normalized weighted adjoint admit
convergent coefficient systems whose formal `s`-dimensional coefficient spaces are in perfect
duality.  Their elements have analytic realizations on the supplied power-series balls; the full
actual germ-space pairing is the separate `weightedAdjointLocalScalarSolutionPairing_perfect`. -/
theorem exists_weightedAdjointTaylorSolutionPairing_perfect {s : ℕ}
    (L : (Fin (s + 1) → ℍ → ℂ)) (hLmonic : L ⟨s, Nat.lt_add_one s⟩ = 1)
    (hL : ∀ l, MDiff (L l)) (k : ℂ) (x : ℍ) :
    ∃ As Bs : ℕ → (Fin s → ℂ) →L[ℂ] (Fin s → ℂ), ∃ rA rB : ENNReal,
      HasFPowerSeriesOnBall (ModularForm.changingSerreCompanionLinearMap s k L)
          (mkPiRingSeries ℂ As) (x : ℂ) rA ∧
        HasFPowerSeriesOnBall
          (ModularForm.changingSerreCompanionLinearMap s
            (ModularForm.weightedAdjointWeight s k)
            (ModularForm.ChangingSerreOperator.normalizedWeightedAdjointCoefficient L))
          (mkPiRingSeries ℂ Bs) (x : ℂ) rB ∧
        ((∀ y, (∀ z, weightedAdjointTaylorSolutionPairing L k x As Bs y z = 0) → y = 0) ∧
          ∀ z, (∀ y, weightedAdjointTaylorSolutionPairing L k x As Bs y z = 0) → z = 0) := by
  obtain ⟨As, rA, hAs⟩ :=
    ModularForm.changingSerreCompanionLinearMap_existsTaylorSeries hL x.im_pos
  obtain ⟨Bs, rB, hBs⟩ :=
    ModularForm.ChangingSerreOperator.weightedAdjointCompanion_existsTaylorSeries
      (L := L) hL k x.im_pos
  exact ⟨As, Bs, rA, rB, hAs, hBs,
    weightedAdjointTaylorSolutionPairing_perfect L hLmonic k x As Bs⟩

/-- The pairing of two entire ODE solutions, evaluated at an ordinary point. -/
def homogeneousLinearSystemSolutionPairing (s : ℕ)
    (A B : ℂ → (Fin s → ℂ) →L[ℂ] (Fin s → ℂ)) (z₀ : ℂ)
    (y : linearODESolutionSpace A (Metric.eball z₀ ⊤))
    (z : linearODESolutionSpace B (Metric.eball z₀ ⊤)) : ℂ :=
  alternatingAntidiagonalPairing s
    (y.val ⟨z₀, Metric.mem_eball_self (by simp)⟩)
    (z.val ⟨z₀, Metric.mem_eball_self (by simp)⟩)

/-- Evaluation gives a perfect pairing of the entire solution spaces. -/
theorem homogeneousLinearSystemSolutionPairing_perfect (s : ℕ)
    (A B : ℂ → (Fin s → ℂ) →L[ℂ] (Fin s → ℂ))
    (hA : Differentiable ℂ A) (hB : Differentiable ℂ B) (z₀ : ℂ) :
    (∀ y, (∀ z, homogeneousLinearSystemSolutionPairing s A B z₀ y z = 0) → y = 0) ∧
      ∀ z, (∀ y, homogeneousLinearSystemSolutionPairing s A B z₀ y z = 0) → z = 0 := by
  have htop : (0 : ENNReal) < ⊤ := by simp
  let eA := linearODESolutionSpace.evalEquivEball (z₀ := z₀) htop hA.differentiableOn
  let eB := linearODESolutionSpace.evalEquivEball (z₀ := z₀) htop hB.differentiableOn
  have h := LinearMap.Nondegenerate.congr eA.symm eB.symm
    (alternatingAntidiagonalPairing_nondegenerate s)
  have hpair (y : linearODESolutionSpace A (Metric.eball z₀ ⊤))
      (z : linearODESolutionSpace B (Metric.eball z₀ ⊤)) :
      (eA.symm.arrowCongr (eB.symm.arrowCongr (LinearEquiv.refl ℂ ℂ))
        (alternatingAntidiagonalPairing s)) y z =
      homogeneousLinearSystemSolutionPairing s A B z₀ y z := by
    simp [LinearEquiv.arrowCongr_apply, eA, eB, linearODESolutionSpace.evalEquivEball_apply,
      homogeneousLinearSystemSolutionPairing]
  exact ⟨fun y hy ↦ h.1 y (fun z ↦ (hpair y z).trans (hy z)),
    fun z hz ↦ h.2 z (fun y ↦ (hpair y z).trans (hz y))⟩

end

end TauCeti

end
