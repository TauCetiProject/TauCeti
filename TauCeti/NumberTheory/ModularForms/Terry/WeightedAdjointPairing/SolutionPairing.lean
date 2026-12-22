/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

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

local notation:max "𝒟" => (fun (k : ℂ) (r : ℕ) (f : ℍ → ℂ) =>
  Nat.rec (motive := fun _ => ℍ → ℂ) f
    (fun n g => serreDerivative (k + 2 * (n : ℂ)) g) r)

/-! ### Natural-coordinate concomitant forms -/

/-- Reversal identifies the natural adjoint-jet coordinates with the column order used by the
triangular concomitant matrix. -/
def reverseJetLinearEquiv (s : ℕ) : (Fin s → ℂ) ≃ₗ[ℂ] (Fin s → ℂ) where
  toFun v i := v i.rev
  invFun v i := v i.rev
  left_inv v := by
    funext i
    simp
  right_inv v := by
    funext i
    simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem reverseJetLinearEquiv_apply_apply (s : ℕ) (v : Fin s → ℂ) :
    reverseJetLinearEquiv s (reverseJetLinearEquiv s v) = v := by
  funext i
  simp [reverseJetLinearEquiv]

@[simp]
theorem reverseJetLinearEquiv_single (s : ℕ) (i : Fin s) :
    reverseJetLinearEquiv s (Pi.single i 1) = Pi.single i.rev 1 := by
  funext j
  by_cases h : j = i.rev
  · subst j
    simp [reverseJetLinearEquiv]
  · have h' : i ≠ j.rev := by
      intro hij
      apply h
      rw [hij]
      simp
    simp [reverseJetLinearEquiv, h, h']

/-- The exact initial-jet bilinear form of the concomitant, with the adjoint coordinates in
reverse order. -/
def _root_.ModularForm.ChangingSerreOperator.concomitantJetBilinForm {s : ℕ}
    (L : (Fin (s + 1) → ℍ → ℂ)) (k : ℂ) (x : ℍ) :
    LinearMap.BilinForm ℂ (Fin s → ℂ) :=
  Matrix.toBilin' (ModularForm.ChangingSerreOperator.concomitantJetMatrix L k x)

/-- The initial-jet bilinear form of a monic changing-weight operator is nondegenerate. -/
theorem _root_.ModularForm.ChangingSerreOperator.concomitantJetBilinForm_nondegenerate {s : ℕ}
    (L : (Fin (s + 1) → ℍ → ℂ)) (hLmonic : L ⟨s, Nat.lt_add_one s⟩ = 1)
    (k : ℂ) (x : ℍ) :
    (ModularForm.ChangingSerreOperator.concomitantJetBilinForm L k x).Nondegenerate := by
  rw [ModularForm.ChangingSerreOperator.concomitantJetBilinForm]
  exact Matrix.nondegenerate_toBilin'_iff.mpr
    (Matrix.nondegenerate_iff_det_ne_zero.mpr
      (ModularForm.ChangingSerreOperator.concomitantJetMatrix_det_ne_zero
        L hLmonic k x))

/-- Equivalently, the exact order-`s` initial-jet concomitant pairing separates both jet
spaces. -/
theorem _root_.ModularForm.ChangingSerreOperator.concomitantJetBilinForm_perfect {s : ℕ}
    (L : (Fin (s + 1) → ℍ → ℂ)) (hLmonic : L ⟨s, Nat.lt_add_one s⟩ = 1)
    (k : ℂ) (x : ℍ) :
    (∀ u, (∀ v,
      ModularForm.ChangingSerreOperator.concomitantJetBilinForm L k x u v = 0) → u = 0) ∧
      ∀ v, (∀ u,
        ModularForm.ChangingSerreOperator.concomitantJetBilinForm L k x u v = 0) → v = 0 :=
  ModularForm.ChangingSerreOperator.concomitantJetBilinForm_nondegenerate
    L hLmonic k x

/-- In natural (unreversed) coordinates the exact jet pairing is obtained by reversing only the
adjoint jet before applying the triangular-matrix form. -/
@[expose]
def _root_.ModularForm.ChangingSerreOperator.concomitantJetForm {s : ℕ}
    (L : (Fin (s + 1) → ℍ → ℂ)) (k : ℂ) (x : ℍ) :
    LinearMap.BilinForm ℂ (Fin s → ℂ) :=
  (ModularForm.ChangingSerreOperator.concomitantJetBilinForm L k x).compRight
    (reverseJetLinearEquiv s).toLinearMap

/-- The natural-coordinate initial-jet form of a monic operator is nondegenerate. -/
theorem _root_.ModularForm.ChangingSerreOperator.concomitantJetForm_nondegenerate {s : ℕ}
    (L : (Fin (s + 1) → ℍ → ℂ)) (hLmonic : L ⟨s, Nat.lt_add_one s⟩ = 1)
    (k : ℂ) (x : ℍ) :
    (ModularForm.ChangingSerreOperator.concomitantJetForm L k x).Nondegenerate := by
  have hB :=
    ModularForm.ChangingSerreOperator.concomitantJetBilinForm_nondegenerate
      L hLmonic k x
  constructor
  · intro u hu
    apply hB.1 u
    intro w
    have := hu ((reverseJetLinearEquiv s) w)
    simpa [ModularForm.ChangingSerreOperator.concomitantJetForm] using this
  · intro v hv
    apply (reverseJetLinearEquiv s).injective
    apply hB.2 ((reverseJetLinearEquiv s) v)
    intro u
    simpa [ModularForm.ChangingSerreOperator.concomitantJetForm] using hv u

/-- The matrix-defined natural-coordinate form is exactly the explicit triple finite sum. -/
theorem _root_.ModularForm.ChangingSerreOperator.concomitantJetForm_apply {s : ℕ}
    (L : (Fin (s + 1) → ℍ → ℂ)) (k : ℂ) (x : ℍ) (u v : Fin s → ℂ) :
    ModularForm.ChangingSerreOperator.concomitantJetForm L k x u v =
      ModularForm.ChangingSerreOperator.concomitantJetPairing L k x u v := by
  have hform : ModularForm.ChangingSerreOperator.concomitantJetForm L k x =
      ModularForm.ChangingSerreOperator.concomitantJetPairingBilinForm L k x := by
    apply LinearMap.BilinForm.toMatrix'.injective
    ext i j
    simp [ModularForm.ChangingSerreOperator.concomitantJetForm,
      ModularForm.ChangingSerreOperator.concomitantJetBilinForm,
      ModularForm.ChangingSerreOperator.concomitantJetMatrix,
      ModularForm.ChangingSerreOperator.concomitantJetPairingBilinForm]
  rw [hform]
  rfl

/-! ### Perfect pairing of the complete actual local scalar solution spaces -/

/-- The actual local weighted-adjoint pairing, defined by the analytic concomitant's exact
initial-jet form on the two complete native scalar solution spaces. -/
def weightedAdjointLocalScalarSolutionPairing {s : ℕ}
    (L : Fin (s + 1) → ℍ → ℂ) (hLmonic : L ⟨s, Nat.lt_add_one s⟩ = 1) (k : ℂ) (x : ℍ)
    (y : ModularForm.ChangingSerreOperator.localScalarSolutions L hLmonic k x)
    (z : ModularForm.ChangingSerreOperator.localScalarSolutions
      (ModularForm.ChangingSerreOperator.normalizedWeightedAdjointOperator L)
      (ModularForm.ChangingSerreOperator.normalizedWeightedAdjointOperator_isMonic L hLmonic)
      (ModularForm.weightedAdjointWeight s k) x) : ℂ :=
  ModularForm.ChangingSerreOperator.concomitantJetForm L k x
    (ModularForm.ChangingSerreOperator.localScalarInitialJet L hLmonic k x y)
    (ModularForm.ChangingSerreOperator.localScalarInitialJet
      (ModularForm.ChangingSerreOperator.normalizedWeightedAdjointOperator L)
      (ModularForm.ChangingSerreOperator.normalizedWeightedAdjointOperator_isMonic L hLmonic)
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
      (ModularForm.ChangingSerreOperator.normalizedWeightedAdjointOperator L l) :=
    fun l ↦ ModularForm.ChangingSerreOperator.normalizedWeightedAdjointCoefficient_mdifferentiable
      L hL l
  have hform := ModularForm.ChangingSerreOperator.concomitantJetForm_nondegenerate
    L hLmonic k x
  constructor
  · intro y hy
    apply (ModularForm.ChangingSerreOperator.localScalarInitialJetEquiv L hLmonic hL k x).injective
    apply hform.1
    intro v
    obtain ⟨z, hz⟩ := (ModularForm.ChangingSerreOperator.localScalarInitialJetEquiv
      (ModularForm.ChangingSerreOperator.normalizedWeightedAdjointOperator L)
      (ModularForm.ChangingSerreOperator.normalizedWeightedAdjointOperator_isMonic L hLmonic) hAdj
      (ModularForm.weightedAdjointWeight s k) x).surjective v
    rw [← hz]
    exact hy z
  · intro z hz
    apply (ModularForm.ChangingSerreOperator.localScalarInitialJetEquiv
      (ModularForm.ChangingSerreOperator.normalizedWeightedAdjointOperator L)
      (ModularForm.ChangingSerreOperator.normalizedWeightedAdjointOperator_isMonic L hLmonic) hAdj
      (ModularForm.weightedAdjointWeight s k) x).injective
    apply hform.2
    intro u
    obtain ⟨y, hy⟩ := (ModularForm.ChangingSerreOperator.localScalarInitialJetEquiv
      L hLmonic hL k x).surjective u
    rw [← hy]
    exact hz y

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
  rw [ModularForm.ChangingSerreOperator.concomitant_apply_eq_jetPairing_local L k hL x hz,
    ← ModularForm.ChangingSerreOperator.concomitantJetForm_apply]
  change ModularForm.ChangingSerreOperator.concomitantJetForm L k x
    (ModularForm.changingSerreJetState s k y (x : ℂ))
    (ModularForm.changingSerreJetState s
      (ModularForm.weightedAdjointWeight s k) z (x : ℂ)) = _
  apply congrArg₂ (fun u v ↦
    ModularForm.ChangingSerreOperator.concomitantJetForm L k x u v)
  · funext i
    change 𝒟 k i y (ofComplex (x : ℂ)) = 𝒟 k i y x
    rw [ofComplex_apply_of_im_pos x.im_pos]
  · funext i
    change 𝒟 (ModularForm.weightedAdjointWeight s k) i z (ofComplex (x : ℂ)) =
      𝒟 (ModularForm.weightedAdjointWeight s k) i z x
    rw [ofComplex_apply_of_im_pos x.im_pos]

/-- On standard jets, reversing the adjoint coordinate recovers the concomitant matrix. -/
@[simp]
theorem _root_.ModularForm.ChangingSerreOperator.concomitantJetForm_single_rev {s : ℕ}
    (L : (Fin (s + 1) → ℍ → ℂ)) (k : ℂ) (x : ℍ) (i j : Fin s) :
    ModularForm.ChangingSerreOperator.concomitantJetForm L k x
        (Pi.single i 1) (Pi.single j.rev 1) =
      ModularForm.ChangingSerreOperator.concomitantJetMatrix L k x i j := by
  change ModularForm.ChangingSerreOperator.concomitantJetBilinForm L k x
    (Pi.single i 1) (reverseJetLinearEquiv s (Pi.single j.rev 1)) = _
  rw [reverseJetLinearEquiv_single]
  simp [ModularForm.ChangingSerreOperator.concomitantJetBilinForm]

/-- The signed antidiagonal form on two order-`s` initial-jet spaces. -/
def alternatingAntidiagonalPairing (s : ℕ) (u v : Fin s → ℂ) : ℂ :=
  ∑ i : Fin s, (-1 : ℂ) ^ (i : ℕ) * u i * v i.rev

/-- The signed antidiagonal jet form is nondegenerate in its left argument. -/
theorem alternatingAntidiagonalPairing_left_nondegenerate (s : ℕ) (u : Fin s → ℂ)
    (hu : ∀ v, alternatingAntidiagonalPairing s u v = 0) : u = 0 := by
  funext i
  have hi := hu (Pi.single i.rev 1)
  have hi' : (-1 : ℂ) ^ (i : ℕ) * u i = 0 := by
    simpa [alternatingAntidiagonalPairing, Pi.single_apply, eq_comm] using hi
  change u i = 0
  rcases mul_eq_zero.mp hi' with hi | hi
  · have hpow : (-1 : ℂ) ^ (i : ℕ) ≠ 0 := pow_ne_zero _ (by norm_num)
    exact (hpow hi).elim
  · exact hi

/-- The signed antidiagonal jet form is nondegenerate in its right argument. -/
theorem alternatingAntidiagonalPairing_right_nondegenerate (s : ℕ) (v : Fin s → ℂ)
    (hv : ∀ u, alternatingAntidiagonalPairing s u v = 0) : v = 0 := by
  funext i
  have hi := hv (Pi.single i.rev 1)
  have hi' : (-1 : ℂ) ^ (i.rev : ℕ) * v i = 0 := by
    simpa [alternatingAntidiagonalPairing, Pi.single_apply, eq_comm] using hi
  change v i = 0
  rcases mul_eq_zero.mp hi' with hi | hi
  · have hpow : (-1 : ℂ) ^ (i.rev : ℕ) ≠ 0 := pow_ne_zero _ (by norm_num)
    exact (hpow hi).elim
  · exact hi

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
  constructor
  · intro y hy
    apply (homogeneousLinearSystemTaylorEvaluation_bijective As).1
    apply alternatingAntidiagonalPairing_left_nondegenerate
    intro v
    obtain ⟨z, hz⟩ := (homogeneousLinearSystemTaylorEvaluation_bijective Bs).2 v
    simpa [homogeneousLinearSystemTaylorSolutionPairing, hz] using hy z
  · intro z hz
    apply (homogeneousLinearSystemTaylorEvaluation_bijective Bs).1
    apply alternatingAntidiagonalPairing_right_nondegenerate
    intro u
    obtain ⟨y, hy⟩ := (homogeneousLinearSystemTaylorEvaluation_bijective As).2 u
    simpa [homogeneousLinearSystemTaylorSolutionPairing, hy] using hz y

/-- The exact concomitant pairing pulled back to two formal coefficient spaces by their
initial-value equivalences. -/
def weightedAdjointTaylorSolutionPairing {s : ℕ}
    (L : (Fin (s + 1) → ℍ → ℂ)) (k : ℂ) (x : ℍ)
    (As Bs : ℕ → (Fin s → ℂ) →L[ℂ] (Fin s → ℂ))
    (y : homogeneousLinearSystemTaylorSolutions As)
    (z : homogeneousLinearSystemTaylorSolutions Bs) : ℂ :=
  ModularForm.ChangingSerreOperator.concomitantJetForm L k x
    (homogeneousLinearSystemTaylorEvaluation As y)
    (homogeneousLinearSystemTaylorEvaluation Bs z)

/-- Initial-coefficient uniqueness upgrades the exact concomitant jet form to a perfect pairing of
the two `s`-dimensional formal coefficient spaces. -/
theorem weightedAdjointTaylorSolutionPairing_perfect {s : ℕ}
    (L : (Fin (s + 1) → ℍ → ℂ)) (hLmonic : L ⟨s, Nat.lt_add_one s⟩ = 1)
    (k : ℂ) (x : ℍ) (As Bs : ℕ → (Fin s → ℂ) →L[ℂ] (Fin s → ℂ)) :
    (∀ y, (∀ z, weightedAdjointTaylorSolutionPairing L k x As Bs y z = 0) → y = 0) ∧
      ∀ z, (∀ y, weightedAdjointTaylorSolutionPairing L k x As Bs y z = 0) → z = 0 := by
  have hB := ModularForm.ChangingSerreOperator.concomitantJetForm_nondegenerate
    L hLmonic k x
  constructor
  · intro y hy
    apply (homogeneousLinearSystemTaylorEvaluation_bijective As).1
    apply hB.1
    intro v
    obtain ⟨z, hz⟩ := (homogeneousLinearSystemTaylorEvaluation_bijective Bs).2 v
    simpa [weightedAdjointTaylorSolutionPairing, hz] using hy z
  · intro z hz
    apply (homogeneousLinearSystemTaylorEvaluation_bijective Bs).1
    apply hB.2
    intro u
    obtain ⟨y, hy⟩ := (homogeneousLinearSystemTaylorEvaluation_bijective As).2 u
    simpa [weightedAdjointTaylorSolutionPairing, hy] using hz y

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
    homogeneousLinearSystemTaylorSolutionBasis, homogeneousLinearSystemTaylorSolutionEquiv]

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
  let β := ModularForm.ChangingSerreOperator.concomitantJetForm L k x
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
    simp [β, u, v]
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
  let β := ModularForm.ChangingSerreOperator.concomitantJetForm L (k : ℂ) x
  let u : Fin s → (Fin s → ℂ) := fun i ↦ Pi.single i 1
  let v : Fin s → (Fin s → ℂ) := fun j ↦ Pi.single j.rev 1
  have hInv : ∀ i j,
      β (∑ a, A a i • u a) (∑ b, B b j • v b) = β (u i) (v j) := by
    intro i j
    have hpair := ModularForm.ChangingSerreOperator.concomitant_slash_eq_of_solutions
      L k hL (hy i) (hz j)
      (hySol i) (hzSol j) hLInv x
    have hzslash : MDiff (z j ∣[2 - k - 2 * s] γ) := (hz j).slash _ _
    rw [ModularForm.ChangingSerreOperator.concomitant_apply_eq_jetPairing L
        (y := y i ∣[k] γ)
        (z := z j ∣[2 - k - 2 * s] γ) (k : ℂ) hL hzslash x,
      ModularForm.ChangingSerreOperator.concomitant_apply_eq_jetPairing L
        (y := y i) (z := z j)
        (k : ℂ) hL (hz j) x] at hpair
    rw [← ModularForm.ChangingSerreOperator.concomitantJetForm_apply L,
      ← ModularForm.ChangingSerreOperator.concomitantJetForm_apply L] at hpair
    dsimp only [β, u, v]
    simpa only [hyγ i, hzγ j, hyInit i, hzInit j] using hpair
  have hMatrix :=
    LinearMap.BilinForm.transpose_mul_basisPairingMatrix_mul_eq β u v A B hInv
  have hPactual : weightedAdjointActualSolutionBasisMatrix L k x y z =
      ModularForm.ChangingSerreOperator.concomitantJetMatrix L k x := by
    ext i j
    rw [weightedAdjointActualSolutionBasisMatrix,
      ModularForm.ChangingSerreOperator.concomitant_apply_eq_jetPairing L
        (k : ℂ) hL (hz j) x,
      ← ModularForm.ChangingSerreOperator.concomitantJetForm_apply L,
      hyInit i, hzInit j]
    exact ModularForm.ChangingSerreOperator.concomitantJetForm_single_rev L k x i j
  have hP : LinearMap.toMatrix₂Aux ℂ u v β =
      weightedAdjointActualSolutionBasisMatrix L k x y z := by
    rw [hPactual]
    ext i j
    simp [β, u, v]
  rw [hP] at hMatrix
  apply ModularForm.contragredientMatrix_eq_of_pairing_invariant A B _ hA _ hMatrix
  rw [hPactual]
  exact ModularForm.ChangingSerreOperator.concomitantJetMatrix_det_ne_zero
    L hLmonic k x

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
  let β := ModularForm.ChangingSerreOperator.concomitantJetForm L (k : ℂ) x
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
    rw [← ModularForm.ChangingSerreOperator.concomitantJetForm_apply L,
      ← ModularForm.ChangingSerreOperator.concomitantJetForm_apply L] at hpair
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
      ← ModularForm.ChangingSerreOperator.concomitantJetForm_apply L,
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
    (ModularForm.ChangingSerreOperator.concomitantJetForm_nondegenerate
      L hLmonic k x)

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

/-- The native ODE pairing obtained by evaluating two full solution spaces at an ordinary point
and applying the signed antidiagonal jet form. -/
def homogeneousLinearSystemSolutionPairing (s : ℕ)
    (A B : ℂ → (Fin s → ℂ) →L[ℂ] (Fin s → ℂ)) (z₀ : ℂ)
    (y : homogeneousLinearSystemSolutions A) (z : homogeneousLinearSystemSolutions B) : ℂ :=
  alternatingAntidiagonalPairing s
    (homogeneousLinearSystemEvaluation A z₀ y) (homogeneousLinearSystemEvaluation B z₀ z)

/-- Native ODE existence and uniqueness upgrades antidiagonal jet nondegeneracy to a perfect
pairing of the two complete analytic solution spaces. -/
theorem homogeneousLinearSystemSolutionPairing_perfect (s : ℕ)
    (A B : ℂ → (Fin s → ℂ) →L[ℂ] (Fin s → ℂ))
    (hA : Differentiable ℂ A) (hB : Differentiable ℂ B) (z₀ : ℂ) :
    (∀ y, (∀ z, homogeneousLinearSystemSolutionPairing s A B z₀ y z = 0) → y = 0) ∧
      ∀ z, (∀ y, homogeneousLinearSystemSolutionPairing s A B z₀ y z = 0) → z = 0 := by
  constructor
  · intro y hy
    apply (homogeneousLinearSystemEvaluation_bijective hA z₀).1
    apply alternatingAntidiagonalPairing_left_nondegenerate
    intro v
    obtain ⟨z, hz⟩ := (homogeneousLinearSystemEvaluation_bijective hB z₀).2 v
    simpa [homogeneousLinearSystemSolutionPairing, hz] using hy z
  · intro z hz
    apply (homogeneousLinearSystemEvaluation_bijective hB z₀).1
    apply alternatingAntidiagonalPairing_right_nondegenerate
    intro u
    obtain ⟨y, hy⟩ := (homogeneousLinearSystemEvaluation_bijective hA z₀).2 u
    simpa [homogeneousLinearSystemSolutionPairing, hy] using hz y

end

end TauCeti

end
