/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.IndexOverPairs
public import TauCeti.NumberTheory.Height.LatticeOverPairs.Covolume
public import TauCeti.NumberTheory.NumberField.HermitianBundle.Basic
import TauCeti.FieldTheory.IsAlgClosed.AlgebraicEmbedding
import TauCeti.NumberTheory.Height.LatticeOverPairs.IntegralGram

/-!
# The standard line as a twisted lattice

Use the trivial twist and the unit Gram matrix on the complex line. The local condition is
membership in the valuation ring. For an algebraic integer, the covolume bound asks for a
uniform bound on its squared norm in the trivial hermitian line at every complex embedding.
-/

public section

open Matrix NumberField
open scoped ComplexOrder TensorProduct

namespace TauCeti.TwistedLattice

/-- The standard integral line with its usual complex norm and a single, trivial twist. -/
noncomputable def standardLine : TwistedLattice (fun _ : Unit ↦ ℂ) Unit ℂ :=
  ofIntegralGram (C := fun _ : Unit ↦ Unit) (fun _ ↦ LinearMap.id) (fun _ _ ↦ True)
    (fun _ ↦ LinearMap.pi fun _ ↦ LinearMap.id) (fun _ ↦ 1)
    (by simpa using (Matrix.PosDef.one : (1 : Matrix Unit Unit ℂ).PosDef))
    (by intro _ x y; simp [dotProduct, mul_comm])
    (by intro _ ι _ i j; simp)

/-- The standard lift is the identity. -/
@[simp] theorem standardLine_lift (t : Unit) : standardLine.lift t = LinearMap.id := by
  simp [standardLine]

/-- The standard twist is allowed at every prime. -/
@[simp] theorem standardLine_allowed (t : Unit) (p : Nat.Primes) : standardLine.allowed t p := by
  simp [standardLine]

/-- The unique coordinate of the standard line. -/
@[simp] theorem standardLine_coord (x : ℂ) (i : Unit) : standardLine.coord x i = x := by
  simp [standardLine]

/-- The Gram matrix of the standard line. -/
@[simp] theorem standardLine_gram : standardLine.gram = 1 := by
  simp [standardLine]

/-- The integral scalars for the standard twist are the local integers. -/
@[simp] theorem mem_integral_standardLine_iff (t : Unit) (ι : PrimePadicIso) {x : ℂ} :
    x ∈ standardLine.integral t ι (standardLine_allowed t _) ↔ x ∈ ι.integers := by
  simp [standardLine]

/-- A scalar is integral in the standard line exactly when it lies in the local integers. -/
theorem mem_integralVectors_standardLine_iff (ι : PrimePadicIso) {x : ℂ} :
    x ∈ standardLine.integralVectors ι ↔ x ∈ ι.integers := by
  simp

/-- At a complex automorphism the norm is measured on the image of the scalar. -/
@[simp] theorem normSqAt_standardLine (σ : ℂ ≃+* ℂ) (x : ℂ) :
    standardLine.normSqAt σ x = ‖σ x‖ ^ 2 := by
  rw [← norm_dotProduct_liftCoord]
  simp [dotProduct, sq]

/-- A singleton in the standard line satisfies the covolume bound exactly when every
automorphic image has squared norm at most `exp c`. -/
theorem covolumeLE_standardLine_iff {x : ℂ} {c : ℝ} :
    standardLine.CovolumeLE (fun _ : Unit ↦ x) c ↔
      ∀ σ : ℂ ≃+* ℂ, ‖σ x‖ ^ 2 ≤ Real.exp c := by
  rw [covolumeLE_iff, Matrix.covolumeLE_iff]
  simp only [Matrix.det_unique, norm_diag_liftCoordMatrix, normSqAt_standardLine]

/-- An algebraic integer has index at most zero on the standard line. -/
theorem indexLe_zero_standardLine_of_isIntegral {x : ℂ} (hx : IsIntegral ℤ x) :
    PrimePadicIso.IndexLe standardLine.integralVectors (fun _ : Unit ↦ x) 0 := by
  rw [PrimePadicIso.indexLe_zero_iff]
  exact fun ι _ ↦ (mem_integralVectors_standardLine_iff ι).mpr (ι.mem_integers_of_isIntegral hx)

/-- The covolume test for an integral scalar uses exactly the squared norms of the trivial
hermitian line over all embeddings of its number field. -/
theorem covolumeLE_standardLine_iff_forall_embedding {K : Type*} [Field K] [NumberField K]
    (f : K →+* ℂ) (x : 𝓞 K) {c : ℝ} :
    standardLine.CovolumeLE (fun _ : Unit ↦ f x) c ↔
      ∀ η : K →+* ℂ, ((HermitianMetric.trivial K).norm η (1 ⊗ₜ x)) ^ 2 ≤ Real.exp c := by
  simp only [covolumeLE_standardLine_iff, HermitianMetric.norm_trivial_tmul]
  constructor
  · intro h η
    obtain ⟨σ, hσ⟩ := f.exists_ringEquiv_comp_eq_of_isAlgebraic η
    rw [← hσ]
    exact h σ
  · exact fun h σ ↦ h (σ.toRingHom.comp f)

end TauCeti.TwistedLattice
