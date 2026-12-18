/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Terry.BinaryTensorCyclicity.CanonicalOperator
public import TauCeti.NumberTheory.ModularForms.Terry.BinaryTensorCyclicity.SymmetricSquare
public import TauCeti.Analysis.Complex.Conformal.Continuation.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Continuation, local bases, and cusp data for the canonical binary tensor operator

This file proves the continuation and local-basis interfaces and derives the corrected Euler
residue and cusp spectrum of the canonical operator.

-/

public noncomputable section
open Matrix UpperHalfPlane
open scoped Manifold MatrixGroups ModularForm UpperHalfPlane

namespace TauCeti.BinaryTensorCyclicity

variable {R : Type*}

/-- The continuation representation obtained by tensoring the two supplied rank-two representations,
in the coordinate convention fixed by `tensorJetFrame`. -/
def tensorContinuationRepresentation [CommSemiring R] :
    (Matrix (Fin 2) (Fin 2) R × Matrix (Fin 2) (Fin 2) R) →* Matrix (Fin 4) (Fin 4) R where
  toFun p := tensorJetFrame p.1 p.2
  map_one' := tensorJetFrame_one
  map_mul' p q := by
    simpa using (tensorJetFrame_mul p.1 q.1 p.2 q.2).symm

/-- Tensor the two supplied rank-two continuation representations. -/
def tensorContinuationRepresentationOf [CommSemiring R] {G : Type*} [Monoid G]
    (rhoF rhoG : G →* Matrix (Fin 2) (Fin 2) R) : G →* Matrix (Fin 4) (Fin 4) R :=
  tensorContinuationRepresentation.comp (rhoF.prod rhoG)

/-- Right action of a matrix on an ordered frame of scalar functions. -/
def orderedFrameRightAction [AddCommMonoid R] [Mul R] {n : ℕ} {X : Type*}
    (f : Fin n → X → R) (A : Matrix (Fin n) (Fin n) R) : Fin n → X → R :=
  fun j x ↦ ∑ i, f i x * A i j

/-- The four ordered products of two ordered pairs of scalar functions. -/
def orderedProductSolutions [Mul R] {X : Type*} (f g : Fin 2 → X → R) : Fin 4 → X → R :=
  ![f 0 * g 0, f 1 * g 0, f 0 * g 1, f 1 * g 1]

/-- Equal factor functions give identical mixed scalar products in the fixed ordering. -/
theorem orderedProductSolutions_self_mixed {X : Type*} (f : Fin 2 → X → ℂ) :
    orderedProductSolutions f f 1 = orderedProductSolutions f f 2 := by
  funext x
  simp [orderedProductSolutions, mul_comm]

/-- The actual four product functions transform by the tensor matrix whenever the two supplied
rank-two frames transform on the right.  This is the function-level continuation action, not merely
the abstract matrix monoid homomorphism. -/
theorem orderedProductSolutions_orderedFrameRightAction [CommSemiring R] {X : Type*}
    (f g : Fin 2 → X → R) (A B : Matrix (Fin 2) (Fin 2) R) :
    orderedProductSolutions (orderedFrameRightAction f A)
    (orderedFrameRightAction g B) = orderedFrameRightAction (orderedProductSolutions f g)
    (tensorJetFrame A B) := by
  funext m z
  fin_cases m <;>
    simp [orderedProductSolutions, orderedFrameRightAction, tensorJetFrame,
      Fin.sum_univ_two, Fin.sum_univ_four] <;>
    ring

/-- Actual analytic continuations of two factor frames along the same path induce analytic
continuations of their four products. At two endpoints on that path, the given factor transition
matrices act on the product frame through their tensor product. -/
theorem orderedProductSolutions_continuation {X : Type*} [TopologicalSpace X]
    (γ : X → ℂ) (s : Set X) (f g : X → Fin 2 → ℂ → ℂ) (a b : s) (A B : Matrix (Fin 2) (Fin 2) ℂ)
    (hf : ∀ i, TauCeti.IsAnalyticContinuationAlong (fun t ↦ f t i) γ s)
    (hg : ∀ j, TauCeti.IsAnalyticContinuationAlong (fun t ↦ g t j) γ s)
    (hF : f b = orderedFrameRightAction (f a) A) (hG : g b = orderedFrameRightAction (g a) B) :
    (∀ m, TauCeti.IsAnalyticContinuationAlong (fun t ↦ orderedProductSolutions (f t) (g t) m) γ s) ∧
      orderedProductSolutions (f b) (g b) =
        orderedFrameRightAction (orderedProductSolutions (f a) (g a)) (tensorJetFrame A B) := by
  refine ⟨?_, ?_⟩
  · intro m
    fin_cases m <;> exact (hf _).mul (hg _)
  · rw [hF, hG]
    exact orderedProductSolutions_orderedFrameRightAction (f a) (g a) A B

/-- The actual changing-weight Serre Wronskian of the four ordered products. -/
def orderedProductSerreWronskian (k l : ℂ) (f g : Fin 2 → ℍ → ℂ) (z : ℍ) : Matrix (Fin 4) (Fin 4) ℂ
    :=
  fun i m ↦ productSerreDerivativeVector k l (f (tensorLeftIndex m)) (g (tensorRightIndex m)) i z

/-- Products of two holomorphic local solution pairs are holomorphic. -/
theorem orderedProductSolutions_mdifferentiable (f g : Fin 2 → ℍ → ℂ) (hf : ∀ i, MDiff (f i)) (hg :
    ∀ j, MDiff (g j)) : ∀ m, MDiff (orderedProductSolutions f g m) := by
  intro m
  fin_cases m <;> exact (hf _).mul (hg _)


section
variable (k l : ℂ) (f g : Fin 2 → ℍ → ℂ) (a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ : ℍ → ℂ)
    (F G : ℍ → Matrix (Fin 2) (Fin 2) ℂ)
    (U : Set ℂ) (z₀ : ℂ) (y : ℂ → ℂ) (Y : ℂ → Fin 4 → ℂ) (hU : IsOpen U)
    (hUconn : IsPreconnected U) (hUH : U ⊆ upperHalfPlaneSet) (hz₀ : z₀ ∈ U)
    (hf : ∀ i, MDiff (f i)) (hg : ∀ i, MDiff (g i))
    (ha₁ : MDiff a₁) (ha₀ : MDiff a₀) (hb₁ : MDiff b₁) (hb₀ : MDiff b₀)
    (hff : ∀ i, Derivative.serreDerivative (k + 2) (Derivative.serreDerivative k (f i)) =
      -a₁ * Derivative.serreDerivative k (f i) - a₀ * f i)
    (hgg : ∀ i, Derivative.serreDerivative (l + 2) (Derivative.serreDerivative l (g i)) =
      -b₁ * Derivative.serreDerivative l (g i) - b₀ * g i)
    (hda₁ : Derivative.serreDerivative 2 a₁ = da₁) (hda₀ : Derivative.serreDerivative 4 a₀ = da₀)
    (hdb₁ : Derivative.serreDerivative 2 b₁ = db₁) (hdb₀ : Derivative.serreDerivative 4 b₀ = db₀)
    (hF : ∀ z, F z = !![f 0 z, f 1 z;
      Derivative.serreDerivative k (f 0) z, Derivative.serreDerivative k (f 1) z])
    (hG : ∀ z, G z = !![g 0 z, g 1 z;
      Derivative.serreDerivative l (g 0) z, Derivative.serreDerivative l (g 1) z])
    (hFdet : (F (UpperHalfPlane.ofComplex z₀)).det ≠ 0)
    (hGdet : (G (UpperHalfPlane.ofComplex z₀)).det ≠ 0)

/-- Invertible factor frames preserve the three-dimensional equal-equation observation. -/
theorem rank_cyclicMatrix_mul_tensorJetFrame_equal_factors (a₁ a₀ da₁ da₀ : ℂ)
    (F G : Matrix (Fin 2) (Fin 2) ℂ) (hF : F.det ≠ 0) (hG : G.det ≠ 0) :
    (cyclicMatrix a₁ a₀ a₁ a₀ da₁ da₀ da₁ da₀ * tensorJetFrame F G).rank = 3 := by
  rw [Matrix.rank_mul_eq_left_of_det_ne_zero]
  · exact cyclicMatrix_equal_factors_rank_three _ _ _ _
  · rw [det_tensorJetFrame]
    exact mul_ne_zero (pow_ne_zero _ hF) (pow_ne_zero _ hG)

/-- The actual equal-factor product-jet frame has identical mixed columns. -/
theorem cyclicMatrix_tensorJetFrame_self_mixed_columns (a₁ a₀ da₁ da₀ : ℂ)
    (F : Matrix (Fin 2) (Fin 2) ℂ) :
    (cyclicMatrix a₁ a₀ a₁ a₀ da₁ da₀ da₁ da₀ * tensorJetFrame F F).col 1 =
      (cyclicMatrix a₁ a₀ a₁ a₀ da₁ da₀ da₁ da₀ * tensorJetFrame F F).col 2 := by
  ext i
  fin_cases i <;>
    (simp [cyclicMatrix, cyclicRowZero, cyclicRowOne, cyclicRowTwo, cyclicRowThree,
      tensorJetFrame, Matrix.col]; ring)

/-- Three actual product-jet columns span the image of every equal-factor observation. -/
theorem range_cyclicMatrix_tensorJetFrame_equal_factors (a₁ a₀ da₁ da₀ : ℂ)
    (F : Matrix (Fin 2) (Fin 2) ℂ) :
    LinearMap.range (cyclicMatrix a₁ a₀ a₁ a₀ da₁ da₀ da₁ da₀ * tensorJetFrame F F).mulVecLin =
      Submodule.span ℂ {
        (cyclicMatrix a₁ a₀ a₁ a₀ da₁ da₀ da₁ da₀ * tensorJetFrame F F).col 0,
        (cyclicMatrix a₁ a₀ a₁ a₀ da₁ da₀ da₁ da₀ * tensorJetFrame F F).col 1,
        (cyclicMatrix a₁ a₀ a₁ a₀ da₁ da₀ da₁ da₀ * tensorJetFrame F F).col 3} := by
  let M := cyclicMatrix a₁ a₀ a₁ a₀ da₁ da₀ da₁ da₀ * tensorJetFrame F F
  have hc : M.col 1 = M.col 2 :=
    cyclicMatrix_tensorJetFrame_self_mixed_columns a₁ a₀ da₁ da₀ F
  have hs : Set.range M.col = {M.col 0, M.col 1, M.col 3} := by
    ext v
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp [← hc]
    · intro hv
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with hv | hv | hv
      · exact ⟨0, hv.symm⟩
      · exact ⟨1, hv.symm⟩
      · exact ⟨3, hv.symm⟩
  rw [Matrix.range_mulVecLin]
  exact congrArg (Submodule.span ℂ) hs

include k l f g a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ F
    G hf hg ha₁ ha₀ hb₁ hb₀ hff hgg hda₁ hda₀ hdb₁ hdb₀ in
/-- The actual product Serre Wronskian factors as the cyclic matrix times the tensor product of the
two supplied fundamental jet frames. -/
theorem orderedProductSerreWronskian_eq_mul_tensorJetFrame (hF : ∀ z, F z = !![f 0 z, f 1 z;
    Derivative.serreDerivative k (f 0) z, Derivative.serreDerivative k (f 1) z]) (hG : ∀ z, G z =
    !![g 0 z, g 1 z; Derivative.serreDerivative l (g 0) z, Derivative.serreDerivative l (g 1) z]) (z
    : ℍ) : orderedProductSerreWronskian k l f g z = cyclicMatrix (a₁ z) (a₀ z) (b₁ z) (b₀ z) (da₁ z)
    (da₀ z) (db₁ z) (db₀ z) * tensorJetFrame (F z) (G z) := by
  ext i m
  have h (m : Fin 4) := congrFun (congrFun
      (cyclicMatrix_mulVec_serreTensorJet k l
        (f (tensorLeftIndex m)) (g (tensorRightIndex m)) a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀
        (hf _) (hg _) ha₁ ha₀ hb₁ hb₀ (hff _) (hgg _) hda₁ hda₀ hdb₁ hdb₀) i) z
  have h' := (h m).symm
  fin_cases m <;>
    simpa [orderedProductSerreWronskian, tensorLeftIndex, tensorRightIndex, hF z, hG z,
      Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four, tensorJetFrame,
      serreTensorJet, cyclicMatrix, cyclicRowZero, cyclicRowOne, cyclicRowTwo,
      cyclicRowThree] using h'

/-- The four product functions' Wronskian is the cyclicity determinant times the squares of the two
original Wronskians. -/
theorem det_cyclicMatrix_mul_tensorJetFrame [CommRing R] (a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ : R) (F G :
    Matrix (Fin 2) (Fin 2) R) : (cyclicMatrix a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ * tensorJetFrame F G).det
    = cyclicityDelta a₁ a₀ b₁ b₀ da₁ db₁ * F.det ^ 2 * G.det ^ 2 := by
  rw [Matrix.det_mul, det_cyclicMatrix, det_tensorJetFrame, mul_assoc]

/-- For two independently invertible fundamental frames, nonvanishing of `δ` is exactly linear
independence of the four product columns. -/
theorem productJetColumns_linearIndependent_iff [Field R] (a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ : R) (F G :
    Matrix (Fin 2) (Fin 2) R) (hF : F.det ≠ 0) (hG : G.det ≠ 0) : LinearIndependent R (cyclicMatrix
    a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ * tensorJetFrame F G).col ↔ cyclicityDelta a₁ a₀ b₁ b₀ da₁ db₁ ≠ 0
    := by
  rw [Matrix.linearIndependent_col_iff, Matrix.nonsingular_iff_det_ne_zero,
    det_cyclicMatrix_mul_tensorJetFrame]
  simp [hF, hG]

include k l f g a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ F
    G hf hg ha₁ ha₀ hb₁ hb₀ hff hgg hda₁ hda₀ hdb₁ hdb₀ in
/-- Nonvanishing of the cyclicity obstruction is equivalent to independence of the four actual
product jets at the given point. -/
theorem orderedProductSolutions_jetIndependent_iff (hF : ∀ z, F z = !![f 0 z, f 1 z;
    Derivative.serreDerivative k (f 0) z, Derivative.serreDerivative k (f 1) z]) (hG : ∀ z, G z =
    !![g 0 z, g 1 z; Derivative.serreDerivative l (g 0) z, Derivative.serreDerivative l (g 1) z]) (z
    : ℍ) (hFdet : (F z).det ≠ 0) (hGdet : (G z).det ≠ 0) : (∀ m, MDiff (orderedProductSolutions f g
    m)) ∧ LinearIndependent ℂ (orderedProductSerreWronskian k l f g z).col ↔ cyclicityDelta (a₁ z)
    (a₀ z) (b₁ z) (b₀ z) (da₁ z) (db₁ z) ≠ 0 := by
  rw [orderedProductSerreWronskian_eq_mul_tensorJetFrame k l f g a₁ a₀ b₁ b₀
    da₁ da₀ db₁ db₀ F G hf hg ha₁ ha₀ hb₁ hb₀ hff hgg hda₁ hda₀ hdb₁ hdb₀ hF hG z]
  constructor
  · exact fun h ↦ (productJetColumns_linearIndependent_iff _ _ _ _ _ _ _ _ _ _ hFdet hGdet).mp h.2
  · intro hδ
    exact ⟨orderedProductSolutions_mdifferentiable f g hf hg,
      (productJetColumns_linearIndependent_iff _ _ _ _ _ _ _ _ _ _ hFdet hGdet).mpr hδ⟩

/-- Explicit linear combination of four vector-valued solutions. -/
@[expose] def fourSolutionLinearCombination {E : Type*} [AddCommMonoid E] [Module ℂ E] (c : Fin 4 →
    ℂ) (p : Fin 4 → ℂ → E) : ℂ → E :=
  fun z ↦ c 0 • p 0 z + c 1 • p 1 z + c 2 • p 2 z + c 3 • p 3 z

/-- Evaluation of a four-solution linear combination is multiplication of its column frame by the
coordinate vector. -/
theorem fourSolutionLinearCombination_eq_mulVec (c : Fin 4 → ℂ) (p : Fin 4 → ℂ → (Fin 4 → ℂ)) (z :
    ℂ) : fourSolutionLinearCombination c p z = (fun r i ↦ p i z r) *ᵥ c := by
  ext r
  simp [fourSolutionLinearCombination, Matrix.mulVec, dotProduct, Fin.sum_univ_four, mul_comm]

/-- Native monic-ODE uniqueness upgrades an invertible four-column fundamental frame from pointwise
independence to a basis of the full analytic local solution space.  In applications, `p` is the four
product-jet frame and `A` is the companion system of the canonical operator. -/
theorem exists_eqOn_fourSolutionLinearCombination_of_fundamentalSystem (A : ℂ → (Fin 4 → ℂ) →L[ℂ]
    (Fin 4 → ℂ)) (U : Set ℂ) (z₀ : ℂ) (p : Fin 4 → ℂ → (Fin 4 → ℂ)) (y : ℂ → (Fin 4 → ℂ)) (hU :
    IsOpen U) (hUconn : IsPreconnected U) (hz₀ : z₀ ∈ U) (hA : AnalyticAt ℂ A z₀) (hp : ∀ i z, z ∈ U
    → HasDerivAt (p i) (A z (p i z)) z) (hy : ∀ z, z ∈ U → HasDerivAt y (A z (y z)) z) (hdet :
    Matrix.det (fun r i ↦ p i z₀ r) ≠ 0) : ∃! c, Set.EqOn y (fourSolutionLinearCombination c p) U :=
    by
  let W : Matrix (Fin 4) (Fin 4) ℂ := fun r i ↦ p i z₀ r
  let c : Fin 4 → ℂ := W⁻¹ *ᵥ y z₀
  let v : ℂ → (Fin 4 → ℂ) :=
    c 0 • p 0 + c 1 • p 1 + c 2 • p 2 + c 3 • p 3
  have hW : W.det ≠ 0 := by simpa [W] using hdet
  have hv₀ : v z₀ = y z₀ := by
    rw [show v z₀ = W *ᵥ c from
      fourSolutionLinearCombination_eq_mulVec c p z₀]
    dsimp only [c]
    rw [Matrix.mulVec_mulVec, mul_nonsing_inv W (isUnit_iff_ne_zero.mpr hW),
      Matrix.one_mulVec]
  have hv : ∀ z, z ∈ U → HasDerivAt v (A z (v z)) z := by
    intro z hz
    have h₀ := (hp 0 z hz).const_smul (c 0)
    have h₁ := (hp 1 z hz).const_smul (c 1)
    have h₂ := (hp 2 z hz).const_smul (c 2)
    have h₃ := (hp 3 z hz).const_smul (c 3)
    simpa [v, fourSolutionLinearCombination, map_add, map_smul] using
      ((h₀.add h₁).add h₂).add h₃
  have hydiff : DifferentiableOn ℂ y U := fun z hz ↦
    (hy z hz).differentiableAt.differentiableWithinAt
  have hvdiff : DifferentiableOn ℂ v U := fun z hz ↦
    (hv z hz).differentiableAt.differentiableWithinAt
  have hEq : Set.EqOn y v U :=
    TauCeti.eqOn_of_hasDerivAt_clm_apply_add (A := A)
      (b := fun _ : ℂ ↦ (0 : Fin 4 → ℂ)) (v₁ := y) (v₂ := v)
      hU hUconn hz₀ hA hydiff hvdiff
      (Filter.eventually_of_mem (hU.mem_nhds hz₀) fun z hz ↦ by simpa using hy z hz)
      (Filter.eventually_of_mem (hU.mem_nhds hz₀) fun z hz ↦ by simpa using hv z hz) hv₀.symm
  refine ⟨c, hEq, ?_⟩
  intro d hd
  apply Matrix.mulVec_injective_of_det_ne_zero hW
  have hdc := (hd hz₀).symm.trans (hEq hz₀)
  simpa [W] using (fourSolutionLinearCombination_eq_mulVec d p z₀).symm.trans
    (hdc.trans (fourSolutionLinearCombination_eq_mulVec c p z₀))

include k l f g a₁ a₀ b₁ b₀ F G z₀ hf hg ha₁ ha₀ hb₁ hb₀ hff hgg hF hG hFdet hGdet in
/-- At a cyclic basepoint, the four canonical jets of the product solutions form a nonsingular
matrix.  Its determinant is controlled by the cyclicity obstruction and the two factor Wronskians.
-/
theorem det_canonicalSerreJet_orderedProductSolutions_ne_zero (hδ : serreCyclicityDelta a₁ a₀ b₁ b₀
    (UpperHalfPlane.ofComplex z₀) ≠ 0) : Matrix.det (fun r m ↦ canonicalSerreJet (k + l)
    (orderedProductSolutions f g m) (UpperHalfPlane.ofComplex z₀) r) ≠ 0 := by
  let da₁ := Derivative.serreDerivative 2 a₁
  let da₀ := Derivative.serreDerivative 4 a₀
  let db₁ := Derivative.serreDerivative 2 b₁
  let db₀ := Derivative.serreDerivative 4 b₀
  have hW := orderedProductSerreWronskian_eq_mul_tensorJetFrame k l f g a₁ a₀ b₁ b₀
    da₁ da₀ db₁ db₀ F G hf hg ha₁ ha₀ hb₁ hb₀ hff hgg (by rfl) (by rfl)
      (by rfl) (by rfl) hF hG (UpperHalfPlane.ofComplex z₀)
  rw [show (fun r m ↦ canonicalSerreJet (k + l) (orderedProductSolutions f g m)
      (UpperHalfPlane.ofComplex z₀) r) = orderedProductSerreWronskian k l f g
        (UpperHalfPlane.ofComplex z₀) by
    ext r m
    fin_cases m <;> fin_cases r <;>
      simp [canonicalSerreJet, orderedProductSerreWronskian, orderedProductSolutions,
        tensorLeftIndex, tensorRightIndex, productSerreDerivativeVector,
        productSerreDerivativeTwo, productSerreDerivativeThree],
    hW, det_cyclicMatrix_mul_tensorJetFrame]
  exact mul_ne_zero (mul_ne_zero (by simpa [da₁, db₁, serreCyclicityDelta] using hδ)
    (pow_ne_zero 2 hFdet)) (pow_ne_zero 2 hGdet)

include k l f g a₁ a₀ b₁ b₀ F G U z₀ Y hU hUconn hUH hz₀ hf hg ha₁ ha₀ hb₁ hb₀ hff hgg hF hG hFdet
    hGdet in
/-- On a connected regular neighborhood, every local companion-system solution has unique constant
coordinates in the four actual product jets.  The candidate is assumed holomorphic only through its
local differential equation on `U`; no global upper-half-plane extension is required. -/
theorem existsUnique_eqOn_orderedProductJetLinearCombination_of_localCompanion (hδ : ∀ z ∈ U,
    serreCyclicityDelta a₁ a₀ b₁ b₀ (UpperHalfPlane.ofComplex z) ≠ 0) (hY : ∀ z, z ∈ U → HasDerivAt
    Y (canonicalSerreCompanionSystem (k + l) (fun w ↦ actualCanonicalSerreCoefficientRow a₁ a₀ b₁ b₀
    (UpperHalfPlane.ofComplex w)) z (Y z)) z) : ∃! q, Set.EqOn Y (fourSolutionLinearCombination q
    (fun m z ↦ canonicalSerreJet (k + l) (orderedProductSolutions f g m) (UpperHalfPlane.ofComplex
    z))) U := by
  let da₁ := Derivative.serreDerivative 2 a₁
  let da₀ := Derivative.serreDerivative 4 a₀
  let db₁ := Derivative.serreDerivative 2 b₁
  let db₀ := Derivative.serreDerivative 4 b₀
  let A := canonicalSerreCompanionSystem (k + l) (fun z ↦
    actualCanonicalSerreCoefficientRow a₁ a₀ b₁ b₀ (UpperHalfPlane.ofComplex z))
  let p : Fin 4 → ℂ → (Fin 4 → ℂ) := fun m z ↦
    canonicalSerreJet (k + l) (orderedProductSolutions f g m) (UpperHalfPlane.ofComplex z)
  have hA : AnalyticAt ℂ A z₀ := by
    simpa [A] using
      canonicalSerreCompanionSystem_analyticAt_of_coefficients (k + l) a₁ a₀ b₁ b₀ z₀
        (hUH hz₀) ha₁ ha₀ hb₁ hb₀ (hδ z₀ hz₀)
  have hprod (i j : Fin 2) (z : ℂ) (hz : z ∈ U) :
      HasDerivAt (fun w ↦ canonicalSerreJet (k + l) (f i * g j)
        (UpperHalfPlane.ofComplex w))
        (A z (canonicalSerreJet (k + l) (f i * g j) (UpperHalfPlane.ofComplex z))) z := by
    apply canonicalSerreJet_hasDerivAt_companion_weights k l a₁ a₀ b₁ b₀
      da₁ da₀ db₁ db₀ (f i * g j) ((hf i).mul (hg j)) z (hUH hz)
    apply canonicalSerreOperator_product k l (f i) (g j) a₁ a₀ b₁ b₀
      da₁ da₀ db₁ db₀ (hf i) (hg j) ha₁ ha₀ hb₁ hb₀ (hff i) (hgg j)
      (by rfl) (by rfl) (by rfl) (by rfl) (UpperHalfPlane.ofComplex z)
    simpa [da₁, db₁, serreCyclicityDelta] using hδ z hz
  have hp : ∀ m z, z ∈ U → HasDerivAt (p m) (A z (p m z)) z := by
    intro m z hz
    have h := hprod (tensorLeftIndex m) (tensorRightIndex m) z hz
    fin_cases m <;>
      simpa [p, orderedProductSolutions, tensorLeftIndex, tensorRightIndex] using h
  have hdet : Matrix.det (fun r m ↦ p m z₀ r) ≠ 0 := by
    simpa [p] using det_canonicalSerreJet_orderedProductSolutions_ne_zero
      k l f g a₁ a₀ b₁ b₀ F G z₀ hf hg ha₁ ha₀ hb₁ hb₀ hff hgg hF hG hFdet hGdet
        (hδ z₀ hz₀)
  exact exists_eqOn_fourSolutionLinearCombination_of_fundamentalSystem
    A U z₀ p Y hU hUconn hz₀ hA hp hY hdet

private theorem serreDerivative_comp_ofComplex_eqOn_of_eqOn (K : ℂ) (f g : ℍ → ℂ) (U : Set ℂ) (hU :
    IsOpen U) (hUH : U ⊆ upperHalfPlaneSet) (hfg : Set.EqOn (f ∘ UpperHalfPlane.ofComplex) (g ∘
    UpperHalfPlane.ofComplex) U) : Set.EqOn (Derivative.serreDerivative K f ∘
    UpperHalfPlane.ofComplex) (Derivative.serreDerivative K g ∘ UpperHalfPlane.ofComplex) U := by
  intro z hz
  have heq : (f ∘ UpperHalfPlane.ofComplex) =ᶠ[nhds z]
      (g ∘ UpperHalfPlane.ofComplex) := by
    filter_upwards [hU.mem_nhds hz] with w hw
    exact hfg hw
  have hderiv := heq.deriv_eq
  simp only [Function.comp_apply, Derivative.serreDerivative_apply,
    Derivative.normalizedDerivOfComplex]
  have hval : f (UpperHalfPlane.ofComplex z) = g (UpperHalfPlane.ofComplex z) := hfg hz
  simpa only [UpperHalfPlane.ofComplex_apply_of_im_pos (hUH hz)] using
    congrArg₂ (fun d v ↦ (2 * Real.pi * Complex.I)⁻¹ * d -
      K * 12⁻¹ * EisensteinSeries.E2 (UpperHalfPlane.ofComplex z) * v) hderiv hval

private theorem canonicalSerreJet_comp_ofComplex_eqOn_of_eqOn (K : ℂ) (f g : ℍ → ℂ) (U : Set ℂ) (hU
    : IsOpen U) (hUH : U ⊆ upperHalfPlaneSet) (hfg : Set.EqOn (f ∘ UpperHalfPlane.ofComplex) (g ∘
    UpperHalfPlane.ofComplex) U) : Set.EqOn (fun z ↦ canonicalSerreJet K f (UpperHalfPlane.ofComplex
    z)) (fun z ↦ canonicalSerreJet K g (UpperHalfPlane.ofComplex z)) U := by
  have h₁ := serreDerivative_comp_ofComplex_eqOn_of_eqOn K f g U hU hUH hfg
  have h₂ := serreDerivative_comp_ofComplex_eqOn_of_eqOn (K + 2)
    (Derivative.serreDerivative K f) (Derivative.serreDerivative K g) U hU hUH h₁
  have h₃ := serreDerivative_comp_ofComplex_eqOn_of_eqOn (K + 4)
    (Derivative.serreDerivative (K + 2) (Derivative.serreDerivative K f))
    (Derivative.serreDerivative (K + 2) (Derivative.serreDerivative K g)) U hU hUH h₂
  intro z hz
  ext i
  fin_cases i
  · exact hfg hz
  · exact h₁ hz
  · exact h₂ hz
  · exact h₃ hz

private theorem serreDerivative_fourScalarLinearCombination (K : ℂ) (c : Fin 4 → ℂ) (p : Fin 4 → ℍ →
    ℂ) (hp : ∀ m, MDiff (p m)) : Derivative.serreDerivative K (fun z ↦ c 0 • p 0 z + c 1 • p 1 z + c
    2 • p 2 z + c 3 • p 3 z) = fun z ↦ c 0 • Derivative.serreDerivative K (p 0) z + c 1 •
    Derivative.serreDerivative K (p 1) z + c 2 • Derivative.serreDerivative K (p 2) z + c 3 •
    Derivative.serreDerivative K (p 3) z := by
  have h0 := (hp 0).const_smul (c 0)
  have h1 := (hp 1).const_smul (c 1)
  have h2 := (hp 2).const_smul (c 2)
  have h3 := (hp 3).const_smul (c 3)
  change Derivative.serreDerivative K (c 0 • p 0 + c 1 • p 1 + c 2 • p 2 + c 3 • p 3) = _
  rw [Derivative.serreDerivative_add K ((h0.add h1).add h2) h3,
    Derivative.serreDerivative_add K (h0.add h1) h2,
    Derivative.serreDerivative_add K h0 h1,
    Derivative.serreDerivative_smul K (c 0) (hp 0),
    Derivative.serreDerivative_smul K (c 1) (hp 1),
    Derivative.serreDerivative_smul K (c 2) (hp 2),
    Derivative.serreDerivative_smul K (c 3) (hp 3)]
  rfl

private theorem canonicalSerreJet_fourScalarLinearCombination (K : ℂ) (c : Fin 4 → ℂ) (p : Fin 4 → ℍ
    → ℂ) (hp : ∀ m, MDiff (p m)) (z : ℍ) : canonicalSerreJet K (fun w ↦ c 0 • p 0 w + c 1 • p 1 w +
    c 2 • p 2 w + c 3 • p 3 w) z = fun i ↦ c 0 • canonicalSerreJet K (p 0) z i + c 1 •
    canonicalSerreJet K (p 1) z i + c 2 • canonicalSerreJet K (p 2) z i + c 3 • canonicalSerreJet K
    (p 3) z i := by
  have hp₁ : ∀ m, MDiff (Derivative.serreDerivative K (p m)) :=
    fun m ↦ Derivative.serreDerivative_mdifferentiable K (hp m)
  have hp₂ : ∀ m, MDiff (Derivative.serreDerivative (K + 2)
      (Derivative.serreDerivative K (p m))) :=
    fun m ↦ Derivative.serreDerivative_mdifferentiable (K + 2) (hp₁ m)
  have h₁ := serreDerivative_fourScalarLinearCombination K c p hp
  have h₂ := serreDerivative_fourScalarLinearCombination (K + 2) c
    (fun m ↦ Derivative.serreDerivative K (p m)) hp₁
  have h₃ := serreDerivative_fourScalarLinearCombination (K + 4) c
    (fun m ↦ Derivative.serreDerivative (K + 2) (Derivative.serreDerivative K (p m))) hp₂
  ext i
  fin_cases i
  · rfl
  · exact congrFun h₁ z
  · change Derivative.serreDerivative (K + 2) (Derivative.serreDerivative K
      (fun w ↦ c 0 • p 0 w + c 1 • p 1 w + c 2 • p 2 w + c 3 • p 3 w)) z = _
    rw [h₁, h₂]
    rfl
  · change Derivative.serreDerivative (K + 4) (Derivative.serreDerivative (K + 2)
      (Derivative.serreDerivative K
        (fun w ↦ c 0 • p 0 w + c 1 • p 1 w + c 2 • p 2 w + c 3 • p 3 w))) z = _
    rw [h₁, h₂, h₃]
    rfl

include k l f g a₁ a₀ b₁ b₀ F G U z₀ y Y hU hUconn hUH hz₀ hf hg ha₁ ha₀ hb₁ hb₀ hff hgg hF hG
    hFdet hGdet in
/-- On a connected regular neighborhood, the scalar canonical equation has unique constant
coordinates in the four actual product solutions. -/
theorem existsUnique_eqOn_orderedProductLinearCombination_of_canonicalSerreOperator (hδ : ∀ z ∈ U,
    serreCyclicityDelta a₁ a₀ b₁ b₀ (UpperHalfPlane.ofComplex z) ≠ 0) (hY0 : Set.EqOn (fun z ↦ Y z
    0) y U) (hY : ∀ z, z ∈ U → HasDerivAt Y (canonicalSerreCompanionSystem (k + l) (fun w ↦
    actualCanonicalSerreCoefficientRow a₁ a₀ b₁ b₀ (UpperHalfPlane.ofComplex w)) z (Y z)) z) : ∃! c,
    Set.EqOn y (fourSolutionLinearCombination c (fun m z ↦ orderedProductSolutions f g m
    (UpperHalfPlane.ofComplex z))) U := by
  let p : Fin 4 → ℍ → ℂ := orderedProductSolutions f g
  have hp : ∀ m, MDiff (p m) := by
    simpa [p] using orderedProductSolutions_mdifferentiable f g hf hg
  obtain ⟨q, hq, hqunique⟩ :=
    existsUnique_eqOn_orderedProductJetLinearCombination_of_localCompanion
      k l f g a₁ a₀ b₁ b₀ F G U z₀ Y hU hUconn hUH hz₀ hf hg ha₁ ha₀ hb₁ hb₀
        hff hgg hF hG hFdet hGdet hδ hY
  have hc : Set.EqOn y (fourSolutionLinearCombination q (fun m z ↦
      orderedProductSolutions f g m (UpperHalfPlane.ofComplex z))) U := by
    intro z hz
    have hzq := congrFun (hq hz) 0
    calc
      y z = Y z 0 := (hY0 hz).symm
      _ = fourSolutionLinearCombination q (fun m w ↦
          orderedProductSolutions f g m (UpperHalfPlane.ofComplex w)) z := by
        simpa [p, canonicalSerreJet, fourSolutionLinearCombination] using hzq
  refine ⟨q, hc, ?_⟩
  intro d hd
  have hjet := canonicalSerreJet_comp_ofComplex_eqOn_of_eqOn (k + l)
    (fun w ↦ d 0 • p 0 w + d 1 • p 1 w + d 2 • p 2 w + d 3 • p 3 w)
    (fun w ↦ q 0 • p 0 w + q 1 • p 1 w + q 2 • p 2 w + q 3 • p 3 w) U hU hUH
    (fun z hz ↦ (hd hz).symm.trans (hc hz))
  apply hqunique d
  intro z hz
  have heq := hjet hz
  dsimp only at heq
  rw [canonicalSerreJet_fourScalarLinearCombination (k + l) d p hp,
    canonicalSerreJet_fourScalarLinearCombination (k + l) q p hp] at heq
  exact (hq hz).trans heq.symm

/-- On a connected regular domain, every actual solution of the canonical tensor operator is a
constant linear combination of the four actual products.  The companion equations, analyticity, and
product equations are all derived here from the scalar operator and the two input equations. -/
theorem existsUnique_eqOn_orderedProductLinearCombination_of_localCanonicalSerreOperator (k l : ℂ)
    (f g : Fin 2 → ℍ → ℂ) (a₁ a₀ b₁ b₀ : ℍ → ℂ) (F G : ℍ → Matrix (Fin 2) (Fin 2) ℂ) (U : Set ℂ) (z₀
    : ℂ) (y : ℍ → ℂ) (hU : IsOpen U) (hUconn : IsPreconnected U) (hUH : U ⊆ upperHalfPlaneSet) (hz₀
    : z₀ ∈ U) (hf : ∀ i, MDiff (f i)) (hg : ∀ i, MDiff (g i)) (ha₁ : MDiff a₁) (ha₀ : MDiff a₀) (hb₁
    : MDiff b₁) (hb₀ : MDiff b₀) (hff : ∀ i, Derivative.serreDerivative (k + 2)
    (Derivative.serreDerivative k (f i)) = -a₁ * Derivative.serreDerivative k (f i) - a₀ * f i) (hgg
    : ∀ i, Derivative.serreDerivative (l + 2) (Derivative.serreDerivative l (g i)) = -b₁ *
    Derivative.serreDerivative l (g i) - b₀ * g i) (hF : ∀ z, F z = !![f 0 z, f 1 z;
    Derivative.serreDerivative k (f 0) z, Derivative.serreDerivative k (f 1) z]) (hG : ∀ z, G z =
    !![g 0 z, g 1 z; Derivative.serreDerivative l (g 0) z, Derivative.serreDerivative l (g 1) z])
    (hFdet : (F (UpperHalfPlane.ofComplex z₀)).det ≠ 0) (hGdet : (G (UpperHalfPlane.ofComplex
    z₀)).det ≠ 0) (hδ : ∀ z ∈ U, serreCyclicityDelta a₁ a₀ b₁ b₀ (UpperHalfPlane.ofComplex z) ≠ 0)
    (hy : AnalyticOnNhd ℂ (y ∘ UpperHalfPlane.ofComplex) U) (hyop : ∀ z ∈ U, canonicalSerreOperator
    k l a₁ a₀ b₁ b₀ (Derivative.serreDerivative 2 a₁) (Derivative.serreDerivative 4 a₀)
    (Derivative.serreDerivative 2 b₁) (Derivative.serreDerivative 4 b₀) y (UpperHalfPlane.ofComplex
    z) = 0) : ∃! c, Set.EqOn (y ∘ UpperHalfPlane.ofComplex) (fourSolutionLinearCombination c (fun m
    z ↦ orderedProductSolutions f g m (UpperHalfPlane.ofComplex z))) U := by
  let Y : ℂ → Fin 4 → ℂ := fun z ↦ canonicalSerreJet (k + l) y (UpperHalfPlane.ofComplex z)
  have hY : ∀ z, z ∈ U → HasDerivAt Y
      (canonicalSerreCompanionSystem (k + l) (fun w ↦ actualCanonicalSerreCoefficientRow
        a₁ a₀ b₁ b₀ (UpperHalfPlane.ofComplex w)) z (Y z)) z := by
    intro z hz
    exact canonicalSerreJet_hasDerivAt_companion_weights_of_local_analytic k l a₁ a₀ b₁ b₀
      (Derivative.serreDerivative 2 a₁) (Derivative.serreDerivative 4 a₀)
      (Derivative.serreDerivative 2 b₁) (Derivative.serreDerivative 4 b₀) y U hUH hy z hz
        (hyop z hz)
  exact existsUnique_eqOn_orderedProductLinearCombination_of_canonicalSerreOperator
      k l f g a₁ a₀ b₁ b₀ F G U z₀ (y ∘ UpperHalfPlane.ofComplex) Y
        hU hUconn hUH hz₀ hf hg ha₁ ha₀ hb₁ hb₀ hff hgg hF hG hFdet hGdet hδ
        (fun _ _ ↦ rfl) hY


/-- A basis of the full local scalar solution space: the four products are analytic solutions, their
jets are independent, and every local analytic solution has unique constant coordinates. The test
function need only be analytic on the neighborhood; its values elsewhere are arbitrary. -/
def IsCanonicalSerreLocalSolutionBasis (k l : ℂ) (f g : Fin 2 → ℍ → ℂ) (a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀
    : ℍ → ℂ) (z : ℍ) : Prop :=
  ∃ U : Set ℂ, IsOpen U ∧ IsPreconnected U ∧ U ⊆ upperHalfPlaneSet ∧ (z : ℂ) ∈ U ∧
    (∀ m, AnalyticOnNhd ℂ (orderedProductSolutions f g m ∘ UpperHalfPlane.ofComplex) U) ∧
    (∀ m w, w ∈ U → canonicalSerreOperator k l a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀
      (orderedProductSolutions f g m) (UpperHalfPlane.ofComplex w) = 0) ∧
    LinearIndependent ℂ (orderedProductSerreWronskian k l f g z).col ∧
    (∀ y : ℍ → ℂ, AnalyticOnNhd ℂ (y ∘ UpperHalfPlane.ofComplex) U →
      (∀ w ∈ U, canonicalSerreOperator k l a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ y
        (UpperHalfPlane.ofComplex w) = 0) →
      ∃! c, Set.EqOn (y ∘ UpperHalfPlane.ofComplex)
        (fourSolutionLinearCombination c (fun m w ↦
          orderedProductSolutions f g m (UpperHalfPlane.ofComplex w))) U)

include k l f g a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ F
    G hf hg ha₁ ha₀ hb₁ hb₀ hff hgg hda₁ hda₀ hdb₁ hdb₀ in
/-- The cyclicity obstruction is exactly the locus where the four actual products form a basis of
the full local analytic scalar solution space of the canonical fourth-order equation. -/
theorem orderedProductSolutions_isAnalyticLocalBasis_iff (hF : ∀ w, F w = !![f 0 w, f 1 w;
    Derivative.serreDerivative k (f 0) w, Derivative.serreDerivative k (f 1) w]) (hG : ∀ w, G w =
    !![g 0 w, g 1 w; Derivative.serreDerivative l (g 0) w, Derivative.serreDerivative l (g 1) w]) (z
    : ℍ) (hFdet : (F z).det ≠ 0) (hGdet : (G z).det ≠ 0) : IsCanonicalSerreLocalSolutionBasis k l f
    g a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ z ↔ cyclicityDelta (a₁ z) (a₀ z) (b₁ z) (b₀ z) (da₁ z) (db₁ z) ≠ 0
    := by
  have hiff := orderedProductSolutions_jetIndependent_iff k l f g a₁ a₀ b₁ b₀
    da₁ da₀ db₁ db₀ F G hf hg ha₁ ha₀ hb₁ hb₀ hff hgg hda₁ hda₀ hdb₁ hdb₀ hF hG z
      hFdet hGdet
  constructor
  · rintro ⟨U, _, _, _, _, _, _, hlin, _⟩
    exact hiff.mp ⟨orderedProductSolutions_mdifferentiable f g hf hg, hlin⟩
  · intro hδ
    have hcoe : UpperHalfPlane.ofComplex (z : ℂ) = z := by
      ext
      simp
    have hchart := serreCyclicityDelta_analyticOnNhd_chart a₁ a₀ b₁ b₀ upperHalfPlaneSet
      (fun _ h ↦ h) ha₁ ha₀ hb₁ hb₀
    have hδz : serreCyclicityDelta a₁ a₀ b₁ b₀ (UpperHalfPlane.ofComplex (z : ℂ)) ≠ 0 := by
      simpa only [hcoe, serreCyclicityDelta, ← hda₁, ← hdb₁] using hδ
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
      (Filter.inter_mem (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)
        ((hchart (z : ℂ) z.im_pos).continuousAt.eventually_ne hδz))
    have hUH : Metric.ball (z : ℂ) r ⊆ upperHalfPlaneSet := fun _ hw ↦ (hball hw).1
    have hδU : ∀ w ∈ Metric.ball (z : ℂ) r,
        serreCyclicityDelta a₁ a₀ b₁ b₀ (UpperHalfPlane.ofComplex w) ≠ 0 :=
      fun _ hw ↦ (hball hw).2
    have hpair : ∀ i j w, w ∈ Metric.ball (z : ℂ) r → canonicalSerreOperator k l
        a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ (f i * g j) (UpperHalfPlane.ofComplex w) = 0 := by
      intro i j w hw
      apply canonicalSerreOperator_product k l (f i) (g j) a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀
        (hf i) (hg j) ha₁ ha₀ hb₁ hb₀ (hff i) (hgg j) hda₁ hda₀ hdb₁ hdb₀
      simpa only [serreCyclicityDelta, ← hda₁, ← hdb₁] using hδU w hw
    refine ⟨Metric.ball (z : ℂ) r, Metric.isOpen_ball, (convex_ball (z : ℂ) r).isPreconnected,
      hUH, Metric.mem_ball_self hr, ?_, ?_, (hiff.mpr hδ).2, ?_⟩
    · exact fun m ↦ ((UpperHalfPlane.mdifferentiable_iff.mp
        (orderedProductSolutions_mdifferentiable f g hf hg m)).mono hUH).analyticOnNhd
          Metric.isOpen_ball
    · intro m w hw
      fin_cases m <;> first
        | simpa [orderedProductSolutions] using hpair 0 0 w hw
        | simpa [orderedProductSolutions] using hpair 1 0 w hw
        | simpa [orderedProductSolutions] using hpair 0 1 w hw
        | simpa [orderedProductSolutions] using hpair 1 1 w hw
    · intro y hy hyop
      apply existsUnique_eqOn_orderedProductLinearCombination_of_localCanonicalSerreOperator
        k l f g a₁ a₀ b₁ b₀ F G (Metric.ball (z : ℂ) r) (z : ℂ) y Metric.isOpen_ball
        (convex_ball (z : ℂ) r).isPreconnected hUH (Metric.mem_ball_self hr) hf hg
        ha₁ ha₀ hb₁ hb₀ hff hgg hF hG
        (by simpa [hcoe] using hFdet) (by simpa [hcoe] using hGdet) hδU hy
      simpa only [hda₁, hda₀, hdb₁, hdb₀] using hyop

theorem exists_eqOn_orderedProductLinearCombination_of_canonicalSerreOperator (k l : ℂ) (f g : Fin 2
    → ℍ → ℂ) (a₁ a₀ b₁ b₀ : ℍ → ℂ) (F G : ℍ → Matrix (Fin 2) (Fin 2) ℂ) (U : Set ℂ) (z₀ : ℂ) (y : ℍ
    → ℂ) (hU : IsOpen U) (hUconn : IsPreconnected U) (hUH : U ⊆ upperHalfPlaneSet) (hz₀ : z₀ ∈ U)
    (hf : ∀ i, MDiff (f i)) (hg : ∀ i, MDiff (g i)) (ha₁ : MDiff a₁) (ha₀ : MDiff a₀) (hb₁ : MDiff
    b₁) (hb₀ : MDiff b₀) (hff : ∀ i, Derivative.serreDerivative (k + 2) (Derivative.serreDerivative
    k (f i)) = -a₁ * Derivative.serreDerivative k (f i) - a₀ * f i) (hgg : ∀ i,
    Derivative.serreDerivative (l + 2) (Derivative.serreDerivative l (g i)) = -b₁ *
    Derivative.serreDerivative l (g i) - b₀ * g i) (hF : ∀ z, F z = !![f 0 z, f 1 z;
    Derivative.serreDerivative k (f 0) z, Derivative.serreDerivative k (f 1) z]) (hG : ∀ z, G z =
    !![g 0 z, g 1 z; Derivative.serreDerivative l (g 0) z, Derivative.serreDerivative l (g 1) z])
    (hFdet : (F (UpperHalfPlane.ofComplex z₀)).det ≠ 0) (hGdet : (G (UpperHalfPlane.ofComplex
    z₀)).det ≠ 0) (hδ : ∀ z ∈ U, serreCyclicityDelta a₁ a₀ b₁ b₀ (UpperHalfPlane.ofComplex z) ≠ 0)
    (hy : MDiff y) (hyop : ∀ z ∈ U, canonicalSerreOperator k l a₁ a₀ b₁ b₀
    (Derivative.serreDerivative 2 a₁) (Derivative.serreDerivative 4 a₀) (Derivative.serreDerivative
    2 b₁) (Derivative.serreDerivative 4 b₀) y (UpperHalfPlane.ofComplex z) = 0) : ∃ c, Set.EqOn (y ∘
    UpperHalfPlane.ofComplex) (fourSolutionLinearCombination c (fun m z ↦ orderedProductSolutions f
    g m (UpperHalfPlane.ofComplex z))) U := by
  obtain ⟨q, hq, _⟩ :=
    existsUnique_eqOn_orderedProductLinearCombination_of_localCanonicalSerreOperator
      k l f g a₁ a₀ b₁ b₀ F G U z₀ y hU hUconn hUH hz₀ hf hg ha₁ ha₀ hb₁ hb₀
        hff hgg hF hG hFdet hGdet hδ
        (((UpperHalfPlane.mdifferentiable_iff.mp hy).mono hUH).analyticOnNhd hU) hyop
  exact ⟨q, hq⟩
end

/-- The scalar indicial polynomial obtained from the actual limiting coefficients of the canonical
fourth-order Serre operator. -/
def canonicalSerreScalarIndicialPolynomial (K a₁ a₀ b₁ b₀ : ℂ) : Polynomial ℂ :=
  (canonicalSerreCompanionMatrix K 1
    (cuspCanonicalCoefficientRow a₁ a₀ b₁ b₀)).charpoly

/-- The cyclic scalar-to-tensor indicial bridge needs no semisimple factor eigenframes. -/
theorem canonicalSerreScalarIndicialPolynomial_eq_tensorCharpoly (k l a₁ a₀ b₁ b₀ : ℂ)
    (hδ : cyclicityDelta a₁ a₀ b₁ b₀
      (cuspSerreDerivative 2 a₁) (cuspSerreDerivative 2 b₁) ≠ 0) :
    canonicalSerreScalarIndicialPolynomial (k + l) a₁ a₀ b₁ b₀ =
      (tensorSerreEulerResidue k l a₁ a₀ b₁ b₀).charpoly := by
  rw [canonicalSerreScalarIndicialPolynomial]
  exact (tensorSerreEulerResidue_charpoly_eq_canonical k l a₁ a₀ b₁ b₀ hδ).symm

/-- On the cyclic locus, the actual canonical scalar indicial polynomial is precisely the
pairwise-sum polynomial of the two corrected factor residues. -/
theorem canonicalSerreScalarIndicialPolynomial_eq_tensorSerreIndicialPolynomial (k l a₁ a₀ b₁ b₀ :
    ℂ) (alpha beta : Fin 2 → ℂ) (F G : Matrix (Fin 2) (Fin 2) ℂ) (hδ : cyclicityDelta a₁ a₀ b₁ b₀
    (cuspSerreDerivative 2 a₁) (cuspSerreDerivative 2 b₁) ≠ 0) (hF : ∀ i,
    secondOrderSerreEulerResidue k a₁ a₀ *ᵥ F.col i = alpha i • F.col i) (hG : ∀ j,
    secondOrderSerreEulerResidue l b₁ b₀ *ᵥ G.col j = beta j • G.col j) (hFdet : F.det ≠ 0) (hGdet :
    G.det ≠ 0) : canonicalSerreScalarIndicialPolynomial (k + l) a₁ a₀ b₁ b₀ =
    tensorSerreIndicialPolynomial alpha beta := by
  rw [canonicalSerreScalarIndicialPolynomial,
    ← tensorSerreEulerResidue_charpoly_eq_canonical k l a₁ a₀ b₁ b₀ hδ]
  exact charpoly_tensorSerreEulerResidue_eq_indicialPolynomial
    k l a₁ a₀ b₁ b₀ alpha beta F G hF hG hFdet hGdet

/-- The regular part of a weight-`k` Serre derivative after removing the chosen factor `q^alpha`. -/
def shiftedSerreDerivativeRegularPart (k alpha : ℂ) (E₂q u : ℂ → ℂ) (q : ℂ) : ℂ :=
  q * deriv u q + (alpha - k * 12⁻¹ * E₂q q) * u q

/-- The regularized second-order Serre equation after removing the chosen indicial factor. -/
def shiftedSecondOrderSerreExpression (k alpha : ℂ) (E₂q a₁ a₀ u : ℂ → ℂ) (q : ℂ) : ℂ :=
  shiftedSerreDerivativeRegularPart (k + 2) alpha E₂q
      (shiftedSerreDerivativeRegularPart k alpha E₂q u) q +
    a₁ q * shiftedSerreDerivativeRegularPart k alpha E₂q u q + a₀ q * u q

/-- The scalar indicial expression of a second-order Serre equation at an ordinary cusp. -/
def secondOrderSerreIndicialValue (k a₁ a₀ alpha : ℂ) : ℂ :=
  (alpha - (k + 2) * 12⁻¹) * (alpha - k * 12⁻¹) +
    a₁ * (alpha - k * 12⁻¹) + a₀

/-- The regularized factor equation at the cusp implies its scalar indicial equation. -/
theorem secondOrderSerreIndicialValue_eq_zero_of_shiftedEquation (k alpha : ℂ) (E₂q a₁ a₀ u : ℂ → ℂ)
    (hE₂ : E₂q 0 = 1) (heq : shiftedSecondOrderSerreExpression k alpha E₂q a₁ a₀ u 0 = 0) :
    secondOrderSerreIndicialValue k (a₁ 0) (a₀ 0) alpha * u 0 = 0 := by
  dsimp [shiftedSecondOrderSerreExpression, shiftedSerreDerivativeRegularPart] at heq
  simp only [zero_mul, zero_add, hE₂, mul_one] at heq
  dsimp [secondOrderSerreIndicialValue]
  linear_combination heq

/-- The limiting Serre jet of a shifted regular factor. -/
def factorCuspSerreEigenvector (k alpha u₀ : ℂ) : Fin 2 → ℂ :=
  ![u₀, (alpha - k * 12⁻¹) * u₀]

/-- A nonzero regular constant term turns the scalar indicial equation into an eigenvector of the
corrected factor residue. -/
theorem secondOrderSerreEulerResidue_mulVec_factorCuspSerreEigenvector (k a₁ a₀ alpha u₀ : ℂ) (hu₀ :
    u₀ ≠ 0) (hind : secondOrderSerreIndicialValue k a₁ a₀ alpha * u₀ = 0) :
    secondOrderSerreEulerResidue k a₁ a₀ *ᵥ factorCuspSerreEigenvector k alpha u₀ = alpha •
    factorCuspSerreEigenvector k alpha u₀ := by
  ext i
  fin_cases i
  · simp [secondOrderSerreEulerResidue, factorCuspSerreEigenvector]
    ring
  · simp only [secondOrderSerreEulerResidue, factorCuspSerreEigenvector, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul]
    have hind' : secondOrderSerreIndicialValue k a₁ a₀ alpha = 0 :=
      (mul_eq_zero.mp hind).resolve_right hu₀
    dsimp [secondOrderSerreIndicialValue] at hind'
    simp only [Fin.mk_one, cons_val_one, cons_val_zero]
    linear_combination -u₀ * hind'

/-- The two limiting shifted factor jets, as the columns used by the tensor frame. -/
def factorCuspSerreFrame (k : ℂ) (alpha : Fin 2 → ℂ) (u : Fin 2 → ℂ → ℂ) : Matrix (Fin 2) (Fin 2) ℂ
    :=
  fun r i ↦ factorCuspSerreEigenvector k (alpha i) (u i 0) r

/-- An invertible limiting factor frame forces both regular constant terms to be nonzero. -/
theorem factorCuspSerreFrame_const_ne_zero_of_det_ne_zero (k : ℂ) (alpha : Fin 2 → ℂ) (u : Fin 2 → ℂ
    → ℂ) (hdet : (factorCuspSerreFrame k alpha u).det ≠ 0) (i : Fin 2) : u i 0 ≠ 0 := by
  intro hu
  apply hdet
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] at hu <;>
    simp [factorCuspSerreFrame, factorCuspSerreEigenvector, Matrix.det_fin_two, hu]

/-- A convergent regular factor with nonzero constant value stays nonzero near the cusp. -/
theorem eventually_ne_zero_of_eq_tsum_mul_pow (a : ℕ → ℂ) (u : ℂ → ℂ) (U : Set ℂ) (hU : U ∈ nhds (0
    : ℂ)) (hsum : ∀ z, z ∈ U → Summable (fun n ↦ a n * z ^ n)) (hu : ∀ z, z ∈ U → u z = ∑' n, a n *
    z ^ n) (hu₀ : u 0 ≠ 0) : ∀ᶠ z in nhds (0 : ℂ), u z ≠ 0 := by
  have hseries : HasFPowerSeriesAt (fun z : ℂ ↦ ∑' n, a n * z ^ n)
      (FormalMultilinearSeries.ofScalars ℂ a) 0 := by
    apply hasFPowerSeriesAt_iff.mpr
    filter_upwards [hU] with z hz
    simpa [FormalMultilinearSeries.coeff_ofScalars, zero_add, smul_eq_mul, mul_comm] using
      (hsum z hz).hasSum
  have h0 : (0 : ℂ) ∈ U := mem_of_mem_nhds hU
  have hsum₀ : (∑' n, a n * (0 : ℂ) ^ n) ≠ 0 := by
    rw [← hu 0 h0]
    exact hu₀
  filter_upwards [hseries.continuousAt.eventually_ne hsum₀, hU] with z hz hUz
  rwa [hu z hUz]

/-- Every column of a limiting shifted frame satisfies the residue eigenvector equation. -/
private theorem factorCuspSerreFrame_mulVec_of_shiftedEquation (k : ℂ) (alpha : Fin 2 → ℂ) (E₂q a₁
    a₀ : ℂ → ℂ) (u : Fin 2 → ℂ → ℂ) (hE₂ : E₂q 0 = 1) (hdet : (factorCuspSerreFrame k alpha u).det ≠
    0) (heq : ∀ i, shiftedSecondOrderSerreExpression k (alpha i) E₂q a₁ a₀ (u i) 0 = 0) (i : Fin 2)
    : secondOrderSerreEulerResidue k (a₁ 0) (a₀ 0) *ᵥ (factorCuspSerreFrame k alpha u).col i = alpha
    i • (factorCuspSerreFrame k alpha u).col i := by
  apply secondOrderSerreEulerResidue_mulVec_factorCuspSerreEigenvector
    k (a₁ 0) (a₀ 0) (alpha i) (u i 0)
    (factorCuspSerreFrame_const_ne_zero_of_det_ne_zero k alpha u hdet i)
  exact secondOrderSerreIndicialValue_eq_zero_of_shiftedEquation
    k (alpha i) E₂q a₁ a₀ (u i) hE₂ (heq i)

/-- Cauchy coefficients of two cusp power series. -/
def tensorCuspCoefficient (a b : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ m ∈ Finset.range (n + 1), a m * b (n - m)

/-- Two convergent supplied cusp expansions give the actual convergent product expansion. -/
theorem hasSum_tensorCuspCoefficient (a b : ℕ → ℂ) (q : ℂ) (ha : Summable (fun n ↦ a n * q ^ n)) (hb
    : Summable (fun n ↦ b n * q ^ n)) : HasSum (fun n ↦ tensorCuspCoefficient a b n * q ^ n) ((∑' n,
    a n * q ^ n) * (∑' n, b n * q ^ n)) := by
  have hp : Summable (fun x : ℕ × ℕ ↦
      (a x.1 * q ^ x.1) * (b x.2 * q ^ x.2)) :=
    summable_mul_of_summable_norm ha.norm hb.norm
  rw [ha.tsum_mul_tsum_eq_tsum_sum_range hb hp]
  convert (summable_sum_mul_range_of_summable_mul
    (f := fun n ↦ a n * q ^ n) (g := fun n ↦ b n * q ^ n) hp).hasSum using 1
  funext n
  rw [tensorCuspCoefficient, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro m hm
  have hmn : m + (n - m) = n := Nat.add_sub_of_le (Finset.mem_range_succ_iff.mp hm)
  have hpow : q ^ m * q ^ (n - m) = q ^ n := by rw [← pow_add, hmn]
  rw [← hpow]
  ring

/-- Actual shifted factor expansions on a common cusp domain multiply to the four ordered product
solutions there.  The functions `shiftF` and `shiftG` carry the chosen branches of the two indicial
powers; the hypotheses identify the remaining analytic factors with their convergent series.  Thus
the conclusion is about the actual functions, rather than only two unattached coefficient sequences.
-/
theorem hasSum_orderedProductSolutions_of_shifted_cusp_expansions {X : Type*} (U : Set X) (q : X →
    ℂ) (shiftF shiftG f g : Fin 2 → X → ℂ) (a b : Fin 2 → ℕ → ℂ) (ha : ∀ i z, z ∈ U → HasSum (fun n
    ↦ a i n * q z ^ n) (f i z)) (hb : ∀ j z, z ∈ U → HasSum (fun n ↦ b j n * q z ^ n) (g j z)) (m :
    Fin 4) (z : X) (hz : z ∈ U) : HasSum (fun n ↦ (shiftF (tensorLeftIndex m) z * shiftG
    (tensorRightIndex m) z) * tensorCuspCoefficient (a (tensorLeftIndex m)) (b (tensorRightIndex m))
    n * q z ^ n) (orderedProductSolutions (fun i z ↦ shiftF i z * f i z) (fun j z ↦ shiftG j z * g j
    z) m z) := by
  have h := hasSum_tensorCuspCoefficient
    (a (tensorLeftIndex m)) (b (tensorRightIndex m)) (q z)
      (ha _ z hz).summable (hb _ z hz).summable
  rw [(ha _ z hz).tsum_eq, (hb _ z hz).tsum_eq] at h
  have hs := h.const_smul
    (shiftF (tensorLeftIndex m) z * shiftG (tensorRightIndex m) z)
  fin_cases m <;>
    simpa [orderedProductSolutions, tensorLeftIndex, tensorRightIndex, smul_eq_mul,
      mul_assoc, mul_left_comm, mul_comm] using hs

/-- On a common cusp domain, actual shifted solutions of the two second-order Serre equations give
holomorphic solutions of the canonical fourth-order equation, and their coefficient convolutions
converge to those same product solutions.  Nonvanishing of `δ` is required only at the point where
the canonical equation is evaluated. -/
theorem orderedProductSolutions_cusp_regular_of_shifted_expansions (k l : ℂ) (U : Set ℍ) (q : ℍ → ℂ)
    (shiftF shiftG u v : Fin 2 → ℍ → ℂ) (a b : Fin 2 → ℕ → ℂ) (a₁ a₀ b₁ b₀ : ℍ → ℂ) (hFdiff : ∀ i,
    MDiff (fun z ↦ shiftF i z * u i z)) (hGdiff : ∀ j, MDiff (fun z ↦ shiftG j z * v j z)) (ha₁ :
    MDiff a₁) (ha₀ : MDiff a₀) (hb₁ : MDiff b₁) (hb₀ : MDiff b₀) (hFode : ∀ i,
    Derivative.serreDerivative (k + 2) (Derivative.serreDerivative k (fun z ↦ shiftF i z * u i z)) =
    -a₁ * Derivative.serreDerivative k (fun z ↦ shiftF i z * u i z) - a₀ * (fun z ↦ shiftF i z * u i
    z)) (hGode : ∀ j, Derivative.serreDerivative (l + 2) (Derivative.serreDerivative l (fun z ↦
    shiftG j z * v j z)) = -b₁ * Derivative.serreDerivative l (fun z ↦ shiftG j z * v j z) - b₀ *
    (fun z ↦ shiftG j z * v j z)) (hδ : ∀ z ∈ U, serreCyclicityDelta a₁ a₀ b₁ b₀ z ≠ 0) (ha : ∀ i z,
    z ∈ U → HasSum (fun n ↦ a i n * q z ^ n) (u i z)) (hb : ∀ j z, z ∈ U → HasSum (fun n ↦ b j n * q
    z ^ n) (v j z)) : ∀ m, MDiff (orderedProductSolutions (fun i z ↦ shiftF i z * u i z) (fun j z ↦
    shiftG j z * v j z) m) ∧ (∀ z ∈ U, canonicalSerreOperator k l a₁ a₀ b₁ b₀
    (Derivative.serreDerivative 2 a₁) (Derivative.serreDerivative 4 a₀) (Derivative.serreDerivative
    2 b₁) (Derivative.serreDerivative 4 b₀) (orderedProductSolutions (fun i z ↦ shiftF i z * u i z)
    (fun j z ↦ shiftG j z * v j z) m) z = 0) ∧ ∀ z ∈ U, HasSum (fun n ↦ (shiftF (tensorLeftIndex m)
    z * shiftG (tensorRightIndex m) z) * tensorCuspCoefficient (a (tensorLeftIndex m)) (b
    (tensorRightIndex m)) n * q z ^ n) (orderedProductSolutions (fun i z ↦ shiftF i z * u i z) (fun
    j z ↦ shiftG j z * v j z) m z) := by
  let F : Fin 2 → ℍ → ℂ := fun i z ↦ shiftF i z * u i z
  let G : Fin 2 → ℍ → ℂ := fun j z ↦ shiftG j z * v j z
  have hFm : ∀ i, MDiff (F i) := by simpa [F] using hFdiff
  have hGm : ∀ j, MDiff (G j) := by simpa [G] using hGdiff
  have hFeq : ∀ i, Derivative.serreDerivative (k + 2) (Derivative.serreDerivative k (F i)) =
      -a₁ * Derivative.serreDerivative k (F i) - a₀ * F i := by simpa [F] using hFode
  have hGeq : ∀ j, Derivative.serreDerivative (l + 2) (Derivative.serreDerivative l (G j)) =
      -b₁ * Derivative.serreDerivative l (G j) - b₀ * G j := by simpa [G] using hGode
  have hop (i j : Fin 2) (z : ℍ) (hz : z ∈ U) :
      canonicalSerreOperator k l a₁ a₀ b₁ b₀
        (Derivative.serreDerivative 2 a₁) (Derivative.serreDerivative 4 a₀)
        (Derivative.serreDerivative 2 b₁) (Derivative.serreDerivative 4 b₀) (F i * G j) z = 0 :=
    canonicalSerreOperator_product k l (F i) (G j) a₁ a₀ b₁ b₀
      (Derivative.serreDerivative 2 a₁) (Derivative.serreDerivative 4 a₀)
      (Derivative.serreDerivative 2 b₁) (Derivative.serreDerivative 4 b₀)
      (hFm i) (hGm j) ha₁ ha₀ hb₁ hb₀ (hFeq i) (hGeq j)
      (by rfl) (by rfl) (by rfl) (by rfl) z (by simpa [serreCyclicityDelta] using hδ z hz)
  intro m
  refine ⟨by simpa [F, G] using orderedProductSolutions_mdifferentiable F G hFm hGm m, ?_, ?_⟩
  · intro z hz
    fin_cases m
    · simpa [F, G, orderedProductSolutions] using hop 0 0 z hz
    · simpa [F, G, orderedProductSolutions] using hop 1 0 z hz
    · simpa [F, G, orderedProductSolutions] using hop 0 1 z hz
    · simpa [F, G, orderedProductSolutions] using hop 1 1 z hz
  · intro z hz
    exact hasSum_orderedProductSolutions_of_shifted_cusp_expansions
      U q shiftF shiftG u v a b ha hb m z hz

/-- Actual factor solutions on the upper half-plane inherit their convergent regular parts from one
common cusp coordinate.  Unlike the coefficient-only Cauchy-product lemma, this statement uses the
same regular factors in the two genuine second-order Serre equations and in the product expansion,
so the resulting sums are solutions of the canonical operator. -/
theorem orderedProductSolutions_cusp_regular_of_actual_factor_expansions (k l : ℂ) (U : Set ℍ) (q :
    ℍ → ℂ) (Uq : Set ℂ) (shiftF shiftG : Fin 2 → ℍ → ℂ) (u v : Fin 2 → ℂ → ℂ) (a b : Fin 2 → ℕ → ℂ)
    (a₁ a₀ b₁ b₀ : ℍ → ℂ) (hq : ∀ z ∈ U, q z ∈ Uq) (ha : ∀ i z, z ∈ Uq → Summable (fun n ↦ a i n * z
    ^ n)) (hb : ∀ j z, z ∈ Uq → Summable (fun n ↦ b j n * z ^ n)) (hua : ∀ i z, z ∈ Uq → u i z = ∑'
    n, a i n * z ^ n) (hvb : ∀ j z, z ∈ Uq → v j z = ∑' n, b j n * z ^ n) (hFdiff : ∀ i, MDiff (fun
    z ↦ shiftF i z * u i (q z))) (hGdiff : ∀ j, MDiff (fun z ↦ shiftG j z * v j (q z))) (ha₁ : MDiff
    a₁) (ha₀ : MDiff a₀) (hb₁ : MDiff b₁) (hb₀ : MDiff b₀) (hFode : ∀ i, Derivative.serreDerivative
    (k + 2) (Derivative.serreDerivative k (fun z ↦ shiftF i z * u i (q z))) = -a₁ *
    Derivative.serreDerivative k (fun z ↦ shiftF i z * u i (q z)) - a₀ * (fun z ↦ shiftF i z * u i
    (q z))) (hGode : ∀ j, Derivative.serreDerivative (l + 2) (Derivative.serreDerivative l (fun z ↦
    shiftG j z * v j (q z))) = -b₁ * Derivative.serreDerivative l (fun z ↦ shiftG j z * v j (q z)) -
    b₀ * (fun z ↦ shiftG j z * v j (q z))) (hδ : ∀ z ∈ U, serreCyclicityDelta a₁ a₀ b₁ b₀ z ≠ 0) : ∀
    m, MDiff (orderedProductSolutions (fun i z ↦ shiftF i z * u i (q z)) (fun j z ↦ shiftG j z * v j
    (q z)) m) ∧ (∀ z ∈ U, canonicalSerreOperator k l a₁ a₀ b₁ b₀ (Derivative.serreDerivative 2 a₁)
    (Derivative.serreDerivative 4 a₀) (Derivative.serreDerivative 2 b₁) (Derivative.serreDerivative
    4 b₀) (orderedProductSolutions (fun i z ↦ shiftF i z * u i (q z)) (fun j z ↦ shiftG j z * v j (q
    z)) m) z = 0) ∧ ∀ z ∈ U, HasSum (fun n ↦ (shiftF (tensorLeftIndex m) z * shiftG
    (tensorRightIndex m) z) * tensorCuspCoefficient (a (tensorLeftIndex m)) (b (tensorRightIndex m))
    n * q z ^ n) (orderedProductSolutions (fun i z ↦ shiftF i z * u i (q z)) (fun j z ↦ shiftG j z *
    v j (q z)) m z) := by
  have haU (i : Fin 2) (z : ℍ) (hz : z ∈ U) :
      HasSum (fun n ↦ a i n * q z ^ n) (u i (q z)) := by
    rw [hua i (q z) (hq z hz)]
    exact (ha i (q z) (hq z hz)).hasSum
  have hbU (j : Fin 2) (z : ℍ) (hz : z ∈ U) :
      HasSum (fun n ↦ b j n * q z ^ n) (v j (q z)) := by
    rw [hvb j (q z) (hq z hz)]
    exact (hb j (q z) (hq z hz)).hasSum
  exact orderedProductSolutions_cusp_regular_of_shifted_expansions
    k l U q shiftF shiftG (fun i z ↦ u i (q z)) (fun j z ↦ v j (q z))
      a b a₁ a₀ b₁ b₀ hFdiff hGdiff ha₁ ha₀ hb₁ hb₀ hFode hGode hδ haU hbU

/-- Regularized factor equations, their actual convergent series, and invertible limiting jets
identify the canonical scalar indicial polynomial and show that every regular factor is nonzero near
the cusp.  The complete endpoint below combines this result with the upper-half-plane equations and
their actual Cauchy products. -/
theorem actualShiftedFactorSolutions_indicialPolynomial_and_eventually_ne_zero (k l : ℂ) (alpha beta
    : Fin 2 → ℂ) (E₂q a₁ a₀ b₁ b₀ : ℂ → ℂ) (u v : Fin 2 → ℂ → ℂ) (a b : Fin 2 → ℕ → ℂ) (U : Set ℂ)
    (hU : U ∈ nhds (0 : ℂ)) (hE₂ : E₂q 0 = 1) (hfu : ∀ i, shiftedSecondOrderSerreExpression k (alpha
    i) E₂q a₁ a₀ (u i) 0 = 0) (hgv : ∀ j, shiftedSecondOrderSerreExpression l (beta j) E₂q b₁ b₀ (v
    j) 0 = 0) (hFdet : (factorCuspSerreFrame k alpha u).det ≠ 0) (hGdet : (factorCuspSerreFrame l
    beta v).det ≠ 0) (hδ : cyclicityDelta (a₁ 0) (a₀ 0) (b₁ 0) (b₀ 0) (cuspSerreDerivative 2 (a₁ 0))
    (cuspSerreDerivative 2 (b₁ 0)) ≠ 0) (ha : ∀ i z, z ∈ U → Summable (fun n ↦ a i n * z ^ n)) (hb :
    ∀ j z, z ∈ U → Summable (fun n ↦ b j n * z ^ n)) (hua : ∀ i z, z ∈ U → u i z = ∑' n, a i n * z ^
    n) (hvb : ∀ j z, z ∈ U → v j z = ∑' n, b j n * z ^ n) : canonicalSerreScalarIndicialPolynomial
    (k + l) (a₁ 0) (a₀ 0) (b₁ 0) (b₀ 0) = tensorSerreIndicialPolynomial alpha beta ∧ (∀ i, ∀ᶠ z in
    nhds (0 : ℂ), u i z ≠ 0) ∧ ∀ j, ∀ᶠ z in nhds (0 : ℂ), v j z ≠ 0 := by
  have hF := factorCuspSerreFrame_mulVec_of_shiftedEquation
    k alpha E₂q a₁ a₀ u hE₂ hFdet hfu
  have hG := factorCuspSerreFrame_mulVec_of_shiftedEquation
    l beta E₂q b₁ b₀ v hE₂ hGdet hgv
  refine ⟨canonicalSerreScalarIndicialPolynomial_eq_tensorSerreIndicialPolynomial
      k l (a₁ 0) (a₀ 0) (b₁ 0) (b₀ 0) alpha beta
      (factorCuspSerreFrame k alpha u) (factorCuspSerreFrame l beta v)
      hδ hF hG hFdet hGdet, ?_, ?_⟩
  · exact fun i ↦ eventually_ne_zero_of_eq_tsum_mul_pow
      (a i) (u i) U hU (ha i) (hua i)
        (factorCuspSerreFrame_const_ne_zero_of_det_ne_zero k alpha u hFdet i)
  · exact fun j ↦ eventually_ne_zero_of_eq_tsum_mul_pow
      (b j) (v j) U hU (hb j) (hvb j)
        (factorCuspSerreFrame_const_ne_zero_of_det_ne_zero l beta v hGdet j)

/-- The complete cusp endpoint keeps the limiting residues, the indicial polynomial, the full factor
equations, and the actual convergent products in one statement.  The same regular factors occur in
the limiting frames and in the upper-half-plane solutions.  Nonvanishing of the actual obstruction
near the cusp is derived from convergence to its nonzero limiting value. -/
theorem actualShiftedFactorSolutions_cuspTensorSpectrum_and_expansions (k l : ℂ) (alpha beta : Fin 2
    → ℂ) (E₂q a₁q a₀q b₁q b₀q : ℂ → ℂ) (cusp : Filter ℍ) (q : ℍ → ℂ) (Uq : Set ℂ) (shiftF shiftG :
    Fin 2 → ℍ → ℂ) (u v : Fin 2 → ℂ → ℂ) (a b : Fin 2 → ℕ → ℂ) (a₁ a₀ b₁ b₀ : ℍ → ℂ) (hUq : Uq ∈
    nhds (0 : ℂ)) (hq : Filter.Tendsto q cusp (nhds 0)) (hE₂ : E₂q 0 = 1) (hfu : ∀ i,
    shiftedSecondOrderSerreExpression k (alpha i) E₂q a₁q a₀q (u i) 0 = 0) (hgv : ∀ j,
    shiftedSecondOrderSerreExpression l (beta j) E₂q b₁q b₀q (v j) 0 = 0) (hFdet :
    (factorCuspSerreFrame k alpha u).det ≠ 0) (hGdet : (factorCuspSerreFrame l beta v).det ≠ 0) (hδ₀
    : cyclicityDelta (a₁q 0) (a₀q 0) (b₁q 0) (b₀q 0) (cuspSerreDerivative 2 (a₁q 0))
    (cuspSerreDerivative 2 (b₁q 0)) ≠ 0) (ha : ∀ i z, z ∈ Uq → Summable (fun n ↦ a i n * z ^ n)) (hb
    : ∀ j z, z ∈ Uq → Summable (fun n ↦ b j n * z ^ n)) (hua : ∀ i z, z ∈ Uq → u i z = ∑' n, a i n *
    z ^ n) (hvb : ∀ j z, z ∈ Uq → v j z = ∑' n, b j n * z ^ n) (hFdiff : ∀ i, MDiff (fun z ↦ shiftF
    i z * u i (q z))) (hGdiff : ∀ j, MDiff (fun z ↦ shiftG j z * v j (q z))) (ha₁ : MDiff a₁) (ha₀ :
    MDiff a₀) (hb₁ : MDiff b₁) (hb₀ : MDiff b₀) (hFode : ∀ i, Derivative.serreDerivative (k + 2)
    (Derivative.serreDerivative k (fun z ↦ shiftF i z * u i (q z))) = -a₁ *
    Derivative.serreDerivative k (fun z ↦ shiftF i z * u i (q z)) - a₀ * (fun z ↦ shiftF i z * u i
    (q z))) (hGode : ∀ j, Derivative.serreDerivative (l + 2) (Derivative.serreDerivative l (fun z ↦
    shiftG j z * v j (q z))) = -b₁ * Derivative.serreDerivative l (fun z ↦ shiftG j z * v j (q z)) -
    b₀ * (fun z ↦ shiftG j z * v j (q z))) (hδlim : Filter.Tendsto (serreCyclicityDelta a₁ a₀ b₁ b₀)
    cusp (nhds (cyclicityDelta (a₁q 0) (a₀q 0) (b₁q 0) (b₀q 0) (cuspSerreDerivative 2 (a₁q 0))
    (cuspSerreDerivative 2 (b₁q 0))))) : secondOrderSerreEulerResidueAt (E₂q 0) k (a₁q 0) (a₀q 0) =
    secondOrderSerreEulerResidue k (a₁q 0) (a₀q 0) ∧ secondOrderSerreEulerResidueAt (E₂q 0) l (b₁q
    0) (b₀q 0) = secondOrderSerreEulerResidue l (b₁q 0) (b₀q 0) ∧ tensorSerreEulerResidueAt (E₂q 0)
    k l (a₁q 0) (a₀q 0) (b₁q 0) (b₀q 0) = tensorSerreEulerResidue k l (a₁q 0) (a₀q 0) (b₁q 0) (b₀q
    0) ∧ (cuspCyclicMatrix (a₁q 0) (a₀q 0) (b₁q 0) (b₀q 0) * tensorJetFrame (factorCuspSerreFrame k
    alpha u) (factorCuspSerreFrame l beta v)).Nonsingular ∧ canonicalSerreScalarIndicialPolynomial
    (k + l) (a₁q 0) (a₀q 0) (b₁q 0) (b₀q 0) = tensorSerreIndicialPolynomial alpha beta ∧ (∀ i, ∀ᶠ z
    in nhds (0 : ℂ), u i z ≠ 0) ∧ (∀ j, ∀ᶠ z in nhds (0 : ℂ), v j z ≠ 0) ∧ ∀ m, MDiff
    (orderedProductSolutions (fun i z ↦ shiftF i z * u i (q z)) (fun j z ↦ shiftG j z * v j (q z))
    m) ∧ ∀ᶠ z in cusp, canonicalSerreOperator k l a₁ a₀ b₁ b₀ (Derivative.serreDerivative 2 a₁)
    (Derivative.serreDerivative 4 a₀) (Derivative.serreDerivative 2 b₁) (Derivative.serreDerivative
    4 b₀) (orderedProductSolutions (fun i z ↦ shiftF i z * u i (q z)) (fun j z ↦ shiftG j z * v j (q
    z)) m) z = 0 ∧ HasSum (fun n ↦ (shiftF (tensorLeftIndex m) z * shiftG (tensorRightIndex m) z) *
    tensorCuspCoefficient (a (tensorLeftIndex m)) (b (tensorRightIndex m)) n * q z ^ n)
    (orderedProductSolutions (fun i z ↦ shiftF i z * u i (q z)) (fun j z ↦ shiftG j z * v j (q z)) m
    z) := by
  obtain ⟨hpoly, hu, hv⟩ :=
    actualShiftedFactorSolutions_indicialPolynomial_and_eventually_ne_zero
      k l alpha beta E₂q a₁q a₀q b₁q b₀q u v a b Uq hUq hE₂
        hfu hgv hFdet hGdet hδ₀ ha hb hua hvb
  have hcyclic : (cuspCyclicMatrix (a₁q 0) (a₀q 0) (b₁q 0) (b₀q 0) *
      tensorJetFrame (factorCuspSerreFrame k alpha u)
        (factorCuspSerreFrame l beta v)).Nonsingular := by
    rw [Matrix.nonsingular_iff_det_ne_zero, cuspCyclicMatrix,
      det_cyclicMatrix_mul_tensorJetFrame]
    exact mul_ne_zero (mul_ne_zero hδ₀ (pow_ne_zero 2 hFdet)) (pow_ne_zero 2 hGdet)
  have hqU : ∀ᶠ z in cusp, q z ∈ Uq := hq hUq
  have hδne : ∀ᶠ z in cusp, serreCyclicityDelta a₁ a₀ b₁ b₀ z ≠ 0 :=
    hδlim.eventually_ne hδ₀
  let W := {z | q z ∈ Uq ∧ serreCyclicityDelta a₁ a₀ b₁ b₀ z ≠ 0}
  have hW : W ∈ cusp := by
    filter_upwards [hqU, hδne] with z hz hδz
    exact ⟨hz, hδz⟩
  have hactual := orderedProductSolutions_cusp_regular_of_actual_factor_expansions
    k l W q Uq shiftF shiftG u v a b a₁ a₀ b₁ b₀ (fun z hz ↦ hz.1)
      ha hb hua hvb hFdiff hGdiff ha₁ ha₀ hb₁ hb₀ hFode hGode (fun z hz ↦ hz.2)
  refine ⟨by simpa only [hE₂] using (secondOrderSerreEulerResidueAt_one
      k (a₁q 0) (a₀q 0)),
    by simpa only [hE₂] using (secondOrderSerreEulerResidueAt_one l (b₁q 0) (b₀q 0)),
    by simpa only [hE₂] using (tensorSerreEulerResidueAt_one
      k l (a₁q 0) (a₀q 0) (b₁q 0) (b₀q 0)),
    hcyclic, hpoly, hu, hv, fun m ↦
      ⟨(hactual m).1, by
        filter_upwards [hW] with z hz
        exact ⟨(hactual m).2.1 z hz, (hactual m).2.2 z hz⟩⟩⟩

/-- The corrected spectral and Cauchy-product components of the cusp calculation.  The spectrum uses
the ordinary Euler residues (including the Serre weight corrections), and its characteristic
polynomial is the scalar canonical indicial polynomial.  The final `HasSum` field is deliberately
only the algebraic Cauchy-product lemma; the analytic cusp endpoint must add the connection to
actual shifted factor solutions on their common domain. -/
theorem cuspTensorSpectrum_and_expansions (k l : ℂ) (alpha beta : Fin 2 → ℂ) (a b : Fin 2 → ℕ → ℂ)
    (q : ℂ) (a₁₀ a₀₀ b₁₀ b₀₀ : ℂ) (F G : Matrix (Fin 2) (Fin 2) ℂ) (hδ₀ : cyclicityDelta a₁₀ a₀₀ b₁₀
    b₀₀ (cuspSerreDerivative 2 a₁₀) (cuspSerreDerivative 2 b₁₀) ≠ 0) (hF : ∀ i,
    secondOrderSerreEulerResidue k a₁₀ a₀₀ *ᵥ F.col i = alpha i • F.col i) (hG : ∀ j,
    secondOrderSerreEulerResidue l b₁₀ b₀₀ *ᵥ G.col j = beta j • G.col j) (hFdet : F.det ≠ 0) (hGdet
    : G.det ≠ 0) (ha : ∀ i, Summable (fun n ↦ a i n * q ^ n)) (hb : ∀ j, Summable (fun n ↦ b j n * q
    ^ n)) : (tensorSerreEulerResidue k l a₁₀ a₀₀ b₁₀ b₀₀).charpoly = (canonicalSerreCompanionMatrix
    (k + l) 1 (cuspCanonicalCoefficientRow a₁₀ a₀₀ b₁₀ b₀₀)).charpoly ∧ (tensorJetFrame F
    G).Nonsingular ∧ (∀ m, tensorSerreEulerResidue k l a₁₀ a₀₀ b₁₀ b₀₀ *ᵥ (tensorJetFrame F G).col m
    = tensorIndicialSpectrum alpha beta m • (tensorJetFrame F G).col m) ∧ tensorIndicialMultiset
    alpha beta = [alpha 0 + beta 0, alpha 1 + beta 0, alpha 0 + beta 1, alpha 1 + beta 1] ∧ ∀ m,
    HasSum (fun n ↦ tensorCuspCoefficient (a (tensorLeftIndex m)) (b (tensorRightIndex m)) n * q ^
    n) ((∑' n, a (tensorLeftIndex m) n * q ^ n) * (∑' n, b (tensorRightIndex m) n * q ^ n)) := by
  have hchar := tensorSerreEulerResidue_charpoly_eq_canonical
    k l a₁₀ a₀₀ b₁₀ b₀₀ hδ₀
  obtain ⟨hFG, heig, hspec⟩ := tensorSerreEulerEigenbasis_and_spectrum
    k l a₁₀ a₀₀ b₁₀ b₀₀ alpha beta F G hF hG hFdet hGdet
  refine ⟨hchar, hFG, heig, hspec, ?_⟩
  intro m
  exact hasSum_tensorCuspCoefficient _ _ q (ha _) (hb _)

end TauCeti.BinaryTensorCyclicity
