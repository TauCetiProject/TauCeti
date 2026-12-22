/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Terry.ExteriorSystem
public import Mathlib.NumberTheory.ModularForms.Derivative

/-!
# Actual exterior-power systems for graded covariant jets

This module connects the exterior algebra to actual changing-weight Serre jets, first-order ODE
uniqueness, graded slash laws, and normally convergent cusp expansions.
-/

public noncomputable section

open Finset Matrix
open UpperHalfPlane Real Complex
open scoped BigOperators Manifold

namespace TauCeti

/-- A function-valued first-order system, stated pointwise so it can be used both for the ordinary
complex derivative and for the weight-indexed covariant derivative. -/
public structure IsFirstOrderSystem {X : Type*} [CommRing R] (D : (X → R) → X → R)
    (A : X → Matrix (Fin s) (Fin s) R) (v : Fin s → X → R) : Prop where
  equation : ∀ x i, D (v i) x = ∑ j, A x i j * v j x

/-- The coordinate minors of `r` solution columns. -/
public def solutionMinor [CommRing R] (v : Fin s → Fin r → X → R)
    (I : ExteriorIndex s r) (x : X) : R :=
  (of fun i j ↦ v (I.orderEmb i) j x).det

/-- The same solution minor as an element of the pointwise function ring.  This formulation lets a
ring derivation act on the determinant without introducing an unjustified pointwise derivative. -/
public def solutionMinorFunction [CommRing R] (v : Fin s → Fin r → X → R)
    (I : ExteriorIndex s r) : X → R :=
  (of fun i j ↦ v (I.orderEmb i) j).det

/-- Evaluating a solution-minor function agrees with taking the corresponding pointwise minor. -/
@[simp]
public theorem solutionMinorFunction_apply [CommRing R] (v : Fin s → Fin r → X → R)
    (I : ExteriorIndex s r) (x : X) :
    solutionMinorFunction v I x = solutionMinor v I x := by
  rw [solutionMinorFunction, solutionMinor]
  change (Pi.evalRingHom (fun _ : X ↦ R) x)
      (of fun i j ↦ v (I.orderEmb i) j).det = _
  rw [RingHom.map_det]
  congr 1

/-- A first-order system over a differential function ring. -/
public structure IsDerivationSystem [CommRing R] (D : Derivation ℤ (X → R) (X → R))
    (A : Matrix (Fin s) (Fin s) (X → R)) (v : Fin s → X → R) : Prop where
  equation : ∀ i, D (v i) = ∑ l, A i l * v l

/-- Before sorting replacement rows, Leibniz's determinant rule already gives the exact derivative
of every actual solution minor as a sum of one-column replacements. -/
public theorem derivation_solutionMinorFunction [CommRing R]
    (D : Derivation ℤ (X → R) (X → R)) (A : Matrix (Fin s) (Fin s) (X → R))
    (v : Fin s → Fin r → X → R) (hv : ∀ q, IsDerivationSystem D A (fun i ↦ v i q))
    (I : ExteriorIndex s r) :
    D (solutionMinorFunction v I) =
      ∑ q, ((of fun i j ↦ v (I.orderEmb i) j).updateCol q
        (fun i ↦ ∑ l, A (I.orderEmb i) l * v l q)).det := by
  unfold solutionMinorFunction
  calc
    D (of fun i j ↦ v (I.orderEmb i) j).det =
        ∑ q, ((of fun i j ↦ v (I.orderEmb i) j).updateCol q
          (fun i ↦ D (v (I.orderEmb i) q))).det :=
      Derivation.det D _
    _ = _ := by
      apply sum_congr rfl
      intro q _
      congr 2
      funext i
      exact (hv q).equation (I.orderEmb i)

/-- The same derivative formula in row orientation, with the ambient jet sum explicit.
This is the precise bridge from actual solution columns to signed subset replacements. -/
public theorem derivation_solutionMinorFunction_rows [CommRing R]
    (D : Derivation ℤ (X → R) (X → R)) (A : Matrix (Fin s) (Fin s) (X → R))
    (v : Fin s → Fin r → X → R) (hv : ∀ q, IsDerivationSystem D A (fun i ↦ v i q))
    (I : ExteriorIndex s r) :
    D (solutionMinorFunction v I) =
      ∑ p : Fin r, ((of fun i q ↦ v (I.orderEmb i) q).updateRow p
        (fun q ↦ ∑ l : Fin s, A (I.orderEmb p) l * v l q)).det := by
  unfold solutionMinorFunction
  calc
    D (of fun i q ↦ v (I.orderEmb i) q).det =
        ∑ p : Fin r, ((of fun i q ↦ v (I.orderEmb i) q).updateRow p
          (fun q ↦ D (v (I.orderEmb p) q))).det :=
      Derivation.det_updateRow D _
    _ = _ := by
      apply sum_congr rfl
      intro p _
      congr 2
      funext q
      exact (hv q).equation (I.orderEmb p)

/-- Fully expand the row derivative into one determinant for each replaced ambient jet index. -/
public theorem derivation_solutionMinorFunction_rows_expanded [CommRing R]
    (D : Derivation ℤ (X → R) (X → R)) (A : Matrix (Fin s) (Fin s) (X → R))
    (v : Fin s → Fin r → X → R) (hv : ∀ q, IsDerivationSystem D A (fun i ↦ v i q))
    (I : ExteriorIndex s r) :
    D (solutionMinorFunction v I) =
      ∑ p : Fin r, ∑ l : Fin s, A (I.orderEmb p) l *
        ((of fun i q ↦ v (I.orderEmb i) q).updateRow p (fun q ↦ v l q)).det := by
  calc
    D (solutionMinorFunction v I) =
        ∑ p : Fin r, ((of fun i q ↦ v (I.orderEmb i) q).updateRow p
          (fun q ↦ ∑ l : Fin s, A (I.orderEmb p) l * v l q)).det :=
      derivation_solutionMinorFunction_rows D A v hv I
    _ = _ := by
      apply sum_congr rfl
      intro p _
      exact det_updateRow_fintype_sum_smul
        (of fun i q ↦ v (I.orderEmb i) q) p (fun l ↦ A (I.orderEmb p) l) (fun l q ↦ v l q)

/-- A replacement by an index already present in another row has zero determinant. -/
public theorem solutionMinor_updateRow_repeated [CommRing R]
    (v : Fin s → Fin r → X → R) (I : ExteriorIndex s r) (p : Fin r) (l : Fin s)
    (hl : l ∈ erase I.val (I.orderEmb p)) :
    ((of fun i q ↦ v (I.orderEmb i) q).updateRow p (fun q ↦ v l q)).det = 0 := by
  have hlI : l ∈ I.val := mem_of_mem_erase hl
  have hlrange : l ∈ Set.range I.orderEmb := by
    rw [ExteriorIndex.orderEmb, Finset.range_orderEmbOfFin]
    exact hlI
  obtain ⟨p', hp'⟩ := hlrange
  have hne : p' ≠ p := by
    intro _h
    subst p'
    exact (Finset.notMem_erase (I.orderEmb p) I.val) (hp' ▸ hl)
  apply Matrix.det_zero_of_row_eq hne
  funext q
  simp [Matrix.updateRow_ne hne, hp']

/-- Every actual solution minor satisfies the full alternating replacement equation.  Repeated
indices are displayed as zero terms; every other term is the canonically sorted replacement
minor with the explicit position sign. -/
public theorem derivation_solutionMinorFunction_replacements [CommRing R]
    (D : Derivation ℤ (X → R) (X → R))
    (A : Matrix (Fin s) (Fin s) (X → R))
    (v : Fin s → Fin (n + 1) → X → R)
    (hv : ∀ q, IsDerivationSystem D A (fun i ↦ v i q))
    (I : ExteriorIndex s (n + 1)) :
    D (solutionMinorFunction v I) =
      ∑ p : Fin (n + 1), ∑ l : Fin s,
        if hl : l ∈ erase I.val (I.orderEmb p) then 0 else
          A (I.orderEmb p) l *
            (exteriorReplacementSign I.val (I.orderEmb p) l : X → R) *
              solutionMinorFunction v
                (exteriorReplacementIndex I (I.orderEmb p) l (I.orderEmb_mem p) hl) := by
  rw [derivation_solutionMinorFunction_rows_expanded D A v hv I]
  apply sum_congr rfl
  intro p _
  apply sum_congr rfl
  intro l _
  by_cases hl : l ∈ erase I.val (I.orderEmb p)
  · rw [dite_eq_left hl, solutionMinor_updateRow_repeated v I p l hl]
    simp
  · rw [dite_eq_right hl, solutionMinor_updateRow_eq_replacementSign v I p l hl]
    unfold solutionMinorFunction
    ring

/-- The actual solution minors form a solution of the induced exterior-power first-order
system.  Both sides use canonical subset coordinates, so no auxiliary enumeration is hidden. -/
public theorem derivation_solutionMinorFunction_exteriorSystem [CommRing R]
    (D : Derivation ℤ (X → R) (X → R))
    (A : Matrix (Fin s) (Fin s) (X → R))
    (v : Fin s → Fin (n + 1) → X → R)
    (hv : ∀ q, IsDerivationSystem D A (fun i ↦ v i q))
    (I : ExteriorIndex s (n + 1)) :
    D (solutionMinorFunction v I) =
      ∑ J, exteriorSystemMatrix A I J * solutionMinorFunction v J := by
  rw [derivation_solutionMinorFunction_replacements D A v hv I]
  rw [exteriorSystemMatrix_mul]
  rw [← sum_orderEmb I]
  apply sum_congr rfl
  intro p _
  apply sum_congr rfl
  intro l _
  have hj := I.orderEmb_mem p
  rw [dite_eq_left hj]
  by_cases hl : l ∈ erase I.val (I.orderEmb p)
  · simp [hl]
  · rw [dite_eq_right hl, dite_eq_right hl]
    ring

/-! ### Actual changing-weight Serre jets -/

/-- The subring of holomorphic functions on the upper half-plane.  The normalized derivative is
a derivation on this subring; it is deliberately not asserted to be a derivation on all
functions. -/
@[expose] public def upperHalfPlaneMDiffSubring : Subring (ℍ → ℂ) where
  carrier := {f | MDiff f}
  zero_mem' := mdifferentiable_const
  one_mem' := mdifferentiable_const
  add_mem' hf hg := hf.add hg
  neg_mem' hf := hf.neg
  mul_mem' hf hg := hf.mul hg

/-- A holomorphic function on the upper half-plane, with its pointwise ring structure. -/
public abbrev UpperHalfPlaneMDiff := upperHalfPlaneMDiffSubring

/-- The additive normalized derivative on holomorphic functions. -/
@[expose] public noncomputable def normalizedDerivMDiffAddHom :
    UpperHalfPlaneMDiff →+ UpperHalfPlaneMDiff where
  toFun f := ⟨Derivative.normalizedDerivOfComplex f,
    Derivative.normalizedDerivOfComplex_mdifferentiable f.property⟩
  map_zero' := by
    apply Subtype.ext
    exact Derivative.normalizedDerivOfComplex_const 0
  map_add' f g := Subtype.ext (Derivative.normalizedDerivOfComplex_add f g f.property g.property)

/-- The normalized derivative, restricted to holomorphic functions. -/
@[expose] public noncomputable def normalizedDerivMDiff :
    Derivation ℤ UpperHalfPlaneMDiff UpperHalfPlaneMDiff where
  toFun := normalizedDerivMDiffAddHom
  map_add' := normalizedDerivMDiffAddHom.map_add
  map_smul' n f := normalizedDerivMDiffAddHom.map_zsmul n f
  map_one_eq_zero' := by
    apply Subtype.ext
    exact Derivative.normalizedDerivOfComplex_const 1
  leibniz' f g := by
    apply Subtype.ext
    change Derivative.normalizedDerivOfComplex ((f : ℍ → ℂ) * (g : ℍ → ℂ)) =
      (f : ℍ → ℂ) * Derivative.normalizedDerivOfComplex g +
        (g : ℍ → ℂ) * Derivative.normalizedDerivOfComplex f
    rw [Derivative.normalizedDerivOfComplex_mul f g f.property g.property]
    ring

/-- The weight-`k` Serre derivative as an operation on holomorphic functions. -/
@[expose] public noncomputable def serreDerivativeMDiff (k : ℂ) (f : UpperHalfPlaneMDiff) :
    UpperHalfPlaneMDiff :=
  ⟨Derivative.serreDerivative k f,
    Derivative.serreDerivative_mdifferentiable k
      (show MDiff (f : ℍ → ℂ) from f.property)⟩

/-- Pointwise formula for the Serre derivative on the holomorphic-function subring. -/
@[simp]
public theorem serreDerivativeMDiff_apply (k : ℂ) (f : UpperHalfPlaneMDiff) (z : ℍ) :
    (serreDerivativeMDiff k f : ℍ → ℂ) z =
      (normalizedDerivMDiff f : ℍ → ℂ) z -
        k * 12⁻¹ * EisensteinSeries.E2 z * (f : ℍ → ℂ) z := by
  change Derivative.serreDerivative k (f : ℍ → ℂ) z =
    Derivative.normalizedDerivOfComplex (f : ℍ → ℂ) z -
      k * 12⁻¹ * EisensteinSeries.E2 z * (f : ℍ → ℂ) z
  exact Derivative.serreDerivative_apply k f z

/-- Successive changing-weight Serre derivatives of a holomorphic function. -/
@[expose] public noncomputable def serreJet (k : ℤ) (y : UpperHalfPlaneMDiff) :
    ℕ → UpperHalfPlaneMDiff
  | 0 => y
  | n + 1 => serreDerivativeMDiff (k + 2 * (n : ℤ) : ℤ) (serreJet k y n)

/-- The zeroth changing-weight Serre jet is the original function. -/
@[simp]
public theorem serreJet_zero (k : ℤ) (y : UpperHalfPlaneMDiff) : serreJet k y 0 = y := rfl

/-- The successor jet applies the Serre derivative at the successively shifted weight. -/
@[simp]
public theorem serreJet_succ (k : ℤ) (y : UpperHalfPlaneMDiff) (n : ℕ) :
    serreJet k y (n + 1) =
      serreDerivativeMDiff (k + 2 * (n : ℤ) : ℤ) (serreJet k y n) := rfl

/-- A holomorphic solution of a monic order-`s+1` Serre MLDE.  Its coefficients have already
been supplied as actual holomorphic functions; the equation itself, rather than an assumed
first-order jet system, is the only differential hypothesis. -/
public structure IsMonicSerreMLDESolution (k : ℤ)
    (b : Fin (s + 1) → UpperHalfPlaneMDiff) (y : UpperHalfPlaneMDiff) : Prop where
  equation :
    serreDerivativeMDiff (k + 2 * (s : ℤ) : ℤ) (serreJet k y s) =
      -∑ l, b l * serreJet k y l.val

/-- The actual covariant jet tuple attached to a holomorphic function. -/
public noncomputable def serreJetVector (k : ℤ) (y : UpperHalfPlaneMDiff) :
    Fin (s + 1) → UpperHalfPlaneMDiff := fun j => serreJet k y j.val

/-- A monic Serre MLDE gives the weighted first-order companion equation for its actual
changing-weight jet tuple. -/
public theorem IsMonicSerreMLDESolution.serreJetVector_equation
    {k : ℤ} {b : Fin (s + 1) → UpperHalfPlaneMDiff} {y : UpperHalfPlaneMDiff}
    (hy : IsMonicSerreMLDESolution k b y) (j : Fin (s + 1)) :
    serreDerivativeMDiff (k + 2 * (j.val : ℤ) : ℤ) (serreJetVector k y j) =
      ∑ l, covariantCompanionMatrix b j l * serreJetVector k y l := by
  by_cases hj : j.val + 1 < s + 1
  · simp [serreJetVector, covariantCompanionMatrix, hj, serreJet_succ]
  · have hjval : j.val = s := by omega
    have _hjlast : j = Fin.last s := Fin.ext (by simpa using hjval)
    subst j
    simpa [serreJetVector, covariantCompanionMatrix] using hy.equation

/-- A solution minor formed directly in an arbitrary differential ring. -/
public def solutionMinorRing [CommRing S] (v : Fin s → Fin r → S)
    (I : ExteriorIndex s r) : S :=
  (of fun i q => v (I.orderEmb i) q).det

/-- The ambient first-order system for columns over a differential ring. -/
public structure IsDerivationSystemRing [CommRing S] (D : Derivation ℤ S S)
    (A : Matrix (Fin s) (Fin s) S) (v : Fin s → S) : Prop where
  equation : ∀ i, D (v i) = ∑ l, A i l * v l

/-- Minors of actual solution columns over a differential ring satisfy the induced exterior
system.  This is the ring-level form used below for holomorphic Serre jets. -/
public theorem derivation_solutionMinorRing_exteriorSystem [CommRing S]
    (D : Derivation ℤ S S) (A : Matrix (Fin s) (Fin s) S)
    (v : Fin s → Fin (n + 1) → S)
    (hv : ∀ q, IsDerivationSystemRing D A (fun i => v i q))
    (I : ExteriorIndex s (n + 1)) :
    D (solutionMinorRing v I) =
      ∑ J, exteriorSystemMatrix A I J * solutionMinorRing v J := by
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) S := of fun i q => v (I.orderEmb i) q
  have hrows :
      D M.det = ∑ p : Fin (n + 1), ∑ l : Fin s, A (I.orderEmb p) l *
        (M.updateRow p fun q => v l q).det := by
    rw [Derivation.det_updateRow]
    apply sum_congr rfl
    intro p _
    have hrow : (fun q => D (M p q)) = fun q => ∑ l, A (I.orderEmb p) l * v l q := by
      funext q
      exact (hv q).equation (I.orderEmb p)
    rw [hrow]
    exact det_updateRow_fintype_sum_smul M p (fun l => A (I.orderEmb p) l) (fun l q => v l q)
  rw [solutionMinorRing, hrows, exteriorSystemMatrix_mul, ← sum_orderEmb I]
  apply sum_congr rfl
  intro p _
  apply sum_congr rfl
  intro l _
  have hj := I.orderEmb_mem p
  rw [dite_eq_left hj]
  by_cases hl : l ∈ erase I.val (I.orderEmb p)
  · rw [dite_eq_left hl]
    have hlI : l ∈ I.val := mem_of_mem_erase hl
    have hlrange : l ∈ Set.range I.orderEmb := by
      rw [ExteriorIndex.orderEmb, Finset.range_orderEmbOfFin]
      exact hlI
    obtain ⟨p', hp'⟩ := hlrange
    have hne : p' ≠ p := by
      intro _h
      subst p'
      exact (Finset.notMem_erase (I.orderEmb p) I.val) (hp' ▸ hl)
    have hzero : (M.updateRow p fun q => v l q).det = 0 := by
      apply Matrix.det_zero_of_row_eq hne
      funext q
      simp [M, Matrix.updateRow_ne hne, hp']
    rw [hzero]
    simp
  · rw [solutionMinor_updateRow_eq_replacementSign v I p l hl]
    rw [dite_eq_right hl]
    unfold solutionMinorRing
    ring

/-- A constant holomorphic function, kept inside the honest holomorphic function ring. -/
@[expose] public noncomputable def constantMDiff (c : ℂ) : UpperHalfPlaneMDiff :=
  ⟨fun _ => c, mdifferentiable_const⟩

/-- The holomorphic Eisenstein series `E₂` as an element of the holomorphic function ring. -/
@[expose] public noncomputable def eisensteinE2MDiff : UpperHalfPlaneMDiff :=
  ⟨EisensteinSeries.E2, E2_mdifferentiable⟩

/-- The `E₂` correction converting the weight-`k+2j` Serre derivative of row `j` into the
normalized derivative. -/
@[expose] public noncomputable def serreWeightCorrection
    (k : ℤ) (j : Fin s) : UpperHalfPlaneMDiff :=
  constantMDiff (((k + 2 * (j.val : ℤ) : ℤ) : ℂ) * 12⁻¹) * eisensteinE2MDiff

/-- The normalized-derivative companion matrix of the actual Serre jet. -/
public noncomputable def normalizedSerreJetMatrix (k : ℤ)
    (b : Fin s → UpperHalfPlaneMDiff) : Matrix (Fin s) (Fin s) UpperHalfPlaneMDiff :=
  covariantCompanionMatrix b + diagonal (serreWeightCorrection k)

/-- Conversion between normalized and Serre derivatives inside the holomorphic function ring. -/
public theorem normalizedDerivMDiff_eq_serreDerivativeMDiff
    (w : ℂ) (f : UpperHalfPlaneMDiff) :
    normalizedDerivMDiff f =
      serreDerivativeMDiff w f + constantMDiff (w * 12⁻¹) * eisensteinE2MDiff * f := by
  apply Subtype.ext
  funext z
  change Derivative.normalizedDerivOfComplex (f : ℍ → ℂ) z =
    Derivative.serreDerivative w (f : ℍ → ℂ) z +
      (w * 12⁻¹) * EisensteinSeries.E2 z * (f : ℍ → ℂ) z
  rw [Derivative.serreDerivative_apply]
  ring

/-- The original monic Serre MLDE implies an ordinary normalized-derivative first-order system
for its actual jets, with the exact row-dependent `E₂` correction. -/
public theorem IsMonicSerreMLDESolution.normalizedSerreJetSystem
    {k : ℤ} {b : Fin (s + 1) → UpperHalfPlaneMDiff} {y : UpperHalfPlaneMDiff}
    (hy : IsMonicSerreMLDESolution k b y) :
    IsDerivationSystemRing normalizedDerivMDiff (normalizedSerreJetMatrix k b)
      (serreJetVector k y) := by
  classical
  constructor
  intro j
  rw [normalizedDerivMDiff_eq_serreDerivativeMDiff,
    hy.serreJetVector_equation]
  unfold normalizedSerreJetMatrix
  simp_rw [Matrix.add_apply, add_mul]
  rw [sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single j]
  · simp [serreWeightCorrection]
  · intro _l _ hlj
    simp [Ne.symm hlj]
  · simp

/-- The row corrections induce precisely the `E₂` correction for the total exterior
coordinate weight. -/
public theorem exteriorSystemMatrix_serreWeightCorrection (k : ℤ) (s r : ℕ) :
    exteriorSystemMatrix (r := r) (diagonal (serreWeightCorrection (s := s) k)) =
      diagonal (fun I : ExteriorIndex s r =>
        constantMDiff (((exteriorCoordinateWeight k I : ℤ) : ℂ) * 12⁻¹) *
          eisensteinE2MDiff) := by
  classical
  rw [exteriorSystemMatrix_diagonal]
  congr 1
  funext I
  apply Subtype.ext
  funext _z
  simp only [serreWeightCorrection, constantMDiff, Int.cast_add, Int.cast_mul, Int.cast_ofNat,
    Int.cast_natCast, eisensteinE2MDiff, AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul,
    Finset.sum_apply, Pi.mul_apply]
  simp_rw [mul_assoc]
  rw [← Finset.sum_mul, ← sum_orderEmb I]
  have hweight := congrArg (fun w : ℤ => (w : ℂ))
    (exteriorCoordinateWeight_eq_sum_orderEmb k I)
  push_cast at hweight
  rw [hweight]

/-- The actual exterior minor of changing-weight Serre jets. -/
public noncomputable def actualSerreJetMinor (k : ℤ)
    (y : Fin r → UpperHalfPlaneMDiff) (I : ExteriorIndex (s + 1) r) : UpperHalfPlaneMDiff :=
  solutionMinorRing (fun i q => serreJetVector (s := s) k (y q) i) I

/-- Every positive-rank minor of actual solutions of one monic Serre MLDE satisfies the full
weighted exterior covariant system.  The `E₂` terms are derived and cancel at the exact
coordinate weight; no ambient jet system is assumed. -/
public theorem actualSerreJetMinor_exteriorCovariantSystem
    (k : ℤ) (b : Fin (s + 1) → UpperHalfPlaneMDiff)
    (y : Fin (n + 1) → UpperHalfPlaneMDiff)
    (hy : ∀ q, IsMonicSerreMLDESolution k b (y q))
    (I : ExteriorIndex (s + 1) (n + 1)) :
    serreDerivativeMDiff (exteriorCoordinateWeight k I : ℤ)
        (actualSerreJetMinor k y I) =
      ∑ J, exteriorCovariantJetMatrix b (n + 1) I J * actualSerreJetMinor k y J := by
  classical
  let v : Fin (s + 1) → Fin (n + 1) → UpperHalfPlaneMDiff :=
    fun i q => serreJetVector k (y q) i
  let A := normalizedSerreJetMatrix k b
  let c : ExteriorIndex (s + 1) (n + 1) → UpperHalfPlaneMDiff := fun J =>
    constantMDiff (((exteriorCoordinateWeight k J : ℤ) : ℂ) * 12⁻¹) * eisensteinE2MDiff
  have hv : ∀ q, IsDerivationSystemRing normalizedDerivMDiff A (fun i => v i q) := by
    intro q
    exact (hy q).normalizedSerreJetSystem
  have hD := derivation_solutionMinorRing_exteriorSystem normalizedDerivMDiff A v hv I
  have hmatrix : exteriorSystemMatrix (r := n + 1) A =
      exteriorCovariantJetMatrix b (n + 1) + diagonal c := by
    unfold A normalizedSerreJetMatrix exteriorCovariantJetMatrix c
    rw [exteriorSystemMatrix_add, exteriorSystemMatrix_serreWeightCorrection]
  rw [hmatrix] at hD
  simp only [Matrix.add_apply, add_mul, sum_add_distrib, Matrix.diagonal_apply] at hD
  have hdiag : (∑ J : ExteriorIndex (s + 1) (n + 1),
      (if I = J then c I else 0) * solutionMinorRing v J) =
      c I * solutionMinorRing v I := by simp
  rw [hdiag] at hD
  have hminor (J : ExteriorIndex (s + 1) (n + 1)) :
      solutionMinorRing v J = actualSerreJetMinor k y J := by rfl
  simp_rw [hminor] at hD
  dsimp [c] at hD
  change normalizedDerivMDiff (actualSerreJetMinor k y I) = _ at hD
  rw [normalizedDerivMDiff_eq_serreDerivativeMDiff] at hD
  linear_combination hD

/-- Exact graded slash law for an unequal-weight tuple.  This intentionally does not package the
tuple as a fixed-weight vector-valued modular form. -/
public structure GradedSlashLaw {G X : Type*} [Field R] [Fintype ι] (weight : ι → ℤ)
    (factor : G → X → R) (act : G → X → X) (rho : G → Matrix ι ι R)
    (f : ι → X → R) : Prop where
  law : ∀ g x i, f i (act g x) = factor g x ^ weight i * ∑ j, rho g i j * f j x

universe u_1 u_2 u_3 u_4

/-- Evaluate a matrix whose entries are functions at one point. -/
public def matrixFunctionEval {ι : Type u_1} {κ : Type u_2}
    {X : Type u_3} {R : Type u_4}
    (M : Matrix ι κ (X → R)) (x : X) : Matrix ι κ R :=
  fun i j ↦ M i j x

/-- Algebraic form of the graded exterior slash calculation.  Row factors combine according to
the exterior coordinate weight, while the right representation becomes its compound matrix. -/
public theorem exteriorMatrix_graded_right_action [Field R]
    (a : R) (ha : a ≠ 0) (k : ℤ)
    (Psi Psi' rho : Matrix (Fin s) (Fin s) R)
    (hPsi : Psi' =
      diagonal (fun i : Fin s ↦ a ^ (k + 2 * i.val : ℤ)) * Psi * rho) :
    exteriorMatrix r Psi' =
      diagonal (fun I : ExteriorIndex s r ↦ a ^ exteriorCoordinateWeight k I) *
        exteriorMatrix r Psi * exteriorMatrix r rho := by
  let d : Fin s → R := fun i ↦ a ^ (k + 2 * i.val : ℤ)
  have hdiag : exteriorMatrix r (diagonal d) =
      diagonal (fun I : ExteriorIndex s r ↦ a ^ exteriorCoordinateWeight k I) := by
    rw [exteriorMatrix_diagonal]
    congr 1
    funext I
    exact prod_zpow_covariantJetWeight a ha k I
  calc
    exteriorMatrix r Psi' = exteriorMatrix r (diagonal d * Psi * rho) := by
      rw [hPsi]
    _ = exteriorMatrix r (diagonal d * Psi) * exteriorMatrix r rho :=
      exteriorMatrix_mul _ _
    _ = (exteriorMatrix r (diagonal d) * exteriorMatrix r Psi) *
        exteriorMatrix r rho := by
      rw [exteriorMatrix_mul]
    _ = _ := by rw [hdiag]

/-- A graded transformation law for a square fundamental jet matrix.  Unlike a fixed-weight
vector-valued modular form, every jet row carries its own weight `k + 2i`. -/
public structure GradedFundamentalMatrixSlashLaw {G X : Type*} [Field R]
    (k : ℤ) (factor : G → X → R) (act : G → X → X)
    (rho : G → Matrix (Fin s) (Fin s) R)
    (Psi : Matrix (Fin s) (Fin s) (X → R)) : Prop where
  factor_ne_zero : ∀ g x, factor g x ≠ 0
  law : ∀ g x,
    matrixFunctionEval Psi (act g x) =
      diagonal (fun i : Fin s ↦ factor g x ^ (k + 2 * i.val : ℤ)) *
        matrixFunctionEval Psi x * rho g

/-- The exterior fundamental matrix inherits the exact graded coordinate factors and the
exterior representation. -/
public theorem GradedFundamentalMatrixSlashLaw.exterior
    {G X : Type*} [Field R] (k : ℤ) (factor : G → X → R) (act : G → X → X)
    (rho : G → Matrix (Fin s) (Fin s) R)
    (Psi : Matrix (Fin s) (Fin s) (X → R))
    (hPsi : GradedFundamentalMatrixSlashLaw k factor act rho Psi)
    (r : ℕ) (g : G) (x : X) :
    exteriorMatrix r (matrixFunctionEval Psi (act g x)) =
      diagonal (fun I : ExteriorIndex s r ↦
        factor g x ^ exteriorCoordinateWeight k I) *
          exteriorMatrix r (matrixFunctionEval Psi x) * exteriorMatrix r (rho g) := by
  exact exteriorMatrix_graded_right_action (factor g x) (hPsi.factor_ne_zero g x) k
    (matrixFunctionEval Psi x) (matrixFunctionEval Psi (act g x)) (rho g) (hPsi.law g x)

/-- Normally convergent coefficient data are kept separate from the formal minor coefficients. -/
public structure NormallyConvergentExpansion (f : ℂ → ℂ) where
  /-- The coefficients of the convergent power-series expansion. -/
  coeff : ℕ → ℂ
  /-- A positive radius on which the expansion converges to the function. -/
  radius : ℝ
  radius_pos : 0 < radius
  hasSum : ∀ q : ℂ, ‖q‖ < radius → HasSum (fun n ↦ coeff n * q ^ n) (f q)

/-- Finite cutoffs of a normally convergent expansion. -/
public def NormallyConvergentExpansion.cutoff {f : ℂ → ℂ}
    (h : NormallyConvergentExpansion f) (N : ℕ) (q : ℂ) : ℂ :=
  ∑ n ∈ range N, h.coeff n * q ^ n

/-- The finite cutoffs converge to the supplied function throughout the certified disc. -/
public theorem NormallyConvergentExpansion.tendsto_cutoff {f : ℂ → ℂ}
    (h : NormallyConvergentExpansion f) (q : ℂ) (hq : ‖q‖ < h.radius) :
    Filter.Tendsto (fun N ↦ h.cutoff N q) Filter.atTop (nhds (f q)) := by
  exact (h.hasSum q hq).tendsto_sum_nat

/-- Entrywise finite cutoffs of a normally convergent matrix expansion. -/
public def normallyConvergentMatrixCutoff
    (F : Matrix (Fin s) (Fin t) (ℂ → ℂ))
    (hF : ∀ i j, NormallyConvergentExpansion (F i j))
    (N : ℕ) (q : ℂ) : Matrix (Fin s) (Fin t) ℂ :=
  fun i j ↦ (hF i j).cutoff N q

/-- The polynomial whose evaluation is one finite cutoff of a normally convergent expansion. -/
public def NormallyConvergentExpansion.polynomialCutoff {f : ℂ → ℂ}
    (h : NormallyConvergentExpansion f) (N : ℕ) : Polynomial ℂ :=
  ∑ n ∈ range N, Polynomial.C (h.coeff n) * Polynomial.X ^ n

/-- Evaluating the polynomial cutoff gives the corresponding finite power-series sum. -/
@[simp]
public theorem NormallyConvergentExpansion.eval_polynomialCutoff {f : ℂ → ℂ}
    (h : NormallyConvergentExpansion f) (N : ℕ) (q : ℂ) :
    (h.polynomialCutoff N).eval q = h.cutoff N q := by
  simp [Polynomial.eval_finsetSum, NormallyConvergentExpansion.polynomialCutoff,
    NormallyConvergentExpansion.cutoff]

/-- Entrywise polynomial cutoffs, before evaluating the cusp parameter. -/
public def normallyConvergentMatrixPolynomialCutoff
    (F : Matrix (Fin s) (Fin t) (ℂ → ℂ))
    (hF : ∀ i j, NormallyConvergentExpansion (F i j))
    (N : ℕ) : Matrix (Fin s) (Fin t) (Polynomial ℂ) :=
  fun i j ↦ (hF i j).polynomialCutoff N

/-- The actual polynomial exterior minor of an entrywise finite cutoff. -/
public def exteriorMinorPolynomialCutoff
    (F : Matrix (Fin s) (Fin t) (ℂ → ℂ))
    (hF : ∀ i j, NormallyConvergentExpansion (F i j))
    (N : ℕ) (I : ExteriorIndex s r) (J : ExteriorIndex t r) : Polynomial ℂ :=
  exteriorMinor (normallyConvergentMatrixPolynomialCutoff F hF N) I J

/-- Explicit coefficient of a finite exterior-minor expansion. -/
public def exteriorMinorCutoffCoefficient
    (F : Matrix (Fin s) (Fin t) (ℂ → ℂ))
    (hF : ∀ i j, NormallyConvergentExpansion (F i j))
    (N n : ℕ) (I : ExteriorIndex s r) (J : ExteriorIndex t r) : ℂ :=
  (exteriorMinorPolynomialCutoff F hF N I J).coeff n

/-- Evaluating the polynomial exterior minor gives exactly the exterior minor of the evaluated
entrywise cutoff. -/
public theorem eval_exteriorMinorPolynomialCutoff
    (F : Matrix (Fin s) (Fin t) (ℂ → ℂ))
    (hF : ∀ i j, NormallyConvergentExpansion (F i j))
    (N : ℕ) (q : ℂ) (I : ExteriorIndex s r) (J : ExteriorIndex t r) :
    (exteriorMinorPolynomialCutoff F hF N I J).eval q =
      exteriorMinor (normallyConvergentMatrixCutoff F hF N q) I J := by
  unfold exteriorMinorPolynomialCutoff exteriorMinor
  rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j
  simp [normallyConvergentMatrixPolynomialCutoff, normallyConvergentMatrixCutoff]

/-- Every finite exterior minor is the displayed finite sum of its explicit coefficients. -/
public theorem exteriorMinor_normallyConvergentMatrixCutoff_eq_sum_coeff
    (F : Matrix (Fin s) (Fin t) (ℂ → ℂ))
    (hF : ∀ i j, NormallyConvergentExpansion (F i j))
    (N : ℕ) (q : ℂ) (I : ExteriorIndex s r) (J : ExteriorIndex t r) :
    exteriorMinor (normallyConvergentMatrixCutoff F hF N q) I J =
      ∑ n ∈ range ((exteriorMinorPolynomialCutoff F hF N I J).natDegree + 1),
        exteriorMinorCutoffCoefficient F hF N n I J * q ^ n := by
  rw [← eval_exteriorMinorPolynomialCutoff]
  exact Polynomial.eval_eq_sum_range q

/-- Taking an exterior minor commutes with the limit of actual normally convergent entrywise
cutoffs.  Thus determinants of finite cusp truncations converge to the genuine solution minor. -/
public theorem tendsto_exteriorMinor_normallyConvergentMatrixCutoff
    (F : Matrix (Fin s) (Fin t) (ℂ → ℂ))
    (hF : ∀ i j, NormallyConvergentExpansion (F i j))
    (q : ℂ) (hq : ∀ i j, ‖q‖ < (hF i j).radius)
    (I : ExteriorIndex s r) (J : ExteriorIndex t r) :
    Filter.Tendsto
      (fun N ↦ exteriorMinor (normallyConvergentMatrixCutoff F hF N q) I J)
      Filter.atTop
      (nhds (exteriorMinor (matrixFunctionEval F q) I J)) := by
  unfold exteriorMinor
  refine continuous_id.matrix_det.continuousAt.tendsto.comp ?_
  change Filter.Tendsto
    (fun N i j ↦ normallyConvergentMatrixCutoff F hF N q (I.orderEmb i) (J.orderEmb j))
    Filter.atTop
    (nhds (fun i j ↦ matrixFunctionEval F q (I.orderEmb i) (J.orderEmb j)))
  exact tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦
    (hF (I.orderEmb i) (J.orderEmb j)).tendsto_cutoff q
      (hq (I.orderEmb i) (J.orderEmb j))

/-- The explicit finite coefficient expansions converge to the genuine exterior minor throughout
the common certified disc. -/
public theorem tendsto_exteriorMinorCutoffCoefficient_sum
    (F : Matrix (Fin s) (Fin t) (ℂ → ℂ))
    (hF : ∀ i j, NormallyConvergentExpansion (F i j))
    (q : ℂ) (hq : ∀ i j, ‖q‖ < (hF i j).radius)
    (I : ExteriorIndex s r) (J : ExteriorIndex t r) :
    Filter.Tendsto
      (fun N ↦
        ∑ n ∈ range ((exteriorMinorPolynomialCutoff F hF N I J).natDegree + 1),
          exteriorMinorCutoffCoefficient F hF N n I J * q ^ n)
      Filter.atTop
      (nhds (exteriorMinor (matrixFunctionEval F q) I J)) := by
  simpa only [← exteriorMinor_normallyConvergentMatrixCutoff_eq_sum_coeff] using
    tendsto_exteriorMinor_normallyConvergentMatrixCutoff F hF q hq I J

end TauCeti

end
