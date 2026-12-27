/-
Copyright (c) 2026 Guujincheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Guujincheng
-/
module

public import TauCeti.NumberTheory.ModularForms.VectorValued.NilpotentIntertwinerTransport.Basic
public import TauCeti.Analysis.Normed.Group.NormalMajorant
/-!
# Normal convergence for nilpotent-block coefficient transport

Finite rectangular transport and integer shifts preserve normal majorants of the supplied
Laurent expansions. On compact sets, continuity and nonvanishing of the cusp parameter supply
the required bounds. See `NilpotentIntertwinerTransport.Basic` for the Knopp–Mason source and scope.
-/

public section

open scoped BigOperators Matrix
open Matrix
namespace TauCeti.NilpotentIntertwinerTransport

/-- Normal convergence is preserved by one rectangular block. -/
theorem hasNormalMajorantOn_blockCoefficientContribution {X ι κ : Type*}
    [Fintype ι]
    (P : Matrix κ ι ℂ) (a : LaurentSeries (ι → ℂ)) (m : ℤ)
    (qpow : ℤ → X → ℂ) (s : Set X)
    (h : ∀ y, HasNormalMajorantOn (fun n z ↦ a.coeff (n - m) y * qpow n z) s)
    (x : κ) :
    HasNormalMajorantOn
      (fun n z ↦ blockCoefficientContribution P a m n x * qpow n z) s := by
  classical
  have hmatrix := hasNormalMajorantOn_matrix_mulVec (fun _ ↦ P)
    (fun n z y ↦ a.coeff (n - m) y * qpow n z) s h x
    (fun y ↦ ⟨‖P x y‖, fun _ _ ↦ le_rfl⟩)
  refine hmatrix.congr fun n z _ ↦ ?_
  simp only [blockCoefficientContribution_def, Matrix.mulVec, dotProduct, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro y _
  ring

/-- Normal convergence is preserved by a finite dependent family of rectangular blocks. -/
theorem hasNormalMajorantOn_transportBlockCoefficients {X J L : Type*}
    [Fintype J] {ι : J → Type*} {κ : L → Type*}
    [∀ j, Fintype (ι j)]
    (P : ∀ l j, Matrix (κ l) (ι j) ℂ) (m : L → J → ℤ)
    (a : ∀ j, LaurentSeries (ι j → ℂ)) (qpow : ℤ → X → ℂ)
    (s : Set X) (l : L)
    (h : ∀ j y, HasNormalMajorantOn
      (fun n z ↦ (a j).coeff (n - m l j) y * qpow n z) s)
    (x : κ l) :
    HasNormalMajorantOn
      (fun n z ↦ (transportBlockCoefficients P m a l).coeff n x * qpow n z) s := by
  classical
  have hfinite := HasNormalMajorantOn.finset_sum Finset.univ
    (fun j n z ↦ blockCoefficientContribution (P l j) (a j) (m l j) n x * qpow n z)
    (fun j _ ↦ hasNormalMajorantOn_blockCoefficientContribution
      (P l j) (a j) (m l j) qpow s (h j) x)
  refine hfinite.congr fun n z _ ↦ ?_
  simp only [transportBlockCoefficients_coeff, Finset.sum_apply, Finset.sum_mul]

/-- On a compact set where `q` is continuous and nonvanishing, normal majorants for the
source expansions in powers of `q` give one for each coordinate of the exponent-lift
transported expansion. -/
theorem hasNormalMajorantOn_exponentLiftTransportBlockCoefficients_zpow
    {X J L : Type*} [TopologicalSpace X] [Fintype J]
    {ι : J → Type*} {κ : L → Type*}
    [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]
    [∀ l, Fintype (κ l)] [∀ l, DecidableEq (κ l)]
    (source : NilpotentBlockDecomposition J ι)
    (target : NilpotentBlockDecomposition L κ)
    (P : ∀ l j, Matrix (κ l) (ι j) ℂ)
    (a : ∀ j, LaurentSeries (ι j → ℂ)) (q : X → ℂ)
    (s : Set X) (hs : IsCompact s) (hqcont : ContinuousOn q s)
    (hq : ∀ z ∈ s, q z ≠ 0) (l : L)
    (h : ∀ j y, HasNormalMajorantOn
      (fun n z ↦ (a j).coeff n y * q z ^ n) s)
    (x : κ l) :
    HasNormalMajorantOn
      (fun n z ↦
        (exponentLiftTransportBlockCoefficients source target P a l).coeff n x *
          q z ^ n) s := by
  simp_rw [exponentLiftTransportBlockCoefficients_def]
  apply hasNormalMajorantOn_transportBlockCoefficients P
    (fun l j ↦ exponentLift (source.exponent j) (target.exponent l)) a
    (fun n z ↦ q z ^ n) s l
  intro j y
  exact (h j y).shift_zpow_of_isCompact
    (exponentLift (source.exponent j) (target.exponent l)) hs hqcont hq


end TauCeti.NilpotentIntertwinerTransport
