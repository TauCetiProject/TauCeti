/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.IsAdjoinRoot
public import TauCeti.Algebra.Algebra.Frobenius.AdjoinRoot.DualBasis
public import TauCeti.Algebra.Algebra.Frobenius.Coalgebra.Transport

/-!
# Coefficient pairings for monic root presentations

An `IsAdjoinRootMonic S f` presentation carries the last-coefficient functional of
`AdjoinRoot f` to `S`. Its multiplication pairing is perfect, and the trace-dual
power basis consists of the evaluated Horner tails of `f`.

These transports supply relative pairings in towers of monic algebra extensions,
including extensions of symmetric polynomial rings. The quotient duality is developed in
`TauCeti.Algebra.Algebra.Frobenius.AdjoinRoot.DualBasis`.
-/

public section

noncomputable section

open Polynomial Module

namespace IsAdjoinRootMonic

section Ring

variable {R S : Type*} [CommRing R] [Ring S] [Algebra R S] {f : R[X]}
    (h : IsAdjoinRootMonic S f)

/-- The last coefficient of the reduced representative in a monic root presentation.
For a relator of degree zero this functional is zero. -/
def lastCoeff : S →ₗ[R] R :=
  LinearMap.proj (f.natDegree - 1) ∘ₗ h.coeff

/-- Coefficient extraction on a represented polynomial reads the last remainder coefficient. -/
@[simp]
theorem lastCoeff_map (p : R[X]) :
    h.lastCoeff (h.map p) = (p %ₘ f).coeff (f.natDegree - 1) := by
  simp [lastCoeff, coeff, liftPolyₗ]

/-- Evaluation followed by coefficient extraction reads the last coefficient of the remainder. -/
theorem lastCoeff_aeval (p : R[X]) :
    h.lastCoeff (aeval h.root p) = (p %ₘ f).coeff (f.natDegree - 1) := by
  rw [h.aeval_root_eq_map, h.lastCoeff_map]

/-- The quotient equivalence identifies the two last-coefficient functionals. -/
@[simp]
theorem lastCoeff_adjoinRootAlgEquiv (b : AdjoinRoot f) :
    h.lastCoeff (h.adjoinRootAlgEquiv b) = AdjoinRoot.lastCoeff h.monic b := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective b
  simp only [IsAdjoinRoot.adjoinRootAlgEquiv_apply_mk, h.lastCoeff_map,
    AdjoinRoot.lastCoeff_mk]

/-- Pullback along the quotient equivalence recovers the quotient trace. -/
theorem lastCoeff_comp_adjoinRootAlgEquiv :
    h.lastCoeff ∘ₗ h.adjoinRootAlgEquiv.toLinearMap = AdjoinRoot.lastCoeff h.monic := by
  ext b
  exact h.lastCoeff_adjoinRootAlgEquiv b

/-- Coefficient extraction is the last coordinate of the root power basis. -/
theorem lastCoeff_eq_repr (hd : 0 < f.natDegree) (b : S) :
    h.lastCoeff b = h.basis.repr b ⟨f.natDegree - 1, Nat.sub_one_lt_of_lt hd⟩ := by
  exact h.coeff_apply_lt b _ (Nat.sub_one_lt_of_lt hd)

/-- Bounded powers have last coefficient zero except at the highest power. -/
@[simp]
theorem lastCoeff_root_pow {k : ℕ} (hk : k < f.natDegree) :
    h.lastCoeff (h.root ^ k) = if k + 1 = f.natDegree then 1 else 0 := by
  have hi : f.natDegree - 1 = k ↔ k + 1 = f.natDegree := by omega
  simp [lastCoeff, h.coeff_root_pow hk, Pi.single_apply, hi]

/-- The root power basis is the image of the monic quotient's power basis. -/
theorem basis_eq_map :
    h.basis = (AdjoinRoot.powerBasisAux' h.monic).map h.adjoinRootAlgEquiv.toLinearEquiv := by
  ext i
  -- Mathlib states the power formula for powerBasis', whose basis is powerBasisAux'.
  have hpow (i : Fin f.natDegree) :
      AdjoinRoot.powerBasisAux' h.monic i = AdjoinRoot.root f ^ (i : ℕ) :=
    (AdjoinRoot.powerBasis' h.monic).basis_eq_pow i
  simp [hpow]

/-- Coefficient extraction in any monic root presentation gives a perfect multiplication pairing. -/
instance isPerfPair_lastCoeff : ((LinearMap.mul R S).compr₂ h.lastCoeff).IsPerfPair :=
  (LinearMap.isPerfPair_mul_compr₂_comp_iff h.lastCoeff h.adjoinRootAlgEquiv).mp
    (by rw [h.lastCoeff_comp_adjoinRootAlgEquiv]; infer_instance)

end Ring

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {f : R[X]}
    (h : IsAdjoinRootMonic S f)

/-- The trace-dual root power basis consists of evaluated Horner tails of the monic relator. -/
@[simp]
theorem traceDualBasis_lastCoeff (i : Fin f.natDegree) :
    h.lastCoeff.traceDualBasis h.basis i = aeval h.root (divX^[i.val + 1] f) := by
  rw [h.basis_eq_map, LinearMap.traceDualBasis_map]
  simp only [h.lastCoeff_comp_adjoinRootAlgEquiv, AdjoinRoot.traceDualBasis_lastCoeff,
    IsAdjoinRoot.adjoinRootAlgEquiv_apply_mk, h.aeval_root_eq_map]

end IsAdjoinRootMonic
