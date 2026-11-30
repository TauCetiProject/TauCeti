/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.UniversalEnveloping.Adic.Filtration
public import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Basis

import TauCeti.LinearAlgebra.Basis.ExtendedIdeal
import TauCeti.RingTheory.Ideal.Operations
import TauCeti.RingTheory.Ideal.Quotient.Operations

/-!
# Finite PBW quotients of the scalar-adic filtration

Membership in `I.envelopingAdicFiltration L` is coefficientwise divisibility in the PBW
basis. `Module.Basis.adicQuotientPBWEquiv` identifies each finite-order quotient with
finitely supported PBW coordinates in `R / Iⁿ`. Reduction between orders reduces each
scalar coefficient. These constructions need neither a completion nor finite-rank or
noetherian hypotheses.
-/

public section

namespace Module.Basis

universe u v w

variable {R : Type u} {L : Type v} {ι : Type w} [CommRing R] [LieRing L]
  [LieAlgebra R L] [LinearOrder ι] (b : Module.Basis ι R L) (I : Ideal R)

local notation "U" => UniversalEnvelopingAlgebra R L

/-- Divisibility by `Iⁿ` in the enveloping algebra is scalar divisibility of every PBW
coefficient, on the actual two-sided ideal used in the finite-order quotients. -/
theorem mem_envelopingAdicFiltration_ideal_iff_pbwBasis_repr (n : ℕ) (x : U) :
    x ∈ (I.envelopingAdicFiltration L).ideal n ↔
      ∀ α, b.pbwBasis.repr x α ∈ I ^ n := by
  rw [Ideal.algFiltration_ideal, ← Submodule.restrictScalars_mem R,
    ← Ideal.pow_smul_top_eq_restrictScalars_map_pow, b.pbwBasis.mem_smul_top_iff]

/-- Finite-order scalar-adic quotients of the enveloping algebra are precisely finite PBW sums
with coefficients in `R / Iⁿ`. This is a linear equivalence, since PBW coordinates need
not preserve multiplication. -/
noncomputable def adicQuotientPBWEquiv (n : ℕ) :
    (U ⧸ (I.map (algebraMap R U)) ^ n) ≃ₗ[R] ((ι →₀ ℕ) →₀ (R ⧸ I ^ n)) :=
  (Ideal.quotientEquivAlgOfEq R (Ideal.map_algebraMap_pow I n).symm).toLinearEquiv ≪≫ₗ
    b.pbwBasis.quotientEquiv (I ^ n)

/-- The finite-order quotient equivalence computes on every ordinary enveloping element. -/
@[simp]
theorem adicQuotientPBWEquiv_mk (n : ℕ) (x : U) (α : ι →₀ ℕ) :
    adicQuotientPBWEquiv b I n (Ideal.Quotient.mk ((I.map (algebraMap R U)) ^ n) x) α =
      Ideal.Quotient.mk (I ^ n) (b.pbwBasis.repr x α) := by
  simp [adicQuotientPBWEquiv]

/-- A single finite-order PBW coefficient is represented by the corresponding scalar
multiple of the ordered PBW monomial. -/
@[simp↓]
theorem adicQuotientPBWEquiv_symm_single_mk (n : ℕ) (α : ι →₀ ℕ) (r : R) :
    (adicQuotientPBWEquiv b I n).symm (Finsupp.single α (Ideal.Quotient.mk (I ^ n) r)) =
      Ideal.Quotient.mk _ (r • b.pbwBasis α) := by
  simp [adicQuotientPBWEquiv, ← AlgEquiv.toLinearEquiv_symm]

/-- Reduction of finite-order quotients reduces each PBW coefficient by the scalar quotient map. -/
@[simp]
theorem adicQuotientPBWEquiv_factor {m n : ℕ} (h : m ≤ n)
    (x : U ⧸ (I.map (algebraMap R U)) ^ n) (α : ι →₀ ℕ) :
    adicQuotientPBWEquiv b I m (Ideal.Quotient.factor (Ideal.pow_le_pow_right h) x) α =
      Ideal.Quotient.factor (Ideal.pow_le_pow_right h) (adicQuotientPBWEquiv b I n x α) := by
  have hfactor :
      (Ideal.quotientEquivAlgOfEq R (Ideal.map_algebraMap_pow I m).symm)
          (Ideal.Quotient.factor (Ideal.pow_le_pow_right h) x) =
        Ideal.Quotient.factor (Ideal.map_mono (Ideal.pow_le_pow_right h))
          ((Ideal.quotientEquivAlgOfEq R (Ideal.map_algebraMap_pow I n).symm) x) := by
    exact AlgHom.congr_fun
      (Ideal.quotientEquivAlgOfEq_comp_factorₐ R
        (Ideal.map_algebraMap_pow I n).symm (Ideal.map_algebraMap_pow I m).symm
        (Ideal.pow_le_pow_right h) (Ideal.map_mono (Ideal.pow_le_pow_right h))) x
  simpa only [adicQuotientPBWEquiv, LinearEquiv.trans_apply,
    AlgEquiv.toLinearEquiv_apply, hfactor] using
      b.pbwBasis.quotientEquiv_factor (Ideal.pow_le_pow_right h)
        ((Ideal.quotientEquivAlgOfEq R (Ideal.map_algebraMap_pow I n).symm) x) α

end Module.Basis
