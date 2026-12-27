/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.GaloisCohomology.Cyclic
public import TauCeti.FieldTheory.GaloisCohomology.Norm.One
import TauCeti.FieldTheory.Galois.Cyclic

/-!
# Odd cohomology of a quadratic norm-one torus

For a quadratic extension with nonidentity automorphism σ, odd cohomology for the
conjugate-inverse action and second cohomology for the ordinary Galois action both
identify with the quotient of base field units by norms. The comparison below keeps
the same unit as representative in both descriptions.
-/

public section

noncomputable section

open Algebra.IsQuadraticExtension TauCeti

namespace AlgEquiv

/-- A nonidentity automorphism of a quadratic extension generates its Galois group. -/
theorem mem_zpowers_of_quadratic {F E : Type*} [Field F] [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] (σ τ : E ≃ₐ[F] E) (h : σ ≠ 1) :
    τ ∈ Subgroup.zpowers σ := by
  have := isGalois_of_algEquiv_ne_one F E h
  exact mem_zpowers_of_prime_finrank (by rw [finrank_eq_two F E]; exact Nat.prime_two) h τ

variable {F E : Type} [Field F] [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
  (σ : E ≃ₐ[F] E) (hσ : σ ≠ 1) (i : ℕ) (hi : Odd i)

/-- Compare odd norm-one cohomology to second Galois cohomology via the norm quotient. -/
def unitsInvH2Equiv (h : σ ≠ 1) (n : ℕ) (hn : Odd n) :
    groupCohomology σ.unitsInvRep n ≃+
      groupCohomology.H2 (Rep.ofMulDistribMulAction (E ≃ₐ[F] E) Eˣ) := by
  have := isGalois_of_algEquiv_ne_one F E h
  exact (σ.unitsInvNormQuotientEquiv h n hn).symm.trans
    (cyclicNormQuotientEquiv fun τ ↦ σ.mem_zpowers_of_quadratic τ h)

/-- The class of a base field unit corresponds to its cyclic class. -/
@[simp]
theorem unitsInvH2Equiv_unitsInvClass (a : Fˣ) :
    σ.unitsInvH2Equiv hσ i hi (σ.unitsInvClass i hi (Additive.ofMul a)) =
      cyclicClass (fun τ ↦ σ.mem_zpowers_of_quadratic τ hσ) (Additive.ofMul a) := by
  have := isGalois_of_algEquiv_ne_one F E hσ
  rw [unitsInvH2Equiv, ← σ.unitsInvNormQuotientEquiv_mk hσ i hi a,
    AddEquiv.trans_apply, AddEquiv.symm_apply_apply, cyclicNormQuotientEquiv_mk]

end AlgEquiv
