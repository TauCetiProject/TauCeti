/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.Free
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.Localization.BaseChange
import TauCeti.Algebra.Module.Projective.Semilocal

/-!
# Projective modules of constant rank are free away from a non-zero-divisor

Over a Noetherian ring `R`, a finitely generated projective module `P` of constant rank `r`
becomes free of rank `r` after inverting a single non-zero-divisor `a`
(`TauCeti.exists_mem_nonZeroDivisors_basis_of_isLocalizedModule`). Over the total ring of
fractions `Q` of `R`, which is semilocal because its maximal ideals are among its finitely many
associated primes, the module `Q ⊗ P` of constant rank `r` is free
(`Module.nonempty_linearEquiv_iff_rankAtStalk_eq`), and Mathlib's
`Module.FinitePresentation.exists_free_localizedModule_powers` spreads freeness out from `Q` to
the localization at a single non-zero-divisor.

Geometrically, a vector bundle of constant rank on an affine Noetherian scheme is trivial on a
basic open subset defined by a non-zero-divisor, which is dense.
-/

public section

open TensorProduct

namespace TauCeti

variable {R : Type*} [CommRing R]

/-- **A projective module of constant rank is free after inverting a non-zero-divisor.** Over a
Noetherian ring `R`, a finitely generated projective module `P` of constant rank `r` becomes free
of rank `r` after inverting some non-zero-divisor `a`: every localization `M` of `P` at the powers
of `a`, over any localization `A` of `R` at the powers of `a`, has a basis indexed by `Fin r`.
Over the total ring of fractions, which is semilocal, `P` is free, and freeness spreads out to the
localization at a single element. -/
theorem exists_mem_nonZeroDivisors_basis_of_isLocalizedModule [IsNoetherianRing R]
    (P : Type*) [AddCommGroup P] [Module R P] [Module.Finite R P]
    [Module.Projective R P] {r : ℕ} (hP : ∀ p, Module.rankAtStalk (R := R) P p = r) :
    ∃ a ∈ nonZeroDivisors R, ∀ (A : Type*) [CommRing A] [Algebra R A] [IsLocalization.Away a A]
      (M : Type*) [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
      (f : P →ₗ[R] M) [IsLocalizedModule.Away a f], Nonempty (Module.Basis (Fin r) A M) := by
  rcases subsingleton_or_nontrivial R with _ | _
  · -- Over the zero ring every module is zero, and has a basis indexed by any type.
    refine ⟨1, one_mem _, fun A _ _ _ M _ _ _ _ f _ ↦ ?_⟩
    have : Subsingleton A := subsingleton_of_zero_eq_one (by
      rw [← map_zero (algebraMap R A), ← map_one (algebraMap R A), Subsingleton.elim (0 : R) 1])
    have : Subsingleton M := Module.subsingleton A M
    exact ⟨.ofRepr (LinearEquiv.ofSubsingleton _ _)⟩
  let Q := FractionRing R
  -- Over the semilocal ring `Q`, the module `Q ⊗ P` of constant rank `r` is `Q^r`.
  obtain ⟨e⟩ : Nonempty ((Q ⊗[R] P) ≃ₗ[Q] (Fin r → Q)) :=
    Module.nonempty_linearEquiv_iff_rankAtStalk_eq.mpr (funext fun p ↦ by
      rw [Module.rankAtStalk_baseChange, hP, Module.rankAtStalk_eq_finrank_of_free,
        Module.finrank_fin_fun]
      rfl)
  have : Module.Free Q (Q ⊗[R] P) := .of_equiv e.symm
  have : IsLocalizedModule (nonZeroDivisors R) (TensorProduct.mk R Q P 1) :=
    (isLocalizedModule_iff_isBaseChange (nonZeroDivisors R) Q _).mpr
      (TensorProduct.isBaseChange R P Q)
  have : Module.FinitePresentation R P := Module.finitePresentation_of_projective R P
  obtain ⟨a, ha, hfree, hrank⟩ := Module.FinitePresentation.exists_free_localizedModule_powers
    (nonZeroDivisors R) (TensorProduct.mk R Q P 1) Q
  refine ⟨a, ha, fun A _ _ _ M _ _ _ _ f _ ↦ ?_⟩
  -- Transport a basis of `L ⊗ P`, for `L` the standard localization, to `M ≅ A ⊗[L] (L ⊗ P)`.
  let L := Localization.Away a
  have : Nontrivial L := (IsLocalization.injective L (Submonoid.powers_le.mpr ha)).nontrivial
  let eA : L ≃ₐ[R] A := IsLocalization.algEquiv (.powers a) L A
  let _ : Algebra L A := eA.toRingHom.toAlgebra
  have : IsScalarTower R L A := .of_algebraMap_eq fun x ↦ (eA.commutes x).symm
  let b := Module.finBasisOfFinrankEq L (LocalizedModule.Away a P)
    (hrank.trans ((e.finrank_eq).trans (Module.finrank_fin_fun Q)))
  have hcomp := (IsLocalizedModule.isBaseChange (.powers a) L
    (LocalizedModule.mkLinearMap (.powers a) P)).comp
    (TensorProduct.isBaseChange L (LocalizedModule.Away a P) A)
  exact ⟨(b.baseChange A).map (hcomp.equiv.symm.trans
    (IsLocalizedModule.isBaseChange (.powers a) A f).equiv)⟩

end TauCeti
