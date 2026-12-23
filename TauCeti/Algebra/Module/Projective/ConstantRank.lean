/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.Free
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.LocalRing.Module
import TauCeti.RingTheory.Spectrum.Prime.FreeLocus

/-!
# Projective modules of constant rank are free away from a non-zero-divisor

Over a ring `R` whose total ring of fractions `Q` is semilocal, for instance a Noetherian ring
(whose total ring of fractions has its maximal ideals among its finitely many associated primes),
a finitely generated projective module `P` of constant rank `r` becomes free of rank `r` after
inverting a single non-zero-divisor `a`
(`TauCeti.exists_mem_nonZeroDivisors_basis_of_isLocalizedModule`). Over `Q` the module `Q ⊗ P` of
constant rank `r` has a basis indexed by `Fin r` (`Module.nonempty_basis_of_flat_of_finrank_eq`),
and Mathlib's `Module.FinitePresentation.exists_basis_localizedModule_powers` spreads it out from
`Q` to the localization at a single non-zero-divisor.

Geometrically, a vector bundle of constant rank on an affine Noetherian scheme is trivial on a
basic open subset defined by a non-zero-divisor, which is dense.
-/
public section

open TensorProduct

namespace TauCeti

variable {R : Type*} [CommRing R]

/-- **A projective module of constant rank is free after inverting a non-zero-divisor.** Over a
ring `R` whose total ring of fractions is semilocal, for instance a Noetherian ring, a finitely
generated projective module `P` of constant rank `r` becomes free of rank `r` after inverting
some non-zero-divisor `a`: every localization `M` of `P` at the powers of `a`, over any
localization `A` of `R` at the powers of `a`, has a basis indexed by `Fin r`. Over the semilocal
total ring of fractions `P` is free, and its basis spreads out to the localization at a single
element. -/
theorem exists_mem_nonZeroDivisors_basis_of_isLocalizedModule
    [Finite (MaximalSpectrum (FractionRing R))]
    (P : Type*) [AddCommGroup P] [Module R P] [Module.Finite R P]
    [Module.Projective R P] {r : ℕ} (hP : ∀ p, Module.rankAtStalk (R := R) P p = r) :
    ∃ a ∈ nonZeroDivisors R, ∀ (A : Type*) [CommRing A] [Algebra R A] [IsLocalization.Away a A]
      (M : Type*) [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
      (f : P →ₗ[R] M) [IsLocalizedModule.Away a f], Nonempty (Module.Basis (Fin r) A M) := by
  let Q := FractionRing R
  -- Over the semilocal ring `Q`, the module `Q ⊗ P` of constant rank `r` is `Q^r`.
  obtain ⟨b⟩ := Module.nonempty_basis_of_flat_of_finrank_eq Q (Q ⊗[R] P) r fun p ↦ by
    rw [Module.finrank_quotient_tensorProduct_eq_rankAtStalk, Module.rankAtStalk_baseChange, hP]
  have : Module.FinitePresentation R P := Module.finitePresentation_of_projective R P
  obtain ⟨a, ha, b', -⟩ := Module.FinitePresentation.exists_basis_localizedModule_powers
    (nonZeroDivisors R) (TensorProduct.mk R Q P 1) Q b
  refine ⟨a, ha, fun A _ _ _ M _ _ _ _ f _ ↦ ?_⟩
  -- Transport the basis `b'` of `L ⊗ P`, for `L` the standard localization, to
  -- `M ≅ A ⊗[L] (L ⊗ P)`.
  let L := Localization.Away a
  let eA : L ≃ₐ[R] A := IsLocalization.algEquiv (.powers a) L A
  let _ : Algebra L A := eA.toRingHom.toAlgebra
  have : IsScalarTower R L A := .of_algebraMap_eq fun x ↦ (eA.commutes x).symm
  have hcomp := (IsLocalizedModule.isBaseChange (.powers a) L
    (LocalizedModule.mkLinearMap (.powers a) P)).comp
    (TensorProduct.isBaseChange L (LocalizedModule.Away a P) A)
  exact ⟨(b'.baseChange A).map (hcomp.equiv.symm.trans
    (IsLocalizedModule.isBaseChange (.powers a) A f).equiv)⟩

end TauCeti
