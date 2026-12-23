/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Etale.Basic
public import TauCeti.Algebra.Azumaya.Descent
import TauCeti.Algebra.Azumaya.BaseChange
import TauCeti.Algebra.Azumaya.Fibre
import TauCeti.Algebra.Azumaya.Hom
import TauCeti.Algebra.Azumaya.LocalSplitting
import TauCeti.Algebra.CentralSimple.Degree
import Mathlib.Algebra.Azumaya.Basic
import Mathlib.Algebra.Azumaya.Matrix
import Mathlib.RingTheory.Smooth.Flat

/-!
# Azumaya algebras are the étale-local matrix algebras

An algebra `A` over a commutative ring `R` is Azumaya if and only if it is étale-locally on
`Spec R` a matrix algebra of positive size. No constancy of the rank of `A` is assumed, so the size
of the matrices may depend on the prime.

## Main results

* `IsAzumaya.exists_etale_algEquiv_matrix`: an Azumaya algebra splits, with matrices of positive
  size, over an étale neighbourhood of each prime.
* `IsAzumaya.iff_forall_exists_etale_algEquiv_matrix`: this characterizes Azumaya algebras.

## References

* A. Grothendieck, *Le groupe de Brauer I : algèbres d'Azumaya et interprétations diverses*,
  Séminaire Bourbaki 290, 1964/65, Théorème 5.1, p. 210.
-/

public section

open scoped TensorProduct

universe u v

namespace IsAzumaya

variable {R : Type u} {A : Type v} [CommRing R] [Ring A] [Algebra R A]

/-- **An Azumaya algebra is a matrix algebra near each prime.** Every prime of `R` lies in the image
of `Spec B` for an étale `R`-algebra `B` over which the Azumaya algebra `A` is an algebra of
matrices of positive size. -/
theorem exists_etale_algEquiv_matrix [IsAzumaya R A] (p : PrimeSpectrum R) :
    ∃ d : ℕ, 0 < d ∧ ∃ (B : Type u) (_ : CommRing B) (_ : Algebra R B), Algebra.Etale R B ∧
      p ∈ Set.range (PrimeSpectrum.comap (algebraMap R B)) ∧
      Nonempty (B ⊗[R] A ≃ₐ[B] Matrix (Fin d) (Fin d) B) := by
  -- The fibre at `p` is central simple, so its dimension is a square.
  let k := p.asIdeal.ResidueField
  have := isSimpleRing k (k ⊗[R] A)
  have : Algebra.IsCentral k (k ⊗[R] A) := Algebra.IsCentral.instIsAzumaya
  obtain ⟨d, hd⟩ := IsSimpleRing.isSquare_finrank (K := k) (A := k ⊗[R] A)
  have hpos : 0 < Module.finrank k (k ⊗[R] A) :=
    ((TauCeti.Brauer.isAzumaya_iff_positive_fibres_mulLeftRight R A).mp ‹_›).1 p
  refine ⟨d, Nat.pos_of_ne_zero fun h ↦ ?_, exists_etale_algEquiv_matrix_of_rankAtStalk_eq
    ((Module.rankAtStalk_eq p).trans hd)⟩
  rw [hd, h] at hpos
  exact absurd hpos (lt_irrefl 0)

/-- **Azumaya algebras are the étale-local matrix algebras.** An `R`-algebra `A` is Azumaya if and
only if every prime of `R` lies in the image of `Spec B` for an étale `R`-algebra `B` over which `A`
is an algebra of matrices of positive size. -/
theorem iff_forall_exists_etale_algEquiv_matrix :
    IsAzumaya R A ↔ ∀ p : PrimeSpectrum R, ∃ d : ℕ, 0 < d ∧
      ∃ (B : Type u) (_ : CommRing B) (_ : Algebra R B), Algebra.Etale R B ∧
        p ∈ Set.range (PrimeSpectrum.comap (algebraMap R B)) ∧
        Nonempty (B ⊗[R] A ≃ₐ[B] Matrix (Fin d) (Fin d) B) := by
  refine ⟨fun _ ↦ exists_etale_algEquiv_matrix,
    fun h ↦ of_forall_exists_flat_finitePresentation fun p ↦ ?_⟩
  obtain ⟨d, hd, B, _, _, hB, hp, ⟨e⟩⟩ := h p
  have : NeZero d := ⟨hd.ne'⟩
  have : IsAzumaya B (Matrix (Fin d) (Fin d) B) := matrix B (Fin d)
  exact ⟨B, _, _, inferInstance, inferInstance, hp, of_AlgEquiv _ _ _ e.symm⟩

end IsAzumaya
