/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Algebra.Module.Projective
import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.Algebra.Module.Projective.LinearMap
import TauCeti.LinearAlgebra.Dimension.Localization
import TauCeti.RingTheory.Semisimple.Multiplicity

/-!
# Maps from projective `ℤ_p[G]`-modules into reductions of lattices

Let `G` be a finite monoid. For lattices `M` and `N` (finitely generated `ℤ_p[G]`-modules,
torsion-free over `ℤ_p`) with isomorphic rationalizations, clearing denominators gives injective
`ℤ_p[G]`-linear maps `M → N` and `N → M`. Hence the free `ℤ_p`-modules `Hom(P, M)` and `Hom(P, N)`
have the same rank for every finitely generated `P`. When `P` is projective, the maps from `P` into
`M ⧸ p • M` are the reductions modulo `p` of `Hom(P, M)`. Therefore `P` has as many maps into
`M ⧸ p • M` as into `N ⧸ p • N`: the number of maps from a projective module into the reduction of a
lattice depends only on the rationalization of the lattice. Compare Serre's identity
`⟨P, d(E)⟩ = ⟨P ⊗ ℚ_p, E⟩` between the Cartan and decomposition maps, which also computes this
number. The lattices `M` and `N` need not be projective, and need not be isomorphic.

## Main results

* `TauCeti.natCard_linearMap_quotient_eq_of_tensorRat`: a finitely generated projective
  `ℤ_p[G]`-module has equally many maps into the reductions modulo `p` of two lattices with
  isomorphic rationalizations.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, second edition,
  Proposition (5.6.10).
* J.-P. Serre, *Linear Representations of Finite Groups*, Part III, §15–16 (the `cde` triangle).
* R. G. Swan, *Induced representations and projective modules*, Ann. of Math. 71 (1960).
-/

public section

namespace TauCeti

open scoped TensorProduct Pointwise

universe u v w x

section Lattice

variable {p : ℕ} [Fact p.Prime] {G : Type u} [Monoid G] [Finite G]

local notation "A" => MonoidAlgebra ℤ_[p] G

/-- **Maps from a projective module into reductions of rationally isomorphic lattices.** Let `P`
be a finitely generated projective `ℤ_p[G]`-module and `M`, `N` finitely generated
`ℤ_p[G]`-modules, torsion-free over `ℤ_p`, with `ℤ_p[G]`-isomorphic rationalizations
`M ⊗ ℚ_p ≃ N ⊗ ℚ_p`. Then there are as many `ℤ_p[G]`-linear maps from `P` to `M ⧸ p • M` as to
`N ⧸ p • N`.

The rational isomorphism gives injective maps `M → N` and `N → M`, so the free `ℤ_p`-modules
`Hom(P, M)` and `Hom(P, N)` have the same rank; the maps from `P` into a reduction are the
reductions modulo `p` of these modules. -/
theorem natCard_linearMap_quotient_eq_of_tensorRat (P : Type v) [AddCommGroup P] [Module A P]
    [Module.Finite A P] [Module.Projective A P]
    (M : Type w) [AddCommGroup M] [Module ℤ_[p] M] [Module A M] [IsScalarTower ℤ_[p] A M]
    [Module.Finite A M] [Module.IsTorsionFree ℤ_[p] M]
    (N : Type x) [AddCommGroup N] [Module ℤ_[p] N] [Module A N] [IsScalarTower ℤ_[p] A N]
    [Module.Finite A N] [Module.IsTorsionFree ℤ_[p] N]
    (h : Nonempty ((M ⊗[ℤ_[p]] ℚ_[p]) ≃ₗ[A] (N ⊗[ℤ_[p]] ℚ_[p]))) :
    Nat.card (P →ₗ[A] M ⧸ Ideal.span {(p : A)} • (⊤ : Submodule A M)) =
      Nat.card (P →ₗ[A] N ⧸ Ideal.span {(p : A)} • (⊤ : Submodule A N)) := by
  obtain ⟨e⟩ := h
  obtain ⟨f, hf⟩ := IsFractionRing.exists_injective_linearMap_of_injective ℚ_[p] e.toLinearMap
    e.injective
  obtain ⟨g, hg⟩ := IsFractionRing.exists_injective_linearMap_of_injective ℚ_[p]
    e.symm.toLinearMap e.symm.injective
  -- `Hom(P, M)` and `Hom(P, N)` are free of finite rank over `ℤ_p` and embed in each other.
  have : Module.Finite ℤ_[p] M := .trans A M
  have : Module.Finite ℤ_[p] N := .trans A N
  have hfP : Function.Injective (LinearMap.compRight (M := P) ℤ_[p] f) := fun a b hab ↦
    LinearMap.ext fun x ↦ hf (LinearMap.congr_fun hab x)
  have hgP : Function.Injective (LinearMap.compRight (M := P) ℤ_[p] g) := fun a b hab ↦
    LinearMap.ext fun x ↦ hg (LinearMap.congr_fun hab x)
  obtain ⟨E⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq <|
    (LinearMap.finrank_le_finrank_of_injective hfP).antisymm
      (LinearMap.finrank_le_finrank_of_injective hgP)
  -- The maps from `P` into a reduction are the reductions of the maps into the lattice.
  have hcast : (p : A) = algebraMap ℤ_[p] A p := (map_natCast _ p).symm
  rw [hcast, ← Nat.card_congr (quotientSMulTopLinearMapEquiv P (p : ℤ_[p])).toEquiv,
    ← Nat.card_congr (quotientSMulTopLinearMapEquiv P (p : ℤ_[p])).toEquiv]
  refine Nat.card_congr (Submodule.Quotient.equiv _ _ E ?_).toEquiv
  rw [Submodule.map_pointwise_smul, Submodule.map_top, LinearEquiv.range]

end Lattice

end TauCeti
