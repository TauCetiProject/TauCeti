/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Pi.Basic
public import Mathlib.Algebra.Lie.Cochain
public import Mathlib.Algebra.Lie.Solvable
import TauCeti.Algebra.Lie.Solvable.Basic
import TauCeti.LinearAlgebra.BilinearMap.Sum

/-!
# Two-cocycles on products of perfect Lie algebras

A two-cocycle with trivial coefficients vanishes on pairs from distinct factors as soon
as the first factor is perfect. On a finite product of perfect Lie algebras this recovers
the cocycle itself from its diagonal restrictions, before passing to cohomology.
The argument follows the diagonal decomposition in `TauCeti.Algebra.Lie.InvariantForm.Pi`,
using the cocycle identity in place of invariance.
-/

public section

namespace LieModule.Cohomology

open LieAlgebra

variable {ι R M : Type*} {L : ι → Type*} [CommRing R] [DecidableEq ι]
  [∀ i, LieRing (L i)] [∀ i, LieAlgebra R (L i)]
  [AddCommGroup M] [Module R M] [LieRingModule (∀ i, L i) M]
  [LieModule R (∀ i, L i) M] [LieModule.IsTrivial (∀ i, L i) M]
  {c : twoCochain R (∀ i, L i) M}

/-- A perfect factor has zero mixed terms with every other factor in a two-cocycle
with trivial coefficients. -/
theorem twoCocycle_apply_single_single_of_ne (hc : c ∈ twoCocycle R (∀ i, L i) M)
    {i j : ι} (hi : derivedSeries R (L i) 1 = ⊤) (hij : i ≠ j) (x : L i) (y : L j) :
    c (Pi.single i x) (Pi.single j y) = 0 := by
  let f := c.val.flip (Pi.single j y) ∘ₗ LinearMap.single R L i
  have hf (a b : L i) : f ⁅a, b⁆ = 0 := by
    have h := (mem_twoCocycle_iff_of_trivial _ _ _ _).mp hc
      (Pi.single i a) (Pi.single i b) (Pi.single j y)
    have hab := (LieHom.single R L i).map_lie a b
    simp only [LieHom.single_apply] at hab
    simpa [f, hab, LieAlgebra.Pi.lie_single_single_of_ne hij] using h.symm
  have hx : x ∈ derivedSeries R (L i) 1 := hi ▸ LieSubmodule.mem_top x
  simpa [f] using LinearMap.mem_ker.mp (derivedSeries_one_le_ker f hf hx)

/-- On a finite product of perfect factors, every two-cocycle with trivial coefficients
is the sum of its diagonal blocks. -/
theorem twoCocycle_apply_eq_sum [Fintype ι] (hc : c ∈ twoCocycle R (∀ i, L i) M)
    (hL : ∀ i, derivedSeries R (L i) 1 = ⊤) (x y : ∀ i, L i) :
    c x y = ∑ i, c (Pi.single i (x i)) (Pi.single i (y i)) :=
  c.val.apply_eq_sum_single_of_ne
    (fun i _ hij ↦ twoCocycle_apply_single_single_of_ne hc (hL i) hij) x y

end LieModule.Cohomology
