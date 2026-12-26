/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Pi.Basic
public import Mathlib.Algebra.Lie.Cochain
public import Mathlib.Algebra.Lie.Solvable
import TauCeti.Algebra.Lie.BaseChange.Perfect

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
  have hf : Submodule.span R {⁅a, b⁆ | (a : L i) (b : L i)} ≤ f.ker := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨a, b, rfl⟩
    have h := (mem_twoCocycle_iff_of_trivial _ _ _ _).mp hc
      (Pi.single i a) (Pi.single i b) (Pi.single j y)
    have hab := (LieHom.single R L i).map_lie a b
    simp only [LieHom.single_apply] at hab
    simpa [f, hab, LieAlgebra.Pi.lie_single_single_of_ne hij] using h.symm
  exact hf (TauCeti.LieAlgebra.mem_span_lie_of_derivedSeries_one_eq_top hi x)

/-- On a finite product of perfect factors, every two-cocycle with trivial coefficients
is the sum of its diagonal blocks. -/
theorem twoCocycle_apply_eq_sum [Fintype ι] (hc : c ∈ twoCocycle R (∀ i, L i) M)
    (hL : ∀ i, derivedSeries R (L i) 1 = ⊤) (x y : ∀ i, L i) :
    c x y = ∑ i, c (Pi.single i (x i)) (Pi.single i (y i)) := by
  conv_lhs => rw [← Finset.univ_sum_single x, ← Finset.univ_sum_single y]
  simp only [map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ Fintype.sum_eq_single i fun j hji ↦
    twoCocycle_apply_single_single_of_ne hc (hL j) hji _ _

end LieModule.Cohomology
