/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ThetaLift.FrobeniusCycle.Edge.Pairing
public import TauCeti.NumberTheory.ThetaLift.FrobeniusCycle.HalfwayLattice

/-!
# Divisibility of edge pairings against halfway lattices

A form in all halfway lattices pairs, under an edge pairing, with the Levi translate of a
monomial of large defect to a multiple of a power of `w`. Moving the translate across the
pairing turns it into the coefficient of a transposed translate of the form, which the root
lemma bounds.

This follows `New.FrobeniusCycle.IsEdgePairing.pow_dvd_pairing_letterRep` in
[lsernau/grh-lean, `New/UpperBound/ElementaryDivisors/Edges.lean`][source]
(Copyright 2026 Anthropic, PBC, Apache 2.0).

[source]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/ElementaryDivisors/Edges.lean
-/

public section

open Matrix TauCeti.GeneralLinear

namespace TauCeti.FrobeniusCycle

variable {W R : Type*} [CommRing W] [IsLocalRing W] [CommRing R] {N k n : ℕ}
  {T : FrobeniusCycle W R N} {c : R}

/-- If `w` is regular, a form `v` in all halfway lattices pairs, under the edge pairing `B`, with
the two-block Levi translate of the unit vector at a monomial `β` of defect at least `3j` at the
letter `i` along `(a, a')` to a multiple of `w ^ j`. In particular this holds whenever the defect
exceeds `3kj`. -/
theorem EdgePairing.pow_dvd_dotProduct_of_mem_allEdgesForms (B : EdgePairing T k n c)
    (hw : IsLeftRegular T.w) {r j : ℕ} {a a' : Fin k} (ha : (a : ℕ) < r) (ha' : r ≤ a')
    {v : Exponent N k n → R} (hv : v ∈ T.allEdgesForms k n r) {g : GL (Fin k) W}
    (hg : g ∈ leviSubgroup (twoBlockLabel r) W) (β : Exponent N k n) (i : ZMod N)
    (hβ : 3 * (j : ℝ) ≤ T.defect a a' i β.val) :
    T.w ^ j ∣ v ⬝ᵥ (diagonal B.weight *ᵥ (T.letterRep n g *ᵥ Pi.single β 1)) := by
  have hg' : (GeneralLinearGroup.transposeMulEquiv _ g).unop ∈
      leviSubgroup (twoBlockLabel r) W :=
    (mem_leviSubgroup _).mpr fun x y hxy ↦ by
      simpa using (mem_leviSubgroup _).mp hg y x (Ne.symm hxy)
  rw [B.dotProduct_diagonal_mulVec]
  simp only [dotProduct, mulVec_diagonal, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact (T.pow_dvd_letterRep_mulVec_of_mem_allEdgesForms hw ha ha' hv hg' β i hβ).mul_right _

end TauCeti.FrobeniusCycle
