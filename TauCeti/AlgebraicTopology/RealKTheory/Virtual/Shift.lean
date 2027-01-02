/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.RealKTheory.Virtual.Family
public import TauCeti.AlgebraicTopology.RealKTheory.Virtual.Rank
public import TauCeti.Algebra.Star.PartialIsometry
public import TauCeti.AlgebraicTopology.RealKTheory.Virtual.Universe

/-!
# Orthogonalizing a tuple by Hilbert space shifts

Moving each pair to its own block gives a tuple isomorphic to the original
one in the product category. Thus the inclusion of orthogonal tuples is an
equivalence, even though its objects form a proper subset in arity at least two.
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace TauCeti.RealKTheory.Virtual

section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {X Y : Pair E} {u v : E →L[ℝ] E}

/-- An isometry onto each target summand has zero complement. -/
def Emb.ofPartialIsometries (hu : star u * u = X.p) (hu' : u * star u = Y.p)
    (hv : star v * v = X.q) (hv' : v * star v = Y.q) : Emb X Y := by
  have up : u * X.p = u := by
    rw [← hu, (IsStarPartialIsometry.of_star_mul_self_eq X.hp hu).mul_star_mul_self_assoc]
  have vq : v * X.q = v := by
    rw [← hv, (IsStarPartialIsometry.of_star_mul_self_eq X.hq hv).mul_star_mul_self_assoc]
  refine ⟨u, v, 0, hu, hv, ?_, ?_, up, ?_, vq, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hu', sub_self, mul_zero]
  · rw [hv', sub_self, zero_mul]
  · rw [← hu', mul_assoc, hu, up]
  · rw [← hv', mul_assoc, hv, vq]
  · exact zero_mul _
  · exact mul_zero _
  · exact zero_mul _
  · exact mul_zero _

/-- Two partial isometries with the specified initial and final projections
identify the pairs. Their adjoints give the inverse. -/
def Pair.isoOfPartialIsometries (hu : star u * u = X.p) (hu' : u * star u = Y.p)
    (hv : star v * v = X.q) (hv' : v * star v = Y.q) : X ≅ Y where
  hom := Emb.ofPartialIsometries hu hu' hv hv'
  inv := Emb.ofPartialIsometries (u := star u) (v := star v)
    (by rwa [star_star]) (by rwa [star_star]) (by rwa [star_star]) (by rwa [star_star])
  hom_inv_id := by
    apply Emb.ext <;> simp [Emb.ofPartialIsometries, hu, hv]
  inv_hom_id := by
    apply Emb.ext <;> simp [Emb.ofPartialIsometries, hu', hv']

end

variable {n : ℕ}

theorem shift_mul_initial (i : Fin n) {p : Op} (hp : IsStarProjection p) :
    star (shift n i * p) * (shift n i * p) = p := by
  rw [star_mul, mul_assoc, ← mul_assoc (star (shift n i)), shift_star_mul, one_mul,
    hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq]

theorem shift_mul_final (i : Fin n) {p : Op} (hp : IsStarProjection p) :
    shift n i * p * star (shift n i * p) = shift n i * p * star (shift n i) := by
  rw [star_mul, hp.isSelfAdjoint.star_eq, ← mul_assoc, mul_assoc (shift n i) p,
    hp.isIdempotentElem.eq]

theorem shift_projection (i : Fin n) {p : Op} (hp : IsStarProjection p) :
    IsStarProjection (shift n i * p * star (shift n i)) := by
  rw [← shift_mul_final i hp, ← isStarPartialIsometry_iff_isStarProjection_mul_star_self,
    isStarPartialIsometry_iff_isStarProjection_star_mul_self, shift_mul_initial i hp]
  exact hp

theorem shift_orthogonal_blocks {i j : Fin n} (h : i ≠ j) (p q : Op) :
    shift n i * p * star (shift n i) * (shift n j * q * star (shift n j)) = 0 := by
  rw [mul_assoc, ← mul_assoc (star (shift n i)), ← mul_assoc (star (shift n i)),
    shift_star_mul_of_ne h, zero_mul, zero_mul, mul_zero]

/-- Simultaneous orthogonalization in the two gradings. -/
def shiftedFam (X : Fin n → Pair U) : Fam U n where
  x i :=
    { p := shift n i * (X i).p * star (shift n i)
      q := shift n i * (X i).q * star (shift n i)
      hp := shift_projection i (X i).hp
      hq := shift_projection i (X i).hq
      fp := finiteDimensional_conj _ (X i).fp
      fq := finiteDimensional_conj _ (X i).fq }
  ortho _ _ h := ⟨shift_orthogonal_blocks h _ _, shift_orthogonal_blocks h _ _⟩

/-- The shift only changes the position of each summand in the universe. -/
def shiftedFamIso (X : Fin n → Pair U) : (forgetFam U n).obj (shiftedFam X) ≅ X :=
  (Pi.isoMk fun i ↦ Pair.isoOfPartialIsometries (shift_mul_initial i (X i).hp)
    (shift_mul_final i (X i).hp) (shift_mul_initial i (X i).hq)
    (shift_mul_final i (X i).hq)).symm

instance (n : ℕ) : (forgetFam U n).EssSurj where
  mem_essImage X := ⟨shiftedFam X, ⟨shiftedFamIso X⟩⟩

instance (n : ℕ) : (forgetFam U n).IsEquivalence where

end TauCeti.RealKTheory.Virtual

end

end
