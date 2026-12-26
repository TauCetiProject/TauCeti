/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Weyl.Affine.Basic
import TauCeti.LinearAlgebra.RootSystem.Chamber
import TauCeti.LinearAlgebra.RootSystem.CoweightLattice
import TauCeti.LinearAlgebra.RootSystem.Flip
import TauCeti.LinearAlgebra.RootSystem.Weyl.Affine.Alcove

/-!
# Minuscule coweights and the determinant of the Cartan matrix

Let `P` be a finite, reduced, irreducible, crystallographic root pairing over a linearly ordered
field, with a base `b`. If the determinant of the Cartan matrix is not `±1`, then there is a
dominant coweight at which every positive root is `0` or `1` and some simple root is `1`
(`RootPairing.Base.exists_minuscule_of_not_isUnit_det`). The roots need not span the weight space.

The determinant is `±1` exactly when every integer valued function on the simple roots is given by
an element of the coroot lattice. If some coweight `x` with integer values is not congruent to an
element of the coroot lattice, the affine Weyl group carries `x` to a point of the closed
fundamental alcove, by the Weyl group and a translation in the coroot lattice. There every positive
root is `0` or `1`, and not every simple root is `0`.

Among the irreducible types the determinant is `1` for `E₈`, `F₄` and `G₂`, and these have no
minuscule coweight, since every coefficient of the highest root is at least `2`.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4–6*, Ch. VI, §2.3, Proposition 6.
-/

public section

open Set

namespace RootPairing.Base

variable {ι K M N : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup M]
  [Module K M] [AddCommGroup N] [Module K N] [Finite ι] [Nonempty ι] {P : RootPairing ι K M N}
  [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible] (b : P.Base)

omit [LinearOrder K] [IsStrictOrderedRing K] [Finite ι] [Nonempty ι] [P.IsReduced]
  [P.IsIrreducible] in
/-- An element of the coroot lattice is an integral combination of the simple coroots, so the values
of the simple roots on it are the product of the Cartan matrix with the vector of coefficients. -/
private theorem exists_mulVec_eq_of_mem_corootSpan [CharZero K] {t : N} (ht : t ∈ P.corootSpan ℤ) :
    ∃ c : b.support → ℤ, ∀ i : b.support, P.root' i t = (b.cartanMatrix.mulVec c i : ℤ) := by
  rw [corootSpan, ← b.span_int_coroot_support, Set.image_eq_range,
    Submodule.mem_span_range_iff_exists_fun] at ht
  obtain ⟨c, rfl⟩ := ht
  refine ⟨c, fun i ↦ ?_⟩
  simp [Matrix.mulVec, dotProduct, cartanMatrix, cartanMatrixIn_def, ← P.algebraMap_pairingIn ℤ,
    mul_comm]

/-- **A minuscule coweight exists if the determinant of the Cartan matrix is not `±1`**, for a
finite, reduced, irreducible, crystallographic root pairing over a linearly ordered field: every
positive root takes the value `0` or `1` at `x`, and some simple root takes the value `1`. -/
theorem exists_minuscule_of_not_isUnit_det [DecidableEq b.support]
    (h : ¬ IsUnit b.cartanMatrix.det) :
    ∃ x : N, (∀ i, b.IsPos i → P.root' i x = 0 ∨ P.root' i x = 1) ∧
      ∃ i ∈ b.support, P.root' i x = 1 := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_surjective_iff_isUnit] at h
  simp only [Function.Surjective, not_forall, not_exists] at h
  obtain ⟨f, hf⟩ := h
  classical
  -- a point `x` where the simple roots take the values `f`
  obtain ⟨x, hx⟩ := b.exists_forall_root'_eq fun i ↦
    if hi : i ∈ b.support then (f ⟨i, hi⟩ : K) else 0
  replace hx (i : b.support) : P.root' i x = f i := by
    rw [hx i i.property, dite_eq_left i.property]
  have hxint : x ∈ P.coweightLattice := P.mem_coweightLattice.mpr fun i ↦
    P.flip.exists_intCast_eq_coroot'_of_forall_mem_support b.flip
      (fun j hj ↦ ⟨f ⟨j, by simpa using hj⟩, hx ⟨j, by simpa using hj⟩⟩) i
  obtain ⟨g, hg, hgx⟩ := exists_mem_apply_mem_closedFundamentalAlcove_of_affineCoreflection_mem b
    (fun i _ ↦ by simpa using P.affineCoreflection_mem_affineWeylGroup i 0)
    (by simpa using P.affineCoreflection_mem_affineWeylGroup b.highestRoot 1)
    (fun j ↦ by
      obtain ⟨n, hn⟩ := P.mem_coweightLattice.mp hxint j
      exact ⟨n - 1, by rw [hn]; exact_mod_cast sub_one_lt n⟩)
  obtain ⟨hl, h0⟩ := P.mem_affineWeylGroup_iff.mp hg
  have hsub : g x - x ∈ P.corootSpan ℤ := by
    rw [AffineEquiv.apply_eq_linear_add g x, add_sub_right_comm]
    exact add_mem (P.sub_mem_corootSpan_of_mem_closure_range_coreflection hl hxint) h0
  have hgint : g x ∈ P.coweightLattice := by
    simpa using add_mem (P.corootSpan_le_coweightLattice hsub) hxint
  have hval (i : ι) (hi : b.IsPos i) : P.root' i (g x) = 0 ∨ P.root' i (g x) = 1 := by
    obtain ⟨n, hn⟩ := P.mem_coweightLattice.mp hgint i
    have h1 := (abs_le.mp (abs_root'_le_one_of_mem_closedFundamentalAlcove hgx i)).2
    have h2 : 0 ≤ P.root' i (g x) :=
      P.flip.coroot'_nonneg_of_mem_posRoots b.flip
        ((mem_dominantChamber P.flip b.flip (g x)).mpr fun j hj ↦
          ((mem_closedFundamentalAlcove P b).mp hgx).1 j (by simpa using hj))
        ((TauCeti.mem_posRoots P.flip b.flip i).mpr (by simpa using hi))
    rw [hn] at h1 h2 ⊢
    norm_cast at h1 h2 ⊢
    omega
  refine ⟨g x, hval, ?_⟩
  by_contra! hne
  -- otherwise every simple root vanishes at `g x`, and `f` is in the image of the Cartan matrix
  obtain ⟨c, hc⟩ := b.exists_mulVec_eq_of_mem_corootSpan (neg_mem hsub)
  refine hf c (funext fun i ↦ ?_)
  have h1 := hc i
  rw [neg_sub, map_sub, hx, (hval i (b.isPos_of_mem_support i.property)).resolve_right
    (hne i i.property), sub_zero] at h1
  exact_mod_cast h1.symm

end RootPairing.Base
