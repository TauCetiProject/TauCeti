/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import TauCeti.Algebra.Polynomial.Roots
public import TauCeti.LinearAlgebra.End.Aeval

import TauCeti.Algebra.Polynomial.RingDivision
import TauCeti.LinearAlgebra.Charpoly.Aeval.Basic
import TauCeti.LinearAlgebra.Charpoly.CoprimeFactor
import TauCeti.LinearAlgebra.Eigenspace.Aeval

/-!
# The part of an endomorphism cut out by a predicate on its eigenvalues

Let `F` be an endomorphism of a finite-dimensional vector space `V` over a field `K`, and `P` a
predicate on `K`. The factor `Polynomial.rootsFactor P F.charpoly` is the product of the linear
factors `X - α` over the characteristic roots `α` of `F` in `K` that satisfy `P`, with
multiplicity. This file studies the kernel of its value at `F`, the part of `V` on which `F` has
its eigenvalues in `P`.

This kernel is the sum of the maximal generalized eigenspaces of `F` at the eigenvalues satisfying
`P`, it is `F`-stable (`Module.End.mapsTo_ker_aeval`), the restriction of `F` to it has the factor
itself as characteristic polynomial, and its dimension is the number of characteristic roots
satisfying `P`. It is the largest `F`-stable subspace on which the characteristic polynomial of
`F` splits with all roots satisfying `P`, and a linear map intertwining `F` with an endomorphism
`G` carries it into the corresponding kernel for `G`. For a family of pairwise disjoint
predicates the kernels are independent, and when the characteristic polynomial of `F` splits and
each of its roots satisfies exactly one predicate of a finite family, they span `V`. No
semisimplicity is assumed.

## Main results

* `Module.End.ker_aeval_rootsFactor_eq_iSup_maxGenEigenspace`: the kernel is the sum of the
  maximal generalized eigenspaces at the eigenvalues satisfying `P`.
* `Module.End.charpoly_restrict_ker_aeval_rootsFactor`,
  `Module.End.finrank_ker_aeval_rootsFactor`: the restriction of `F` to the kernel.
* `Module.End.iSupIndep_ker_aeval_rootsFactor`, `Module.End.iSup_ker_aeval_rootsFactor_eq_top`:
  independence for disjoint predicates, and spanning for predicates partitioning the roots of a
  split characteristic polynomial.
* `LinearMap.map_ker_aeval_rootsFactor_le`: equivariant maps preserve the kernels.
* `Module.End.le_ker_aeval_rootsFactor`: the kernel contains every `F`-stable subspace on which
  the characteristic polynomial of `F` splits and all its roots satisfy `P`.
-/

public section

open Module Polynomial

namespace Module.End

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {F : End K V} {P : K → Prop} [DecidablePred P]

/-- The characteristic polynomial of `F` is the product of `rootsFactor P F.charpoly` and a
complementary factor coprime to `rootsFactor P p` for every polynomial `p`. -/
private theorem exists_charpoly_eq_rootsFactor_mul (F : End K V) (P : K → Prop)
    [DecidablePred P] :
    ∃ B, F.charpoly = rootsFactor P F.charpoly * B ∧
      ∀ p : K[X], IsCoprime (rootsFactor P p) B := by
  obtain ⟨B, hB⟩ := rootsFactor_dvd P F.charpoly
  exact ⟨B, hB, isCoprime_rootsFactor_of_eq_mul F.charpoly_monic.ne_zero hB⟩

/-- The characteristic polynomial of the restriction of `F` to the kernel of
`rootsFactor P F.charpoly` at `F` is that factor: the product of the linear factors `X - α` over
the characteristic roots `α` of `F` satisfying `P`, with multiplicity. -/
@[simp]
theorem charpoly_restrict_ker_aeval_rootsFactor :
    (F.restrict (mapsTo_ker_aeval F (rootsFactor P F.charpoly))).charpoly =
      rootsFactor P F.charpoly := by
  obtain ⟨B, hB, hc⟩ := exists_charpoly_eq_rootsFactor_mul F P
  exact LinearMap.charpoly_restrict_ker_aeval hB (hc _) (monic_rootsFactor _ _)

/-- The dimension of the kernel of `rootsFactor P F.charpoly` at `F` is the number of
characteristic roots of `F` satisfying `P`, counted with multiplicity. -/
@[simp]
theorem finrank_ker_aeval_rootsFactor :
    finrank K (LinearMap.ker (aeval F (rootsFactor P F.charpoly))) =
      F.charpoly.roots.countP P := by
  rw [← LinearMap.charpoly_natDegree (F.restrict (mapsTo_ker_aeval F _)),
    charpoly_restrict_ker_aeval_rootsFactor, natDegree_rootsFactor,
    Multiset.countP_eq_card_filter]

/-- The kernel of `rootsFactor P F.charpoly` at `F` is zero exactly when no characteristic root
of `F` satisfies `P`. -/
theorem ker_aeval_rootsFactor_eq_bot_iff :
    LinearMap.ker (aeval F (rootsFactor P F.charpoly)) = ⊥ ↔ ∀ α ∈ F.charpoly.roots, ¬P α := by
  rw [← Submodule.finrank_eq_zero, finrank_ker_aeval_rootsFactor, Multiset.countP_eq_zero]

/-- If the characteristic polynomial of `F` splits, the kernel of `rootsFactor P F.charpoly` at
`F` is the whole space exactly when every characteristic root of `F` satisfies `P`. -/
theorem ker_aeval_rootsFactor_eq_top_iff (hs : F.charpoly.Splits) :
    LinearMap.ker (aeval F (rootsFactor P F.charpoly)) = ⊤ ↔ ∀ α ∈ F.charpoly.roots, P α := by
  refine ⟨fun h α hα ↦ ?_, fun h ↦ ?_⟩
  · have h0 : aeval F (rootsFactor P F.charpoly) = 0 := LinearMap.ker_eq_top.1 h
    have hα' : α ∈ (rootsFactor P F.charpoly).roots := by
      refine (mem_roots (rootsFactor_ne_zero _ _)).2 ?_
      simpa using LinearMap.aeval_eq_zero_of_mem_aroots_of_aeval_eq_zero F h0 (S := K)
        (by simpa using hα)
    rw [roots_rootsFactor] at hα'
    exact (Multiset.mem_filter.1 hα').2
  · rw [rootsFactor_eq_self F.charpoly_monic hs h, LinearMap.aeval_self_charpoly,
      LinearMap.ker_zero]

/-- The kernel of `rootsFactor P F.charpoly` at `F` is the sum of the maximal generalized
eigenspaces of `F` at the eigenvalues `α` satisfying `P`. -/
theorem ker_aeval_rootsFactor_eq_iSup_maxGenEigenspace :
    LinearMap.ker (aeval F (rootsFactor P F.charpoly)) =
      ⨆ (α : K) (_ : P α), F.maxGenEigenspace α := by
  classical
  refine le_antisymm ?_ (iSup₂_le fun α hα ↦ ?_)
  · -- The factor is the product of the powers `(X - C α) ^ m` over its distinct roots `α`, which
    -- are pairwise coprime, so its kernel is spanned by generalized eigenspaces.
    rw [rootsFactor_def, Finset.prod_multiset_map_count,
      ← iSup_ker_aeval_eq_ker_aeval_prod F fun α _ α' _ h ↦
        (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 h).isUnit).pow]
    refine iSup₂_le fun α hα ↦ ?_
    rw [← genEigenspace_nat_eq_ker_aeval]
    exact (F.genEigenspace_le_maximal α _).trans
      (le_iSup₂_of_le α (Multiset.mem_filter.1 (Multiset.mem_toFinset.1 hα)).2 le_rfl)
  · -- The complementary factor `B` does not vanish at `α`, so `(X - C α) ^ n` is coprime to it.
    obtain ⟨B, hB⟩ := rootsFactor_dvd P F.charpoly
    rw [F.maxGenEigenspace_eq_genEigenspace_finrank, genEigenspace_nat_eq_ker_aeval]
    exact ker_aeval_le_ker_aeval_of_isCoprime (hB ▸ F.aeval_self_charpoly)
      (((isCoprime_X_sub_C_iff_isUnit_eval _).2 (isUnit_iff_ne_zero.2
        (eval_ne_zero_of_eq_rootsFactor_mul F.charpoly_monic.ne_zero hB hα))).pow_left)

/-- For a family of pairwise disjoint predicates `P i`, the kernels of the factors
`rootsFactor (P i) F.charpoly` at `F` are independent. -/
theorem iSupIndep_ker_aeval_rootsFactor {ι : Type*} {P : ι → K → Prop}
    [∀ i, DecidablePred (P i)] (h : Pairwise fun i j ↦ ∀ a, P i a → ¬P j a) :
    iSupIndep fun i ↦ LinearMap.ker (aeval F (rootsFactor (P i) F.charpoly)) :=
  iSupIndep_ker_aeval F fun _ _ hij ↦ isCoprime_rootsFactor_of_disjoint (h hij) _ _

/-- If the characteristic polynomial of `F` splits and each of its roots satisfies `P i` for
exactly one `i` in a finite set `S`, the kernels of the factors `rootsFactor (P i) F.charpoly` at
`F` over `i ∈ S` span the whole space. -/
theorem iSup_ker_aeval_rootsFactor_eq_top {ι : Type*} {S : Finset ι} {P : ι → K → Prop}
    [∀ i, DecidablePred (P i)] (hs : F.charpoly.Splits)
    (h : ∀ a ∈ F.charpoly.roots, ∃! i, i ∈ S ∧ P i a) :
    ⨆ i ∈ S, LinearMap.ker (aeval F (rootsFactor (P i) F.charpoly)) = ⊤ := by
  -- Two factors indexed by distinct elements of `S` share no root, so they are coprime.
  have hc : (S : Set ι).Pairwise fun i j ↦
      IsCoprime (rootsFactor (P i) F.charpoly) (rootsFactor (P j) F.charpoly) :=
    fun i hi j hj hij ↦ isCoprime_rootsFactor_iff.2 fun a ha hia ↦ isUnit_iff_ne_zero.2 fun h0 ↦ by
      have haj := (mem_roots (rootsFactor_ne_zero (P j) F.charpoly)).2 h0
      rw [roots_rootsFactor] at haj
      exact hij ((h a ha).unique ⟨hi, hia⟩ ⟨hj, (Multiset.mem_filter.1 haj).2⟩)
  rw [iSup_ker_aeval_eq_ker_aeval_prod F hc, prod_rootsFactor F.charpoly_monic hs h,
    LinearMap.aeval_self_charpoly, LinearMap.ker_zero]

/-- **Functoriality.** A linear map `u` intertwining `F` and `G` carries the kernel of
`rootsFactor P F.charpoly` at `F` into the kernel of `rootsFactor P G.charpoly` at `G`. -/
theorem _root_.LinearMap.map_ker_aeval_rootsFactor_le {W : Type*} [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] (u : V →ₗ[K] W) {F : End K V} {G : End K W} (hu : G ∘ₗ u = u ∘ₗ F) :
    (LinearMap.ker (aeval F (rootsFactor P F.charpoly))).map u ≤
      LinearMap.ker (aeval G (rootsFactor P G.charpoly)) := by
  obtain ⟨B, hB, hc⟩ := exists_charpoly_eq_rootsFactor_mul G P
  exact map_ker_aeval_le_ker_aeval_of_isCoprime hu (hB ▸ LinearMap.aeval_self_charpoly G)
    (hc F.charpoly)

/-- An `F`-stable subspace `U` on which the characteristic polynomial of `F` splits and has all
its roots satisfying `P` lies in the kernel of `rootsFactor P F.charpoly` at `F`. -/
theorem le_ker_aeval_rootsFactor {U : Submodule K V} (hU : U ≤ U.comap F)
    (hs : (F.restrict hU).charpoly.Splits) (h : ∀ α ∈ (F.restrict hU).charpoly.roots, P α) :
    U ≤ LinearMap.ker (aeval F (rootsFactor P F.charpoly)) := by
  have := U.subtype.map_ker_aeval_rootsFactor_le (P := P) (F := F.restrict hU) (G := F)
    (by ext; simp)
  rwa [(ker_aeval_rootsFactor_eq_top_iff hs).2 h, Submodule.map_top, Submodule.range_subtype]
    at this

end Module.End

