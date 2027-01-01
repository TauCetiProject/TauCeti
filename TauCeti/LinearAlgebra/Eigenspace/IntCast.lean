/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.RingTheory.Noetherian.Basic
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Basic
import TauCeti.LinearAlgebra.Eigenspace.Smul
import TauCeti.LinearAlgebra.Trace.Basic
import TauCeti.LinearAlgebra.Trace.Submodule

/-!
# Eigenspaces at the integers

Let `f` be an endomorphism of a module `M` over a commutative ring `R`, where `M` is torsion-free
as an abelian group (`HasUniqueDiv M`). The eigenspaces of `f` at the images of the integers in
`R` are its eigenspaces as an endomorphism of the abelian group `M`, so they are independent
even when `R` has zero divisors or positive characteristic. When `M` is moreover Noetherian, only
finitely many of them are nonzero. Mathlib's `Module.End.eigenspaces_iSupIndep` needs instead
that `R` is a domain and `M` is `R`-torsion-free.

The results on decompositions do not assume that `M` is torsion-free. If the eigenspaces at the
integers decompose a nontrivial `M`, then `R` has characteristic zero: in characteristic `q > 0` the
eigenspaces at `j` and `j + q` coincide.

Over a field, we say that `f` is diagonalizable with integer eigenvalues if the eigenspaces at the
integers span `M`. The trace of such an `f` is an integer. If moreover the characteristic is zero
and `M` is finite-dimensional, then the trace of `f ^ 2` is a positive integer unless `f = 0`.

## Main results

* `Module.End.iSupIndep_eigenspace_intCast`: the eigenspaces at the integers are independent.
* `Module.End.iSupIndep_eigenspace_sub_intCast`: so are the eigenspaces at `μ - j` for integers `j`.
* `Module.End.finite_ne_bot_eigenspace_intCast`: on a Noetherian module, only finitely many of
  them are nonzero.
* `Module.End.subsingleton_of_isInternal_eigenspace_intCast_of_charP_pos` and
  `Module.End.charZero_of_isInternal_eigenspace_intCast`: a nontrivial module that is the internal
  direct sum of the eigenspaces at the integers forces characteristic zero.
* `Module.End.iSup_eigenspace_intCast_ge_eq`: in positive characteristic, the eigenspaces at the
  integers `m ≥ n` have the same sum as those at all integers.
* `Module.End.trace_eq_sum_finrank_eigenspace_intCast_mul`: in characteristic zero, the
  trace of an endomorphism of a finite-dimensional space that is a scalar on each eigenspace of `f`
  at an integer, if these span the space.
* `Module.End.exists_intCast_eq_trace`: if `f` is diagonalizable with integer eigenvalues, then
  `tr f` is an integer.
* `Module.End.exists_natCast_eq_trace_mul_self`: if moreover `f ≠ 0`, the space is
  finite-dimensional and the characteristic is zero, then `tr (f ^ 2)` is a positive integer.
-/

public section

namespace Module.End

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- **In positive characteristic a decomposition into eigenspaces at the integers is trivial.** In
characteristic `q > 0`, the eigenspaces of `f` at the integers `j` and `j + q` coincide for every
`j`. If the eigenspaces at the integers decompose `M`, then independence makes them all trivial, and
`M` is trivial. -/
theorem subsingleton_of_isInternal_eigenspace_intCast_of_charP_pos {f : Module.End R M}
    (hf : DirectSum.IsInternal fun j : ℤ ↦ f.eigenspace (j : R)) {q : ℕ} [CharP R q] (hq : 0 < q) :
    Subsingleton M := by
  -- The eigenspaces at the integers `j` and `j + q` coincide, so independence kills them all.
  have hbot (j : ℤ) : f.eigenspace (j : R) = ⊥ := by
    have hne : j ≠ j + q := by omega
    have hcoe : (((j + q : ℤ)) : R) = (j : R) := by
      push_cast
      rw [CharP.cast_eq_zero, add_zero]
    have hd := hf.submodule_iSupIndep.pairwiseDisjoint hne
    simp only [Function.onFun, hcoe] at hd
    exact disjoint_self.mp hd
  have htop := hf.submodule_iSup_eq_top
  simp only [hbot, iSup_bot] at htop
  exact (Submodule.subsingleton_iff R).mp (subsingleton_of_bot_eq_top htop)

/-- **A decomposition into eigenspaces at the integers forces characteristic zero.** If a nontrivial
module over `R` is the internal direct sum of the eigenspaces of an endomorphism at the integers,
then `R` has characteristic zero. -/
theorem charZero_of_isInternal_eigenspace_intCast [Nontrivial M] {f : Module.End R M}
    (hf : DirectSum.IsInternal fun j : ℤ ↦ f.eigenspace (j : R)) : CharZero R := by
  obtain ⟨q, hq⟩ := CharP.exists R
  obtain rfl | hq0 := q.eq_zero_or_pos
  · exact CharP.charP_to_charZero R
  · exact absurd (subsingleton_of_isInternal_eigenspace_intCast_of_charP_pos hf hq0)
      (not_subsingleton M)

/-- In positive characteristic the filtration by the integer eigenvalues is constant, since the
eigenspaces at `m` and `m + p` coincide. -/
theorem iSup_eigenspace_intCast_ge_eq (p : ℕ) [NeZero p] [CharP R p] (f : End R M) (n : ℤ) :
    ⨆ (m : ℤ) (_ : n ≤ m), f.eigenspace (m : R) = ⨆ m : ℤ, f.eigenspace (m : R) := by
  refine le_antisymm (iSup₂_le fun m _ ↦ le_iSup (fun m : ℤ ↦ f.eigenspace (m : R)) m)
    (iSup_le fun m ↦ ?_)
  have hp : (1 : ℤ) ≤ p := by exact_mod_cast NeZero.one_le
  refine le_iSup₂_of_le (f := fun (m : ℤ) (_ : n ≤ m) ↦ f.eigenspace (m : R)) (m + p * |n - m|)
    (by nlinarith [le_abs_self (n - m), abs_nonneg (n - m)]) (le_of_eq ?_)
  simp

variable [HasUniqueDiv M]

/-- The eigenspaces at the integers of an endomorphism of a module that is torsion-free as an
abelian group are independent: they are its eigenspaces as an endomorphism of the abelian group. -/
theorem iSupIndep_eigenspace_intCast (f : Module.End R M) :
    iSupIndep fun j : ℤ ↦ f.eigenspace (j : R) := by
  have hE (j : ℤ) : (f.eigenspace (j : R)).restrictScalars ℤ =
      eigenspace (f.restrictScalars ℤ) j := by
    ext v
    simp [Int.cast_smul_eq_zsmul]
  intro j
  simpa [← Submodule.disjoint_restrictScalars_iff ℤ, hE] using
    eigenspaces_iSupIndep (f.restrictScalars ℤ) j

/-- The eigenspaces at the integer translates `μ - j` of a scalar `μ`, for an endomorphism of a
module that is torsion-free as an abelian group, are independent. -/
theorem iSupIndep_eigenspace_sub_intCast (f : Module.End R M) (μ : R) :
    iSupIndep fun j : ℤ ↦ f.eigenspace (μ - j) := by
  simpa only [eigenspace_algebraMap_sub] using
    iSupIndep_eigenspace_intCast (algebraMap R (Module.End R M) μ - f)

/-- Only finitely many eigenspaces at the integers of an endomorphism of a Noetherian module that
is torsion-free as an abelian group are nonzero, since they are independent. -/
theorem finite_ne_bot_eigenspace_intCast [IsNoetherian R M] (f : Module.End R M) :
    {j : ℤ | f.eigenspace (j : R) ≠ ⊥}.Finite :=
  Submodule.finite_ne_bot_of_iSupIndep f.iSupIndep_eigenspace_intCast

section Field

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {f : End K V}

/-- If the eigenspaces of `f` at the integers span the space, then the trace of `f` is an
integer. -/
theorem exists_intCast_eq_trace (hf : ⨆ n : ℤ, f.eigenspace (n : K) = ⊤) :
    ∃ m : ℤ, (m : K) = LinearMap.trace K V f := by
  classical
  by_cases hV : Module.Finite K V
  · have hfin : {μ : K | f.eigenspace μ ≠ ⊥}.Finite :=
      WellFoundedGT.finite_ne_bot_of_iSupIndep f.eigenspaces_iSupIndep
    have htop : ⨆ μ, f.eigenspace μ = ⊤ :=
      top_le_iff.mp (hf ▸ iSup_le fun n : ℤ ↦ le_iSup f.eigenspace (n : K))
    rw [LinearMap.trace_eq_sum_finrank_mul_of_isInternal (a := id)
      (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top f.eigenspaces_iSupIndep htop)
      hfin (fun μ x hx ↦ mem_eigenspace_iff.mp hx) fun μ hμ _ ↦ hfin.mem_toFinset.mpr hμ]
    refine RingHom.mem_range.mp (sum_mem (S := (Int.castRingHom K).range) fun μ hμ ↦
      mul_mem (natCast_mem _ _) ?_)
    obtain ⟨v, hv, hv₀⟩ := (Submodule.ne_bot_iff _).mp (hfin.mem_toFinset.mp hμ)
    obtain ⟨n, -, hn⟩ := exists_ne_bot_and_eq_of_iSup_eq_top hf (fun _ ↦ le_rfl) hv₀
      (mem_eigenspace_iff.mp hv)
    exact ⟨n, hn⟩
  · exact ⟨0, by rw [Int.cast_zero, TauCeti.LinearMap.trace_eq_zero_of_not_finite hV,
      LinearMap.zero_apply]⟩

variable [CharZero K] [FiniteDimensional K V]

/-- Let `V` be a finite-dimensional space over a field of characteristic zero. Suppose that the
eigenspaces of `f` at the integers span `V`, and that `g` acts on the eigenspace of `f` at `n` as
the scalar `a n`. Then the trace of `g` is the sum of `dim V_n * a n` over any finite set containing
the eigenvalues `n` of `f` with `a n ≠ 0`. -/
theorem trace_eq_sum_finrank_eigenspace_intCast_mul (hf : ⨆ n : ℤ, f.eigenspace (n : K) = ⊤)
    {g : End K V} {a : ℤ → K} (hg : ∀ n : ℤ, ∀ x ∈ f.eigenspace (n : K), g x = a n • x)
    {s : Finset ℤ} (hs : ∀ n : ℤ, f.eigenspace (n : K) ≠ ⊥ → a n ≠ 0 → n ∈ s) :
    LinearMap.trace K V g = ∑ n ∈ s, (finrank K (f.eigenspace (n : K)) : K) * a n := by
  classical
  have hind : iSupIndep fun n : ℤ ↦ f.eigenspace (n : K) :=
    f.eigenspaces_iSupIndep.comp Int.cast_injective
  exact LinearMap.trace_eq_sum_finrank_mul_of_isInternal
    (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hind hf)
    (WellFoundedGT.finite_ne_bot_of_iSupIndep hind) hg hs

/-- Let `V` be a finite-dimensional space over a field of characteristic zero. If the eigenspaces
of `f` at the integers span `V` and `f ≠ 0`, then the trace of `f ^ 2` is a nonzero
natural number: it is the sum of `dim V_n * n ^ 2`. -/
theorem exists_natCast_eq_trace_mul_self (hf : ⨆ n : ℤ, f.eigenspace (n : K) = ⊤) (hf₀ : f ≠ 0) :
    ∃ m : ℕ, (m : K) ≠ 0 ∧ (m : K) = LinearMap.trace K V (f * f) := by
  have hfin : {n : ℤ | f.eigenspace (n : K) ≠ ⊥}.Finite :=
    WellFoundedGT.finite_ne_bot_of_iSupIndep (f.eigenspaces_iSupIndep.comp Int.cast_injective)
  refine ⟨∑ n ∈ hfin.toFinset, finrank K (f.eigenspace (n : K)) * n.natAbs ^ 2, ?_, ?_⟩
  · obtain ⟨n, hn₀, hn⟩ : ∃ n : ℤ, n ≠ 0 ∧ f.eigenspace (n : K) ≠ ⊥ := by
      by_contra! H
      refine hf₀ (LinearMap.ker_eq_top.mp (top_le_iff.mp (hf ▸ iSup_le fun n ↦ ?_)))
      rcases eq_or_ne n 0 with rfl | hn
      · rw [Int.cast_zero, eigenspace_zero]
      · exact (H n hn).trans_le bot_le
    refine Nat.cast_ne_zero.mpr (Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
      ⟨n, hfin.mem_toFinset.mpr hn, ?_⟩).ne'
    exact Nat.mul_pos (Submodule.one_le_finrank_iff.mpr hn) (pow_pos (Int.natAbs_pos.mpr hn₀) 2)
  · rw [trace_eq_sum_finrank_eigenspace_intCast_mul hf (a := fun n ↦ (n : K) ^ 2)
      (fun n x hx ↦ ?_) fun n hn _ ↦ hfin.mem_toFinset.mpr hn]
    · push_cast
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [← Int.cast_natCast (R := K) n.natAbs, ← Int.cast_pow, Int.natAbs_sq, Int.cast_pow]
    · rw [mem_eigenspace_iff] at hx
      rw [mul_apply_eq_comp, hx, map_smul, hx, smul_smul, sq]

end Field

end Module.End
