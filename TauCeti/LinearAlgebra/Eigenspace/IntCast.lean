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
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Lagrange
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

Over a field, we say that `f` has integer eigenvalues if the eigenspaces at the integers span `M`.
This passes to invariant subspaces. The trace of such an `f` is an integer, and in characteristic
zero the trace of `f ^ 2` is a positive integer unless `f = 0`.

## Main results

* `Module.End.iSupIndep_eigenspace_intCast`: the eigenspaces at the integers are independent.
* `Module.End.finite_ne_bot_eigenspace_intCast`: on a Noetherian module, only finitely many of
  them are nonzero.
* `Module.End.subsingleton_of_isInternal_eigenspace_intCast_of_charP_pos` and
  `Module.End.charZero_of_isInternal_eigenspace_intCast`: a nontrivial module that is the internal
  direct sum of the eigenspaces at the integers forces characteristic zero.
* `Module.End.iSup_eigenspace_intCast_restrict_eq_top`: the restriction to an invariant subspace of
  an endomorphism with integer eigenvalues has integer eigenvalues.
* `Module.End.trace_eq_sum_finrank_eigenspace_intCast_mul`: the trace of an endomorphism that is a
  scalar on each eigenspace of `f` at an integer.
* `Module.End.exists_intCast_eq_trace` and `Module.End.exists_natCast_eq_trace_mul_self`: if `f` has
  integer eigenvalues, then `tr f` is an integer, and in characteristic zero `tr (f ^ 2)` is a
  positive integer or `f = 0`.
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

/-- Only finitely many eigenspaces at the integers of an endomorphism of a Noetherian module that
is torsion-free as an abelian group are nonzero, since they are independent. -/
theorem finite_ne_bot_eigenspace_intCast [IsNoetherian R M] (f : Module.End R M) :
    {j : ℤ | f.eigenspace (j : R) ≠ ⊥}.Finite :=
  Submodule.finite_ne_bot_of_iSupIndep f.iSupIndep_eigenspace_intCast

section Field

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {f : End K V}

/-- If the eigenspaces of `f` at the integers span the space, then every eigenvalue of `f` is an
integer. -/
theorem HasEigenvalue.exists_intCast_eq {μ : K} (hμ : f.HasEigenvalue μ)
    (hf : ⨆ n : ℤ, f.eigenspace (n : K) = ⊤) : ∃ n : ℤ, (n : K) = μ := by
  by_contra! H
  refine hμ (disjoint_self.mp ((f.eigenspaces_iSupIndep μ).mono_right (le_top.trans ?_)))
  rw [← hf]
  exact iSup_le fun n ↦
    le_iSup₂_of_le (f := fun ν (_ : ν ≠ μ) ↦ f.eigenspace ν) (n : K) (H n) le_rfl

/-- If the eigenspaces of `f` at the integers span the space, then those of the restriction of `f`
to an invariant subspace `W` span `W`: by Lagrange interpolation, the components of a vector of `W`
in the eigenspaces are the values on it of polynomials in `f`. -/
theorem iSup_eigenspace_intCast_restrict_eq_top (hf : ⨆ n : ℤ, f.eigenspace (n : K) = ⊤)
    {W : Submodule K V} (hW : ∀ w ∈ W, f w ∈ W) :
    ⨆ n : ℤ, eigenspace (f.restrict hW) (n : K) = ⊤ := by
  classical
  refine top_le_iff.mp fun w _ ↦ ?_
  have hw : (w : V) ∈ ⨆ μ, f.eigenspace μ :=
    (iSup_le fun n : ℤ ↦ le_iSup f.eigenspace (n : K) : _ ≤ _) (hf ▸ Submodule.mem_top)
  obtain ⟨x, hx, hxw⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp hw
  have hxW (μ : K) (hμ : μ ∈ x.support) : x μ ∈ W := by
    have h : (Lagrange.basis x.support id μ).aeval f (w : V) = x μ := by
      rw [← hxw, Finsupp.sum, map_sum, Finset.sum_eq_single μ (fun ν hν hνμ ↦ ?_)
        fun h ↦ (h hμ).elim]
      · rw [aeval_apply_of_mem_apply_eq_smul (mem_eigenspace_iff.mp (hx μ))]
        exact (congrArg (· • x μ)
          (Lagrange.eval_basis_self (v := id) Function.injective_id.injOn hμ)).trans (one_smul ..)
      · rw [aeval_apply_of_mem_apply_eq_smul (mem_eigenspace_iff.mp (hx ν))]
        exact (congrArg (· • x ν)
          (Lagrange.eval_basis_of_ne (v := id) hνμ.symm hν)).trans (zero_smul ..)
    rw [← h]
    exact (Lagrange.basis x.support id μ).aeval_apply_smul_mem_of_le_comap w.property f hW
  have hsum : w = ∑ μ ∈ x.support.attach, (⟨x μ, hxW μ μ.property⟩ : W) := Subtype.ext <| by
    rw [← hxw, Finsupp.sum, Submodule.coe_sum]
    exact (Finset.sum_attach x.support x).symm
  rw [hsum]
  refine Submodule.sum_mem _ fun ⟨μ, hμ⟩ _ ↦ ?_
  obtain ⟨n, rfl⟩ := HasEigenvalue.exists_intCast_eq
    (hasEigenvalue_of_hasEigenvector ⟨hx μ, Finsupp.mem_support_iff.mp hμ⟩) hf
  exact Submodule.mem_iSup_of_mem n
    (mem_eigenspace_iff.mpr (Subtype.ext (mem_eigenspace_iff.mp (hx n))))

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
    exact HasEigenvalue.exists_intCast_eq (hfin.mem_toFinset.mp hμ) hf
  · exact ⟨0, by rw [Int.cast_zero, TauCeti.LinearMap.trace_eq_zero_of_not_finite hV,
      LinearMap.zero_apply]⟩

variable [CharZero K] [FiniteDimensional K V]

/-- Suppose that the eigenspaces of `f` at the integers span the space, and that `g` acts on the
eigenspace of `f` at `n` as the scalar `a n`. Then the trace of `g` is the sum of `dim V_n * a n`
over any finite set of integers containing the eigenvalues of `f`. -/
theorem trace_eq_sum_finrank_eigenspace_intCast_mul (hf : ⨆ n : ℤ, f.eigenspace (n : K) = ⊤)
    {g : End K V} {a : ℤ → K} (hg : ∀ n : ℤ, ∀ x ∈ f.eigenspace (n : K), g x = a n • x)
    {s : Finset ℤ} (hs : ∀ n : ℤ, f.eigenspace (n : K) ≠ ⊥ → n ∈ s) :
    LinearMap.trace K V g = ∑ n ∈ s, (finrank K (f.eigenspace (n : K)) : K) * a n := by
  classical
  have hind : iSupIndep fun n : ℤ ↦ f.eigenspace (n : K) :=
    f.eigenspaces_iSupIndep.comp Int.cast_injective
  exact LinearMap.trace_eq_sum_finrank_mul_of_isInternal
    (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hind hf)
    (WellFoundedGT.finite_ne_bot_of_iSupIndep hind) hg fun n hn _ ↦ hs n hn

/-- If the eigenspaces of `f` at the integers span the space and `f ≠ 0`, then the trace of `f ^ 2`
is a nonzero natural number: it is the sum of `dim V_n * n ^ 2`. -/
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
      (fun n x hx ↦ ?_) fun n hn ↦ hfin.mem_toFinset.mpr hn]
    · push_cast
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [← Int.cast_natCast (R := K) n.natAbs, ← Int.cast_pow, Int.natAbs_sq, Int.cast_pow]
    · rw [mem_eigenspace_iff] at hx
      rw [mul_apply_eq_comp, hx, map_smul, hx, smul_smul, sq]

end Field

end Module.End
