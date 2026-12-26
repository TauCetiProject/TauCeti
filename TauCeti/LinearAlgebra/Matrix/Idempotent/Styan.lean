/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Idempotent
public import Mathlib.Data.List.TFAE
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.Tactic.FinCases
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.Rank.Block
import TauCeti.LinearAlgebra.Trace.Idempotent

/-!
# Styan's lemma for matrices with stabilizing powers

Let `X : Matrix ι ι R` be a square matrix satisfying `X ^ k = X ^ (k + 1)` (the classical case of
Styan's lemma is `k = 2`, that is `X ^ 2 = X ^ 3`). Then `X` decomposes into orthogonal idempotent
and nilpotent parts `X = X ^ k + (X - X ^ k)`, where `X ^ k` is idempotent and `X - X ^ k` is
nilpotent with `X ^ k * (X - X ^ k) = (X - X ^ k) * X ^ k = 0`.

Over any commutative integral domain `R` of arbitrary characteristic, this splitting gives two exact
identities:

* `Matrix.rank_eq_rank_pow_add_rank_sub_pow`: `X.rank = (X ^ k).rank + (X - X ^ k).rank`;
* `Matrix.trace_eq_rank_pow_of_pow_eq_pow_succ`: `X.trace = ((X ^ k).rank : R)`.

From these, idempotence of `X` is characterized by rank stability `X.rank = (X ^ m).rank` for any
`m ≥ 2` in arbitrary characteristic
(`Matrix.isIdempotentElem_iff_rank_eq_rank_pow_of_pow_eq_pow_succ`), while `(X.rank : R) = X.trace`
holds if and only if `((X - X ^ k).rank : R) = 0` (`Matrix.rank_eq_trace_iff_of_pow_eq_pow_succ`).
When `R` has characteristic zero, the trace condition is also equivalent to idempotence, yielding
Styan's lemma (`Matrix.tfae_isIdempotentElem_of_sq_eq_pow_three`) and its product form for
`C * A * C * A * C = C * A * C` (`Matrix.tfae_isIdempotentElem_mul_of_mul_eq`).

## Main results

* `Matrix.isIdempotentElem_pow_of_pow_eq_pow_succ` and
  `Matrix.isNilpotent_sub_pow_of_pow_eq_pow_succ`: if `X ^ k = X ^ (k + 1)`, then `X ^ k` is
  idempotent and `X - X ^ k` is nilpotent.
* `Matrix.rank_eq_rank_pow_add_rank_sub_pow` and `Matrix.trace_eq_rank_pow_of_pow_eq_pow_succ`:
  over a commutative integral domain, `X.rank = (X ^ k).rank + (X - X ^ k).rank` and
  `X.trace = ((X ^ k).rank : R)`.
* `Matrix.isIdempotentElem_iff_rank_eq_rank_pow_of_pow_eq_pow_succ` and
  `Matrix.isIdempotentElem_iff_rank_eq_rank_sq_of_sq_eq_pow_three`: over any integral domain
  (without a characteristic assumption), `X` is idempotent iff `X.rank = (X ^ m).rank` (`m ≥ 2`).
* `Matrix.rank_eq_trace_iff_of_pow_eq_pow_succ`: over any integral domain,
  `(X.rank : R) = X.trace ↔ ((X - X ^ k).rank : R) = 0`.
* `Matrix.tfae_isIdempotentElem_of_pow_eq_pow_succ` and
  `Matrix.tfae_isIdempotentElem_of_sq_eq_pow_three`: **Styan's lemma**. Over an integral domain of
  characteristic zero, if `X ^ 2 = X ^ 3` (or `X ^ k = X ^ (k + 1)`), the following are equivalent:
  `IsIdempotentElem X`, `(X.rank : R) = X.trace`, and `X.rank = (X ^ 2).rank`.
* `Matrix.trace_mul_eq_rank_mul_mul` and `Matrix.tfae_isIdempotentElem_mul_of_mul_eq`: for
  rectangular `A`, `C` with `C * A * C * A * C = C * A * C`,
  `(A * C).trace = ((C * A * C).rank : R)` in any characteristic, and in characteristic zero
  `IsIdempotentElem (A * C)`, `((A * C).rank : R) = (A * C).trace`, and
  `(A * C).rank = (C * A * C).rank` are equivalent.

## References

* G. P. H. Styan, *Notes on the distribution of quadratic forms in singular normal variables*,
  Technical Report 122, School of Statistics, University of Minnesota, 1969, Section 1, Lemma 1,
  pp. 2–3.
* C. G. Khatri, *Further contributions to Wishartness and independence of second degree
  polynomials in normal vectors*, J. Indian Statist. Assoc. 1 (1963), 61–70.
-/

public section

namespace Matrix

section RingHelpers

private lemma pow_add_eq_of_pow_eq_pow_succ {M : Type*} [Monoid M] {x : M} {k : ℕ}
    (hx : x ^ k = x ^ (k + 1)) (m : ℕ) : x ^ (k + m) = x ^ k := by
  induction m with
  | zero => simp
  | succ m ih => rw [← add_assoc, pow_succ, ih, ← pow_succ, ← hx]

private lemma pow_mul_sub_pow_eq_zero {R : Type*} [Ring R] {x : R} {k : ℕ}
    (hx : x ^ k = x ^ (k + 1)) : x ^ k * (x - x ^ k) = 0 := by
  rw [mul_sub, ← pow_succ, ← hx, ← pow_add, pow_add_eq_of_pow_eq_pow_succ hx k, sub_self]

private lemma sub_pow_mul_pow_eq_zero {R : Type*} [Ring R] {x : R} {k : ℕ}
    (hx : x ^ k = x ^ (k + 1)) : (x - x ^ k) * x ^ k = 0 := by
  rw [sub_mul, ← pow_succ', ← hx, ← pow_add, pow_add_eq_of_pow_eq_pow_succ hx k, sub_self]

private lemma pow_succ_eq_pow_add_sub_pow {R : Type*} [Ring R] {x : R} {k : ℕ}
    (hx : x ^ k = x ^ (k + 1)) (m : ℕ) : x ^ (m + 1) = x ^ k + (x - x ^ k) ^ (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hidem : x ^ k * x ^ k = x ^ k := by
      rw [← pow_add, pow_add_eq_of_pow_eq_pow_succ hx k]
    have hmul : (x - x ^ k) ^ (m + 1) * x ^ k = 0 := by
      rw [pow_succ, mul_assoc, sub_pow_mul_pow_eq_zero hx, mul_zero]
    calc x ^ (m + 2) = (x ^ k + (x - x ^ k) ^ (m + 1)) * (x ^ k + (x - x ^ k)) := by
          rw [pow_succ, ih, add_sub_cancel]
      _ = x ^ k + (x - x ^ k) ^ (m + 2) := by
          rw [add_mul, mul_add, mul_add, hidem, pow_mul_sub_pow_eq_zero hx, hmul, ← pow_succ]
          simp

end RingHelpers

section Decomposition

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- If `X ^ k = X ^ (k + 1)`, then `X ^ k` is idempotent. -/
theorem isIdempotentElem_pow_of_pow_eq_pow_succ {R : Type*} [Semiring R] {X : Matrix ι ι R}
    {k : ℕ} (hX : X ^ k = X ^ (k + 1)) : IsIdempotentElem (X ^ k) := by
  rw [IsIdempotentElem, ← pow_add, pow_add_eq_of_pow_eq_pow_succ hX k]

/-- If `X ^ k = X ^ (k + 1)`, then `X - X ^ k` is nilpotent. -/
theorem isNilpotent_sub_pow_of_pow_eq_pow_succ {R : Type*} [Ring R] {X : Matrix ι ι R}
    {k : ℕ} (hX : X ^ k = X ^ (k + 1)) : IsNilpotent (X - X ^ k) := by
  cases k with
  | zero =>
    rw [pow_zero, pow_one] at hX
    rw [pow_zero, ← hX, sub_self]
    exact IsNilpotent.zero
  | succ m =>
    refine ⟨m + 1, ?_⟩
    have h := pow_succ_eq_pow_add_sub_pow hX m
    exact add_left_cancel (h.symm.trans (add_zero _).symm)

private lemma isIdempotentElem_iff_sub_pow_eq_zero {R : Type*} [Ring R] {X : Matrix ι ι R}
    {k : ℕ} (hX : X ^ k = X ^ (k + 1)) : IsIdempotentElem X ↔ X - X ^ k = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · cases k with
    | zero =>
      rw [pow_zero, pow_one] at hX
      rw [pow_zero, ← hX, sub_self]
    | succ m =>
      rw [h.pow_succ_eq m, sub_self]
  · rw [sub_eq_zero.mp h]
    exact isIdempotentElem_pow_of_pow_eq_pow_succ hX

end Decomposition

section Domain

variable {R ι : Type*} [CommRing R] [IsDomain R] [Fintype ι] [DecidableEq ι]

/-- Any submodule of a finitely indexed coordinate module `n → R` over a commutative integral domain
has finite cardinal rank. -/
private lemma rank_lt_aleph0_of_submodule {n : Type*} [Finite n] (U : Submodule R (n → R)) :
    Module.rank R U < Cardinal.aleph0 := by
  have := Fintype.ofFinite n
  exact (Submodule.rank_le U).trans_lt (by rw [rank_fun']; exact Cardinal.natCast_lt_aleph0)

/-- Over a commutative integral domain, a matrix with finitely many columns has rank zero if and
only if it is zero. -/
private lemma rank_eq_zero_iff_of_isDomain {m n : Type*} [Finite n] {A : Matrix m n R} :
    A.rank = 0 ↔ A = 0 := by
  have := Fintype.ofFinite n
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rank_zero⟩
  by_contra hA
  have hcol : ∃ j : n, A.col j ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hA (ext fun i j ↦ congrFun (hall j) i)
  obtain ⟨j, hj⟩ := hcol
  have hli : LinearIndependent R (fun _ : Unit ↦
      (⟨A.col j, Submodule.subset_span ⟨j, rfl⟩⟩ : Submodule.span R (Set.range A.col))) := by
    refine Fintype.linearIndependent_iff.mpr fun g hg u ↦ ?_
    simp only [Fintype.sum_unique, Subtype.ext_iff, Submodule.coe_smul_of_tower,
      Submodule.coe_zero] at hg
    have hu : u = () := rfl
    rw [hu]
    exact (smul_eq_zero.mp hg).resolve_right hj
  have h1 : (1 : Cardinal) ≤ A.cRank := by
    simpa [cRank] using hli.cardinal_lift_le_rank
  have hlt : A.cRank < Cardinal.aleph0 :=
    (A.cRank_le_card_width).trans_lt Cardinal.natCast_lt_aleph0
  have hpos : 1 ≤ A.rank := by
    rw [← cRank_toNat_eq_rank]
    exact (Cardinal.toNat_le_toNat h1 hlt).trans_eq' (by simp)
  omega

/-- Over a commutative integral domain, the quotient of two submodules of `n → R` with equal
cardinal rank has rank zero. -/
private lemma rank_quotient_submoduleOf_eq_zero {n : Type*} [Finite n]
    {S T : Submodule R (n → R)} (hST : S ≤ T) (hfin : Module.finrank R T = Module.finrank R S) :
    Module.rank R (T ⧸ S.submoduleOf T) = 0 := by
  have hTlt := rank_lt_aleph0_of_submodule T
  have hSlt := rank_lt_aleph0_of_submodule S
  have hmap : (S.submoduleOf T).map T.subtype = S := by
    ext x
    simp only [Submodule.mem_map, Submodule.mem_submoduleOf, Submodule.coe_subtype, Subtype.exists]
    exact ⟨fun ⟨_, _, hy, hxy⟩ ↦ hxy ▸ hy, fun hx ↦ ⟨x, hST hx, hx, rfl⟩⟩
  have hS' : Module.rank R (S.submoduleOf T) = Module.rank R S := by
    have h := (Submodule.equivMapOfInjective T.subtype Subtype.val_injective
      (S.submoduleOf T)).rank_eq
    rwa [hmap] at h
  have hrankEq : Module.rank R (S.submoduleOf T) = Module.rank R T := by
    rw [hS', ← Cardinal.cast_toNat_of_lt_aleph0 hSlt, ← Cardinal.cast_toNat_of_lt_aleph0 hTlt]
    exact congrArg Nat.cast hfin.symm
  have hadd := rank_quotient_add_rank_of_isDomain (S.submoduleOf T)
  rw [hrankEq] at hadd
  have hqlt : Module.rank R (T ⧸ S.submoduleOf T) < Cardinal.aleph0 :=
    (le_self_add.trans_eq hadd).trans_lt hTlt
  have hnat : (Module.rank R (T ⧸ S.submoduleOf T) + Module.rank R T).toNat =
      (Module.rank R T).toNat := congrArg Cardinal.toNat hadd
  rw [Cardinal.toNat_add hqlt hTlt] at hnat
  exact (Cardinal.toNat_eq_zero.mp (by omega)).resolve_right (not_le_of_gt hqlt)

/-- Over a commutative integral domain, the kernel of `A.mulVecLin` is saturated: if it is
contained in the kernel of `B.mulVecLin` and `A.rank ≤ B.rank`, the two kernels coincide. -/
private lemma ker_mulVecLin_eq_of_le_of_rank_le {m n : Type*} [Fintype n] {A B : Matrix m n R}
    (hker : LinearMap.ker A.mulVecLin ≤ LinearMap.ker B.mulVecLin) (hr : A.rank ≤ B.rank) :
    LinearMap.ker B.mulVecLin = LinearMap.ker A.mulVecLin := by
  have hA := A.mulVecLin.finrank_range_add_finrank_ker
  have hB := B.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin, Module.finrank_fintype_fun_eq_card] at hA hB
  have hle : Module.finrank R (LinearMap.ker A.mulVecLin) ≤
      Module.finrank R (LinearMap.ker B.mulVecLin) :=
    Cardinal.toNat_le_toNat (Submodule.rank_mono hker)
      (rank_lt_aleph0_of_submodule (LinearMap.ker B.mulVecLin))
  have hq0 := rank_quotient_submoduleOf_eq_zero hker (by omega)
  refine le_antisymm (fun v hv ↦ ?_) hker
  by_contra hvA
  have hAv : A *ᵥ v ≠ 0 := by
    simpa [LinearMap.mem_ker, mulVecLin_apply] using hvA
  let T := LinearMap.ker B.mulVecLin
  let S' := (LinearMap.ker A.mulVecLin).submoduleOf T
  let q : T ⧸ S' := Submodule.Quotient.mk ⟨v, hv⟩
  have hli : LinearIndependent R (fun _ : Unit ↦ q) := by
    refine Fintype.linearIndependent_iff.mpr fun g hg u ↦ ?_
    simp only [Fintype.sum_unique, q, ← Submodule.Quotient.mk_smul,
      Submodule.Quotient.mk_eq_zero] at hg
    simp only [S', Submodule.mem_submoduleOf, Submodule.coe_smul_of_tower, LinearMap.mem_ker,
      mulVecLin_apply, mulVec_smul, smul_eq_zero] at hg
    have hu : u = () := rfl
    rw [hu]
    exact hg.resolve_right hAv
  have h1 : (1 : Cardinal) ≤ Module.rank R (T ⧸ S') := by
    simpa using hli.cardinal_lift_le_rank
  rw [hq0] at h1
  exact not_lt_of_ge h1 zero_lt_one

omit [IsDomain R] in
/-- If `ker (X ^ 2) = ker X`, then `ker (X ^ (n + 1)) = ker X` for all `n`. -/
private lemma ker_mulVecLin_pow_succ_eq {X : Matrix ι ι R}
    (h2 : LinearMap.ker (X ^ 2).mulVecLin = LinearMap.ker X.mulVecLin) (n : ℕ) :
    LinearMap.ker (X ^ (n + 1)).mulVecLin = LinearMap.ker X.mulVecLin := by
  induction n with
  | zero => simp
  | succ n ih =>
    ext v
    have hmul : (X ^ (n + 2)).mulVecLin v = (X ^ (n + 1)).mulVecLin (X.mulVecLin v) := by
      simp [pow_succ, mulVec_mulVec]
    have hsq : (X ^ 2).mulVecLin v = X.mulVecLin (X.mulVecLin v) := by
      simp [sq, mulVec_mulVec]
    rw [LinearMap.mem_ker, hmul, ← LinearMap.mem_ker, ih, LinearMap.mem_ker, ← hsq,
      ← LinearMap.mem_ker, h2]

/-- Over a commutative integral domain of arbitrary characteristic, if `X ^ k = X ^ (k + 1)`, then
the rank of `X` splits as the sum of the ranks of its idempotent part `X ^ k` and its nilpotent
part `X - X ^ k`. -/
theorem rank_eq_rank_pow_add_rank_sub_pow {X : Matrix ι ι R} {k : ℕ}
    (hX : X ^ k = X ^ (k + 1)) : X.rank = (X ^ k).rank + (X - X ^ k).rank := by
  cases k with
  | zero =>
    rw [pow_zero, pow_one] at hX
    rw [pow_zero, ← hX, sub_self, rank_zero, add_zero]
  | succ m =>
    set E := X ^ (m + 1)
    set N := X - X ^ (m + 1)
    have hsup : LinearMap.range X.mulVecLin =
        LinearMap.range E.mulVecLin ⊔ LinearMap.range N.mulVecLin := by
      refine le_antisymm ?_ (sup_le ?_ ?_)
      · rintro _ ⟨v, rfl⟩
        have hv : X.mulVecLin v = E.mulVecLin v + N.mulVecLin v := by simp [E, N]
        rw [hv]
        exact Submodule.add_mem_sup ⟨v, rfl⟩ ⟨v, rfl⟩
      · rw [show E = X * X ^ m by dsimp only [E]; rw [pow_succ'], mulVecLin_mul]
        exact LinearMap.range_comp_le_range _ _
      · rw [show N = X * (1 - X ^ m) by dsimp only [N]; rw [mul_sub, mul_one, ← pow_succ'],
          mulVecLin_mul]
        exact LinearMap.range_comp_le_range _ _
    have hdisj : LinearMap.range E.mulVecLin ⊓ LinearMap.range N.mulVecLin = ⊥ := by
      refine eq_bot_iff.mpr ?_
      rintro y ⟨⟨u, hu⟩, ⟨w, hw⟩⟩
      have hEu : E *ᵥ y = y := by
        rw [← hu, mulVecLin_apply, mulVec_mulVec,
          (isIdempotentElem_pow_of_pow_eq_pow_succ hX).eq]
      have hEw : E *ᵥ y = 0 := by
        rw [← hw, mulVecLin_apply, mulVec_mulVec, pow_mul_sub_pow_eq_zero hX, zero_mulVec]
      exact (Submodule.mem_bot R).mpr (hEu.symm.trans hEw)
    have hcard := Submodule.rank_sup_add_rank_inf_eq
      (LinearMap.range E.mulVecLin) (LinearMap.range N.mulVecLin)
    rw [← hsup, hdisj, rank_bot, add_zero] at hcard
    have h1 := rank_lt_aleph0_of_submodule (LinearMap.range E.mulVecLin)
    have h2 := rank_lt_aleph0_of_submodule (LinearMap.range N.mulVecLin)
    rw [← finrank_range_mulVecLin, ← finrank_range_mulVecLin, ← finrank_range_mulVecLin,
      Module.finrank, Module.finrank, Module.finrank, hcard, Cardinal.toNat_add h1 h2]

/-- Over a commutative integral domain of arbitrary characteristic, if `X ^ k = X ^ (k + 1)`, then
the trace of `X` equals the rank of its idempotent part `X ^ k` cast into `R`. -/
theorem trace_eq_rank_pow_of_pow_eq_pow_succ {X : Matrix ι ι R} {k : ℕ}
    (hX : X ^ k = X ^ (k + 1)) : X.trace = ((X ^ k).rank : R) := by
  have hidem : (X ^ k).mulVecLin * (X ^ k).mulVecLin = (1 : R) • (X ^ k).mulVecLin := by
    rw [one_smul, Module.End.mul_eq_comp, ← mulVecLin_mul,
      (isIdempotentElem_pow_of_pow_eq_pow_succ hX).eq]
  have htrE : (X ^ k).trace = ((X ^ k).rank : R) := by
    have h := TauCeti.LinearMap.trace_eq_mul_finrank_range hidem
    rwa [trace_mulVecLin_eq, finrank_range_mulVecLin, one_mul] at h
  have hnil : IsNilpotent (X - X ^ k).mulVecLin :=
    (isNilpotent_sub_pow_of_pow_eq_pow_succ hX).map (toLinAlgEquiv' (R := R) (n := ι))
  have htrN : (X - X ^ k).trace = 0 := by
    rw [← trace_mulVecLin_eq]
    exact (LinearMap.isNilpotent_trace_of_isNilpotent hnil).eq_zero
  calc X.trace = (X ^ k + (X - X ^ k)).trace := by rw [add_sub_cancel]
    _ = (X ^ k).trace + (X - X ^ k).trace := trace_add _ _
    _ = ((X ^ k).rank : R) := by rw [htrE, htrN, add_zero]

/-- Over a commutative integral domain of arbitrary characteristic, if `X ^ 2 = X ^ 3`, then
`X.trace = ((X ^ 2).rank : R)`. -/
theorem trace_eq_rank_sq_of_sq_eq_pow_three {X : Matrix ι ι R} (hX : X ^ 2 = X ^ 3) :
    X.trace = ((X ^ 2).rank : R) :=
  trace_eq_rank_pow_of_pow_eq_pow_succ hX

/-- Over a commutative integral domain of arbitrary characteristic, if `X ^ k = X ^ (k + 1)`, then
`(X.rank : R) = X.trace` holds if and only if the rank of the nilpotent part `X - X ^ k` vanishes
in `R`. -/
theorem rank_eq_trace_iff_of_pow_eq_pow_succ {X : Matrix ι ι R} {k : ℕ}
    (hX : X ^ k = X ^ (k + 1)) : (X.rank : R) = X.trace ↔ ((X - X ^ k).rank : R) = 0 := by
  rw [rank_eq_rank_pow_add_rank_sub_pow hX, trace_eq_rank_pow_of_pow_eq_pow_succ hX,
    Nat.cast_add, add_eq_left]

/-- Over a commutative integral domain of arbitrary characteristic, if `X ^ k = X ^ (k + 1)` and
`X.rank ≤ (X ^ m).rank` for some `m ≥ 2`, then `X` is idempotent. -/
theorem isIdempotentElem_of_pow_eq_pow_succ_of_rank_le_rank_pow {X : Matrix ι ι R} {k m : ℕ}
    (hX : X ^ k = X ^ (k + 1)) (hm : 2 ≤ m) (hr : X.rank ≤ (X ^ m).rank) :
    IsIdempotentElem X := by
  have hr2 : X.rank ≤ (X ^ 2).rank := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    exact hr.trans (by rw [pow_add]; exact rank_mul_le_left _ _)
  have hker_le : LinearMap.ker X.mulVecLin ≤ LinearMap.ker (X ^ 2).mulVecLin := fun v hv ↦ by
    simp only [LinearMap.mem_ker, mulVecLin_apply] at hv ⊢
    rw [sq, ← mulVec_mulVec, hv, mulVec_zero]
  have hker2 := ker_mulVecLin_eq_of_le_of_rank_le hker_le hr2
  cases k with
  | zero =>
    rw [pow_zero, pow_one] at hX
    rw [← hX]
    exact IsIdempotentElem.one
  | succ n =>
    have hkern := ker_mulVecLin_pow_succ_eq hker2 n
    refine ext_iff_mulVec.mpr fun v ↦ ?_
    have hmem : X *ᵥ v - v ∈ LinearMap.ker (X ^ (n + 1)).mulVecLin := by
      rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_sub, mulVec_mulVec, ← pow_succ, ← hX,
        sub_self]
    rw [hkern, LinearMap.mem_ker, mulVecLin_apply, mulVec_sub, mulVec_mulVec, sub_eq_zero] at hmem
    exact hmem

/-- Over a commutative integral domain of arbitrary characteristic, if `X ^ k = X ^ (k + 1)` and
`2 ≤ m`, then `X` is idempotent if and only if `X.rank = (X ^ m).rank`. -/
theorem isIdempotentElem_iff_rank_eq_rank_pow_of_pow_eq_pow_succ {X : Matrix ι ι R} {k m : ℕ}
    (hX : X ^ k = X ^ (k + 1)) (hm : 2 ≤ m) :
    IsIdempotentElem X ↔ X.rank = (X ^ m).rank :=
  ⟨fun h ↦ by rw [h.pow_eq (by omega)],
    fun h ↦ isIdempotentElem_of_pow_eq_pow_succ_of_rank_le_rank_pow hX hm h.le⟩

/-- Over a commutative integral domain of arbitrary characteristic, if `X ^ 2 = X ^ 3`, then `X`
is idempotent if and only if `X.rank = (X ^ 2).rank`. -/
theorem isIdempotentElem_iff_rank_eq_rank_sq_of_sq_eq_pow_three {X : Matrix ι ι R}
    (hX : X ^ 2 = X ^ 3) : IsIdempotentElem X ↔ X.rank = (X ^ 2).rank :=
  isIdempotentElem_iff_rank_eq_rank_pow_of_pow_eq_pow_succ hX le_rfl

/-- Over a commutative integral domain of characteristic zero, if `X ^ k = X ^ (k + 1)`, then `X`
is idempotent if and only if `(X.rank : R) = X.trace`. -/
theorem isIdempotentElem_iff_rank_eq_trace_of_pow_eq_pow_succ [CharZero R] {X : Matrix ι ι R}
    {k : ℕ} (hX : X ^ k = X ^ (k + 1)) : IsIdempotentElem X ↔ (X.rank : R) = X.trace := by
  rw [rank_eq_trace_iff_of_pow_eq_pow_succ hX, Nat.cast_eq_zero, rank_eq_zero_iff_of_isDomain,
    isIdempotentElem_iff_sub_pow_eq_zero hX]

/-- **Styan's lemma for stabilizing powers.** Over a commutative integral domain of characteristic
zero, if `X ^ k = X ^ (k + 1)`, then the following are equivalent: `X` is idempotent;
`(X.rank : R) = X.trace`; `X.rank = (X ^ 2).rank`. -/
theorem tfae_isIdempotentElem_of_pow_eq_pow_succ [CharZero R] {X : Matrix ι ι R} {k : ℕ}
    (hX : X ^ k = X ^ (k + 1)) :
    List.TFAE [IsIdempotentElem X, (X.rank : R) = X.trace, X.rank = (X ^ 2).rank] := by
  tfae_have 1 ↔ 2 := isIdempotentElem_iff_rank_eq_trace_of_pow_eq_pow_succ hX
  tfae_have 1 ↔ 3 := isIdempotentElem_iff_rank_eq_rank_pow_of_pow_eq_pow_succ hX le_rfl
  tfae_finish

/-- **Styan's lemma.** Over a commutative integral domain (in particular a field) of characteristic
zero, a square matrix `X` with `X ^ 2 = X ^ 3` is idempotent if and only if its rank equals its
trace, if and only if its rank equals the rank of `X ^ 2`. -/
theorem tfae_isIdempotentElem_of_sq_eq_pow_three [CharZero R] {X : Matrix ι ι R}
    (hX : X ^ 2 = X ^ 3) :
    List.TFAE [IsIdempotentElem X, (X.rank : R) = X.trace, X.rank = (X ^ 2).rank] :=
  tfae_isIdempotentElem_of_pow_eq_pow_succ hX

end Domain

section Product

variable {m n R : Type*} [Fintype m] [Fintype n]

private lemma sq_mul_eq_pow_three_of_mul_eq [Semiring R] [DecidableEq m]
    {A : Matrix m n R} {C : Matrix n m R} (h : C * A * C * A * C = C * A * C) :
    (A * C) ^ 2 = (A * C) ^ 3 := by
  calc (A * C) ^ 2 = A * (C * A * C) := by simp [sq, Matrix.mul_assoc]
    _ = A * (C * A * C * A * C) := by rw [h]
    _ = (A * C) ^ 3 := by simp [pow_succ, Matrix.mul_assoc]

/-- If `C * A * C * A * C = C * A * C`, then `(A * C) ^ 2` and `C * A * C` have the same rank. -/
theorem rank_mul_sq_eq_rank_mul_mul [CommSemiring R] [StrongRankCondition R] [DecidableEq m]
    {A : Matrix m n R} {C : Matrix n m R} (h : C * A * C * A * C = C * A * C) :
    ((A * C) ^ 2).rank = (C * A * C).rank := by
  have h1 : (A * C) ^ 2 = A * (C * A * C) := by simp [sq, Matrix.mul_assoc]
  have h2 : C * A * C = C * (A * C) ^ 2 := by
    calc C * A * C = C * A * C * A * C := h.symm
      _ = C * (A * C) ^ 2 := by simp [sq, Matrix.mul_assoc]
  exact le_antisymm (h1 ▸ rank_mul_le_right _ _) (h2 ▸ rank_mul_le_right _ _)

/-- Over a commutative integral domain of arbitrary characteristic, if
`C * A * C * A * C = C * A * C`, then `(A * C).trace = ((C * A * C).rank : R)`. -/
theorem trace_mul_eq_rank_mul_mul [CommRing R] [IsDomain R]
    {A : Matrix m n R} {C : Matrix n m R} (h : C * A * C * A * C = C * A * C) :
    (A * C).trace = ((C * A * C).rank : R) := by
  classical
  rw [trace_eq_rank_sq_of_sq_eq_pow_three (sq_mul_eq_pow_three_of_mul_eq h),
    rank_mul_sq_eq_rank_mul_mul h]

/-- Over a commutative integral domain of arbitrary characteristic, if
`C * A * C * A * C = C * A * C`, then `A * C` is idempotent if and only if
`(A * C).rank = (C * A * C).rank`. -/
theorem isIdempotentElem_mul_iff_rank_eq_rank_mul_mul [CommRing R] [IsDomain R]
    {A : Matrix m n R} {C : Matrix n m R} (h : C * A * C * A * C = C * A * C) :
    IsIdempotentElem (A * C) ↔ (A * C).rank = (C * A * C).rank := by
  classical
  rw [← rank_mul_sq_eq_rank_mul_mul h]
  exact isIdempotentElem_iff_rank_eq_rank_sq_of_sq_eq_pow_three (sq_mul_eq_pow_three_of_mul_eq h)

/-- **Styan's lemma in product form (Khatri's criterion).** Over a commutative integral domain of
characteristic zero, if `C * A * C * A * C = C * A * C`, then the following are equivalent:
`A * C` is idempotent; `((A * C).rank : R) = (A * C).trace`; `(A * C).rank = (C * A * C).rank`. -/
theorem tfae_isIdempotentElem_mul_of_mul_eq [CommRing R] [IsDomain R] [CharZero R]
    {A : Matrix m n R} {C : Matrix n m R} (h : C * A * C * A * C = C * A * C) :
    List.TFAE [IsIdempotentElem (A * C), ((A * C).rank : R) = (A * C).trace,
      (A * C).rank = (C * A * C).rank] := by
  classical
  rw [← rank_mul_sq_eq_rank_mul_mul h]
  exact tfae_isIdempotentElem_of_sq_eq_pow_three (sq_mul_eq_pow_three_of_mul_eq h)

end Product

section Examples

/-- If a nonzero scalar annihilates every column of `A`, then `A` has rank zero. -/
private lemma rank_eq_zero_of_exists_ne_zero_smul_col_eq_zero {R m n : Type*} [CommRing R]
    {A : Matrix m n R} {a : R} (ha : a ≠ 0) (hA : ∀ j, a • A.col j = 0) : A.rank = 0 := by
  have hkill : ∀ v ∈ Submodule.span R (Set.range A.col), a • v = 0 := by
    intro v hv
    refine Submodule.span_induction (p := fun w _ ↦ a • w = 0) ?_ (by simp)
      (fun x y _ _ hx hy ↦ by rw [smul_add, hx, hy, add_zero])
      (fun c x _ hx ↦ by rw [smul_comm, hx, smul_zero]) hv
    rintro _ ⟨j, rfl⟩
    exact hA j
  have hc : A.cRank = 0 := by
    rw [cRank, Module.rank_def]
    refine le_antisymm (ciSup_le' fun ⟨s, hs⟩ ↦ ?_) zero_le
    have hemp : s = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
      have hli := Fintype.linearIndependent_iff.mp (hs.comp (fun _ : Unit ↦ (⟨x, hx⟩ : s))
        (fun _ _ _ ↦ rfl))
      exact ha (hli (fun _ ↦ a) (by
        simp only [Fintype.sum_unique]
        exact Subtype.ext (hkill x.val x.property)) ())
    simp [hemp]
  rw [← cRank_toNat_eq_rank, hc, map_zero]

/-- Khatri's matrices (Styan 1969, (1)): `C * A * C * A * C = C * A * C` and `X = A * C` satisfies
`X ^ 2 = X ^ 3`, with `rank X = 2`, `rank (X ^ 2) = rank (C * A * C) = 1`, `trace X = 1`, and `X`
not idempotent. -/
example :
    let A : Matrix (Fin 3) (Fin 3) ℚ := !![2, -1, 0; -1, 0, 0; 0, 0, 1]
    let C : Matrix (Fin 3) (Fin 3) ℚ := !![1, 1, 0; 1, 1, 0; 0, 0, 1]
    let X := A * C
    C * A * C * A * C = C * A * C ∧ X ^ 2 = X ^ 3 ∧ X.rank = 2 ∧ (X ^ 2).rank = 1 ∧
      (C * A * C).rank = 1 ∧ X.trace = 1 ∧ ¬ IsIdempotentElem X := by
  intro A C X
  have hX : X = !![(1 : ℚ), 1, 0; -1, -1, 0; 0, 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [X, A, C] <;> norm_num
  have hCAC : C * A * C = diagonal ![0, 0, (1 : ℚ)] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, C, Matrix.mul_apply, Fin.sum_univ_three, diagonal] <;> norm_num
  have hX2 : X ^ 2 = diagonal ![0, 0, (1 : ℚ)] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [sq, hX, Matrix.mul_apply, Fin.sum_univ_three, diagonal]
  have hX3 : X ^ 3 = diagonal ![0, 0, (1 : ℚ)] := by
    rw [pow_succ, hX2]
    ext i j; fin_cases i <;> fin_cases j <;> simp [hX, Matrix.mul_apply, diagonal]
  have hCAC5 : C * A * C * A * C = C * A * C := by
    rw [hCAC]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, C, Matrix.mul_apply, Fin.sum_univ_three, diagonal]
  have hrankX2 : (X ^ 2).rank = 1 := by
    rw [hX2, rank_diagonal]; decide
  have hrankSub : (X - X ^ 2).rank = 1 := by
    have hsub : X - X ^ 2 = vecMulVec ![(1 : ℚ), -1, 0] ![1, 1, 0] := by
      rw [hX2]
      ext i j; fin_cases i <;> fin_cases j <;> simp [hX, diagonal, vecMulVec]
    rw [hsub]
    exact rank_vecMulVec_eq_one_of_isUnit (i := 0) (j := 0) (by simp [vecMulVec])
  have hrankX : X.rank = 2 := by
    rw [rank_eq_rank_pow_add_rank_sub_pow (hX2.trans hX3.symm), hrankX2, hrankSub]
  have htr : X.trace = 1 := by
    rw [trace_eq_rank_sq_of_sq_eq_pow_three (hX2.trans hX3.symm), hrankX2, Nat.cast_one]
  refine ⟨hCAC5, hX2.trans hX3.symm, hrankX, hrankX2, by rw [hCAC, ← hX2]; exact hrankX2,
    htr, fun hidem ↦ ?_⟩
  have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℚ ↦ M 0 0)
    (hidem.eq.symm.trans (by rw [← sq, hX2]))
  simp [hX, diagonal] at h00

/-- Necessity of `X ^ 2 = X ^ 3`: the `1 × 1` matrix `!![2]` over `ℚ` has
`X.rank = (X ^ 2).rank = 1` yet is not idempotent. -/
example :
    let X : Matrix (Fin 1) (Fin 1) ℚ := !![2]
    X.rank = (X ^ 2).rank ∧ ¬ IsIdempotentElem X := by
  intro X
  have h1 : X.rank = 1 := by
    have : X = diagonal ![(2 : ℚ)] := by ext i j; fin_cases i; fin_cases j; simp [X]
    rw [this, rank_diagonal]; decide
  have h2 : (X ^ 2).rank = 1 := by
    have : X ^ 2 = diagonal ![(4 : ℚ)] := by
      ext i j; fin_cases i; fin_cases j; simp [sq, X, Matrix.mul_apply]; norm_num
    rw [this, rank_diagonal]; decide
  refine ⟨h1.trans h2.symm, fun h ↦ ?_⟩
  have h0 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℚ ↦ M 0 0) h.eq
  simp [X, Matrix.mul_apply] at h0

/-- Necessity of `X ^ k = X ^ (k + 1)` even when both the trace and rank conditions hold:
`!![1, 1; 0, 1]` over `ℚ` satisfies `(X.rank : ℚ) = X.trace` and `X.rank = (X ^ 2).rank`, yet is
not idempotent. -/
example :
    let X : Matrix (Fin 2) (Fin 2) ℚ := !![1, 1; 0, 1]
    (X.rank : ℚ) = X.trace ∧ X.rank = (X ^ 2).rank ∧ ¬ IsIdempotentElem X := by
  intro X
  have hdet : X.det = 1 := by simp [X, det_fin_two]
  have hrank : X.rank = 2 :=
    (rank_of_det_ne_zero (hdet.symm ▸ one_ne_zero)).trans (Fintype.card_fin 2)
  have hrank2 : (X ^ 2).rank = 2 := by
    have hd2 : (X ^ 2).det = 1 := by rw [det_pow, hdet, one_pow]
    exact (rank_of_det_ne_zero (hd2.symm ▸ one_ne_zero)).trans (Fintype.card_fin 2)
  have htr : X.trace = 2 := by
    simp [X, trace_fin_two]; norm_num
  refine ⟨by rw [hrank, htr]; norm_num, hrank.trans hrank2.symm, fun h ↦ ?_⟩
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ ↦ M 0 1) h.eq
  simp [X, Matrix.mul_apply, Fin.sum_univ_two] at h01

/-- Necessity of `[CharZero R]` for the trace condition: over `ZMod 2`, the `5 × 5` block-diagonal
matrix `N ⊕ N ⊕ 1` with `N = !![0, 1; 0, 0]` satisfies `X ^ 2 = X ^ 3` and
`(X.rank : ZMod 2) = 1 = X.trace`, yet is not idempotent. -/
example :
    let N : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![0, 1; 0, 0]
    let X : Matrix (Fin 2 ⊕ (Fin 2 ⊕ Fin 1)) (Fin 2 ⊕ (Fin 2 ⊕ Fin 1)) (ZMod 2) :=
      fromBlocks N 0 0 (fromBlocks N 0 0 1)
    X ^ 2 = X ^ 3 ∧ (X.rank : ZMod 2) = X.trace ∧ ¬ IsIdempotentElem X := by
  intro N X
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hN2 : N * N = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [N, Matrix.mul_apply, Fin.sum_univ_two]
  have hX2 : X ^ 2 = fromBlocks (0 : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 0
      (fromBlocks (0 : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 0 1) := by
    simp [sq, X, fromBlocks_multiply, hN2]
  have hX3 : X ^ 3 = X ^ 2 := by
    rw [pow_succ, hX2]
    simp [X, fromBlocks_multiply]
  have hrankN : N.rank = 1 := by
    have hvec : N = vecMulVec ![(1 : ZMod 2), 0] ![0, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [N, vecMulVec]
    rw [hvec]
    exact rank_vecMulVec_eq_one_of_isUnit (i := 0) (j := 1) (by simp [vecMulVec])
  have hrankX : X.rank = 3 := by
    dsimp only [X]
    rw [rank_fromBlocks_zero₁₂_zero₂₁, rank_fromBlocks_zero₁₂_zero₂₁, hrankN, rank_one,
      Fintype.card_fin]
  have htrN : N.trace = 0 := by simp [N, trace_fin_two]
  have htrX : X.trace = 1 := by
    simp [X, trace_fromBlocks, htrN]
  refine ⟨hX3.symm, by rw [hrankX, htrX, Nat.cast_ofNat]; rfl, fun h ↦ ?_⟩
  have h01 := congrArg (fun M ↦ M (Sum.inl 0) (Sum.inl 1)) (h.eq.symm.trans (by rw [← sq, hX2]))
  simp [X, N] at h01

/-- Necessity of `[IsDomain R]` even over a commutative local ring of characteristic zero:
over `TrivSqZeroExt ℚ ℚ`, `X = !![0, ε; 0, 0]` (`ε = inr 1`) satisfies `X ^ 2 = X ^ 3`,
`(X.rank : TrivSqZeroExt ℚ ℚ) = X.trace`, and `X.rank = (X ^ 2).rank`, yet is not idempotent. -/
example :
    let ε : TrivSqZeroExt ℚ ℚ := TrivSqZeroExt.inr 1
    let X : Matrix (Fin 2) (Fin 2) (TrivSqZeroExt ℚ ℚ) := !![0, ε; 0, 0]
    X ^ 2 = X ^ 3 ∧ (X.rank : TrivSqZeroExt ℚ ℚ) = X.trace ∧ X.rank = (X ^ 2).rank ∧
      ¬ IsIdempotentElem X := by
  intro ε X
  have hε0 : ε ≠ 0 := fun h ↦ by
    have := congrArg TrivSqZeroExt.snd h
    simp [ε] at this
  have hX2 : X ^ 2 = 0 := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [sq, X, ε, Matrix.mul_apply, Fin.sum_univ_two]
  have hX3 : X ^ 3 = 0 := by rw [pow_succ, hX2, zero_mul]
  have hrankX : X.rank = 0 := rank_eq_zero_of_exists_ne_zero_smul_col_eq_zero hε0 fun j ↦ by
    ext i <;> fin_cases i <;> fin_cases j <;> simp [X, ε]
  have htrX : X.trace = 0 := by simp [X, trace_fin_two]
  refine ⟨hX2.trans hX3.symm, by rw [hrankX, htrX, Nat.cast_zero],
    by rw [hrankX, hX2, rank_zero], fun h ↦ ?_⟩
  have h01 := congrArg (fun M ↦ M 0 1) (h.eq.symm.trans (by rw [← sq, hX2]))
  simp [X, hε0] at h01

/-- Necessity of `[IsDomain R]` even over a reduced commutative ring of characteristic zero:
over `ℚ × ℚ`, `Y = !![(0, 0), (0, 1); (0, 0), (0, 0)]` satisfies `Y ^ 2 = Y ^ 3`,
`(Y.rank : ℚ × ℚ) = Y.trace`, and `Y.rank = (Y ^ 2).rank`, yet is not idempotent; and
`X = !![(1, 0), (0, 1); (0, 0), (0, 0)]` satisfies `X ^ 2 = X ^ 3` while
`X.trace ≠ ((X ^ 2).rank : ℚ × ℚ)`. -/
example :
    (let Y : Matrix (Fin 2) (Fin 2) (ℚ × ℚ) := !![(0, 0), (0, 1); (0, 0), (0, 0)];
      Y ^ 2 = Y ^ 3 ∧ (Y.rank : ℚ × ℚ) = Y.trace ∧ Y.rank = (Y ^ 2).rank ∧
        ¬ IsIdempotentElem Y) ∧
    (let X : Matrix (Fin 2) (Fin 2) (ℚ × ℚ) := !![(1, 0), (0, 1); (0, 0), (0, 0)];
      X ^ 2 = X ^ 3 ∧ X.trace ≠ ((X ^ 2).rank : ℚ × ℚ)) := by
  refine ⟨?_, ?_⟩
  · intro Y
    have hY2 : Y ^ 2 = 0 := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [sq, Y, Matrix.mul_apply, Fin.sum_univ_two]
    have hrankY : Y.rank = 0 :=
      rank_eq_zero_of_exists_ne_zero_smul_col_eq_zero (a := ((1 : ℚ), (0 : ℚ))) (by decide)
        fun j ↦ by ext i <;> fin_cases i <;> fin_cases j <;> simp [Y]
    refine ⟨by rw [pow_succ Y 2, hY2, zero_mul], by simp [hrankY, Y, trace_fin_two]; rfl,
      by rw [hrankY, hY2, rank_zero], fun h ↦ ?_⟩
    have h01 := congrArg (fun M ↦ (M 0 1).snd) (h.eq.symm.trans (by rw [← sq, hY2]))
    simp [Y] at h01
  · intro X
    have hX2 : X ^ 2 = !![((1 : ℚ), (0 : ℚ)), (0, 0); (0, 0), (0, 0)] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [sq, X, Matrix.mul_apply, Fin.sum_univ_two]
    have hX3 : X ^ 3 = X ^ 2 := by
      rw [pow_succ, hX2]
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [X, Matrix.mul_apply, Fin.sum_univ_two]
    have hrankX2 : (X ^ 2).rank = 0 :=
      rank_eq_zero_of_exists_ne_zero_smul_col_eq_zero (a := ((0 : ℚ), (1 : ℚ))) (by decide)
        fun j ↦ by ext i <;> fin_cases i <;> fin_cases j <;> simp [hX2]
    refine ⟨hX3.symm, fun h ↦ ?_⟩
    have hfst := congrArg Prod.fst h
    simp [X, trace_fin_two, hrankX2] at hfst

/-- Necessity of `2 ≤ m` in `Matrix.isIdempotentElem_iff_rank_eq_rank_pow_of_pow_eq_pow_succ`:
at `m = 1`, `!![0, 1; 0, 0]` has `X ^ 2 = X ^ 3` and `X.rank = (X ^ 1).rank` without being
idempotent; at `m = 0`, `0 : Matrix (Fin 1) (Fin 1) ℚ` is idempotent with
`X.rank ≠ (X ^ 0).rank`. -/
example :
    (let X : Matrix (Fin 2) (Fin 2) ℚ := !![0, 1; 0, 0];
      X ^ 2 = X ^ 3 ∧ X.rank = (X ^ 1).rank ∧ ¬ IsIdempotentElem X) ∧
    (let Y : Matrix (Fin 1) (Fin 1) ℚ := 0;
      Y ^ 2 = Y ^ 3 ∧ IsIdempotentElem Y ∧ Y.rank ≠ (Y ^ 0).rank) := by
  refine ⟨?_, ?_⟩
  · intro X
    have hX2 : X ^ 2 = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [sq, X, Matrix.mul_apply, Fin.sum_univ_two]
    refine ⟨by rw [pow_succ X 2, hX2, zero_mul], by simp, fun h ↦ ?_⟩
    have h01 := congrArg (fun M ↦ M 0 1) (h.eq.symm.trans (by rw [← sq, hX2]))
    simp [X] at h01
  · intro Y
    refine ⟨by simp [Y], IsIdempotentElem.zero, by simp [Y]⟩

end Examples

end Matrix
