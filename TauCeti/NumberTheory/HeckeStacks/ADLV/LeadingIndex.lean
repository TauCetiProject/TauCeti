/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Pointwise
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Order.ConditionallyCompleteLattice.WithTop
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.RingTheory.Valuation.Integers
public import TauCeti.NumberTheory.NumericalSemigroup.SemiModule
public import TauCeti.RingTheory.Isocrystal.StandardBlock
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.WithTop
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.SuccPred.Int
import Mathlib.Order.WithBot
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Module.Submodule.Pointwise
import TauCeti.Data.Int.DivMod
import TauCeti.Logic.Equiv.Fin.Rotate
import TauCeti.RingTheory.Valuation.AddValuation

/-!
# Leading indices of lattices for the superbasic isocrystal

Let `K` be a field with an additive valuation `v : K → ℤ ∪ {∞}`, let `h ≥ 1`, and write
`e_0, …, e_{h-1}` for the standard basis of `K^h`. Extend it to a family `(e_i)_{i ∈ ℤ}` by
`e_{i+h} = ϖ e_i` for an element `ϖ` of valuation `1`. Every nonzero `x = ∑_j x_j e_j` then has a
*leading index* `TauCeti.ADLV.leadingIndex v x`, the least of the integers `h v(x_j) + j`: writing
`x` in the basis `(e_i)` with coefficients of valuation zero, it is the first index that occurs.
The leading index behaves like a valuation: it is `∞` only at `0`, the leading index of a sum is
at least the smaller of the two leading indices, it is unchanged by adding a vector of larger
leading index, and multiplying by `c` adds `h v(c)`.

For a natural number `m` (coprime to `h` in Viehmann's setting, though nothing here needs it) and
a ring endomorphism `σ` of `K` preserving `v`, such as the Frobenius of `L = W(k)[1/p]` or of
`k((t))`, the superbasic element `b e_i = e_{i+m}` of `GL_h` of slope `m / h` gives the
`σ`-semilinear map `TauCeti.ADLV.superbasicFrobenius m σ ϖ`, `x ↦ b σ(x)`, which raises leading
indices by `m`. For a lattice `M`, the set `TauCeti.ADLV.leadingIndices v M` of leading indices of
its nonzero elements is Viehmann's set `A(M)`. It is a semi-module (`TauCeti.IsSemiModule`) as soon
as `b σ(M) ⊆ M`, that is, as soon as the relative position of `M` and `b σ(M)` has nonnegative
entries (`TauCeti.ADLV.isSemiModule_leadingIndices_span`). Write `M = O u_0 + ⋯ + O u_{h-1}` with
`O` the valuation ring. Then `M` has a basis with the same determinant whose leading indices lie in
distinct residue classes modulo `h` (`TauCeti.ADLV.exists_injective_leadingIndex_span_eq`), and
these leading indices form the residue basis of `A(M)`. The valuation of the determinant measures
the sum of that residue basis `B`: `2 ∑ B = h (h - 1) + 2 h v(det u)`
(`TauCeti.ADLV.two_mul_finsum_residueBasis_leadingIndices_span`). In particular, for `M` stable
under `b σ`, `A(M)` is a normalized semi-module (`TauCeti.IsNormalizedSemiModule`) exactly when
`v(det u) = 0`, that is, when `M` lies in the determinant-zero component of the affine Grassmannian
(`TauCeti.ADLV.isNormalizedSemiModule_leadingIndices_span_iff`). On the affine Deligne–Lusztig
variety of `b`, Viehmann labels the stratum of `M` by the extended semi-module `(A(M), φ_M)`
(`TauCeti.ExtendedSemiModule`). For a stable submodule with `A(M)` bounded below,
`Submodule.superbasicPhi` gives the greatest Frobenius divisibility attained at each leading
index and is `⊥` elsewhere. It is bounded above by `TauCeti.semiModuleJump` and grows by at
least one under translation by `h` when `σ` fixes `ϖ`.

The map `TauCeti.ADLV.superbasicFrobenius m σ ϖ` is defined over any commutative ring `K`. In this
generality it is bijective for `σ` bijective and `ϖ` a unit, and the composition rules for the
linear maps `b_n` hold. For a valuation `v` on a commutative ring it raises leading indices by `m`,
and `Submodule.superbasicPhi` is defined.

The proof needs no completeness of `K`: elementary row operations over `O` raise the sum of the
leading indices of a basis while keeping its span and its determinant, and that sum is bounded by
the valuation of the determinant, so the operations stop at a basis with distinct residues.
For such a basis the permutation term of the Leibniz formula that matches every basis vector to
the coordinate of its leading index has strictly smaller valuation than all the other terms.

## Main definitions

* `TauCeti.ADLV.leadingIndex v x`: the leading index `min_j (h v(x_j) + j)`, in `WithTop ℤ`.
* `TauCeti.ADLV.leadingIndices v M`: the set `A(M)` of leading indices of nonzero elements of `M`.
* `TauCeti.ADLV.leadingIndexSubmodule v h c`: the vectors of `K^h` of leading index at least `c`.
* `TauCeti.ADLV.superbasicFrobenius m σ ϖ`: the `σ`-semilinear map `b σ`, `b e_i = e_{i+m}`.
* `Submodule.superbasicPhi`: the Frobenius divisibility function `φ_M`.

## Main results

* `TauCeti.ADLV.leadingIndex_add_eq_left_of_lt` and `TauCeti.ADLV.leadingIndex_smul`: the
  leading index is unchanged by adding a vector of larger leading index, and multiplying by `c`
  adds `h v(c)`.
* `TauCeti.ADLV.leadingIndex_superbasicFrobenius`: `b σ` raises leading indices by `m`; it is
  bijective when `σ` is (`TauCeti.ADLV.superbasicFrobenius_bijective`), and replacing
  `b` by `ϖ ^ k b` replaces `m` by `m + k h` (`TauCeti.ADLV.superbasicFrobenius_add_mul`).
  The linear maps `b_n` compose as `b_n b_m = b_{n+m}`
  (`TauCeti.ADLV.superbasicFrobenius_id_superbasicFrobenius`), and commute with `b σ` when `σ`
  fixes `ϖ` (`TauCeti.ADLV.superbasicFrobenius_superbasicFrobenius_id_comm`); so
  `TauCeti.ADLV.leadingIndices_image_superbasicFrobenius`, `A(b_n M) = n + A(M)`, relates the
  leading indices of lattices in different determinant components.
* `Submodule.coe_le_superbasicPhi_iff`: if `A(M)` is bounded below, `n ≤ φ_M(a)` exactly
  when some `x ∈ M` of leading index `a` satisfies `b σ(x) ∈ ϖ^n M`, that is, when `a + m` is a
  leading index of `b σ(M) ∩ ϖ^n M` (`Submodule.coe_le_superbasicPhi_iff_add_mem_leadingIndices`).
* `TauCeti.ADLV.isSemiModule_leadingIndices`: `A(M)` is a semi-module for every nonzero
  `O`-submodule `M` stable under `b σ` with leading indices bounded below, for instance
  (`TauCeti.ADLV.isSemiModule_leadingIndices_span`) for the span of finitely many vectors, not all
  zero.
* `TauCeti.ADLV.exists_injective_leadingIndex_span_eq`: a lattice has a basis with the same
  determinant whose leading indices are distinct modulo `h`; for such a basis
  `TauCeti.ADLV.mem_leadingIndices_span_iff` and `TauCeti.ADLV.residueBasis_leadingIndices_span`
  describe `A(M)` and its residue basis. For instance `A(O^h) = [0, ∞)`
  (`TauCeti.ADLV.leadingIndices_span_single`).
* `TauCeti.ADLV.two_mul_finsum_residueBasis_leadingIndices_span`: the residue basis of `A(M)` has
  sum `h (h - 1) / 2 + h v(det u)`, and so
  `TauCeti.ADLV.isNormalizedSemiModule_leadingIndices_span_iff`: for `M` stable under `b σ`,
  `A(M)` is normalized exactly when `v(det u) = 0`.
* `TauCeti.ADLV.exists_forall_le_leadingIndex_mem_span`: the `O`-span of a basis of `K^h` contains
  every vector of large enough leading index.
* `TauCeti.ADLV.mem_of_forall_exists_le_leadingIndex_sub`: every `O`-submodule `M` of `K^h` is
  closed for the leading index. Hence (`TauCeti.ADLV.mem_of_forall_mem_leadingIndices`), for
  `M ≤ N`, if the leading indices `≥ a` of `N` are leading indices of `M`, then `M` contains the
  vectors of `N` of leading index at least `a`; for instance
  (`TauCeti.ADLV.mem_of_Ici_subset_leadingIndices`) all vectors of leading index at least `a` if
  `A(M)` contains the half-line `[a, ∞)`. An `O`-submodule containing all these vectors spans `K^h`
  over `K` (`TauCeti.ADLV.span_eq_top_of_leadingIndexSubmodule_le`). Two `O`-submodules `M ≤ N`
  with the same leading indices are equal (`TauCeti.ADLV.eq_of_le_of_leadingIndices_subset`).
  The standard lattice `O^h` is the set of vectors of nonnegative leading index
  (`TauCeti.ADLV.mem_span_single_iff`).

## References

* [Vie06] E. Viehmann, *The dimension of some affine Deligne–Lusztig varieties*,
  Ann. Sci. École Norm. Sup. (4) 39 (2006), 513–526, §2 and §4.
-/

public section

namespace TauCeti.ADLV

open Finset

variable {K : Type*} {h : ℕ}

section

variable [Ring K] (v : AddValuation K (WithTop ℤ))

/-! ### The leading index of a vector -/

/-- The *leading index* of `x : K^h` ([Vie06, §2]): the least of the integers `h v(x_j) + j`, and
`⊤` if all coordinates have valuation `⊤`. Over a field, in the basis `e_{j + h n} = ϖ^n e_j`
with `v(ϖ) = 1`, it is the first index at which `x` has a nonzero coefficient. -/
def leadingIndex (x : Fin h → K) : WithTop ℤ :=
  univ.inf fun j => (v (x j)).map fun n => h * n + j

variable {v} {x y : Fin h → K}

/-- The contribution `h n + j` of the coordinate `j`, extended by `⊤ ↦ ⊤`. -/
private theorem map_coe (j : Fin h) (n : ℤ) :
    ((n : WithTop ℤ).map fun n : ℤ => (h : ℤ) * n + j) = ((h * n + j : ℤ) : WithTop ℤ) :=
  WithTop.map_coe _ _

private theorem map_add_coe (j : Fin h) (k : ℤ) (w : WithTop ℤ) :
    (((k : WithTop ℤ) + w).map fun n : ℤ => (h : ℤ) * n + j) =
      (w.map fun n : ℤ => (h : ℤ) * n + j) + ((h * k : ℤ) : WithTop ℤ) := by
  induction w using WithTop.recTopCoe with
  | top => simp
  | coe n =>
    rw [← WithTop.coe_add, map_coe, map_coe, ← WithTop.coe_add]
    congr 1
    ring

private theorem map_mono (j : Fin h) {w w' : WithTop ℤ} (hw : w ≤ w') :
    (w.map fun n : ℤ => (h : ℤ) * n + j) ≤ w'.map (fun n : ℤ => (h : ℤ) * n + j) :=
  Monotone.withTop_map (fun a b hab => by
    have : (0 : ℤ) ≤ h := by positivity
    nlinarith) hw

/-- `a ≤ leadingIndex v x` exactly when `a ≤ h v(x_j) + j` for every `j`. -/
theorem le_leadingIndex_iff {a : WithTop ℤ} :
    a ≤ leadingIndex v x ↔ ∀ j : Fin h, a ≤ (v (x j)).map fun n : ℤ => (h : ℤ) * n + j := by
  simp [leadingIndex]

/-- The leading index is at most `h v(x_j) + j` for every coordinate `j`. -/
theorem leadingIndex_le (x : Fin h → K) (j : Fin h) :
    leadingIndex v x ≤ (v (x j)).map fun n : ℤ => (h : ℤ) * n + j :=
  le_leadingIndex_iff.mp le_rfl j

@[simp]
theorem leadingIndex_zero : leadingIndex v (0 : Fin h → K) = ⊤ := by
  simp [leadingIndex]

end

section

variable [DivisionRing K] {v : AddValuation K (WithTop ℤ)} {x : Fin h → K}

/-- The leading index is `⊤` exactly at `0`. -/
@[simp]
theorem leadingIndex_eq_top_iff : leadingIndex v x = ⊤ ↔ x = 0 := by
  simp [leadingIndex, Finset.inf_eq_top_iff, WithTop.map_eq_top_iff, funext_iff, v.top_iff]

theorem leadingIndex_ne_top_iff : leadingIndex v x ≠ ⊤ ↔ x ≠ 0 :=
  leadingIndex_eq_top_iff.not

end

section

variable [Ring K] {v : AddValuation K (WithTop ℤ)} {x y : Fin h → K}

/-- The leading index is attained at some coordinate. -/
theorem exists_leadingIndex_eq [NeZero h] (x : Fin h → K) :
    ∃ j : Fin h, leadingIndex v x = (v (x j)).map fun n : ℤ => (h : ℤ) * n + j := by
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_inf (univ : Finset (Fin h)) univ_nonempty
    fun j => (v (x j)).map fun n : ℤ => (h : ℤ) * n + j
  exact ⟨j, hj⟩

/-- The leading index of `x` is the integer `a` exactly when it is at least `a` and the coordinate
of `x` in the residue class of `a` modulo `h` has valuation `a / h`. -/
theorem leadingIndex_eq_coe_iff {a : ℤ} :
    leadingIndex v x = a ↔ (a : WithTop ℤ) ≤ leadingIndex v x ∧
      ∃ j : Fin h, (j : ℤ) = a % h ∧ v (x j) = ((a / h : ℤ) : WithTop ℤ) := by
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · simp [leadingIndex]
  have : NeZero h := ⟨hh.ne'⟩
  constructor
  · intro ha
    refine ⟨ha.ge, ?_⟩
    obtain ⟨j, hj⟩ := exists_leadingIndex_eq (v := v) x
    rw [ha] at hj
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp fun ht : v (x j) = ⊤ => by simp [ht] at hj
    rw [← hn, map_coe, WithTop.coe_inj] at hj
    obtain ⟨hj₁, hj₂⟩ := Int.ediv_emod_of_mul_add_fin_eq hj.symm
    exact ⟨j, hj₂.symm, by rw [← hn, hj₁]⟩
  · rintro ⟨hle, j, hj, hv⟩
    refine le_antisymm ((leadingIndex_le x j).trans_eq ?_) hle
    rw [hv, map_coe, hj, Int.mul_ediv_add_emod]

/-- If the leading index of `x` is `a`, the coordinate of `x` in the residue class of `a` modulo
`h` has valuation `a / h`. -/
theorem valuation_eq_ediv_of_leadingIndex_eq {a : ℤ} (ha : leadingIndex v x = a)
    {j : Fin h} (hj : (j : ℤ) = a % h) : v (x j) = ((a / h : ℤ) : WithTop ℤ) := by
  obtain ⟨-, j', hj', hv⟩ := leadingIndex_eq_coe_iff.mp ha
  rwa [Fin.ext (by exact_mod_cast hj'.trans hj.symm : (j' : ℕ) = j)] at hv

/-- If the leading index of `x` is `a` and `v(x_j) = n`, then `a ≤ h n + j`. -/
private theorem le_mul_add_of_leadingIndex_eq {a n : ℤ} (ha : leadingIndex v x = a) {j : Fin h}
    (hn : v (x j) = n) : a ≤ h * n + j := by
  have := (leadingIndex_le x j).trans_eq (by rw [hn, map_coe])
  rwa [ha, WithTop.coe_le_coe] at this

/-- The leading index of `c e_i` is `h v(c) + i`. -/
@[simp]
theorem leadingIndex_single (i : Fin h) (c : K) :
    leadingIndex v (Pi.single i c) = (v c).map fun n : ℤ => (h : ℤ) * n + i := by
  refine le_antisymm ((leadingIndex_le _ i).trans_eq (by simp))
    (le_leadingIndex_iff.mpr fun j => ?_)
  by_cases hj : j = i
  · subst hj
    simp
  · simp [hj]

/-- The leading index of a sum is at least the smaller of the two leading indices. -/
theorem min_le_leadingIndex_add (x y : Fin h → K) :
    min (leadingIndex v x) (leadingIndex v y) ≤ leadingIndex v (x + y) := by
  refine le_leadingIndex_iff.mpr fun j => ?_
  rcases min_le_iff.mp (v.map_add (x j) (y j)) with hx | hy
  · exact (min_le_left _ _).trans ((leadingIndex_le x j).trans (map_mono j hx))
  · exact (min_le_right _ _).trans ((leadingIndex_le y j).trans (map_mono j hy))

@[simp]
theorem leadingIndex_neg (x : Fin h → K) : leadingIndex v (-x) = leadingIndex v x := by
  simp [leadingIndex, v.map_neg]

/-- Adding a vector of larger leading index does not change the leading index. -/
theorem leadingIndex_add_eq_left_of_lt (hlt : leadingIndex v x < leadingIndex v y) :
    leadingIndex v (x + y) = leadingIndex v x := by
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · simp [leadingIndex] at hlt
  have : NeZero h := ⟨hh.ne'⟩
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp hlt.ne_top
  obtain ⟨-, j, hj, hv⟩ := leadingIndex_eq_coe_iff.mp ha.symm
  rw [← ha]
  refine leadingIndex_eq_coe_iff.mpr ⟨?_, j, hj, ?_⟩
  · rw [ha]
    exact (le_min le_rfl hlt.le).trans (min_le_leadingIndex_add x y)
  · have hy : v (x j) < v (y j) := by
      by_contra hcon
      have := (leadingIndex_le y j).trans (map_mono j (not_lt.mp hcon))
      rw [hv, map_coe, hj, Int.mul_ediv_add_emod, ha] at this
      exact hlt.not_ge this
    rw [Pi.add_apply, v.map_add_eq_of_lt_left hy, hv]

/-- Multiplying by `c` of valuation `k` adds `h k` to the leading index. -/
theorem leadingIndex_smul {c : K} {k : ℤ} (hc : v c = k) (x : Fin h → K) :
    leadingIndex v (c • x) = leadingIndex v x + ((h * k : ℤ) : WithTop ℤ) := by
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · simp [leadingIndex]
  have : NeZero h := ⟨hh.ne'⟩
  apply le_antisymm
  · obtain ⟨j, hj⟩ := exists_leadingIndex_eq (v := v) x
    refine (leadingIndex_le _ j).trans_eq ?_
    rw [Pi.smul_apply, smul_eq_mul, v.map_mul, hc, map_add_coe, hj]
  · refine le_leadingIndex_iff.mpr fun j => ?_
    rw [Pi.smul_apply, smul_eq_mul, v.map_mul, hc, map_add_coe]
    exact add_le_add_left (leadingIndex_le x j) _

/-- Multiplying by an element of nonnegative valuation can only raise the leading index. -/
theorem leadingIndex_le_leadingIndex_smul {c : K} (hc : 0 ≤ v c) (x : Fin h → K) :
    leadingIndex v x ≤ leadingIndex v (c • x) :=
  le_leadingIndex_iff.mpr fun j => (leadingIndex_le x j).trans <| map_mono j <| by
    rw [Pi.smul_apply, smul_eq_mul, v.map_mul]
    exact le_add_of_nonneg_left hc

/-- A lower bound for the leading indices of the summands bounds that of the sum. -/
theorem le_leadingIndex_sum {ι : Type*} (s : Finset ι) (f : ι → Fin h → K) {a : WithTop ℤ}
    (hf : ∀ i ∈ s, a ≤ leadingIndex v (f i)) : a ≤ leadingIndex v (∑ i ∈ s, f i) :=
  Finset.sum_induction f (fun x => a ≤ leadingIndex v x)
    (fun x y hx hy => (le_min hx hy).trans (min_le_leadingIndex_add x y)) (by simp) hf

/-- A finite strict lower bound for the leading indices of the summands bounds that of the sum. -/
theorem lt_leadingIndex_sum {ι : Type*} (s : Finset ι) (f : ι → Fin h → K) {a : WithTop ℤ}
    (ha : a ≠ ⊤) (hf : ∀ i ∈ s, a < leadingIndex v (f i)) : a < leadingIndex v (∑ i ∈ s, f i) :=
  Finset.sum_induction f (fun x => a < leadingIndex v x)
    (fun x y hx hy => (lt_min hx hy).trans_le (min_le_leadingIndex_add x y))
    (by simpa using ha.lt_top) hf

/-- If one summand has strictly smaller leading index than all the others, it is the leading
index of the sum. -/
theorem leadingIndex_sum_eq_of_lt {ι : Type*} {s : Finset ι}
    {f : ι → Fin h → K} {i₀ : ι} (hi₀ : i₀ ∈ s)
    (hlt : ∀ i ∈ s, i ≠ i₀ → leadingIndex v (f i₀) < leadingIndex v (f i)) :
    leadingIndex v (∑ i ∈ s, f i) = leadingIndex v (f i₀) := by
  classical
  rw [← Finset.add_sum_erase s f hi₀]
  by_cases htop : leadingIndex v (f i₀) = ⊤
  · have : s.erase i₀ = ∅ := Finset.eq_empty_of_forall_notMem fun i hi => by
      have := hlt i (mem_of_mem_erase hi) (ne_of_mem_erase hi)
      rw [htop] at this
      exact not_top_lt this
    rw [this, sum_empty, add_zero]
  · exact leadingIndex_add_eq_left_of_lt (lt_leadingIndex_sum _ _ htop
      fun i hi => hlt i (mem_of_mem_erase hi) (ne_of_mem_erase hi))

end

section

variable [DivisionRing K] {v : AddValuation K (WithTop ℤ)} {x y : Fin h → K}

/-- Two vectors whose leading indices `b ≤ a` are congruent modulo `h`: subtracting a suitable
multiple `d y`, with `v(d) ≥ 0`, from `x` raises its leading index. -/
theorem exists_lt_leadingIndex_sub_smul {a b : ℤ} (hx : leadingIndex v x = a)
    (hy : leadingIndex v y = b) (hba : b ≤ a) (hmod : a % h = b % h) :
    ∃ d : K, 0 ≤ v d ∧ (a : WithTop ℤ) < leadingIndex v (x - d • y) := by
  obtain ⟨-, j, hj, hvx⟩ := leadingIndex_eq_coe_iff.mp hx
  have hvy := valuation_eq_ediv_of_leadingIndex_eq hy (hj.trans hmod)
  have hy0 : y j ≠ 0 := by rw [← v.ne_top_iff, hvy]; exact WithTop.coe_ne_top
  have hd : v (x j / y j) = ((a / h - b / h : ℤ) : WithTop ℤ) := by
    rw [v.map_div, hvx, hvy, WithTop.LinearOrderedAddCommGroup.coe_sub]
  refine ⟨x j / y j, ?_, ?_⟩
  · rw [hd, WithTop.coe_nonneg, sub_nonneg]
    exact Int.ediv_le_ediv (by exact_mod_cast j.pos) hba
  have hdy : leadingIndex v ((x j / y j) • y) = a := by
    rw [leadingIndex_smul hd, hy, ← WithTop.coe_add, WithTop.coe_inj]
    linear_combination Int.mul_ediv_add_emod a h - Int.mul_ediv_add_emod b h - hmod
  have hle : (a : WithTop ℤ) ≤ leadingIndex v (x - (x j / y j) • y) := by
    rw [sub_eq_add_neg]
    refine le_trans ?_ (min_le_leadingIndex_add _ _)
    rw [leadingIndex_neg, hx, hdy, min_self]
  refine hle.lt_of_ne fun heq => ?_
  have := valuation_eq_ediv_of_leadingIndex_eq heq.symm hj
  rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hy0, sub_self, v.map_zero] at this
  exact WithTop.top_ne_coe this

end

/-! ### The superbasic Frobenius -/

section

variable [CommRing K] {v : AddValuation K (WithTop ℤ)} {x y : Fin h → K}

/-- The `σ`-semilinear map `b σ` of the superbasic isocrystal of slope `m / h` ([Vie06, §2]): `b`
sends `e_i` to `e_{i+m}`, where `e_{i+h} = ϖ e_i`. In coordinates, the coordinate `j` of `x` is
moved to the coordinate `j + m` modulo `h`, after applying `σ` and multiplying by
`ϖ ^ ((j + m) / h)`. -/
def superbasicFrobenius [NeZero h] (m : ℕ) (σ : K →+* K) (ϖ : K) :
    (Fin h → K) →ₛₗ[σ] Fin h → K where
  toFun x k := ϖ ^ ((((k - Fin.ofNat h m : Fin h) : ℕ) + m) / h) * σ (x (k - Fin.ofNat h m))
  map_add' x y := by ext k; simp [mul_add]
  map_smul' c x := by ext k; simp only [Pi.smul_apply, smul_eq_mul, map_mul]; ring

/-- The coordinate `k` of `b σ (x)` is `ϖ ^ ((j + m) / h) σ(x_j)` for `j = k - m` in `Fin h`. -/
@[simp]
theorem superbasicFrobenius_apply [NeZero h] (m : ℕ) (σ : K →+* K) (ϖ : K) (x : Fin h → K)
    (k : Fin h) :
    superbasicFrobenius m σ ϖ x k =
      ϖ ^ ((((k - Fin.ofNat h m : Fin h) : ℕ) + m) / h) * σ (x (k - Fin.ofNat h m)) :=
  (rfl)

/-- The superbasic Frobenius of slope `0` applies `σ` to each coordinate. -/
@[simp]
theorem superbasicFrobenius_zero [NeZero h] (σ : K →+* K) (ϖ : K) (x : Fin h → K) :
    superbasicFrobenius 0 σ ϖ x = σ ∘ x := by
  ext k
  simp [Fin.ofNat_eq_cast, Nat.div_eq_of_lt k.isLt]

/-- The coordinate `j + m` of `b σ (x)` is `ϖ ^ ((j + m) / h) σ(x_j)`. -/
theorem superbasicFrobenius_apply_add [NeZero h] (m : ℕ) (σ : K →+* K) (ϖ : K) (x : Fin h → K)
    (j : Fin h) :
    superbasicFrobenius m σ ϖ x (j + Fin.ofNat h m) = ϖ ^ (((j : ℕ) + m) / h) * σ (x j) := by
  simp [superbasicFrobenius_apply]

/-- `b σ` sends `c e_j` to `ϖ ^ ((j + m) / h) σ(c) e_{j + m}`, for `j + m` taken modulo `h`. -/
theorem superbasicFrobenius_single [NeZero h] (m : ℕ) (σ : K →+* K) (ϖ : K) (j : Fin h) (c : K) :
    superbasicFrobenius m σ ϖ (Pi.single j c) =
      Pi.single (j + Fin.ofNat h m) (ϖ ^ (((j : ℕ) + m) / h) * σ c) := by
  ext k
  obtain ⟨i, rfl⟩ : ∃ i, k = i + Fin.ofNat h m := ⟨k - Fin.ofNat h m, by simp⟩
  rw [superbasicFrobenius_apply_add]
  rcases eq_or_ne i j with rfl | hij
  · simp
  · simp [hij]

/-- The contribution of the coordinate `j + m` of `b σ (x)` to its leading index is that of the
coordinate `j` of `x`, plus `m`. -/
private theorem map_superbasicFrobenius_apply_add [NeZero h] {m : ℕ} {σ : K →+* K} {ϖ : K}
    (hσ : ∀ c, v (σ c) = v c) (hϖ : v ϖ = 1) (x : Fin h → K) (j : Fin h) :
    ((v (superbasicFrobenius m σ ϖ x (j + Fin.ofNat h m))).map fun n : ℤ =>
        (h : ℤ) * n + ((j + Fin.ofNat h m : Fin h) : ℕ)) =
      ((v (x j)).map fun n : ℤ => (h : ℤ) * n + j) + (m : WithTop ℤ) := by
  have hval : ((j + Fin.ofNat h m : Fin h) : ℕ) = (j + m) % h := by
    rw [Fin.val_add, Fin.val_ofNat, Nat.add_mod_mod]
  have hdiv : (h : ℤ) * ((((j : ℕ) + m) / h : ℕ) : ℤ) + ((((j : ℕ) + m) % h : ℕ) : ℤ) =
      (j : ℕ) + m := by
    exact_mod_cast Nat.div_add_mod ((j : ℕ) + m) h
  rw [superbasicFrobenius_apply_add, v.map_mul, v.map_pow, hσ, hϖ, nsmul_one]
  induction v (x j) using WithTop.recTopCoe with
  | top => simp
  | coe n =>
    rw [← WithTop.coe_natCast, ← WithTop.coe_add, map_coe, map_coe, ← WithTop.coe_natCast,
      ← WithTop.coe_add, WithTop.coe_inj, hval]
    push_cast at hdiv ⊢
    linear_combination hdiv

/-- The superbasic Frobenius `b σ` raises leading indices by `m`, for `σ` preserving `v` and
`v(ϖ) = 1`. -/
theorem leadingIndex_superbasicFrobenius [NeZero h] {m : ℕ} {σ : K →+* K} {ϖ : K}
    (hσ : ∀ c, v (σ c) = v c) (hϖ : v ϖ = 1) (x : Fin h → K) :
    leadingIndex v (superbasicFrobenius m σ ϖ x) = leadingIndex v x + m := by
  apply le_antisymm
  · obtain ⟨j, hj⟩ := exists_leadingIndex_eq (v := v) x
    exact (leadingIndex_le _ (j + Fin.ofNat h m)).trans_eq
      (by rw [map_superbasicFrobenius_apply_add hσ hϖ, hj])
  · refine le_leadingIndex_iff.mpr fun k => ?_
    obtain ⟨j, rfl⟩ : ∃ j, k = j + Fin.ofNat h m := ⟨k - Fin.ofNat h m, (sub_add_cancel _ _).symm⟩
    rw [map_superbasicFrobenius_apply_add hσ hϖ]
    exact add_le_add_left (leadingIndex_le x j) _

/-- The vector `b σ(x)` has leading index `a + m` exactly when `x` has leading index `a`. -/
theorem leadingIndex_superbasicFrobenius_eq_add_iff [NeZero h] {m : ℕ} {σ : K →+* K} {ϖ : K}
    (hσ : ∀ c, v (σ c) = v c) (hϖ : v ϖ = 1) {a : ℤ} :
    leadingIndex v (superbasicFrobenius m σ ϖ x) = ((a + m : ℤ) : WithTop ℤ) ↔
      leadingIndex v x = a := by
  rw [leadingIndex_superbasicFrobenius hσ hϖ, WithTop.coe_add, WithTop.coe_natCast,
    WithTop.add_right_inj (WithTop.natCast_ne_top m)]

/-- The superbasic Frobenius `b σ` is surjective when `σ` is surjective and `ϖ` is a unit. -/
theorem superbasicFrobenius_surjective [NeZero h] {m : ℕ} {σ : K →+* K} {ϖ : K}
    (hσ : Function.Surjective σ) (hϖ : IsUnit ϖ) :
    Function.Surjective (superbasicFrobenius (h := h) m σ ϖ) := by
  intro y
  obtain ⟨ϖ, rfl⟩ := hϖ
  refine ⟨fun j => Function.surjInv hσ
    (((ϖ ^ (((j : ℕ) + m) / h))⁻¹ : Kˣ) * y (j + Fin.ofNat h m)), ?_⟩
  ext k
  obtain ⟨j, rfl⟩ : ∃ j, k = j + Fin.ofNat h m := ⟨k - Fin.ofNat h m, (sub_add_cancel _ _).symm⟩
  rw [superbasicFrobenius_apply_add, Function.surjInv_eq hσ, ← Units.val_pow_eq_pow_val,
    Units.mul_inv_cancel_left]

/-- The superbasic Frobenius `b σ` is bijective when `σ` is bijective and `ϖ` is a unit. -/
theorem superbasicFrobenius_bijective [NeZero h] {m : ℕ} {σ : K →+* K} {ϖ : K}
    (hσ : Function.Bijective σ) (hϖ : IsUnit ϖ) :
    Function.Bijective (superbasicFrobenius (h := h) m σ ϖ) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr fun x hx => funext fun j => ?_,
    superbasicFrobenius_surjective hσ.2 hϖ⟩
  have hj := congrFun hx (j + Fin.ofNat h m)
  rw [superbasicFrobenius_apply_add, Pi.zero_apply, (hϖ.pow _).mul_right_eq_zero] at hj
  exact (map_eq_zero_iff σ hσ.1).mp hj

/-- Multiplying the superbasic element `b` by `ϖ ^ k` replaces `m` by `m + k h`. -/
theorem superbasicFrobenius_add_mul [NeZero h] (m k : ℕ) (σ : K →+* K) (ϖ : K)
    (x : Fin h → K) :
    superbasicFrobenius (m + k * h) σ ϖ x = ϖ ^ k • superbasicFrobenius m σ ϖ x := by
  have hof : Fin.ofNat h (m + k * h) = Fin.ofNat h m :=
    Fin.ext (by simp [Nat.add_mul_mod_self_right])
  ext j
  simp only [superbasicFrobenius_apply, hof, Pi.smul_apply, smul_eq_mul]
  rw [← add_assoc, Nat.add_mul_div_right _ _ (Nat.pos_of_ne_zero (NeZero.ne h)), pow_add]
  ring

/-- Applying the linear superbasic map of slope `n / h` after `b σ` gives the superbasic Frobenius
of slope `(n + m) / h`: `b_n (b_m σ(x)) = b_{n+m} σ(x)`. -/
theorem superbasicFrobenius_id_superbasicFrobenius [NeZero h] (n m : ℕ) (σ : K →+* K) (ϖ : K)
    (x : Fin h → K) :
    superbasicFrobenius n (RingHom.id K) ϖ (superbasicFrobenius m σ ϖ x) =
      superbasicFrobenius (n + m) σ ϖ x := by
  funext k
  obtain ⟨j, rfl⟩ : ∃ j, k = j + Fin.ofNat h m + Fin.ofNat h n :=
    ⟨k - Fin.ofNat h n - Fin.ofNat h m, by simp⟩
  have hexp : (((j + Fin.ofNat h m : Fin h) : ℕ) + n) / h + ((j : ℕ) + m) / h =
      ((j : ℕ) + (n + m)) / h := by
    rw [Fin.val_add, Fin.val_ofNat, Nat.add_mod_mod, ← Nat.add_mul_div_left _ _ (NeZero.pos h)]
    congr 1
    linarith [Nat.mod_add_div ((j : ℕ) + m) h]
  have hk : j + Fin.ofNat h m + Fin.ofNat h n = j + Fin.ofNat h (n + m) := by
    rw [add_assoc]
    congr 1
    ext
    simp [Fin.val_add, add_comm]
  rw [superbasicFrobenius_apply_add, RingHom.id_apply, superbasicFrobenius_apply_add, hk,
    superbasicFrobenius_apply_add, ← mul_assoc, ← pow_add, hexp]

/-- If `σ` fixes `ϖ`, the superbasic Frobenius `b_m σ` commutes with the linear superbasic map
`b_n`: `b_m σ(b_n x) = b_{m+n} σ(x)`. -/
theorem superbasicFrobenius_superbasicFrobenius_id [NeZero h] {σ : K →+* K} {ϖ : K}
    (hfix : σ ϖ = ϖ) (m n : ℕ) (x : Fin h → K) :
    superbasicFrobenius m σ ϖ (superbasicFrobenius n (RingHom.id K) ϖ x) =
      superbasicFrobenius (m + n) σ ϖ x := by
  rw [← superbasicFrobenius_id_superbasicFrobenius]
  ext k
  simp [hfix]

/-- If `σ` fixes `ϖ`, the linear superbasic map `b_n` commutes with the superbasic Frobenius
`b_m σ`. -/
theorem superbasicFrobenius_superbasicFrobenius_id_comm [NeZero h] {σ : K →+* K} {ϖ : K}
    (hfix : σ ϖ = ϖ) (m n : ℕ) (x : Fin h → K) :
    superbasicFrobenius m σ ϖ (superbasicFrobenius n (RingHom.id K) ϖ x) =
      superbasicFrobenius n (RingHom.id K) ϖ (superbasicFrobenius m σ ϖ x) := by
  rw [superbasicFrobenius_superbasicFrobenius_id hfix, superbasicFrobenius_id_superbasicFrobenius,
    add_comm]

end

section

variable [Field K] {v : AddValuation K (WithTop ℤ)}

/-- The superbasic operator applies `σ` once, then iterates the linear standard block shift. -/
theorem superbasicFrobenius_eq_iterate_standardBlockFrobenius [NeZero h]
    (m : ℕ) (σ : K →+* K) (ϖ : K) (x : Fin h → K) :
    superbasicFrobenius m σ ϖ x =
      (standardBlockFrobenius (RingEquiv.refl K) ϖ 1 h)^[m] (σ ∘ x) := by
  induction m with
  | zero =>
    ext j
    simp [Fin.ofNat_eq_cast, Nat.div_eq_of_lt j.isLt]
  | succ m ih =>
    rw [Function.iterate_succ_apply', ← ih]
    funext k
    obtain ⟨j, rfl⟩ := (Equiv.addRight (Fin.ofNat h (m + 1))).surjective k
    have hs : (finRotate h).symm (j + Fin.ofNat h (m + 1)) = j + Fin.ofNat h m := by
      apply (finRotate h).symm_apply_eq.mpr
      simp only [Fin.add_ofNat, ← Nat.add_assoc, Fin.finRotate_ofNat]
    rw [Equiv.coe_addRight, superbasicFrobenius_apply_add, standardBlockFrobenius_apply]
    rw [hs, superbasicFrobenius_apply_add]
    simp only [Fin.add_ofNat, Fin.val_ofNat, ← Nat.add_assoc]
    split_ifs with he
    · simp [Nat.succ_div_of_mod_eq_zero he, pow_succ', mul_assoc]
    · simp [Nat.succ_div_of_mod_ne_zero he]

/-- The standard block of exponent one shifts the leading index by one. -/
theorem leadingIndex_standardBlockFrobenius {σ : K ≃+* K} {ϖ : K}
    (hσ : ∀ c, v (σ c) = v c) (hϖ : v ϖ = 1) (x : Fin h → K) :
    leadingIndex v (standardBlockFrobenius σ ϖ 1 h x) = leadingIndex v x + 1 := by
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · simp [leadingIndex]
  have : NeZero h := ⟨hh.ne'⟩
  have he : standardBlockFrobenius σ ϖ 1 h x = superbasicFrobenius 1 (σ : K →+* K) ϖ x := by
    rw [superbasicFrobenius_eq_iterate_standardBlockFrobenius, Function.iterate_one]
    funext j
    simp only [standardBlockFrobenius_apply, Function.comp_apply, RingEquiv.refl_apply,
      RingHom.coe_coe]
  rw [he, leadingIndex_superbasicFrobenius (σ := (σ : K →+* K)) hσ hϖ, Nat.cast_one]

end

/-! ### Leading indices of a lattice -/

section

variable [Ring K] {v : AddValuation K (WithTop ℤ)}

variable (v) in
/-- The set `A(M)` of finite leading indices of vectors of `M ⊆ K^h` ([Vie06, §2]). -/
def leadingIndices (M : Set (Fin h → K)) : Set ℤ :=
  {a | ∃ x ∈ M, leadingIndex v x = a}

@[simp]
theorem mem_leadingIndices {M : Set (Fin h → K)} {a : ℤ} :
    a ∈ leadingIndices v M ↔ ∃ x ∈ M, leadingIndex v x = a :=
  Iff.rfl

/-- The leading indices of a finitely generated submodule over integral scalars are bounded
below. -/
theorem _root_.Submodule.FG.bddBelow_leadingIndices {R : Type*} [Semiring R] [Module R K]
    [IsScalarTower R K K] {M : Submodule R (Fin h → K)} (hM : M.FG)
    (hR : ∀ c : R, 0 ≤ v (c • (1 : K))) :
    BddBelow (leadingIndices v (M : Set (Fin h → K))) := by
  obtain ⟨s, rfl⟩ := hM
  obtain ⟨b, hb⟩ := (s.finite_toSet.image fun x => (leadingIndex v x).untopD 0).bddBelow
  refine ⟨b, ?_⟩
  rintro a ha
  obtain ⟨x, hx, he⟩ := mem_leadingIndices.mp ha
  rw [← WithTop.coe_le_coe, ← he]
  clear he
  induction hx using Submodule.span_induction with
  | mem x hx =>
    exact (WithTop.coe_le_coe.mpr (hb (Set.mem_image_of_mem _ hx))).trans (WithTop.coe_untopD_le ..)
  | zero => simp
  | add x y _ _ hx hy => exact (le_min hx hy).trans (min_le_leadingIndex_add x y)
  | smul c x _ hx =>
    rw [← smul_one_smul K c x]
    exact hx.trans (leadingIndex_le_leadingIndex_smul (hR c) x)

/-- If `R` is a ring of integers for `v`, the leading indices of a finitely generated `R`-submodule
of `K^h` are bounded below. -/
theorem _root_.Submodule.FG.bddBelow_leadingIndices_of_integers {K R : Type*} [CommRing K]
    {v : AddValuation K (WithTop ℤ)} [CommRing R] [Algebra R K] {M : Submodule R (Fin h → K)}
    (hM : M.FG) (hR : (AddValuation.toValuation v).Integers R) :
    BddBelow (leadingIndices v (M : Set (Fin h → K))) :=
  hM.bddBelow_leadingIndices fun c ↦ by
    rw [← Algebra.algebraMap_eq_smul_one]
    exact hR.zero_le_map_algebraMap c

/-- The leading indices of the `O`-span of finitely many vectors are bounded below. -/
theorem bddBelow_leadingIndices_span {ι : Type*} [Finite ι] (u : ι → Fin h → K) :
    BddBelow (leadingIndices v
      (Submodule.span (AddValuation.toValuation v).integer (Set.range u) : Set (Fin h → K))) :=
  (Submodule.fg_span (Set.finite_range u)).bddBelow_leadingIndices fun c => by
    simpa [Subring.smul_def] using (AddValuation.mem_integer_toValuation_iff v).mp c.property

end

/-- Over a division ring, a submodule has a finite leading index exactly when it is nonzero. -/
@[simp]
theorem leadingIndices_nonempty_iff [DivisionRing K] {R : Type*} [Semiring R] [Module R K]
    {v : AddValuation K (WithTop ℤ)} {M : Submodule R (Fin h → K)} :
    (leadingIndices v (M : Set (Fin h → K))).Nonempty ↔ M ≠ ⊥ := by
  simp only [Set.Nonempty, mem_leadingIndices, SetLike.mem_coe]
  constructor
  · rintro ⟨a, x, hx, he⟩ rfl
    simp [(Submodule.mem_bot R).mp hx] at he
  · intro hM
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hM
    obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp (leadingIndex_ne_top_iff.mpr hx0)
    exact ⟨a, x, hx, ha.symm⟩

section

variable [Field K] {v : AddValuation K (WithTop ℤ)}

/-- Viehmann's set `A(M)` is a semi-module for every nonzero submodule over scalars containing
an element of valuation one, with leading indices bounded below and stable under `b σ`
([Vie06, §2]). -/
theorem isSemiModule_leadingIndices [NeZero h] {m : ℕ} {σ : K →+* K}
    {R : Type*} [CommSemiring R] [Algebra R K] {ϖ : R}
    (hσ : ∀ c, v (σ c) = v c) (hϖ : v (algebraMap R K ϖ) = 1)
    {M : Submodule R (Fin h → K)} (hM : M ≠ ⊥)
    (hbdd : BddBelow (leadingIndices v (M : Set (Fin h → K))))
    (hΦ : ∀ x ∈ M, superbasicFrobenius m σ (algebraMap R K ϖ) x ∈ M) :
    IsSemiModule m h (leadingIndices v (M : Set (Fin h → K))) where
  nonempty := leadingIndices_nonempty_iff.mpr hM
  bddBelow := hbdd
  add_m_mem := by
    rintro a ⟨x, hx, hxa⟩
    refine ⟨_, hΦ x hx, ?_⟩
    rw [leadingIndex_superbasicFrobenius hσ hϖ, hxa]
    norm_cast
  add_h_mem := by
    rintro a ⟨x, hx, hxa⟩
    refine ⟨_, M.smul_mem ϖ hx, ?_⟩
    rw [← IsScalarTower.algebraMap_smul K ϖ x, leadingIndex_smul (k := 1) (by simpa using hϖ)]
    simp [hxa]

open scoped Pointwise in
/-- The superbasic Frobenius `b σ` of slope `m / h` translates the leading indices of a set of
vectors by `m`: `A(b σ(M)) = m + A(M)`. -/
theorem leadingIndices_image_superbasicFrobenius [NeZero h] {σ : K →+* K} {ϖ : K}
    (hσ : ∀ c, v (σ c) = v c) (hϖ : v ϖ = 1) (m : ℕ) (M : Set (Fin h → K)) :
    leadingIndices v (superbasicFrobenius m σ ϖ '' M) = (m : ℤ) +ᵥ leadingIndices v M := by
  ext a
  simp only [mem_leadingIndices, Set.exists_mem_image, Set.mem_vadd_set_iff_neg_vadd_mem,
    vadd_eq_add, leadingIndex_superbasicFrobenius hσ hϖ]
  refine exists_congr fun x => and_congr_right fun _ => ?_
  induction leadingIndex v x using WithTop.recTopCoe with
  | top =>
    rw [WithTop.top_add]
    exact iff_of_false WithTop.top_ne_coe WithTop.top_ne_coe
  | coe b =>
    rw [← WithTop.coe_natCast, ← WithTop.coe_add, WithTop.coe_inj, WithTop.coe_inj]
    omega

/-- Viehmann's set `A(M)` of the `O`-span `M` of finitely many vectors, not all zero, is a
semi-module when `M` is stable under the superbasic Frobenius `b σ` ([Vie06, §2]). -/
theorem isSemiModule_leadingIndices_span [NeZero h] {m : ℕ} {σ : K →+* K} {ϖ : K}
    (hσ : ∀ c, v (σ c) = v c) (hϖ : v ϖ = 1) {ι : Type*} [Finite ι] {u : ι → Fin h → K}
    (hu : u ≠ 0)
    (hΦ : ∀ x ∈ Submodule.span (AddValuation.toValuation v).integer (Set.range u),
      superbasicFrobenius m σ ϖ x ∈
        Submodule.span (AddValuation.toValuation v).integer (Set.range u)) :
    IsSemiModule m h (leadingIndices v
      (Submodule.span (AddValuation.toValuation v).integer (Set.range u) : Set (Fin h → K))) :=
  isSemiModule_leadingIndices (R := (AddValuation.toValuation v).integer)
    (ϖ := ⟨ϖ, (AddValuation.mem_integer_toValuation_iff v).mpr
      (zero_le_one.trans_eq hϖ.symm)⟩) hσ hϖ
    (fun hbot => hu (funext fun i => Submodule.span_eq_bot.mp hbot _ ⟨i, rfl⟩))
    (bddBelow_leadingIndices_span u) hΦ

/-! ### The determinant and the residue basis -/

/-- If the vectors `u i` have leading indices `a i` and the Leibniz term of the permutation `τ`
has valuation `k`, then `∑ a ≤ h k + (0 + 1 + ⋯ + (h - 1))`. -/
private theorem sum_le_of_map_prod_eq {u : Fin h → Fin h → K} {a : Fin h → ℤ}
    (ha : ∀ i, leadingIndex v (u i) = a i) (τ : Equiv.Perm (Fin h)) {k : ℤ}
    (hk : v (∏ i, u (τ i) i) = k) : ∑ i, a i ≤ h * k + ∑ j : Fin h, (j : ℤ) := by
  obtain ⟨n, hn, rfl⟩ := v.exists_coe_of_map_prod_eq hk
  rw [← Equiv.sum_comp τ a, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun i hi => le_mul_add_of_leadingIndex_eq (ha (τ i)) (hn i hi)

/-- The inequality of `sum_le_of_map_prod_eq` is strict as soon as `τ` sends some coordinate `i`
to a vector whose leading index is not congruent to `i` modulo `h`. -/
private theorem sum_lt_of_map_prod_eq {u : Fin h → Fin h → K} {a : Fin h → ℤ}
    (ha : ∀ i, leadingIndex v (u i) = a i) (τ : Equiv.Perm (Fin h)) {k : ℤ}
    (hk : v (∏ i, u (τ i) i) = k) {i₀ : Fin h} (hi₀ : (i₀ : ℤ) ≠ a (τ i₀) % h) :
    ∑ i, a i < h * k + ∑ j : Fin h, (j : ℤ) := by
  obtain ⟨n, hn, rfl⟩ := v.exists_coe_of_map_prod_eq hk
  rw [← Equiv.sum_comp τ a, mul_sum, ← sum_add_distrib]
  refine sum_lt_sum (fun i hi => le_mul_add_of_leadingIndex_eq (ha (τ i)) (hn i hi))
    ⟨i₀, mem_univ _, ?_⟩
  exact (le_mul_add_of_leadingIndex_eq (ha (τ i₀)) (hn i₀ (mem_univ _))).lt_of_ne fun heq =>
    hi₀ (Int.ediv_emod_of_mul_add_fin_eq heq.symm).2.symm

/-- The Leibniz term of the permutation `τ` has valuation above `n` as soon as `h n < h k`
whenever the product `∏ u (τ i) i` has finite valuation `k`. -/
private theorem lt_map_sign_mul_prod {u : Fin h → Fin h → K} (τ : Equiv.Perm (Fin h)) {n : ℤ}
    (H : ∀ k : ℤ, v (∏ i, u (τ i) i) = k → (h : ℤ) * n < h * k) :
    (n : WithTop ℤ) < v ((Equiv.Perm.sign τ : ℤ) * ∏ i, u (τ i) i) := by
  rw [v.map_mul, v.map_units_intCast, zero_add]
  by_cases htop : v (∏ i, u (τ i) i) = ⊤
  · rw [htop]
    exact WithTop.coe_lt_top n
  obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp htop
  rw [← hk, WithTop.coe_lt_coe]
  exact lt_of_mul_lt_mul_left (H k hk.symm) (by positivity)

/-- If the vectors `u i` have leading indices `a i`, then
`∑ a ≤ h v(det u) + (0 + 1 + ⋯ + (h - 1))`. -/
private theorem sum_le_of_map_det_eq {u : Fin h → Fin h → K} {a : Fin h → ℤ}
    (ha : ∀ i, leadingIndex v (u i) = a i) {n : ℤ} (hn : v (Matrix.of u).det = n) :
    ∑ i, a i ≤ h * n + ∑ j : Fin h, (j : ℤ) := by
  by_contra hlt
  push Not at hlt
  have : (n : WithTop ℤ) < v (Matrix.of u).det := by
    rw [Matrix.det_apply']
    simp only [Matrix.of_apply]
    refine v.map_lt_sum WithTop.coe_ne_top fun τ _ => lt_map_sign_mul_prod τ fun k hk => ?_
    have := sum_le_of_map_prod_eq ha τ hk
    linarith
  rw [hn] at this
  exact lt_irrefl _ this

/-- If the vectors `u i` have leading indices `a i` that are pairwise distinct modulo `h`, then
`h v(det u) + (0 + 1 + ⋯ + (h - 1)) = ∑ a`: the Leibniz term matching each `u i` with the
coordinate of its leading index has strictly smaller valuation than the others. -/
private theorem exists_map_det_eq_of_injective {u : Fin h → Fin h → K} {a : Fin h → ℤ}
    (ha : ∀ i, leadingIndex v (u i) = a i) (hinj : Function.Injective fun i => a i % (h : ℤ)) :
    ∃ n : ℤ, v (Matrix.of u).det = n ∧ h * n + ∑ j : Fin h, (j : ℤ) = ∑ i, a i := by
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · exact ⟨0, by simp [v.map_one], by simp⟩
  have : NeZero h := ⟨hh.ne'⟩
  have hh' : (0 : ℤ) < h := by exact_mod_cast hh
  -- The residue of the leading index of each vector, as a permutation `e` of `Fin h`.
  let ρ : Fin h → Fin h := fun r => ⟨(a r % h).toNat, by
    have := Int.emod_lt_of_pos (a r) hh'
    have := Int.emod_nonneg (a r) hh'.ne'
    omega⟩
  have hρ : ∀ r, ((ρ r : ℕ) : ℤ) = a r % h := fun r =>
    Int.toNat_of_nonneg (Int.emod_nonneg _ hh'.ne')
  have hρinj : Function.Injective ρ := fun r s hrs => hinj (by
    simp only
    rw [← hρ, ← hρ, hrs])
  let e := Equiv.ofBijective ρ (Finite.injective_iff_bijective.mp hρinj)
  have he : ∀ r, e r = ρ r := fun r => Equiv.ofBijective_apply ρ _ r
  have hres : ∀ i : Fin h, (i : ℤ) = a (e.symm i) % h := fun i => by
    rw [← hρ, ← he, e.apply_symm_apply]
  -- The matching term `e.symm` has valuation `∑ i, a (e.symm i) / h`.
  have hk₀ : v (∏ i, u (e.symm i) i) = ((∑ i, a (e.symm i) / h : ℤ) : WithTop ℤ) := by
    rw [AddValuation.map_prod, WithTop.coe_sum]
    exact sum_congr rfl fun i _ => valuation_eq_ediv_of_leadingIndex_eq (ha _) (hres i)
  have hsum : h * ∑ i, a (e.symm i) / h + ∑ j : Fin h, (j : ℤ) = ∑ i, a i := by
    rw [← Equiv.sum_comp e.symm a, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [hres i]
    exact Int.mul_ediv_add_emod _ _
  have hterm : v ((Equiv.Perm.sign e.symm : ℤ) * ∏ i, u (e.symm i) i) =
      ((∑ i, a (e.symm i) / h : ℤ) : WithTop ℤ) := by
    rw [v.map_mul, v.map_units_intCast, zero_add, hk₀]
  refine ⟨_, ?_, hsum⟩
  rw [Matrix.det_apply', ← Finset.add_sum_erase _ _ (mem_univ e.symm)]
  simp only [Matrix.of_apply]
  -- The matching term has strictly smaller valuation than the sum of all the other terms.
  refine (v.map_add_eq_of_lt_left ?_).trans hterm
  rw [hterm]
  refine v.map_lt_sum WithTop.coe_ne_top fun τ hτ => lt_map_sign_mul_prod τ fun k hk => ?_
  obtain ⟨i₀, hi₀⟩ : ∃ i, τ i ≠ e.symm i := by
    by_contra hcon
    push Not at hcon
    exact ne_of_mem_erase hτ (Equiv.ext hcon)
  have hlt := sum_lt_of_map_prod_eq ha τ hk (i₀ := i₀) fun heq => hi₀ <| e.injective <| by
    rw [e.apply_symm_apply]
    exact Fin.ext (by have := hρ (τ i₀); rw [he]; omega)
  linarith

/-- The rows of a matrix with nonzero determinant have finite leading indices. -/
private theorem exists_leadingIndex_eq_coe_of_det_ne_zero {w : Fin h → Fin h → K}
    (hw : (Matrix.of w).det ≠ 0) : ∃ a : Fin h → ℤ, ∀ i, leadingIndex v (w i) = a i := by
  have : ∀ i, ∃ b : ℤ, leadingIndex v (w i) = b := fun i => by
    obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.mp (leadingIndex_ne_top_iff.mpr
      fun h0 : w i = 0 => hw (Matrix.det_eq_zero_of_row_eq_zero i fun j => by simp [h0]))
    exact ⟨b, hb.symm⟩
  choose a ha using this
  exact ⟨a, ha⟩

/-- One reduction step: if two rows of `w` have leading indices `a k ≤ a i` congruent modulo
`h`, subtracting from `w i` a multiple of `w k` with coefficient in `O` raises the sum of the
leading indices, and keeps the `O`-span of the rows and the determinant. -/
private theorem exists_sum_lt_of_not_injective {w : Fin h → Fin h → K}
    (hw : (Matrix.of w).det ≠ 0) {a : Fin h → ℤ} (ha : ∀ i, leadingIndex v (w i) = a i)
    (hinj : ¬Function.Injective fun i => a i % (h : ℤ)) :
    ∃ w' : Fin h → Fin h → K,
      Submodule.span (AddValuation.toValuation v).integer (Set.range w') =
        Submodule.span (AddValuation.toValuation v).integer (Set.range w) ∧
      (Matrix.of w').det = (Matrix.of w).det ∧
      ∃ a' : Fin h → ℤ, (∀ i, leadingIndex v (w' i) = a' i) ∧ ∑ i, a i < ∑ i, a' i := by
  obtain ⟨i, k, hik, hle, hmod⟩ : ∃ i k, k ≠ i ∧ a k ≤ a i ∧ a i % h = a k % h := by
    simp only [Function.Injective, not_forall] at hinj
    obtain ⟨x, y, hxy, hne⟩ := hinj
    rcases le_total (a x) (a y) with hle | hle
    · exact ⟨y, x, hne, hle, hxy.symm⟩
    · exact ⟨x, y, Ne.symm hne, hle, hxy⟩
  obtain ⟨d, hd, hlt⟩ := exists_lt_leadingIndex_sub_smul (ha i) (ha k) hle hmod
  set w' := Function.update w i (w i - d • w k) with hw'
  have hdet' : (Matrix.of w').det = (Matrix.of w).det := by
    have : Matrix.of w' = (Matrix.of w).updateRow i (Matrix.of w i + (-d) • Matrix.of w k) := by
      ext p q
      by_cases hp : p = i
      · subst hp
        simp [w', sub_eq_add_neg]
      · simp [w', Matrix.updateRow_ne hp, Function.update_of_ne hp]
    rw [this, Matrix.det_updateRow_add_smul_self _ (Ne.symm hik)]
  refine ⟨w', ?_, hdet', ?_⟩
  · have := Submodule.span_range_update_sub_smul hik w
      (⟨d, (AddValuation.mem_integer_toValuation_iff v).mpr hd⟩ :
        (AddValuation.toValuation v).integer)
    rwa [Subring.smul_def] at this
  obtain ⟨a', ha'⟩ := exists_leadingIndex_eq_coe_of_det_ne_zero (v := v) (hdet'.trans_ne hw)
  refine ⟨a', ha', sum_lt_sum (fun l _ => ?_) ⟨i, mem_univ _, ?_⟩⟩
  · rcases eq_or_ne l i with rfl | hl
    · have := ha' l
      rw [hw', Function.update_self] at this
      rw [this] at hlt
      exact_mod_cast hlt.le
    · have := ha' l
      rw [hw', Function.update_of_ne hl, ha l] at this
      exact_mod_cast this.le
  · have := ha' i
    rw [hw', Function.update_self] at this
    rw [this] at hlt
    exact_mod_cast hlt

/-- Every lattice `M = O u_0 + ⋯ + O u_{h-1}` has a basis `u'` with the same determinant whose
leading indices are pairwise distinct modulo `h` ([Vie06, §2]). -/
theorem exists_injective_leadingIndex_span_eq {u : Fin h → Fin h → K}
    (hu : (Matrix.of u).det ≠ 0) :
    ∃ u' : Fin h → Fin h → K,
      Submodule.span (AddValuation.toValuation v).integer (Set.range u') =
        Submodule.span (AddValuation.toValuation v).integer (Set.range u) ∧
      (Matrix.of u').det = (Matrix.of u).det ∧
      ∃ a : Fin h → ℤ, (∀ i, leadingIndex v (u' i) = a i) ∧
        Function.Injective fun i => a i % (h : ℤ) := by
  -- The sum of the leading indices of a basis with the determinant of `u` is at most `X`.
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp (v.ne_top_iff.mpr hu)
  obtain ⟨X, hX⟩ : ∃ X : ℤ, ∀ w : Fin h → Fin h → K, (Matrix.of w).det = (Matrix.of u).det →
      ∀ a : Fin h → ℤ, (∀ i, leadingIndex v (w i) = a i) → ∑ i, a i ≤ X :=
    ⟨_, fun w hw a ha => sum_le_of_map_det_eq ha (by rw [hw, hn])⟩
  -- Reduce by induction on how far the sum of the leading indices is from `X`.
  suffices H : ∀ N : ℕ, ∀ w : Fin h → Fin h → K,
      Submodule.span (AddValuation.toValuation v).integer (Set.range w) =
        Submodule.span (AddValuation.toValuation v).integer (Set.range u) →
      (Matrix.of w).det = (Matrix.of u).det → ∀ a : Fin h → ℤ,
      (∀ i, leadingIndex v (w i) = a i) → (X - ∑ i, a i).toNat ≤ N →
      ∃ u' : Fin h → Fin h → K,
        Submodule.span (AddValuation.toValuation v).integer (Set.range u') =
          Submodule.span (AddValuation.toValuation v).integer (Set.range u) ∧
        (Matrix.of u').det = (Matrix.of u).det ∧
        ∃ a : Fin h → ℤ, (∀ i, leadingIndex v (u' i) = a i) ∧
          Function.Injective fun i => a i % (h : ℤ) by
    obtain ⟨a, ha⟩ := exists_leadingIndex_eq_coe_of_det_ne_zero (v := v) hu
    exact H _ u rfl rfl a ha le_rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro w hspan hdet a ha hN
  by_cases hinj : Function.Injective fun i => a i % (h : ℤ)
  · exact ⟨w, hspan, hdet, a, ha, hinj⟩
  obtain ⟨w', hspan', hdet', a', ha', hlt⟩ :=
    exists_sum_lt_of_not_injective (hdet.trans_ne hu) ha hinj
  have hle := hX w' (hdet'.trans hdet) a' ha'
  exact ih _ (by omega) w' (hspan'.trans hspan) (hdet'.trans hdet) a' ha' le_rfl

/-- If `u i` has leading index `a`, then `a + h t` is a leading index of the `O`-span of `u`. -/
private theorem add_mul_mem_leadingIndices_span {ϖ : K} (hϖ : v ϖ = 1) {ι : Type*}
    {u : ι → Fin h → K} {i : ι} {a : ℤ} (ha : leadingIndex v (u i) = a) (t : ℕ) :
    a + h * t ∈ leadingIndices v
      (Submodule.span (AddValuation.toValuation v).integer (Set.range u) : Set (Fin h → K)) := by
  have hc := AddValuation.map_pow_of_map_eq_one hϖ t
  refine ⟨_, AddValuation.smul_mem_of_nonneg (by rw [hc]; exact_mod_cast t.zero_le)
    (Submodule.subset_span ⟨i, rfl⟩), ?_⟩
  rw [leadingIndex_smul hc, ha]
  norm_cast

/-- For a basis `u` of a lattice `M` whose leading indices `a i` are pairwise distinct modulo
`h`, the leading indices of `M` are the integers `a i + h t` with `t ≥ 0` ([Vie06, §2]). -/
theorem mem_leadingIndices_span_iff {ϖ : K} (hϖ : v ϖ = 1) {u : Fin h → Fin h → K}
    {a : Fin h → ℤ} (ha : ∀ i, leadingIndex v (u i) = a i)
    (hinj : Function.Injective fun i => a i % (h : ℤ)) {b : ℤ} :
    b ∈ leadingIndices v
      (Submodule.span (AddValuation.toValuation v).integer (Set.range u) : Set (Fin h → K)) ↔
      ∃ i, ∃ t : ℕ, b = a i + h * t := by
  refine ⟨?_, fun ⟨i, t, hb⟩ => hb ▸ add_mul_mem_leadingIndices_span hϖ (ha i) t⟩
  rintro ⟨x, hx, hxb⟩
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hx
  simp only [Subring.smul_def] at hxb
  have : NeZero h := ⟨fun h0 => by subst h0; simp [leadingIndex] at hxb⟩
  -- A nonzero summand `c l • u l` has leading index `a l + h v(c l)`, with `v (c l) ≥ 0`.
  have hc : ∀ l, (c l : K) ≠ 0 → ∃ k : ℤ, 0 ≤ k ∧
      leadingIndex v ((c l : K) • u l) = ((a l + h * k : ℤ) : WithTop ℤ) := fun l hl => by
    obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp (v.ne_top_iff.mpr hl)
    refine ⟨k, ?_, by rw [leadingIndex_smul hk.symm, ha]; norm_cast⟩
    have := (AddValuation.mem_integer_toValuation_iff v).mp (c l).property
    rw [← hk] at this
    exact_mod_cast this
  -- The summand of least leading index is nonzero, and its leading index is that of `x`.
  obtain ⟨l₀, -, hl₀⟩ := Finset.exists_min_image univ
    (fun l => leadingIndex v ((c l : K) • u l)) univ_nonempty
  have hcl₀ : (c l₀ : K) ≠ 0 := by
    intro h0
    have : (⊤ : WithTop ℤ) ≤ leadingIndex v (∑ l, (c l : K) • u l) :=
      le_leadingIndex_sum _ _ fun l _ => by
        have := hl₀ l (mem_univ l)
        rwa [h0, zero_smul, leadingIndex_zero] at this
    rw [hxb] at this
    exact WithTop.coe_ne_top (top_le_iff.mp this)
  obtain ⟨k₀, hk₀, hl₀eq⟩ := hc l₀ hcl₀
  have hsum := leadingIndex_sum_eq_of_lt (v := v) (s := univ)
    (f := fun l => (c l : K) • u l) (mem_univ l₀) fun l _ hl => by
      refine (hl₀ l (mem_univ l)).lt_of_ne fun heq => hl (hinj ?_)
      have hcl : (c l : K) ≠ 0 := fun h0 => by
        rw [h0, zero_smul, leadingIndex_zero, hl₀eq] at heq
        exact WithTop.coe_ne_top heq
      obtain ⟨k, -, hk⟩ := hc l hcl
      rw [hl₀eq, hk, WithTop.coe_inj] at heq
      have := congrArg (· % (h : ℤ)) heq
      simpa only [Int.add_mul_emod_self_left] using this.symm
  refine ⟨l₀, k₀.toNat, ?_⟩
  rw [hsum, hl₀eq, WithTop.coe_inj] at hxb
  rw [← hxb, Int.toNat_of_nonneg hk₀]

/-- For a basis `u` of a lattice `M` whose leading indices `a i` are pairwise distinct modulo
`h`, the residue basis of `A(M)` is the set of the `a i` ([Vie06, §2]). -/
theorem residueBasis_leadingIndices_span {ϖ : K} (hϖ : v ϖ = 1)
    {u : Fin h → Fin h → K} {a : Fin h → ℤ} (ha : ∀ i, leadingIndex v (u i) = a i)
    (hinj : Function.Injective fun i => a i % (h : ℤ)) :
    residueBasis h (leadingIndices v
      (Submodule.span (AddValuation.toValuation v).integer (Set.range u) : Set (Fin h → K))) =
      Set.range a := by
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · simp [Set.range_eq_empty]
  have hh' : (0 : ℤ) < h := by exact_mod_cast hh
  ext b
  rw [mem_residueBasis, mem_leadingIndices_span_iff hϖ ha hinj,
    mem_leadingIndices_span_iff hϖ ha hinj]
  constructor
  · rintro ⟨⟨i, t, rfl⟩, hbh⟩
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · exact ⟨i, by simp⟩
    · refine absurd ⟨i, t - 1, ?_⟩ hbh
      push_cast [Nat.cast_sub ht]
      ring
  · rintro ⟨i, rfl⟩
    refine ⟨⟨i, 0, by simp⟩, fun ⟨l, t, ht⟩ => ?_⟩
    have hai : a i = a l + h * (t + 1) := by linarith
    have hli : l = i := hinj (by simp only [hai, Int.add_mul_emod_self_left])
    subst hli
    linarith [mul_pos hh' (by positivity : (0 : ℤ) < t + 1)]

/-- The standard lattice `O^h` has leading indices `[0, ∞)`. -/
theorem leadingIndices_span_single [NeZero h] {ϖ : K} (hϖ : v ϖ = 1) :
    leadingIndices v (Submodule.span (AddValuation.toValuation v).integer
      (Set.range fun i : Fin h => Pi.single i (1 : K)) : Set (Fin h → K)) = Set.Ici 0 := by
  have hh : (0 : ℤ) < h := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne h)
  have ha : ∀ i : Fin h, leadingIndex v (Pi.single i (1 : K)) = ((i : ℤ) : WithTop ℤ) := fun i => by
    rw [leadingIndex_single, v.map_one, ← WithTop.coe_zero, map_coe, mul_zero, zero_add]
  have hinj : Function.Injective fun i : Fin h => (i : ℤ) % h := fun i j hij => by
    have hi : ((i : ℕ) : ℤ) < h := by exact_mod_cast i.isLt
    have hj : ((j : ℕ) : ℤ) < h := by exact_mod_cast j.isLt
    simp only [Int.emod_eq_of_lt (Int.natCast_nonneg _) hi,
      Int.emod_eq_of_lt (Int.natCast_nonneg _) hj] at hij
    exact Fin.ext (by exact_mod_cast hij)
  ext b
  rw [mem_leadingIndices_span_iff hϖ ha hinj, Set.mem_Ici]
  constructor
  · rintro ⟨i, t, rfl⟩
    positivity
  · intro hb
    have h₁ := Int.emod_nonneg b hh.ne'
    have h₂ := Int.emod_lt_of_pos b hh
    refine ⟨⟨(b % h).toNat, by omega⟩, (b / h).toNat, ?_⟩
    rw [Int.toNat_of_nonneg h₁, Int.toNat_of_nonneg (Int.ediv_nonneg hb hh.le)]
    linarith [Int.emod_add_mul_ediv b h]

/-- **Viehmann's volume formula.** For a lattice `M = O u_0 + ⋯ + O u_{h-1}` with
`v(det u) = n`, the residue basis `B` of the leading indices `A(M)` has
`2 ∑ B = h (h - 1) + 2 h n` ([Vie06, §2]). -/
theorem two_mul_finsum_residueBasis_leadingIndices_span {ϖ : K} (hϖ : v ϖ = 1)
    {u : Fin h → Fin h → K} {n : ℤ} (hn : v (Matrix.of u).det = n) :
    2 * ∑ᶠ b ∈ residueBasis h (leadingIndices v
      (Submodule.span (AddValuation.toValuation v).integer (Set.range u) : Set (Fin h → K))), b =
      h * (h - 1) + 2 * h * n := by
  have hu : (Matrix.of u).det ≠ 0 := by
    rw [← v.ne_top_iff, hn]
    exact WithTop.coe_ne_top
  obtain ⟨w, hspan, hdet, a, ha, hinj⟩ := exists_injective_leadingIndex_span_eq (v := v) hu
  obtain ⟨n', hn', hsum⟩ := exists_map_det_eq_of_injective ha hinj
  rw [hdet, hn, WithTop.coe_inj] at hn'
  subst hn'
  have hainj : Function.Injective a := fun i k hik => hinj (by simp only [hik])
  -- `2 (0 + 1 + ⋯ + (h - 1)) = h (h - 1)`
  have hval : ((∑ j ∈ range h, j : ℕ) : ℤ) * 2 = ((h * (h - 1) : ℕ) : ℤ) := by
    exact_mod_cast Finset.sum_range_id_mul_two h
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · simp
  rw [Nat.cast_mul, Nat.cast_sub hh, Nat.cast_sum] at hval
  rw [← hspan, residueBasis_leadingIndices_span hϖ ha hinj, finsum_mem_range hainj,
    finsum_eq_sum_of_fintype, ← hsum, Fin.sum_univ_eq_sum_range (fun j => (j : ℤ)) h]
  push_cast at hval
  linear_combination hval

/-- **Normalization and the determinant.** For a lattice `M = O u_0 + ⋯ + O u_{h-1}` stable
under the superbasic Frobenius `b σ`, Viehmann's semi-module `A(M)` is normalized exactly when
`v(det u) = 0`, that is, when `M` lies in the determinant-zero component ([Vie06, §2]). -/
theorem isNormalizedSemiModule_leadingIndices_span_iff [NeZero h] {m : ℕ} {σ : K →+* K}
    {ϖ : K} (hσ : ∀ c, v (σ c) = v c) (hϖ : v ϖ = 1) {u : Fin h → Fin h → K}
    (hu : (Matrix.of u).det ≠ 0)
    (hΦ : ∀ x ∈ Submodule.span (AddValuation.toValuation v).integer (Set.range u),
      superbasicFrobenius m σ ϖ x ∈
        Submodule.span (AddValuation.toValuation v).integer (Set.range u)) :
    IsNormalizedSemiModule m h (leadingIndices v
      (Submodule.span (AddValuation.toValuation v).integer (Set.range u) : Set (Fin h → K))) ↔
      v (Matrix.of u).det = 0 := by
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp (v.ne_top_iff.mpr hu)
  have h2 := two_mul_finsum_residueBasis_leadingIndices_span hϖ hn.symm
  have hh : (0 : ℤ) < h := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne h)
  have hu0 : u ≠ 0 := fun h0 => hu (Matrix.det_eq_zero_of_row_eq_zero
    ⟨0, Nat.pos_of_ne_zero (NeZero.ne h)⟩ fun j => by simp [h0])
  rw [← hn, WithTop.coe_eq_zero]
  constructor
  · intro H
    have := H.two_mul_finsum_residueBasis
    rw [h2] at this
    have : (2 * h : ℤ) * n = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left (by positivity)
  · rintro rfl
    exact ⟨isSemiModule_leadingIndices_span hσ hϖ hu0 hΦ, by
      rw [h2]
      ring⟩

end

/-! ### Vectors of large leading index -/

section

variable [Ring K] {v : AddValuation K (WithTop ℤ)}

/-- The `O`-submodule of the vectors of `K^h` of leading index at least `c`. -/
def leadingIndexSubmodule (v : AddValuation K (WithTop ℤ)) (h : ℕ) (c : ℤ) :
    Submodule (AddValuation.toValuation v).integer (Fin h → K) where
  carrier := {x | (c : WithTop ℤ) ≤ leadingIndex v x}
  add_mem' hx hy := (le_min hx hy).trans (min_le_leadingIndex_add _ _)
  zero_mem' := by simp
  smul_mem' r x hx := by
    rw [Subring.smul_def]
    exact hx.trans (leadingIndex_le_leadingIndex_smul
      ((AddValuation.mem_integer_toValuation_iff v).mp r.property) x)

@[simp]
theorem mem_leadingIndexSubmodule {c : ℤ} {x : Fin h → K} :
    x ∈ leadingIndexSubmodule v h c ↔ (c : WithTop ℤ) ≤ leadingIndex v x :=
  Iff.rfl

/-- The submodules of vectors of leading index at least `c` decrease with `c`. -/
theorem leadingIndexSubmodule_antitone : Antitone (leadingIndexSubmodule v h) :=
  fun _ _ hcd _ hx => mem_leadingIndexSubmodule.mpr
    ((WithTop.coe_le_coe.mpr hcd).trans (mem_leadingIndexSubmodule.mp hx))

/-- Intersecting a set with the vectors of leading index at least `c` keeps exactly the leading
indices `≥ c`. -/
@[simp]
theorem leadingIndices_inter_leadingIndexSubmodule (M : Set (Fin h → K)) (c : ℤ) :
    leadingIndices v (M ∩ leadingIndexSubmodule v h c) = leadingIndices v M ∩ Set.Ici c := by
  ext a
  simp only [mem_leadingIndices, Set.mem_inter_iff, SetLike.mem_coe, mem_leadingIndexSubmodule,
    Set.mem_Ici]
  constructor
  · rintro ⟨x, ⟨hx, hc⟩, ha⟩
    exact ⟨⟨x, hx, ha⟩, by simpa [ha] using hc⟩
  · rintro ⟨⟨x, hx, ha⟩, hc⟩
    exact ⟨x, ⟨hx, by simpa [ha] using hc⟩, ha⟩

/-- Multiplication by an element of valuation at least `k` carries vectors of leading index at least
`a` to vectors of leading index at least `a + k h`. -/
theorem smul_mem_leadingIndexSubmodule {c : K} {k : ℤ} (hc : k ≤ v c) {a b : ℤ}
    (hb : b ≤ a + h * k) {z : Fin h → K} (hz : z ∈ leadingIndexSubmodule v h a) :
    c • z ∈ leadingIndexSubmodule v h b := by
  rw [mem_leadingIndexSubmodule] at hz ⊢
  induction hl : v c using WithTop.recTopCoe with
  | top => exact le_leadingIndex_iff.mpr fun j => by simp [v.map_mul, hl]
  | coe l =>
    rw [hl, WithTop.coe_le_coe] at hc
    have hb' : b ≤ a + h * l := hb.trans (by gcongr)
    rw [leadingIndex_smul hl]
    refine (WithTop.coe_le_coe.mpr hb').trans ?_
    rw [WithTop.coe_add]
    exact add_le_add_left hz _

/-- Multiplication by an element of positive valuation raises the leading index by at least one. -/
theorem smul_mem_leadingIndexSubmodule_add_one {c : K} (hc : 0 < v c) {a : ℤ} {z : Fin h → K}
    (hz : z ∈ leadingIndexSubmodule v h a) : c • z ∈ leadingIndexSubmodule v h (a + 1) := by
  rcases h.eq_zero_or_pos with rfl | hh
  · rw [Subsingleton.elim (c • z) 0]
    exact zero_mem _
  · refine smul_mem_leadingIndexSubmodule (k := Order.succ 0) ?_ ?_ hz
    · rw [← WithTop.succ_coe, WithTop.coe_zero]
      exact Order.succ_le_of_lt hc
    · rw [Order.succ_eq_add_one]
      omega

/-- A vector of a set `S` of leading index at least `a` has leading index at least `a + 1` if `a` is
not a leading index of `S`. -/
theorem mem_leadingIndexSubmodule_add_one_of_notMem {S : Set (Fin h → K)} {a : ℤ}
    (ha : a ∉ leadingIndices v S) {x : Fin h → K} (hxS : x ∈ S)
    (hx : x ∈ leadingIndexSubmodule v h a) : x ∈ leadingIndexSubmodule v h (a + 1) := by
  rw [mem_leadingIndexSubmodule] at hx ⊢
  have hlt := hx.lt_of_ne fun hxa => ha (mem_leadingIndices.mpr ⟨x, hxS, hxa.symm⟩)
  rw [← Order.succ_eq_add_one, ← WithTop.succ_coe]
  exact Order.succ_le_of_lt hlt

/-- If the leading index of `x` is at least `h T`, then every coordinate of `x` has valuation at
least `T`. -/
private theorem le_valuation_of_mul_le_leadingIndex {x : Fin h → K} {T : ℤ}
    (hx : ((h * T : ℤ) : WithTop ℤ) ≤ leadingIndex v x) (j : Fin h) :
    (T : WithTop ℤ) ≤ v (x j) := by
  have hj := hx.trans (leadingIndex_le x j)
  induction hv : v (x j) using WithTop.recTopCoe with
  | top => exact le_top
  | coe n =>
    rw [hv, WithTop.map_coe, WithTop.coe_le_coe] at hj
    have hjh : ((j : ℕ) : ℤ) < h := by exact_mod_cast j.isLt
    have : (h : ℤ) * T < h * (n + 1) := by linarith
    exact WithTop.coe_le_coe.mpr (Int.lt_add_one_iff.mp (lt_of_mul_lt_mul_left this (by omega)))

/-- The standard lattice `O^h` consists of the vectors of nonnegative leading index. -/
theorem mem_span_single_iff {x : Fin h → K} :
    x ∈ Submodule.span (AddValuation.toValuation v).integer
        (Set.range fun i : Fin h => Pi.single i (1 : K)) ↔
      0 ≤ leadingIndex v x := by
  have hb : (fun i : Fin h => Pi.single i (1 : K)) = Pi.basisFun K (Fin h) :=
    funext fun i => (Pi.basisFun_apply K (Fin h) i).symm
  rw [hb, Module.Basis.mem_span_integer_iff]
  simp only [Pi.basisFun_repr]
  refine ⟨fun hx => le_leadingIndex_iff.mpr fun j => ?_, fun hx i =>
    le_valuation_of_mul_le_leadingIndex (T := 0) (by simpa using hx) i⟩
  have hj := hx j
  induction hv : v (x j) using WithTop.recTopCoe with
  | top => exact le_top
  | coe n =>
    rw [hv, WithTop.coe_nonneg] at hj
    rw [WithTop.map_coe, WithTop.coe_nonneg]
    positivity

/-- Linear functionals on `K^h` are continuous for the leading index: `f z` has valuation at least
`k` for every `z` of large enough leading index. -/
private theorem eventually_forall_le_valuation_apply (f : (Fin h → K) →ₗ[K] K) (k : ℤ) :
    ∀ᶠ c : ℤ in Filter.atTop, ∀ z : Fin h → K, (c : WithTop ℤ) ≤ leadingIndex v z →
      (k : WithTop ℤ) ≤ v (f z) := by
  -- It suffices to bound the terms `z j * t` of `f z`, where `t` is the value of `f` at `e_j`.
  have hterm (j : Fin h) (t : K) : ∀ᶠ c : ℤ in Filter.atTop, ∀ z : Fin h → K,
      (c : WithTop ℤ) ≤ leadingIndex v z → (k : WithTop ℤ) ≤ v (z j * t) := by
    rcases eq_or_ne (v t) ⊤ with h0 | h0
    · simp [h0]
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp h0
    refine (Filter.eventually_ge_atTop (h * (k - n))).mono fun c hc z hz => ?_
    have := le_valuation_of_mul_le_leadingIndex ((WithTop.coe_le_coe.mpr hc).trans hz) j
    rw [v.map_mul, ← hn]
    calc (k : WithTop ℤ) = ((k - n : ℤ) : WithTop ℤ) + n := by norm_cast; omega
      _ ≤ v (z j) + n := by gcongr
  refine (Filter.eventually_all.mpr fun j => hterm j (f fun i => if j = i then 1 else 0)).mono
    fun c hc z hz => ?_
  rw [f.pi_apply_eq_sum_univ z]
  exact v.map_le_sum fun j _ => hc j z hz

/-- The `O`-span of a basis of `K^h` contains every vector of large enough leading index. -/
theorem exists_forall_le_leadingIndex_mem_span {ι : Type*}
    (e : Module.Basis ι K (Fin h → K)) :
    ∃ N : ℤ, ∀ y : Fin h → K, (N : WithTop ℤ) ≤ leadingIndex v y →
      y ∈ Submodule.span (AddValuation.toValuation v).integer (Set.range e) := by
  have : Nontrivial K := ⟨0, 1, fun h01 => by simpa using congrArg v h01⟩
  have := Module.Finite.finite_basis e
  -- The coordinate functions of `e` are continuous for the leading index.
  obtain ⟨N, hN⟩ := (Filter.eventually_all.mpr fun i =>
    eventually_forall_le_valuation_apply (v := v) (e.coord i) 0).exists
  exact ⟨N, fun y hy => e.mem_span_integer_iff.mpr fun i => by simpa using hN i y hy⟩

end

section

variable [DivisionRing K] {v : AddValuation K (WithTop ℤ)}

/-- Every integer is the leading index of a vector of `K^h`, for `0 < h` and `v(ϖ) = 1`. -/
theorem leadingIndices_univ [NeZero h] {ϖ : K} (hϖ : v ϖ = 1) :
    leadingIndices v (Set.univ : Set (Fin h → K)) = Set.univ := by
  refine Set.eq_univ_of_forall fun a ↦ mem_leadingIndices.mpr ?_
  have hh : (0 : ℤ) < h := by exact_mod_cast NeZero.pos h
  have hr := Int.emod_nonneg a hh.ne'
  have hlt := Int.emod_lt_of_pos a hh
  refine ⟨Pi.single ⟨(a % h).toNat, by omega⟩ (ϖ ^ (a / h)), Set.mem_univ _, ?_⟩
  rw [leadingIndex_single, AddValuation.map_zpow_of_map_eq_one hϖ, WithTop.map_coe, WithTop.coe_inj,
    Int.toNat_of_nonneg hr, Int.mul_ediv_add_emod]

/-- An `O`-submodule `M` of `K^h` is closed for the leading index: it contains every `x` for which
some `x - y` with `y ∈ M` has arbitrarily large leading index. Neither completeness of `K` nor
finite generation of `M` is needed. -/
theorem mem_of_forall_exists_le_leadingIndex_sub
    {M : Submodule (AddValuation.toValuation v).integer (Fin h → K)} {x : Fin h → K}
    (hx : ∀ c : ℤ, ∃ y ∈ M, (c : WithTop ℤ) ≤ leadingIndex v (x - y)) : x ∈ M := by
  -- First, `x` lies in the `K`-span `V` of `M`: a functional vanishing on `V` vanishes at `x`.
  set V := Submodule.span K (M : Set (Fin h → K))
  have hxV : x ∈ V := by
    by_contra hxV
    obtain ⟨f, hfx, hfV⟩ := Submodule.exists_le_ker_of_notMem hxV
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp (v.ne_top_iff.mpr hfx)
    obtain ⟨c, hc⟩ := (eventually_forall_le_valuation_apply (v := v) f (n + 1)).exists
    obtain ⟨y, hy, hcy⟩ := hx c
    have := hc _ hcy
    rw [map_sub, LinearMap.mem_ker.mp (hfV (Submodule.subset_span hy)), sub_zero, ← hn,
      WithTop.coe_le_coe] at this
    omega
  -- Second, `M` contains a basis `w` of `V`, and so all `z ∈ V` of large leading index.
  obtain ⟨w, hwM, hwV, hw⟩ := Submodule.exists_fun_fin_finrank_span_eq K (M : Set (Fin h → K))
  obtain ⟨g, hg⟩ := (Fintype.linearCombination K w).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hw.fintypeLinearCombination_injective)
  obtain ⟨c, hc⟩ := (Filter.eventually_all.mpr fun i =>
    eventually_forall_le_valuation_apply (v := v) (LinearMap.proj i ∘ₗ g) 0).exists
  obtain ⟨y, hy, hcy⟩ := hx c
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp
    (hwV.symm ▸ V.sub_mem hxV (Submodule.subset_span hy) : x - y ∈ Submodule.span K (Set.range w))
  have hga : g (x - y) = a := by
    rw [← ha, ← Fintype.linearCombination_apply]
    simpa only [LinearMap.comp_apply, LinearMap.id_apply] using LinearMap.congr_fun hg a
  rw [← sub_add_cancel x y, ← ha]
  refine M.add_mem (M.sum_mem fun i _ => AddValuation.smul_mem_of_nonneg ?_ (hwM i)) hy
  simpa [hga] using hc i _ hcy

/-- If `a` is a leading index of an `O`-submodule `M`, then every vector of leading index at least
`a` agrees with a vector of `M` up to leading index at least `a + 1`. -/
theorem exists_mem_sub_mem_leadingIndexSubmodule_add_one
    {M : Submodule (AddValuation.toValuation v).integer (Fin h → K)} {a : ℤ}
    (ha : a ∈ leadingIndices v (M : Set (Fin h → K))) {x : Fin h → K}
    (hx : x ∈ leadingIndexSubmodule v h a) :
    ∃ y ∈ M, x - y ∈ leadingIndexSubmodule v h (a + 1) := by
  by_cases hax : a ∈ leadingIndices v {x}
  · obtain ⟨_, rfl, hxa⟩ := mem_leadingIndices.mp hax
    obtain ⟨y, hyM, hy⟩ := mem_leadingIndices.mp ha
    obtain ⟨d, hd, hlt⟩ := exists_lt_leadingIndex_sub_smul hxa hy le_rfl rfl
    refine ⟨d • y, AddValuation.smul_mem_of_nonneg hd hyM,
      mem_leadingIndexSubmodule_add_one_of_notMem (S := {_ - d • y}) (fun h => ?_) rfl
        (mem_leadingIndexSubmodule.mpr hlt.le)⟩
    obtain ⟨_, rfl, h⟩ := mem_leadingIndices.mp h
    exact hlt.ne' h
  · exact ⟨0, M.zero_mem, by simpa using mem_leadingIndexSubmodule_add_one_of_notMem hax rfl hx⟩

/-- Let `M ≤ N` be `O`-submodules of `K^h`. If every leading index `c ≥ a` of `N` is a leading index
of `M`, then `M` contains every vector of `N` of leading index at least `a`. -/
theorem mem_of_forall_mem_leadingIndices
    {M N : Submodule (AddValuation.toValuation v).integer (Fin h → K)} (hMN : M ≤ N) {a : ℤ}
    (ha : ∀ c ∈ leadingIndices v (N : Set (Fin h → K)), a ≤ c →
      c ∈ leadingIndices v (M : Set (Fin h → K))) {x : Fin h → K} (hxN : x ∈ N)
    (hx : (a : WithTop ℤ) ≤ leadingIndex v x) : x ∈ M := by
  refine mem_of_forall_exists_le_leadingIndex_sub fun b => ?_
  -- Subtract multiples of elements of `M` from `x` to raise its leading index up to `b`.
  induction hk : (b - a).toNat generalizing a x with
  | zero => exact ⟨0, M.zero_mem, by
      rw [sub_zero]; exact (WithTop.coe_le_coe.mpr (by omega)).trans hx⟩
  | succ k ih =>
    have hstep : ∃ y ∈ M, x - y ∈ leadingIndexSubmodule v h (a + 1) := by
      by_cases hc : a ∈ leadingIndices v (N : Set (Fin h → K))
      · exact exists_mem_sub_mem_leadingIndexSubmodule_add_one (ha a hc le_rfl) hx
      · exact ⟨0, M.zero_mem, by
          simpa using mem_leadingIndexSubmodule_add_one_of_notMem hc hxN hx⟩
    obtain ⟨y, hyM, hy⟩ := hstep
    obtain ⟨z, hzM, hz⟩ := ih (fun c hc hac => ha c hc (by omega)) (N.sub_mem hxN (hMN hyM)) hy
      (by omega)
    exact ⟨y + z, M.add_mem hyM hzM, by rwa [← sub_sub]⟩

/-- Two `O`-submodules `M ≤ N` of `K^h` are equal if every leading index of `N` is a leading index
of `M`. -/
theorem eq_of_le_of_leadingIndices_subset
    {M N : Submodule (AddValuation.toValuation v).integer (Fin h → K)} (hMN : M ≤ N)
    (hNM : leadingIndices v (N : Set (Fin h → K)) ⊆ leadingIndices v (M : Set (Fin h → K))) :
    M = N := by
  refine le_antisymm hMN fun x hx => ?_
  induction ha : leadingIndex v x using WithTop.recTopCoe with
  | top => simp [leadingIndex_eq_top_iff.mp ha]
  | coe a => exact mem_of_forall_mem_leadingIndices hMN (fun c hc _ => hNM hc) hx ha.ge

/-- If the leading indices of an `O`-submodule `M` include the half-line `[a, ∞)`, then `M` contains
every vector of leading index at least `a`. -/
theorem mem_of_Ici_subset_leadingIndices
    {M : Submodule (AddValuation.toValuation v).integer (Fin h → K)} {a : ℤ}
    (ha : Set.Ici a ⊆ leadingIndices v (M : Set (Fin h → K))) {x : Fin h → K}
    (hx : (a : WithTop ℤ) ≤ leadingIndex v x) : x ∈ M :=
  mem_of_forall_mem_leadingIndices le_top (fun _ _ hc => ha hc) Submodule.mem_top hx

/-- An `O`-submodule of `K^h` which contains all vectors of leading index at least some `a` spans
`K^h` over `K`. -/
theorem span_eq_top_of_leadingIndexSubmodule_le {ϖ : K} (hϖ : v ϖ = 1)
    {M : Submodule (AddValuation.toValuation v).integer (Fin h → K)} {a : ℤ}
    (ha : leadingIndexSubmodule v h a ≤ M) :
    Submodule.span K (M : Set (Fin h → K)) = ⊤ := by
  refine Submodule.eq_top_iff'.mpr fun z => ?_
  -- Some multiple `ϖ ^ k z` has leading index at least `a`.
  obtain ⟨k, hk⟩ : ∃ k : ℕ, ϖ ^ k • z ∈ leadingIndexSubmodule v h a := by
    rcases eq_or_ne z 0 with rfl | hz
    · exact ⟨0, by simp⟩
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp (leadingIndex_ne_top_iff (v := v).mpr hz)
    obtain ⟨j, -⟩ := Function.ne_iff.mp hz
    refine ⟨(a - n).toNat, ?_⟩
    rw [mem_leadingIndexSubmodule, leadingIndex_smul (AddValuation.map_pow_of_map_eq_one hϖ _),
      ← hn, ← WithTop.coe_add, WithTop.coe_le_coe]
    have hh : (1 : ℤ) ≤ h := by exact_mod_cast j.pos
    nlinarith [Int.self_le_toNat (a - n), Int.natCast_nonneg (a - n).toNat]
  exact (Submodule.smul_mem_iff _ (pow_ne_zero k (AddValuation.ne_zero_of_map_eq_one hϖ))).mp
    (Submodule.subset_span (ha hk))

end

section

variable [Field K] {v : AddValuation K (WithTop ℤ)}

/-- The superbasic Frobenius `b σ` maps the standard lattice `O^h` into itself. -/
theorem superbasicFrobenius_mem_span_single [NeZero h] {m : ℕ} {σ : K →+* K} {ϖ : K}
    (hσ : ∀ c, v (σ c) = v c) (hϖ : v ϖ = 1) {x : Fin h → K}
    (hx : x ∈ Submodule.span (AddValuation.toValuation v).integer
      (Set.range fun i : Fin h => Pi.single i (1 : K))) :
    superbasicFrobenius m σ ϖ x ∈ Submodule.span (AddValuation.toValuation v).integer
      (Set.range fun i : Fin h => Pi.single i (1 : K)) := by
  rw [mem_span_single_iff] at hx ⊢
  rw [leadingIndex_superbasicFrobenius hσ hϖ]
  exact le_add_of_le_of_nonneg hx (by exact_mod_cast Nat.zero_le m)

end

end TauCeti.ADLV

namespace Submodule

open TauCeti TauCeti.ADLV
open scoped Pointwise

variable {K R : Type*} [CommRing K] [CommSemiring R] [Algebra R K] {h : ℕ} [NeZero h]
  {v : AddValuation K (WithTop ℤ)} {σ : K →+* K} {M : Submodule R (Fin h → K)}
  {ϖ : R} {n m : ℕ} {a : ℤ}

/-- Viehmann's function `φ_M` ([Vie06, §4]). At leading index `a`, take the supremum of those
`n ≥ 0` for which some `x` of that index in `M` has `bσ(x) ∈ ϖ^n M`. An empty or unbounded set
of such `n` gives `⊥`. If `M` is Frobenius-stable and `A(M)` is bounded below, this supremum is
attained on `A(M)`; see `coe_le_superbasicPhi_iff`. -/
noncomputable def superbasicPhi (M : Submodule R (Fin h → K)) (v : AddValuation K (WithTop ℤ))
    (σ : K →+* K) (ϖ : R) (m : ℕ) (a : ℤ) : WithBot ℕ :=
  sSup ((↑) '' {n : ℕ | ∃ x ∈ M, leadingIndex v x = a ∧
    superbasicFrobenius m σ (algebraMap R K ϖ) x ∈ ϖ ^ n • M})

theorem superbasicPhi_def : M.superbasicPhi v σ ϖ m a =
    sSup ((↑) '' {n : ℕ | ∃ x ∈ M, leadingIndex v x = a ∧
      superbasicFrobenius m σ (algebraMap R K ϖ) x ∈ ϖ ^ n • M}) := (rfl)

/-- Outside the leading indices of `M`, Viehmann's function `φ_M` is `⊥`. -/
theorem superbasicPhi_eq_bot_of_notMem (ha : a ∉ leadingIndices v (M : Set (Fin h → K))) :
    M.superbasicPhi v σ ϖ m a = ⊥ := by
  rw [superbasicPhi_def, eq_bot_iff]
  apply csSup_le'
  rintro _ ⟨_, ⟨x, hx, hi, _⟩, rfl⟩
  exact (ha (mem_leadingIndices.mpr ⟨x, hx, hi⟩)).elim

variable (hϖ : v (algebraMap R K ϖ) = 1) (hσ : ∀ c, v (σ c) = v c)
  (hbdd : BddBelow (leadingIndices v (M : Set (Fin h → K))))

include hϖ hσ hbdd

private theorem le_semiModuleJump_of_superbasicFrobenius_mem {x : Fin h → K}
    (hx : leadingIndex v x = a)
    (hdiv : superbasicFrobenius m σ (algebraMap R K ϖ) x ∈ ϖ ^ n • M) :
    n ≤ semiModuleJump m h (leadingIndices v (M : Set (Fin h → K))) a := by
  obtain ⟨y, hy, he⟩ := (mem_smul_pointwise_iff_exists ..).mp hdiv
  have hval : v (algebraMap R K (ϖ ^ n)) = ((n : ℤ) : WithTop ℤ) := by
    simp [v.map_pow, hϖ]
  -- Compare the indices of `ϖ^n y` and `bσ(x)` to recover the index of the quotient `y`.
  have hind := congrArg (leadingIndex v) he
  rw [← IsScalarTower.algebraMap_smul K (ϖ ^ n) y, leadingIndex_smul hval,
    leadingIndex_superbasicFrobenius hσ hϖ, hx] at hind
  have hmem : a + m - n * h ∈ leadingIndices v (M : Set (Fin h → K)) := by
    refine mem_leadingIndices.mpr ⟨y, hy, (WithTop.add_right_inj
      (WithTop.coe_ne_top (a := (h : ℤ) * n))).mp ?_⟩
    rw [hind]
    norm_cast
    simp [mul_comm]
  exact (isGreatest_semiModuleJump (NeZero.pos h) hbdd ⟨n, hmem⟩).2 hmem

/-- Frobenius divisibility cannot exceed the jump of the leading-index set. -/
theorem superbasicPhi_le_semiModuleJump (a : ℤ) (m : ℕ) :
    M.superbasicPhi v σ ϖ m a ≤
      (semiModuleJump m h (leadingIndices v (M : Set (Fin h → K))) a : WithBot ℕ) := by
  rw [superbasicPhi_def]
  apply csSup_le'
  rintro _ ⟨n, ⟨x, _, hx, hd⟩, rfl⟩
  exact WithBot.coe_le_coe.mpr (le_semiModuleJump_of_superbasicFrobenius_mem hϖ hσ hbdd hx hd)

/-- If `A(M)` is bounded below, the divisibilities attained at `a` form the entire initial
segment up to `φ_M(a)`. A finite value is a maximum even without a stability assumption. -/
theorem coe_le_superbasicPhi_iff : (n : WithBot ℕ) ≤ M.superbasicPhi v σ ϖ m a ↔
    ∃ x ∈ M, leadingIndex v x = a ∧
      superbasicFrobenius m σ (algebraMap R K ϖ) x ∈ ϖ ^ n • M := by
  rw [superbasicPhi_def]
  set S := {k : ℕ | ∃ x ∈ M, leadingIndex v x = a ∧
    superbasicFrobenius m σ (algebraMap R K ϖ) x ∈ ϖ ^ k • M} with hS
  have hs : S.Finite := by
    rw [hS]
    apply (Set.finite_Iic (semiModuleJump m h (leadingIndices v (M : Set (Fin h → K))) a)).subset
    rintro k ⟨x, _, hx, hd⟩
    exact le_semiModuleJump_of_superbasicFrobenius_mem hϖ hσ hbdd hx hd
  have hf := hs.image ((↑) : ℕ → WithBot ℕ)
  constructor
  · intro hn
    obtain hne | he := S.eq_empty_or_nonempty.symm
    · obtain ⟨k, hmem, hk⟩ := (hne.image _).csSup_mem hf
      rw [hS, Set.mem_ofPred] at hmem
      obtain ⟨x, hx, hi, hd⟩ := hmem
      rw [← hk] at hn
      exact ⟨x, hx, hi, M.pow_smul_antitone (WithBot.coe_le_coe.mp hn) hd⟩
    · simp [he] at hn
  · intro hn
    apply le_csSup hf.bddAbove
    exact Set.mem_image_of_mem _ (by simpa only [hS, Set.mem_ofPred] using hn)

/-- If `M` is Frobenius-stable and `A(M)` is bounded below, `φ_M` is finite exactly at
its leading indices. -/
@[simp] theorem superbasicPhi_eq_bot_iff
    (hF : ∀ x ∈ M, superbasicFrobenius m σ (algebraMap R K ϖ) x ∈ M) :
    M.superbasicPhi v σ ϖ m a = ⊥ ↔ a ∉ leadingIndices v (M : Set (Fin h → K)) := by
  refine ⟨?_, superbasicPhi_eq_bot_of_notMem⟩
  intro he ha
  obtain ⟨x, hx, hi⟩ := mem_leadingIndices.mp ha
  have hn := (coe_le_superbasicPhi_iff (n := 0) hϖ hσ hbdd).mpr
    ⟨x, hx, hi, by simpa using hF x hx⟩
  simp [he] at hn

/-- If `A(M)` is bounded below, the inequality `n ≤ φ_M(a)` says that `a + m` is a leading index of
`bσ(M) ∩ ϖ^n M`, where `bσ = TauCeti.ADLV.superbasicFrobenius m σ ϖ`. -/
theorem coe_le_superbasicPhi_iff_add_mem_leadingIndices :
    (n : WithBot ℕ) ≤ M.superbasicPhi v σ ϖ m a ↔ a + m ∈ leadingIndices v
      (superbasicFrobenius m σ (algebraMap R K ϖ) '' M ∩ (↑(ϖ ^ n • M) : Set (Fin h → K))) := by
  rw [coe_le_superbasicPhi_iff hϖ hσ hbdd, mem_leadingIndices]
  have hadd (x : Fin h → K) := leadingIndex_superbasicFrobenius_eq_add_iff (m := m) (x := x)
    (a := a) hσ hϖ
  constructor
  · rintro ⟨x, hx, ha, hn⟩
    exact ⟨_, ⟨⟨x, hx, rfl⟩, hn⟩, (hadd x).mpr ha⟩
  · rintro ⟨_, ⟨⟨x, hx, rfl⟩, hn⟩, ha⟩
    exact ⟨x, hx, (hadd x).mp ha, hn⟩

/-- If `σ` fixes the uniformizer, then `φ_M(a) + 1 ≤ φ_M(a + h)`: Frobenius divisibility
grows by at least one under translation by `h`. -/
theorem superbasicPhi_add_one_le (hfix : σ (algebraMap R K ϖ) = algebraMap R K ϖ)
    (a : ℤ) (m : ℕ) :
    M.superbasicPhi v σ ϖ m a + 1 ≤ M.superbasicPhi v σ ϖ m (a + h) := by
  cases he : M.superbasicPhi v σ ϖ m a with
  | bot => simp
  | coe k =>
    obtain ⟨x, hx, hi, hd⟩ := (coe_le_superbasicPhi_iff hϖ hσ hbdd).mp he.ge
    apply (coe_le_superbasicPhi_iff (n := k + 1) hϖ hσ hbdd).mpr
    refine ⟨ϖ • x, M.smul_mem ϖ hx, ?_, ?_⟩
    · rw [← IsScalarTower.algebraMap_smul K ϖ x, leadingIndex_smul (k := 1) (by simpa using hϖ)]
      simp [hi]
    · have hsmul : superbasicFrobenius m σ (algebraMap R K ϖ) (ϖ • x) =
          ϖ • superbasicFrobenius m σ (algebraMap R K ϖ) x := by
        rw [← IsScalarTower.algebraMap_smul K ϖ x, map_smulₛₗ, hfix, IsScalarTower.algebraMap_smul]
      rw [hsmul, pow_succ', mul_smul]
      exact smul_mem_pointwise_smul _ _ _ hd

end Submodule
