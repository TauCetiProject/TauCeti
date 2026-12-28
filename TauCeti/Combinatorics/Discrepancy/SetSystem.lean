/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Design.Basic
public import TauCeti.Combinatorics.Discrepancy.Basic
import TauCeti.Algebra.BigOperators.Ring.Int

/-!
# The discrepancy of a family of sets

A colouring of a type `V` is a map `x : V → ℤˣ`, read as a choice of sign `±1` at every point;
zero is not a colour. For a family `S : ι → Finset V` of finite sets, indexed so that a set may
occur several times, the imbalance of a colouring `x` on the set `S i` is `|∑ v ∈ S i, x v|`, and
the discrepancy of the family is the least, over all colourings, of the largest imbalance of a set
of the family. It measures how evenly a two-colouring of the points can split every set of the
family at once. This description holds when `ι` is finite, or more generally when every colouring
has bounded imbalances; otherwise the real supremum takes its junk value `0`, so the definition is
meaningful only for such families.

When `V` is finite there are finitely many colourings, so the infimum is attained, and the
discrepancy is at most `c ≥ 0` exactly when some colouring has imbalance at most `c` on every set.
With no sets the largest imbalance is `0`, so the empty family has discrepancy `0`.

For finite `V`, the discrepancy of the family is the discrepancy `Matrix.discrepancy` of its `0/1`
incidence matrix, the matrix with rows indexed by `ι`, columns by `V`, and entry `1` at `(i, v)`
exactly when `v ∈ S i`.

## Main definitions

* `TauCeti.setSystemDisc S`: the discrepancy of a family of finite sets `S : ι → Finset V`.
* `TauCeti.incidenceMatrix S`: the `0/1` matrix with one row per set and one column per point.

## Main results

* `TauCeti.setSystemDisc_nonneg`, `TauCeti.setSystemDisc_le`: the discrepancy is nonnegative and
  at most the largest imbalance of any colouring.
* `TauCeti.exists_eq_setSystemDisc`: some colouring attains the discrepancy.
* `TauCeti.setSystemDisc_le_iff`, `TauCeti.le_setSystemDisc_iff`: upper and lower bounds in terms
  of colourings and imbalances.
* `TauCeti.setSystemDisc_of_isEmpty`: the empty family has discrepancy `0`.
* `TauCeti.setSystemDisc_const`: a single set has as discrepancy the parity of its size.
* `TauCeti.setSystemDisc_subtype`: restricting a family to a finite set `J` of points, as a family
  of sets of points of `J`, gives the discrepancy of the family of the intersections `S i ∩ J`.
* `TauCeti.incidenceMatrix_def`: the incidence matrix is the design incidence matrix
  `TauCeti.Design.incMatrix` of the membership relation.
* `TauCeti.setSystemDisc_eq_discrepancy`: the discrepancy of a family is that of its incidence
  matrix.

## References

* N. Bansal and A. Nikolov, *Discrepancy Theory: An Algorithmic and Geometric Perspective*,
  arXiv:2608.00140v1 (2026), §1.1.
-/

public section

namespace TauCeti

open Finset

variable {ι V : Type*}

/-- The discrepancy of a family `S : ι → Finset V` of finite sets: the least, over colourings
`x : V → ℤˣ`, of the largest imbalance `|∑ v ∈ S i, x v|` of a set of the family. With no sets the
largest imbalance is `0`. This description holds for finite `ι`, or when every colouring has
bounded imbalances; for a colouring with unbounded imbalances the real supremum `⨆ i` takes its
junk value `0`, so the definition is meaningful only for such families. -/
noncomputable def setSystemDisc (S : ι → Finset V) : ℝ :=
  ⨅ x : V → ℤˣ, ⨆ i, |∑ v ∈ S i, ((x v : ℤ) : ℝ)|

/-- Unfolding the discrepancy of a family of sets: the infimum over colourings of the largest
imbalance of a set of the family. -/
theorem setSystemDisc_def (S : ι → Finset V) :
    setSystemDisc S = ⨅ x : V → ℤˣ, ⨆ i, |∑ v ∈ S i, ((x v : ℤ) : ℝ)| := (rfl)

/-- The largest imbalance of a colouring is nonnegative. -/
private theorem iSup_abs_sum_nonneg (S : ι → Finset V) (x : V → ℤˣ) :
    0 ≤ ⨆ i, |∑ v ∈ S i, ((x v : ℤ) : ℝ)| :=
  Real.iSup_nonneg fun _ ↦ abs_nonneg _

/-- The discrepancy of a family of sets is nonnegative. -/
theorem setSystemDisc_nonneg (S : ι → Finset V) : 0 ≤ setSystemDisc S :=
  Real.iInf_nonneg fun x ↦ iSup_abs_sum_nonneg S x

/-- The discrepancy of a family of sets is at most the largest imbalance of any colouring. -/
theorem setSystemDisc_le (S : ι → Finset V) (x : V → ℤˣ) :
    setSystemDisc S ≤ ⨆ i, |∑ v ∈ S i, ((x v : ℤ) : ℝ)| :=
  ciInf_le ⟨0, Set.forall_mem_range.2 (iSup_abs_sum_nonneg S)⟩ x

/-- The empty family of sets has discrepancy `0`. -/
@[simp]
theorem setSystemDisc_of_isEmpty [IsEmpty ι] (S : ι → Finset V) : setSystemDisc S = 0 :=
  le_antisymm ((setSystemDisc_le S fun _ ↦ 1).trans_eq (Real.iSup_of_isEmpty _))
    (setSystemDisc_nonneg S)

/-- For a finite family with at least one set, the discrepancy is at least `c` exactly when every
colouring has imbalance at least `c` on some set of the family. -/
theorem le_setSystemDisc_iff [Finite ι] [Nonempty ι] (S : ι → Finset V) {c : ℝ} :
    c ≤ setSystemDisc S ↔ ∀ x : V → ℤˣ, ∃ i, c ≤ |∑ v ∈ S i, ((x v : ℤ) : ℝ)| := by
  constructor
  · intro h x
    obtain ⟨i, hi⟩ := Finite.ciSup_mem fun i ↦ |∑ v ∈ S i, ((x v : ℤ) : ℝ)|
    exact ⟨i, (h.trans (setSystemDisc_le S x)).trans_eq hi.symm⟩
  · intro h
    refine le_ciInf fun x ↦ ?_
    obtain ⟨i, hi⟩ := h x
    exact hi.trans (Finite.le_ciSup (fun i ↦ |∑ v ∈ S i, ((x v : ℤ) : ℝ)|) i)

/-- A family consisting of one set, possibly repeated, has as discrepancy the parity of the size of
the set: `0` if the size is even and `1` if it is odd. -/
@[simp]
theorem setSystemDisc_const [Nonempty ι] (s : Finset V) :
    setSystemDisc (fun _ : ι ↦ s) = (#s % 2 : ℕ) := by
  -- Imbalances are natural numbers, so both bounds are statements about parity.
  have habs (x : V → ℤˣ) :
      |∑ v ∈ s, ((x v : ℤ) : ℝ)| = ((∑ v ∈ s, (x v : ℤ)).natAbs : ℝ) := by
    simp [Nat.cast_natAbs]
  apply le_antisymm
  · obtain ⟨x, hx⟩ := s.exists_sum_units_eq_card_mod_two
    refine (setSystemDisc_le _ x).trans_eq ?_
    simp only [ciSup_const, habs, hx, Int.natAbs_natCast]
  · refine le_ciInf fun x ↦ ?_
    have hx := sum_units_eq_card_sub_two_mul_card_filter s x
    simp only [ciSup_const, habs, Nat.cast_le]
    omega

/-- The restriction of a family of sets to a finite set `J` of points, regarded as a family of sets
of points of `J`, has the discrepancy of the family of the intersections `S i ∩ J`: the colours
outside `J` do not matter. -/
theorem setSystemDisc_subtype [DecidableEq V] (S : ι → Finset V) (J : Finset V) :
    setSystemDisc (fun i ↦ (S i).subtype (· ∈ J)) = setSystemDisc fun i ↦ S i ∩ J := by
  rw [setSystemDisc_def, setSystemDisc_def]
  refine ((Subtype.surjective_restrict (β := fun _ ↦ ℤˣ) (· ∈ J)).iInf_congr _ fun x ↦ ?_).symm
  refine iSup_congr fun i ↦ congrArg abs ?_
  rw [← filter_mem_eq_inter]
  exact sum_subtype_eq_sum_filter (p := (· ∈ J)) fun v ↦ ((x v : ℤ) : ℝ)

section Incidence

variable [DecidableEq V]

/-- The real incidence matrix of a family of finite sets, with sets as rows and points as
columns. -/
def incidenceMatrix (S : ι → Finset V) : Matrix ι V ℝ :=
  Design.incMatrix ℝ fun i v ↦ v ∈ S i

/-- The incidence matrix of a family of finite sets is the design incidence matrix
`Design.incMatrix` of its membership relation, so results on `Design.incMatrix` apply to it. -/
theorem incidenceMatrix_def (S : ι → Finset V) :
    incidenceMatrix S = Design.incMatrix ℝ (fun i v ↦ v ∈ S i) := (rfl)

/-- An entry of the incidence matrix records membership in the corresponding set. -/
@[simp]
theorem incidenceMatrix_apply (S : ι → Finset V) (i : ι) (v : V) :
    incidenceMatrix S i v = if v ∈ S i then 1 else 0 := by
  rw [incidenceMatrix_def, Design.incMatrix_apply]

variable [Fintype V]

/-- The discrepancy of a family of sets is the discrepancy of its `0/1` incidence matrix, whose
entry at `(i, v)` is `1` when `v ∈ S i` and `0` otherwise. -/
theorem setSystemDisc_eq_discrepancy (S : ι → Finset V) :
    setSystemDisc S = (incidenceMatrix S).discrepancy := by
  simp only [setSystemDisc_def, Matrix.discrepancy_def, incidenceMatrix_apply, ite_mul,
    one_mul, zero_mul, sum_ite_mem, univ_inter]

end Incidence

variable [Finite V]

/-- The discrepancy of a family of sets is attained: some colouring has largest imbalance equal
to it. -/
theorem exists_eq_setSystemDisc (S : ι → Finset V) :
    ∃ x : V → ℤˣ, ⨆ i, |∑ v ∈ S i, ((x v : ℤ) : ℝ)| = setSystemDisc S :=
  Finite.ciInf_mem _

/-- For `c ≥ 0`, the discrepancy of a finite family of sets is at most `c` exactly when some
colouring has imbalance at most `c` on every set of the family. -/
theorem setSystemDisc_le_iff [Finite ι] (S : ι → Finset V) {c : ℝ} (hc : 0 ≤ c) :
    setSystemDisc S ≤ c ↔ ∃ x : V → ℤˣ, ∀ i, |∑ v ∈ S i, ((x v : ℤ) : ℝ)| ≤ c := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := exists_eq_setSystemDisc S
    exact ⟨x, fun i ↦
      (Finite.le_ciSup (fun i ↦ |∑ v ∈ S i, ((x v : ℤ) : ℝ)|) i).trans (hx.trans_le h)⟩
  · rintro ⟨x, hx⟩
    exact (setSystemDisc_le S x).trans (Real.iSup_le hx hc)

end TauCeti
