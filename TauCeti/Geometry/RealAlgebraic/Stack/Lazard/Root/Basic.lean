/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.RealAlgebraic.Stack.Lazard.Basic
public import TauCeti.Geometry.RealAlgebraic.Stack.Root.Point

/-!
# The cells of a Lazard delineation by the roots of individual members

Let `D` be a Lazard delineation of a family `F k` of real polynomials in `n + 1` variables over
`S ⊆ ℝⁿ`. Its sections enumerate the real roots of the *Lazard fibres* `(F k).lazardFiber x`, the
univariate polynomials left by Lazard evaluation of the members over the points `x ∈ S`. This file
describes the cells of the stack through these roots, member by member. The descriptions are
those of `TauCeti.Geometry.RealAlgebraic.Stack.Root` for an ordinary delineation, with Lazard
fibres in place of ordinary ones: a member that vanishes identically over `x` contributes the
roots of its Lazard fibre, not of its zero fibre.

* The positions `D.rootIndices k` of the roots of one member in the stack do not depend on the base
  point, so the `b`-th distinct real root of its Lazard fibres is one fixed section, at position
  `D.rootOrderEmb k b`.
* A section is cut out by one member and a number of distinct roots below the height. A sector is
  the set where no member has a root at the height and every member has a prescribed number of
  distinct roots below it; it is also the region between the indexed roots at its two ends.
* The cell containing a point `w` is the set `TauCeti.rootDataSet` of points where the Lazard fibre
  of every member has the root data it has at `w`. It is computed from the Lazard fibres over the
  single base point `w.1`: it is the graph of one indexed root, or the region between two of them.
* Over a preconnected base every member is sign-invariant on the cell of each point. The sign is
  that of the member itself, not of its Lazard fibre, which has other values where a power of a
  base variable was divided out. For `F = X₀` over `S = {-1, 1}`, which is not preconnected, there
  are no roots, and the only cell carries both signs.

The degree of the Lazard fibre of a member may drop along `S`, so a Lazard delineation is not a
delineation of the family of Lazard fibres in the sense of `TauCeti.Delineation`. The roots do not
see this: replacing each Lazard fibre by its split part `∏ (X - r)`, over its real roots `r` with
multiplicity, changes no root and no multiplicity, and gives a family of constant degree, of which
the same stack is a delineation (`TauCeti.LazardDelineation.splitDelineation`). All statements about
root positions and cells are read off from it.

## Main declarations

* `TauCeti.LazardDelineation.roots_lazardFiber`: the roots of a Lazard fibre, with multiplicity.
* `TauCeti.LazardDelineation.splitDelineation`: the stack is a delineation of the split parts of
  the Lazard fibres.
* `TauCeti.LazardDelineation.rootIndices`, `TauCeti.LazardDelineation.rootOrderEmb`: the stack
  positions of the roots of one member and their increasing enumeration.
* `TauCeti.LazardDelineation.orderEmbOfFin_roots_toFinset`: indexed roots are sections.
* `TauCeti.LazardDelineation.mem_sectionSet_rootOrderEmb_iff`,
  `TauCeti.LazardDelineation.mem_sectorSet_iff`: sections and sectors by root counts.
* `TauCeti.LazardDelineation.sectorSet_eq_setOf_lt_lt`: sectors by indexed roots.
* `TauCeti.LazardDelineation.exists_rootDataSet_eq`,
  `TauCeti.LazardDelineation.rootDataSet_eq_setOf_snd_eq`,
  `TauCeti.LazardDelineation.rootDataSet_eq_setOf_lt_lt`: the cell of a point.
* `TauCeti.LazardDelineation.signInvariant_rootDataSet`,
  `TauCeti.LazardDelineation.signInvariant_rename_finRotate_image_cylinder_rootDataSet`: signs of
  the members on the cell of a point.

## References

* S. McCallum, A. Parusiński, L. Paunescu, *Validity proof of Lazard's method for CAD
  construction*, Journal of Symbolic Computation 92 (2019), 52–69, Section 2 (Lazard
  delineability).
* E. Ábrahám, J. H. Davenport, M. England, G. Kremer, *Deciding the consistency of non-linear real
  arithmetic constraints with a conflict driven search using cylindrical algebraic coverings*,
  Definition 6 (cells described by indexed root expressions).
-/

public section

open Finset MvPolynomial

namespace TauCeti.LazardDelineation

variable {ι : Type*} {n : ℕ} {F : ι → MvPolynomial (Fin (n + 1)) ℝ} {S : Set (Fin n → ℝ)}
  (D : LazardDelineation F S)

/-! ### The delineation of the split parts -/

/-- The roots of the Lazard fibre of a member, with multiplicity, are the values of the root
functions repeated according to the multiplicities of that member. -/
theorem roots_lazardFiber (k : ι) (x : S) :
    ((F k).lazardFiber x.val).roots = ∑ i, D.multiplicity k i • {D.root i x} := by
  classical
  ext t
  simp only [Polynomial.count_roots, Multiset.count_sum', Multiset.count_nsmul,
    Multiset.count_singleton, mul_ite, mul_one, mul_zero]
  by_cases ht : ∃ i, D.root i x = t
  · obtain ⟨i, rfl⟩ := ht
    rw [D.rootMultiplicity_root]
    simp only [(D.strictMono_root x).injective.eq_iff, sum_ite_eq, mem_univ, ite_true]
  · rw [sum_eq_zero fun i _ ↦ ite_eq_right fun h ↦ ht ⟨i, h.symm⟩]
    by_cases hk : F k = 0
    · simp [hk]
    · exact Polynomial.rootMultiplicity_eq_zero fun h ↦ ht (D.exists_root_eq k x hk t h)

/-- The value of the split part of a Lazard fibre, as a product over the root functions. -/
private theorem eval_prod_roots_lazardFiber (k : ι) (x : S) (t : ℝ) :
    ((((F k).lazardFiber x.val).roots.map fun r ↦ Polynomial.X - Polynomial.C r).prod).eval t =
      ∏ i, (t - D.root i x) ^ D.multiplicity k i := by
  rw [D.roots_lazardFiber]
  simp [← Multiset.coe_mapAddMonoidHom, Multiset.prod_sum, Polynomial.eval_prod,
    Multiset.map_nsmul, Multiset.prod_nsmul]

/-- The split part of the Lazard fibre of a member is sign-invariant on each section. -/
private theorem signInvariant_prod_roots_sectionSet (k : ι) (i : Fin D.count) :
    SignInvariant (fun z : S × ℝ ↦ (((F k).lazardFiber z.1.val).roots.map fun r ↦
      Polynomial.X - Polynomial.C r).prod.eval z.2) (sectionSet D.root i) := by
  simp only [D.eval_prod_roots_lazardFiber]
  refine signInvariant_finsetProd _ fun l _ ↦
    SignInvariant.pow (signInvariant_def.2 fun z hz w hw ↦ ?_) _
  rw [← mem_sectionSet.1 hz, ← mem_sectionSet.1 hw]
  rcases lt_trichotomy l i with h | rfl | h
  · rw [sign_pos (sub_pos.2 (D.strictMono_root _ h)),
      sign_pos (sub_pos.2 (D.strictMono_root _ h))]
  · simp
  · rw [sign_neg (sub_neg.2 (D.strictMono_root _ h)),
      sign_neg (sub_neg.2 (D.strictMono_root _ h))]

/-- The split part of the Lazard fibre of a member is sign-invariant on each sector. -/
private theorem signInvariant_prod_roots_sectorSet (k : ι) (j : Fin (D.count + 1)) :
    SignInvariant (fun z : S × ℝ ↦ (((F k).lazardFiber z.1.val).roots.map fun r ↦
      Polynomial.X - Polynomial.C r).prod.eval z.2) (sectorSet D.root j) := by
  simp only [D.eval_prod_roots_lazardFiber]
  refine signInvariant_finsetProd _ fun l _ ↦
    SignInvariant.pow (signInvariant_def.2 fun z hz w hw ↦ ?_) _
  obtain ⟨hzlo, hzhi⟩ := mem_sectorSet.1 hz
  obtain ⟨hwlo, hwhi⟩ := mem_sectorSet.1 hw
  rcases lt_or_ge l.castSucc j with h | h
  · rw [sign_pos (sub_pos.2 (hzlo l h)), sign_pos (sub_pos.2 (hwlo l h))]
  · rw [sign_neg (sub_neg.2 (hzhi l h)), sign_neg (sub_neg.2 (hwhi l h))]

/-- **The delineation of the split parts.** The stack of a Lazard delineation is a delineation of
the split parts `∏ (X - r)` of the Lazard fibres, where `r` runs through the real roots of the fibre
with multiplicity. The split parts have the same roots with the same multiplicities as the Lazard
fibres, by `Polynomial.roots_multiset_prod_X_sub_C`, but unlike these they have constant degree. No
connectedness of the base is needed. -/
noncomputable def splitDelineation : Delineation fun k (x : S) ↦
    (((F k).lazardFiber x.val).roots.map fun r ↦ Polynomial.X - Polynomial.C r).prod where
  count := D.count
  root := D.root
  continuous_root := D.continuous_root
  strictMono_root := D.strictMono_root
  multiplicity := D.multiplicity
  rootMultiplicity_root k i x := by
    classical
    rw [← Polynomial.count_roots, Polynomial.roots_multiset_prod_X_sub_C, Polynomial.count_roots,
      D.rootMultiplicity_root]
  exists_root_eq k x h t ht := by
    have ht' : t ∈ ((F k).lazardFiber x.val).roots := by
      rwa [← Polynomial.roots_multiset_prod_X_sub_C ((F k).lazardFiber x.val).roots,
        Polynomial.mem_roots h]
    refine D.exists_root_eq k x (fun hk ↦ ?_) t (Polynomial.isRoot_of_mem_roots ht')
    simp [hk] at ht'
  exists_multiplicity_pos := D.exists_multiplicity_pos
  eq_zero_or_ne_zero k := .inr fun x ↦
    (Polynomial.monic_multiset_prod_of_monic _ _ fun r _ ↦ Polynomial.monic_X_sub_C r).ne_zero
  natDegree_eq k x y := by
    simp only [Polynomial.natDegree_multiset_prod_X_sub_C_eq_card, D.roots_lazardFiber,
      Multiset.card_sum, Multiset.card_nsmul, Multiset.card_singleton]
  signInvariant_sectionSet := D.signInvariant_prod_roots_sectionSet
  signInvariant_sectorSet := D.signInvariant_prod_roots_sectorSet

/-- The delineation of the split parts has the same number of sections. -/
@[simp]
theorem splitDelineation_count : D.splitDelineation.count = D.count := (rfl)

/-- The delineation of the split parts has the same root functions. -/
@[simp]
theorem splitDelineation_root (i : Fin D.splitDelineation.count) (x : S) :
    D.splitDelineation.root i x = D.root (Fin.cast D.splitDelineation_count i) x := (rfl)

/-- The delineation of the split parts has the same multiplicities. -/
@[simp]
theorem splitDelineation_multiplicity (k : ι) (i : Fin D.splitDelineation.count) :
    D.splitDelineation.multiplicity k i =
      D.multiplicity k (Fin.cast D.splitDelineation_count i) := (rfl)

/-! ### Root positions of a member -/

/-- The positions in the stack of the roots of the Lazard fibres of the `k`-th member: the root
functions in which it has positive multiplicity. -/
noncomputable def rootIndices (k : ι) : Finset (Fin D.count) :=
  D.splitDelineation.rootIndices k

/-- The increasing enumeration of the stack positions of the roots of the Lazard fibres of the
`k`-th member. -/
noncomputable def rootOrderEmb (k : ι) : Fin #(D.rootIndices k) ↪o Fin D.count :=
  D.splitDelineation.rootOrderEmb k

/-- A stack position lies in `D.rootIndices k` iff the `k`-th member has positive multiplicity
there. -/
@[simp]
theorem mem_rootIndices {k : ι} {i : Fin D.count} :
    i ∈ D.rootIndices k ↔ 0 < D.multiplicity k i :=
  D.splitDelineation.mem_rootIndices

/-- The increasing enumeration of a member's root positions is `Finset.orderEmbOfFin` on
`D.rootIndices k`. -/
theorem rootOrderEmb_def (k : ι) :
    D.rootOrderEmb k = (D.rootIndices k).orderEmbOfFin rfl :=
  D.splitDelineation.rootOrderEmb_def k

/-- The range of `D.rootOrderEmb k` is the set of root positions `D.rootIndices k`. -/
@[simp]
theorem range_rootOrderEmb (k : ι) : Set.range (D.rootOrderEmb k) = D.rootIndices k :=
  D.splitDelineation.range_rootOrderEmb k

/-- The `k`-th member has positive multiplicity at each of its enumerated root positions. -/
@[simp]
theorem multiplicity_rootOrderEmb_pos (k : ι) (b : Fin #(D.rootIndices k)) :
    0 < D.multiplicity k (D.rootOrderEmb k b) :=
  D.splitDelineation.multiplicity_rootOrderEmb_pos k b

/-- Every stack section is a root position of some member. -/
theorem exists_rootOrderEmb_eq (i : Fin D.count) :
    ∃ (k : ι) (b : Fin #(D.rootIndices k)), D.rootOrderEmb k b = i :=
  D.splitDelineation.exists_rootOrderEmb_eq i

/-- The distinct real roots of the Lazard fibre of a member are the stack values at its root
positions. -/
theorem roots_toFinset_eq_image (k : ι) (x : S) :
    ((F k).lazardFiber x.val).roots.toFinset = (D.rootIndices k).image fun i ↦ D.root i x := by
  have h := D.splitDelineation.roots_toFinset_eq_image k x
  rwa [Polynomial.roots_multiset_prod_X_sub_C] at h

/-- Every stack value is a root of the Lazard fibre of some member. -/
theorem exists_root_mem_roots_toFinset (i : Fin D.count) (x : S) :
    ∃ k, D.root i x ∈ ((F k).lazardFiber x.val).roots.toFinset := by
  obtain ⟨k, hk⟩ := D.splitDelineation.exists_root_mem_roots_toFinset i x
  exact ⟨k, by rwa [Polynomial.roots_multiset_prod_X_sub_C] at hk⟩

/-- The Lazard fibre of a member has the same number of distinct real roots over every point of
the base, although its degree may vary: the number of root positions of the member. -/
theorem card_roots_toFinset (k : ι) (x : S) :
    #((F k).lazardFiber x.val).roots.toFinset = #(D.rootIndices k) := by
  have h := D.splitDelineation.card_roots_toFinset k x
  rwa [Polynomial.roots_multiset_prod_X_sub_C] at h

/-- **Indexed roots are sections.** The `b`-th distinct real root of the Lazard fibre of a member,
in increasing order, is the stack root at the member's `b`-th root position, at every point of the
base. -/
theorem orderEmbOfFin_roots_toFinset (k : ι) (x : S) (b : Fin #(D.rootIndices k)) :
    ((F k).lazardFiber x.val).roots.toFinset.orderEmbOfFin (D.card_roots_toFinset k x) b =
      D.root (D.rootOrderEmb k b) x := by
  have h := D.splitDelineation.orderEmbOfFin_roots_toFinset k x b
  simp only [Polynomial.roots_multiset_prod_X_sub_C] at h
  exact h

/-- **Root indices.** The distinct real root of the Lazard fibre of a member with exactly `a`
smaller ones below it is the stack root at position `D.rootOrderEmb k a`, at every point of the
base. -/
theorem mem_roots_toFinset_and_card_filter_lt_iff {k : ι} {x : S} {a : ℕ} {t : ℝ} :
    t ∈ ((F k).lazardFiber x.val).roots.toFinset ∧
        #{s ∈ ((F k).lazardFiber x.val).roots.toFinset | s < t} = a ↔
      ∃ h : a < #(D.rootIndices k), D.root (D.rootOrderEmb k ⟨a, h⟩) x = t := by
  have h := D.splitDelineation.mem_roots_toFinset_and_card_filter_lt_iff (k := k) (x := x)
    (a := a) (t := t)
  rwa [Polynomial.roots_multiset_prod_X_sub_C] at h

/-! ### Sections and sectors by the roots of individual members -/

/-- A point lies on the section at position `D.rootOrderEmb k b` exactly when its height is a root
of the Lazard fibre of `F k` with exactly `b` distinct roots below it. -/
theorem mem_sectionSet_rootOrderEmb_iff {k : ι} {b : Fin #(D.rootIndices k)} {z : S × ℝ} :
    z ∈ sectionSet D.root (D.rootOrderEmb k b) ↔
      z.2 ∈ ((F k).lazardFiber z.1.val).roots.toFinset ∧
        #{r ∈ ((F k).lazardFiber z.1.val).roots.toFinset | r < z.2} = b.val := by
  have h := D.splitDelineation.mem_sectionSet_rootOrderEmb_iff (b := b) (z := z)
  rwa [Polynomial.roots_multiset_prod_X_sub_C] at h

/-- The section at position `D.rootOrderEmb k b` is the graph of the `b`-th distinct real root of
the Lazard fibres of `F k`. -/
theorem sectionSet_rootOrderEmb {k : ι} (b : Fin #(D.rootIndices k)) :
    sectionSet D.root (D.rootOrderEmb k b) = {z : S × ℝ |
      ((F k).lazardFiber z.1.val).roots.toFinset.orderEmbOfFin
        (D.card_roots_toFinset k z.1) b = z.2} := by
  ext z
  simp only [Set.mem_ofPred_eq, mem_sectionSet, D.orderEmbOfFin_roots_toFinset]

/-- A point lies in sector `j` exactly when, for every member, its height is not a root of the
Lazard fibre and that fibre has as many distinct roots below the height as the member has root
positions below the sector. No finiteness or nonemptiness of the family is required. -/
theorem mem_sectorSet_iff {j : Fin (D.count + 1)} {z : S × ℝ} :
    z ∈ sectorSet D.root j ↔ ∀ k, z.2 ∉ ((F k).lazardFiber z.1.val).roots.toFinset ∧
      #{r ∈ ((F k).lazardFiber z.1.val).roots.toFinset | r < z.2} =
        #{i ∈ D.rootIndices k | i.castSucc < j} := by
  have h := D.splitDelineation.mem_sectorSet_iff (j := j) (z := z)
  simp only [Polynomial.roots_multiset_prod_X_sub_C] at h
  exact h

/-- A bounded sector lies strictly between the indexed roots labelling its two adjacent sections.
The labels need not be roots of the same member. -/
theorem sectorSet_eq_setOf_lt_lt {j : Fin (D.count + 1)} {k l : ι}
    {a : Fin #(D.rootIndices k)} {b : Fin #(D.rootIndices l)}
    (ha : (D.rootOrderEmb k a).succ = j) (hb : (D.rootOrderEmb l b).castSucc = j) :
    sectorSet D.root j = {z : S × ℝ |
      ((F k).lazardFiber z.1.val).roots.toFinset.orderEmbOfFin
        (D.card_roots_toFinset k z.1) a < z.2 ∧
      z.2 < ((F l).lazardFiber z.1.val).roots.toFinset.orderEmbOfFin
        (D.card_roots_toFinset l z.1) b} := by
  have h := D.splitDelineation.sectorSet_eq_setOf_lt_lt ha hb
  simp only [Polynomial.roots_multiset_prod_X_sub_C] at h
  exact h

/-- The bottom sector lies below the indexed root labelling the first section. -/
theorem sectorSet_zero_eq_setOf_lt {k : ι} {b : Fin #(D.rootIndices k)}
    (hb : (D.rootOrderEmb k b).castSucc = 0) :
    sectorSet D.root 0 = {z : S × ℝ |
      z.2 < ((F k).lazardFiber z.1.val).roots.toFinset.orderEmbOfFin
        (D.card_roots_toFinset k z.1) b} := by
  have h := D.splitDelineation.sectorSet_zero_eq_setOf_lt hb
  simp only [Polynomial.roots_multiset_prod_X_sub_C] at h
  exact h

/-- The top sector lies above the indexed root labelling the last section. -/
theorem sectorSet_last_eq_setOf_lt {k : ι} {a : Fin #(D.rootIndices k)}
    (ha : (D.rootOrderEmb k a).succ = Fin.last D.count) :
    sectorSet D.root (Fin.last D.count) = {z : S × ℝ |
      ((F k).lazardFiber z.1.val).roots.toFinset.orderEmbOfFin
        (D.card_roots_toFinset k z.1) a < z.2} := by
  have h := D.splitDelineation.sectorSet_last_eq_setOf_lt ha
  simp only [Polynomial.roots_multiset_prod_X_sub_C] at h
  exact h

/-! ### Ambient cells -/

/-- In ambient coordinates a section is cut out by the root and rank conditions on the Lazard
fibres of one member. -/
theorem mem_image_cylinder_sectionSet_rootOrderEmb_iff {k : ι} {b : Fin #(D.rootIndices k)}
    {y : Fin (n + 1) → ℝ} :
    y ∈ cylinder S '' sectionSet D.root (D.rootOrderEmb k b) ↔ Fin.tail y ∈ S ∧
      y 0 ∈ ((F k).lazardFiber (Fin.tail y)).roots.toFinset ∧
      #{r ∈ ((F k).lazardFiber (Fin.tail y)).roots.toFinset | r < y 0} = b.val := by
  simp only [mem_image_cylinder, D.mem_sectionSet_rootOrderEmb_iff, exists_prop]

/-- In ambient coordinates a sector is cut out by root avoidance and the individual root counts
below the distinguished coordinate. -/
theorem mem_image_cylinder_sectorSet_iff {j : Fin (D.count + 1)} {y : Fin (n + 1) → ℝ} :
    y ∈ cylinder S '' sectorSet D.root j ↔ Fin.tail y ∈ S ∧ ∀ k,
      y 0 ∉ ((F k).lazardFiber (Fin.tail y)).roots.toFinset ∧
      #{r ∈ ((F k).lazardFiber (Fin.tail y)).roots.toFinset | r < y 0} =
        #{i ∈ D.rootIndices k | i.castSucc < j} := by
  simp only [mem_image_cylinder, D.mem_sectorSet_iff, exists_prop]

/-- Ambient bounds for a sector between two indexed roots. -/
theorem image_cylinder_sectorSet_eq_setOf_lt_lt {j : Fin (D.count + 1)} {k l : ι}
    {a : Fin #(D.rootIndices k)} {b : Fin #(D.rootIndices l)}
    (ha : (D.rootOrderEmb k a).succ = j) (hb : (D.rootOrderEmb l b).castSucc = j) :
    cylinder S '' sectorSet D.root j = {y : Fin (n + 1) → ℝ | ∃ h : Fin.tail y ∈ S,
      ((F k).lazardFiber (Fin.tail y)).roots.toFinset.orderEmbOfFin
        (D.card_roots_toFinset k ⟨Fin.tail y, h⟩) a < y 0 ∧
      y 0 < ((F l).lazardFiber (Fin.tail y)).roots.toFinset.orderEmbOfFin
        (D.card_roots_toFinset l ⟨Fin.tail y, h⟩) b} := by
  ext y
  simp only [mem_image_cylinder, D.sectorSet_eq_setOf_lt_lt ha hb, Set.mem_ofPred_eq]

/-- Ambient description of the sector below the first indexed root. -/
theorem image_cylinder_sectorSet_zero_eq_setOf_lt {k : ι} {b : Fin #(D.rootIndices k)}
    (hb : (D.rootOrderEmb k b).castSucc = 0) :
    cylinder S '' sectorSet D.root 0 = {y : Fin (n + 1) → ℝ | ∃ h : Fin.tail y ∈ S,
      y 0 < ((F k).lazardFiber (Fin.tail y)).roots.toFinset.orderEmbOfFin
        (D.card_roots_toFinset k ⟨Fin.tail y, h⟩) b} := by
  ext y
  simp only [mem_image_cylinder, D.sectorSet_zero_eq_setOf_lt hb, Set.mem_ofPred_eq]

/-- Ambient description of the sector above the last indexed root. -/
theorem image_cylinder_sectorSet_last_eq_setOf_lt {k : ι} {a : Fin #(D.rootIndices k)}
    (ha : (D.rootOrderEmb k a).succ = Fin.last D.count) :
    cylinder S '' sectorSet D.root (Fin.last D.count) =
      {y : Fin (n + 1) → ℝ | ∃ h : Fin.tail y ∈ S,
        ((F k).lazardFiber (Fin.tail y)).roots.toFinset.orderEmbOfFin
          (D.card_roots_toFinset k ⟨Fin.tail y, h⟩) a < y 0} := by
  ext y
  simp only [mem_image_cylinder, D.sectorSet_last_eq_setOf_lt ha, Set.mem_ofPred_eq]

/-! ### The cell of a point -/

/-- The points with given root data for the Lazard fibres are those with the same root data for
their split parts. -/
private theorem rootDataSet_lazardFiber_eq (w : S × ℝ) :
    rootDataSet (fun k (x : S) ↦ (F k).lazardFiber x.val) w =
      rootDataSet (fun k (x : S) ↦
        (((F k).lazardFiber x.val).roots.map fun r ↦ Polynomial.X - Polynomial.C r).prod) w := by
  ext z
  simp only [mem_rootDataSet, Polynomial.roots_multiset_prod_X_sub_C]

/-- The root data set of a point of section `i` is section `i`. -/
theorem rootDataSet_eq_sectionSet {i : Fin D.count} {w : S × ℝ} (hw : w ∈ sectionSet D.root i) :
    rootDataSet (fun k (x : S) ↦ (F k).lazardFiber x.val) w = sectionSet D.root i :=
  (rootDataSet_lazardFiber_eq w).trans (D.splitDelineation.rootDataSet_eq_sectionSet hw)

/-- The root data set of a point of sector `j` is sector `j`. -/
theorem rootDataSet_eq_sectorSet {j : Fin (D.count + 1)} {w : S × ℝ}
    (hw : w ∈ sectorSet D.root j) :
    rootDataSet (fun k (x : S) ↦ (F k).lazardFiber x.val) w = sectorSet D.root j :=
  (rootDataSet_lazardFiber_eq w).trans (D.splitDelineation.rootDataSet_eq_sectorSet hw)

/-- The root data set of every point is a section or a sector of the stack. -/
theorem exists_rootDataSet_eq (w : S × ℝ) :
    (∃ i, rootDataSet (fun k (x : S) ↦ (F k).lazardFiber x.val) w = sectionSet D.root i) ∨
      ∃ j, rootDataSet (fun k (x : S) ↦ (F k).lazardFiber x.val) w = sectorSet D.root j := by
  rw [rootDataSet_lazardFiber_eq]
  exact D.splitDelineation.exists_rootDataSet_eq w

/-- The root data set of a point, placed in `ℝ^(n + 1)` by `TauCeti.cylinder`, is a cell of the
stack. -/
theorem image_cylinder_rootDataSet_mem_stackCells (w : S × ℝ) :
    cylinder S '' rootDataSet (fun k (x : S) ↦ (F k).lazardFiber x.val) w ∈
      stackCells S D.root := by
  rw [rootDataSet_lazardFiber_eq]
  exact D.splitDelineation.image_cylinder_rootDataSet_mem_stackCells w

/-- **The section of a point.** If `w.2` is a root of the Lazard fibre of `F k` over `w.1` with
exactly `a` distinct roots of that fibre below it, then `a` is a valid rank of the distinct roots
of the Lazard fibres of `F k` over every point, and the root data set of `w` is the section where
the height is the `a`-th of them. -/
theorem rootDataSet_eq_setOf_snd_eq {k : ι} {w : S × ℝ} {a : ℕ}
    (ht : w.2 ∈ ((F k).lazardFiber w.1.val).roots.toFinset)
    (ha : #{r ∈ ((F k).lazardFiber w.1.val).roots.toFinset | r < w.2} = a) :
    ∃ h : a < #(D.rootIndices k),
      rootDataSet (fun k (x : S) ↦ (F k).lazardFiber x.val) w = {z : S × ℝ |
        z.2 = ((F k).lazardFiber z.1.val).roots.toFinset.orderEmbOfFin
          (D.card_roots_toFinset k z.1) ⟨a, h⟩} := by
  have h := D.splitDelineation.rootDataSet_eq_setOf_snd_eq (k := k) (w := w) (a := a)
  simp only [Polynomial.roots_multiset_prod_X_sub_C, ← rootDataSet_lazardFiber_eq] at h
  exact h ht ha

/-- **The bounded sector of a point.** Suppose `w.2` is not a root of the Lazard fibre of any member
over `w.1`. Let `t₁` be the largest root below `w.2` of these fibres, the `a₁`-th distinct root for
the member `k₁`, and `t₂` the smallest one above `w.2`, the `a₂`-th distinct root for the member
`k₂`. Then `a₁` and `a₂` are valid ranks over every point, and the root data set of `w` is the
region strictly between the corresponding indexed roots. -/
theorem rootDataSet_eq_setOf_lt_lt {k₁ k₂ : ι} {w : S × ℝ} {t₁ t₂ : ℝ} {a₁ a₂ : ℕ}
    (hnot : ∀ k, w.2 ∉ ((F k).lazardFiber w.1.val).roots.toFinset)
    (hlo : IsGreatest ((⋃ k, (((F k).lazardFiber w.1.val).roots.toFinset : Set ℝ)) ∩
      Set.Iio w.2) t₁)
    (ht₁ : t₁ ∈ ((F k₁).lazardFiber w.1.val).roots.toFinset)
    (ha₁ : #{r ∈ ((F k₁).lazardFiber w.1.val).roots.toFinset | r < t₁} = a₁)
    (hhi : IsLeast ((⋃ k, (((F k).lazardFiber w.1.val).roots.toFinset : Set ℝ)) ∩
      Set.Ioi w.2) t₂)
    (ht₂ : t₂ ∈ ((F k₂).lazardFiber w.1.val).roots.toFinset)
    (ha₂ : #{r ∈ ((F k₂).lazardFiber w.1.val).roots.toFinset | r < t₂} = a₂) :
    ∃ (h₁ : a₁ < #(D.rootIndices k₁)) (h₂ : a₂ < #(D.rootIndices k₂)),
      rootDataSet (fun k (x : S) ↦ (F k).lazardFiber x.val) w = {z : S × ℝ |
        ((F k₁).lazardFiber z.1.val).roots.toFinset.orderEmbOfFin
          (D.card_roots_toFinset k₁ z.1) ⟨a₁, h₁⟩ < z.2 ∧
        z.2 < ((F k₂).lazardFiber z.1.val).roots.toFinset.orderEmbOfFin
          (D.card_roots_toFinset k₂ z.1) ⟨a₂, h₂⟩} := by
  have h := D.splitDelineation.rootDataSet_eq_setOf_lt_lt (k₁ := k₁) (k₂ := k₂) (w := w)
    (t₁ := t₁) (t₂ := t₂) (a₁ := a₁) (a₂ := a₂)
  simp only [Polynomial.roots_multiset_prod_X_sub_C, ← rootDataSet_lazardFiber_eq] at h
  exact h hnot hlo ht₁ ha₁ hhi ht₂ ha₂

/-- **The bottom sector of a point.** If all roots over `w.1` of the Lazard fibres of the members
lie above `w.2`, and the smallest of them, `t₂`, is the `a₂`-th distinct root for the member `k₂`,
then `a₂` is a valid rank over every point, and the root data set of `w` is the region below the
corresponding indexed root. -/
theorem rootDataSet_eq_setOf_snd_lt {k₂ : ι} {w : S × ℝ} {t₂ : ℝ} {a₂ : ℕ}
    (hlo : ∀ k, ∀ r ∈ ((F k).lazardFiber w.1.val).roots.toFinset, w.2 < r)
    (hhi : IsLeast ((⋃ k, (((F k).lazardFiber w.1.val).roots.toFinset : Set ℝ)) ∩
      Set.Ioi w.2) t₂)
    (ht₂ : t₂ ∈ ((F k₂).lazardFiber w.1.val).roots.toFinset)
    (ha₂ : #{r ∈ ((F k₂).lazardFiber w.1.val).roots.toFinset | r < t₂} = a₂) :
    ∃ h₂ : a₂ < #(D.rootIndices k₂),
      rootDataSet (fun k (x : S) ↦ (F k).lazardFiber x.val) w = {z : S × ℝ |
        z.2 < ((F k₂).lazardFiber z.1.val).roots.toFinset.orderEmbOfFin
          (D.card_roots_toFinset k₂ z.1) ⟨a₂, h₂⟩} := by
  have h := D.splitDelineation.rootDataSet_eq_setOf_snd_lt (k₂ := k₂) (w := w) (t₂ := t₂)
    (a₂ := a₂)
  simp only [Polynomial.roots_multiset_prod_X_sub_C, ← rootDataSet_lazardFiber_eq] at h
  exact h hlo hhi ht₂ ha₂

/-- **The top sector of a point.** If all roots over `w.1` of the Lazard fibres of the members lie
below `w.2`, and the largest of them, `t₁`, is the `a₁`-th distinct root for the member `k₁`, then
`a₁` is a valid rank over every point, and the root data set of `w` is the region above the
corresponding indexed root. -/
theorem rootDataSet_eq_setOf_lt_snd {k₁ : ι} {w : S × ℝ} {t₁ : ℝ} {a₁ : ℕ}
    (hhi : ∀ k, ∀ r ∈ ((F k).lazardFiber w.1.val).roots.toFinset, r < w.2)
    (hlo : IsGreatest ((⋃ k, (((F k).lazardFiber w.1.val).roots.toFinset : Set ℝ)) ∩
      Set.Iio w.2) t₁)
    (ht₁ : t₁ ∈ ((F k₁).lazardFiber w.1.val).roots.toFinset)
    (ha₁ : #{r ∈ ((F k₁).lazardFiber w.1.val).roots.toFinset | r < t₁} = a₁) :
    ∃ h₁ : a₁ < #(D.rootIndices k₁),
      rootDataSet (fun k (x : S) ↦ (F k).lazardFiber x.val) w = {z : S × ℝ |
        ((F k₁).lazardFiber z.1.val).roots.toFinset.orderEmbOfFin
          (D.card_roots_toFinset k₁ z.1) ⟨a₁, h₁⟩ < z.2} := by
  have h := D.splitDelineation.rootDataSet_eq_setOf_lt_snd (k₁ := k₁) (w := w) (t₁ := t₁)
    (a₁ := a₁)
  simp only [Polynomial.roots_multiset_prod_X_sub_C, ← rootDataSet_lazardFiber_eq] at h
  exact h hhi hlo ht₁ ha₁

include D in
/-- **The sector of a point over a base point without roots.** If no Lazard fibre of a member over
`w.1` has a real root, then none has one over any point, and the root data set of `w` is the whole
of `S × ℝ`. -/
theorem rootDataSet_eq_univ {w : S × ℝ}
    (h : ∀ k, ((F k).lazardFiber w.1.val).roots.toFinset = ∅) :
    rootDataSet (fun k (x : S) ↦ (F k).lazardFiber x.val) w = Set.univ := by
  rw [rootDataSet_lazardFiber_eq]
  exact D.splitDelineation.rootDataSet_eq_univ fun k ↦ by
    rw [Polynomial.roots_multiset_prod_X_sub_C, h k]

/-! ### Signs of the original members -/

include D in
/-- **Signs on the cell of a point.** Over a preconnected base, every member of the family, as a
polynomial in the base variables and the last variable, is sign-invariant on the root data set of
every point. The root data are those of the Lazard fibres, while the sign is that of the member
itself, even where its ordinary fibre vanishes. -/
theorem signInvariant_rootDataSet (hS : IsPreconnected S) (k : ι) (w : S × ℝ) :
    SignInvariant (fun z : S × ℝ ↦ eval (Fin.snoc z.1.val z.2) (F k))
      (rootDataSet (fun k (x : S) ↦ (F k).lazardFiber x.val) w) := by
  rcases D.exists_rootDataSet_eq w with ⟨i, h⟩ | ⟨j, h⟩ <;> rw [h]
  exacts [D.signInvariant_sectionSet hS k i, D.signInvariant_sectorSet hS k j]

include D in
/-- **Signs on the ambient cell of a point.** Over a preconnected base, every member of the family
is sign-invariant on the root data set of every point, placed in `ℝ^(n + 1)` by
`TauCeti.cylinder`, after moving the distinguished coordinate of the member to the front. -/
theorem signInvariant_rename_finRotate_image_cylinder_rootDataSet (hS : IsPreconnected S) (k : ι)
    (w : S × ℝ) :
    SignInvariant (fun y ↦ eval y (rename (finRotate (n + 1)) (F k)))
      (cylinder S '' rootDataSet (fun k (x : S) ↦ (F k).lazardFiber x.val) w) :=
  D.signInvariant_rename_finRotate_of_mem_stackCells hS k
    (D.image_cylinder_rootDataSet_mem_stackCells w)

end TauCeti.LazardDelineation
