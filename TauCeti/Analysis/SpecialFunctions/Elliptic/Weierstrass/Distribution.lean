/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.ScalarMap
import TauCeti.GroupTheory.Coset.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-!
# Distribution formulas for Weierstrass functions

For an inclusion of period lattices `Λ ⊆ Λ'`, the coordinates of the quotient map
`ℂ / Λ → ℂ / Λ'` are finite sums of translates of the Weierstrass functions of `Λ`:

* `℘_Λ'(z) = ∑_t (℘_Λ(z - t) - ℘_Λ(-t))`;
* `℘'_Λ'(z) = ∑_t ℘'_Λ(z - t)`.

Here `t` runs through representatives of `Λ' / Λ`. The subtraction in the first formula
normalizes the constant term. Both identities hold even at lattice points, with Mathlib's
assigned values at poles. Away from `Λ'`, the addition formulas express every summand as a
rational expression in `℘_Λ(z)` and `℘'_Λ(z)`. These are the coordinate formulas used to
algebraize the scalar maps of complex elliptic curves. The scalar-map formula is
`PeriodPair.exists_weierstrassP_mul_eq_sum_quotientTerm`: its number of summands is the
cardinality of the existing scalar map's kernel. The terms can be evaluated both at complex
coordinates and in the algebraic function field; constructing a coordinate pullback is a
separate step.

The lattice-sum argument generalizes the two-coset formulas of
`TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.Overlattice`.

## References

* J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, Graduate Texts in
  Mathematics 151, Springer, 1994, Chapter I, §1.
-/

public noncomputable section

open scoped PeriodPair

namespace PeriodPair

variable {L M : PeriodPair}

/-- The distribution formula for `℘` along an inclusion of period lattices. The quotient indexes
coset representatives, and the sum is finite because both lattices have rank two. -/
theorem weierstrassP_eq_tsum_quotient (h : L.lattice ≤ M.lattice) (z : ℂ) :
    ℘[M] z = ∑' q : M.lattice.toAddSubgroup ⧸
      L.lattice.toAddSubgroup.addSubgroupOf M.lattice.toAddSubgroup,
      (℘[L] (z - (q.out : M.lattice.toAddSubgroup)) -
        ℘[L] (-(q.out : M.lattice.toAddSubgroup))) := by
  let H := L.lattice.toAddSubgroup.addSubgroupOf M.lattice.toAddSubgroup
  let e := AddSubgroup.addGroupEquivQuotientProdAddSubgroup (s := H)
  have hs := e.symm.hasSum_iff.mpr (M.hasSum_weierstrassP z)
  have hf (q : M.lattice.toAddSubgroup ⧸ H) :
      HasSum (fun l : H ↦ 1 / (z - ((q.out : M.lattice.toAddSubgroup) + l)) ^ 2 -
        1 / ((q.out : M.lattice.toAddSubgroup) + l) ^ 2)
        (℘[L] (z - (q.out : M.lattice.toAddSubgroup)) -
          ℘[L] (-(q.out : M.lattice.toAddSubgroup))) := by
    have ht := (L.hasSum_weierstrassP (z - (q.out : M.lattice.toAddSubgroup))).sub
      (L.hasSum_weierstrassP (-(q.out : M.lattice.toAddSubgroup)))
    refine (AddSubgroup.addSubgroupOfEquivOfLe h).toEquiv.hasSum_iff.mpr ht |>.congr_fun ?_
    intro l
    have hv : (((AddSubgroup.addSubgroupOfEquivOfLe h).toEquiv l :
        L.lattice.toAddSubgroup) : ℂ) = l :=
      AddSubgroup.addSubgroupOfEquivOfLe_apply_coe h l
    simp only [Function.comp_apply, hv]
    ring
  have hs' := hs.prod_fiberwise (fun q ↦ by
    simpa only [e, Function.comp_apply,
      AddSubgroup.addGroupEquivQuotientSumAddSubgroup_symm_apply, AddSubgroup.coe_add] using hf q)
  exact hs'.tsum_eq.symm

/-- The distribution formula for `℘'` along an inclusion of period lattices. -/
theorem derivWeierstrassP_eq_tsum_quotient (h : L.lattice ≤ M.lattice) (z : ℂ) :
    ℘'[M] z = ∑' q : M.lattice.toAddSubgroup ⧸
      L.lattice.toAddSubgroup.addSubgroupOf M.lattice.toAddSubgroup,
      ℘'[L] (z - (q.out : M.lattice.toAddSubgroup)) := by
  let H := L.lattice.toAddSubgroup.addSubgroupOf M.lattice.toAddSubgroup
  let e := AddSubgroup.addGroupEquivQuotientProdAddSubgroup (s := H)
  have hs := e.symm.hasSum_iff.mpr (M.hasSum_derivWeierstrassP z)
  have hf (q : M.lattice.toAddSubgroup ⧸ H) :
      HasSum (fun l : H ↦ -2 / (z - ((q.out : M.lattice.toAddSubgroup) + l)) ^ 3)
        (℘'[L] (z - (q.out : M.lattice.toAddSubgroup))) := by
    refine (AddSubgroup.addSubgroupOfEquivOfLe h).toEquiv.hasSum_iff.mpr
      (L.hasSum_derivWeierstrassP (z - (q.out : M.lattice.toAddSubgroup))) |>.congr_fun ?_
    intro l
    have hv : (((AddSubgroup.addSubgroupOfEquivOfLe h).toEquiv l :
        L.lattice.toAddSubgroup) : ℂ) = l :=
      AddSubgroup.addSubgroupOfEquivOfLe_apply_coe h l
    simp only [Function.comp_apply, hv]
    ring
  have hs' := hs.prod_fiberwise (fun q ↦ by
    simpa only [e, Function.comp_apply,
      AddSubgroup.addGroupEquivQuotientSumAddSubgroup_symm_apply, AddSubgroup.coe_add] using hf q)
  exact hs'.tsum_eq.symm

/-- The contribution of a kernel representative `t` to the normalized `x`-coordinate of a
lattice quotient. It is a rational expression in the affine coordinates `x = ℘(z)`,
`y = ℘′(z)`, with coefficients in `ℂ`, and can also be evaluated in a complex function field. -/
def quotientXTerm {F : Type*} [DivisionRing F] [Algebra ℂ F]
    (L : PeriodPair) (t : ℂ) (x y : F) : F := by
  classical
  exact if t ∈ L.lattice then x else
    ((y + algebraMap ℂ F (℘'[L] t)) / (x - algebraMap ℂ F (℘[L] t))) ^ 2 / 4 -
      x - 2 * algebraMap ℂ F (℘[L] t)

/-- The contribution of a kernel representative `t` to the `℘′`-coordinate of a lattice
quotient. The affine `y`-coordinate of the Weierstrass model is half this coordinate. -/
def quotientYTerm {F : Type*} [DivisionRing F] [Algebra ℂ F]
    (L : PeriodPair) (t : ℂ) (x y : F) : F := by
  classical
  exact if t ∈ L.lattice then y else
    -((y + algebraMap ℂ F (℘'[L] t)) / (x - algebraMap ℂ F (℘[L] t))) *
      (((y + algebraMap ℂ F (℘'[L] t)) / (x - algebraMap ℂ F (℘[L] t))) ^ 2 / 4 -
        2 * x - algebraMap ℂ F (℘[L] t)) - y

/-- The zero coset contributes the original `x`-coordinate. -/
@[simp] theorem quotientXTerm_of_mem {F : Type*} [DivisionRing F] [Algebra ℂ F]
    (L : PeriodPair) {t : ℂ} (ht : t ∈ L.lattice) (x y : F) :
    L.quotientXTerm t x y = x := by simp [quotientXTerm, ht]

/-- The zero coset contributes the original `℘′`-coordinate. -/
@[simp] theorem quotientYTerm_of_mem {F : Type*} [DivisionRing F] [Algebra ℂ F]
    (L : PeriodPair) {t : ℂ} (ht : t ∈ L.lattice) (x y : F) :
    L.quotientYTerm t x y = y := by simp [quotientYTerm, ht]

/-- The contribution of a nonidentity kernel representative to the normalized `x`-coordinate. -/
theorem quotientXTerm_of_notMem {F : Type*} [DivisionRing F] [Algebra ℂ F]
    (L : PeriodPair) {t : ℂ} (ht : t ∉ L.lattice) (x y : F) :
    L.quotientXTerm t x y =
      ((y + algebraMap ℂ F (℘'[L] t)) / (x - algebraMap ℂ F (℘[L] t))) ^ 2 / 4 -
        x - 2 * algebraMap ℂ F (℘[L] t) := by simp [quotientXTerm, ht]

/-- The contribution of a nonidentity kernel representative to the `℘′`-coordinate. -/
theorem quotientYTerm_of_notMem {F : Type*} [DivisionRing F] [Algebra ℂ F]
    (L : PeriodPair) {t : ℂ} (ht : t ∉ L.lattice) (x y : F) :
    L.quotientYTerm t x y =
      -((y + algebraMap ℂ F (℘'[L] t)) / (x - algebraMap ℂ F (℘[L] t))) *
        (((y + algebraMap ℂ F (℘'[L] t)) / (x - algebraMap ℂ F (℘[L] t))) ^ 2 / 4 -
          2 * x - algebraMap ℂ F (℘[L] t)) - y := by simp [quotientYTerm, ht]

/-- Off the larger lattice, the denominators of the nonidentity translation terms do not vanish.
This is specific to the quotient by the kernel represented by `M / L`. -/
private lemma weierstrassP_ne_of_mem_overlattice (h : L.lattice ≤ M.lattice) {z t : ℂ}
    (hz : z ∉ M.lattice) (ht : t ∈ M.lattice) (htL : t ∉ L.lattice) :
    ℘[L] z ≠ ℘[L] t := by
  have hzL : z ∉ L.lattice := fun hzL ↦ hz (h hzL)
  intro he
  rcases (L.weierstrassP_eq_weierstrassP_iff hzL htL).mp he with he | he
  · exact hz (by simpa using add_mem (h he) ht)
  · exact hz (by simpa using sub_mem (h he) ht)

/-- The normalized translation term is the difference of the two `℘`-values. -/
private lemma quotientXTerm_eq (h : L.lattice ≤ M.lattice) {z t : ℂ}
    (hz : z ∉ M.lattice) (ht : t ∈ M.lattice) :
    L.quotientXTerm t (℘[L] z) (℘'[L] z) = ℘[L] (z - t) - ℘[L] (-t) := by
  by_cases htL : t ∈ L.lattice
  · simp only [quotientXTerm_of_mem L htL]
    rw [L.weierstrassP_sub_coe z ⟨t, htL⟩,
      L.weierstrassP_coe ⟨-t, neg_mem htL⟩, sub_zero]
  · have hzL : z ∉ L.lattice := fun hzL ↦ hz (h hzL)
    have htL' : -t ∉ L.lattice := by simpa using htL
    have hne := weierstrassP_ne_of_mem_overlattice h hz ht htL
    have ha := L.weierstrassP_add hzL htL' (by simpa using hne)
    rw [← sub_eq_add_neg, weierstrassP_neg, derivWeierstrassP_neg] at ha
    simp only [quotientXTerm_of_notMem L htL, Algebra.algebraMap_self, RingHom.id_apply,
      weierstrassP_neg, ha]
    ring

/-- The translation term for `℘′` is its value at the translated argument. -/
private lemma quotientYTerm_eq (h : L.lattice ≤ M.lattice) {z t : ℂ}
    (hz : z ∉ M.lattice) (ht : t ∈ M.lattice) :
    L.quotientYTerm t (℘[L] z) (℘'[L] z) = ℘'[L] (z - t) := by
  by_cases htL : t ∈ L.lattice
  · rw [quotientYTerm_of_mem L htL, L.derivWeierstrassP_sub_coe z ⟨t, htL⟩]
  · have hzL : z ∉ L.lattice := fun hzL ↦ hz (h hzL)
    have htL' : -t ∉ L.lattice := by simpa using htL
    have hne := weierstrassP_ne_of_mem_overlattice h hz ht htL
    have ha := L.derivWeierstrassP_add hzL htL' (by simpa using hne)
    have hx := L.weierstrassP_add hzL htL' (by simpa using hne)
    rw [← sub_eq_add_neg, weierstrassP_neg, derivWeierstrassP_neg] at ha hx
    simp only [quotientYTerm_of_notMem L htL, Algebra.algebraMap_self, RingHom.id_apply, ha, hx]
    ring

/-- **Finite rational coordinates of a lattice quotient.** There are `[Λ′ : Λ]` kernel
representatives whose rational translation terms give both coordinates of the quotient map,
for every argument outside the kernel. The denominators of all nonidentity terms are nonzero. -/
theorem exists_weierstrassP_eq_sum_quotientTerm (h : L.lattice ≤ M.lattice) :
    ∃ r : Fin (L.lattice.toAddSubgroup.relIndex M.lattice.toAddSubgroup) → ℂ,
      (∀ i, r i ∈ M.lattice) ∧
      (∀ w, w ∈ M.lattice ↔ ∃! i, w - r i ∈ L.lattice) ∧ ∀ z ∉ M.lattice,
        (∀ i, r i ∉ L.lattice → ℘[L] z - ℘[L] (r i) ≠ 0) ∧
        ℘[M] z = ∑ i, L.quotientXTerm (r i) (℘[L] z) (℘'[L] z) ∧
        ℘'[M] z = ∑ i, L.quotientYTerm (r i) (℘[L] z) (℘'[L] z) := by
  let H := L.lattice.toAddSubgroup.addSubgroupOf M.lattice.toAddSubgroup
  let Q := M.lattice.toAddSubgroup ⧸ H
  have hn : H.index ≠ 0 := by
    have hn := relIndex_lattice_smul_ne_zero (L := L) (L' := M) 1
      (fun z hz ↦ by simpa using h hz)
    simpa only [one_smul, AddSubgroup.relIndex] using hn
  let : NeZero (L.lattice.toAddSubgroup.relIndex M.lattice.toAddSubgroup) := ⟨hn⟩
  let e : Q ≃ Fin (L.lattice.toAddSubgroup.relIndex M.lattice.toAddSubgroup) :=
    H.quotientEquivFin rfl
  refine ⟨fun i ↦ ((e.symm i).out : M.lattice.toAddSubgroup),
    fun i ↦ (e.symm i).out.property, ?_, fun z hz ↦ ⟨?_, ?_, ?_⟩⟩
  · intro w
    constructor
    · intro hw
      let q : Q := (⟨w, hw⟩ : M.lattice.toAddSubgroup)
      refine ⟨e q, ?_, fun j hj ↦ ?_⟩
      · have hq : ((⟨w, hw⟩ : M.lattice.toAddSubgroup) : Q) =
            ((e.symm (e q)).out : M.lattice.toAddSubgroup) := by simp [q]
        exact QuotientAddGroup.eq_iff_sub_mem.mp hq
      · apply e.symm.injective
        have hq : ((⟨w, hw⟩ : M.lattice.toAddSubgroup) : Q) =
            ((e.symm j).out : M.lattice.toAddSubgroup) :=
          QuotientAddGroup.eq_iff_sub_mem.mpr hj
        simpa [q] using hq.symm
    · rintro ⟨i, hi, -⟩
      simpa using add_mem (h hi) (e.symm i).out.property
  · intro i hi
    exact sub_ne_zero.mpr (weierstrassP_ne_of_mem_overlattice h hz (e.symm i).out.property hi)
  · rw [weierstrassP_eq_tsum_quotient h z, ← e.symm.tsum_eq]
    simp only [tsum_fintype, quotientXTerm_eq h hz (e.symm _).out.property]
  · rw [derivWeierstrassP_eq_tsum_quotient h z, ← e.symm.tsum_eq]
    simp only [tsum_fintype, quotientYTerm_eq h hz (e.symm _).out.property]

/-- **Finite rational coordinates of a scalar map.** For `c Λ ⊆ Λ′`, both coordinates of
`P_Λ(z) ↦ P_Λ′(c z)` are rational expressions in `℘_Λ(z)`, `℘′_Λ(z)`. The terms are indexed by
exactly the cardinality of the kernel of `scalarPointHom`; their representatives enumerate
`Λ′ / c Λ` without repetitions. All displayed denominators are nonzero off that kernel.

The target affine point is `(℘_Λ′(c z), ℘′_Λ′(c z) / 2)`. This theorem supplies coordinate
identities; it does not construct an algebraic isogeny. -/
theorem exists_weierstrassP_mul_eq_sum_quotientTerm (c : ℂˣ)
    (h : ∀ z ∈ L.lattice, (c : ℂ) * z ∈ M.lattice) :
    ∃ r : Fin (Nat.card (scalarPointHom (c : ℂ) h).ker) → ℂ,
      (∀ i, r i ∈ M.lattice) ∧
      (∀ w, w ∈ M.lattice ↔ ∃! i, w - r i ∈ (c • L).lattice) ∧
      ∀ z, (c : ℂ) * z ∉ M.lattice →
        (∀ i, r i ∉ (c • L).lattice → ℘[L] z / (c : ℂ) ^ 2 - ℘[c • L] (r i) ≠ 0) ∧
        ℘[M] ((c : ℂ) * z) =
          ∑ i, (c • L).quotientXTerm (r i) (℘[L] z / (c : ℂ) ^ 2)
            (℘'[L] z / (c : ℂ) ^ 3) ∧
        ℘'[M] ((c : ℂ) * z) =
          ∑ i, (c • L).quotientYTerm (r i) (℘[L] z / (c : ℂ) ^ 2)
            (℘'[L] z / (c : ℂ) ^ 3) := by
  have hle : (c • L).lattice ≤ M.lattice := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := (L.mem_lattice_smul_iff c).mp hz
    exact h w hw
  rw [natCard_ker_scalarPointHom c h]
  obtain ⟨r, hr, hrep, hf⟩ := exists_weierstrassP_eq_sum_quotientTerm hle
  refine ⟨r, hr, hrep, fun z hz ↦ ?_⟩
  simpa only [weierstrassP_smul, derivWeierstrassP_smul] using hf ((c : ℂ) * z) hz

end PeriodPair
