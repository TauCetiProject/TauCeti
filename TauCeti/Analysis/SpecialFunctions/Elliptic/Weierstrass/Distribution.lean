/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.ScalarMap
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.Overlattice
import TauCeti.GroupTheory.Coset.Basic
import TauCeti.Algebra.Module.ZLattice.Basic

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
algebraize the scalar maps of complex elliptic curves, in the classical form of Vélu’s
isogeny formulas. The scalar-map formula is
`PeriodPair.exists_weierstrassP_mul_eq_sum_quotientTerm`: its number of summands is the
cardinality of the existing scalar map's kernel. The terms can be evaluated both at complex
coordinates and in the algebraic function field; constructing a coordinate pullback is a
separate step.

The lattice-sum identities, including their two-coset special cases, are proved in
`TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.Overlattice`.

## References

* J. Vélu, *Isogénies entre courbes elliptiques*, C. R. Acad. Sci. Paris Sér. A 273
  (1971), 238–241, §2, formula (7).
-/

public noncomputable section

open scoped PeriodPair

namespace PeriodPair

variable {L M : PeriodPair}

/-- The contribution of a kernel representative `t` to the normalized `x`-coordinate of a
lattice quotient. It is a rational expression in the coordinates `x = ℘(z)`,
`d = ℘′(z)`, with coefficients in `ℂ`, and can also be evaluated in a complex function field. -/
def quotientXTerm {F : Type*} [Field F] [Algebra ℂ F]
    (L : PeriodPair) (t : ℂ) (x d : F) : F := by
  classical
  let W := (L.weierstrassCurve.map (algebraMap ℂ F)).toAffine
  exact if t ∈ L.lattice then x else
    W.addX x (algebraMap ℂ F (℘[L] t))
      ((d + algebraMap ℂ F (℘'[L] t)) / (2 * (x - algebraMap ℂ F (℘[L] t)))) -
        algebraMap ℂ F (℘[L] t)

/-- The contribution of a kernel representative `t` to the `℘′`-coordinate of a lattice
quotient. The affine `y`-coordinate of the Weierstrass model is half this coordinate. -/
def quotientDerivTerm {F : Type*} [Field F] [Algebra ℂ F]
    (L : PeriodPair) (t : ℂ) (x d : F) : F := by
  classical
  let W := (L.weierstrassCurve.map (algebraMap ℂ F)).toAffine
  exact if t ∈ L.lattice then d else
    2 * W.addY x (algebraMap ℂ F (℘[L] t)) (d / 2)
      ((d + algebraMap ℂ F (℘'[L] t)) / (2 * (x - algebraMap ℂ F (℘[L] t))))

/-- The zero coset contributes the original `x`-coordinate. -/
@[simp] theorem quotientXTerm_of_mem {F : Type*} [Field F] [Algebra ℂ F]
    (L : PeriodPair) {t : ℂ} (ht : t ∈ L.lattice) (x d : F) :
    L.quotientXTerm t x d = x := by simp [quotientXTerm, ht]

/-- The zero coset contributes the original `℘′`-coordinate. -/
@[simp] theorem quotientDerivTerm_of_mem {F : Type*} [Field F] [Algebra ℂ F]
    (L : PeriodPair) {t : ℂ} (ht : t ∈ L.lattice) (x d : F) :
    L.quotientDerivTerm t x d = d := by simp [quotientDerivTerm, ht]

/-- The contribution of a nonidentity kernel representative to the normalized `x`-coordinate. -/
theorem quotientXTerm_of_notMem {F : Type*} [Field F] [Algebra ℂ F]
    (L : PeriodPair) {t : ℂ} (ht : t ∉ L.lattice) (x d : F) :
    L.quotientXTerm t x d =
      ((d + algebraMap ℂ F (℘'[L] t)) / (x - algebraMap ℂ F (℘[L] t))) ^ 2 / 4 -
        x - 2 * algebraMap ℂ F (℘[L] t) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap ℂ F).injective
  simp [quotientXTerm, ht, WeierstrassCurve.Affine.addX, WeierstrassCurve.map,
    div_eq_mul_inv, mul_inv_rev]
  ring

/-- The contribution of a nonidentity kernel representative to the `℘′`-coordinate. -/
theorem quotientDerivTerm_of_notMem {F : Type*} [Field F] [Algebra ℂ F]
    (L : PeriodPair) {t : ℂ} (ht : t ∉ L.lattice) (x d : F) :
    L.quotientDerivTerm t x d =
      -((d + algebraMap ℂ F (℘'[L] t)) / (x - algebraMap ℂ F (℘[L] t))) *
        (((d + algebraMap ℂ F (℘'[L] t)) / (x - algebraMap ℂ F (℘[L] t))) ^ 2 / 4 -
          2 * x - algebraMap ℂ F (℘[L] t)) - d := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap ℂ F).injective
  simp [quotientDerivTerm, ht, WeierstrassCurve.Affine.addY,
    WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.addX,
    WeierstrassCurve.Affine.negY, WeierstrassCurve.map, div_eq_mul_inv, mul_inv_rev]
  ring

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

/-- A representative in the zero coset evaluates to the normalized translate of `℘`. -/
theorem quotientXTerm_eq_of_mem {z t : ℂ} (ht : t ∈ L.lattice) :
    L.quotientXTerm t (℘[L] z) (℘'[L] z) = ℘[L] (z - t) - ℘[L] (-t) := by
  rw [quotientXTerm_of_mem L ht, L.weierstrassP_sub_coe z ⟨t, ht⟩,
    L.weierstrassP_coe ⟨-t, neg_mem ht⟩, sub_zero]

/-- A representative in the zero coset evaluates to the translate of `℘′`. -/
theorem quotientDerivTerm_eq_of_mem {z t : ℂ} (ht : t ∈ L.lattice) :
    L.quotientDerivTerm t (℘[L] z) (℘'[L] z) = ℘'[L] (z - t) := by
  rw [quotientDerivTerm_of_mem L ht, L.derivWeierstrassP_sub_coe z ⟨t, ht⟩]

/-- Away from the secant denominator, the normalized term evaluates to the difference of
`℘`-values. No larger lattice is required. -/
theorem quotientXTerm_eq {z t : ℂ} (hz : z ∉ L.lattice)
    (hne : ℘[L] z ≠ ℘[L] t) :
    L.quotientXTerm t (℘[L] z) (℘'[L] z) = ℘[L] (z - t) - ℘[L] (-t) := by
  by_cases ht : t ∈ L.lattice
  · exact quotientXTerm_eq_of_mem ht
  have ha := L.weierstrassP_add hz (neg_mem_iff.not.mpr ht) (by simpa using hne)
  rw [← sub_eq_add_neg, weierstrassP_neg, derivWeierstrassP_neg] at ha
  simp only [quotientXTerm_of_notMem L ht, Algebra.algebraMap_self, RingHom.id_apply,
    weierstrassP_neg, ha]
  ring

/-- Away from the secant denominator, the derivative term evaluates to the translated `℘′`.
No larger lattice is required. -/
theorem quotientDerivTerm_eq {z t : ℂ} (hz : z ∉ L.lattice)
    (hne : ℘[L] z ≠ ℘[L] t) :
    L.quotientDerivTerm t (℘[L] z) (℘'[L] z) = ℘'[L] (z - t) := by
  by_cases ht : t ∈ L.lattice
  · exact quotientDerivTerm_eq_of_mem ht
  have ha := L.derivWeierstrassP_add hz (neg_mem_iff.not.mpr ht) (by simpa using hne)
  simp only [← sub_eq_add_neg, weierstrassP_neg, derivWeierstrassP_neg] at ha
  rw [quotientDerivTerm_of_notMem L ht, ha,
    ← eq_sub_iff_add_eq.mp (quotientXTerm_eq hz hne)]
  simp only [quotientXTerm_of_notMem L ht, Algebra.algebraMap_self, RingHom.id_apply,
    weierstrassP_neg]
  ring

/-- Evaluate both quotient terms off the larger lattice, using its membership to rule out
vanishing secant denominators. -/
private lemma quotientTerms_eq_of_mem_overlattice (h : L.lattice ≤ M.lattice) {z t : ℂ}
    (hz : z ∉ M.lattice) (ht : t ∈ M.lattice) :
    L.quotientXTerm t (℘[L] z) (℘'[L] z) = ℘[L] (z - t) - ℘[L] (-t) ∧
      L.quotientDerivTerm t (℘[L] z) (℘'[L] z) = ℘'[L] (z - t) := by
  by_cases htL : t ∈ L.lattice
  · exact ⟨quotientXTerm_eq_of_mem htL, quotientDerivTerm_eq_of_mem htL⟩
  · have hzL : z ∉ L.lattice := fun hzL ↦ hz (h hzL)
    have hne := weierstrassP_ne_of_mem_overlattice h hz ht htL
    exact ⟨quotientXTerm_eq hzL hne, quotientDerivTerm_eq hzL hne⟩

/-- **Finite rational coordinates of a lattice quotient.** There are `[Λ′ : Λ]` kernel
representatives whose rational translation terms give both coordinates of the quotient map,
for every argument outside the kernel. The denominators of all nonidentity terms are nonzero. -/
theorem exists_weierstrassP_eq_sum_quotientTerm (h : L.lattice ≤ M.lattice) :
    ∃ r : Fin (L.lattice.toAddSubgroup.relIndex M.lattice.toAddSubgroup) → ℂ,
      (∀ i, r i ∈ M.lattice) ∧
      (∀ w, w ∈ M.lattice ↔ ∃! i, w - r i ∈ L.lattice) ∧ ∀ z ∉ M.lattice,
        (∀ i, r i ∉ L.lattice → ℘[L] z - ℘[L] (r i) ≠ 0) ∧
        ℘[M] z = ∑ i, L.quotientXTerm (r i) (℘[L] z) (℘'[L] z) ∧
        ℘'[M] z = ∑ i, L.quotientDerivTerm (r i) (℘[L] z) (℘'[L] z) := by
  let H := L.lattice.toAddSubgroup.addSubgroupOf M.lattice.toAddSubgroup
  let Q := M.lattice.toAddSubgroup ⧸ H
  let : NeZero (L.lattice.toAddSubgroup.relIndex M.lattice.toAddSubgroup) :=
    ⟨IsZLattice.relIndex_ne_zero_of_le ℝ h⟩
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
    simp only [tsum_fintype, (quotientTerms_eq_of_mem_overlattice h hz (e.symm _).out.property).1]
  · rw [derivWeierstrassP_eq_tsum_quotient h z, ← e.symm.tsum_eq]
    simp only [tsum_fintype, (quotientTerms_eq_of_mem_overlattice h hz (e.symm _).out.property).2]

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
          ∑ i, (c • L).quotientDerivTerm (r i) (℘[L] z / (c : ℂ) ^ 2)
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
