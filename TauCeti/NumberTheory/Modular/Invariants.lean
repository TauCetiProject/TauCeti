/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Projective
public import TauCeti.NumberTheory.Modular.CosetTriple
public import TauCeti.NumberTheory.ModularForms.Cusps.Basic

/-!
# Cusp widths, elliptic points and the genus of a subgroup of `PSL(2, ℤ)`

Let `Γ' ≤ PSL(2, ℤ)` have a coset numbering `e : PSL(2, ℤ) ⧸ Γ' ≃ Fin n`, with modular triple
`(σ0, σ1, σinf) = (ρ U, ρ S, ρ T)` (`TauCeti.ModularGroup.modularTriple`). The invariants of the
modular curve of `Γ'` are read off these permutations:

* the **cusp widths** `TauCeti.ModularGroup.cuspWidths Γ' e` are the cycle lengths of `σinf`,
  fixed points included, so they sum to the index `n`, and the **number of cusps**
  `TauCeti.ModularGroup.cuspCount Γ' e` is the number of cycles of `σinf`;
* the numbers of **elliptic points** of periods two and three,
  `TauCeti.ModularGroup.ellipticTwo Γ' e` and `TauCeti.ModularGroup.ellipticThree Γ' e`, are the
  numbers of fixed points of `σ1` and `σ0`;
* the **genus** is `(modularTriple Γ' e).genus`, defined from the Euler characteristic
  `χ = #cycles(σ0) + #cycles(σ1) + #cycles(σinf) - n` by `χ = 2 - 2g`. It is a combinatorial
  number, and nothing in this file refers to a surface; that it is the genus of the compactified
  modular curve of `Γ'` is `TauCeti.ModularGroup.genus_modularTriple_eq_genus_compactifiedQuotient`,
  in `TauCeti.NumberTheory.Modular.Genus`.

All four are unchanged under renumbering the cosets and under conjugating `Γ'`, because Millington's
theorem (`TauCeti.ModularGroup.millington`) makes the corresponding modular triples isomorphic.
Since `σ1 ^ 2 = 1` and `σ0 ^ 3 = 1`, the non-fixed points of `σ1` and `σ0` fall into cycles of
lengths two and three. Counting cycles this way turns the Euler characteristic into the
**genus formula** `12 g + 3 ε₂ + 4 ε₃ + 6 ε∞ = 12 + n`, the combinatorial form of Diamond–Shurman's
Theorem 3.1.1.

The cycle of `σinf` through the coset of `σ⁻¹` (for `σ ∈ SL(2, ℤ)`) has length the integer
width at `∞` of the conjugate `σ⁻¹ (±Γ') σ` of the lift `±Γ' = Γ'.liftSL`, that is, the width of
the cusp `σ ∞` of `Γ'`.

The **invariant vector** `TauCeti.ModularGroup.invariantVector Γ' e = (n, g, ε₂, ε₃, widths)`
collects these numbers. Besides renumbering and conjugation, it is unchanged by two further
operations:

* the **mirror** `J Γ' J⁻¹`, `J = diag(-1, 1)`, whose modular triple is the mirror
  `(σ1 σ0⁻¹ σ1⁻¹, σ1⁻¹, σinf⁻¹)` of that of `Γ'` (`TauCeti.ModularGroup.conjJAut`);
* the **opposite coset convention**, which numbers the right cosets `Γ' g` and lets `S`, `R = S T`
  and `T` act on the right, as the rows `(permS, permR, permT)` of the LMFDB's tables of
  noncongruence subgroups do: the cusp widths are the cycle lengths of the right action of `T`, the
  elliptic points the right cosets fixed by `S` and by `R`, and the Euler characteristic the number
  of cycles of the three right actions less `n`.

The vector does not determine the conjugacy class. The triple
`TauCeti.ModularGroup.indexSevenTriple`, with `σ1 = (1 2)(3 4)(5 6)` and `σinf = (0 2 1 4 6 3)`,
defines subgroups of index `7` with vector `(7, 0, 1, 1, {6, 1})`. Their mirrors have the same
vector but are not conjugate to them: the word `T³ S T⁻² S T² S` acts trivially on the cosets of
one and not of the other.

## Main results

* `TauCeti.ModularGroup.sum_cuspWidths`, `TauCeti.ModularGroup.card_cuspWidths`: the widths sum
  to the index and there are `cuspCount` of them.
* `TauCeti.ModularGroup.minimalPeriod_permT_eq_integerCuspWidth`: the length of the cycle of
  `σinf` through the coset of `σ⁻¹` is the integer width of `σ⁻¹ (±Γ') σ` at `∞`.
* `TauCeti.ModularGroup.mem_cuspWidths_iff`: the cusp widths are exactly these widths, for
  `σ ∈ SL(2, ℤ)`.
* `TauCeti.ModularGroup.cuspWidths_eq_of_equivalent` and its companions for `cuspCount`,
  `ellipticTwo` and `ellipticThree`: the invariants depend only on the isomorphism class of the
  modular triple, hence not on the coset numbering (`TauCeti.ModularGroup.cuspWidths_congr`, …)
  and only on the conjugacy class of `Γ'` (`TauCeti.ModularGroup.cuspWidths_conjAct_smul`, …).
* `TauCeti.ModularGroup.ellipticTwo_modEq`, `TauCeti.ModularGroup.ellipticThree_modEq`:
  `ε₂ ≡ n (mod 2)` and `ε₃ ≡ n (mod 3)`.
* `TauCeti.ModularGroup.genus_formula`: `12 g + 3 ε₂ + 4 ε₃ + 6 ε∞ = 12 + n`.
* `TauCeti.ModularGroup.genus_modularTriple_eq_zero_iff`,
  `TauCeti.ModularGroup.six_dvd_of_ellipticTwo_eq_zero_of_ellipticThree_eq_zero`,
  `TauCeti.ModularGroup.six_le_of_genus_modularTriple_pos`: the genus vanishes exactly when
  `3 ε₂ + 4 ε₃ + 6 ε∞ = 12 + n`; without elliptic points `6 ∣ n`; and positive genus forces
  `n ≥ 6`.
* `TauCeti.ModularGroup.cuspWidths_map_conjJAut` and its companions for `cuspCount`,
  `ellipticTwo`, `ellipticThree` and the genus: the invariants of the mirror subgroup.
* `TauCeti.ModularGroup.cuspWidths_eq_fullCycleType_rightCoset`,
  `TauCeti.ModularGroup.cuspCount_eq_orbitCount_rightCoset`,
  `TauCeti.ModularGroup.ellipticTwo_eq_card_rightCoset`,
  `TauCeti.ModularGroup.ellipticThree_eq_card_rightCoset`,
  `TauCeti.ModularGroup.eulerChar_modularTriple_eq_rightCoset`: the invariants in the opposite
  coset convention.
* `TauCeti.ModularGroup.invariantVector_congr`,
  `TauCeti.ModularGroup.invariantVector_conjAct_smul`,
  `TauCeti.ModularGroup.invariantVector_map_conjJAut`: the invariant vector is independent of the
  numbering, a conjugacy invariant and a mirror invariant.
* `TauCeti.ModularGroup.exists_invariantVector_eq_not_exists_conjAct_smul_eq_map_conjJAut`: a
  subgroup of index `7` not conjugate to its mirror, with which it shares the invariant vector
  `(7, 0, 1, 1, {6, 1})`.

## References

* F. Diamond and J. Shurman, *A First Course in Modular Forms*, Graduate Texts in Mathematics 228,
  Springer 2005, Theorem 3.1.1 and §§3.7–3.8.
* G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Princeton
  University Press 1971, §1.6 and Proposition 1.40.
* C. Kurth and L. Long, *Computations with finite index subgroups of `PSL₂(ℤ)` using Farey
  symbols*, in *Advances in Algebra and Combinatorics*, World Scientific (2008), 225–242,
  arXiv:0710.1835 (the coset permutations and the invariants they determine).
* D. Berghaus, H. Monien and D. Radchenko, *A database of modular forms on noncongruence
  subgroups*, arXiv:2301.02135, §2, equation (2.5) (the source of the LMFDB's `noncong` rows
  `(permS, permR, permT)`, and of the subgroups of index `7`).
* D. Berghaus, H. Monien and D. Radchenko, *On the computation of modular forms on noncongruence
  subgroups*, Math. Comp. (2024), arXiv:2207.13365, §2 (the right-coset convention of these
  rows).
-/

open Equiv Matrix Matrix.SpecialLinearGroup
open scoped MatrixGroups Pointwise Finset

public section

namespace TauCeti.ModularGroup

open _root_.ModularGroup PermutationTriple

variable {n : ℕ}

/-! ### The invariants -/

/-- **The cusp widths** of `Γ'`: the cycle lengths of `permT Γ' e = (modularTriple Γ' e).σinf`,
with one part `1` for each fixed point. -/
noncomputable def cuspWidths (Γ' : Subgroup PSL(2, ℤ)) (e : PSL(2, ℤ) ⧸ Γ' ≃ Fin n) :
    Multiset ℕ :=
  (permT Γ' e).fullCycleType

/-- **The number of cusps** of `Γ'`: the number of cycles of `permT Γ' e`, fixed points
included. -/
noncomputable def cuspCount (Γ' : Subgroup PSL(2, ℤ)) (e : PSL(2, ℤ) ⧸ Γ' ≃ Fin n) : ℕ :=
  orbitCount (permT Γ' e)

/-- **The number of elliptic points of period two** of `Γ'`: the number of cosets fixed by
`permS Γ' e`, the permutation of `S`. -/
noncomputable def ellipticTwo (Γ' : Subgroup PSL(2, ℤ)) (e : PSL(2, ℤ) ⧸ Γ' ≃ Fin n) : ℕ :=
  #{i | permS Γ' e i = i}

/-- **The number of elliptic points of period three** of `Γ'`: the number of cosets fixed by
`(modularTriple Γ' e).σ0`, the permutation of `U = S T⁻¹`. -/
noncomputable def ellipticThree (Γ' : Subgroup PSL(2, ℤ)) (e : PSL(2, ℤ) ⧸ Γ' ≃ Fin n) : ℕ :=
  #{i | (modularTriple Γ' e).σ0 i = i}

variable (Γ' : Subgroup PSL(2, ℤ)) (e : PSL(2, ℤ) ⧸ Γ' ≃ Fin n)

theorem cuspWidths_def : cuspWidths Γ' e = (permT Γ' e).fullCycleType := (rfl)

theorem cuspCount_def : cuspCount Γ' e = orbitCount (permT Γ' e) := (rfl)

theorem ellipticTwo_def : ellipticTwo Γ' e = #{i | permS Γ' e i = i} := (rfl)

theorem ellipticThree_def : ellipticThree Γ' e = #{i | (modularTriple Γ' e).σ0 i = i} := (rfl)

/-- The cusp widths sum to the index `n`. -/
@[simp]
theorem sum_cuspWidths : (cuspWidths Γ' e).sum = n := by
  rw [cuspWidths, Perm.sum_fullCycleType, Fintype.card_fin]

/-- There are as many cusp widths as cusps. -/
@[simp]
theorem card_cuspWidths : Multiset.card (cuspWidths Γ' e) = cuspCount Γ' e := by
  rw [cuspWidths, cuspCount, Perm.fullCycleType_def, Perm.orbitCount_eq_card_parts_partition]

/-- Every cusp width is positive. -/
theorem pos_of_mem_cuspWidths {w : ℕ} (hw : w ∈ cuspWidths Γ' e) : 0 < w :=
  Perm.pos_of_mem_fullCycleType hw

/-- The number of elliptic points of period two is the number of parts `1` of the full cycle
type of `permS Γ' e`. -/
theorem ellipticTwo_eq_count_fullCycleType :
    ellipticTwo Γ' e = (permS Γ' e).fullCycleType.count 1 := by
  rw [ellipticTwo, Perm.count_one_fullCycleType_eq_card_filter]

/-- The number of elliptic points of period three is the number of parts `1` of the full cycle
type of `(modularTriple Γ' e).σ0`. -/
theorem ellipticThree_eq_count_fullCycleType :
    ellipticThree Γ' e = (modularTriple Γ' e).σ0.fullCycleType.count 1 := by
  rw [ellipticThree, Perm.count_one_fullCycleType_eq_card_filter]

/-- The number of elliptic points of period three is the number of cosets fixed by
`permR Γ' e`, the permutation of `R = S T`, which is conjugate to the inverse of `σ0`. -/
theorem ellipticThree_eq_card_permR : ellipticThree Γ' e = #{i | permR Γ' e i = i} := by
  rw [ellipticThree_eq_count_fullCycleType, ← Perm.count_one_fullCycleType_eq_card_filter,
    fullCycleType_permR]

/-! ### The width of a cusp -/

/-- `permT Γ' e ^ j` fixes the coset of `g` exactly when `g⁻¹ Tʲ g ∈ Γ'`. -/
theorem permT_pow_apply_eq_iff (g : PSL(2, ℤ)) (j : ℕ) :
    (permT Γ' e ^ j) (e g) = e g ↔ g⁻¹ * (T : PSL(2, ℤ)) ^ j * g ∈ Γ' := by
  simp only [permT, modularTriple_σinf, ← map_pow, Equiv.permutationRepresentation_apply,
    e.symm_apply_apply, e.apply_eq_iff_eq, MulAction.Quotient.smul_mk, smul_eq_mul]
  rw [QuotientGroup.eq, ← inv_mem_iff]
  group

/-- The image of `γ ∈ SL(2, ℤ)` in `GL(2, ℝ)` lies in the conjugate `σ⁻¹ (±Γ') σ` of the lift
`±Γ' = Γ'.liftSL` exactly when the image of `σ γ σ⁻¹` in `PSL(2, ℤ)` lies in `Γ'`. -/
theorem mapGL_mem_map_conjAct_liftSL_iff (σ γ : SL(2, ℤ)) :
    mapGL ℝ γ ∈ (ConjAct.toConjAct σ⁻¹ • Γ'.liftSL).map (mapGL ℝ) ↔
      ((σ * γ * σ⁻¹ : SL(2, ℤ)) : PSL(2, ℤ)) ∈ Γ' := by
  rw [_root_.Subgroup.mem_map_iff_mem mapGL_injective,
    _root_.Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← ConjAct.toConjAct_inv,
    ConjAct.toConjAct_smul, _root_.Subgroup.mem_liftSL, inv_inv]

/-- **The width of the cusp `σ ∞`.** For `σ ∈ SL(2, ℤ)`, the cycle of `permT Γ' e` through the
coset of `σ⁻¹` has length the integer width at `∞` of the conjugate `σ⁻¹ (±Γ') σ` of the lift
`±Γ' = Γ'.liftSL`: both are the least `m > 0` with `σ Tᵐ σ⁻¹ ∈ ±Γ'`. -/
theorem minimalPeriod_permT_eq_integerCuspWidth (σ : SL(2, ℤ)) :
    Function.minimalPeriod (permT Γ' e) (e ((σ⁻¹ : SL(2, ℤ)) : PSL(2, ℤ))) =
      TauCeti.Subgroup.integerCuspWidth
        ((ConjAct.toConjAct σ⁻¹ • Γ'.liftSL).map (mapGL ℝ)) := by
  refine Nat.dvd_right_iff_eq.mp fun j ↦ ?_
  rw [← Function.isPeriodicPt_iff_minimalPeriod_dvd, ← TauCeti.Subgroup.T_pow_mem_iff,
    coe_GL_eq_mapGL, ← map_pow, mapGL_mem_map_conjAct_liftSL_iff]
  simp only [Function.IsPeriodicPt, Function.IsFixedPt, Perm.iterate_eq_pow,
    permT_pow_apply_eq_iff]
  simp

/-- **The width at `∞`.** The cycle of `permT Γ' e` through the base coset has length the integer
width at `∞` of the lift `±Γ' = Γ'.liftSL`. -/
theorem minimalPeriod_permT_one_eq_integerCuspWidth :
    Function.minimalPeriod (permT Γ' e) (e ((1 : PSL(2, ℤ)) : PSL(2, ℤ) ⧸ Γ')) =
      TauCeti.Subgroup.integerCuspWidth (Γ'.liftSL.map (mapGL ℝ)) := by
  simpa using minimalPeriod_permT_eq_integerCuspWidth Γ' e 1

/-- The cusp widths are exactly the widths at `∞` of the conjugates `σ⁻¹ (±Γ') σ`, the widths of
the cusps `σ ∞`. -/
theorem mem_cuspWidths_iff {w : ℕ} :
    w ∈ cuspWidths Γ' e ↔ ∃ σ : SL(2, ℤ),
      TauCeti.Subgroup.integerCuspWidth ((ConjAct.toConjAct σ⁻¹ • Γ'.liftSL).map (mapGL ℝ)) =
        w := by
  simp_rw [← minimalPeriod_permT_eq_integerCuspWidth Γ' e, cuspWidths,
    Perm.mem_fullCycleType_iff]
  refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun ⟨σ, hσ⟩ ↦ ⟨_, hσ⟩⟩
  obtain ⟨q, rfl⟩ := e.surjective i
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective g
  exact ⟨σ⁻¹, by rwa [inv_inv]⟩

/-- The width at `∞` of each conjugate `σ⁻¹ (±Γ') σ`, the width of the cusp `σ ∞`, is one of the
cusp widths. -/
theorem integerCuspWidth_mem_cuspWidths (σ : SL(2, ℤ)) :
    TauCeti.Subgroup.integerCuspWidth ((ConjAct.toConjAct σ⁻¹ • Γ'.liftSL).map (mapGL ℝ)) ∈
      cuspWidths Γ' e :=
  (mem_cuspWidths_iff Γ' e).mpr ⟨σ, rfl⟩

/-! ### The full modular group -/

section Top

variable (e : PSL(2, ℤ) ⧸ (⊤ : Subgroup PSL(2, ℤ)) ≃ Fin 1)

/-- The full modular group has a single cusp, of width one. -/
@[simp]
theorem cuspWidths_top : cuspWidths ⊤ e = {1} := by
  rw [cuspWidths, permT, modularTriple_top]
  simp

/-- The full modular group has one cusp. -/
@[simp]
theorem cuspCount_top : cuspCount ⊤ e = 1 := by
  rw [← card_cuspWidths, cuspWidths_top, Multiset.card_singleton]

/-- The full modular group has one elliptic point of period two, the orbit of `i`. -/
@[simp]
theorem ellipticTwo_top : ellipticTwo ⊤ e = 1 := by
  simp [ellipticTwo]

/-- The full modular group has one elliptic point of period three, the orbit of `e^{πi/3}`. -/
@[simp]
theorem ellipticThree_top : ellipticThree ⊤ e = 1 := by
  simp [ellipticThree]

end Top

/-! ### Invariance -/

section Invariance

variable {Γ₁ Γ₂ : Subgroup PSL(2, ℤ)} {e₁ : PSL(2, ℤ) ⧸ Γ₁ ≃ Fin n} {e₂ : PSL(2, ℤ) ⧸ Γ₂ ≃ Fin n}

/-- Isomorphic modular triples have the same cusp widths. -/
theorem cuspWidths_eq_of_equivalent
    (h : (modularTriple Γ₁ e₁).Equivalent (modularTriple Γ₂ e₂)) :
    cuspWidths Γ₁ e₁ = cuspWidths Γ₂ e₂ := by
  rw [cuspWidths, cuspWidths, permT, permT, fullCycleType_σinf_eq_of_equivalent h]

/-- Isomorphic modular triples have the same number of cusps. -/
theorem cuspCount_eq_of_equivalent
    (h : (modularTriple Γ₁ e₁).Equivalent (modularTriple Γ₂ e₂)) :
    cuspCount Γ₁ e₁ = cuspCount Γ₂ e₂ := by
  rw [← card_cuspWidths, ← card_cuspWidths, cuspWidths_eq_of_equivalent h]

/-- Isomorphic modular triples have the same number of elliptic points of period two. -/
theorem ellipticTwo_eq_of_equivalent
    (h : (modularTriple Γ₁ e₁).Equivalent (modularTriple Γ₂ e₂)) :
    ellipticTwo Γ₁ e₁ = ellipticTwo Γ₂ e₂ := by
  rw [ellipticTwo_eq_count_fullCycleType, ellipticTwo_eq_count_fullCycleType, permS, permS,
    fullCycleType_σ1_eq_of_equivalent h]

/-- Isomorphic modular triples have the same number of elliptic points of period three. -/
theorem ellipticThree_eq_of_equivalent
    (h : (modularTriple Γ₁ e₁).Equivalent (modularTriple Γ₂ e₂)) :
    ellipticThree Γ₁ e₁ = ellipticThree Γ₂ e₂ := by
  rw [ellipticThree_eq_count_fullCycleType, ellipticThree_eq_count_fullCycleType,
    fullCycleType_σ0_eq_of_equivalent h]

/-- The cusp widths do not depend on the coset numbering. -/
theorem cuspWidths_congr (e e' : PSL(2, ℤ) ⧸ Γ' ≃ Fin n) : cuspWidths Γ' e = cuspWidths Γ' e' :=
  cuspWidths_eq_of_equivalent (equivalent_modularTriple Γ' e e')

/-- The number of cusps does not depend on the coset numbering. -/
theorem cuspCount_congr (e e' : PSL(2, ℤ) ⧸ Γ' ≃ Fin n) : cuspCount Γ' e = cuspCount Γ' e' :=
  cuspCount_eq_of_equivalent (equivalent_modularTriple Γ' e e')

/-- The number of elliptic points of period two does not depend on the coset numbering. -/
theorem ellipticTwo_congr (e e' : PSL(2, ℤ) ⧸ Γ' ≃ Fin n) :
    ellipticTwo Γ' e = ellipticTwo Γ' e' :=
  ellipticTwo_eq_of_equivalent (equivalent_modularTriple Γ' e e')

/-- The number of elliptic points of period three does not depend on the coset numbering. -/
theorem ellipticThree_congr (e e' : PSL(2, ℤ) ⧸ Γ' ≃ Fin n) :
    ellipticThree Γ' e = ellipticThree Γ' e' :=
  ellipticThree_eq_of_equivalent (equivalent_modularTriple Γ' e e')

end Invariance

section Conjugation

variable (g : ConjAct PSL(2, ℤ)) (e' : PSL(2, ℤ) ⧸ g • Γ' ≃ Fin n)

/-- Conjugate subgroups have the same cusp widths, for any coset numberings. -/
theorem cuspWidths_conjAct_smul : cuspWidths (g • Γ') e' = cuspWidths Γ' e :=
  cuspWidths_eq_of_equivalent ((millington e' e).mpr ⟨g⁻¹, inv_smul_smul g Γ'⟩)

/-- Conjugate subgroups have the same number of cusps, for any coset numberings. -/
theorem cuspCount_conjAct_smul : cuspCount (g • Γ') e' = cuspCount Γ' e :=
  cuspCount_eq_of_equivalent ((millington e' e).mpr ⟨g⁻¹, inv_smul_smul g Γ'⟩)

/-- Conjugate subgroups have the same number of elliptic points of period two. -/
theorem ellipticTwo_conjAct_smul : ellipticTwo (g • Γ') e' = ellipticTwo Γ' e :=
  ellipticTwo_eq_of_equivalent ((millington e' e).mpr ⟨g⁻¹, inv_smul_smul g Γ'⟩)

/-- Conjugate subgroups have the same number of elliptic points of period three. -/
theorem ellipticThree_conjAct_smul : ellipticThree (g • Γ') e' = ellipticThree Γ' e :=
  ellipticThree_eq_of_equivalent ((millington e' e).mpr ⟨g⁻¹, inv_smul_smul g Γ'⟩)

end Conjugation

/-! ### Cycle counts of `σ1` and `σ0` and the genus formula -/

/-- `permS Γ' e` is an involution, so it has `(n + ε₂) / 2` cycles. -/
theorem two_mul_orbitCount_permS : 2 * orbitCount (permS Γ' e) = n + ellipticTwo Γ' e := by
  have := Perm.mul_orbitCount_of_pow_prime_eq_one (p := 2) (modularTriple_σ1_sq Γ' e)
  rwa [Fintype.card_fin, Nat.add_one_sub_one, one_mul] at this

/-- `(modularTriple Γ' e).σ0` has order dividing three, so it has `(n + 2 ε₃) / 3` cycles. -/
theorem three_mul_orbitCount_σ0 :
    3 * orbitCount (modularTriple Γ' e).σ0 = n + 2 * ellipticThree Γ' e := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have := Perm.mul_orbitCount_of_pow_prime_eq_one (p := 3) (modularTriple_σ0_pow_three Γ' e)
  rwa [Fintype.card_fin] at this

/-- The number of elliptic points of period two is congruent to the index modulo `2`. -/
theorem ellipticTwo_modEq : ellipticTwo Γ' e ≡ n [MOD 2] := by
  have h := two_mul_orbitCount_permS Γ' e
  rw [Nat.ModEq]
  omega

/-- The number of elliptic points of period three is congruent to the index modulo `3`. -/
theorem ellipticThree_modEq : ellipticThree Γ' e ≡ n [MOD 3] := by
  have h := three_mul_orbitCount_σ0 Γ' e
  rw [Nat.ModEq]
  omega

/-- **The genus formula.** The genus `g` of the modular triple of `Γ'`, its numbers `ε₂`, `ε₃` of
elliptic points of periods two and three, and its number `ε∞` of cusps satisfy
`12 g + 3 ε₂ + 4 ε₃ + 6 ε∞ = 12 + n`, where `n` is the index. All five numbers are counted from the
permutations. For the genus of the modular curve as a surface the formula is
`Subgroup.twelve_mul_genus_compactifiedQuotient_map_sl2zToPSL2R_add`. -/
theorem genus_formula :
    12 * (modularTriple Γ' e).genus + 3 * ellipticTwo Γ' e + 4 * ellipticThree Γ' e +
      6 * cuspCount Γ' e = 12 + n := by
  have hg := (isConnected_modularTriple Γ' e).two_sub_two_mul_genus
  have h2 := two_mul_orbitCount_permS Γ' e
  have h3 := three_mul_orbitCount_σ0 Γ' e
  rw [eulerChar_def] at hg
  rw [permS] at h2
  rw [cuspCount_def, permT]
  omega

/-- The genus of the modular triple of `Γ'` vanishes exactly when `3 ε₂ + 4 ε₃ + 6 ε∞ = 12 + n`.
This genus is that of the compactified modular curve of `Γ'`, by
`TauCeti.ModularGroup.genus_modularTriple_eq_genus_compactifiedQuotient`. -/
theorem genus_modularTriple_eq_zero_iff :
    (modularTriple Γ' e).genus = 0 ↔
      3 * ellipticTwo Γ' e + 4 * ellipticThree Γ' e + 6 * cuspCount Γ' e = 12 + n := by
  have := genus_formula Γ' e
  omega

/-- Without elliptic points, as for a torsion-free `Γ'`, the index is divisible by `6`: it is
`6 (2 g - 2 + ε∞)`. -/
theorem six_dvd_of_ellipticTwo_eq_zero_of_ellipticThree_eq_zero (h2 : ellipticTwo Γ' e = 0)
    (h3 : ellipticThree Γ' e = 0) : 6 ∣ n := by
  have := genus_formula Γ' e
  omega

/-- A subgroup of positive genus has index at least `6`. -/
theorem six_le_of_genus_modularTriple_pos (h : 0 < (modularTriple Γ' e).genus) : 6 ≤ n := by
  have hg := genus_formula Γ' e
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp
    (Nat.pos_of_ne_zero (isConnected_modularTriple Γ' e).ne_zero)
  have hc : 0 < cuspCount Γ' e := by
    rw [cuspCount_def]
    exact (permT Γ' e).orbitCount_pos
  omega

/-! ### The mirror -/

section Mirror

variable (e' : PSL(2, ℤ) ⧸ Γ'.map (conjJAut : PSL(2, ℤ) →* PSL(2, ℤ)) ≃ Fin n)

/-- The mirror `J Γ' J⁻¹` of `Γ'`, for `J = diag(-1, 1)`, has the same cusp widths as `Γ'`. -/
theorem cuspWidths_map_conjJAut :
    cuspWidths (Γ'.map (conjJAut : PSL(2, ℤ) →* PSL(2, ℤ))) e' = cuspWidths Γ' e := by
  rw [cuspWidths, cuspWidths, permT, permT,
    fullCycleType_σinf_eq_of_equivalent (equivalent_mirror_modularTriple Γ' e e'), mirror_σinf,
    Perm.fullCycleType_inv]

/-- The mirror of `Γ'` has as many cusps as `Γ'`. -/
theorem cuspCount_map_conjJAut :
    cuspCount (Γ'.map (conjJAut : PSL(2, ℤ) →* PSL(2, ℤ))) e' = cuspCount Γ' e := by
  rw [← card_cuspWidths, ← card_cuspWidths, cuspWidths_map_conjJAut]

/-- The mirror of `Γ'` has as many elliptic points of period two as `Γ'`. -/
theorem ellipticTwo_map_conjJAut :
    ellipticTwo (Γ'.map (conjJAut : PSL(2, ℤ) →* PSL(2, ℤ))) e' = ellipticTwo Γ' e := by
  rw [ellipticTwo_eq_count_fullCycleType, ellipticTwo_eq_count_fullCycleType, permS, permS,
    fullCycleType_σ1_eq_of_equivalent (equivalent_mirror_modularTriple Γ' e e'), mirror_σ1,
    Perm.fullCycleType_inv]

/-- The mirror of `Γ'` has as many elliptic points of period three as `Γ'`. -/
theorem ellipticThree_map_conjJAut :
    ellipticThree (Γ'.map (conjJAut : PSL(2, ℤ) →* PSL(2, ℤ))) e' = ellipticThree Γ' e := by
  rw [ellipticThree_eq_count_fullCycleType, ellipticThree_eq_count_fullCycleType,
    fullCycleType_σ0_eq_of_equivalent (equivalent_mirror_modularTriple Γ' e e'), mirror_σ0,
    Perm.fullCycleType_conj, Perm.fullCycleType_inv]

/-- The mirror of `Γ'` has the same genus as `Γ'`. -/
theorem genus_modularTriple_map_conjJAut :
    (modularTriple (Γ'.map (conjJAut : PSL(2, ℤ) →* PSL(2, ℤ))) e').genus =
      (modularTriple Γ' e).genus := by
  rw [genus_eq_of_equivalent (equivalent_mirror_modularTriple Γ' e e'), genus_mirror]

end Mirror

/-! ### The opposite coset convention -/

section OppositeConvention

variable (eR : PSL(2, ℤ)ᵐᵒᵖ ⧸ Γ'.op ≃ Fin n)

/-- **Cusp widths in the opposite convention.** For a numbering `eR` of the right cosets `Γ' g`,
the cusp widths are the cycle lengths of the right action of `T`. -/
theorem cuspWidths_eq_fullCycleType_rightCoset :
    cuspWidths Γ' e =
      (eR.permutationRepresentation (MulOpposite.op (T : PSL(2, ℤ)))).fullCycleType := by
  rw [cuspWidths_congr Γ' e (Γ'.quotientEquivOp.trans eR), cuspWidths, permT, modularTriple_σinf,
    Equiv.permutationRepresentation_quotientEquivOp_trans_apply, Perm.fullCycleType_inv]

/-- **Cusps in the opposite convention.** The number of cusps is the number of cycles of the right
action of `T` on right cosets. -/
theorem cuspCount_eq_orbitCount_rightCoset :
    cuspCount Γ' e =
      orbitCount (eR.permutationRepresentation (MulOpposite.op (T : PSL(2, ℤ)))) := by
  rw [← card_cuspWidths, cuspWidths_eq_fullCycleType_rightCoset Γ' e eR, Perm.card_fullCycleType,
    orbitCount_def]

/-- **Elliptic points of period two in the opposite convention.** They are the right cosets fixed
by the right action of `S`. -/
theorem ellipticTwo_eq_card_rightCoset :
    ellipticTwo Γ' e =
      #{i | eR.permutationRepresentation (MulOpposite.op (S : PSL(2, ℤ))) i = i} := by
  rw [ellipticTwo_congr Γ' e (Γ'.quotientEquivOp.trans eR), ellipticTwo_eq_count_fullCycleType,
    permS, modularTriple_σ1, Equiv.permutationRepresentation_quotientEquivOp_trans_apply,
    Perm.count_one_fullCycleType_eq_card_filter, Perm.card_filter_inv_apply_eq_self]

/-- **Elliptic points of period three in the opposite convention.** They are the right cosets fixed
by the right action of `R = S T`, the permutation `permR` of an LMFDB row. -/
theorem ellipticThree_eq_card_rightCoset :
    ellipticThree Γ' e =
      #{i | eR.permutationRepresentation (MulOpposite.op (R : PSL(2, ℤ))) i = i} := by
  rw [ellipticThree_congr Γ' e (Γ'.quotientEquivOp.trans eR), ellipticThree_eq_card_permR,
    permR_quotientEquivOp_trans, Perm.card_filter_inv_apply_eq_self]

/-- **The Euler characteristic in the opposite convention.** It is the number of cycles of the
right actions of `R`, `S` and `T` on right cosets, less the index. With `χ = 2 - 2 g`, this
computes the genus from an LMFDB row `(permS, permR, permT)`. -/
theorem eulerChar_modularTriple_eq_rightCoset :
    (modularTriple Γ' e).eulerChar =
      (orbitCount (eR.permutationRepresentation (MulOpposite.op (R : PSL(2, ℤ)))) : ℤ) +
        orbitCount (eR.permutationRepresentation (MulOpposite.op (S : PSL(2, ℤ)))) +
        orbitCount (eR.permutationRepresentation (MulOpposite.op (T : PSL(2, ℤ)))) - n := by
  rw [eulerChar_eq_of_equivalent (equivalent_modularTriple Γ' e (Γ'.quotientEquivOp.trans eR)),
    eulerChar_def]
  rw [← orbitCount_permR, permR_quotientEquivOp_trans, modularTriple_σ1, modularTriple_σinf,
    Equiv.permutationRepresentation_quotientEquivOp_trans_apply,
    Equiv.permutationRepresentation_quotientEquivOp_trans_apply, Perm.orbitCount_inv,
    Perm.orbitCount_inv, Perm.orbitCount_inv]

end OppositeConvention

/-! ### The invariant vector -/

/-- **The invariant vector** `(n, g, ε₂, ε₃, cusp widths)` of `Γ'`: its index, genus, numbers of
elliptic points of periods two and three, and cusp widths. -/
noncomputable def invariantVector (Γ' : Subgroup PSL(2, ℤ)) (e : PSL(2, ℤ) ⧸ Γ' ≃ Fin n) :
    ℕ × ℕ × ℕ × ℕ × Multiset ℕ :=
  (n, (modularTriple Γ' e).genus, ellipticTwo Γ' e, ellipticThree Γ' e, cuspWidths Γ' e)

theorem invariantVector_def :
    invariantVector Γ' e =
      (n, (modularTriple Γ' e).genus, ellipticTwo Γ' e, ellipticThree Γ' e, cuspWidths Γ' e) :=
  (rfl)

section InvariantVector

variable {Γ₁ Γ₂ : Subgroup PSL(2, ℤ)} {e₁ : PSL(2, ℤ) ⧸ Γ₁ ≃ Fin n} {e₂ : PSL(2, ℤ) ⧸ Γ₂ ≃ Fin n}

/-- Isomorphic modular triples have the same invariant vector. -/
theorem invariantVector_eq_of_equivalent
    (h : (modularTriple Γ₁ e₁).Equivalent (modularTriple Γ₂ e₂)) :
    invariantVector Γ₁ e₁ = invariantVector Γ₂ e₂ := by
  rw [invariantVector, invariantVector, genus_eq_of_equivalent h, ellipticTwo_eq_of_equivalent h,
    ellipticThree_eq_of_equivalent h, cuspWidths_eq_of_equivalent h]

/-- The invariant vector does not depend on the coset numbering. -/
theorem invariantVector_congr (e e' : PSL(2, ℤ) ⧸ Γ' ≃ Fin n) :
    invariantVector Γ' e = invariantVector Γ' e' :=
  invariantVector_eq_of_equivalent (equivalent_modularTriple Γ' e e')

/-- Conjugate subgroups have the same invariant vector, for any coset numberings. -/
theorem invariantVector_conjAct_smul (g : ConjAct PSL(2, ℤ)) (e' : PSL(2, ℤ) ⧸ g • Γ' ≃ Fin n) :
    invariantVector (g • Γ') e' = invariantVector Γ' e :=
  invariantVector_eq_of_equivalent ((millington e' e).mpr ⟨g⁻¹, inv_smul_smul g Γ'⟩)

/-- The mirror `J Γ' J⁻¹` of `Γ'`, for `J = diag(-1, 1)`, has the same invariant vector as
`Γ'`. -/
theorem invariantVector_map_conjJAut
    (e' : PSL(2, ℤ) ⧸ Γ'.map (conjJAut : PSL(2, ℤ) →* PSL(2, ℤ)) ≃ Fin n) :
    invariantVector (Γ'.map (conjJAut : PSL(2, ℤ) →* PSL(2, ℤ))) e' = invariantVector Γ' e := by
  rw [invariantVector, invariantVector, genus_modularTriple_map_conjJAut Γ' e,
    ellipticTwo_map_conjJAut Γ' e, ellipticThree_map_conjJAut Γ' e, cuspWidths_map_conjJAut Γ' e]

end InvariantVector

/-- The full modular group has invariant vector `(1, 0, 1, 1, {1})`. -/
@[simp]
theorem invariantVector_top (e : PSL(2, ℤ) ⧸ (⊤ : Subgroup PSL(2, ℤ)) ≃ Fin 1) :
    invariantVector ⊤ e = (1, 0, 1, 1, {1}) := by
  rw [invariantVector, genus_of_degree_one, ellipticTwo_top, ellipticThree_top, cuspWidths_top]

/-! ### A mirror pair of index seven -/

/-- A connected permutation triple of degree `7` with `σ0 ^ 3 = σ1 ^ 2 = 1`, hence the modular
triple of a class of subgroups of index `7` of `PSL(2, ℤ)`: `σ1 = (1 2)(3 4)(5 6)` and
`σinf = (0 2 1 4 6 3)`, so that `σ0 = σ1 σinf⁻¹ = (0 4 2)(3 5 6)`. The class has two cusps, of
widths `6` and `1`, and is not conjugate to its mirror. -/
@[expose] def indexSevenTriple : PermutationTriple 7 where
  σ0 := c[0, 4, 2] * c[3, 5, 6]
  σ1 := c[1, 2] * c[3, 4] * c[5, 6]
  σinf := c[0, 2, 1, 4, 6, 3]
  product_eq_one := by decide +kernel

@[simp] theorem indexSevenTriple_σ0 : indexSevenTriple.σ0 = c[0, 4, 2] * c[3, 5, 6] := (rfl)

@[simp] theorem indexSevenTriple_σ1 : indexSevenTriple.σ1 = c[1, 2] * c[3, 4] * c[5, 6] := (rfl)

@[simp] theorem indexSevenTriple_σinf : indexSevenTriple.σinf = c[0, 2, 1, 4, 6, 3] := (rfl)

/-- The triple `indexSevenTriple` is connected. -/
theorem isConnected_indexSevenTriple : indexSevenTriple.IsConnected := by
  decide +kernel

/-- `indexSevenTriple` is not isomorphic to its mirror: the word `σinf³ σ1 σinf⁻² σ1 σinf² σ1`,
the action of `T³ S T⁻² S T² S`, is trivial for `indexSevenTriple` and not for its mirror. -/
theorem not_equivalent_mirror_indexSevenTriple :
    ¬ indexSevenTriple.Equivalent indexSevenTriple.mirror := by
  intro h
  obtain ⟨τ, hτ⟩ := equivalent_iff_exists_smul_eq.mp h
  have h1 : indexSevenTriple.σinf ^ 3 * indexSevenTriple.σ1 * indexSevenTriple.σinf⁻¹ ^ 2 *
      indexSevenTriple.σ1 * indexSevenTriple.σinf ^ 2 * indexSevenTriple.σ1 = 1 := by
    decide +kernel
  have h2 : indexSevenTriple.mirror.σinf ^ 3 * indexSevenTriple.mirror.σ1 *
      indexSevenTriple.mirror.σinf⁻¹ ^ 2 * indexSevenTriple.mirror.σ1 *
      indexSevenTriple.mirror.σinf ^ 2 * indexSevenTriple.mirror.σ1 ≠ 1 := by
    simp only [mirror_σinf, mirror_σ1, indexSevenTriple_σinf, indexSevenTriple_σ1]
    decide +kernel
  apply h2
  rw [← hτ]
  simp only [smul_σinf, smul_σ1, ← MulAut.conj_apply, ← map_inv, ← map_pow, ← map_mul, h1,
    map_one]

section IndexSeven

variable {Γ' : Subgroup PSL(2, ℤ)} {e : PSL(2, ℤ) ⧸ Γ' ≃ Fin 7}

/-- A subgroup with modular triple `indexSevenTriple` has invariant vector `(7, 0, 1, 1, {6, 1})`:
genus `0`, one elliptic point of each period and two cusps, of widths `6` and `1`. -/
theorem invariantVector_of_modularTriple_eq_indexSevenTriple
    (h : modularTriple Γ' e = indexSevenTriple) :
    invariantVector Γ' e = (7, 0, 1, 1, {6, 1}) := by
  have h2 : ellipticTwo Γ' e = 1 := by
    rw [ellipticTwo_def, permS, h]
    decide +kernel
  have h3 : ellipticThree Γ' e = 1 := by
    rw [ellipticThree_def, h]
    decide +kernel
  have hw : cuspWidths Γ' e = {6, 1} := by
    rw [cuspWidths_def, permT, h, Perm.fullCycleType_def, ← cycleData_σinf]
    decide +kernel
  have hc : cuspCount Γ' e = 2 := by
    rw [← card_cuspWidths, hw]
    rfl
  have hg := genus_formula Γ' e
  rw [h2, h3, hc] at hg
  rw [invariantVector, h2, h3, hw, show (modularTriple Γ' e).genus = 0 by omega]

/-- A subgroup with modular triple `indexSevenTriple` is not conjugate to its mirror
`J Γ' J⁻¹`, `J = diag(-1, 1)`, although the two have the same invariant vector. -/
theorem not_exists_conjAct_smul_eq_map_conjJAut_of_modularTriple_eq_indexSevenTriple
    (h : modularTriple Γ' e = indexSevenTriple) :
    ¬ ∃ g : ConjAct PSL(2, ℤ), g • Γ' = Γ'.map (conjJAut : PSL(2, ℤ) →* PSL(2, ℤ)) := by
  rw [exists_conjAct_smul_eq_map_conjJAut_iff Γ' e, h]
  exact not_equivalent_mirror_indexSevenTriple

end IndexSeven

/-- **The invariant vector does not determine the conjugacy class.** There is a subgroup of index
`7` of `PSL(2, ℤ)` with invariant vector `(7, 0, 1, 1, {6, 1})` which is not conjugate to its
mirror `J Γ' J⁻¹`, `J = diag(-1, 1)`, although the mirror has the same invariant vector. -/
theorem exists_invariantVector_eq_not_exists_conjAct_smul_eq_map_conjJAut :
    ∃ (Γ' : Subgroup PSL(2, ℤ)) (e : PSL(2, ℤ) ⧸ Γ' ≃ Fin 7),
      Γ'.index = 7 ∧ invariantVector Γ' e = (7, 0, 1, 1, {6, 1}) ∧
        (∀ e' : PSL(2, ℤ) ⧸ Γ'.map (conjJAut : PSL(2, ℤ) →* PSL(2, ℤ)) ≃ Fin 7,
          invariantVector (Γ'.map (conjJAut : PSL(2, ℤ) →* PSL(2, ℤ))) e' =
            (7, 0, 1, 1, {6, 1})) ∧
        ¬ ∃ g : ConjAct PSL(2, ℤ), g • Γ' = Γ'.map (conjJAut : PSL(2, ℤ) →* PSL(2, ℤ)) := by
  obtain ⟨Γ', -, e, hindex, -, h⟩ :=
    exists_modularTriple_eq isConnected_indexSevenTriple (by decide +kernel) (by decide +kernel) 0
  have hv := invariantVector_of_modularTriple_eq_indexSevenTriple h
  exact ⟨Γ', e, hindex, hv, fun e' ↦ (invariantVector_map_conjJAut Γ' e e').trans hv,
    not_exists_conjAct_smul_eq_map_conjJAut_of_modularTriple_eq_indexSevenTriple h⟩

end TauCeti.ModularGroup
