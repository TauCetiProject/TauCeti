/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ArithmeticStatistics.DavenportHeilbronn.Basic
public import TauCeti.Algebra.Polynomial.Cubic.SplittingSymbol.Basic
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Int
import TauCeti.Algebra.Polynomial.Cubic.Basic
import TauCeti.Algebra.Polynomial.Cubic.SplittingSymbol.Discriminant
import TauCeti.Algebra.Polynomial.Cubic.ZMod
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Coprime

/-!
# Splitting symbols of integral binary cubic forms at a prime

For a prime `p` and an integral binary cubic form `f` that is nonzero modulo `p`, the
*splitting symbol* `(f, p)` is the splitting symbol `Cubic.splittingSymbol` of the reduction of
`f` modulo `p`: the degrees and multiplicities of the irreducible factors of `f mod p` over
`𝔽_p`. It takes one of the five values `(111)`, `(12)`, `(3)`, `(1²1)` and `(1³)`, written here as
the multisets `{(1, 1), (1, 1), (1, 1)}`, `{(1, 1), (2, 1)}`, `{(3, 1)}`, `{(1, 2), (1, 1)}` and
`{(1, 3)}` of pairs (degree, multiplicity).

Davenport and Heilbronn, and Bhargava, Shankar and Tsimerman, sieve for cubic fields with local
sets of integral forms. Their set `U_p` is the existing Davenport–Heilbronn set
`TauCeti.Cubic.davenportHeilbronnSet p` of `DavenportHeilbronn.Basic`, and its complement `W_p` is
written `(davenportHeilbronnSet p)ᶜ`. This file defines the other local sets:

* `TauCeti.Cubic.splittingSymbolSet p σ`, the set `T_p(σ)` of forms nonzero modulo `p` with
  splitting symbol `σ` at `p`;
* `TauCeti.Cubic.maximalNotTotallyRamifiedSet p`, the set `V_p = U_p \ T_p(1³)`;
* `TauCeti.Cubic.maximalTotallyRamifiedSet p`, the set `Y_p = U_p ∩ T_p(1³)`.

By Davenport–Heilbronn (BST, Lemma 13), `U_p` consists of the forms whose cubic ring is maximal
at `p`, and `T_p(1³)` of those whose cubic ring is totally ramified at `p`, which explains the
names; cubic rings are not formalised here, so this interpretation is not proved.

The complement `Z_p` of `V_p` is the disjoint union of `W_p` and `Y_p`
(`TauCeti.Cubic.compl_maximalNotTotallyRamifiedSet`,
`TauCeti.Cubic.disjoint_compl_davenportHeilbronnSet_maximalTotallyRamifiedSet`). All these sets
are invariant under the twisted action of `GL₂(ℤ)`. Membership in `T_p(σ)` depends only on the
reduction modulo `p`, and membership in the others only on the reduction modulo `p²`; the sets
`U_p ∩ T_p(σ)`, `V_p` and `Y_p` are written as preimages of sets of classes modulo `p²` in
`TauCeti.Cubic.davenportHeilbronnSet_inter_splittingSymbolSet_eq_preimage`,
`TauCeti.Cubic.maximalNotTotallyRamifiedSet_eq_preimage` and
`TauCeti.Cubic.maximalTotallyRamifiedSet_eq_preimage`. For a nonempty symbol `σ` the reductions
modulo `p` of the forms in `T_p(σ)` are exactly the forms over `𝔽_p` with symbol `σ`
(`TauCeti.Cubic.image_map_splittingSymbolSet`); this reduces the `p`-adic density of `T_p(σ)` to a
count of forms over `𝔽_p`. For a symbol other than `(1²1)` and `(1³)`, the reduction modulo `p`
is squarefree and `T_p(σ) ⊆ U_p` (`TauCeti.Cubic.splittingSymbolSet_subset_davenportHeilbronnSet`,
and `TauCeti.Cubic.mem_davenportHeilbronnResidues_of_splittingSymbol_ne` modulo `p²`). The symbol
alone does not decide membership in `U_p`: `v³ + p u³` and `v³ + p² u³` both have the symbol
`(1³)`, but only the first lies in `U_p`
(`TauCeti.Cubic.mem_maximalTotallyRamifiedSet_v_cube_add_p_mul_u_cube`,
`TauCeti.Cubic.notMem_davenportHeilbronnSet_v_cube_add_p_sq_mul_u_cube`).

## References

* H. Davenport and H. Heilbronn, *On the density of discriminants of cubic fields. II*,
  Proc. Roy. Soc. London Ser. A **322** (1971), 405–420.
* M. Bhargava, A. Shankar and J. Tsimerman, *On the Davenport–Heilbronn theorems and second
  order terms*, Invent. Math. **193** (2013), 439–499, §4 and §8.2.
-/

public section

open Matrix
open scoped Pointwise

namespace TauCeti.Cubic

variable (p : ℕ) [Fact p.Prime]

/-- The set `T_p(σ)` of integral binary cubic forms that are nonzero modulo `p` and whose
reduction modulo `p` has the splitting symbol `σ`. -/
def splittingSymbolSet (σ : Multiset (ℕ × ℕ)) : Set (Cubic ℤ) :=
  {P | P.map (Int.castRingHom (ZMod p)) ≠ 0 ∧
    (P.map (Int.castRingHom (ZMod p))).splittingSymbol = σ}

/-- The set `V_p = U_p \ T_p(1³)` of integral binary cubic forms in the Davenport–Heilbronn set
`U_p` whose splitting symbol at `p` is not `(1³)`. (By Davenport–Heilbronn, these are the forms
whose cubic ring is maximal and not totally ramified at `p`; this is not formalised.) -/
def maximalNotTotallyRamifiedSet : Set (Cubic ℤ) :=
  davenportHeilbronnSet p \ splittingSymbolSet p {(1, 3)}

/-- The set `Y_p = U_p ∩ T_p(1³)` of integral binary cubic forms in the Davenport–Heilbronn set
`U_p` with splitting symbol `(1³)` at `p`. (By Davenport–Heilbronn, these are the forms whose
cubic ring is maximal and totally ramified at `p`; this is not formalised.) -/
def maximalTotallyRamifiedSet : Set (Cubic ℤ) :=
  davenportHeilbronnSet p ∩ splittingSymbolSet p {(1, 3)}

variable {p}

/-- Membership in `T_p(σ)`: nonzero reduction modulo `p` with splitting symbol `σ`. -/
theorem mem_splittingSymbolSet_iff {σ : Multiset (ℕ × ℕ)} {P : Cubic ℤ} :
    P ∈ splittingSymbolSet p σ ↔ P.map (Int.castRingHom (ZMod p)) ≠ 0 ∧
      (P.map (Int.castRingHom (ZMod p))).splittingSymbol = σ :=
  Iff.rfl

/-- The singular residue classes of binary cubics are the zero form and the two
splitting symbols with a repeated linear factor. -/
theorem dvd_discr_iff_map_eq_zero_or_mem_splittingSymbolSet {P : Cubic ℤ} :
    (p : ℤ) ∣ P.discr ↔ P.map (Int.castRingHom (ZMod p)) = 0 ∨
      P ∈ splittingSymbolSet p {(1, 2), (1, 1)} ∨ P ∈ splittingSymbolSet p {(1, 3)} := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← Int.coe_castRingHom, ← Cubic.discr_map]
  by_cases h : P.map (Int.castRingHom (ZMod p)) = 0
  · rw [h]
    have hz : (0 : Cubic (ZMod p)) = ⟨0, 0, 0, 0⟩ := rfl
    simp [hz, Cubic.discr]
  simp only [Cubic.discr_eq_zero_iff_splittingSymbol h, mem_splittingSymbolSet_iff, h,
    ne_eq, not_false_eq_true, true_and, false_or]

/-- Membership in `V_p = U_p \ T_p(1³)`. -/
theorem mem_maximalNotTotallyRamifiedSet_iff {P : Cubic ℤ} :
    P ∈ maximalNotTotallyRamifiedSet p ↔
      P ∈ davenportHeilbronnSet p ∧ P ∉ splittingSymbolSet p {(1, 3)} :=
  Iff.rfl

/-- Membership in `Y_p = U_p ∩ T_p(1³)`. -/
theorem mem_maximalTotallyRamifiedSet_iff {P : Cubic ℤ} :
    P ∈ maximalTotallyRamifiedSet p ↔
      P ∈ davenportHeilbronnSet p ∧ P ∈ splittingSymbolSet p {(1, 3)} :=
  Iff.rfl

/-- For a nonempty symbol `σ`, a form lies in `T_p(σ)` exactly when its reduction modulo `p`
has the splitting symbol `σ`: only the zero form has the empty symbol. -/
theorem mem_splittingSymbolSet_iff_of_ne_zero {σ : Multiset (ℕ × ℕ)} (hσ : σ ≠ 0)
    {P : Cubic ℤ} :
    P ∈ splittingSymbolSet p σ ↔ (P.map (Int.castRingHom (ZMod p))).splittingSymbol = σ := by
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun h0 ↦ hσ ?_, h⟩⟩
  rw [← h, h0, _root_.Cubic.splittingSymbol_zero]

/-- For a nonempty symbol `σ`, the reductions modulo `p` of the forms in `T_p(σ)` are exactly the
binary cubic forms over `𝔽_p` with the splitting symbol `σ`. So `T_p(σ)` is the union of
`#{f ∈ 𝔽_p⁴ : (f, p) = σ}` residue classes modulo `p`; these numbers are computed in
`Cubic.six_mul_ncard_setOf_splittingSymbol_eq_one_one_one` and its companions. -/
theorem image_map_splittingSymbolSet {σ : Multiset (ℕ × ℕ)} (hσ : σ ≠ 0) :
    (fun P : Cubic ℤ ↦ P.map (Int.castRingHom (ZMod p))) '' splittingSymbolSet p σ =
      {Q : Cubic (ZMod p) | Q.splittingSymbol = σ} := by
  ext Q
  refine ⟨fun ⟨P, hP, hPQ⟩ ↦ hPQ ▸ (mem_splittingSymbolSet_iff_of_ne_zero hσ).mp hP, fun hQ ↦ ?_⟩
  -- Lift the coefficients of `Q` to integers.
  set P : Cubic ℤ := ⟨Q.a.cast, Q.b.cast, Q.c.cast, Q.d.cast⟩
  have hP : P.map (Int.castRingHom (ZMod p)) = Q := by
    simp [P, Cubic.map_mk]
  exact ⟨P, (mem_splittingSymbolSet_iff_of_ne_zero hσ).mpr (hP ▸ hQ), hP⟩

/-! ### The splitting symbol takes five values -/

/-- A form in `T_p(σ)` has one of the five splitting symbols `(111)`, `(12)`, `(3)`, `(1²1)` and
`(1³)`. -/
theorem eq_or_of_mem_splittingSymbolSet {σ : Multiset (ℕ × ℕ)} {P : Cubic ℤ}
    (h : P ∈ splittingSymbolSet p σ) :
    σ = {(1, 1), (1, 1), (1, 1)} ∨ σ = {(1, 1), (2, 1)} ∨ σ = {(3, 1)} ∨
      σ = {(1, 2), (1, 1)} ∨ σ = {(1, 3)} :=
  h.2 ▸ _root_.Cubic.splittingSymbol_eq_or h.1

/-- A form that is nonzero modulo `p` lies in `T_p(σ)` for its splitting symbol `σ`. -/
theorem mem_splittingSymbolSet_splittingSymbol {P : Cubic ℤ}
    (hP : P.map (Int.castRingHom (ZMod p)) ≠ 0) :
    P ∈ splittingSymbolSet p (P.map (Int.castRingHom (ZMod p))).splittingSymbol :=
  ⟨hP, rfl⟩

/-- The zero form lies in no `T_p(σ)`. -/
@[simp]
theorem zero_notMem_splittingSymbolSet (σ : Multiset (ℕ × ℕ)) :
    (0 : Cubic ℤ) ∉ splittingSymbolSet p σ := fun h ↦
  h.1 ((Cubic.map_intCast_zmod_eq_zero_iff 0 p).mpr
    ⟨dvd_zero _, dvd_zero _, dvd_zero _, dvd_zero _⟩)

/-! ### Dependence on residues -/

/-- Membership in `T_p(σ)` depends only on the reduction modulo `p`. -/
theorem mem_splittingSymbolSet_iff_of_map_eq {σ : Multiset (ℕ × ℕ)} {P Q : Cubic ℤ}
    (h : P.map (Int.castRingHom (ZMod p)) = Q.map (Int.castRingHom (ZMod p))) :
    P ∈ splittingSymbolSet p σ ↔ Q ∈ splittingSymbolSet p σ := by
  rw [mem_splittingSymbolSet_iff, mem_splittingSymbolSet_iff, h]

/-- Membership in `V_p` depends only on the reduction modulo `p²`. -/
theorem mem_maximalNotTotallyRamifiedSet_iff_of_map_eq {P Q : Cubic ℤ}
    (h : P.map (Int.castRingHom (ZMod (p ^ 2))) = Q.map (Int.castRingHom (ZMod (p ^ 2)))) :
    P ∈ maximalNotTotallyRamifiedSet p ↔ Q ∈ maximalNotTotallyRamifiedSet p := by
  exact and_congr (mem_davenportHeilbronnSet_iff_of_map_eq h) (not_congr
    (mem_splittingSymbolSet_iff_of_map_eq
      (Cubic.map_intCast_zmod_eq_of_dvd (dvd_pow_self p two_ne_zero) h)))

/-- Membership in `Y_p` depends only on the reduction modulo `p²`. -/
theorem mem_maximalTotallyRamifiedSet_iff_of_map_eq {P Q : Cubic ℤ}
    (h : P.map (Int.castRingHom (ZMod (p ^ 2))) = Q.map (Int.castRingHom (ZMod (p ^ 2)))) :
    P ∈ maximalTotallyRamifiedSet p ↔ Q ∈ maximalTotallyRamifiedSet p := by
  exact and_congr (mem_davenportHeilbronnSet_iff_of_map_eq h)
    (mem_splittingSymbolSet_iff_of_map_eq
      (Cubic.map_intCast_zmod_eq_of_dvd (dvd_pow_self p two_ne_zero) h))

/-- `U_p(σ) = U_p ∩ T_p(σ)` is the set of integral forms whose class modulo `p²` lies in
`davenportHeilbronnResidues p` and reduces modulo `p` to a form of splitting symbol `σ`. Its
density is the number of these classes divided by `p⁸`. -/
theorem davenportHeilbronnSet_inter_splittingSymbolSet_eq_preimage (σ : Multiset (ℕ × ℕ)) :
    davenportHeilbronnSet p ∩ splittingSymbolSet p σ =
      Cubic.map (Int.castRingHom (ZMod (p ^ 2))) ⁻¹'
        {Q | Q ∈ davenportHeilbronnResidues p ∧
          (Q.map (ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p))).splittingSymbol = σ} := by
  ext P
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq,
    map_intCast_mem_davenportHeilbronnResidues_iff, Cubic.map_castHom_map_intCast,
    mem_splittingSymbolSet_iff]
  exact ⟨fun ⟨hU, _, hσ⟩ ↦ ⟨hU, hσ⟩,
    fun ⟨hU, hσ⟩ ↦ ⟨hU, map_ne_zero_of_mem_davenportHeilbronnSet hU, hσ⟩⟩

/-- `V_p = U_p \ T_p(1³)` is the set of integral forms whose class modulo `p²` lies in
`davenportHeilbronnResidues p` and reduces modulo `p` to a form of splitting symbol other than
`(1³)`. -/
theorem maximalNotTotallyRamifiedSet_eq_preimage :
    maximalNotTotallyRamifiedSet p =
      Cubic.map (Int.castRingHom (ZMod (p ^ 2))) ⁻¹'
        {Q | Q ∈ davenportHeilbronnResidues p ∧
          (Q.map (ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p))).splittingSymbol ≠
            {(1, 3)}} := by
  ext P
  simp only [mem_maximalNotTotallyRamifiedSet_iff, Set.mem_preimage, Set.mem_ofPred_eq,
    map_intCast_mem_davenportHeilbronnResidues_iff, Cubic.map_castHom_map_intCast, ne_eq,
    mem_splittingSymbolSet_iff_of_ne_zero (show ({(1, 3)} : Multiset (ℕ × ℕ)) ≠ 0 by decide)]

/-- `Y_p = U_p ∩ T_p(1³)` is the set of integral forms whose class modulo `p²` lies in
`davenportHeilbronnResidues p` and reduces modulo `p` to a form of splitting symbol `(1³)`. -/
theorem maximalTotallyRamifiedSet_eq_preimage :
    maximalTotallyRamifiedSet p =
      Cubic.map (Int.castRingHom (ZMod (p ^ 2))) ⁻¹'
        {Q | Q ∈ davenportHeilbronnResidues p ∧
          (Q.map (ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p))).splittingSymbol =
            {(1, 3)}} := by
  ext P
  rw [mem_maximalTotallyRamifiedSet_iff, ← Set.mem_inter_iff,
    davenportHeilbronnSet_inter_splittingSymbolSet_eq_preimage]

/-! ### Forms with a squarefree reduction -/

/-- A class modulo `p²` whose reduction modulo `p` is nonzero, with a splitting symbol other than
`(1²1)` and `(1³)`, passes the Davenport–Heilbronn test: a translate with `a ≡ 0 (mod p²)` and
`b ≡ 0 (mod p)` would reduce to a form with a multiple zero at `(1 : 0)`. -/
theorem mem_davenportHeilbronnResidues_of_splittingSymbol_ne {P : Cubic (ZMod (p ^ 2))}
    (hP : P.map (ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p)) ≠ 0)
    (h₁ : (P.map (ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p))).splittingSymbol ≠
      {(1, 2), (1, 1)})
    (h₂ : (P.map (ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p))).splittingSymbol ≠
      {(1, 3)}) :
    P ∈ davenportHeilbronnResidues p := by
  refine mem_davenportHeilbronnResidues_iff.mpr ⟨hP, fun g ⟨ha, hb⟩ ↦ ?_⟩
  have hg := (Cubic.exists_smul_a_eq_zero_and_smul_b_eq_zero_iff hP).mp
    ⟨GeneralLinearGroup.map (ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p)) g, by
      simp only [Cubic.smul_map, Cubic.map_a, Cubic.map_b, ZMod.castHom_apply, ha, hb, map_zero,
        and_self]⟩
  exact hg.elim h₁ h₂

/-- **Unramified symbols.** An integral binary cubic form whose splitting symbol at `p` is
neither `(1²1)` nor `(1³)` lies in the Davenport–Heilbronn set `U_p`: `T_p(σ) ⊆ U_p`, that is
`U_p(σ) = T_p(σ)`, for the symbols `(111)`, `(12)` and `(3)`. -/
theorem splittingSymbolSet_subset_davenportHeilbronnSet {σ : Multiset (ℕ × ℕ)}
    (h₁ : σ ≠ {(1, 2), (1, 1)}) (h₂ : σ ≠ {(1, 3)}) :
    splittingSymbolSet p σ ⊆ davenportHeilbronnSet p := by
  intro P hP
  obtain ⟨hP, hσ⟩ := mem_splittingSymbolSet_iff.mp hP
  rw [davenportHeilbronnSet_eq_preimage_residues]
  exact mem_davenportHeilbronnResidues_of_splittingSymbol_ne
    (by rwa [Cubic.map_castHom_map_intCast])
    (by rwa [Cubic.map_castHom_map_intCast, hσ]) (by rwa [Cubic.map_castHom_map_intCast, hσ])

/-! ### Invariance under `GL₂(ℤ)` -/

/-- `T_p(σ)` is invariant under the twisted action of `GL₂(ℤ)`. -/
@[simp]
theorem smul_mem_splittingSymbolSet_iff {σ : Multiset (ℕ × ℕ)} (g : GL (Fin 2) ℤ)
    {P : Cubic ℤ} : g • P ∈ splittingSymbolSet p σ ↔ P ∈ splittingSymbolSet p σ := by
  simp only [mem_splittingSymbolSet_iff, ← _root_.Cubic.smul_map, ne_eq,
    _root_.Cubic.smul_eq_zero_iff, _root_.Cubic.splittingSymbol_smul]

/-- `V_p` is invariant under the twisted action of `GL₂(ℤ)`. -/
@[simp]
theorem smul_mem_maximalNotTotallyRamifiedSet_iff (g : GL (Fin 2) ℤ) {P : Cubic ℤ} :
    g • P ∈ maximalNotTotallyRamifiedSet p ↔ P ∈ maximalNotTotallyRamifiedSet p := by
  simp [mem_maximalNotTotallyRamifiedSet_iff]

/-- `Y_p` is invariant under the twisted action of `GL₂(ℤ)`. -/
@[simp]
theorem smul_mem_maximalTotallyRamifiedSet_iff (g : GL (Fin 2) ℤ) {P : Cubic ℤ} :
    g • P ∈ maximalTotallyRamifiedSet p ↔ P ∈ maximalTotallyRamifiedSet p := by
  simp [mem_maximalTotallyRamifiedSet_iff]

/-- `T_p(σ)` is fixed under the pointwise action of every integral `GL₂` matrix. -/
@[simp]
theorem smul_splittingSymbolSet (σ : Multiset (ℕ × ℕ)) (g : GL (Fin 2) ℤ) :
    g • splittingSymbolSet p σ = splittingSymbolSet p σ := by
  ext P
  simp only [Set.mem_smul_set_iff_inv_smul_mem, smul_mem_splittingSymbolSet_iff]

/-- `V_p` is fixed under the pointwise action of every integral `GL₂` matrix. -/
@[simp]
theorem smul_maximalNotTotallyRamifiedSet (g : GL (Fin 2) ℤ) :
    g • maximalNotTotallyRamifiedSet p = maximalNotTotallyRamifiedSet p := by
  ext P
  simp only [Set.mem_smul_set_iff_inv_smul_mem, smul_mem_maximalNotTotallyRamifiedSet_iff]

/-- `Y_p` is fixed under the pointwise action of every integral `GL₂` matrix. -/
@[simp]
theorem smul_maximalTotallyRamifiedSet (g : GL (Fin 2) ℤ) :
    g • maximalTotallyRamifiedSet p = maximalTotallyRamifiedSet p := by
  ext P
  simp only [Set.mem_smul_set_iff_inv_smul_mem, smul_mem_maximalTotallyRamifiedSet_iff]

/-! ### The decomposition `V_ℤ = W_p ⊔ V_p ⊔ Y_p` -/

/-- `U_p` is the disjoint union of `V_p` and `Y_p`. -/
theorem maximalNotTotallyRamifiedSet_union_maximalTotallyRamifiedSet :
    maximalNotTotallyRamifiedSet p ∪ maximalTotallyRamifiedSet p = davenportHeilbronnSet p :=
  Set.sdiff_union_inter _ _

/-- `V_p` and `Y_p` are disjoint. -/
theorem disjoint_maximalNotTotallyRamifiedSet_maximalTotallyRamifiedSet :
    Disjoint (maximalNotTotallyRamifiedSet p) (maximalTotallyRamifiedSet p) :=
  Set.disjoint_sdiff_inter

/-- The complement `Z_p` of `V_p` is the union of `W_p`, the complement of `U_p`, and `Y_p`. -/
theorem compl_maximalNotTotallyRamifiedSet :
    (maximalNotTotallyRamifiedSet p)ᶜ =
      (davenportHeilbronnSet p)ᶜ ∪ maximalTotallyRamifiedSet p := by
  ext P
  simp only [Set.mem_compl_iff, mem_maximalNotTotallyRamifiedSet_iff, Set.mem_union,
    mem_maximalTotallyRamifiedSet_iff]
  tauto

/-- `W_p` and `Y_p` are disjoint, so `Z_p = W_p ⊔ Y_p`. -/
theorem disjoint_compl_davenportHeilbronnSet_maximalTotallyRamifiedSet :
    Disjoint (davenportHeilbronnSet p)ᶜ (maximalTotallyRamifiedSet p) :=
  Set.disjoint_left.mpr fun _ hW hY ↦ hW hY.1

/-! ### Examples -/

/-- The form `u v (u - v)` has the splitting symbol `(111)` at every prime. -/
theorem mem_splittingSymbolSet_u_mul_v_mul_sub :
    (⟨0, 1, -1, 0⟩ : Cubic ℤ) ∈ splittingSymbolSet p {(1, 1), (1, 1), (1, 1)} := by
  rw [mem_splittingSymbolSet_iff_of_ne_zero (by simp)]
  simpa using _root_.Cubic.splittingSymbol_u_mul_v_mul_sub (K := ZMod p)

/-- The form `u² v` has the splitting symbol `(1²1)` at every prime. -/
theorem mem_splittingSymbolSet_u_sq_mul_v :
    (⟨0, 1, 0, 0⟩ : Cubic ℤ) ∈ splittingSymbolSet p {(1, 2), (1, 1)} := by
  rw [mem_splittingSymbolSet_iff_of_ne_zero (by simp)]
  simpa using _root_.Cubic.splittingSymbol_u_sq_mul_v (K := ZMod p)

/-- The form `v³ + p u³` lies in `Y_p`: it is in `U_p` and has the splitting symbol `(1³)`. -/
theorem mem_maximalTotallyRamifiedSet_v_cube_add_p_mul_u_cube :
    (⟨p, 0, 0, 1⟩ : Cubic ℤ) ∈ maximalTotallyRamifiedSet p := by
  have hp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  refine ⟨?_, (mem_splittingSymbolSet_iff_of_ne_zero (by simp)).mpr ?_⟩
  · rw [mem_davenportHeilbronnSet_iff]
    refine ⟨fun h ↦ hp.not_dvd_one h.2.2.2, fun g ⟨ha, _⟩ ↦ ?_⟩
    -- From `p² ∣ p g₀₀³ + g₀₁³`, `p` divides `g₀₁` and then `g₀₀`, which are coprime.
    simp only [_root_.Cubic.smul_a, zero_mul, add_zero, one_mul, Units.dvd_mul_left] at ha
    have h01 : (p : ℤ) ∣ g 0 1 := hp.dvd_of_dvd_pow (n := 3) <|
      (dvd_add_right (dvd_mul_right _ _)).mp ((dvd_pow_self _ two_ne_zero).trans ha)
    have h00 : (p : ℤ) ∣ g 0 0 := by
      have h3 : (p : ℤ) ^ 2 ∣ g 0 1 ^ 3 :=
        (pow_dvd_pow _ (by norm_num)).trans (pow_dvd_pow_of_dvd h01 3)
      have h2 := (dvd_add_left h3).mp ha
      rw [pow_two, mul_dvd_mul_iff_left hp.ne_zero] at h2
      exact hp.dvd_of_dvd_pow h2
    exact hp.not_isUnit ((g.isCoprime_row 0).isUnit_of_dvd' h00 h01)
  · simpa using _root_.Cubic.splittingSymbol_v_cube (K := ZMod p)

/-- The form `v³ + p² u³` has the splitting symbol `(1³)` at `p`. -/
theorem mem_splittingSymbolSet_v_cube_add_p_sq_mul_u_cube :
    (⟨p ^ 2, 0, 0, 1⟩ : Cubic ℤ) ∈ splittingSymbolSet p {(1, 3)} := by
  rw [mem_splittingSymbolSet_iff_of_ne_zero (by simp)]
  simpa using _root_.Cubic.splittingSymbol_v_cube (K := ZMod p)

omit [Fact p.Prime] in
/-- The form `v³ + p² u³` does not lie in `U_p`, although it has the splitting symbol `(1³)` at
`p`, like `v³ + p u³ ∈ U_p`: the splitting symbol alone does not decide membership in `U_p`. -/
theorem notMem_davenportHeilbronnSet_v_cube_add_p_sq_mul_u_cube :
    (⟨p ^ 2, 0, 0, 1⟩ : Cubic ℤ) ∉ davenportHeilbronnSet p :=
  notMem_davenportHeilbronnSet_of_sq_dvd_a_of_dvd_b (by simp) (by simp)

end TauCeti.Cubic
