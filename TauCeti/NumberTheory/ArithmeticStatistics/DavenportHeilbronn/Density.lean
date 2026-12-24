/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ArithmeticStatistics.DavenportHeilbronn.SplittingSymbol
public import Mathlib.Data.Set.Card
import Mathlib.Algebra.Group.Pointwise.Set.Card
import Mathlib.RingTheory.ZMod.LocalRing
import TauCeti.Algebra.Polynomial.Cubic.Basic
import TauCeti.Algebra.Polynomial.Cubic.SplittingSymbol.Card
import TauCeti.Algebra.Polynomial.Cubic.SplittingSymbol.RepeatedFactor
import TauCeti.Algebra.Polynomial.Cubic.ZMod
import TauCeti.Data.Set.Card
import TauCeti.Data.ZMod.MulCastHom
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Lift

/-!
# Densities of the Davenport–Heilbronn sets by splitting symbol

Let `p` be a prime. The Davenport–Heilbronn set `U_p` of integral binary cubic forms whose cubic
ring is maximal at `p` (`TauCeti.Cubic.davenportHeilbronnSet p`) is defined modulo `p²`, so its
`p`-adic density, and that of its intersections `U_p(σ) = U_p ∩ T_p(σ)` with the sets of forms of
splitting symbol `σ` at `p`, is the number of residue classes modulo `p²` it contains divided by
`p⁸`. This file counts these classes, following Davenport–Heilbronn and
Bhargava–Shankar–Tsimerman (Lemmas 18 and 19).

* For the unramified symbols `(111)`, `(12)` and `(3)`, the reduction modulo `p` is squarefree,
  and every form is maximal at `p`: `U_p(σ) = T_p(σ)`
  (`TauCeti.Cubic.splittingSymbolSet_subset_davenportHeilbronnSet`), so `U_p(σ)` contains `p⁴`
  classes over each form over `𝔽_p` of symbol `σ`.
* For the ramified symbols `(1²1)` and `(1³)`, move the multiple zero of the reduction to
  `(1 : 0)`, so that `p ∣ a` and `p ∣ b`; then the form is maximal at `p` exactly when `p² ∤ a`
  (`TauCeti.Cubic.mem_davenportHeilbronnSet_iff_not_sq_dvd_a`). This cuts out a proportion
  `(p - 1) / p` of the classes over each form over `𝔽_p`.

With the counts of forms over `𝔽_p` by splitting symbol
(`Cubic.ncard_setOf_splittingSymbol_eq_one_sq_one` and its companions), the densities of
`U_p(1²1)` and `U_p(1³)` are `(p - 1)² (p + 1) / p⁴` and `(p - 1)² (p + 1) / p⁵`, and those of
`U_p` and of `V_p = U_p \ T_p(1³)` are `(1 - p⁻²)(1 - p⁻³)` and `(1 - p⁻²)²`. Their products
over all primes are the constants `1 / (ζ(2) ζ(3))` and `1 / ζ(2)²` of the Davenport–Heilbronn
theorems.

## Main results

* `TauCeti.Cubic.splittingSymbolSet_subset_davenportHeilbronnSet`: `T_p(σ) ⊆ U_p` for `σ` other
  than `(1²1)` and `(1³)`.
* `TauCeti.Cubic.mem_davenportHeilbronnSet_iff_not_sq_dvd_a`: a form nonzero modulo `p` with
  `p ∣ a` and `p ∣ b` lies in `U_p` exactly when `p² ∤ a`.
* `TauCeti.Cubic.davenportHeilbronnSet_inter_splittingSymbolSet` and
  `TauCeti.Cubic.maximalNotTotallyRamifiedSet_eq_preimage`: `U_p(σ)` and `V_p` are the preimages of
  sets of classes modulo `p²`.
* `TauCeti.Cubic.ncard_setOf_mem_davenportHeilbronnResidues_and_splittingSymbol_eq_of_ne`,
  `TauCeti.Cubic.ncard_setOf_mem_davenportHeilbronnResidues_and_splittingSymbol_eq_one_sq_one` and
  `TauCeti.Cubic.ncard_setOf_mem_davenportHeilbronnResidues_and_splittingSymbol_eq_one_cube`: the
  numbers of classes modulo `p²` in `U_p(σ)`: `p⁴` times the number of forms over `𝔽_p` of symbol
  `σ` for `σ ∉ {(1²1), (1³)}`, and `(p - 1)² p⁴ (p + 1)` and `(p - 1)² p³ (p + 1)` for `(1²1)` and
  `(1³)` (BST, Lemma 18).
* `TauCeti.Cubic.ncard_davenportHeilbronnResidues` and
  `TauCeti.Cubic.ncard_setOf_mem_davenportHeilbronnResidues_and_splittingSymbol_ne_one_cube`: `U_p`
  and `V_p` contain `(p² - 1)(p³ - 1) p³` and `(p² - 1)² p⁴` classes modulo `p²` (BST, Lemma 19).

## References

* H. Davenport and H. Heilbronn, *On the density of discriminants of cubic fields. II*,
  Proc. Roy. Soc. London Ser. A **322** (1971), 405–420.
* M. Bhargava, A. Shankar and J. Tsimerman, *On the Davenport–Heilbronn theorems and second
  order terms*, Invent. Math. **193** (2013), 439–499, Lemmas 18 and 19 and their proofs.
-/

public section

open Matrix
open scoped Pointwise

namespace TauCeti.Cubic

variable {p : ℕ} [Fact p.Prime]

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
      rw [Cubic.smul_map, Cubic.map_a, Cubic.map_b, ha, map_zero, ZMod.castHom_apply, hb]
      exact ⟨rfl, rfl⟩⟩
  exact hg.elim h₁ h₂

/-- **Unramified symbols.** An integral binary cubic form whose splitting symbol at `p` is
neither `(1²1)` nor `(1³)` is maximal at `p`: `T_p(σ) ⊆ U_p`, that is `U_p(σ) = T_p(σ)`, for the
symbols `(111)`, `(12)` and `(3)`. -/
theorem splittingSymbolSet_subset_davenportHeilbronnSet {σ : Multiset (ℕ × ℕ)}
    (h₁ : σ ≠ {(1, 2), (1, 1)}) (h₂ : σ ≠ {(1, 3)}) :
    splittingSymbolSet p σ ⊆ davenportHeilbronnSet p := by
  intro P hP
  obtain ⟨hP, hσ⟩ := mem_splittingSymbolSet_iff.mp hP
  rw [davenportHeilbronnSet_eq_preimage_residues]
  exact mem_davenportHeilbronnResidues_of_splittingSymbol_ne
    (by rwa [Cubic.map_castHom_map_intCast])
    (by rwa [Cubic.map_castHom_map_intCast, hσ]) (by rwa [Cubic.map_castHom_map_intCast, hσ])

/-! ### Forms with a multiple zero at `(1 : 0)` -/

/-- **The Davenport–Heilbronn test in normal position.** A class modulo `p²` whose reduction
modulo `p` is nonzero with `a ≡ b ≡ 0 (mod p)` passes the test exactly when `a ≢ 0 (mod p²)`.
The translates that could witness a failure fix `(1 : 0)` modulo `p`, and on those the condition
`a ≡ 0 (mod p²)` does not change. -/
theorem mem_davenportHeilbronnResidues_iff_a_ne_zero {P : Cubic (ZMod (p ^ 2))}
    (hP : P.map (ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p)) ≠ 0)
    (ha : (P.map (ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p))).a = 0)
    (hb : (P.map (ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p))).b = 0) :
    P ∈ davenportHeilbronnResidues p ↔ P.a ≠ 0 := by
  set π := ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p)
  have hπb : π P.b = 0 := by rwa [← Cubic.map_b]
  have hsq : p * p = p ^ 2 := (sq p).symm
  rw [mem_davenportHeilbronnResidues_iff]
  refine ⟨fun h ha₀ ↦ h.2 1 ⟨by rwa [one_smul], by rw [one_smul, ← ZMod.castHom_apply]; exact hπb⟩,
    fun ha₀ ↦ ⟨hP, fun g ⟨hga, hgb⟩ ↦ ha₀ ?_⟩⟩
  -- Modulo `p` the translate keeps the multiple zero at `(1 : 0)`, so `g₀₁ ≡ 0 (mod p)`.
  set gp := GeneralLinearGroup.map π g
  have hgp : (gp • P.map π).a = 0 ∧ (gp • P.map π).b = 0 := by
    rw [Cubic.smul_map, Cubic.map_a, Cubic.map_b, hga, map_zero, ZMod.castHom_apply, hgb]
    exact ⟨rfl, rfl⟩
  have h01 : π (g 0 1) = 0 := by
    rw [← GeneralLinearGroup.map_apply]
    exact (Cubic.smul_a_eq_zero_and_smul_b_eq_zero_iff hP ha hb gp).mp hgp
  -- Then `g₀₀` is a unit, and `(g • P).a = det(g)⁻¹ g₀₀³ a` modulo `p²`.
  have h00 : IsUnit (g 0 0) := by
    refine IsUnit.of_map π _ (Ne.isUnit fun h00 ↦ gp.det_ne_zero ?_)
    simp only [det_fin_two, gp, GeneralLinearGroup.map_apply, h00, h01, zero_mul, sub_zero]
  have hb01 : P.b * g 0 1 = 0 := ZMod.mul_eq_zero_of_castHom_eq_zero p hsq dvd_rfl hπb h01
  have h0101 : g 0 1 * g 0 1 = 0 := ZMod.mul_eq_zero_of_castHom_eq_zero p hsq dvd_rfl h01 h01
  rw [Cubic.smul_a, Units.mul_right_eq_zero] at hga
  have hga' : P.a * g 0 0 ^ 3 = 0 := by
    linear_combination hga - g 0 0 ^ 2 * hb01 - (P.c * g 0 0 + P.d * g 0 1) * h0101
  exact (h00.pow 3).mul_left_eq_zero.mp hga'

/-- **Maximality in normal position.** An integral binary cubic form that is nonzero modulo `p`,
with `p ∣ a` and `p ∣ b`, is maximal at `p` exactly when `p² ∤ a`. -/
theorem mem_davenportHeilbronnSet_iff_not_sq_dvd_a {P : Cubic ℤ}
    (hP : P.map (Int.castRingHom (ZMod p)) ≠ 0) (ha : (p : ℤ) ∣ P.a) (hb : (p : ℤ) ∣ P.b) :
    P ∈ davenportHeilbronnSet p ↔ ¬ (p : ℤ) ^ 2 ∣ P.a := by
  rw [← map_intCast_mem_davenportHeilbronnResidues_iff,
    mem_davenportHeilbronnResidues_iff_a_ne_zero (by rwa [Cubic.map_castHom_map_intCast])
      (by
        rw [Cubic.map_castHom_map_intCast, Cubic.map_a, eq_intCast,
          ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact_mod_cast ha)
      (by
        rw [Cubic.map_castHom_map_intCast, Cubic.map_b, eq_intCast,
          ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact_mod_cast hb),
    Cubic.map_a, eq_intCast, ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow]

/-! ### Counting classes modulo `p²` -/

/-- Over a form modulo `p` with the splitting symbol `(1²1)` or `(1³)` lie `(p - 1) p³` classes
of `davenportHeilbronnResidues p`. -/
private theorem ncard_inter_preimage_singleton_of_splittingSymbol {Q : Cubic (ZMod p)}
    (hQ : Q.splittingSymbol = {(1, 2), (1, 1)} ∨ Q.splittingSymbol = {(1, 3)}) :
    (davenportHeilbronnResidues p ∩
      Cubic.map (ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p)) ⁻¹' {Q}).ncard =
      (p - 1) * p ^ 3 := by
  set π := ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p)
  have hQ0 : Q ≠ 0 := by
    rintro rfl
    rcases hQ with h | h <;> simp at h
  -- Move the multiple zero of `Q` to `(1 : 0)` by `gp`, and lift `gp` to `g` modulo `p²`.
  obtain ⟨gp, ha, hb⟩ := (Cubic.exists_smul_a_eq_zero_and_smul_b_eq_zero_iff hQ0).mpr hQ
  obtain ⟨g, rfl⟩ := GeneralLinearGroup.map_surjective π (ZMod.castHom_surjective _) gp
  have htrans : g • (davenportHeilbronnResidues p ∩ Cubic.map π ⁻¹' {Q}) =
      {P | P.map π = GeneralLinearGroup.map π g • Q ∧ P.a ≠ 0} := by
    ext P
    rw [Set.mem_smul_set_iff_inv_smul_mem, Set.mem_inter_iff,
      smul_mem_davenportHeilbronnResidues_iff, Set.mem_preimage, Set.mem_singleton_iff,
      ← Cubic.smul_map, map_inv, inv_smul_eq_iff, Set.mem_ofPred_eq]
    have hg := (_root_.Cubic.smul_eq_zero_iff (GeneralLinearGroup.map π g)).not.mpr hQ0
    constructor
    · rintro ⟨hP, hPQ⟩
      exact ⟨hPQ, (mem_davenportHeilbronnResidues_iff_a_ne_zero (hPQ ▸ hg) (hPQ ▸ ha)
        (hPQ ▸ hb)).mp hP⟩
    · rintro ⟨hPQ, hPa⟩
      exact ⟨(mem_davenportHeilbronnResidues_iff_a_ne_zero (hPQ ▸ hg) (hPQ ▸ ha)
        (hPQ ▸ hb)).mpr hPa, hPQ⟩
  rw [← Set.ncard_smul_set g, htrans,
    Cubic.ncard_setOf_map_castHom_eq_and_a_ne_zero (sq p).symm (Fact.out : p.Prime).ne_zero
      ha]

/-- Classes of `davenportHeilbronnResidues p` over a set of nonzero forms modulo `p` with
splitting symbols other than `(1²1)` and `(1³)`: `p⁴` over each form. -/
private theorem ncard_inter_preimage_of_forall_ne (T : Set (Cubic (ZMod p)))
    (hT : ∀ Q ∈ T, Q ≠ 0 ∧ Q.splittingSymbol ≠ {(1, 2), (1, 1)} ∧ Q.splittingSymbol ≠ {(1, 3)}) :
    (davenportHeilbronnResidues p ∩
      Cubic.map (ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p)) ⁻¹' T).ncard =
      p ^ 4 * T.ncard := by
  refine Set.ncard_inter_preimage_eq_mul_ncard _ _ fun Q hQ ↦ ?_
  rw [Set.inter_eq_right.mpr fun P hP ↦ ?_]
  · exact Cubic.ncard_setOf_map_castHom_eq (sq p).symm (Fact.out : p.Prime).ne_zero Q
  · obtain ⟨h₀, h₁, h₂⟩ := hT Q hQ
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hP
    exact mem_davenportHeilbronnResidues_of_splittingSymbol_ne (hP ▸ h₀) (hP ▸ h₁) (hP ▸ h₂)

/-- Classes of `davenportHeilbronnResidues p` over a set of forms modulo `p` with splitting
symbols `(1²1)` or `(1³)`: `(p - 1) p³` over each form. -/
private theorem ncard_inter_preimage_of_forall_eq_or (T : Set (Cubic (ZMod p)))
    (hT : ∀ Q ∈ T, Q.splittingSymbol = {(1, 2), (1, 1)} ∨ Q.splittingSymbol = {(1, 3)}) :
    (davenportHeilbronnResidues p ∩
      Cubic.map (ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p)) ⁻¹' T).ncard =
      (p - 1) * p ^ 3 * T.ncard :=
  Set.ncard_inter_preimage_eq_mul_ncard _ _ fun _ hQ ↦
    ncard_inter_preimage_singleton_of_splittingSymbol (hT _ hQ)

/-! ### The sets `U_p(σ)` and `V_p` as residue sets -/

/-- `U_p(σ) = U_p ∩ T_p(σ)` is the set of integral forms whose class modulo `p²` lies in
`davenportHeilbronnResidues p` and reduces modulo `p` to a form of splitting symbol `σ`. Its
density is the number of these classes, counted below, divided by `p⁸`. -/
theorem davenportHeilbronnSet_inter_splittingSymbolSet (σ : Multiset (ℕ × ℕ)) :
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
    map_intCast_mem_davenportHeilbronnResidues_iff, Cubic.map_castHom_map_intCast,
    mem_splittingSymbolSet_iff, not_and]
  exact ⟨fun ⟨hU, h⟩ ↦ ⟨hU, h (map_ne_zero_of_mem_davenportHeilbronnSet hU)⟩,
    fun ⟨hU, h⟩ ↦ ⟨hU, fun _ ↦ h⟩⟩

/-! ### The counts -/

/-- **Unramified symbols.** For a nonempty symbol `σ` other than `(1²1)` and `(1³)`, the classes
modulo `p²` in `U_p(σ)` are all the `p⁴` classes over each form over `𝔽_p` of symbol `σ`. -/
theorem ncard_setOf_mem_davenportHeilbronnResidues_and_splittingSymbol_eq_of_ne
    {σ : Multiset (ℕ × ℕ)} (h₀ : σ ≠ 0) (h₁ : σ ≠ {(1, 2), (1, 1)}) (h₂ : σ ≠ {(1, 3)}) :
    {P : Cubic (ZMod (p ^ 2)) | P ∈ davenportHeilbronnResidues p ∧
        (P.map (ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p))).splittingSymbol = σ}.ncard =
      p ^ 4 * {Q : Cubic (ZMod p) | Q.splittingSymbol = σ}.ncard :=
  ncard_inter_preimage_of_forall_ne {Q | Q.splittingSymbol = σ} fun Q hQ ↦ by
    have hQ' : Q.splittingSymbol = σ := hQ
    exact ⟨fun h ↦ h₀ (by rw [← hQ', h, _root_.Cubic.splittingSymbol_zero]), hQ' ▸ h₁, hQ' ▸ h₂⟩

/-- **Ramified symbols.** For the symbols `(1²1)` and `(1³)`, a proportion `(p - 1) / p` of the
classes modulo `p²` over the forms over `𝔽_p` of symbol `σ` lies in `U_p(σ)`. -/
theorem ncard_setOf_mem_davenportHeilbronnResidues_and_splittingSymbol_eq_of_eq_or
    {σ : Multiset (ℕ × ℕ)} (hσ : σ = {(1, 2), (1, 1)} ∨ σ = {(1, 3)}) :
    {P : Cubic (ZMod (p ^ 2)) | P ∈ davenportHeilbronnResidues p ∧
        (P.map (ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p))).splittingSymbol = σ}.ncard =
      (p - 1) * p ^ 3 * {Q : Cubic (ZMod p) | Q.splittingSymbol = σ}.ncard :=
  ncard_inter_preimage_of_forall_eq_or {Q | Q.splittingSymbol = σ} fun Q hQ ↦ by
    have hQ' : Q.splittingSymbol = σ := hQ
    exact hQ' ▸ hσ

/-- **Davenport–Heilbronn, BST Lemma 18, partially ramified forms.** The set `U_p(1²1)` consists
of `(p - 1)² p⁴ (p + 1)` classes modulo `p²`: its density is `(p - 1)² (p + 1) / p⁴`. -/
theorem ncard_setOf_mem_davenportHeilbronnResidues_and_splittingSymbol_eq_one_sq_one :
    {P : Cubic (ZMod (p ^ 2)) | P ∈ davenportHeilbronnResidues p ∧
        (P.map (ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p))).splittingSymbol =
          {(1, 2), (1, 1)}}.ncard =
      (p - 1) ^ 2 * p ^ 4 * (p + 1) := by
  rw [ncard_setOf_mem_davenportHeilbronnResidues_and_splittingSymbol_eq_of_eq_or (Or.inl rfl),
    _root_.Cubic.ncard_setOf_splittingSymbol_eq_one_sq_one, Nat.card_zmod]
  ring

/-- **Davenport–Heilbronn, BST Lemma 18, totally ramified forms.** The set `U_p(1³)` consists of
`(p - 1)² p³ (p + 1)` classes modulo `p²`: its density is `(p - 1)² (p + 1) / p⁵`. -/
theorem ncard_setOf_mem_davenportHeilbronnResidues_and_splittingSymbol_eq_one_cube :
    {P : Cubic (ZMod (p ^ 2)) | P ∈ davenportHeilbronnResidues p ∧
        (P.map (ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p))).splittingSymbol =
          {(1, 3)}}.ncard =
      (p - 1) ^ 2 * p ^ 3 * (p + 1) := by
  rw [ncard_setOf_mem_davenportHeilbronnResidues_and_splittingSymbol_eq_of_eq_or (Or.inr rfl),
    _root_.Cubic.ncard_setOf_splittingSymbol_eq_one_cube, Nat.card_zmod]
  ring

/-- The symbols `(1²1)` and `(1³)` are distinct. -/
private theorem one_sq_one_ne_one_cube : ({(1, 2), (1, 1)} : Multiset (ℕ × ℕ)) ≠ {(1, 3)} :=
  fun e ↦ by simpa using congrArg Multiset.card e

/-- The nonzero forms over `𝔽_p` with a squarefree reduction, of splitting symbol `(111)`, `(12)`
or `(3)`, number `(p - 1)² p (p + 1)`. -/
private theorem ncard_setOf_ne_zero_and_splittingSymbol_ne :
    {Q : Cubic (ZMod p) | Q ≠ 0 ∧ Q.splittingSymbol ≠ {(1, 2), (1, 1)} ∧
      Q.splittingSymbol ≠ {(1, 3)}}.ncard = (p - 1) ^ 2 * p * (p + 1) := by
  set T : Set (Cubic (ZMod p)) := {Q | Q ≠ 0 ∧ Q.splittingSymbol ≠ {(1, 2), (1, 1)} ∧
    Q.splittingSymbol ≠ {(1, 3)}}
  set S₁ : Set (Cubic (ZMod p)) := {Q | Q.splittingSymbol = {(1, 2), (1, 1)}}
  set S₂ : Set (Cubic (ZMod p)) := {Q | Q.splittingSymbol = {(1, 3)}}
  -- The nonzero forms split into `T`, `S₁` and `S₂`.
  have hdecomp : T ∪ (S₁ ∪ S₂) = Set.univ \ {0} := by
    ext Q
    simp only [T, S₁, S₂, Set.mem_union, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_univ,
      Set.mem_singleton_iff, true_and]
    refine ⟨fun h hQ ↦ ?_, fun hQ ↦ ?_⟩
    · subst hQ
      simp at h
    · tauto
  have hdisj₁ : Disjoint T (S₁ ∪ S₂) := Set.disjoint_left.mpr fun Q hT hS ↦ by
    rcases hS with hS | hS
    · exact hT.2.1 hS
    · exact hT.2.2 hS
  have hdisj₂ : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun Q h₁ h₂ ↦
    one_sq_one_ne_one_cube ((h₁ : _).symm.trans h₂)
  have hcard := congrArg Set.ncard hdecomp
  rw [Set.ncard_union_eq hdisj₁, Set.ncard_union_eq hdisj₂,
    Set.ncard_sdiff_singleton_of_mem (Set.mem_univ _), Set.ncard_univ, Nat.card_cubic,
    Nat.card_zmod, _root_.Cubic.ncard_setOf_splittingSymbol_eq_one_sq_one,
    _root_.Cubic.ncard_setOf_splittingSymbol_eq_one_cube, Nat.card_zmod] at hcard
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  zify [hp, Nat.one_le_pow 4 p (by omega)] at hcard ⊢
  linear_combination hcard

/-- **Davenport–Heilbronn, BST Lemma 19, maximal forms.** The set `U_p` consists of
`(p² - 1)(p³ - 1) p³` classes modulo `p²`: its density is `(1 - p⁻²)(1 - p⁻³)`. -/
theorem ncard_davenportHeilbronnResidues :
    (davenportHeilbronnResidues p).ncard = (p ^ 2 - 1) * (p ^ 3 - 1) * p ^ 3 := by
  set π := ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p)
  set T : Set (Cubic (ZMod p)) := {Q | Q ≠ 0 ∧ Q.splittingSymbol ≠ {(1, 2), (1, 1)} ∧
    Q.splittingSymbol ≠ {(1, 3)}}
  set S : Set (Cubic (ZMod p)) :=
    {Q | Q.splittingSymbol = {(1, 2), (1, 1)}} ∪ {Q | Q.splittingSymbol = {(1, 3)}}
  -- Every class in `davenportHeilbronnResidues p` reduces to a form in `T` or in `S`.
  have hU : davenportHeilbronnResidues p =
      (davenportHeilbronnResidues p ∩ Cubic.map π ⁻¹' T) ∪
        (davenportHeilbronnResidues p ∩ Cubic.map π ⁻¹' S) := by
    rw [← Set.inter_union_distrib_left, ← Set.preimage_union, eq_comm, Set.inter_eq_left]
    intro P hP
    have h0 := (mem_davenportHeilbronnResidues_iff.mp hP).1
    simp only [T, S, Set.mem_preimage, Set.mem_union, Set.mem_ofPred_eq]
    tauto
  have hdisj : Disjoint (davenportHeilbronnResidues p ∩ Cubic.map π ⁻¹' T)
      (davenportHeilbronnResidues p ∩ Cubic.map π ⁻¹' S) :=
    Set.disjoint_left.mpr fun P hT hS ↦ by
      have hT' := hT.2
      have hS' := hS.2
      simp only [T, S, Set.mem_preimage, Set.mem_union, Set.mem_ofPred_eq] at hT' hS'
      tauto
  have hS : S.ncard = (p - 1) * p * (p + 1) + (p - 1) * (p + 1) := by
    have hdisj' : Disjoint {Q : Cubic (ZMod p) | Q.splittingSymbol = {(1, 2), (1, 1)}}
        {Q | Q.splittingSymbol = {(1, 3)}} := Set.disjoint_left.mpr fun Q h₁ h₂ ↦
      one_sq_one_ne_one_cube ((h₁ : _).symm.trans h₂)
    rw [Set.ncard_union_eq hdisj',
      _root_.Cubic.ncard_setOf_splittingSymbol_eq_one_sq_one,
      _root_.Cubic.ncard_setOf_splittingSymbol_eq_one_cube, Nat.card_zmod]
  rw [hU, Set.ncard_union_eq hdisj,
    ncard_inter_preimage_of_forall_ne T fun _ hQ ↦ hQ,
    ncard_inter_preimage_of_forall_eq_or S fun _ hQ ↦ hQ, hS,
    ncard_setOf_ne_zero_and_splittingSymbol_ne]
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  zify [hp, Nat.one_le_pow 2 p (by omega), Nat.one_le_pow 3 p (by omega)]
  ring

/-- **Davenport–Heilbronn, BST Lemma 19, maximal and not totally ramified forms.** The set
`V_p = U_p \ T_p(1³)` consists of `(p² - 1)² p⁴` classes modulo `p²`: its density is
`(1 - p⁻²)²`. -/
theorem ncard_setOf_mem_davenportHeilbronnResidues_and_splittingSymbol_ne_one_cube :
    {P : Cubic (ZMod (p ^ 2)) | P ∈ davenportHeilbronnResidues p ∧
        (P.map (ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p))).splittingSymbol ≠
          {(1, 3)}}.ncard =
      (p ^ 2 - 1) ^ 2 * p ^ 4 := by
  set π := ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p)
  set T : Set (Cubic (ZMod p)) := {Q | Q ≠ 0 ∧ Q.splittingSymbol ≠ {(1, 2), (1, 1)} ∧
    Q.splittingSymbol ≠ {(1, 3)}}
  set S : Set (Cubic (ZMod p)) := {Q | Q.splittingSymbol = {(1, 2), (1, 1)}}
  have hV : {P : Cubic (ZMod (p ^ 2)) | P ∈ davenportHeilbronnResidues p ∧
        (P.map π).splittingSymbol ≠ {(1, 3)}} =
      (davenportHeilbronnResidues p ∩ Cubic.map π ⁻¹' T) ∪
        (davenportHeilbronnResidues p ∩ Cubic.map π ⁻¹' S) := by
    rw [← Set.inter_union_distrib_left, ← Set.preimage_union]
    ext P
    simp only [T, S, Set.mem_inter_iff, Set.mem_preimage, Set.mem_union, Set.mem_ofPred_eq]
    refine ⟨fun ⟨hP, h⟩ ↦ ⟨hP, ?_⟩, fun ⟨hP, h⟩ ↦ ⟨hP, ?_⟩⟩
    · by_cases h₁ : (P.map π).splittingSymbol = {(1, 2), (1, 1)}
      · exact Or.inr h₁
      · exact Or.inl ⟨(mem_davenportHeilbronnResidues_iff.mp hP).1, h₁, h⟩
    · rcases h with h | h
      · exact h.2.2
      · rw [h]
        exact one_sq_one_ne_one_cube
  have hdisj : Disjoint (davenportHeilbronnResidues p ∩ Cubic.map π ⁻¹' T)
      (davenportHeilbronnResidues p ∩ Cubic.map π ⁻¹' S) :=
    Set.disjoint_left.mpr fun P hT hS ↦ hT.2.2.1 hS.2
  rw [hV, Set.ncard_union_eq hdisj,
    ncard_inter_preimage_of_forall_ne T fun _ hQ ↦ hQ,
    ncard_inter_preimage_of_forall_eq_or S fun _ hQ ↦ Or.inl hQ,
    _root_.Cubic.ncard_setOf_splittingSymbol_eq_one_sq_one, Nat.card_zmod,
    ncard_setOf_ne_zero_and_splittingSymbol_ne]
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  zify [hp, Nat.one_le_pow 2 p (by omega)]
  ring

end TauCeti.Cubic
