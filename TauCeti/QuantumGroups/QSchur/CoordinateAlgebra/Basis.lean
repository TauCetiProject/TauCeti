/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import TauCeti.QuantumGroups.QSchur.CoordinateAlgebra.Basic
import Mathlib.LinearAlgebra.Basis.SMul
import Mathlib.Logic.Equiv.Set
import Mathlib.RingTheory.AlgebraTower
import TauCeti.QuantumGroups.QSchur.CoordinateAlgebra.IteratedOre

/-!
# The normally ordered monomial basis of Manin's quantized coordinate algebra

For a commutative ring `R`, a unit `q` of `R`, and a finite linearly ordered type `ι`, this file
constructs the normally ordered monomial basis of Manin's quantized coordinate algebra
`TauCeti.QuantizedCoordinateAlgebra q ι` over `R`.

Following Brundan (3-10) and (3-14), to an exponent matrix `M : Matrix ι ι ℕ` we attach the
normally ordered monomial `TauCeti.QuantizedCoordinateAlgebra.normalMonomial q M`, obtained by
multiplying the powers `x_(i, j) ^ M i j` with `j` in increasing order and, within each column `j`,
`i` in decreasing order. When `ι = Fin n`, this is the product over `j = 0, …, n - 1` of the
products over `i = n - 1, …, 0` of `x_(i, j) ^ M i j`.

To prove that these monomials form a basis over an arbitrary commutative ring `R` and unit `q`,
we first realize `O_q(ι)` as an iterated Ore extension (`TauCeti.OreExtension`) by adjoining the
generators `x_(i, j)` in column-lexicographic order (increasing `j`, then increasing `i`). At
each step `p = (i, j)`, the defining relations express `x_p * x_u` for earlier pairs `u` as
`σ(x_u) * x_p + δ(x_u)`, where `σ` is the scaling endomorphism multiplying `x_u` by `q⁻¹` for each
of the row and column that `u` shares with `p`, and `δ` is the `σ`-derivation sending `x_u` to
`-(q - q⁻¹) • (x_(p.1, u.2) * x_(u.1, p.2))` when `u.1 < p.1` and `u.2 < p.2`, and to `0`
otherwise. Iterating `OreExtension.monomialBasis` yields the column-lexicographic monomial basis;
within each column, reversing the row order rescales every monomial by an explicit power of `q`
(a unit), giving `TauCeti.QuantizedCoordinateAlgebra.normalMonomialBasis`.

## Main definitions

* `TauCeti.QuantizedCoordinateAlgebra.normalMonomial`: the normally ordered monomial `x_M`
  attached to an exponent matrix `M : Matrix ι ι ℕ`.
* `TauCeti.QuantizedCoordinateAlgebra.normalMonomialBasis`: the `R`-basis of `O_q(ι)` formed by
  the normally ordered monomials.

## Main results

* `TauCeti.QuantizedCoordinateAlgebra.normalMonomialBasis_apply`: the `M`-th basis vector is
  `normalMonomial q M`.
* `TauCeti.QuantizedCoordinateAlgebra.linearIndependent_normalMonomial` and
  `TauCeti.QuantizedCoordinateAlgebra.span_range_normalMonomial`: linear independence and spanning
  of the normally ordered monomials.
* `TauCeti.QuantizedCoordinateAlgebra.normalMonomial_fin`: on `Fin n`, `normalMonomial` agrees
  with the explicit `List.finRange` product.

## References

* J. Brundan, *The q-Schur category and polynomial tilting modules for quantum `GL_n`*,
  Pacific J. Math. 336 (2025), 63–112, §3, (3-10) and (3-14).
* J. Brundan, *Dual canonical bases and Kazhdan–Lusztig polynomials*, J. Algebra 306 (2006),
  17–46, §6.
* K. A. Brown and K. R. Goodearl, *Lectures on Algebraic Quantum Groups*, Advanced Courses in
  Mathematics — CRM Barcelona, Birkhäuser, 2002, Chapter I.2, for the iterated Ore extension
  structure and PBW basis of `O_q(M_n)` for general `n`.
* C. Kassel, *Quantum Groups*, Graduate Texts in Mathematics 155, Chapter IV, for the `2 × 2`
  case `M_q(2)`.
-/

public section

namespace TauCeti.QuantizedCoordinateAlgebra

section NormalMonomial

variable {R : Type*} [CommRing R] (q : Rˣ) {ι : Type*} [LinearOrder ι] [Fintype ι]

/-- The normally ordered monomial `x_M` of an exponent matrix `M : Matrix ι ι ℕ`: the product of
`x_(i, j) ^ M i j` with `j` increasing and, within each column `j`, `i` decreasing. -/
noncomputable def normalMonomial (M : Matrix ι ι ℕ) : QuantizedCoordinateAlgebra q ι :=
  ((Finset.univ.sort (· ≤ ·) : List ι).flatMap fun j =>
    (Finset.univ.sort (· ≤ ·) : List ι).reverse.map fun i =>
      fundamentalMatrix q i j ^ M i j).prod

/-- The defining product formula for `normalMonomial`. -/
theorem normalMonomial_def (M : Matrix ι ι ℕ) :
    normalMonomial q M =
      ((Finset.univ.sort (· ≤ ·) : List ι).flatMap fun j =>
        (Finset.univ.sort (· ≤ ·) : List ι).reverse.map fun i =>
          fundamentalMatrix q i j ^ M i j).prod := (rfl)

/-- `normalMonomial q M` is the product of `x_(p.1, p.2) ^ M p.1 p.2` along the normal-order
list of pairs `(i, j)`. -/
theorem normalMonomial_eq_prod_map (M : Matrix ι ι ℕ) :
    normalMonomial q M =
      (((Finset.univ.sort (· ≤ ·) : List ι).flatMap fun j =>
        (Finset.univ.sort (· ≤ ·) : List ι).reverse.map fun i => (i, j)).map fun p =>
          fundamentalMatrix q p.1 p.2 ^ M p.1 p.2).prod := by
  rw [normalMonomial_def, List.map_flatMap]
  congr 2; funext j
  simp only [List.map_map, Function.comp_def]

/-- The normally ordered monomial of the zero matrix is `1`. -/
@[simp]
theorem normalMonomial_zero : normalMonomial q (0 : Matrix ι ι ℕ) = 1 :=
  List.prod_eq_one fun _ hx => by
    simp only [List.mem_flatMap, List.mem_map] at hx
    rcases hx with ⟨_, _, _, _, rfl⟩; simp

/-- On `Fin n`, the normally ordered monomial uses `List.finRange n`. -/
theorem normalMonomial_fin {n : ℕ} (M : Matrix (Fin n) (Fin n) ℕ) :
    normalMonomial q M =
      ((List.finRange n).flatMap fun j =>
        (List.finRange n).reverse.map fun i => fundamentalMatrix q i j ^ M i j).prod := by
  simp only [normalMonomial, Fin.sort_univ]

/-- The normally ordered monomial of `k` times the matrix unit `E_(i, j)` is `x_(i, j) ^ k`. -/
@[simp]
theorem normalMonomial_single (i j : ι) (k : ℕ) :
    normalMonomial q (Matrix.single i j k) = fundamentalMatrix q i j ^ k := by
  rw [normalMonomial, List.flatMap, List.prod_flatten, List.map_map]
  have hcol (b : ι) :
      ((Finset.univ.sort (· ≤ ·) : List ι).reverse.map fun a =>
        fundamentalMatrix q a b ^ Matrix.single i j k a b).prod =
        if b = j then fundamentalMatrix q i j ^ k else 1 := by
    split_ifs with hbj
    · subst hbj
      rw [List.prod_map_eq_pow_single i _ (fun a ha _ => by simp [Ne.symm ha]),
        List.count_eq_one_of_mem (List.nodup_reverse.mpr (Finset.sort_nodup _ _)) (by simp)]
      simp
    · exact List.prod_eq_one fun x hx => by
        rcases List.mem_map.mp hx with ⟨a, _, rfl⟩
        simp [Ne.symm hbj]
  simp only [Function.comp_def, hcol]
  rw [List.prod_map_eq_pow_single j _ (fun b hb _ => by simp [hb]),
    List.count_eq_one_of_mem (Finset.sort_nodup _ _) (by simp)]
  simp

end NormalMonomial


/-! #### Rescaling columns from ascending to descending row order -/

section ColumnReversal

variable {R : Type*} [CommRing R] {ι : Type*} [LinearOrder ι]

private theorem fundamentalMatrix_pow_mul_pow_of_lt (q : Rˣ) {i k j : ι} (hik : i < k) (a b : ℕ) :
    fundamentalMatrix q i j ^ a * fundamentalMatrix q k j ^ b =
      ((q ^ (a * b) : Rˣ) : R) • (fundamentalMatrix q k j ^ b * fundamentalMatrix q i j ^ a) := by
  have hsemi : SemiconjBy (fundamentalMatrix q i j) (fundamentalMatrix q k j)
      (algebraMap R _ (q : R) * fundamentalMatrix q k j) := by
    rw [SemiconjBy, mul_assoc, ← Algebra.smul_def]
    exact (isQuantum_fundamentalMatrix q).mul_eq_smul_mul_of_lt hik
  have h1 : fundamentalMatrix q i j * fundamentalMatrix q k j ^ b =
      ((q ^ b : Rˣ) : R) • (fundamentalMatrix q k j ^ b * fundamentalMatrix q i j) := by
    have hb := (hsemi.pow_right b).eq
    have hc : Commute (algebraMap R (QuantizedCoordinateAlgebra q ι) (q : R))
        (fundamentalMatrix q k j) := Algebra.commutes (q : R) (fundamentalMatrix q k j)
    rw [hc.mul_pow, ← map_pow, ← Algebra.smul_def] at hb
    simpa [Units.val_pow_eq_pow_val] using hb
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ, mul_assoc, h1, mul_smul_comm, ← mul_assoc, ih, smul_mul_assoc, smul_smul,
      mul_assoc, ← pow_succ]
    congr 1
    simp only [Units.val_pow_eq_pow_val, ← pow_add]
    congr 1; ring

private def listInv (f : ι → ℕ) : List ι → ℕ
  | [] => 0
  | a :: l => listInv f l + f a * (l.map f).sum

private theorem col_prod_eq_smul_reverse (q : Rˣ) (j : ι) (f : ι → ℕ) :
    ∀ l : List ι, l.Pairwise (· < ·) →
      (l.map fun i => fundamentalMatrix q i j ^ f i).prod =
        ((q ^ listInv f l : Rˣ) : R) •
          (l.reverse.map fun i => fundamentalMatrix q i j ^ f i).prod
  | [], _ => by simp [listInv]
  | a :: l, hl => by
    rw [List.pairwise_cons] at hl
    have ih := col_prod_eq_smul_reverse q j f l hl.2
    have hcomm (l' : List ι) (hl' : ∀ b ∈ l', a < b) :
        fundamentalMatrix q a j ^ f a * (l'.map fun i => fundamentalMatrix q i j ^ f i).prod =
          ((q ^ (f a * (l'.map f).sum) : Rˣ) : R) •
            ((l'.map fun i => fundamentalMatrix q i j ^ f i).prod *
              fundamentalMatrix q a j ^ f a) := by
      induction l' with
      | nil => simp
      | cons b t iht =>
        simp only [List.map_cons, List.prod_cons, List.sum_cons, mul_add]
        rw [← mul_assoc, fundamentalMatrix_pow_mul_pow_of_lt q (hl' b (List.mem_cons_self ..)),
          smul_mul_assoc, mul_assoc, iht (fun c hc => hl' c (List.mem_cons_of_mem b hc)),
          mul_smul_comm, smul_smul, ← mul_assoc]
        congr 1
        simp only [Units.val_pow_eq_pow_val, ← pow_add]
    simp only [List.map_cons, List.prod_cons, List.reverse_cons, List.map_append,
      List.prod_append, listInv, List.map_nil, List.prod_nil, mul_one]
    rw [ih, mul_smul_comm, hcomm l.reverse (fun b hb => hl.1 b (List.mem_reverse.mp hb)),
      smul_smul]
    congr 1
    simp only [Units.val_pow_eq_pow_val, List.map_reverse, List.sum_reverse, ← pow_add]

end ColumnReversal

/-! #### Inductive column-lexicographic basis -/

section ColLexBasis

variable {R : Type*} [CommRing R] {ι : Type*} [LinearOrder ι] [Fintype ι]

private def colLexList (ι : Type*) [LinearOrder ι] [Fintype ι] : List (ι × ι) :=
  (Finset.univ.sort (· ≤ ·) : List ι).flatMap fun j =>
    (Finset.univ.sort (· ≤ ·) : List ι).map fun i => (i, j)

private theorem mem_colLexList (p : ι × ι) : p ∈ colLexList ι := by
  simp [colLexList, Finset.mem_sort]

private theorem pairwise_colLexList :
    (colLexList ι).Pairwise fun p₁ p₂ => toLex p₁.swap < toLex p₂.swap := by
  unfold colLexList
  rw [List.pairwise_flatMap]
  refine ⟨fun j _ => ?_, ?_⟩
  · rw [List.pairwise_map]
    exact (Finset.sortedLT_sort (Finset.univ : Finset ι)).pairwise.imp fun {a b} h =>
      show toLex (a, j).swap < toLex (b, j).swap from Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, h⟩)
  · exact (Finset.sortedLT_sort (Finset.univ : Finset ι)).pairwise.imp fun hj _ hu _ hv => by
      rcases List.mem_map.mp hu with ⟨i₁, _, rfl⟩
      rcases List.mem_map.mp hv with ⟨i₂, _, rfl⟩
      exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl hj)

private theorem take_colLexList_lt {k : ℕ} (hk : k < (colLexList ι).length) {u : ι × ι}
    (hu : u ∈ (colLexList ι).take k) :
    toLex u.swap < toLex ((colLexList ι)[k]'hk).swap := by
  obtain ⟨iu, hiu, rfl⟩ := List.getElem_of_mem hu
  have hiu_k : iu < k := lt_of_lt_of_le hiu (List.length_take_le k _)
  rw [List.getElem_take]
  exact List.pairwise_iff_getElem.mp (pairwise_colLexList (ι := ι)) iu k
    (lt_trans hiu_k hk) hk hiu_k

private theorem mem_take_of_colLexLt {k : ℕ} (hk : k < (colLexList ι).length) {u : ι × ι}
    (hu : toLex u.swap < toLex ((colLexList ι)[k]'hk).swap) : u ∈ (colLexList ι).take k := by
  obtain ⟨iu, hiu, rfl⟩ := List.getElem_of_mem (mem_colLexList u)
  have hlt : iu < k := by
    by_contra hge
    rcases lt_or_eq_of_le (not_lt.mp hge) with hgt | rfl
    · exact lt_asymm hu
        (List.pairwise_iff_getElem.mp (pairwise_colLexList (ι := ι)) k iu hk hiu hgt)
    · exact lt_irrefl _ hu
  have hiu' : iu < ((colLexList ι).take k).length := by
    rw [List.length_take]
    exact lt_min hlt (lt_trans hlt hk)
  have hget : ((colLexList ι).take k)[iu]'hiu' = (colLexList ι)[iu]'hiu := List.getElem_take
  rw [← hget]
  exact List.getElem_mem hiu'

private theorem set_take_succ {k : ℕ} (hk : k < (colLexList ι).length) :
    {u : ι × ι | u ∈ (colLexList ι).take (k + 1)} =
      insert ((colLexList ι)[k]'hk) {u : ι × ι | u ∈ (colLexList ι).take k} := by
  ext u
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff]
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.mem_append,
    List.mem_singleton, or_comm]

private def partialColLexMonomial (q : Rˣ) (k : ℕ)
    (e : ↥{u : ι × ι | u ∈ (colLexList ι).take k} → ℕ) :
    PartialOq q {u : ι × ι | u ∈ (colLexList ι).take k} :=
  (((colLexList ι).take k).attach.map fun u =>
    partialGen q {u : ι × ι | u ∈ (colLexList ι).take k} ⟨u.val, u.property⟩ ^
      e ⟨u.val, u.property⟩).prod

private theorem partialColLexBasis_step_apply (q : Rˣ) {k : ℕ} (hk' : k < (colLexList ι).length)
    (bk : Module.Basis (↥{u : ι × ι | u ∈ (colLexList ι).take k} → ℕ) R
      (PartialOq q {u : ι × ι | u ∈ (colLexList ι).take k}))
    (hbk : ∀ e, bk e = partialColLexMonomial q k e)
    (g : ↥{u : ι × ι | u ∈ (colLexList ι).take (k + 1)} → ℕ) :
    let p := (colLexList ι)[k]'hk'
    let Sk := {u : ι × ι | u ∈ (colLexList ι).take k}
    let Sk1 := {u : ι × ι | u ∈ (colLexList ι).take (k + 1)}
    let eqSet : Sk1 = insert p Sk := set_take_succ hk'
    partialSetCongr q eqSet.symm
        (partialIncl q Sk p
          (bk fun u => g ⟨u.val, (Set.ext_iff.mp eqSet u.val).mpr (Or.inr u.property)⟩)) *
      partialGen q Sk1 ⟨p, (Set.ext_iff.mp eqSet p).mpr (Or.inl rfl)⟩ ^
        g ⟨p, (Set.ext_iff.mp eqSet p).mpr (Or.inl rfl)⟩ =
      partialColLexMonomial q (k + 1) g := by
  intro p Sk Sk1 eqSet
  rw [hbk, partialColLexMonomial, partialColLexMonomial]
  have htake : (colLexList ι).take (k + 1) = (colLexList ι).take k ++ [p] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hk', Option.toList_some]
  classical
  let F : ι × ι → PartialOq q Sk1 := fun u =>
    if h : u ∈ Sk1 then partialGen q Sk1 ⟨u, h⟩ ^ g ⟨u, h⟩ else 1
  have hmap : partialSetCongr q eqSet.symm (partialIncl q Sk p
      (((colLexList ι).take k).attach.map (fun u =>
        partialGen q Sk ⟨u.val, u.property⟩ ^
          g ⟨u.val, (Set.ext_iff.mp eqSet u.val).mpr (Or.inr u.property)⟩)).prod) =
      (((colLexList ι).take k).map F).prod := by
    rw [map_list_prod, map_list_prod, List.map_map, List.map_map]
    congr 1; refine List.ext_getElem (by simp) fun m hm₁ _ => ?_
    simp only [List.getElem_map, List.getElem_attach, Function.comp_apply, map_pow,
      partialIncl_gen, partialSetCongr_gen, F]
    have hmemm : ((colLexList ι).take k)[m]'(by simpa using hm₁) ∈ Sk1 :=
      (Set.ext_iff.mp eqSet _).mpr (Or.inr (List.getElem_mem _))
    simp only [hmemm, ↓reduceDIte]
  have hrhs : (((colLexList ι).take (k + 1)).attach.map fun u =>
        partialGen q Sk1 ⟨u.val, u.property⟩ ^ g ⟨u.val, u.property⟩).prod =
      (((colLexList ι).take (k + 1)).map F).prod := by
    congr 1; refine List.ext_getElem (by simp) fun m hm₁ _ => ?_
    simp only [List.getElem_map, List.getElem_attach, F]
    have hmemm : ((colLexList ι).take (k + 1))[m]'(by simpa using hm₁) ∈ Sk1 := List.getElem_mem _
    simp only [hmemm, ↓reduceDIte]
  rw [hrhs, congrArg (fun L => (L.map F).prod) htake, List.map_append, List.map_singleton,
    List.prod_append, List.prod_singleton]
  have hp_mem : p ∈ Sk1 := (Set.ext_iff.mp eqSet p).mpr (Or.inl rfl)
  simp only [F, hp_mem, ↓reduceDIte]
  exact congrArg (· * _) hmap

private noncomputable def stepIdxEquiv {k : ℕ} (hk' : k < (colLexList ι).length) :
    ((↥{u : ι × ι | u ∈ (colLexList ι).take k} → ℕ) × ℕ) ≃
      (↥{u : ι × ι | u ∈ (colLexList ι).take (k + 1)} → ℕ) := by
  classical
  have hp_not_mem : (colLexList ι)[k]'hk' ∉ {u : ι × ι | u ∈ (colLexList ι).take k} :=
    fun h => lt_irrefl _ (take_colLexList_lt hk' h)
  let eSet : ↥{u : ι × ι | u ∈ (colLexList ι).take (k + 1)} ≃
      ↥{u : ι × ι | u ∈ (colLexList ι).take k} ⊕ PUnit :=
    (Set.equivOfEq (set_take_succ hk')).trans (Equiv.Set.insert hp_not_mem)
  exact ((Equiv.arrowCongr eSet (Equiv.refl ℕ)).trans
    ((Equiv.sumArrowEquivProdArrow _ _ ℕ).trans
      (Equiv.prodCongr (Equiv.refl _) (Equiv.punitArrowEquiv ℕ)))).symm

private theorem stepIdxEquiv_symm_fst {k : ℕ} (hk' : k < (colLexList ι).length)
    (g : ↥{u : ι × ι | u ∈ (colLexList ι).take (k + 1)} → ℕ)
    (u : ↥{u : ι × ι | u ∈ (colLexList ι).take k}) :
    ((stepIdxEquiv hk').symm g).1 u =
      g ⟨u.val, (Set.ext_iff.mp (set_take_succ hk') u.val).mpr (Or.inr u.property)⟩ := by
  classical simp [stepIdxEquiv, Set.equivOfEq]; rfl

private theorem stepIdxEquiv_symm_snd {k : ℕ} (hk' : k < (colLexList ι).length)
    (g : ↥{u : ι × ι | u ∈ (colLexList ι).take (k + 1)} → ℕ) :
    ((stepIdxEquiv hk').symm g).2 =
      g ⟨(colLexList ι)[k]'hk',
        (Set.ext_iff.mp (set_take_succ hk') ((colLexList ι)[k]'hk')).mpr (Or.inl rfl)⟩ := by
  classical
  simp [stepIdxEquiv, Equiv.punitArrowEquiv, Equiv.sumArrowEquivProdArrow, Equiv.arrowCongr,
    Set.equivOfEq]
  rfl

private noncomputable def partialColLexBasisSucc (q : Rˣ) {k : ℕ} (hk' : k < (colLexList ι).length)
    (bk : Module.Basis (↥{u : ι × ι | u ∈ (colLexList ι).take k} → ℕ) R
      (PartialOq q {u : ι × ι | u ∈ (colLexList ι).take k}))
    (hbk : ∀ e, bk e = partialColLexMonomial q k e) :
    { b : Module.Basis (↥{u : ι × ι | u ∈ (colLexList ι).take (k + 1)} → ℕ) R
        (PartialOq q {u : ι × ι | u ∈ (colLexList ι).take (k + 1)}) //
      ∀ e, b e = partialColLexMonomial q (k + 1) e } := by
  let p := (colLexList ι)[k]'hk'
  let Sk := {u : ι × ι | u ∈ (colLexList ι).take k}
  let Sk1 := {u : ι × ι | u ∈ (colLexList ι).take (k + 1)}
  have hp : ∀ u ∈ Sk, toLex u.swap < toLex p.swap := fun _ hu => take_colLexList_lt hk' hu
  have hmem : ∀ {u}, toLex u.swap < toLex p.swap → u ∈ Sk := fun hu => mem_take_of_colLexLt hk' hu
  have eqSet : Sk1 = insert p Sk := set_take_succ hk'
  let oreEq := stepOreEquiv (q := q) hp hmem
  let bOre := bk.smulTower (OreExtension.monomialBasis (σ := stepSigma q Sk p)
    (δ := stepDelta hp hmem))
  let castEquiv := partialSetCongr q eqSet.symm
  let bNext : Module.Basis (Sk1 → ℕ) R (PartialOq q Sk1) :=
    (bOre.map (oreEq.symm.trans castEquiv).toLinearEquiv).reindex (stepIdxEquiv hk')
  refine ⟨bNext, fun g => ?_⟩
  have hval : bNext g =
      castEquiv (partialIncl q Sk p (bk ((stepIdxEquiv hk').symm g).1)) *
        partialGen q Sk1 ⟨p, (Set.ext_iff.mp eqSet p).mpr (Or.inl rfl)⟩ ^
          ((stepIdxEquiv hk').symm g).2 := by
    simp only [bNext, bOre, Module.Basis.reindex_apply, Module.Basis.map_apply,
      Module.Basis.smulTower_apply, OreExtension.monomialBasis_apply, OreExtension.smul_eq_C_mul,
      ← OreExtension.X_pow_eq_monomial, AlgEquiv.toLinearEquiv_apply, AlgEquiv.trans_apply,
      map_mul, map_pow]
    rw [stepOreEquiv_symm_C, stepOreEquiv_symm_X, partialSetCongr_gen]
  have hf : ((stepIdxEquiv hk').symm g).1 =
      fun u => g ⟨u.val, (Set.ext_iff.mp eqSet u.val).mpr (Or.inr u.property)⟩ :=
    funext (stepIdxEquiv_symm_fst hk' g)
  rw [hval, hf, stepIdxEquiv_symm_snd hk' g]
  exact partialColLexBasis_step_apply q hk' bk hbk g

private noncomputable def partialColLexBasis (q : Rˣ) :
    ∀ (k : ℕ), k ≤ (colLexList ι).length →
      { b : Module.Basis (↥{u : ι × ι | u ∈ (colLexList ι).take k} → ℕ) R
          (PartialOq q {u : ι × ι | u ∈ (colLexList ι).take k}) //
        ∀ e, b e = partialColLexMonomial q k e }
  | 0, _ => by
    have hempty : {u : ι × ι | u ∈ (colLexList ι).take 0} = (∅ : Set (ι × ι)) := by ext u; simp
    haveI : IsEmpty ↥{u : ι × ι | u ∈ (colLexList ι).take 0} :=
      ⟨fun u => by have := u.property; simp at this⟩
    letI : Unique (↥{u : ι × ι | u ∈ (colLexList ι).take 0} → ℕ) := inferInstance
    let eEq := (partialSetCongr (R := R) (ι := ι) q hempty).trans (partialEmptyEquiv q)
    refine ⟨(Module.Basis.singleton _ R).map eEq.symm.toLinearEquiv, fun _ => ?_⟩
    rw [Module.Basis.map_apply, Module.Basis.singleton_apply, AlgEquiv.toLinearEquiv_apply, map_one]
    unfold partialColLexMonomial
    exact (List.prod_eq_one fun _ h => by
      rcases List.mem_map.mp h with ⟨⟨_, hu⟩, _, _⟩; simp at hu).symm
  | k + 1, hk =>
    let ⟨bk, hbk⟩ := partialColLexBasis q k (le_of_lt hk)
    partialColLexBasisSucc q hk bk hbk

private noncomputable def colLexMonomial (q : Rˣ) (M : Matrix ι ι ℕ) :
    QuantizedCoordinateAlgebra q ι :=
  ((colLexList ι).map fun p => fundamentalMatrix q p.1 p.2 ^ M p.1 p.2).prod

private theorem colLexTakeUniv (ι : Type*) [LinearOrder ι] [Fintype ι] :
    {u : ι × ι | u ∈ (colLexList ι).take (colLexList ι).length} = Set.univ := by
  ext u; simp [mem_colLexList]

private def colLexIdxEquiv (ι : Type*) [LinearOrder ι] [Fintype ι] :
    (↥{u : ι × ι | u ∈ (colLexList ι).take (colLexList ι).length} → ℕ) ≃ Matrix ι ι ℕ :=
  (Equiv.arrowCongr ((Set.equivOfEq (colLexTakeUniv ι)).trans (Equiv.Set.univ _)) (Equiv.refl ℕ))
    |>.trans (Equiv.curry ι ι ℕ)

private theorem colLexIdxEquiv_symm_apply (M : Matrix ι ι ℕ)
    (u : ↥{u : ι × ι | u ∈ (colLexList ι).take (colLexList ι).length}) :
    (colLexIdxEquiv ι).symm M u = M u.val.1 u.val.2 := (rfl)

private noncomputable def colLexBasis (q : Rˣ) :
    Module.Basis (Matrix ι ι ℕ) R (QuantizedCoordinateAlgebra q ι) :=
  let N := (colLexList ι).length
  let castUniv := partialSetCongr (R := R) (ι := ι) q (colLexTakeUniv ι)
  ((partialColLexBasis (R := R) (ι := ι) q N le_rfl).val.map
    (castUniv.trans (partialUnivEquiv q)).toLinearEquiv).reindex (colLexIdxEquiv ι)

private theorem colLexBasis_apply (q : Rˣ) (M : Matrix ι ι ℕ) :
    colLexBasis q M = colLexMonomial q M := by
  unfold colLexBasis colLexMonomial
  simp only [Module.Basis.reindex_apply, Module.Basis.map_apply, AlgEquiv.toLinearEquiv_apply,
    AlgEquiv.trans_apply]
  rw [(partialColLexBasis (R := R) (ι := ι) q (colLexList ι).length le_rfl).property]
  unfold partialColLexMonomial
  rw [map_list_prod, map_list_prod, List.map_map, List.map_map]
  congr 1
  apply List.ext_getElem (by simp)
  intro m hm₁ hm₂
  simp only [List.getElem_map, List.getElem_attach, Function.comp_apply, map_pow,
    partialSetCongr_gen, partialUnivEquiv_gen, colLexIdxEquiv_symm_apply, List.getElem_take]

private def totalInv (M : Matrix ι ι ℕ) : ℕ :=
  ((Finset.univ.sort (· ≤ ·) : List ι).map fun j =>
    listInv (fun i => M i j) (Finset.univ.sort (· ≤ ·) : List ι)).sum

private theorem colLexMonomial_eq_smul_normalMonomial (q : Rˣ) (M : Matrix ι ι ℕ) :
    colLexMonomial q M = ((q ^ totalInv M : Rˣ) : R) • normalMonomial q M := by
  have hcolLex : colLexMonomial q M =
      ((Finset.univ.sort (· ≤ ·) : List ι).map fun j =>
        ((Finset.univ.sort (· ≤ ·) : List ι).map fun i =>
          fundamentalMatrix q i j ^ M i j).prod).prod := by
    rw [colLexMonomial, colLexList, List.map_flatMap, List.flatMap,
      List.prod_flatten, List.map_map]
    simp only [List.map_map, Function.comp_def]
  have hnorm : normalMonomial q M =
      ((Finset.univ.sort (· ≤ ·) : List ι).map fun j =>
        ((Finset.univ.sort (· ≤ ·) : List ι).reverse.map fun i =>
          fundamentalMatrix q i j ^ M i j).prod).prod := by
    rw [normalMonomial, List.flatMap, List.prod_flatten, List.map_map]
    simp only [Function.comp_def]
  rw [hcolLex, hnorm, totalInv]
  suffices hstep : ∀ L : List ι,
      (L.map fun j => ((Finset.univ.sort (· ≤ ·) : List ι).map fun i =>
        fundamentalMatrix q i j ^ M i j).prod).prod =
        ((q ^ (L.map fun j => listInv (fun i => M i j) (Finset.univ.sort (· ≤ ·) : List ι)).sum :
            Rˣ) : R) •
          (L.map fun j => ((Finset.univ.sort (· ≤ ·) : List ι).reverse.map fun i =>
            fundamentalMatrix q i j ^ M i j).prod).prod from hstep _
  intro L
  induction L with
  | nil => simp
  | cons j L ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    rw [col_prod_eq_smul_reverse q j (fun i => M i j) _
      (Finset.sortedLT_sort (Finset.univ : Finset ι)).pairwise, ih, smul_mul_assoc,
      mul_smul_comm, smul_smul]
    congr 1
    simp only [Units.val_pow_eq_pow_val, ← pow_add]

private theorem normalMonomial_eq_inv_smul_colLexMonomial (q : Rˣ) (M : Matrix ι ι ℕ) :
    normalMonomial q M = (((q ^ totalInv M)⁻¹ : Rˣ) : R) • colLexMonomial q M := by
  rw [colLexMonomial_eq_smul_normalMonomial, smul_smul, Units.inv_mul, one_smul]

end ColLexBasis


section BasisAPI

variable {R : Type*} [CommRing R] (q : Rˣ) {ι : Type*} [LinearOrder ι] [Fintype ι]

/-- The `R`-basis of Manin's quantized coordinate algebra `O_q(ι)` formed by the normally ordered
monomials `x_M`, indexed by exponent matrices `M : Matrix ι ι ℕ`. -/
noncomputable def normalMonomialBasis :
    Module.Basis (Matrix ι ι ℕ) R (QuantizedCoordinateAlgebra q ι) :=
  (colLexBasis q).unitsSMul fun M => (q ^ totalInv M)⁻¹

/-- The `M`-th basis vector of `normalMonomialBasis` is `normalMonomial q M`. -/
theorem normalMonomialBasis_apply (M : Matrix ι ι ℕ) :
    normalMonomialBasis q M = normalMonomial q M := by
  simp only [normalMonomialBasis, Module.Basis.unitsSMul_apply, colLexBasis_apply]
  exact (normalMonomial_eq_inv_smul_colLexMonomial q M).symm

/-- Coercing `normalMonomialBasis q` to a function yields `normalMonomial q`. -/
@[simp]
theorem coe_normalMonomialBasis :
    ⇑(normalMonomialBasis q (ι := ι)) = normalMonomial q :=
  funext (normalMonomialBasis_apply q)

/-- The coordinates of `normalMonomial q M` in `normalMonomialBasis q` are `Finsupp.single M 1`. -/
@[simp]
theorem normalMonomialBasis_repr_normalMonomial (M : Matrix ι ι ℕ) :
    (normalMonomialBasis q).repr (normalMonomial q M) = Finsupp.single M 1 := by
  rw [← normalMonomialBasis_apply, Module.Basis.repr_self]

/-- The normally ordered monomials are linearly independent over `R`. -/
theorem linearIndependent_normalMonomial :
    LinearIndependent R (normalMonomial q (ι := ι)) := by
  rw [← coe_normalMonomialBasis]; exact (normalMonomialBasis q).linearIndependent

/-- The normally ordered monomials span `O_q(ι)` over `R`. -/
theorem span_range_normalMonomial :
    Submodule.span R (Set.range (normalMonomial q (ι := ι))) = ⊤ := by
  rw [← coe_normalMonomialBasis]; exact (normalMonomialBasis q).span_eq

instance {R : Type*} [CommRing R] (q : Rˣ) {ι : Type*} [LinearOrder ι] [Finite ι] :
    Module.Free R (QuantizedCoordinateAlgebra q ι) := by
  have := Fintype.ofFinite ι
  exact Module.Free.of_basis (normalMonomialBasis q)

end BasisAPI

end TauCeti.QuantizedCoordinateAlgebra

end
