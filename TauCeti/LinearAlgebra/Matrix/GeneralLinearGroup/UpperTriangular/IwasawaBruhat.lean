/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Archimedean.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.DominantTorus.Localization
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Valuation
public import TauCeti.LinearAlgebra.Matrix.Permutation

import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Transvection
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Bruhat
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Normalizer
import TauCeti.LinearAlgebra.Matrix.OneSubVecMulVec
import TauCeti.LinearAlgebra.Matrix.Transvection.Basic

/-!
# The Iwasawa–Bruhat and Iwahori–Bruhat decompositions of `GL_m` over a valued field

Let `K` be a field with a valuation subring `𝒪` (for instance the ring of integers of a
nonarchimedean local field), and let `I₁ ⊆ GL_m(K)` be the image of the pro-`p` Iwahori subgroup
`TauCeti.iwahoriOne m 𝒪` of `GL_m(𝒪)`: the integral invertible matrices that are upper
unitriangular modulo the maximal ideal. In terms of the valuation `v` of `𝒪`, a matrix `k ∈ GL_m(K)`
lies in `I₁` exactly when all its entries have `v ≤ 1`, its entries below the diagonal have
`v < 1`, and `v (k i i - 1) < 1` for every `i` (imported as `TauCeti.mem_map_iwahoriOne_iff` from
`UpperTriangular.Iwahori.Valuation`).

The **Iwasawa–Bruhat decomposition** says that every `g ∈ GL_m(K)` factors as

`g = u * t * σ * k`,

with `u` upper unitriangular over `K`, `t` diagonal, `σ` a permutation matrix and `k ∈ I₁`; and
that for `g ∈ I₁` the factor `u` can be chosen in `I₁` with `u⁻¹ * g` lower triangular (the
Iwahori factorization of `I₁`). It is a decomposition `GL_m(K) = U(K) · N · I₁` along the
pro-`p` Iwahori subgroup, `N` the monomial matrices, without any Bruhat–Tits theory.

## The construction

Call `p` the *pivot* of a nonzero vector `x : m → K` if `p` is the first index at which `v ∘ x`
takes its largest value. A row of `k ∈ I₁` has its pivot at the
diagonal, and a row of `t * σ * k` is a nonzero multiple of a row of `k`. So `g = u * t * σ * k`
says exactly that the rows of `u⁻¹ * g` have pairwise distinct pivots, and then `t`, `σ` and `k`
are read off these rows. The rows are produced by elimination from the bottom up:

* for a subspace `W` of `K^m`, vectors of `W` with pairwise distinct pivots are linearly
  independent (an ultrametric argument at the first pivot of largest weight), while a nonzero
  vector of `W` vanishing at all pivots of `W` is impossible; so the set `P(W)` of pivots of the
  nonzero vectors of `W` has `dim W` elements and restriction to `P(W)` is an isomorphism
  `W ≃ K^{P(W)}`;
* for each row `g_i`, subtract the vector of `W_{i+1} = span (g_j)_{j > i}` that agrees with
  `g_i` on `P(W_{i+1})`. The difference is nonzero and vanishes on `P(W_{i+1})`, so its pivot
  lies in `P(W_i) \ P(W_{i+1})`; these sets are disjoint for distinct `i`.

For `g ∈ I₁` the Iwahori factorization
`TauCeti.exists_mem_upperUnitriangularGroup_isLowerTriangular_inv_mul` over `𝒪` gives the
factor `u`, with `t = σ = 1`.

The **Iwahori–Bruhat decomposition** `GL_m(K) = I₁ · N · I₁` is proved by elimination as well.
Among the entries of largest valuation of `g` one takes the leftmost in the lowest row that
contains one; operations of `I₁` on the rows and the columns then clear its row and its column, and
one continues with the remaining rows.

The file also establishes stability of `I₁` under conjugation by an adjacent transposition
(after a right transvection adjustment), which feeds into the pro-`p` Iwahori–Hecke quadratic
relation.

## Main results

* `TauCeti.conj_swap_mem_map_iwahoriOne_of_valuation_lt_one`: conjugating `g ∈ I₁` by an adjacent
  transposition `a ⋖ b` stays in `I₁` whenever `v (g a b) < 1`.
* `TauCeti.exists_conj_swap_mul_transvectionUnit_mem_map_iwahoriOne`: every `g ∈ I₁` admits
  `c ∈ 𝒪` such that conjugating `g * x_{ab}(c)` by an adjacent transposition stays in `I₁`.
* `TauCeti.exists_eq_mul_diagGL_mul_permutationGL_mul`: the Iwasawa–Bruhat decomposition
  `g = u * t * σ * k`.
* `TauCeti.exists_eq_mul_diagGL_mul_permutationGL_mul_and_isLowerTriangular`: the same
  decomposition, with `u ∈ I₁` and `u⁻¹ * g` lower triangular when `g ∈ I₁`.
* `TauCeti.exists_eq_mul_diagGL_mul_permutationGL_mul_mem_map_iwahoriOne`: the Iwahori–Bruhat
  decomposition `g = x * t * σ * y` with `x, y ∈ I₁`.
* `TauCeti.exists_mem_iwahoriOne_eq_mul_permutationGL_mul`: the Bruhat decomposition
  `g = x * σ * b` of `GL_n(R)` for a local ring `R`, with `x` in the pro-`p` Iwahori subgroup of
  `GL_n(R)` and `b` upper triangular.
* `TauCeti.exists_contracting_decomposition_iwahoriOne`: when `[MulArchimedean 𝒪.ValueGroupˣ]` and
  `s` is strictly dominant, every `g ∈ GL_m(K)` factors as `g = u * t * w * k` with
  `w ∈ Set.range permutationGL`, `k ∈ I₁`, eventually
  `GeneralLinearGroup.diagonal s ^ n * u * (GeneralLinearGroup.diagonal s ^ n)⁻¹ ∈ I₁`,
  and eventually `GeneralLinearGroup.diagonal s ^ n * t ∈ T⁺`.

## References

* N. Iwahori and H. Matsumoto, *On some Bruhat decomposition and the structure of the Hecke rings
  of p-adic Chevalley groups*, Publ. Math. IHÉS 25 (1965), §2.
* W. Casselman, *Introduction to admissible representations of p-adic groups: `GL_n`*, notes,
  §13.
* The Iwasawa–Bruhat proof route follows [grh-lean](https://github.com/lsernau/grh-lean)
  (Apache 2.0), `grh/src/Lib/LocalGL/Iwahori/ParahoricStructure.lean`
  (`New.exists_row_reduction`, `New.exists_iwasawa_bruhat`), formalized independently here;
  `TauCeti.conj_swap_mem_map_iwahoriOne_of_valuation_lt_one` and
  `TauCeti.exists_conj_swap_mul_transvectionUnit_mem_map_iwahoriOne` are adapted from
  `grh/src/Lib/LocalGL/Iwahori/QuadraticRelation.lean` (`New.exists_swap_conj_mem_proIwahori`,
  Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

namespace TauCeti

open Matrix

variable {K : Type*} [Field K] (A : ValuationSubring K) {m : Type*} [Fintype m] [LinearOrder m]

/-! ### Adjacent transpositions in `I₁` -/

/-- For adjacent indices `a ⋖ b`, conjugating an element `g` of the image of `iwahoriOne m A`
inside `GL_m(K)` by `permutationGL (Equiv.swap a b)` stays in that image whenever the `(a, b)`
entry of `g` has valuation `< 1`. -/
theorem conj_swap_mem_map_iwahoriOne_of_valuation_lt_one {a b : m} (hab : a ⋖ b)
    {g : GL m K} (hg : g ∈ (iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K)))
    (hgab : A.valuation ((g : Matrix m m K) a b) < 1) :
    MulAut.conj (permutationGL (Equiv.swap a b)) g ∈
      (iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K)) := by
  obtain ⟨g', hg', rfl⟩ := Subgroup.mem_map.mp hg
  refine Subgroup.mem_map.mpr ⟨MulAut.conj (permutationGL (Equiv.swap a b)) g', ?_, ?_⟩
  · rw [← comap_generalLinearGroupMap_residue_upperUnitriangularGroup, Subgroup.mem_comap] at hg' ⊢
    let gr := GeneralLinearGroup.map (IsLocalRing.residue A) g'
    have hgr_ut : (gr : Matrix m m (IsLocalRing.ResidueField A)).IsUpperUnitriangular :=
      UpperUnitriangularGroup.mem_iff.mp hg'
    have hgr_ab : (gr : Matrix m m (IsLocalRing.ResidueField A)) a b = 0 := by
      simp only [gr, GeneralLinearGroup.map_apply]
      rw [IsLocalRing.residue_eq_zero_iff, A.valuation_lt_one_iff]
      simpa [GeneralLinearGroup.map_apply, ValuationSubring.algebraMap_apply] using hgab
    have hconj_eq :
        GeneralLinearGroup.map (IsLocalRing.residue A)
            (MulAut.conj (permutationGL (Equiv.swap a b)) g') =
          MulAut.conj (permutationGL (Equiv.swap a b)) gr := by
      simp [gr, MulAut.conj_apply, map_permutationGL]
    rw [hconj_eq, UpperUnitriangularGroup.mem_iff, Matrix.isUpperUnitriangular_iff]
    refine ⟨?_, fun i ↦ ?_⟩
    · exact UpperTriangularGroup.mem_iff.mp <| by
        simpa only [MulAut.conj_apply, permutationGL_swap_inv] using
          UpperTriangularGroup.conj_swap_mem_of_apply_eq_zero hab
            (UpperTriangularGroup.mem_iff.mpr hgr_ut.isUpperTriangular) hgr_ab
    · rw [MulAut.conj_apply, permutationGL_mul_mul_inv]
      simpa [Equiv.symm_swap] using hgr_ut.apply_diag (Equiv.swap a b i)
  · simp [MulAut.conj_apply, map_permutationGL]

/-- For adjacent indices `a ⋖ b` in a finite linear order `m` and `g` in the image of the pro-`p`
Iwahori subgroup `iwahoriOne m A` inside `GL_m(K)`, there exists `c : A` such that conjugating
`g * x_{ab}(c)` by the transposition `permutationGL (Equiv.swap a b)` stays in that image. -/
theorem exists_conj_swap_mul_transvectionUnit_mem_map_iwahoriOne {a b : m} (hab : a ⋖ b)
    {g : GL m K}
    (hg : g ∈ (iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K))) :
    ∃ c : A,
      MulAut.conj (permutationGL (Equiv.swap a b)) (g * transvectionUnit hab.ne (c : K)) ∈
        (iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K)) := by
  obtain ⟨hg_int, -, -⟩ := (mem_map_iwahoriOne_iff (A := A)).mp hg
  have hgaa_val : A.valuation (g a a) = 1 := valuation_diag_eq_one_of_mem_map_iwahoriOne hg a
  have hgaa_ne : g a a ≠ 0 := fun h0 ↦ by simp [h0] at hgaa_val
  let c : K := -(g a b) / g a a
  have hc : A.valuation c ≤ 1 := by
    simp only [c, map_div₀, Valuation.map_neg, hgaa_val, div_one]
    exact hg_int a b
  refine ⟨⟨c, (A.valuation_le_one_iff _).mp hc⟩, ?_⟩
  have hgc : g * transvectionUnit hab.ne c ∈
      (iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K)) :=
    Subgroup.mul_mem _ hg (transvectionUnit_mem_map_iwahoriOne (A := A) hab.ne (.inr ⟨hc, hab.lt⟩))
  have hzero : A.valuation (((g * transvectionUnit hab.ne c : GL m K) : Matrix m m K) a b) < 1 := by
    have hkill := Matrix.mul_one_add_single_neg_inv_mul_apply_eq_zero (g : Matrix m m K) (b := b)
      (u := Units.mk0 (g a a) hgaa_ne) (Units.val_mk0 _).symm
    have hcoeff : c = -((↑(Units.mk0 (g a a) hgaa_ne)⁻¹ : K) * g a b) := by
      simp [c, neg_div, inv_mul_eq_div]
    rw [Units.val_mul, coe_transvectionUnit_eq_one_add_single, hcoeff, hkill, map_zero]
    exact zero_lt_one
  exact conj_swap_mem_map_iwahoriOne_of_valuation_lt_one (A := A) hab hgc hzero

/-! ### Pivots -/

/-- `p` is the *pivot* of `x`: the entry `x p` is nonzero, and `p` is the first index at which
the valuation of the entries of `x` is largest. -/
private def IsPivot (x : m → K) (p : m) : Prop :=
  x p ≠ 0 ∧ (∀ j, A.valuation (x j) ≤ A.valuation (x p)) ∧
    ∀ j < p, A.valuation (x j) < A.valuation (x p)

omit [Fintype m] in
/-- Every nonzero vector has a pivot. -/
private theorem exists_isPivot [Finite m] {x : m → K} (hx : x ≠ 0) : ∃ p, IsPivot A x p := by
  classical
  have := Fintype.ofFinite m
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hx
  rw [Pi.zero_apply] at hj₀
  obtain ⟨q, -, hq⟩ :=
    Finset.exists_max_image Finset.univ (fun j ↦ A.valuation (x j)) ⟨j₀, Finset.mem_univ _⟩
  -- The pivot is the first index at which the largest valuation is attained.
  obtain ⟨p, hpT, hp⟩ := (Finset.univ.filter fun j ↦ A.valuation (x j) = A.valuation (x q))
    |>.exists_min_image id ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have hpq : A.valuation (x p) = A.valuation (x q) := (Finset.mem_filter.mp hpT).2
  refine ⟨p, fun h0 ↦ hj₀ ?_, fun j ↦ hpq ▸ hq j (Finset.mem_univ _), fun j hj ↦ ?_⟩
  · rw [← map_eq_zero A.valuation]
    exact le_antisymm (by simpa [hpq.symm, h0] using hq j₀ (Finset.mem_univ _)) zero_le
  · rw [hpq]
    refine lt_of_le_of_ne (hq j (Finset.mem_univ _)) fun h ↦ ?_
    exact (hp j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)).not_gt hj

omit [Fintype m] in
/-- Vectors with pairwise distinct pivots are linearly independent. Look at the first pivot among
the terms of largest valuation in a nontrivial vanishing combination: there that term dominates
all the others, which is impossible in an ultrametric field. -/
private theorem linearIndependent_of_isPivot {ι : Type*} [Finite ι] {f : ι → m → K}
    {piv : ι → m} (hpiv : Function.Injective piv) (hf : ∀ i, IsPivot A (f i) (piv i)) :
    LinearIndependent K f := by
  classical
  have := Fintype.ofFinite ι
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hne
  push Not at hne
  obtain ⟨i₁, hi₁⟩ := hne
  let a : ι → A.ValueGroup := fun i ↦ A.valuation (c i * f i (piv i))
  obtain ⟨i₂, -, hi₂⟩ := Finset.exists_max_image Finset.univ a ⟨i₁, Finset.mem_univ _⟩
  obtain ⟨i₀, hi₀T, hi₀⟩ := (Finset.univ.filter fun i ↦ a i = a i₂).exists_min_image piv
    ⟨i₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have ha₀ : a i₀ = a i₂ := (Finset.mem_filter.mp hi₀T).2
  have hpos : 0 < a i₀ := by
    rw [ha₀]
    refine lt_of_lt_of_le ?_ (hi₂ i₁ (Finset.mem_univ _))
    simp only [a, map_mul]
    exact mul_pos (pos_iff_ne_zero.mpr ((A.valuation).ne_zero_iff.mpr hi₁))
      (pos_iff_ne_zero.mpr ((A.valuation).ne_zero_iff.mpr (hf i₁).1))
  -- The entry of the combination at the column `piv i₀`.
  have hcol := congrFun hc (piv i₀)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcol
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at hcol
  have hlt : A.valuation (∑ i ∈ Finset.univ.erase i₀, c i * f i (piv i₀)) < a i₀ := by
    refine Valuation.map_sum_lt _ hpos.ne' fun i hi ↦ ?_
    rw [map_mul]
    rcases eq_or_ne (c i) 0 with hci | hci
    · rwa [hci, map_zero, zero_mul]
    have hcv : 0 < A.valuation (c i) := pos_iff_ne_zero.mpr ((A.valuation).ne_zero_iff.mpr hci)
    rcases (hi₂ i (Finset.mem_univ _)).lt_or_eq with h | h
    · calc A.valuation (c i) * A.valuation (f i (piv i₀))
          ≤ A.valuation (c i) * A.valuation (f i (piv i)) :=
            mul_le_mul_right ((hf i).2.1 _) _
        _ = a i := (map_mul _ _ _).symm
        _ < a i₀ := ha₀ ▸ h
    · -- A term of largest valuation: its pivot comes after `piv i₀`.
      have hlt' : piv i₀ < piv i := lt_of_le_of_ne
        (hi₀ i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
        (hpiv.ne (Finset.ne_of_mem_erase hi).symm)
      calc A.valuation (c i) * A.valuation (f i (piv i₀))
          < A.valuation (c i) * A.valuation (f i (piv i)) :=
            mul_lt_mul_of_pos_left ((hf i).2.2 _ hlt') hcv
        _ = a i := (map_mul _ _ _).symm
        _ = a i₀ := h.trans ha₀.symm
  have := Valuation.map_add_eq_of_lt_left _ hlt
  rw [hcol, map_zero] at this
  exact hpos.ne this

open Classical in
/-- The set of pivots of the nonzero vectors of a subspace `W` of `K^m`. -/
private noncomputable def pivotSet (W : Submodule K (m → K)) : Finset m :=
  Finset.univ.filter fun p ↦ ∃ w ∈ W, IsPivot A w p

private theorem mem_pivotSet {W : Submodule K (m → K)} {p : m} :
    p ∈ pivotSet A W ↔ ∃ w ∈ W, IsPivot A w p := by
  classical
  simp [pivotSet]

/-- Every vector agrees with some vector of `W` at the pivots of `W`: restriction to the pivots of
`W` is injective on `W`, and the pivots of `W` are at most `dim W` in number. -/
private theorem exists_mem_eqOn_pivotSet (W : Submodule K (m → K)) (x : m → K) :
    ∃ w ∈ W, ∀ p ∈ pivotSet A W, w p = x p := by
  let r : W →ₗ[K] (pivotSet A W → K) :=
    (LinearMap.funLeft K K (Subtype.val : pivotSet A W → m)).comp W.subtype
  have hinj : Function.Injective r := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    by_contra hne
    obtain ⟨p, hp⟩ := exists_isPivot A (x := (w : m → K)) fun h ↦ hne (Subtype.ext h)
    exact hp.1 (congrFun hw ⟨p, (mem_pivotSet A).mpr ⟨w, w.property, hp⟩⟩)
  have hcard : Fintype.card (pivotSet A W) ≤ Module.finrank K W := by
    choose f hfW hf using fun p : pivotSet A W ↦ (mem_pivotSet A).mp p.property
    exact (LinearIndependent.of_comp W.subtype (v := fun p ↦ (⟨f p, hfW p⟩ : W))
      (linearIndependent_of_isPivot A Subtype.val_injective hf)).fintype_card_le_finrank
  have hsurj : Function.Surjective r := by
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp hinj
    refine le_antisymm (LinearMap.finrank_le_finrank_of_injective hinj) ?_
    rwa [Module.finrank_pi]
  obtain ⟨w, hw⟩ := hsurj fun p ↦ x p
  exact ⟨w, w.property, fun p hp ↦ congrFun hw ⟨p, hp⟩⟩

private theorem pivotSet_mono {W W' : Submodule K (m → K)} (h : W ≤ W') :
    pivotSet A W ⊆ pivotSet A W' := fun p hp ↦ by
  obtain ⟨w, hw, hwp⟩ := (mem_pivotSet A).mp hp
  exact (mem_pivotSet A).mpr ⟨w, h hw, hwp⟩

/-- Elimination from the bottom up: some upper-unitriangular `U` makes the rows of `U * g` have
pairwise distinct pivots. -/
private theorem exists_isUpperUnitriangular_isPivot_mul (g : GL m K) :
    ∃ U : Matrix m m K, U.IsUpperUnitriangular ∧ ∃ q : m → m, Function.Injective q ∧
      ∀ i, IsPivot A ((U * (g : Matrix m m K)) i) (q i) := by
  classical
  set G : Matrix m m K := (g : Matrix m m K)
  -- `W i` is spanned by the rows below the row `i`, and `W' i` also by the row `i`.
  let W : m → Submodule K (m → K) := fun i ↦
    Submodule.span K (G.row '' ↑(Finset.univ.filter fun j ↦ i < j))
  let W' : m → Submodule K (m → K) := fun i ↦
    Submodule.span K (G.row '' ↑(Finset.univ.filter fun j ↦ i ≤ j))
  have hWW' (i : m) : W i ≤ W' i := by
    refine Submodule.span_mono (Set.image_mono fun l hl ↦ ?_)
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hl ⊢
    exact hl.le
  have hW'W {i j : m} (hij : i < j) : W' j ≤ W i := by
    refine Submodule.span_mono (Set.image_mono fun l hl ↦ ?_)
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hl ⊢
    exact hij.trans_le hl
  -- Subtract from the row `i` the vector of `W i` that agrees with it at the pivots of `W i`.
  choose w hwW hw using fun i ↦ exists_mem_eqOn_pivotSet A (W i) (G i)
  obtain ⟨U, hU, hrow⟩ := Matrix.exists_isUpperUnitriangular_mul_apply G fun i ↦ by
    simpa only [W, Finset.coe_filter, Finset.mem_univ, true_and] using hwW i
  have hrow' (i : m) : (U * G) i = G.row i - w i := funext (hrow i)
  refine ⟨U, hU, ?_⟩
  -- The new rows are nonzero, since the rows of `g` are linearly independent.
  have hne (i : m) : (U * G) i ≠ 0 := by
    rw [hrow', sub_ne_zero]
    intro h
    refine (linearIndependent_rows_of_det_ne_zero g.det_ne_zero).notMem_span_image
      (s := ↑(Finset.univ.filter fun j ↦ i < j)) (x := i) (by simp) ?_
    rw [h]
    exact hwW i
  choose q hq using fun i ↦ exists_isPivot A (hne i)
  -- The pivot of the new row `i` is a pivot of `W' i` but not of `W i`.
  have hqW (i : m) : q i ∉ pivotSet A (W i) := fun h ↦
    (hq i).1 (by rw [hrow, hw i _ h, sub_self])
  have hqW' (i : m) : q i ∈ pivotSet A (W' i) := by
    refine (mem_pivotSet A).mpr ⟨_, ?_, hq i⟩
    rw [hrow']
    exact sub_mem (Submodule.subset_span ⟨i, by simp, rfl⟩) (hWW' i (hwW i))
  refine ⟨q, fun i j hij ↦ ?_, hq⟩
  by_contra hne'
  rcases lt_or_gt_of_ne hne' with h | h
  · exact hqW i (hij ▸ pivotSet_mono A (hW'W h) (hqW' j))
  · exact hqW j (hij ▸ pivotSet_mono A (hW'W h) (hqW' i))

/-! ### The decomposition -/

/-- **The Iwasawa–Bruhat decomposition of `GL_m(K)`.** For a valuation subring `𝒪` of `K`, every
`g ∈ GL_m(K)` is `u * t * σ * k` with `u` upper unitriangular over `K`, `t` diagonal, `σ` a
permutation matrix and `k` in the image of the pro-`p` Iwahori subgroup of `GL_m(𝒪)`. -/
theorem exists_eq_mul_diagGL_mul_permutationGL_mul (g : GL m K) :
    ∃ u ∈ upperUnitriangularGroup m K, ∃ (t : m → Kˣ) (σ : Equiv.Perm m),
      ∃ k ∈ (iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K)),
        g = u * GeneralLinearGroup.diagonal t * permutationGL σ * k := by
  obtain ⟨U, hU, q, hq, hpiv⟩ := exists_isUpperUnitriangular_isPivot_mul A g
  set Y : Matrix m m K := U * (g : Matrix m m K)
  -- The pivots of the rows of `Y` give the permutation, the pivot entries the diagonal factor.
  let π : Equiv.Perm m := Equiv.ofBijective q hq.bijective_of_finite
  let t : m → Kˣ := fun i ↦ Units.mk0 (Y i (q i)) (hpiv i).1
  let k : GL m K := permutationGL π * (GeneralLinearGroup.diagonal t)⁻¹ * hU.toGL * g
  refine ⟨hU.toGL⁻¹, inv_mem (UpperUnitriangularGroup.toGL_mem_upperUnitriangularGroup hU), t,
    π⁻¹, k, ?_, by simp only [k, map_inv]; group⟩
  -- The row `π i = q i` of `k` is the row `i` of `Y` divided by its pivot entry.
  have hk (i j : m) : (k : Matrix m m K) (π i) j = (Y i (q i))⁻¹ * Y i j := by
    -- Transport the bundled permutation to the existing rectangular matrix row-action API.
    simp only [k, mul_assoc, Units.val_mul, permutationGL_coe, ← Matrix.permMatrixHom_apply,
      permMatrixHom_mul_apply, Equiv.symm_apply_apply]
    simp [← map_inv, GeneralLinearGroup.coe_diagonal_apply, diagonal_mul, t, Y]
  have hpos (i : m) : 0 < A.valuation (Y i (q i)) :=
    pos_iff_ne_zero.mpr ((A.valuation).ne_zero_iff.mpr (hpiv i).1)
  rw [mem_map_iwahoriOne_iff]
  refine ⟨fun r j ↦ ?_, fun r j hjr ↦ ?_, fun r ↦ ?_⟩ <;> obtain ⟨i, rfl⟩ := π.surjective r
  · simpa [hk, inv_mul_le_one₀ (hpos i)] using (hpiv i).2.1 j
  · simpa [hk, inv_mul_lt_one₀ (hpos i)] using (hpiv i).2.2 j hjr
  · rw [hk, Equiv.ofBijective_apply, inv_mul_cancel₀ (hpiv i).1, sub_self, map_zero]
    exact zero_lt_one

/-- **The Iwasawa–Bruhat decomposition with the Iwahori factorization.** Every `g ∈ GL_m(K)` is
`u * t * σ * k` as in `TauCeti.exists_eq_mul_diagGL_mul_permutationGL_mul`, where moreover, if
`g` lies in the image `I₁` of the pro-`p` Iwahori subgroup of `GL_m(𝒪)`, then so does `u`, and
`u⁻¹ * g` is lower triangular. -/
theorem exists_eq_mul_diagGL_mul_permutationGL_mul_and_isLowerTriangular (g : GL m K) :
    ∃ u ∈ upperUnitriangularGroup m K, ∃ (t : m → Kˣ) (σ : Equiv.Perm m),
      ∃ k ∈ (iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K)),
        g = u * GeneralLinearGroup.diagonal t * permutationGL σ * k ∧
          (g ∈ (iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K)) →
            u ∈ (iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K)) ∧
              ((u⁻¹ * g : GL m K) : Matrix m m K).IsLowerTriangular) := by
  by_cases hg : g ∈ (iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K))
  · obtain ⟨u, hu, hu1, hl⟩ :=
      A.exists_mem_upperUnitriangularGroup_isLowerTriangular_inv_mul hg
    exact ⟨u, hu, 1, 1, u⁻¹ * g, mul_mem (inv_mem hu1) hg, by simp, fun _ ↦ ⟨hu1, hl⟩⟩
  · obtain ⟨u, hu, t, σ, k, hk, h⟩ := exists_eq_mul_diagGL_mul_permutationGL_mul A g
    exact ⟨u, hu, t, σ, k, hk, h, fun h' ↦ absurd h' hg⟩

/-- For a valuation subring `A` of `K` with `[MulArchimedean A.ValueGroupˣ]` and a strictly
dominant diagonal `s : m → Kˣ`, every `g : GL m K` admits a contracting Iwasawa–Bruhat
decomposition `g = u * t * w * k` with `w ∈ Set.range permutationGL`, `k ∈ I₁`, eventually
`GeneralLinearGroup.diagonal s ^ n * u * (GeneralLinearGroup.diagonal s ^ n)⁻¹ ∈ I₁`, and eventually
`GeneralLinearGroup.diagonal s ^ n * t ∈ T⁺`. -/
theorem exists_contracting_decomposition_iwahoriOne [MulArchimedean A.ValueGroupˣ]
    {s : m → Kˣ} (hs : StrictMono fun i ↦ A.valuation (s i : K)) (g : GL m K) :
    ∃ u t : GL m K, ∃ w ∈ Set.range (fun σ : Equiv.Perm m ↦ (permutationGL σ : GL m K)),
      ∃ k ∈ (iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K)),
        g = u * t * w * k ∧
        (∀ᶠ n : ℕ in Filter.atTop, GeneralLinearGroup.diagonal s ^ n * u *
            (GeneralLinearGroup.diagonal s ^ n)⁻¹ ∈
          (iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K))) ∧
        (∀ᶠ n : ℕ in Filter.atTop, GeneralLinearGroup.diagonal s ^ n *
            t ∈ A.valuation.dominantDiagSubmonoid m) := by
  obtain ⟨u, hu, t, σ, k, hk, rfl⟩ := exists_eq_mul_diagGL_mul_permutationGL_mul A g
  obtain ⟨hu_tri, hu_one⟩ := (Matrix.isUpperUnitriangular_iff _).mp
    (UpperUnitriangularGroup.mem_iff.mp hu)
  refine ⟨u, GeneralLinearGroup.diagonal t, permutationGL σ, ⟨σ, rfl⟩, k, hk, rfl, ?_, ?_⟩
  · filter_upwards [A.eventually_diagGL_pow_mul_mul_inv_mem_map_iwahoriOne hs hu_tri
      (fun i ↦ by rw [hu_one i, sub_self, map_zero]; exact zero_lt_one)] with n hn
    simpa only [map_pow] using hn
  · filter_upwards [A.valuation.eventually_pow_mul_mem_dominantTorus hs t] with n hdom
    rw [← map_pow, ← map_mul, Valuation.diagGL_mem_dominantDiagSubmonoid_iff]
    exact (mem_dominantTorus_iff m A.valuation).mp hdom

/-! ### The Iwahori–Bruhat decomposition -/

/-- A matrix `1 - c rᵀ` with `r ⬝ c = 0` lies in `I₁` when the entries of `c rᵀ` are integral, and
topologically nilpotent on and below the diagonal. -/
private theorem exists_mem_map_iwahoriOne_eq_one_sub_vecMulVec {c r : m → K} (h : r ⬝ᵥ c = 0)
    (hle : ∀ i j, A.valuation (c i * r j) ≤ 1)
    (hlt : ∀ i j, j ≤ i → A.valuation (c i * r j) < 1) :
    ∃ x ∈ (iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K)),
      (x : Matrix m m K) = 1 - vecMulVec c r := by
  let x : GL m K := oneSubVecMulVecGL (-1) c r (by simp [h])
  have hx (i j : m) : x i j = (1 : Matrix m m K) i j - c i * r j := by
    rw [coe_oneSubVecMulVecGL, Matrix.sub_apply, vecMulVec_apply]
  refine ⟨x, (mem_map_iwahoriOne_iff A).mpr
    ⟨fun i j ↦ ?_, fun i j hij ↦ ?_, fun i ↦ ?_⟩, coe_oneSubVecMulVecGL _ _ _ _⟩
  · rw [hx, Matrix.one_apply]
    refine (A.valuation.map_sub _ _).trans (max_le ?_ (hle i j))
    split_ifs <;> simp
  · rw [hx, one_apply_ne hij.ne', zero_sub, Valuation.map_neg]
    exact hlt i j hij.le
  · rw [hx, one_apply_eq, sub_sub_cancel_left, Valuation.map_neg]
    exact hlt i i le_rfl

/-- **Clearing a pivot.** If the entry `M i₀ j₀ ≠ 0` has the largest valuation in its row and its
column, strictly larger than that of the entries below it and to its left, then operations of `I₁`
on the rows and columns of `M` clear the rest of the row `i₀` and of the column `j₀`. -/
private theorem exists_mem_map_iwahoriOne_mul_mul_apply (M : GL m K) {i₀ j₀ : m}
    (h₀ : M i₀ j₀ ≠ 0)
    (hcol : ∀ i, A.valuation (M i j₀) ≤ A.valuation (M i₀ j₀))
    (hcol' : ∀ i, i₀ < i → A.valuation (M i j₀) < A.valuation (M i₀ j₀))
    (hrow : ∀ j, A.valuation (M i₀ j) ≤ A.valuation (M i₀ j₀))
    (hrow' : ∀ j < j₀, A.valuation (M i₀ j) < A.valuation (M i₀ j₀)) :
    ∃ x ∈ (iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K)),
      ∃ y ∈ (iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K)),
        (x * M * y) i₀ j₀ = M i₀ j₀ ∧ (∀ i ≠ i₀, (x * M * y) i j₀ = 0) ∧
          (∀ j ≠ j₀, (x * M * y) i₀ j = 0) ∧
          ∀ i ≠ i₀, ∀ j ≠ j₀, (x * M * y) i j = M i j - M i j₀ * (M i₀ j₀)⁻¹ * M i₀ j := by
  have hpos : 0 < A.valuation (M i₀ j₀) := pos_iff_ne_zero.mpr (A.valuation.ne_zero_iff.mpr h₀)
  obtain ⟨x, hx, hxM⟩ := exists_mem_map_iwahoriOne_eq_one_sub_vecMulVec A
    (c := Function.update (fun i ↦ M i j₀ * (M i₀ j₀)⁻¹) i₀ 0) (r := Pi.single i₀ 1) (by simp)
    (fun i j ↦ by
      by_cases hi : i = i₀ <;> by_cases hj : j = i₀ <;>
        simp [hi, hj, ← div_eq_mul_inv, div_le_one₀ hpos, hcol])
    (fun i j hij ↦ by
      rcases eq_or_ne i i₀ with rfl | hi
      · simp
      rcases eq_or_ne j i₀ with rfl | hj
      · simpa [hi, ← div_eq_mul_inv, div_lt_one₀ hpos] using hcol' i (hij.lt_of_ne hi.symm)
      · simp [hj])
  obtain ⟨y, hy, hyM⟩ := exists_mem_map_iwahoriOne_eq_one_sub_vecMulVec A
    (c := Pi.single j₀ 1) (r := Function.update (fun j ↦ (M i₀ j₀)⁻¹ * M i₀ j) j₀ 0) (by simp)
    (fun i j ↦ by
      by_cases hi : i = j₀ <;> by_cases hj : j = j₀ <;>
        simp [hi, hj, inv_mul_le_one₀ hpos, hrow])
    (fun i j hij ↦ by
      rcases eq_or_ne j j₀ with rfl | hj
      · simp
      rcases eq_or_ne i j₀ with rfl | hi
      · simpa [hj, inv_mul_lt_one₀ hpos] using hrow' j (hij.lt_of_ne hj)
      · simp [hi])
  have key (i j : m) : (x * M * y) i j =
      (M i j - Function.update (fun i ↦ M i j₀ * (M i₀ j₀)⁻¹) i₀ 0 i * M i₀ j) -
        (M i j₀ - Function.update (fun i ↦ M i j₀ * (M i₀ j₀)⁻¹) i₀ 0 i * M i₀ j₀) *
          Function.update (fun j ↦ (M i₀ j₀)⁻¹ * M i₀ j) j₀ 0 j := by
    simp [hxM, hyM, sub_mul, mul_sub, vecMulVec_mul, mul_vecMulVec, vecMulVec_apply]
  refine ⟨x, hx, y, hy, by simp [key], fun i hi ↦ by simp [key, hi, h₀],
    fun j hj ↦ by simp [key, hj, h₀], fun i hi j hj ↦ by simp [key, hi, hj, h₀]⟩

/-- **Choice of a pivot.** Among the entries of largest valuation in a nonempty set `s` of rows,
take one in the lowest row, and in this row the leftmost. -/
private theorem exists_pivot (g : GL m K) {s : Finset m} (hs : s.Nonempty) :
    ∃ i₀ ∈ s, ∃ j₀, g i₀ j₀ ≠ 0 ∧ (∀ i ∈ s, ∀ j, A.valuation (g i j) ≤ A.valuation (g i₀ j₀)) ∧
      (∀ i ∈ s, i₀ < i → ∀ j, A.valuation (g i j) < A.valuation (g i₀ j₀)) ∧
        ∀ j < j₀, A.valuation (g i₀ j) < A.valuation (g i₀ j₀) := by
  obtain ⟨i₁, hi₁⟩ := hs
  obtain ⟨⟨i₀, j₀⟩, hmem, hmax⟩ := (s ×ˢ Finset.univ).exists_max_image
    (fun e ↦ toLex (A.valuation (g e.1 e.2), toLex (e.1, OrderDual.toDual e.2)))
    ⟨(i₁, i₁), by simp [hi₁]⟩
  have hi₀ : i₀ ∈ s := by simpa using hmem
  simp only [Finset.mem_product, Finset.mem_univ, and_true, Prod.forall, Prod.Lex.toLex_le_toLex,
    OrderDual.toDual_le_toDual] at hmax
  have hle (i) (hi : i ∈ s) (j : m) : A.valuation (g i j) ≤ A.valuation (g i₀ j₀) :=
    (hmax i j hi).elim le_of_lt fun h ↦ h.1.le
  refine ⟨i₀, hi₀, j₀, fun h ↦ ?_, hle,
    fun i hi hlt j ↦ (hmax i j hi).resolve_right (by simp [hlt.not_gt, hlt.ne']),
    fun j hlt ↦ (hmax i₀ j hi₀).resolve_right (by simp [hlt.not_ge])⟩
  refine g.det_ne_zero (det_eq_zero_of_row_eq_zero i₀ fun j ↦ ?_)
  simpa [h] using hle i₀ hi₀ j

/-- **The Iwahori–Bruhat decomposition of `GL_m(K)`.** For a valuation subring `𝒪` of `K`, every
`g ∈ GL_m(K)` is `x * t * σ * y` with `t` diagonal, `σ` a permutation matrix, and `x` and `y` in the
image of the pro-`p` Iwahori subgroup of `GL_m(𝒪)`. -/
theorem exists_eq_mul_diagGL_mul_permutationGL_mul_mem_map_iwahoriOne (g : GL m K) :
    ∃ x ∈ (iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K)),
      ∃ (t : m → Kˣ) (σ : Equiv.Perm m),
        ∃ y ∈ (iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K)),
          g = x * GeneralLinearGroup.diagonal t * permutationGL σ * y := by
  -- `s` contains the rows that have not been cleared yet.
  suffices H : ∀ (s : Finset m) (g : GL m K), (∀ i ∉ s, ∃ j, g i j ≠ 0 ∧
      (∀ j' ≠ j, g i j' = 0) ∧ ∀ i' ≠ i, g i' j = 0) → ∃ x ∈ (iwahoriOne m A).map
        (GeneralLinearGroup.map (algebraMap A K)), ∃ (t : m → Kˣ) (σ : Equiv.Perm m),
        ∃ y ∈ (iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K)),
          g = x * GeneralLinearGroup.diagonal t * permutationGL σ * y from
    H Finset.univ g (by simp)
  clear g
  intro s
  induction s using Finset.strongInduction with | H s ih
  intro g hs
  rcases s.eq_empty_or_nonempty with rfl | hne
  · choose q _ hrow _ using fun i ↦ hs i (Finset.notMem_empty i)
    obtain ⟨t, σ, rfl⟩ := exists_eq_diagGL_mul_permutationGL_of_forall_eq_of_ne_zero_of_ne_zero
      fun i j l hj hl ↦ (not_imp_comm.mp (hrow i j) hj).trans (not_imp_comm.mp (hrow i l) hl).symm
    exact ⟨1, one_mem _, t, σ, 1, one_mem _, by simp⟩
  obtain ⟨i₀, hi₀, j₀, h₀, hle, hlt, hlt'⟩ := exists_pivot A g hne
  -- A cleared row vanishes in the column `j₀`.
  have hout {i} (hi : i ∉ s) : g i j₀ = 0 := by
    obtain ⟨j, -, hrow, hcol⟩ := hs i hi
    refine hrow _ fun h ↦ h₀ ?_
    exact h ▸ hcol i₀ (ne_of_mem_of_not_mem hi₀ hi)
  obtain ⟨x, hx, y, hy, h₁, h₂, h₃, h₄⟩ := exists_mem_map_iwahoriOne_mul_mul_apply A g h₀
    (fun i ↦ by
      by_cases hi : i ∈ s
      · exact hle i hi j₀
      · simp [hout hi])
    (fun i h ↦ by
      by_cases hi : i ∈ s
      · exact hlt i hi h j₀
      · simpa [hout hi, pos_iff_ne_zero] using h₀)
    (hle i₀ hi₀) hlt'
  obtain ⟨x', hx', t, σ, y', hy', h⟩ := ih (s.erase i₀) (Finset.erase_ssubset hi₀) (x * g * y)
    fun i hi ↦ by
      rcases eq_or_ne i i₀ with rfl | hne
      · exact ⟨j₀, h₁.trans_ne h₀, h₃, h₂⟩
      have hi' : i ∉ s := fun h ↦ hi (Finset.mem_erase.mpr ⟨hne, h⟩)
      obtain ⟨j, hj, hrow, hcol⟩ := hs i hi'
      have hjj₀ : j ≠ j₀ := fun h ↦ hj (h ▸ hout hi')
      refine ⟨j, ?_, fun j' hj' ↦ ?_, fun i' hi' ↦ ?_⟩
      · rwa [h₄ i hne j hjj₀, hcol i₀ hne.symm, mul_zero, sub_zero]
      · rcases eq_or_ne j' j₀ with rfl | hj₀
        · exact h₂ i hne
        · rw [h₄ i hne j' hj₀, hrow j' hj', hout hi', zero_mul, zero_mul, sub_zero]
      · rcases eq_or_ne i' i₀ with rfl | hi₀
        · exact h₃ j hjj₀
        · rw [h₄ i' hi₀ j hjj₀, hcol i' hi', hcol i₀ hne.symm, mul_zero, sub_zero]
  exact ⟨x⁻¹ * x', mul_mem (inv_mem hx) hx', t, σ, y' * y⁻¹, mul_mem hy' (inv_mem hy), by
    rw [show g = x⁻¹ * (x * g * y) * y⁻¹ by group, h]; group⟩

/-- **The Bruhat decomposition of `GL_n` of a local ring.** Every `g ∈ GL_n(R)` is `x * σ * b` with
`x` in the pro-`p` Iwahori subgroup, `σ` a permutation matrix and `b` upper triangular. -/
theorem exists_mem_iwahoriOne_eq_mul_permutationGL_mul {R : Type*} [CommRing R] [IsLocalRing R]
    {n : ℕ} (g : GL (Fin n) R) :
    ∃ x ∈ iwahoriOne (Fin n) R, ∃ σ : Equiv.Perm (Fin n), ∃ b ∈ upperTriangularGroup (Fin n) R,
      g = x * permutationGL σ * b := by
  let r := GeneralLinearGroup.map (n := Fin n) (IsLocalRing.residue R)
  obtain ⟨σ, hσ⟩ := exists_mem_doubleCoset_permutationGL (r g)
  obtain ⟨b₁, hb₁, b₂, hb₂, h⟩ := DoubleCoset.mem_doubleCoset.1 hσ
  -- over the residue field, move the diagonal part of `b₁` to the right of the permutation matrix
  set t := GeneralLinearGroup.diagonal (UpperTriangularGroup.diag ⟨b₁, hb₁⟩)
  have hu : b₁ * t⁻¹ ∈ upperUnitriangularGroup (Fin n) (IsLocalRing.ResidueField R) :=
    (UpperTriangularGroup.mul_inv_diagGL_mem_upperUnitriangularGroup_iff ⟨b₁, hb₁⟩ _).2 rfl
  have ht : (permutationGL σ)⁻¹ * t * permutationGL σ ∈
      upperTriangularGroup (Fin n) (IsLocalRing.ResidueField R) := by
    have := permutationGL_mul_diagGL_mul_inv σ⁻¹ (UpperTriangularGroup.diag ⟨b₁, hb₁⟩)
    rw [map_inv, inv_inv] at this
    rw [this]
    exact diagGL_mem_upperTriangularGroup _
  obtain ⟨b, hb⟩ := UpperTriangularGroup.map_surjective (n := Fin n) (IsLocalRing.residue R)
    IsLocalRing.residue_surjective ⟨_, mul_mem ht hb₂⟩
  have hb' : r b = (permutationGL σ)⁻¹ * t * permutationGL σ * b₂ :=
    (UpperTriangularGroup.coe_map _ _).symm.trans (congrArg Subtype.val hb)
  refine ⟨g * (b : GL (Fin n) R)⁻¹ * (permutationGL σ)⁻¹, ?_, σ, b, b.property, by group⟩
  rw [← comap_generalLinearGroupMap_residue_upperUnitriangularGroup, Subgroup.mem_comap]
  convert hu using 1
  rw [map_mul, map_mul, map_inv, map_inv, map_permutationGL]
  rw [show GeneralLinearGroup.map (IsLocalRing.residue R) g = _ from h,
    show GeneralLinearGroup.map (IsLocalRing.residue R) (b : GL (Fin n) R) = _ from hb']
  group

end TauCeti
