/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.List.FinRange
public import TauCeti.Algebra.DoubleAffineHeckeAlgebra.Basic
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Tactic.Group
import TauCeti.Algebra.BigOperators.Group.List
import TauCeti.Algebra.Group.TypeABraid
import TauCeti.Data.List.Range

/-!
# The commuting `Y`-elements of the type-A double affine Hecke algebra

Let `d` be a family of units `X 0, …, X n`, `T 0, …, T (n - 1)` and `π` of a `k`-algebra `A`
satisfying the relations of the cyclic presentation of the double affine Hecke algebra of
`GL (n + 1)` (`TauCeti.DoubleAffineHeckeAlgebra.CyclicData`). With `ω = π⁻¹`, the normalized
`Y`-elements of `d` are
`Y i = t ^ (i - n) T i ⋯ T (n - 1) ω (T 0)⁻¹ ⋯ (T (i - 1))⁻¹` for `0 ≤ i ≤ n`. We prove that they
pairwise commute, using only the braid relations, the distant commutations and the cyclic
relations for `π` and the `T`'s (neither the quadratic relations nor any relation involving the
`X`'s). For `n = 0` there is a single element `Y 0 = ω`.

## Main definitions

* `TauCeti.DoubleAffineHeckeAlgebra.CyclicData.Y`: the normalized `Y`-elements.

## Main results

* `TauCeti.DoubleAffineHeckeAlgebra.CyclicData.Y_eq_prod`: `Y i` through ordered products of units.
* `TauCeti.DoubleAffineHeckeAlgebra.CyclicData.isUnit_Y`: the `Y`-elements are invertible.
* `TauCeti.DoubleAffineHeckeAlgebra.CyclicData.Y_cross`:
  `(T i)⁻¹ Y i (T i)⁻¹ = t⁻¹ Y (i + 1)`.
* `TauCeti.DoubleAffineHeckeAlgebra.CyclicData.commute_T_Y`: `T j` commutes with `Y i` unless
  `j = i - 1` or `j = i`.
* `TauCeti.DoubleAffineHeckeAlgebra.CyclicData.Y_commute`: the `Y`-elements pairwise commute.

## References

* I. G. Macdonald, *Affine Hecke algebras and orthogonal polynomials*, Cambridge Tracts in
  Mathematics 157, Cambridge University Press, 2003, §§3.4–3.5, §§4.6–4.7.
-/

public section

noncomputable section

namespace TauCeti.DoubleAffineHeckeAlgebra.CyclicData

variable {k A : Type*} [CommRing k] [Semiring A] [Algebra k A] {q t : kˣ} {n : ℕ}

/-- The normalized `Y`-element
`Y i = t ^ (i - n) T i ⋯ T (n - 1) π⁻¹ (T 0)⁻¹ ⋯ (T (i - 1))⁻¹`, with increasing products. -/
def Y (d : CyclicData k A q t n) (i : Fin (n + 1)) : A :=
  algebraMap k A (↑(t ^ ((i.val : ℤ) - n)) : k) *
    ((List.finRange n).filter (fun j => i.val ≤ j.val)).foldl
      (fun a j => a * (d.T j : A)) 1 * ((d.π⁻¹ : Aˣ) : A) *
    ((List.finRange n).filter (fun j => j.val < i.val)).foldl
      (fun a j => a * (((d.T j)⁻¹ : Aˣ) : A)) 1

/-- The defining formula of `CyclicData.Y`. -/
theorem Y_def (d : CyclicData k A q t n) (i : Fin (n + 1)) :
    d.Y i = algebraMap k A (↑(t ^ ((i.val : ℤ) - n)) : k) *
      ((List.finRange n).filter (fun j => i.val ≤ j.val)).foldl
        (fun a j => a * (d.T j : A)) 1 * ((d.π⁻¹ : Aˣ) : A) *
      ((List.finRange n).filter (fun j => j.val < i.val)).foldl
        (fun a j => a * (((d.T j)⁻¹ : Aˣ) : A)) 1 := (rfl)

variable (d : CyclicData k A q t n)

/-! ### The generators indexed by natural numbers -/

/-- The generator `T j` for `j < n`, and `1` for `j ≥ n`. -/
private def Tn (j : ℕ) : Aˣ := if h : j < n then d.T ⟨j, h⟩ else 1

private theorem Tn_of_lt {j : ℕ} (h : j < n) : d.Tn j = d.T ⟨j, h⟩ := by
  simp only [Tn, h, dite_true]

private theorem Tn_of_le {j : ℕ} (h : n ≤ j) : d.Tn j = 1 := by
  simp only [Tn, Nat.not_lt.2 h, dite_false]

private theorem Tn_braid {j : ℕ} (h : j + 1 < n) :
    d.Tn j * d.Tn (j + 1) * d.Tn j = d.Tn (j + 1) * d.Tn j * d.Tn (j + 1) := by
  rw [d.Tn_of_lt (by omega : j < n), d.Tn_of_lt h]
  exact d.braid _ _ rfl

private theorem Tn_commute {j m : ℕ} (h : j + 1 < m) : Commute (d.Tn j) (d.Tn m) := by
  rcases Nat.lt_or_ge m n with hm | hm
  · rw [d.Tn_of_lt (by omega : j < n), d.Tn_of_lt hm]
    exact d.distant _ _ h
  · rw [d.Tn_of_le hm]
    exact Commute.one_right _

/-- `π⁻¹ T (j + 1) = T j π⁻¹`. -/
private theorem semiconjBy_Tn {j : ℕ} (h : j + 1 < n) :
    SemiconjBy d.π⁻¹ (d.Tn (j + 1)) (d.Tn j) := by
  rw [d.Tn_of_lt (by omega : j < n), d.Tn_of_lt h]
  exact SemiconjBy.inv_symm_left_iff.2 (d.cyclic_T _ _ rfl)

/-- `π⁻² T 0 = T (n - 1) π⁻²`. -/
private theorem semiconjBy_Tn_zero : SemiconjBy (d.π⁻¹ ^ 2) (d.Tn 0) (d.Tn (n - 1)) := by
  rcases Nat.eq_zero_or_pos n with h | h
  · rw [d.Tn_of_le (by omega : n ≤ 0), d.Tn_of_le (by omega : n ≤ n - 1)]
    exact SemiconjBy.one_right _
  rw [d.Tn_of_lt h, d.Tn_of_lt (by omega : n - 1 < n), inv_pow]
  exact SemiconjBy.inv_symm_left_iff.2 (d.wrap_T _ _ (Nat.sub_add_cancel h) rfl)

/-! ### Ascending and descending products -/

/-- The ascending product `T a * ⋯ * T (a + l - 1)`. -/
private def asc (a l : ℕ) : Aˣ := ((List.range' a l).map d.Tn).prod

/-- The descending product `T (a + l - 1) * ⋯ * T a`. -/
private def desc (a l : ℕ) : Aˣ := ((List.range' a l).map d.Tn).reverse.prod

private theorem asc_eq_Tn_mul_asc (i : ℕ) :
    d.asc i (n - i) = d.Tn i * d.asc (i + 1) (n - (i + 1)) := by
  rcases Nat.lt_or_ge i n with h | h
  swap
  · have h₀ : n - i = 0 := by omega
    have h₁ : n - (i + 1) = 0 := by omega
    simp [h₀, h₁, asc, d.Tn_of_le h]
  have hlen : n - i = n - (i + 1) + 1 := by omega
  rw [hlen, asc, List.range'_succ, List.map_cons, List.prod_cons, asc]

private theorem asc_eq_asc_mul_Tn {i : ℕ} (h : i < n) :
    d.asc i (n - i) = d.asc i (n - (i + 1)) * d.Tn (n - 1) := by
  have hlen : n - i = n - (i + 1) + 1 := by omega
  have hlast : i + (n - (i + 1)) = n - 1 := by omega
  rw [hlen]
  simp [asc, List.range'_concat, hlast]

private theorem desc_succ (a l : ℕ) : d.desc a (l + 1) = d.desc (a + 1) l * d.Tn a := by
  simp [desc, List.range'_succ]

private theorem desc_succ' (a l : ℕ) : d.desc a (l + 1) = d.Tn (a + l) * d.desc a l := by
  simp [desc, List.range'_concat]

/-- The ascending product `T a ⋯ T (a + l - 1)` shifts `T j` to `T (j + 1)`. -/
private theorem semiconjBy_asc {a l j : ℕ} (hj : a ≤ j) (hjk : j + 1 < a + l) (hk : a + l ≤ n) :
    SemiconjBy (d.asc a l) (d.Tn j) (d.Tn (j + 1)) :=
  List.semiconjBy_prod_map_range'_of_braid d.Tn (fun _ _ hm => d.Tn_braid (by omega))
    (fun _ _ _ hmm' _ => d.Tn_commute hmm') hj hjk

/-- The descending product `T (a + l - 1) ⋯ T a` shifts `T (j + 1)` to `T j`. -/
private theorem semiconjBy_desc {a l j : ℕ} (hj : a ≤ j) (hjk : j + 1 < a + l)
    (hk : a + l ≤ n) : SemiconjBy (d.desc a l) (d.Tn (j + 1)) (d.Tn j) :=
  List.semiconjBy_prod_reverse_map_range'_of_braid d.Tn (fun _ _ hm => d.Tn_braid (by omega))
    (fun _ _ _ hmm' _ => d.Tn_commute hmm') hj hjk

/-- `T j` commutes with a product of `T`'s whose indices all differ from `j` by at least two. -/
private theorem commute_Tn_prod {j : ℕ} {l : List ℕ} (hl : ∀ m ∈ l, j + 1 < m ∨ m + 1 < j) :
    Commute (d.Tn j) (l.map d.Tn).prod :=
  Commute.list_prod_right _ _ fun x hx => by
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hx
    rcases hl m hm with h | h
    · exact d.Tn_commute h
    · exact (d.Tn_commute h).symm

private theorem commute_Tn_asc {j a l : ℕ} (h : j + 1 < a ∨ a + l < j) :
    Commute (d.Tn j) (d.asc a l) :=
  d.commute_Tn_prod fun m hm => by rw [List.mem_range'_1] at hm; omega

private theorem commute_Tn_desc {j a l : ℕ} (h : j + 1 < a ∨ a + l < j) :
    Commute (d.Tn j) (d.desc a l) := by
  rw [desc, ← List.map_reverse]
  exact d.commute_Tn_prod fun m hm => by
    rw [List.mem_reverse, List.mem_range'_1] at hm; omega

/-- Shifting the indices of a product of `T`'s by `1`. -/
private theorem map_Tn_range'_succ (a l : ℕ) :
    (List.range' (a + 1) l).map d.Tn = (List.range' a l).map fun m => d.Tn (m + 1) := by
  induction l generalizing a with
  | zero => rfl
  | succ l ih => rw [List.range'_succ, List.range'_succ, List.map_cons, List.map_cons, ih]

/-- `π⁻¹ T (a + 1) ⋯ T (a + l) = T a ⋯ T (a + l - 1) π⁻¹`. -/
private theorem semiconjBy_asc_succ {a l : ℕ} (h : a + l < n) :
    SemiconjBy d.π⁻¹ (d.asc (a + 1) l) (d.asc a l) := by
  rw [asc, asc, map_Tn_range'_succ]
  exact SemiconjBy.list_prod_map fun m hm => d.semiconjBy_Tn (by
    rw [List.mem_range'_1] at hm; omega)

/-- `π⁻¹ T (a + l) ⋯ T (a + 1) = T (a + l - 1) ⋯ T a π⁻¹`. -/
private theorem semiconjBy_desc_succ {a l : ℕ} (h : a + l < n) :
    SemiconjBy d.π⁻¹ (d.desc (a + 1) l) (d.desc a l) := by
  rw [desc, desc, map_Tn_range'_succ, ← List.map_reverse, ← List.map_reverse]
  exact SemiconjBy.list_prod_map fun m hm => d.semiconjBy_Tn (by
    rw [List.mem_reverse, List.mem_range'_1] at hm; omega)

/-! ### The unnormalized `Y`-elements as units -/

/-- The unit `T i ⋯ T (n - 1) π⁻¹ (T (i - 1) ⋯ T 0)⁻¹`. -/
private def Yu (i : ℕ) : Aˣ := d.asc i (n - i) * d.π⁻¹ * (d.desc 0 i)⁻¹

/-- The unit `T (i + 1) ⋯ T (n - 1) π⁻¹ (T (i - 1) ⋯ T 0)⁻¹` between `Yu i` and `Yu (i + 1)`. -/
private def Z (i : ℕ) : Aˣ := d.asc (i + 1) (n - (i + 1)) * d.π⁻¹ * (d.desc 0 i)⁻¹

private theorem Yu_eq (i : ℕ) : d.Yu i = d.Tn i * d.Z i := by
  rw [Yu, Z, d.asc_eq_Tn_mul_asc i]
  group

private theorem Yu_succ_eq (i : ℕ) : d.Yu (i + 1) = d.Z i * (d.Tn i)⁻¹ := by
  rw [Yu, Z, desc_succ', Nat.zero_add]
  group

private theorem Yu_succ (i : ℕ) : d.Yu (i + 1) = (d.Tn i)⁻¹ * d.Yu i * (d.Tn i)⁻¹ := by
  rw [d.Yu_eq i, Yu_succ_eq]
  group

/-- The relation `T i (T (i + 1) ⋯ T (n - 1)) (T i ⋯ T (n - 2)) =
(T (i + 1) ⋯ T (n - 1)) (T i ⋯ T (n - 2)) T (n - 1)`. -/
private theorem semiconjBy_asc_mul_asc {i : ℕ} (h : i < n) :
    SemiconjBy (d.asc (i + 1) (n - (i + 1)) * d.asc i (n - (i + 1))) (d.Tn (n - 1)) (d.Tn i) := by
  have hg : SemiconjBy (d.asc i (n - i)) (d.asc i (n - (i + 1))) (d.asc (i + 1) (n - (i + 1))) := by
    simp only [asc]
    rw [map_Tn_range'_succ]
    exact SemiconjBy.list_prod_map fun m hm => d.semiconjBy_asc (by
      rw [List.mem_range'_1] at hm; omega) (by rw [List.mem_range'_1] at hm; omega) (by omega)
  rw [SemiconjBy, mul_assoc, ← d.asc_eq_asc_mul_Tn h, ← hg.eq, ← mul_assoc,
    ← d.asc_eq_Tn_mul_asc i]

/-- The relation `(T (i - 1) ⋯ T 0) (T i ⋯ T 1) T 0 = T i (T (i - 1) ⋯ T 0) (T i ⋯ T 1)`. -/
private theorem semiconjBy_desc_mul_desc {i : ℕ} (h : i < n) :
    SemiconjBy (d.desc 0 i * d.desc 1 i) (d.Tn 0) (d.Tn i) := by
  have hg : SemiconjBy (d.desc 0 (i + 1)) (d.desc 1 i) (d.desc 0 i) := by
    have e1 : d.desc 1 i = ((List.range' 0 i).reverse.map fun m => d.Tn (m + 1)).prod := by
      rw [desc, map_Tn_range'_succ, List.map_reverse]
    have e0 : d.desc 0 i = ((List.range' 0 i).reverse.map d.Tn).prod := by
      rw [desc, List.map_reverse]
    rw [e1, e0]
    refine SemiconjBy.list_prod_map fun m hm => ?_
    rw [List.mem_reverse, List.mem_range'_1] at hm
    exact d.semiconjBy_desc (l := i + 1) (Nat.zero_le m) (by omega) (by omega)
  have h1 : d.desc 1 i * d.Tn 0 = d.desc 0 (i + 1) := (d.desc_succ 0 i).symm
  have h2 : d.Tn i * d.desc 0 i = d.desc 0 (i + 1) := by
    rw [desc_succ', Nat.zero_add]
  rw [SemiconjBy, mul_assoc, h1, ← hg.eq, ← mul_assoc, h2]

/-- `T i` commutes with `(Z i) ^ 2`. -/
private theorem commute_Tn_Z_mul_Z (i : ℕ) : Commute (d.Tn i) (d.Z i * d.Z i) := by
  rcases Nat.lt_or_ge i n with h | h
  swap
  · rw [d.Tn_of_le h]
    exact Commute.one_left _
  have hPD : Commute (d.asc (i + 1) (n - (i + 1))) (d.desc 0 i)⁻¹ := by
    refine Commute.inv_right ?_
    rw [asc]
    exact (Commute.list_prod_left _ _ fun x hx => by
      obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hx
      rw [List.mem_range'_1] at hm
      exact (d.commute_Tn_desc (by omega)))
  have hZZ : d.Z i * d.Z i = (d.asc (i + 1) (n - (i + 1)) * d.asc i (n - (i + 1))) *
      d.π⁻¹ ^ 2 * (d.desc 0 i * d.desc 1 i)⁻¹ := by
    have h1 : d.π⁻¹ * d.asc (i + 1) (n - (i + 1)) = d.asc i (n - (i + 1)) * d.π⁻¹ :=
      (d.semiconjBy_asc_succ (by omega)).eq
    have h2 : d.π⁻¹ * d.desc 1 i = d.desc 0 i * d.π⁻¹ :=
      (d.semiconjBy_desc_succ (a := 0) (by omega)).eq
    have h2' : (d.desc 0 i)⁻¹ * d.π⁻¹ = d.π⁻¹ * (d.desc 1 i)⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← h2]
      group
    calc d.Z i * d.Z i
        = d.asc (i + 1) (n - (i + 1)) * (d.π⁻¹ * d.asc (i + 1) (n - (i + 1))) *
            ((d.desc 0 i)⁻¹ * d.π⁻¹) * (d.desc 0 i)⁻¹ := by
          simp only [Z, mul_assoc, hPD.symm.left_comm]
      _ = _ := by
          rw [h1, h2']
          group
  have hsemi : SemiconjBy (d.Z i * d.Z i) (d.Tn i) (d.Tn i) := by
    rw [hZZ]
    exact ((d.semiconjBy_asc_mul_asc h).mul_left (d.semiconjBy_Tn_zero)).mul_left
      (SemiconjBy.inv_symm_left_iff.2 (d.semiconjBy_desc_mul_desc h))
  exact hsemi.symm

private theorem commute_Yu_succ (i : ℕ) : Commute (d.Yu i) (d.Yu (i + 1)) := by
  have hc := d.commute_Tn_Z_mul_Z i
  rw [Commute, SemiconjBy, d.Yu_eq i, Yu_succ_eq]
  calc d.Tn i * d.Z i * (d.Z i * (d.Tn i)⁻¹) = d.Tn i * (d.Z i * d.Z i) * (d.Tn i)⁻¹ := by
        group
    _ = d.Z i * (d.Tn i)⁻¹ * (d.Tn i * d.Z i) := by
        rw [hc.eq]
        group

/-- `T j` commutes with `Yu i` unless `j + 1 = i` or `j = i`. -/
private theorem commute_Tn_Yu {i j : ℕ} (hi : i ≤ n) (h1 : j ≠ i) (h2 : j + 1 ≠ i) :
    Commute (d.Tn j) (d.Yu i) := by
  rcases Nat.lt_or_ge j n with hjn | hjn
  · refine Commute.symm ?_
    rw [Yu]
    rcases Nat.lt_or_gt_of_ne h1 with hji | hji
    · refine (SemiconjBy.mul_left ?_ (d.semiconjBy_Tn (by omega))).mul_left
        (SemiconjBy.inv_symm_left_iff.2 (d.semiconjBy_desc (Nat.zero_le j) (by omega) (by omega)))
      exact (d.commute_Tn_asc (by omega)).symm
    · obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      refine (SemiconjBy.mul_left ?_ (d.semiconjBy_Tn hjn)).mul_left
        (d.commute_Tn_desc (by omega)).inv_right.symm
      exact d.semiconjBy_asc (by omega) (by omega) (by omega)
  · rw [d.Tn_of_le hjn]
    exact Commute.one_left _

private theorem commute_Yu (i j : ℕ) : Commute (d.Yu i) (d.Yu j) := by
  wlog hij : i ≤ j generalizing i j
  · exact (this j i (by omega)).symm
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction m with
  | zero => exact Commute.refl _
  | succ m ih =>
    rcases m with _ | m
    · exact d.commute_Yu_succ i
    · have hT : Commute (d.Tn (i + (m + 1))) (d.Yu i) := by
        rcases Nat.lt_or_ge (i + (m + 1)) n with h | h
        · exact d.commute_Tn_Yu (by omega) (by omega) (by omega)
        · rw [d.Tn_of_le h]
          exact Commute.one_left _
      rw [← Nat.add_assoc, d.Yu_succ]
      exact (hT.symm.inv_right.mul_right (ih (by omega))).mul_right hT.symm.inv_right

/-! ### From the foldl expressions to the units -/

/-- Express `Y i` using ordered products of units on either side of `π⁻¹`. -/
theorem Y_eq_prod (i : Fin (n + 1)) :
    d.Y i = algebraMap k A (↑(t ^ ((i.val : ℤ) - n)) : k) *
      (↑(((List.finRange n).filter fun j => i.val ≤ j.val).map d.T).prod : A) *
      ((d.π⁻¹ : Aˣ) : A) *
      (↑(((List.finRange n).filter fun j => j.val < i.val).map fun j => (d.T j)⁻¹).prod : A) := by
  have hfold (l : List (Fin n)) (f : Fin n → Aˣ) :
      l.foldl (fun a j => a * (f j : A)) 1 = ((l.map f).prod : Aˣ) := by
    rw [List.foldl_mul_eq_mul_prod_map, one_mul, ← Units.coeHom_apply, map_list_prod,
      List.map_map]
    simp only [Function.comp_def, Units.coeHom_apply]
  rw [Y, hfold, hfold]

private theorem Y_eq (i : Fin (n + 1)) :
    d.Y i = algebraMap k A (↑(t ^ ((i.val : ℤ) - n)) : k) * (d.Yu i : A) := by
  have hT (p : ℕ → Bool) (f : Aˣ → Aˣ) :
      ((List.finRange n).filter fun j => p j.val).map (fun j => f (d.T j)) =
        ((List.range n).filter p).map fun m => f (d.Tn m) := by
    rw [← List.map_coe_finRange_eq_range, List.filter_map, List.map_map]
    simp only [Function.comp_def]
    refine List.map_congr_left fun j _ => ?_
    rw [d.Tn_of_lt j.isLt]
  have hle := hT (fun m => decide (i.val ≤ m)) id
  simp only [id] at hle
  have hlt := hT (fun m => decide (m < i.val)) Inv.inv
  rw [List.filter_le_range] at hle
  rw [List.filter_lt_range, Nat.min_eq_left (Nat.lt_succ_iff.mp i.isLt),
    List.range_eq_range'] at hlt
  have hdesc : ((List.range' 0 i).map fun m => (d.Tn m)⁻¹).prod = (d.desc 0 i)⁻¹ := by
    rw [desc, List.prod_inv_reverse, List.map_reverse, List.reverse_reverse, List.map_map]
    simp only [Function.comp_def]
  rw [Y_eq_prod, hle, hlt, hdesc, Yu, asc]
  simp only [Units.val_mul, mul_assoc]

/-! ### Main results -/

/-- Every normalized `Y`-element is invertible. -/
theorem isUnit_Y (i : Fin (n + 1)) : IsUnit (d.Y i) := by
  rw [Y_eq]
  exact ((Units.isUnit _).map (algebraMap k A)).mul (d.Yu i).isUnit

/-- **The cross relation for the normalized `Y`-elements.** For `i < n`,
`(T i)⁻¹ Y i (T i)⁻¹ = t⁻¹ Y (i + 1)`. -/
theorem Y_cross (i : Fin n) :
    (((d.T i)⁻¹ : Aˣ) : A) * d.Y i.castSucc * (((d.T i)⁻¹ : Aˣ) : A) =
      algebraMap k A (↑(t⁻¹) : k) * d.Y i.succ := by
  have hc : algebraMap k A (↑(t⁻¹) : k) * algebraMap k A (↑(t ^ (((i + 1 : ℕ) : ℤ) - n)) : k) =
      algebraMap k A (↑(t ^ ((i : ℤ) - n)) : k) := by
    rw [← map_mul, ← Units.val_mul, ← zpow_neg_one, ← zpow_add]
    congr 3
    push_cast
    ring
  have hscalar (x : A) := (Algebra.commute_algebraMap_right
    (↑(t ^ ((i : ℤ) - n)) : k) x).left_comm
  rw [Y_eq, Y_eq, Fin.val_succ, Fin.val_castSucc, d.Yu_succ, d.Tn_of_lt i.isLt,
    Fin.eta, ← mul_assoc (algebraMap k A (↑(t⁻¹) : k)), hc]
  simp only [Units.val_mul, mul_assoc, hscalar]

/-- **Distant commutation.** `T j` commutes with `Y i` unless `j + 1 = i` or `j = i`. -/
theorem commute_T_Y {i : Fin (n + 1)} {j : Fin n} (h1 : j.castSucc ≠ i) (h2 : j.succ ≠ i) :
    Commute (d.T j : A) (d.Y i) := by
  have h := d.commute_Tn_Yu (j := j) (Nat.lt_succ_iff.1 i.isLt) (fun h => h1 (Fin.ext h))
    (fun h => h2 (Fin.ext h))
  rw [d.Tn_of_lt j.isLt, Fin.eta] at h
  rw [Y_eq]
  exact (Algebra.commute_algebraMap_right _ _).mul_right h.units_val

/-- **The `Y`-elements commute.** -/
theorem Y_commute (i j : Fin (n + 1)) : d.Y i * d.Y j = d.Y j * d.Y i := by
  have h := (d.commute_Yu i j).units_val
  rw [Y_eq, Y_eq]
  have hc (r : k) (x : A) : Commute (algebraMap k A r) x := Algebra.commute_algebraMap_left r x
  exact ((hc _ _).mul_left ((hc _ _).symm.mul_right h)).eq

end TauCeti.DoubleAffineHeckeAlgebra.CyclicData
