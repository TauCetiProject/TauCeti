/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Data.List.FinRange
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Tactic.Group
import TauCeti.Algebra.BigOperators.Group.List
import TauCeti.Algebra.Group.TypeABraid

/-!
# Cyclic data of the type-A double affine Hecke algebra and the commuting `Y`-elements

For `N = n + 1`, a `CyclicData k A q t n` in a `k`-algebra `A` consists of units
`X 0, …, X n` and `T 0, …, T (n - 1)` of `A` satisfying the relations of the affine Hecke
algebra of `GL_N` (commuting `X`'s, the quadratic relations `(T i - t) (T i + 1) = 0`, the braid
relations, and the cross relations `T i X i T i = t X (i + 1)`), together with a unit `π` which
shifts the generators cyclically: `π X i π⁻¹ = X (i + 1)`, `π X n π⁻¹ = q⁻¹ X 0`,
`π T i π⁻¹ = T (i + 1)` and `π² T (n - 1) π⁻² = T 0`. These are the generator relations of
Cherednik's double affine Hecke algebra of `GL_N` in its cyclic presentation.

With `ω = π⁻¹`, the normalized `Y`-elements are
`Y i = t ^ (i - n) T i ⋯ T (n - 1) ω (T 0)⁻¹ ⋯ (T (i - 1))⁻¹` for `0 ≤ i ≤ n`. We prove that they
pairwise commute, using only the braid relations, the distant commutations and the cyclic
relations for `π` and the `T`'s (neither the quadratic relations nor any relation involving the
`X`'s). For `n = 0` there is a single element `Y 0 = ω`.

## Main definitions

* `TauCeti.DoubleAffineHeckeAlgebras.CyclicData`: the generators and relations above.
* `TauCeti.DoubleAffineHeckeAlgebras.CyclicData.Y`: the normalized `Y`-elements.

## Main results

* `CyclicData.Y_cross`: `(T i)⁻¹ Y i (T i)⁻¹ = t⁻¹ Y (i + 1)`.
* `CyclicData.commute_T_Y`: `T j` commutes with `Y i` unless `j = i - 1` or `j = i`.
* `CyclicData.Y_commute`: the `Y`-elements pairwise commute.

## References

* I. G. Macdonald, *Affine Hecke algebras and orthogonal polynomials*, Cambridge Tracts in
  Mathematics 157, Cambridge University Press, 2003, §§3.4–3.5, §§4.6–4.7.
-/

public section

noncomputable section

namespace TauCeti.DoubleAffineHeckeAlgebras

universe u v

/-- Generators and relations of the double affine Hecke algebra of `GL_(n + 1)` in its cyclic
presentation, realised by units of a `k`-algebra `A`: the affine Hecke relations between the
`X i` and the `T i`, and the cyclic shift `π`. -/
structure CyclicData (k : Type u) (A : Type v) [CommRing k] [Semiring A] [Algebra k A]
    (q t : kˣ) (n : ℕ) where
  /-- The Laurent generators `X 0, …, X n`. -/
  X : Fin (n + 1) → Aˣ
  /-- The finite Hecke generators `T 0, …, T (n - 1)`. -/
  T : Fin n → Aˣ
  /-- The `X`'s commute. -/
  x_comm : ∀ i j, X i * X j = X j * X i
  /-- The quadratic relation `T i ^ 2 = (t - 1) T i + t`. -/
  quadratic : ∀ i, (T i : A) * (T i : A) =
    algebraMap k A ((t : k) - 1) * (T i : A) + algebraMap k A (t : k)
  /-- The braid relation between neighbouring `T`'s. -/
  braid : ∀ i j, i.val + 1 = j.val → T i * T j * T i = T j * T i * T j
  /-- Distant `T`'s commute. -/
  distant : ∀ i j, i.val + 1 < j.val → T i * T j = T j * T i
  /-- The cross relation `T i X i T i = t X (i + 1)`. -/
  cross : ∀ i, (T i : A) * (X i.castSucc : A) * (T i : A) =
    algebraMap k A (t : k) * (X i.succ : A)
  /-- `T i` commutes with the `X j` other than `X i` and `X (i + 1)`. -/
  cross_distant : ∀ i j, j ≠ i.castSucc → j ≠ i.succ →
    (T i : A) * (X j : A) = (X j : A) * (T i : A)
  /-- The cyclic shift. -/
  π : Aˣ
  /-- `π` shifts the `X`'s up. -/
  cyclic_x : ∀ i : Fin n, π * X i.castSucc * π⁻¹ = X i.succ
  /-- `π` sends the last `X` to `q⁻¹` times the first. -/
  wrap_x : (π : A) * (X (Fin.last n) : A) * ((π⁻¹ : Aˣ) : A) =
    algebraMap k A (↑(q⁻¹) : k) * (X 0 : A)
  /-- `π` shifts the `T`'s up. -/
  cyclic_t : ∀ i j : Fin n, i.val + 1 = j.val → π * T i * π⁻¹ = T j
  /-- `π²` sends the last `T` to the first. -/
  wrap_t : ∀ i : Fin n, i.val + 1 = n →
    π ^ 2 * T i * (π⁻¹) ^ 2 = T ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt⟩

namespace CyclicData

variable {k : Type u} {A : Type v} [CommRing k] [Semiring A] [Algebra k A] {q t : kˣ} {n : ℕ}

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
  rw [SemiconjBy, d.Tn_of_lt (by omega : j < n), d.Tn_of_lt h,
    ← d.cyclic_t ⟨j, by omega⟩ ⟨j + 1, h⟩ rfl]
  group

/-- `π⁻² T 0 = T (n - 1) π⁻²`. -/
private theorem semiconjBy_Tn_zero (h : 0 < n) :
    SemiconjBy (d.π⁻¹ ^ 2) (d.Tn 0) (d.Tn (n - 1)) := by
  rw [SemiconjBy, d.Tn_of_lt h, d.Tn_of_lt (by omega : n - 1 < n),
    ← d.wrap_t ⟨n - 1, by omega⟩ (Nat.sub_add_cancel h)]
  group

/-! ### Ascending and descending products -/

/-- The ascending product `T a * ⋯ * T (a + l - 1)`. -/
private def asc (a l : ℕ) : Aˣ := ((List.range' a l).map d.Tn).prod

/-- The descending product `T (a + l - 1) * ⋯ * T a`. -/
private def desc (a l : ℕ) : Aˣ := ((List.range' a l).map d.Tn).reverse.prod

private theorem asc_eq_Tn_mul_asc {i : ℕ} (h : i < n) :
    d.asc i (n - i) = d.Tn i * d.asc (i + 1) (n - (i + 1)) := by
  rw [show n - i = n - (i + 1) + 1 by omega, asc, List.range'_succ, List.map_cons,
    List.prod_cons, asc]

private theorem asc_eq_asc_mul_Tn {i : ℕ} (h : i < n) :
    d.asc i (n - i) = d.asc i (n - (i + 1)) * d.Tn (n - 1) := by
  rw [show n - i = n - (i + 1) + 1 by omega]
  simp [asc, List.range'_concat, show i + (n - (i + 1)) = n - 1 by omega]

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

private theorem Yu_eq {i : ℕ} (h : i < n) : d.Yu i = d.Tn i * d.Z i := by
  rw [Yu, Z, d.asc_eq_Tn_mul_asc h]
  group

private theorem Yu_succ_eq (i : ℕ) : d.Yu (i + 1) = d.Z i * (d.Tn i)⁻¹ := by
  rw [Yu, Z, desc_succ', Nat.zero_add]
  group

private theorem Yu_succ {i : ℕ} (h : i < n) :
    d.Yu (i + 1) = (d.Tn i)⁻¹ * d.Yu i * (d.Tn i)⁻¹ := by
  rw [d.Yu_eq h, Yu_succ_eq]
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
    ← d.asc_eq_Tn_mul_asc h]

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
private theorem commute_Tn_Z_mul_Z {i : ℕ} (h : i < n) :
    Commute (d.Tn i) (d.Z i * d.Z i) := by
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
    exact ((d.semiconjBy_asc_mul_asc h).mul_left (d.semiconjBy_Tn_zero (by omega))).mul_left
      (SemiconjBy.inv_symm_left_iff.2 (d.semiconjBy_desc_mul_desc h))
  exact hsemi.symm

private theorem commute_Yu_succ {i : ℕ} (h : i < n) : Commute (d.Yu i) (d.Yu (i + 1)) := by
  have hc := d.commute_Tn_Z_mul_Z h
  rw [Commute, SemiconjBy, d.Yu_eq h, Yu_succ_eq]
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

private theorem commute_Yu {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) : Commute (d.Yu i) (d.Yu j) := by
  wlog hij : i ≤ j generalizing i j
  · exact (this hj hi (by omega)).symm
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction m with
  | zero => exact Commute.refl _
  | succ m ih =>
    rcases m with _ | m
    · exact d.commute_Yu_succ (by omega)
    · rw [← Nat.add_assoc, d.Yu_succ (by omega)]
      have hT := d.commute_Tn_Yu (j := i + (m + 1)) hi (by omega) (by omega)
      exact ((hT.symm.inv_right.mul_right (ih (by omega) (by omega))).mul_right
        hT.symm.inv_right)

/-! ### From the foldl expressions to the units -/

private theorem foldl_mul_val_eq_prod {ι : Type*} (l : List ι) (f : ι → Aˣ) :
    l.foldl (fun a j => a * (f j : A)) 1 = ((l.map f).prod : Aˣ) := by
  rw [← Units.coeHom_apply, map_list_prod, List.map_map, List.prod_eq_foldl, List.foldl_map]
  simp only [Function.comp_apply, Units.coeHom_apply]

/-- Express `Y i` using ordered products of units on either side of `π⁻¹`. -/
theorem Y_eq_prod (i : Fin (n + 1)) :
    d.Y i = algebraMap k A (↑(t ^ ((i.val : ℤ) - n)) : k) *
      (↑(((List.finRange n).filter fun j => i.val ≤ j.val).map d.T).prod : A) *
      ((d.π⁻¹ : Aˣ) : A) *
      (↑(((List.finRange n).filter fun j => j.val < i.val).map fun j => (d.T j)⁻¹).prod : A) := by
  rw [Y, foldl_mul_val_eq_prod, foldl_mul_val_eq_prod]

private theorem filter_range_split {i : ℕ} (hi : i ≤ n) :
    (List.range n).filter (fun m => decide (i ≤ m)) = List.range' i (n - i) ∧
    (List.range n).filter (fun m => decide (m < i)) = List.range' 0 i := by
  have hs := List.range'_append (s := 0) (m := i) (n := n - i) (step := 1)
  rw [Nat.one_mul, Nat.zero_add, Nat.add_sub_cancel' hi] at hs
  rw [List.range_eq_range', ← hs, List.filter_append, List.filter_append]
  constructor
  · rw [List.filter_eq_nil_iff.mpr ?_, List.filter_eq_self.mpr ?_, List.nil_append]
    all_goals simp only [List.mem_range'_1, decide_eq_true_eq]; omega
  · rw [List.filter_eq_self.mpr ?_, List.filter_eq_nil_iff.mpr ?_, List.append_nil]
    all_goals simp only [List.mem_range'_1, decide_eq_true_eq]; omega

private theorem Y_eq (i : Fin (n + 1)) :
    d.Y i = algebraMap k A (↑(t ^ ((i.val : ℤ) - n)) : k) * (d.Yu i : A) := by
  have hT (p : ℕ → Bool) (f : Aˣ → Aˣ) :
      ((List.finRange n).filter fun j => p j.val).map (fun j => f (d.T j)) =
        ((List.range n).filter p).map fun m => f (d.Tn m) := by
    rw [← List.map_coe_finRange_eq_range, List.filter_map, List.map_map]
    simp only [Function.comp_def]
    refine List.map_congr_left fun j _ => ?_
    rw [d.Tn_of_lt j.isLt]
  obtain ⟨hle, hlt⟩ := filter_range_split (Nat.lt_succ_iff.mp i.isLt)
  have h1 := hT (fun m => decide (i.val ≤ m)) id
  simp only [id] at h1
  rw [Y_eq_prod, h1, hT (fun m => decide (m < i.val)) Inv.inv,
    hle, hlt, Yu, asc, desc, List.prod_inv_reverse, List.map_reverse, List.reverse_reverse,
    List.map_map]
  simp only [Units.val_mul, mul_assoc, Function.comp_def]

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
  rw [Y_eq, Y_eq, Fin.val_succ, Fin.val_castSucc, d.Yu_succ i.isLt, d.Tn_of_lt i.isLt,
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
  have h := (d.commute_Yu (Nat.lt_succ_iff.1 i.isLt) (Nat.lt_succ_iff.1 j.isLt)).units_val
  rw [Y_eq, Y_eq]
  have hc (r : k) (x : A) : Commute (algebraMap k A r) x := Algebra.commute_algebraMap_left r x
  exact ((hc _ _).mul_left ((hc _ _).symm.mul_right h)).eq

end CyclicData

end TauCeti.DoubleAffineHeckeAlgebras
