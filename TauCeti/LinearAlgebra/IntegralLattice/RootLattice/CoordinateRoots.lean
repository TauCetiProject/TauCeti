/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.D8Plus.Isometry
public import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.Roots
public import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeA.ZeroSum
public import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeE.Roots
public import TauCeti.LinearAlgebra.RootSystem.ClassicalTypeD.Basic
import TauCeti.Data.Matrix.DotProduct
import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeD.CosetMinimum
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.Gram.Basic

/-!
# The coordinate root systems `Aₙ`, `Dₙ` and `E₈`

This file defines the three simply laced root systems as explicit sets of rational coordinate
vectors with the standard dot product:

* `TauCeti.rootsA n ⊆ ℚ^{n+1}`: the vectors `eᵢ - eⱼ`, `i ≠ j`;
* `TauCeti.rootsD n ⊆ ℚⁿ`: the vectors `±eᵢ ± eⱼ`, `i ≠ j`;
* `TauCeti.rootsE8 ⊆ ℚ⁸`: `rootsD 8` together with the vectors `½(±1, …, ±1)` with an even
  number of minus signs.

These are the coordinate models in which a graph with least eigenvalue at least `-2` is
represented, by the theorem of Cameron, Goethals, Seidel and Shult; a representation in `rootsA n`
or `rootsD n` is read off as a (generalized) line graph from the supports of the vectors.

Each set is identified with the norm-two vectors of the corresponding coordinate lattice: the
zero-sum lattice `TauCeti.IntegralLattice.zeroSumLattice n` for `Aₙ`, the checkerboard lattice
`TauCeti.IntegralLattice.checkerboardLattice n` for `Dₙ`, and the spinor glue lattice
`TauCeti.IntegralLattice.checkerboardPlusLattice 8` for `E₈`. The proofs rest on the classification
of the integral vectors of squared length two (`TauCeti.DynkinType.TypeDRoot`) and of the minimal
vectors of the spinor coset of `D₈`
(`TauCeti.IntegralLattice.sub_checkerboardSpinor_mem_and_form_self_eq_iff`). Since these lattices
are isometric to the root lattices of types `Aₙ` and `E₈`, the counts `|Aₙ| = n (n + 1)` and
`|E₈| = 240` are their representation numbers of `2`; the count `|Dₙ| = 2 n (n - 1)` holds in every
rank, including the degenerate ranks `n ≤ 3`.

The sets are closed under negation and under the reflections `v ↦ v - (v ⬝ᵥ r) • r` in their own
elements, and two of their vectors that are neither equal nor opposite have dot product `-1`, `0`
or `1`.

## Main declarations

* `TauCeti.rootsA`, `TauCeti.rootsD`, `TauCeti.rootsE8`: the coordinate root systems.
* `TauCeti.mem_rootsD_iff`: `Dₙ` consists of the integral vectors of squared length two.
* `TauCeti.mem_rootsA_iff_mem_rootsD`: `Aₙ` consists of the vectors of `Dₙ₊₁` with coordinate sum
  zero.
* `TauCeti.mem_rootsE8_iff`: `E₈` consists of the vectors of `D₈⁺` of squared length two.
* `TauCeti.image_vectorsOfNorm_two_zeroSumLattice`,
  `TauCeti.image_vectorsOfNorm_two_checkerboardLattice`,
  `TauCeti.image_vectorsOfNorm_two_checkerboardPlusLattice`: the norm-two vectors of the coordinate
  lattices are exactly the three sets.
* `TauCeti.ncard_rootsA`, `TauCeti.ncard_rootsD`, `TauCeti.ncard_rootsE8`: the root counts
  `n (n + 1)`, `2 n (n - 1)` and `240`.
* `TauCeti.sub_smul_mem_rootsA`, `TauCeti.sub_smul_mem_rootsD`, `TauCeti.sub_smul_mem_rootsE8`:
  closure under reflections.
* `TauCeti.dotProduct_mem_neg_one_zero_one_of_mem_rootsA` and its `D`, `E₈` analogues: the dot
  products of distinct non-opposite roots.
* `TauCeti.apply_eq_of_mem_rootsD_of_apply_eq_neg`: two vectors of `Dₙ` with nonnegative dot
  product and opposite nonzero entries at one coordinate agree at all other coordinates.
* `TauCeti.mul_mem_rootsD`: `Dₙ` is preserved by sign changes of coordinates.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Universitext, Springer, 2012, §8.3.3,
  pp. 109–110.
* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, 3rd ed., Chapter 4,
  §§6.1, 7.1 and 8.1.
* D. Cvetković, P. Rowlinson and S. Simić, *An Introduction to the Theory of Graph Spectra*,
  Cambridge University Press, 2010, §3.4.
-/

public section

open Finset Matrix

namespace TauCeti

open IntegralLattice

/-! ## The root system `Dₙ` -/

/-- The coordinate root system `Dₙ = {±eᵢ ± eⱼ : i ≠ j}` in `ℚⁿ`. -/
def rootsD (n : ℕ) : Set (Fin n → ℚ) :=
  {v | ∃ i j, i ≠ j ∧ ∃ s t : ℚ, (s = 1 ∨ s = -1) ∧ (t = 1 ∨ t = -1) ∧
    v = Pi.single i s + Pi.single j t}

section D

variable {n : ℕ} {v w r : Fin n → ℚ}

/-- Membership in `Dₙ`, unfolded. -/
theorem mem_rootsD :
    v ∈ rootsD n ↔ ∃ i j, i ≠ j ∧ ∃ s t : ℚ, (s = 1 ∨ s = -1) ∧ (t = 1 ∨ t = -1) ∧
      v = Pi.single i s + Pi.single j t :=
  Iff.rfl

/-- **`Dₙ` is the set of integral vectors of squared length two**, cast to `ℚⁿ`. -/
theorem rootsD_eq_range :
    rootsD n = Set.range fun x : DynkinType.TypeDRoot n ↦ fun i ↦ (x.val i : ℚ) := by
  ext v
  constructor
  · rintro ⟨i, j, hij, s, t, hs, ht, rfl⟩
    have hsq {a b : ℤ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
        (Pi.single i a + Pi.single j b : Fin n → ℤ) ⬝ᵥ (Pi.single i a + Pi.single j b) = 2 := by
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        simp [dotProduct_add, hij, hij.symm]
    have hint {s : ℚ} (hs : s = 1 ∨ s = -1) : ∃ a : ℤ, (a = 1 ∨ a = -1) ∧ (a : ℚ) = s := by
      rcases hs with rfl | rfl
      exacts [⟨1, by simp⟩, ⟨-1, by simp⟩]
    obtain ⟨a, ha, rfl⟩ := hint hs
    obtain ⟨b, hb, rfl⟩ := hint ht
    have hcast :=
      Pi.apply_single (ι := Fin n) (fun _ ↦ (Int.cast : ℤ → ℚ)) fun _ ↦ Int.cast_zero
    exact ⟨⟨_, hsq ha hb⟩, funext fun k ↦ by simp [hcast]⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨i, j, hij, hx | hx | hx⟩ := x.exists_eq_single_sub_or_add_or_neg_add <;>
      [refine ⟨i, j, hij, 1, -1, .inl rfl, .inr rfl, funext fun k ↦ ?_⟩;
        refine ⟨i, j, hij, 1, 1, .inl rfl, .inl rfl, funext fun k ↦ ?_⟩;
        refine ⟨i, j, hij, -1, -1, .inr rfl, .inr rfl, funext fun k ↦ ?_⟩] <;>
      rcases eq_or_ne k i with rfl | hki <;> rcases eq_or_ne k j with rfl | hkj <;> simp_all

/-- **`Dₙ` consists of the integral vectors of squared length two.** -/
theorem mem_rootsD_iff : v ∈ rootsD n ↔ (∀ i, ∃ z : ℤ, v i = z) ∧ v ⬝ᵥ v = 2 := by
  rw [rootsD_eq_range]
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨fun i ↦ ⟨x.val i, rfl⟩, ?_⟩
    rw [intCast_dotProduct, x.property, Int.cast_ofNat]
  · rintro ⟨hint, hv⟩
    choose z hz using hint
    obtain rfl : v = fun i ↦ (z i : ℚ) := funext hz
    rw [intCast_dotProduct] at hv
    exact ⟨⟨z, by exact_mod_cast hv⟩, rfl⟩

/-- Every vector of `Dₙ` has squared length two. -/
theorem dotProduct_self_of_mem_rootsD (hv : v ∈ rootsD n) : v ⬝ᵥ v = 2 :=
  (mem_rootsD_iff.mp hv).2

/-- `Dₙ` is closed under negation. -/
@[simp]
theorem neg_mem_rootsD : -v ∈ rootsD n ↔ v ∈ rootsD n := by
  simp only [mem_rootsD_iff, Pi.neg_apply, neg_dotProduct, dotProduct_neg, neg_neg]
  refine and_congr_left' (forall_congr' fun i ↦
    ⟨fun ⟨z, hz⟩ ↦ ⟨-z, by rw [Int.cast_neg, ← hz, neg_neg]⟩, fun ⟨z, hz⟩ ↦ ⟨-z, by simp [hz]⟩⟩)

/-- The dot product of two vectors of `Dₙ` is an integer. -/
theorem exists_dotProduct_eq_intCast_of_mem_rootsD (hv : v ∈ rootsD n) (hw : w ∈ rootsD n) :
    ∃ z : ℤ, v ⬝ᵥ w = z := by
  choose a ha using (mem_rootsD_iff.mp hv).1
  choose b hb using (mem_rootsD_iff.mp hw).1
  obtain rfl : v = fun i ↦ (a i : ℚ) := funext ha
  obtain rfl : w = fun i ↦ (b i : ℚ) := funext hb
  exact ⟨a ⬝ᵥ b, intCast_dotProduct a b⟩

/-- **`Dₙ` is closed under the reflection `v ↦ v - (v ⬝ᵥ r) • r` in each of its vectors.** -/
theorem sub_smul_mem_rootsD (hv : v ∈ rootsD n) (hr : r ∈ rootsD n) :
    v - (v ⬝ᵥ r) • r ∈ rootsD n := by
  rw [rootsD_eq_range] at hv hr ⊢
  obtain ⟨x, rfl⟩ := hv
  obtain ⟨y, rfl⟩ := hr
  exact ⟨DynkinType.typeDRootReflection y x, funext fun i ↦ by
    simp [DynkinType.typeDRootReflection_val, intCast_dotProduct]⟩

/-- Two vectors of `Dₙ` that are neither equal nor opposite have dot product `-1`, `0` or `1`. -/
theorem dotProduct_mem_neg_one_zero_one_of_mem_rootsD (hv : v ∈ rootsD n) (hw : w ∈ rootsD n)
    (hne : v ≠ w) (hneg : v ≠ -w) : v ⬝ᵥ w ∈ ({-1, 0, 1} : Set ℚ) :=
  dotProduct_mem_neg_one_zero_one_of_dotProduct_self_eq_two (dotProduct_self_of_mem_rootsD hv)
    (dotProduct_self_of_mem_rootsD hw) (exists_dotProduct_eq_intCast_of_mem_rootsD hv hw) hne hneg

/-- **The coordinate model of `Dₙ`**: the norm-two vectors of the checkerboard lattice are exactly
the vectors of `Dₙ`. -/
theorem image_vectorsOfNorm_two_checkerboardLattice :
    (↑) '' (checkerboardLattice n).vectorsOfNorm 2 = rootsD n := by
  ext v
  have hD := mem_rootsD_iff (v := v)
  simp only [dotProduct] at hD
  simp only [Set.mem_image, mem_vectorsOfNorm, norm_apply, checkerboardLattice_form_apply,
    Subtype.exists, checkerboardLattice_carrier, mem_checkerboardCarrier_iff, exists_and_left,
    exists_prop, exists_eq_right_right, hD]
  constructor
  · rintro ⟨hnorm, hint, -⟩
    exact ⟨hint, hnorm⟩
  · rintro ⟨hint, hnorm⟩
    refine ⟨hnorm, hint, ?_⟩
    obtain ⟨x, rfl⟩ := rootsD_eq_range ▸ hD.mpr ⟨hint, hnorm⟩
    obtain ⟨m, hm⟩ := DynkinType.even_sum_typeDRoot x
    exact ⟨m, by rw [← Int.cast_sum, hm]; push_cast; ring⟩

/-- **There are `2 n (n - 1)` vectors in `Dₙ`.** -/
theorem ncard_rootsD : (rootsD n).ncard = 2 * n * (n - 1) := by
  rw [rootsD_eq_range, Set.ncard_range_of_injective, DynkinType.natCard_typeDRoot]
  intro x y h
  refine Subtype.ext (funext fun i ↦ ?_)
  have hi := congrFun h i
  simp only at hi
  exact_mod_cast hi

/-- `Dₙ` is finite. -/
theorem finite_rootsD : (rootsD n).Finite := by
  rw [rootsD_eq_range]
  exact Set.finite_range _

/-- Every coordinate of a vector of `Dₙ` is `-1`, `0` or `1`. -/
theorem apply_eq_neg_one_or_eq_zero_or_eq_one_of_mem_rootsD (hv : v ∈ rootsD n) (k : Fin n) :
    v k = -1 ∨ v k = 0 ∨ v k = 1 := by
  obtain ⟨i, j, hij, s, t, hs, ht, rfl⟩ := hv
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;>
    rcases eq_or_ne k i with rfl | hki <;> rcases eq_or_ne k j with rfl | hkj <;> simp_all

/-- Besides any given coordinate `l`, a vector of `Dₙ` has a nonzero coordinate. -/
theorem exists_ne_apply_ne_zero_of_mem_rootsD (hv : v ∈ rootsD n) (l : Fin n) :
    ∃ p ≠ l, v p ≠ 0 := by
  obtain ⟨i, j, hij, s, t, hs, ht, rfl⟩ := hv
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have ht0 : t ≠ 0 := by rcases ht with rfl | rfl <;> norm_num
  rcases eq_or_ne l i with rfl | hli
  · exact ⟨j, hij.symm, by simp [hij.symm, ht0]⟩
  · exact ⟨i, hli.symm, by simp [hij, hs0]⟩

/-- Two vectors of `Dₙ` with dot product `2` are equal. -/
theorem eq_of_mem_rootsD_of_dotProduct_eq_two (hv : v ∈ rootsD n) (hw : w ∈ rootsD n)
    (h : v ⬝ᵥ w = 2) : v = w := by
  by_contra hne
  by_cases hneg : v = -w
  · rw [hneg, neg_dotProduct, dotProduct_self_of_mem_rootsD hw] at h
    norm_num at h
  · have h' := dotProduct_mem_neg_one_zero_one_of_mem_rootsD hv hw hne hneg
    rw [h] at h'
    norm_num at h'

/-- **Opposite coordinates force agreement elsewhere.** If two vectors of `Dₙ` have nonnegative
dot product and opposite nonzero `l`-th coordinates, then they agree at every other coordinate:
`|v - w|² = 4 - 2 v ⬝ᵥ w ≤ 4`, and the `l`-th coordinate alone contributes `4`. -/
theorem apply_eq_of_mem_rootsD_of_apply_eq_neg (hv : v ∈ rootsD n) (hw : w ∈ rootsD n)
    (h0 : 0 ≤ v ⬝ᵥ w) {l : Fin n} (hl : v l = -w l) (hl0 : v l ≠ 0) {k : Fin n} (hk : k ≠ l) :
    v k = w k := by
  have hvl : v l * v l = 1 := by
    rcases apply_eq_neg_one_or_eq_zero_or_eq_one_of_mem_rootsD hv l with h | h | h
    exacts [by norm_num [h], absurd h hl0, by norm_num [h]]
  have hsum : (v - w) ⬝ᵥ (v - w) = 4 - 2 * (v ⬝ᵥ w) := by
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_self_of_mem_rootsD hv,
      dotProduct_self_of_mem_rootsD hw, dotProduct_comm w v]
    ring
  have hsplit := add_sum_erase univ (fun i ↦ (v - w) i * (v - w) i) (mem_univ l)
  have hl4 : (v - w) l * (v - w) l = 4 := by
    rw [Pi.sub_apply]
    linear_combination 4 * hvl - (3 * v l - w l) * hl
  -- The other coordinates contribute nothing.
  have hrest : ∑ i ∈ univ.erase l, (v - w) i * (v - w) i = 0 := by
    refine le_antisymm ?_ (sum_nonneg fun i _ ↦ mul_self_nonneg _)
    have : (v - w) ⬝ᵥ (v - w) = ∑ i, (v - w) i * (v - w) i := rfl
    linarith
  have hk' := (sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_self_nonneg ((v - w) i)).mp hrest k
    (mem_erase.mpr ⟨hk, mem_univ k⟩)
  rwa [mul_self_eq_zero, Pi.sub_apply, sub_eq_zero] at hk'

/-- Changing the signs of some coordinates maps `Dₙ` into itself. -/
theorem mul_mem_rootsD {ε : Fin n → ℚ} (hε : ∀ k, ε k = 1 ∨ ε k = -1) (hv : v ∈ rootsD n) :
    ε * v ∈ rootsD n := by
  rw [mem_rootsD_iff] at hv ⊢
  refine ⟨fun k ↦ ?_, ?_⟩
  · obtain ⟨z, hz⟩ := hv.1 k
    rcases hε k with h | h
    exacts [⟨z, by simp [h, hz]⟩, ⟨-z, by simp [h, hz]⟩]
  · rw [← hv.2]
    refine sum_congr rfl fun k _ ↦ ?_
    rcases hε k with h | h <;> simp [h]

end D

/-! ## The root system `Aₙ` -/

/-- The coordinate root system `Aₙ = {eᵢ - eⱼ : i ≠ j}` in `ℚ^{n+1}`. -/
def rootsA (n : ℕ) : Set (Fin (n + 1) → ℚ) :=
  {v | ∃ i j, i ≠ j ∧ v = Pi.single i 1 - Pi.single j 1}

section A

variable {n : ℕ} {v w r : Fin (n + 1) → ℚ}

/-- Membership in `Aₙ`, unfolded. -/
theorem mem_rootsA : v ∈ rootsA n ↔ ∃ i j, i ≠ j ∧ v = Pi.single i 1 - Pi.single j 1 :=
  Iff.rfl

/-- **`Aₙ` consists of the vectors of `Dₙ₊₁` with coordinate sum zero.** -/
theorem mem_rootsA_iff_mem_rootsD : v ∈ rootsA n ↔ v ∈ rootsD (n + 1) ∧ ∑ i, v i = 0 := by
  constructor
  · rintro ⟨i, j, hij, rfl⟩
    refine ⟨⟨i, j, hij, 1, -1, .inl rfl, .inr rfl, by rw [Pi.single_neg, sub_eq_add_neg]⟩, ?_⟩
    simp [Finset.sum_sub_distrib]
  · rintro ⟨⟨i, j, hij, s, t, hs, ht, rfl⟩, hsum⟩
    simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ,
      ite_true] at hsum
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
    · norm_num at hsum
    · exact ⟨i, j, hij, by rw [Pi.single_neg, sub_eq_add_neg]⟩
    · exact ⟨j, i, hij.symm, by rw [Pi.single_neg]; abel⟩
    · norm_num at hsum

/-- `Aₙ ⊆ Dₙ₊₁`. -/
theorem rootsA_subset_rootsD : rootsA n ⊆ rootsD (n + 1) :=
  fun _ hv ↦ (mem_rootsA_iff_mem_rootsD.mp hv).1

/-- Every vector of `Aₙ` has squared length two. -/
theorem dotProduct_self_of_mem_rootsA (hv : v ∈ rootsA n) : v ⬝ᵥ v = 2 :=
  dotProduct_self_of_mem_rootsD (rootsA_subset_rootsD hv)

/-- `Aₙ` is closed under negation. -/
@[simp]
theorem neg_mem_rootsA : -v ∈ rootsA n ↔ v ∈ rootsA n := by
  simp [mem_rootsA_iff_mem_rootsD, Finset.sum_neg_distrib]

/-- **`Aₙ` is closed under the reflection `v ↦ v - (v ⬝ᵥ r) • r` in each of its vectors.** -/
theorem sub_smul_mem_rootsA (hv : v ∈ rootsA n) (hr : r ∈ rootsA n) :
    v - (v ⬝ᵥ r) • r ∈ rootsA n := by
  rw [mem_rootsA_iff_mem_rootsD] at hv hr ⊢
  refine ⟨sub_smul_mem_rootsD hv.1 hr.1, ?_⟩
  simp [Finset.sum_sub_distrib, ← Finset.mul_sum, hv.2, hr.2]

/-- Two vectors of `Aₙ` that are neither equal nor opposite have dot product `-1`, `0` or `1`. -/
theorem dotProduct_mem_neg_one_zero_one_of_mem_rootsA (hv : v ∈ rootsA n) (hw : w ∈ rootsA n)
    (hne : v ≠ w) (hneg : v ≠ -w) : v ⬝ᵥ w ∈ ({-1, 0, 1} : Set ℚ) :=
  dotProduct_mem_neg_one_zero_one_of_mem_rootsD (rootsA_subset_rootsD hv)
    (rootsA_subset_rootsD hw) hne hneg

/-- **The coordinate model of `Aₙ`**: the norm-two vectors of the zero-sum lattice are exactly the
vectors of `Aₙ`. -/
theorem image_vectorsOfNorm_two_zeroSumLattice :
    (fun x : zeroSumLattice n ↦ ((x : singleParityCheckCode ℚ (Fin (n + 1))) :
      Fin (n + 1) → ℚ)) '' (zeroSumLattice n).vectorsOfNorm 2 = rootsA n := by
  ext v
  rw [mem_rootsA_iff_mem_rootsD, mem_rootsD_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_vectorsOfNorm, norm_apply, zeroSumLattice_form, zeroSumForm_apply] at hx
    exact ⟨⟨(mem_zeroSumLattice_carrier_iff n _).mp x.property, hx⟩,
      (mem_singleParityCheckCode _ _).mp (x : singleParityCheckCode ℚ (Fin (n + 1))).property⟩
  · rintro ⟨⟨hint, hnorm⟩, hsum⟩
    let y : singleParityCheckCode ℚ (Fin (n + 1)) := ⟨v, (mem_singleParityCheckCode _ _).mpr hsum⟩
    refine ⟨⟨y, (mem_zeroSumLattice_carrier_iff n y).mpr fun i ↦ (hint i).imp fun _ h ↦ h⟩,
      ?_, rfl⟩
    rw [mem_vectorsOfNorm, norm_apply, zeroSumLattice_form, zeroSumForm_apply]
    exact hnorm

/-- **There are `n (n + 1)` vectors in `Aₙ`**, the representation number of `2` of the root
lattice of type `Aₙ`. -/
theorem ncard_rootsA : (rootsA n).ncard = n * (n + 1) := by
  rw [← image_vectorsOfNorm_two_zeroSumLattice,
    Set.ncard_image_of_injective _ fun _ _ h ↦ Subtype.val_injective (Subtype.val_injective h),
    ← representationNumber_def, ← (typeAIsometryZeroSumLattice n).representationNumber_eq,
    representationNumber_typeARootLattice_two]

/-- `Aₙ` is finite. -/
theorem finite_rootsA : (rootsA n).Finite :=
  finite_rootsD.subset rootsA_subset_rootsD

end A

/-! ## The root system `E₈` -/

/-- The coordinate root system `E₈`: `D₈` together with the vectors `½(±1, …, ±1)` with an even
number of minus signs. -/
def rootsE8 : Set (Fin 8 → ℚ) :=
  rootsD 8 ∪ {v | (∀ i, v i = 1 / 2 ∨ v i = -(1 / 2)) ∧ Even #{i | v i = -(1 / 2)}}

section E8

variable {v w r : Fin 8 → ℚ}

/-- Membership in `E₈`, unfolded. -/
theorem mem_rootsE8 :
    v ∈ rootsE8 ↔
      v ∈ rootsD 8 ∨ (∀ i, v i = 1 / 2 ∨ v i = -(1 / 2)) ∧ Even #{i | v i = -(1 / 2)} :=
  Iff.rfl

/-- `D₈ ⊆ E₈`. -/
theorem rootsD_subset_rootsE8 : rootsD 8 ⊆ rootsE8 :=
  Set.subset_union_left

/-- **`E₈` consists of the vectors of squared length two of the spinor glue lattice `D₈⁺`.** -/
theorem mem_rootsE8_iff :
    v ∈ rootsE8 ↔ v ∈ (checkerboardPlusLattice 8 (by decide)).carrier ∧ v ⬝ᵥ v = 2 := by
  have hD : v ∈ rootsD 8 ↔ v ∈ checkerboardCarrier 8 ∧ ∑ i, v i * v i = 2 := by
    rw [← image_vectorsOfNorm_two_checkerboardLattice]
    simp only [Set.mem_image, mem_vectorsOfNorm, norm_apply, checkerboardLattice_form_apply,
      Subtype.exists, checkerboardLattice_carrier, exists_and_right, exists_eq_right, exists_prop]
  have hS := sub_checkerboardSpinor_mem_and_form_self_eq_iff v
  rw [checkerboardLattice_form_apply, show ((8 : ℕ) : ℚ) / 4 = 2 by norm_num] at hS
  rw [mem_rootsE8, checkerboardPlusLattice_carrier, mem_checkerboardPlusCarrier_iff 8 (by decide),
    checkerboardLattice_carrier, hD, ← hS, dotProduct]
  tauto

/-- Every vector of `E₈` has squared length two. -/
theorem dotProduct_self_of_mem_rootsE8 (hv : v ∈ rootsE8) : v ⬝ᵥ v = 2 :=
  (mem_rootsE8_iff.mp hv).2

/-- `E₈` is closed under negation. -/
@[simp]
theorem neg_mem_rootsE8 : -v ∈ rootsE8 ↔ v ∈ rootsE8 := by
  simp [mem_rootsE8_iff]

/-- The dot product of two vectors of `E₈` is an integer, `D₈⁺` being an integral lattice. -/
theorem exists_dotProduct_eq_intCast_of_mem_rootsE8 (hv : v ∈ rootsE8) (hw : w ∈ rootsE8) :
    ∃ z : ℤ, v ⬝ᵥ w = z := by
  obtain ⟨z, hz⟩ := Submodule.mem_one.mp <| (checkerboardPlusLattice 8 (by decide)).form_mem_one
    ⟨v, (mem_rootsE8_iff.mp hv).1⟩ ⟨w, (mem_rootsE8_iff.mp hw).1⟩
  refine ⟨z, ?_⟩
  rw [checkerboardPlusLattice_form, checkerboardLattice_form_apply] at hz
  exact hz.symm

/-- **`E₈` is closed under the reflection `v ↦ v - (v ⬝ᵥ r) • r` in each of its vectors.** -/
theorem sub_smul_mem_rootsE8 (hv : v ∈ rootsE8) (hr : r ∈ rootsE8) :
    v - (v ⬝ᵥ r) • r ∈ rootsE8 := by
  obtain ⟨c, hc⟩ := exists_dotProduct_eq_intCast_of_mem_rootsE8 hv hr
  rw [mem_rootsE8_iff] at hv hr ⊢
  refine ⟨?_, ?_⟩
  · rw [hc, Int.cast_smul_eq_zsmul]
    exact sub_mem hv.1 (Submodule.smul_mem _ c hr.1)
  · exact (reflect_dotProduct_self hr.2 v).trans hv.2

/-- Two vectors of `E₈` that are neither equal nor opposite have dot product `-1`, `0` or `1`. -/
theorem dotProduct_mem_neg_one_zero_one_of_mem_rootsE8 (hv : v ∈ rootsE8) (hw : w ∈ rootsE8)
    (hne : v ≠ w) (hneg : v ≠ -w) : v ⬝ᵥ w ∈ ({-1, 0, 1} : Set ℚ) :=
  dotProduct_mem_neg_one_zero_one_of_dotProduct_self_eq_two (dotProduct_self_of_mem_rootsE8 hv)
    (dotProduct_self_of_mem_rootsE8 hw) (exists_dotProduct_eq_intCast_of_mem_rootsE8 hv hw) hne
    hneg

/-- **The coordinate model of `E₈`**: the norm-two vectors of the spinor glue lattice `D₈⁺` are
exactly the vectors of `E₈`. -/
theorem image_vectorsOfNorm_two_checkerboardPlusLattice :
    (↑) '' (checkerboardPlusLattice 8 (by decide)).vectorsOfNorm 2 = rootsE8 := by
  ext v
  simp only [Set.mem_image, mem_vectorsOfNorm, norm_apply, checkerboardPlusLattice_form,
    checkerboardLattice_form_apply, Subtype.exists, exists_and_right, exists_eq_right,
    mem_rootsE8_iff, exists_prop, dotProduct]

/-- **There are `240` vectors in `E₈`**, the representation number of `2` of the root lattice of
type `E₈`. -/
theorem ncard_rootsE8 : rootsE8.ncard = 240 := by
  rw [← image_vectorsOfNorm_two_checkerboardPlusLattice,
    Set.ncard_image_of_injective _ Subtype.val_injective, ← representationNumber_def,
    ← typeE₈IsometryD8Plus.representationNumber_eq, representationNumber_typeE₈RootLattice_two]

/-- `E₈` is finite. -/
theorem finite_rootsE8 : rootsE8.Finite := by
  rw [← image_vectorsOfNorm_two_checkerboardPlusLattice]
  exact ((isPosDef_checkerboardPlusLattice 8 (by decide)).finite_vectorsOfNorm 2).image _

end E8

end TauCeti
