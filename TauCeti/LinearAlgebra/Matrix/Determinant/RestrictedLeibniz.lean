/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Restricted Leibniz sums and entries that are sums of contributions

Fix rows `f i` and columns `h i` of a square matrix `A`, for `i` in a finite type. The restricted
Leibniz sum `Λ_A(f; h)` is made of the terms of the Leibniz expansion of `det A` whose permutation
`π` sends every row `f i` to the column `h i`, each without its factors `A (f i) (h i)`:
`Λ_A(f; h) = ∑_{π (f i) = h i} sign π * ∏_{x ∉ f} A x (π x)`. It is, up to a sign, the
complementary minor of `A` on the rows outside `f` and the columns outside `h`, so it makes sense
for a singular `A`; for `det A` a unit it is `det A` times a minor of `A⁻¹`. When a row or a column
is repeated in the families it is `0`.

These sums arise when a determinant counts perfect matchings: if the entry `A x y` is the sum of the
contributions `c x k` of the edges `k` joining `x` to `y`, the Leibniz expansion of `det A` becomes
a signed sum over the choices `g` of an edge `g x` at every `x` that match each `y` once, and the
choices that contain prescribed edges contribute the product of the contributions of these edges
times a restricted Leibniz sum. With several edges joining `x` to `y` the entry `A x y` cannot
replace the contribution of the prescribed edge.

Jacobi's identity, the value of `Λ_A(f; h)` in terms of `A⁻¹`, is the form in which determinantal
correlations of perfect matchings are read off an inverse Kasteleyn matrix. For distinct rows `f i`,
`Λ_A(f; h)` is the determinant of `A` with each row `f i` replaced by the standard basis row at
`h i`, a perturbation of `A` of rank at most the number of these rows, and the generalized matrix
determinant lemma `Matrix.det_add_mul` evaluates it.

## Main definitions

* `Matrix.restrictedLeibnizSum A f h`: the restricted Leibniz sum `Λ_A(f; h)`.

## Main statements

* `Matrix.restrictedLeibnizSum_of_isEmpty`: for empty families it is `det A`.
* `Matrix.restrictedLeibnizSum_of_unique`: for one row `x` and one column `y` it is the entry
  `adjugate A y x`.
* `Matrix.det_eq_prod_mul_restrictedLeibnizSum`: for distinct rows `f i`, replacing every row `f i`
  of `A` by `c i` times the standard basis row at `h i` gives a matrix of determinant
  `(∏ i, c i) * Λ_A(f; h)`.
* `Matrix.restrictedLeibnizSum_eq_sign_mul_det_submatrix`: it is a signed complementary minor.
* `Matrix.restrictedLeibnizSum_eq_det_mul_det_submatrix_nonsing_inv`: **Jacobi's identity**, its
  value `det A * det [A⁻¹ (h i) (f j)]` for `det A` a unit.
* `Matrix.det_of_sum_ite_eq_sum`: the Leibniz expansion of a matrix whose entries are sums of
  contributions.
* `Matrix.prod_mul_restrictedLeibnizSum_of_sum_ite`: the part of that expansion made of the choices
  with prescribed values.

## References

* C. G. J. Jacobi, *De formatione et proprietatibus determinantium*, Journal fuer die reine und
  angewandte Mathematik 22 (1841), 285-318.
-/

public section

open Equiv

namespace Matrix

variable {n ι κ R : Type*} [CommRing R] [Fintype n] [DecidableEq n] [Fintype ι] [Fintype κ]

/-! ### Restricted Leibniz sums -/

open Classical in
/-- The restricted Leibniz sum `Λ_A(f; h)`: the sum, over the permutations `π` sending every row
`f i` to the column `h i`, of `sign π` times the product of the entries `A x (π x)` at the rows `x`
outside the family `f`. It is `0` by definition when a row is repeated in the family `f`, and
`Matrix.restrictedLeibnizSum_of_not_injective_right` says that it is `0` when a column is repeated
in the family `h`. -/
noncomputable def restrictedLeibnizSum (A : Matrix n n R) (f h : ι → n) : R :=
  if Function.Injective f then
    ∑ π : Perm n with ∀ i, π (f i) = h i,
      ((Perm.sign π : ℤ) : R) * ∏ x ∈ (Finset.univ.image f)ᶜ, A x (π x)
  else 0

theorem restrictedLeibnizSum_of_injective (A : Matrix n n R) {f : ι → n}
    (hf : Function.Injective f) (h : ι → n) :
    A.restrictedLeibnizSum f h = ∑ π : Perm n with ∀ i, π (f i) = h i,
      ((Perm.sign π : ℤ) : R) * ∏ x ∈ (Finset.univ.image f)ᶜ, A x (π x) := by
  rw [restrictedLeibnizSum, ite_eq_left hf]

/-- A repeated row makes the restricted Leibniz sum `0`. -/
theorem restrictedLeibnizSum_of_not_injective_left (A : Matrix n n R) {f : ι → n}
    (hf : ¬Function.Injective f) (h : ι → n) : A.restrictedLeibnizSum f h = 0 :=
  ite_eq_right hf

/-- A repeated column makes the restricted Leibniz sum `0`: no permutation sends distinct rows to
the same column. -/
theorem restrictedLeibnizSum_of_not_injective_right (A : Matrix n n R) (f : ι → n) {h : ι → n}
    (hh : ¬Function.Injective h) : A.restrictedLeibnizSum f h = 0 := by
  by_cases hf : Function.Injective f
  · rw [restrictedLeibnizSum_of_injective A hf]
    refine Finset.sum_eq_zero fun π hπ => (hh ?_).elim
    rw [← funext (Finset.mem_filter.1 hπ).2]
    exact π.injective.comp hf
  · exact restrictedLeibnizSum_of_not_injective_left A hf h

/-- **Replacing rows by multiples of basis rows.** Let the rows `f i` be distinct. If `B` is `A`
with every row `f i` replaced by `c i` times the standard basis row at `h i`, then
`det B = (∏ i, c i) * Λ_A(f; h)`. -/
theorem det_eq_prod_mul_restrictedLeibnizSum {A B : Matrix n n R} {f h : ι → n}
    (hf : Function.Injective f) (c : ι → R) (hB : ∀ i, B (f i) = Pi.single (h i) (c i))
    (hAB : ∀ x ∉ Set.range f, B x = A x) :
    B.det = (∏ i, c i) * A.restrictedLeibnizSum f h := by
  classical
  rw [restrictedLeibnizSum_of_injective A hf, ← det_transpose, det_apply', Finset.sum_filter,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [← Finset.prod_mul_prod_compl (Finset.univ.image f), Finset.prod_image hf.injOn,
    Finset.prod_congr (s₁ := (Finset.univ.image f)ᶜ) rfl fun x hx => show Bᵀ (π x) x = A x (π x) by
      rw [transpose_apply, hAB x (by simpa using hx)]]
  simp only [transpose_apply, hB, Pi.single_apply, Fintype.prod_ite_zero]
  split_ifs
  · ring
  · simp

/-- With no prescribed rows the restricted Leibniz sum is the determinant. -/
@[simp] theorem restrictedLeibnizSum_of_isEmpty [IsEmpty ι] (A : Matrix n n R) (f h : ι → n) :
    A.restrictedLeibnizSum f h = A.det := by
  simpa using (det_eq_prod_mul_restrictedLeibnizSum (A := A) (B := A) (h := h)
    (Function.injective_of_subsingleton f) 1 isEmptyElim fun _ _ => rfl).symm

/-- For one prescribed row `x` and column `y` the restricted Leibniz sum is the cofactor
`adjugate A y x`. -/
theorem restrictedLeibnizSum_of_unique [Unique ι] (A : Matrix n n R) (f h : ι → n) :
    A.restrictedLeibnizSum f h = A.adjugate (h default) (f default) := by
  have key := det_eq_prod_mul_restrictedLeibnizSum (A := A) (h := h)
    (B := A.updateRow (f default) (Pi.single (h default) 1))
    (Function.injective_of_subsingleton f) 1 (fun i => by simp [Unique.eq_default i])
    fun x hx => updateRow_ne fun hxf => hx ⟨default, hxf.symm⟩
  rw [adjugate_apply, key]
  simp

/-- **A restricted Leibniz sum is a signed complementary minor.** For distinct rows `f i` and any
permutation `σ`, `Λ_A(f; σ ∘ f)` is `sign σ` times the determinant of the matrix with entries
`A x (σ y)`, for `x` and `y` outside the family `f`. -/
theorem restrictedLeibnizSum_eq_sign_mul_det_submatrix (A : Matrix n n R) {f : ι → n}
    (hf : Function.Injective f) (σ : Perm n) :
    A.restrictedLeibnizSum f (σ ∘ f) = ((Perm.sign σ : ℤ) : R) *
      (A.submatrix (fun x : {x // x ∈ (Finset.univ.image f)ᶜ} => (x : n))
        fun y : {x // x ∈ (Finset.univ.image f)ᶜ} => σ y).det := by
  rw [restrictedLeibnizSum_of_injective A hf, ← det_transpose, det_apply', Finset.mul_sum]
  symm
  refine Finset.sum_nbij (fun ρ => σ * Perm.ofSubtype ρ) (fun ρ _ => ?_)
    (fun ρ _ ρ' _ hρ => Perm.ofSubtype_injective (mul_left_cancel hρ)) (fun π hπ => ?_)
    fun ρ _ => ?_
  · rw [Finset.mem_filter_univ]
    intro i
    rw [Perm.mul_apply, Perm.ofSubtype_apply_of_not_mem _ (by simp), Function.comp_apply]
  · replace hπ : ∀ i, π (f i) = σ (f i) := (Finset.mem_filter.1 hπ).2
    obtain ⟨ρ, hρ⟩ := (Perm.subtypeEquivSubtypePerm (· ∈ (Finset.univ.image f)ᶜ)).surjective
      ⟨σ⁻¹ * π, fun x hx => by
        obtain ⟨i, rfl⟩ : ∃ i, f i = x := by simpa using hx
        simp [hπ]⟩
    have hρ' : Perm.ofSubtype ρ = σ⁻¹ * π := congrArg Subtype.val hρ
    exact ⟨ρ, Finset.mem_coe.2 (Finset.mem_univ _), by simp only [hρ', mul_inv_cancel_left]⟩
  · rw [Perm.sign_mul, Perm.sign_ofSubtype, ← Finset.prod_coe_sort (Finset.univ.image f)ᶜ]
    simp [mul_assoc]

/-- **Jacobi's identity for restricted Leibniz sums.** For `det A` a unit, `Λ_A(f; h)` is `det A`
times the determinant of the minor of `A⁻¹` with rows `h i` and columns `f j`. For repeated rows or
columns both sides are `0`. -/
theorem restrictedLeibnizSum_eq_det_mul_det_submatrix_nonsing_inv [DecidableEq ι]
    (A : Matrix n n R) (hA : IsUnit A.det) (f h : ι → n) :
    A.restrictedLeibnizSum f h = A.det * (A⁻¹.submatrix h f).det := by
  by_cases hf : Function.Injective f
  · -- `A + U * V` is `A` with each row `f i` replaced by the standard basis row at `h i`.
    set U : Matrix n ι R := (1 : Matrix n n R).submatrix id f with hU
    set V : Matrix ι n R := (1 : Matrix n n R).submatrix h id - A.submatrix f id with hV
    have hVU : 1 + V * A⁻¹ * U = A⁻¹.submatrix h f := by
      have h₁ : (1 : Matrix n n R).submatrix h id * A⁻¹ = A⁻¹.submatrix h id :=
        one_submatrix_mul h (Equiv.refl n) A⁻¹
      have h₂ : A.submatrix f id * A⁻¹ = (1 : Matrix n n R).submatrix f id := by
        rw [← submatrix_id_id A⁻¹, ← submatrix_mul _ _ f id id Function.bijective_id,
          mul_nonsing_inv _ hA]
      have h₃ (B : Matrix ι n R) : B * U = B.submatrix id f :=
        mul_submatrix_one (Equiv.refl n) f B
      rw [hV, Matrix.sub_mul, h₁, h₂, h₃]
      ext i j
      simp [Matrix.one_apply, hf.eq_iff]
    have hrow (i : ι) : (A + U * V) (f i) = Pi.single (h i) 1 := by
      ext y
      simp [hU, hV, Matrix.mul_apply, Matrix.one_apply, hf.eq_iff, Pi.single_apply, eq_comm]
    have hrow' (x : n) (hx : x ∉ Set.range f) : (A + U * V) x = A x := by
      have hx' : ∀ i, x ≠ f i := fun i hi => hx ⟨i, hi.symm⟩
      ext y
      simp [hU, hV, Matrix.mul_apply, hx']
    rw [← hVU, ← det_add_mul U V hA, det_eq_prod_mul_restrictedLeibnizSum hf 1 hrow hrow']
    simp
  · obtain ⟨i, j, hij, hne⟩ : ∃ i j, f i = f j ∧ i ≠ j := by
      simpa [Function.Injective] using hf
    rw [restrictedLeibnizSum_of_not_injective_left A hf,
      det_zero_of_column_eq hne fun l => by simp [hij], mul_zero]

/-! ### Entries that are sums of contributions -/

open Classical in
/-- **The Leibniz expansion for entries that are sums of contributions.** Let the contribution
`c x k` of `k` at the row `x` sit in the column `col x k`, and let the entry of a matrix at `(x, y)`
be the sum of the contributions with `col x k = y`. Its determinant is the sum, over the choices
`g` for which `x ↦ col x (g x)` is a permutation, of the sign of this permutation times
`∏ x, c x (g x)`. -/
theorem det_of_sum_ite_eq_sum (col : n → κ → n) (c : n → κ → R) :
    (of fun x y => ∑ k, if y = col x k then c x k else 0).det =
      ∑ g : n → κ, if hg : Function.Bijective fun x => col x (g x) then
        ((Perm.sign (Equiv.ofBijective _ hg) : ℤ) : R) * ∏ x, c x (g x) else 0 := by
  rw [← det_transpose, det_apply']
  simp only [transpose_apply, of_apply, Finset.prod_univ_sum, Fintype.piFinset_univ,
    Fintype.prod_ite_zero, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  split_ifs with hg
  · rw [Finset.sum_eq_single (Equiv.ofBijective _ hg)]
    · simp
    · intro π _ hπ
      rw [ite_eq_right, mul_zero]
      exact fun hall => hπ (Equiv.ext hall)
    · simp
  · refine Finset.sum_eq_zero fun π _ => ?_
    rw [ite_eq_right, mul_zero]
    intro hall
    exact hg ((funext hall : ⇑π = fun x => col x (g x)) ▸ π.bijective)

open Classical in
/-- **The part of the Leibniz expansion with prescribed contributions.** In the setting of
`Matrix.det_of_sum_ite_eq_sum`, prescribe pairwise distinct contributions `k i` at the rows `f i`.
The terms of the choices `g` with `g (f i) = k i` for every `i` add up to the product of the
prescribed contributions times the restricted Leibniz sum at the rows `f i` and the columns
`col (f i) (k i)`. When two of the prescribed contributions share a row or a column, both sides
are `0`. -/
theorem prod_mul_restrictedLeibnizSum_of_sum_ite [DecidableEq κ] (col : n → κ → n)
    (c : n → κ → R) (f : ι → n) (k : ι → κ) (hfk : Function.Injective fun i => (f i, k i)) :
    (∏ i, c (f i) (k i)) *
        (of fun x y => ∑ k, if y = col x k then c x k else 0).restrictedLeibnizSum f
          (fun i => col (f i) (k i)) =
      ∑ g : n → κ with ∀ i, g (f i) = k i, if hg : Function.Bijective fun x => col x (g x) then
        ((Perm.sign (Equiv.ofBijective _ hg) : ℤ) : R) * ∏ x, c x (g x) else 0 := by
  by_cases hf : Function.Injective f
  · -- Keep at the rows `f i` only the contributions `k i`.
    let c' : n → κ → R := fun x j => if ∀ i, f i = x → j = k i then c x j else 0
    rw [← det_eq_prod_mul_restrictedLeibnizSum
      (B := of fun x y => ∑ j, if y = col x j then c' x j else 0) hf (fun i => c (f i) (k i)),
      det_of_sum_ite_eq_sum, Finset.sum_filter]
    · refine Finset.sum_congr rfl fun g _ => ?_
      have hiff : (∀ x i, f i = x → g x = k i) ↔ ∀ i, g (f i) = k i :=
        ⟨fun h i => h _ i rfl, fun h x i hx => hx ▸ h i⟩
      simp only [c', Fintype.prod_ite_zero, hiff]
      split_ifs <;> simp
    · intro i
      ext y
      rw [of_apply, Finset.sum_eq_single (k i)]
      · simp [c', hf.eq_iff, Pi.single_apply]
      · intro j _ hj
        simp [c', hf.eq_iff, hj]
      · simp
    · rintro x hx
      ext y
      have hx' : ∀ i, f i ≠ x := fun i hi => hx ⟨i, hi⟩
      simp [c', hx']
  · rw [restrictedLeibnizSum_of_not_injective_left _ hf, mul_zero]
    refine (Finset.sum_eq_zero fun g hg => (hf fun i j hij => hfk (Prod.ext hij ?_)).elim).symm
    dsimp only
    rw [← (Finset.mem_filter.1 hg).2 i, ← (Finset.mem_filter.1 hg).2 j, hij]

end Matrix
