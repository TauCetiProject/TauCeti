/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Finset.Inversions
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Basic
public import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.ResidueKernel
public import TauCeti.RepresentationTheory.HeckeOperator.Basic
import TauCeti.Combinatorics.Enumerative.WordsOfContent.MacMahon
import TauCeti.RingTheory.DiscreteValuationRing.Basic

/-!
# Upper triangular representatives of the minuscule double cosets of `GL_n`

Let `R` be a discrete valuation ring with uniformizer `ϖ`, finite residue field and fraction field
`K`, and let `K₀ = GL_n(R)`. For `j ≤ n` let `η_j = diag(ϖ, …, ϖ, 1, …, 1)`, with `j` entries `ϖ`
(`HeckeRing.GLn.minusculeDiag`). This file gives upper triangular representatives of the left cosets
of `K₀` in `K₀ η_j K₀`.

An *inversion* of a set `I` of indices is a pair `a < b` with `a ∈ I` and `b ∉ I`, that is, an
inversion (`Finset.inversions`) of the word `i ↦ decide (i ∈ I)`. For a function
`x` on the inversions of `I` let `u_I(x)` be the unipotent matrix with entries `x` at the inversions
of `I` and `0` at the other places off the diagonal, and let `ϖ^I` be the diagonal matrix with
entries `ϖ` at `I` and `1` elsewhere. The representatives are the matrices `u_I(x) ϖ^I`, for the
`j`-element sets `I`, with `x` running over a set of representatives modulo `ϖ`. So the set `I`
contributes `q ^ inv(I)` cosets, for a residue field of `q` elements, where `inv(I)` is the number
of inversions of `I`.

The matrices lie in different cosets: if `u_J(y) ϖ^J = u_I(x) ϖ^I k` with `k` integral, then
comparing entries gives `I = J` and `x ≡ y` modulo `ϖ`. They represent all cosets because there are
`∑_I q ^ inv(I)` of them, which is the Gaussian binomial `[n, j]_q`, the number of left cosets in
`K₀ η_j K₀` (`HeckeRing.GLn.degree_minusculeCoset`).

For `n = 2` and `j = 1` these are the representatives `!![π, α i; 0, 1]` and `diag(1, π)` of
`TauCeti.isCosetSystem_diagGL_upperTriangular`. The representatives in
`HeckeRing.GLn.isCosetSystem_minusculeDiag_transpose_reps` are indexed by the subspaces of the
residue space and are not explicit matrices.

## Main definitions

* `HeckeRing.GLn.inversionUnipotent I x`: the unipotent matrix `u_I(x)`.

## Main results

* `HeckeRing.GLn.inversionUnipotent_add`, `HeckeRing.GLn.inversionUnipotent_injective`: for fixed
  `I`, the map `u_I` is an injective homomorphism from the additive group of functions on the
  inversions of `I`.
* `HeckeRing.GLn.isCosetSystem_minusculeDiag_upperTriangular`: the matrices `u_I(x) ϖ^I` represent
  the left cosets in `K₀ η_j K₀`.
* `HeckeRing.GLn.doubleCosetOperator_minusculeDiag_apply_eq_sum_upperTriangular`: the operator
  `[K₀ η_j K₀]` on `K₀`-invariant vectors as a sum over these matrices.

## References

* G. Shimura, *Introduction to the arithmetic theory of automorphic functions*, Princeton
  University Press (1971), §3.2.
-/

public section

open DoubleCoset Finset IsLocalRing Matrix TauCeti UpperUnitriangularGroup

namespace HeckeRing.GLn

/-! ### Unipotent matrices supported on the inversions of a set of indices -/

section Inversions

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

section Ring

variable {A : Type*} [Ring A]

/-- The unipotent matrix `u_I(x)` in `GL ι A` with entries `x` at the inversions of `I`, the pairs
`a < b` with `a ∈ I` and `b ∉ I`. For `I = {0, …, j - 1}` in `Fin n` these are the positions of the
upper right block of size `j × (n - j)`. -/
noncomputable def inversionUnipotent (I : Finset ι)
    (x : (univ.inversions fun i ↦ decide (i ∈ I)) → A) : GL ι A :=
  (isUpperUnitriangular_unitDiagonalMatrixOfEntries
    (· ∈ univ.inversions fun i ↦ decide (i ∈ I)) (fun _ h ↦ (mem_inversions.1 h).2.2.1) x).toGL

/-- The matrix of `u_I(x)`. -/
@[simp]
theorem coe_inversionUnipotent (I : Finset ι)
    (x : (univ.inversions fun i ↦ decide (i ∈ I)) → A) :
    (inversionUnipotent I x : Matrix ι ι A) =
      unitDiagonalMatrixOfEntries (· ∈ univ.inversions fun i ↦ decide (i ∈ I)) x := by
  rw [inversionUnipotent, IsUpperUnitriangular.coe_toGL]

/-- The matrix `u_I(x)` is upper unitriangular. -/
theorem inversionUnipotent_mem_upperUnitriangularGroup (I : Finset ι)
    (x : (univ.inversions fun i ↦ decide (i ∈ I)) → A) :
    inversionUnipotent I x ∈ upperUnitriangularGroup ι A := by
  rw [inversionUnipotent]
  exact toGL_mem_upperUnitriangularGroup _

/-- `u_I(0) = 1`. -/
@[simp]
theorem inversionUnipotent_zero (I : Finset ι) :
    inversionUnipotent I (0 : (univ.inversions fun i ↦ decide (i ∈ I)) → A) = 1 := by
  ext a b
  simp [unitDiagonalMatrixOfEntries_apply, Matrix.one_apply]

/-- `u_I(x + y) = u_I(x) u_I(y)`. -/
theorem inversionUnipotent_add (I : Finset ι)
    (x y : (univ.inversions fun i ↦ decide (i ∈ I)) → A) :
    inversionUnipotent I (x + y) = inversionUnipotent I x * inversionUnipotent I y := by
  -- `u_I(x) - 1` is supported on the block with rows in `I` and columns outside `I`
  have hblock (z : (univ.inversions fun i ↦ decide (i ∈ I)) → A) :
      ((inversionUnipotent I z : Matrix ι ι A) - 1).StrictBlockTriangular
        fun i ↦ decide (i ∉ I) := fun a b hab ↦ by
    rcases eq_or_ne a b with rfl | hne
    · simp
    · have h : (a, b) ∉ univ.inversions fun i ↦ decide (i ∈ I) := fun h ↦
        hab.not_gt (by simpa [Bool.lt_iff, and_comm] using (mem_inversions.1 h).2.2.2)
      simp [hne, h]
  have hzero := (hblock x).mul_eq_zero (hblock y)
  have hadd : (inversionUnipotent I (x + y) : Matrix ι ι A) =
      inversionUnipotent I x + inversionUnipotent I y - 1 := by
    ext a b
    simp only [coe_inversionUnipotent, unitDiagonalMatrixOfEntries_apply, Matrix.sub_apply,
      Matrix.add_apply, Matrix.one_apply, Pi.add_apply]
    split_ifs <;> simp
  refine Units.ext ?_
  rw [Units.val_mul, hadd, ← sub_eq_zero, ← neg_eq_zero, ← hzero]
  noncomm_ring

/-- `u_I(-x) = u_I(x)⁻¹`. -/
theorem inversionUnipotent_neg (I : Finset ι)
    (x : (univ.inversions fun i ↦ decide (i ∈ I)) → A) :
    inversionUnipotent I (-x) = (inversionUnipotent I x)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← inversionUnipotent_add, neg_add_cancel, inversionUnipotent_zero]

/-- The matrix `u_I(x)` determines `x`. -/
theorem inversionUnipotent_injective (I : Finset ι) :
    Function.Injective (inversionUnipotent (A := A) I) := fun x y h ↦ by
  ext ⟨⟨a, b⟩, hab⟩
  have hne : a ≠ b := (mem_inversions.1 hab).2.2.1.ne
  simpa only [coe_inversionUnipotent, unitDiagonalMatrixOfEntries_apply_of_mem _ _ hne hab] using
    congrArg (fun g : GL ι A ↦ (g : Matrix ι ι A) a b) h

end Ring

section CommRing

variable {A : Type*} [CommRing A]

/-- A ring homomorphism `f` carries `u_I(x)` to `u_I(f ∘ x)`. -/
@[simp]
theorem map_inversionUnipotent {B : Type*} [CommRing B] (f : A →+* B) (I : Finset ι)
    (x : (univ.inversions fun i ↦ decide (i ∈ I)) → A) :
    GeneralLinearGroup.map f (inversionUnipotent I x) = inversionUnipotent I (f ∘ x) := by
  ext a b
  simp only [GeneralLinearGroup.map_apply, coe_inversionUnipotent,
    unitDiagonalMatrixOfEntries_apply, Function.comp_apply]
  split_ifs <;> simp

/-- Let `D_I` be the diagonal matrix with entries `ϖ` at `I` and `1` elsewhere. If
`u_J(y) D_J = u_I(x) D_I k`, then the rows of `k` outside `I` are those of `u_J(y) D_J`, and this
expresses the rows in `I` of `u_J(y) D_J` through `k`. -/
private theorem apply_eq_of_mul_diagonal_eq {ϖ : A} {I J : Finset ι}
    {x : (univ.inversions fun i ↦ decide (i ∈ I)) → A}
    {y : (univ.inversions fun i ↦ decide (i ∈ J)) → A} {k : Matrix ι ι A}
    (h : (inversionUnipotent J y : Matrix ι ι A) * diagonal (fun a ↦ if a ∈ J then ϖ else 1) =
      inversionUnipotent I x * diagonal (fun a ↦ if a ∈ I then ϖ else 1) * k)
    {a : ι} (ha : a ∈ I) (b : ι) :
    inversionUnipotent J y a b * (if b ∈ J then ϖ else 1) = ϖ * k a b +
      ∑ c ∈ univ.erase a, inversionUnipotent I x a c *
        (inversionUnipotent J y c b * if b ∈ J then ϖ else 1) := by
  have hentry (a : ι) : inversionUnipotent J y a b * (if b ∈ J then ϖ else 1) =
      ∑ c, inversionUnipotent I x a c * (if c ∈ I then ϖ else 1) * k c b := by
    have hab := congrFun (congrFun h a) b
    rw [mul_diagonal, Matrix.mul_apply] at hab
    simpa only [mul_diagonal] using hab
  have hrow {c : ι} (hc : c ∉ I) :
      inversionUnipotent J y c b * (if b ∈ J then ϖ else 1) = k c b := by
    rw [hentry c, sum_eq_single c (fun d _ hd ↦ ?_) (by simp)]
    · simp [hc]
    · simp [unitDiagonalMatrixOfEntries_apply_of_notMem, Bool.lt_iff, hd.symm, hc]
  rw [hentry a, ← add_sum_erase _ _ (mem_univ a)]
  congr 1
  · simp [ha]
  · refine sum_congr rfl fun c hc ↦ ?_
    by_cases hcI : c ∈ I
    · simp [unitDiagonalMatrixOfEntries_apply_of_notMem, Bool.lt_iff, (ne_of_mem_erase hc).symm,
        hcI]
    · rw [hrow hcI, ite_eq_right hcI, mul_one]

/-- If `u_J(y) D_J = u_I(x) D_I k` with `ϖ` not a unit, then `I ⊆ J`. -/
private theorem subset_of_mul_diagonal_eq {ϖ : A} (hϖ : ¬ IsUnit ϖ) {I J : Finset ι}
    {x : (univ.inversions fun i ↦ decide (i ∈ I)) → A}
    {y : (univ.inversions fun i ↦ decide (i ∈ J)) → A} {k : Matrix ι ι A}
    (h : (inversionUnipotent J y : Matrix ι ι A) * diagonal (fun a ↦ if a ∈ J then ϖ else 1) =
      inversionUnipotent I x * diagonal (fun a ↦ if a ∈ I then ϖ else 1) * k) : I ⊆ J := by
  intro a ha
  by_contra haJ
  -- the entry at `(a, a)` reads `1 = ϖ * k a a`
  refine hϖ (IsUnit.of_mul_eq_one (k a a) ?_)
  have hsum := apply_eq_of_mul_diagonal_eq h ha a
  rw [sum_eq_zero fun c hc ↦ ?_] at hsum
  · simpa [haJ] using hsum.symm
  · have hca := ne_of_mem_erase hc
    rcases lt_or_gt_of_ne hca with hlt | hlt
    · simp [unitDiagonalMatrixOfEntries_apply_of_notMem, Bool.lt_iff, hca.symm, hlt.not_gt]
    · simp [unitDiagonalMatrixOfEntries_apply_of_notMem, Bool.lt_iff, hca, hlt.not_gt]

/-- If `u_I(y) D_I = u_I(x) D_I k`, then `x` and `y` are congruent modulo `ϖ`. -/
private theorem dvd_sub_of_mul_diagonal_eq {ϖ : A} {I : Finset ι}
    {x y : (univ.inversions fun i ↦ decide (i ∈ I)) → A} {k : Matrix ι ι A}
    (h : (inversionUnipotent I y : Matrix ι ι A) * diagonal (fun a ↦ if a ∈ I then ϖ else 1) =
      inversionUnipotent I x * diagonal (fun a ↦ if a ∈ I then ϖ else 1) * k)
    (p : univ.inversions fun i ↦ decide (i ∈ I)) : ϖ ∣ y p - x p := by
  obtain ⟨⟨a, b⟩, hp⟩ := p
  obtain ⟨hab, ha, hb⟩ : a < b ∧ a ∈ I ∧ b ∉ I := by simpa [Bool.lt_iff, and_comm] using hp
  -- the entry at `(a, b)` reads `y (a, b) = ϖ * k a b + x (a, b)`
  have hsum := apply_eq_of_mul_diagonal_eq h ha b
  rw [sum_eq_single b (fun c hc hcb ↦ ?_) (by simp [hab.ne'])] at hsum
  · refine ⟨k a b, ?_⟩
    have hx : inversionUnipotent I x a b = x ⟨(a, b), hp⟩ := by simp [hab.ne, hp]
    have hy : inversionUnipotent I y a b = y ⟨(a, b), hp⟩ := by simp [hab.ne, hp]
    have h1 : inversionUnipotent I y b b = 1 := by simp
    rw [hx, hy, h1, ite_eq_right hb, mul_one, mul_one, mul_one] at hsum
    rw [hsum, add_sub_cancel_right]
  · by_cases hcI : c ∈ I
    · simp [unitDiagonalMatrixOfEntries_apply_of_notMem, Bool.lt_iff, (ne_of_mem_erase hc).symm,
        hcI]
    · simp [unitDiagonalMatrixOfEntries_apply_of_notMem, Bool.lt_iff, hcb, hcI]

end CommRing

end Inversions

/-! ### The coset system -/

section Cosets

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] {ϖ : R} {π : Kˣ} {n : ℕ}

/-- For `x` integral and `#I = j ≤ n`, the matrix `u_I(x) ϖ^I` lies in `GL_n(R) η_j GL_n(R)`. -/
theorem inversionUnipotent_mul_diagonal_mem_doubleCoset (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) (I : Finset (Fin n))
    (x : (univ.inversions fun i ↦ decide (i ∈ I)) → R) :
    inversionUnipotent I (algebraMap R K ∘ x) *
        GeneralLinearGroup.diagonal (fun a ↦ if a ∈ I then π else 1) ∈
      doubleCoset (minusculeDiag π n #I) (integralGL R K (Fin n)) (integralGL R K (Fin n)) := by
  have hdiag : diagonal (fun a ↦ if a ∈ I then ϖ else 1) *
      diagonal (fun a ↦ if a ∈ I then 1 else ϖ) = ϖ • (1 : Matrix (Fin n) (Fin n) R) := by
    rw [diagonal_mul_diagonal, smul_one_eq_diagonal]
    congr 1 with a
    split_ifs <;> simp
  rw [mem_doubleCoset_minusculeDiag_iff hϖ hπ (card_finset_fin_le I)]
  refine ⟨inversionUnipotent I x * diagonal fun a ↦ if a ∈ I then ϖ else 1,
    (diagonal fun a ↦ if a ∈ I then 1 else ϖ) * (inversionUnipotent I x)⁻¹.val, ?_, ?_, ?_⟩
  · rw [Matrix.map_mul, diagonal_map (map_zero _), ← map_inversionUnipotent, Units.val_mul,
      GeneralLinearGroup.coe_diagonal_apply, GeneralLinearGroup.val_map_apply]
    congr 2 with a
    split_ifs <;> simp [hπ]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (diagonal _), hdiag, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  · have hu : (inversionUnipotent I x : Matrix (Fin n) (Fin n) R).det = 1 :=
      (mem_iff.1 (inversionUnipotent_mem_upperUnitriangularGroup I x)).det_eq_one
    rw [det_mul, hu, det_diagonal, prod_ite_mem, univ_inter, prod_const, one_mul]

/-- If `(u_I(x) ϖ^I)⁻¹ u_J(y) ϖ^J` is integral, for integral `x` and `y`, then the relation
`u_J(y) ϖ^J = u_I(x) ϖ^I k` holds already over `R`. -/
private theorem exists_mul_diagonal_eq_of_mem_integralGL (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) {I J : Finset (Fin n)}
    {x : (univ.inversions fun i ↦ decide (i ∈ I)) → R}
    {y : (univ.inversions fun i ↦ decide (i ∈ J)) → R}
    (h : (inversionUnipotent I (algebraMap R K ∘ x) *
        GeneralLinearGroup.diagonal fun a ↦ if a ∈ I then π else 1)⁻¹ *
      (inversionUnipotent J (algebraMap R K ∘ y) *
        GeneralLinearGroup.diagonal fun a ↦ if a ∈ J then π else 1) ∈ integralGL R K (Fin n)) :
    ∃ k : Matrix (Fin n) (Fin n) R,
      (inversionUnipotent J y : Matrix (Fin n) (Fin n) R) *
          diagonal (fun a ↦ if a ∈ J then ϖ else 1) =
        inversionUnipotent I x * diagonal (fun a ↦ if a ∈ I then ϖ else 1) * k := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k, Matrix.map_injective
    (IsDiscreteValuationRing.injective_algebraMap_of_irreducible hϖ hπ) ?_⟩
  have hD (S : Finset (Fin n)) : (diagonal fun a ↦ if a ∈ S then ϖ else 1).map (algebraMap R K) =
      ((GeneralLinearGroup.diagonal fun a ↦ if a ∈ S then π else 1 : GL (Fin n) K) :
        Matrix (Fin n) (Fin n) K) := by
    rw [diagonal_map (map_zero _), GeneralLinearGroup.coe_diagonal_apply]
    congr 1 with a
    split_ifs <;> simp [hπ]
  simpa only [Matrix.map_mul, hD, ← GeneralLinearGroup.val_map_apply, map_inversionUnipotent,
    Units.val_mul] using congrArg Units.val (eq_mul_of_inv_mul_eq hk.symm)

/-- **The left cosets `u_I(x) ϖ^I GL_n(R)` are distinct**: for `I` of a given size, such a coset
determines `I` and the residues of the integral entries `x`. -/
private theorem injective_mk_inversionUnipotent_mul_diagonal (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) (j : ℕ) {κ : Type*} {α : κ → R}
    (hα : Function.Injective (residue R ∘ α)) :
    Function.Injective fun p : (I : {I : Finset (Fin n) // #I = j}) ×
        ((univ.inversions fun i ↦ decide (i ∈ I.val)) → κ) ↦
      ((inversionUnipotent p.1.val (algebraMap R K ∘ α ∘ p.2) *
        GeneralLinearGroup.diagonal fun a ↦ if a ∈ p.1.val then π else 1 : GL (Fin n) K) :
          GL (Fin n) K ⧸ integralGL R K (Fin n)) := by
  rintro ⟨⟨I, hI⟩, c⟩ ⟨⟨J, hJ⟩, d⟩ h
  obtain ⟨k, hk⟩ := exists_mul_diagonal_eq_of_mem_integralGL hϖ hπ (QuotientGroup.eq.1 h)
  obtain rfl : I = J :=
    eq_of_subset_of_card_le (subset_of_mul_diagonal_eq hϖ.not_isUnit hk) (hJ.trans hI.symm).le
  congr 1
  refine funext fun p ↦ hα (Eq.symm ?_)
  rw [Function.comp_apply, Function.comp_apply, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff,
    hϖ.maximalIdeal_eq, Ideal.mem_span_singleton]
  exact dvd_sub_of_mul_diagonal_eq hk p

/-- The pairs `(I, x)` of a `j`-element subset `I` of `Fin n` and a function `x` from the inversions
of `I` to a finite type `κ` with `q` elements are counted by the Gaussian binomial `[n, j]_q`. These
pairs index the matrices `u_I(x) ϖ^I`. -/
theorem natCard_sigma_inversions_fun (n j : ℕ) (κ : Type*) [Finite κ] :
    Nat.card ((I : {I : Finset (Fin n) // #I = j}) ×
        ((univ.inversions fun i ↦ decide (i ∈ I.val)) → κ)) =
      gaussianBinomial (Nat.card κ) n j := by
  simp only [Nat.card_sigma, Nat.card_fun, Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [← sum_powersetCard_pow_card_inversions]
  exact (sum_subtype (univ.powersetCard j) (by simp [mem_powersetCard]) fun I ↦
    Nat.card κ ^ #(univ.inversions fun i ↦ decide (i ∈ I))).symm

/-- **Upper triangular representatives of `K₀ η_j K₀`.** Let `K₀ = GL_n(R)` and `j ≤ n`, and let
`α : κ → R` be a system of representatives of the finite residue field. The matrices
`u_I(α ∘ c) ϖ^I`, for the `j`-element subsets `I` of `Fin n` and all functions `c` from the
inversions of `I` to `κ`, name each left coset of `K₀` in `K₀ η_j K₀` exactly once. -/
theorem isCosetSystem_minusculeDiag_upperTriangular [Finite (ResidueField R)]
    (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π) {j : ℕ} (hj : j ≤ n) {κ : Type*} {α : κ → R}
    (hα : Function.Bijective (residue R ∘ α)) :
    Subgroup.IsCosetSystem (integralGL R K (Fin n)) (integralGL R K (Fin n)) (minusculeDiag π n j)
      fun p : (I : {I : Finset (Fin n) // #I = j}) ×
          ((univ.inversions fun i ↦ decide (i ∈ I.val)) → κ) ↦
        inversionUnipotent p.1.val (algebraMap R K ∘ α ∘ p.2) *
          GeneralLinearGroup.diagonal fun a ↦ if a ∈ p.1.val then π else 1 := by
  have hinj := injective_mk_inversionUnipotent_mul_diagonal (n := n) hϖ hπ j hα.injective
  refine Subgroup.isCosetSystem_iff_injective_and_range_eq.2 ⟨hinj, ?_⟩
  -- the classes of the representatives lie in the set of cosets in `K₀ η_j K₀`, and both sets have
  -- `[n, j]_q` elements
  have := Finite.of_injective _ hα.injective
  have := (Equiv.ofBijective _ hα).nonempty
  have hcard := natCard_sigma_inversions_fun n j κ
  rw [Nat.card_congr (Equiv.ofBijective _ hα)] at hcard
  have himage : Nat.card (QuotientGroup.mk '' doubleCoset (minusculeDiag π n j)
      (integralGL R K (Fin n)) (integralGL R K (Fin n)) :
        Set (GL (Fin n) K ⧸ integralGL R K (Fin n))) =
      gaussianBinomial (Nat.card (ResidueField R)) n j := by
    rw [← (Subgroup.isCosetSystem_out_mul _ _ _).natCard_eq,
      (Subgroup.isCosetSystem_out_mul _ _ _).natCard_eq_relIndex,
      ← degree_minusculeCoset hϖ hπ hj, minusculeCoset_def, HeckeCoset.degree_mk]
  obtain ⟨I, -, hI⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := j) (by simpa)
  have : Nonempty ((I : {I : Finset (Fin n) // #I = j}) ×
      ((univ.inversions fun i ↦ decide (i ∈ I.val)) → κ)) :=
    ⟨⟨I, hI⟩, Classical.arbitrary _⟩
  refine Set.eq_of_subset_of_ncard_le ?_ (le_of_eq ?_)
    (Nat.finite_of_card_ne_zero (by rw [himage, ← hcard]; exact Nat.card_pos.ne'))
  · rintro _ ⟨⟨⟨I, rfl⟩, c⟩, rfl⟩
    exact ⟨_, inversionUnipotent_mul_diagonal_mem_doubleCoset hϖ hπ I (α ∘ c), rfl⟩
  · rw [← Nat.card_coe_set_eq, himage, ← hcard, ← Nat.card_coe_set_eq,
      Nat.card_range_of_injective hinj]

/-- **`[K₀ η_j K₀]` as a sum over upper triangular matrices.** Let `K₀ = GL_n(R)` and `j ≤ n`, and
let `α : κ → R` be a system of representatives of the residue field. On a `K₀`-invariant vector `v`
of a representation `ρ` of `GL_n(K)`, the double coset operator of `K₀ η_j K₀` is
`v ↦ ∑_I ∑_c ρ(u_I(α ∘ c) ϖ^I) v`, over the `j`-element subsets `I` of `Fin n` and the functions `c`
from the inversions of `I` to `κ`. -/
theorem doubleCosetOperator_minusculeDiag_apply_eq_sum_upperTriangular {S V : Type*}
    [CommSemiring S] [AddCommMonoid V] [Module S V] (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) {j : ℕ} (hj : j ≤ n) {κ : Type*} [Fintype κ] {α : κ → R}
    (hα : Function.Bijective (residue R ∘ α)) (ρ : Representation S (GL (Fin n) K) V) {v : V}
    (hv : v ∈ Representation.weightSpace (ρ.comp (integralGL R K (Fin n)).subtype) 1) :
    ρ.doubleCosetOperator (integralGL R K (Fin n)) (minusculeDiag π n j) v =
      ∑ I ∈ (univ : Finset (Fin n)).powersetCard j,
        ∑ c : (univ.inversions fun i ↦ decide (i ∈ I)) → κ,
        ρ (inversionUnipotent I (algebraMap R K ∘ α ∘ c) *
          GeneralLinearGroup.diagonal fun a ↦ if a ∈ I then π else 1) v := by
  have : Finite (ResidueField R) := Finite.of_surjective _ hα.surjective
  rw [Representation.doubleCosetOperator_apply_eq_finsum_of_isCosetSystem
    (isCosetSystem_minusculeDiag_upperTriangular hϖ hπ hj hα) hv, finsum_eq_sum_of_fintype,
    Fintype.sum_sigma]
  exact (sum_subtype (univ.powersetCard j) (by simp [mem_powersetCard]) fun I ↦
    ∑ c : (univ.inversions fun i ↦ decide (i ∈ I)) → κ,
      ρ (inversionUnipotent I (algebraMap R K ∘ α ∘ c) *
      GeneralLinearGroup.diagonal fun a ↦ if a ∈ I then π else 1) v).symm

end Cosets

end HeckeRing.GLn
