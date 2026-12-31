/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.Matrix.Swap
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
import TauCeti.Algebra.BigOperators.Ring.Finset
import TauCeti.GroupTheory.Perm.SwapFactors

/-!
# Permutation matrices: multiplication, commutant, basis action, nonnegative sums, and an indicator

Multiplying a matrix on the left by `Matrix.permMatrixHom σ` permutes its rows by `σ.symm`, and
multiplying on the right permutes its columns by `σ`. In the standard basis
`Finsupp.basisSingleOne`, `Matrix.permMatrixHom σ` is the matrix of the permutation endomorphism
`Finsupp.lmapDomain R R σ`. Over a nontrivial coefficient ring, the permutation matrix determines
the permutation. For `n` indices it is a product of at most `n - 1` transposition matrices
(`Equiv.Perm.exists_list_swap_prod_eq_permMatrix`).

A square matrix commutes with the permutation matrix of `σ` exactly when relabelling its rows and
columns by `σ` fixes it, that is, when it intertwines the reindexing `x ↦ x ∘ σ` of vectors. Since
the permutations of the indices move any diagonal position to any other and any off-diagonal
position to any other, the matrices commuting with every permutation matrix are those with one
entry on the diagonal and one off it; over a ring, the combinations `a • 1 + b • J` of the identity
and the all-ones matrix `J`. This is the linear part of the description of permutation-equivariant
layers `x ↦ f ∘ (M *ᵥ x)` in the Deep Sets architecture: when the coordinatewise map `f` is
injective, such a layer is equivariant exactly when `M` commutes with every permutation matrix.

Each permutation's weight bounds the entries on its diagonal in a nonnegative weighted
sum of permutation matrices. This lets support arguments recover a whole permutation
diagonal from a positive weight. A positively weighted combination of permutations, each
lying in the support of a matrix `K` and together covering it, has the zero pattern of `K`.

The permutation-matrix indicator `Matrix.permIndicator` is a polynomial in the entries of a
square matrix that, at a `0`/`1` matrix, is `1` at the permutation matrices and `0` elsewhere,
one row or column at a time by `Finset.sum_ite_mul_prod_erase_one_sub_ite`. Multiplying
by it turns a sum over the `0`/`1` matrices into a sum over the permutations, as in the witnesses
of Valiant's class `VNP` that sum over permutations.

## Main results

* `Equiv.Perm.permMatrix_nonneg`: every entry of a permutation matrix is nonnegative.
* `Equiv.Perm.permMatrix_injective`, `Equiv.Perm.permMatrix_inj`: over a nontrivial coefficient
  ring, a permutation is determined by its permutation matrix.
* `Matrix.eq_smul_permMatrix_of_apply_eq_zero`: a matrix with row sums `r` that vanishes off the
  diagonal of `σ` is `r` times the permutation matrix of `σ`.
* `Matrix.permMatrixHom_mul`, `Matrix.permMatrixHom_mul_apply`: multiplying on the left by
  `permMatrixHom σ` permutes rows by `σ.symm`.
* `Matrix.mul_permMatrixHom`, `Matrix.mul_permMatrixHom_apply`: multiplying on the right by
  `permMatrixHom σ` permutes columns by `σ`.
* `Matrix.permMatrixHom_mulVec_single`: `permMatrixHom σ` maps `Pi.single z r` to
  `Pi.single (σ z) r`.
* `Matrix.inv_card_smul_sum_permMatrixHom_mulVec_single_apply`,
  `Matrix.inv_card_smul_sum_permMatrixHom_mulVec_single_apply_self_pos`,
  `Matrix.inv_card_smul_sum_permMatrixHom_mulVec_single_ne_zero`: entry counting formula, diagonal
  positivity, and nonvanishing for averages of permutation operators applied to a standard basis
  vector.
* `Matrix.diagonal_mul_permMatrix`: moving a diagonal matrix past a permutation matrix relabels
  its diagonal entries.
* `Matrix.isConj_diagonal_comp_perm`: over a semiring, permuting the entries of a diagonal matrix
  gives a conjugate matrix.
* `Matrix.permMatrix_prodComm_mulVec_single_sub_single`: the flip `(i, j) ↦ (j, i)` of the index
  pairs negates `e_(i,j) - e_(j,i)`, an eigenvector with eigenvalue `-1` for `i ≠ j`.
* `LinearMap.toMatrix_basisSingleOne_lmapDomain`: in `Finsupp.basisSingleOne`, the matrix of
  `Finsupp.lmapDomain R R σ` is `Matrix.permMatrixHom σ`.
* `Matrix.commute_permMatrix_iff`: a matrix commutes with the permutation matrix of `σ` exactly
  when simultaneous relabelling of its rows and columns by `σ` fixes it.
* `Matrix.forall_mulVec_comp_eq_iff_commute_permMatrix`: equivalently, it intertwines the
  reindexing of vectors by `σ`; `Matrix.forall_comp_mulVec_comp_eq_iff_commute_permMatrix` is the
  same for a layer followed by an injective coordinatewise map.
* `Matrix.forall_commute_permMatrix_iff`: the matrices commuting with every permutation matrix are
  those with one entry on the diagonal and one off it, and
  `Matrix.forall_commute_permMatrix_iff_exists_smul_one_add_smul` writes them, over a ring, as
  `a • 1 + b • J`.
* `Matrix.weight_le_sum_permMatrix`: a nonnegative weighted sum of permutation matrices has entries
  on each included diagonal at least as large as that permutation's weight.
* `Matrix.sum_smul_permMatrix_apply_eq_zero_iff`: a positively weighted sum of permutations
  covering the support of `K` has the zero pattern of `K`.
* `Matrix.permIndicator`: the permutation-matrix indicator of a square matrix;
  `Matrix.permIndicator_of_ite_mem` evaluates it at the indicator matrix of a set of positions.
* `Matrix.permIndicator_permMatrix`: the indicator is `1` at a permutation matrix.
* `Matrix.sum_permIndicator_mul`: weighting a sum over the `0`/`1` matrices by the indicator keeps
  only the permutation matrices.

## References

* M. Zaheer, S. Kottur, S. Ravanbakhsh, B. Póczos, R. Salakhutdinov, A. Smola, *Deep sets*,
  NIPS 2017, [arXiv:1703.06114v3](https://arxiv.org/abs/1703.06114v3), Lemma 3: the layer
  `x ↦ f ∘ (M *ᵥ x)` is permutation-equivariant if and only if `M = a • 1 + b • J`. The forward
  direction needs `f` injective, which `Matrix.forall_comp_mulVec_comp_eq_iff_commute_permMatrix`
  assumes: for a constant `f` every layer is equivariant.
-/

public section

namespace Equiv.Perm

/-- Every entry of a permutation matrix is nonnegative. -/
theorem permMatrix_nonneg {n R : Type*} [DecidableEq n]
    [Zero R] [One R] [Preorder R] [ZeroLEOneClass R] (σ : Equiv.Perm n) (i j : n) :
    0 ≤ σ.permMatrix R i j := by
  simp only [PEquiv.toMatrix_toPEquiv_apply]
  exact (Pi.single_nonneg (α := fun _ : n ↦ R)).2 zero_le_one _

/-- Over a nontrivial coefficient ring, a permutation is determined by its permutation
matrix. -/
theorem permMatrix_injective {n R : Type*} [DecidableEq n] [MulZeroOneClass R] [Nontrivial R] :
    Function.Injective fun σ : Equiv.Perm n ↦ σ.permMatrix R := fun σ τ h ↦
  Equiv.ext fun x ↦ Option.some_injective _ <| by
    simpa only [Equiv.toPEquiv_apply] using PEquiv.ext_iff.mp (PEquiv.toMatrix_injective h) x

/-- Over a nontrivial coefficient ring, two permutations have the same permutation matrix
exactly when they are equal. -/
@[simp]
theorem permMatrix_inj {n R : Type*} [DecidableEq n] [MulZeroOneClass R] [Nontrivial R]
    {σ τ : Equiv.Perm n} : σ.permMatrix R = τ.permMatrix R ↔ σ = τ :=
  permMatrix_injective.eq_iff

/-- A square matrix whose row sums are all equal to `r` and whose entries off the diagonal of the
permutation `σ` are zero is `r` times the permutation matrix of `σ`. -/
theorem _root_.Matrix.eq_smul_permMatrix_of_apply_eq_zero {n R : Type*} [Fintype n] [DecidableEq n]
    [NonAssocSemiring R] {A : Matrix n n R} {r : R} {σ : Equiv.Perm n} (hA : ∀ i, ∑ j, A i j = r)
    (h : ∀ i j, σ i ≠ j → A i j = 0) : A = r • σ.permMatrix R := by
  refine Matrix.ext fun i j => ?_
  have hr : A i (σ i) = r := by
    rw [← hA i, Fintype.sum_eq_single (σ i) fun j hj => h i j hj.symm]
  obtain rfl | hj := eq_or_ne (σ i) j
  · simp [hr]
  · simp [h i j hj, hj]

/-- The matrix of a permutation of a finite type with `n` elements is a product of at most `n - 1`
transposition matrices. -/
theorem exists_list_swap_prod_eq_permMatrix {n R : Type*} [Fintype n] [DecidableEq n] [Semiring R]
    (σ : Equiv.Perm n) :
    ∃ L : List (Matrix n n R), L.length ≤ Fintype.card n - 1 ∧
      (∀ A ∈ L, ∃ i j, i ≠ j ∧ A = Matrix.swap R i j) ∧ L.prod = σ.permMatrix R := by
  obtain ⟨l, hl, rfl, hlen⟩ := σ.exists_isSwap_list_prod_eq_and_orbitCount_add_length_eq_card
  -- `permMatrix` reverses products.
  refine ⟨(l.map (·.permMatrix R)).reverse, ?_, ?_, ?_⟩
  · rw [Nat.card_eq_fintype_card] at hlen
    rw [List.length_reverse, List.length_map]
    rcases isEmpty_or_nonempty n with _ | _
    · have := Fintype.card_eq_zero (α := n)
      omega
    · have := l.prod.orbitCount_pos
      omega
  · simp only [List.mem_reverse, List.mem_map, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]
    intro g hg
    obtain ⟨i, j, hij, rfl⟩ := hl g hg
    exact ⟨i, j, hij, rfl⟩
  · clear hl hlen
    induction l with
    | nil => simp
    | cons g l ih => simp [ih, Matrix.permMatrix_mul]

end Equiv.Perm

namespace Matrix

/-- Multiplying a matrix on the left by `permMatrixHom σ` permutes its rows by `σ.symm`. -/
theorem permMatrixHom_mul {m k R : Type*} [Fintype m] [DecidableEq m] [NonAssocSemiring R]
    (σ : Equiv.Perm m) (M : Matrix m k R) :
    permMatrixHom (R := R) σ * M = M.submatrix σ.symm id := by
  rw [permMatrixHom_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul, Equiv.Perm.inv_def]

/-- Entrywise form of `Matrix.permMatrixHom_mul`:
`(permMatrixHom σ * M) i j = M (σ.symm i) j`. -/
theorem permMatrixHom_mul_apply {m k R : Type*} [Fintype m] [DecidableEq m] [NonAssocSemiring R]
    (σ : Equiv.Perm m) (M : Matrix m k R) (i : m) (j : k) :
    (permMatrixHom (R := R) σ * M) i j = M (σ.symm i) j := by
  rw [permMatrixHom_mul, submatrix_apply, id]

/-- Multiplying a matrix on the right by `permMatrixHom σ` permutes its columns by `σ`. -/
theorem mul_permMatrixHom {l m R : Type*} [Fintype m] [DecidableEq m] [NonAssocSemiring R]
    (M : Matrix l m R) (σ : Equiv.Perm m) :
    M * permMatrixHom (R := R) σ = M.submatrix id σ := by
  rw [permMatrixHom_apply, Equiv.Perm.permMatrix, PEquiv.mul_toMatrix_toPEquiv, Equiv.Perm.inv_def,
    Equiv.symm_symm]

/-- Entrywise form of `Matrix.mul_permMatrixHom`: `(M * permMatrixHom σ) i j = M i (σ j)`. -/
theorem mul_permMatrixHom_apply {l m R : Type*} [Fintype m] [DecidableEq m] [NonAssocSemiring R]
    (M : Matrix l m R) (σ : Equiv.Perm m) (i : l) (j : m) :
    (M * permMatrixHom (R := R) σ) i j = M i (σ j) := by
  rw [mul_permMatrixHom, submatrix_apply, id]

/-- The permutation operator `permMatrixHom σ` sends `Pi.single z r` to `Pi.single (σ z) r`. -/
theorem permMatrixHom_mulVec_single {n R : Type*} [Fintype n] [DecidableEq n] [NonAssocSemiring R]
    (σ : Equiv.Perm n) (z : n) (r : R) :
    permMatrixHom (R := R) σ *ᵥ Pi.single z r = Pi.single (σ z) r := by
  ext x
  simp [permMatrixHom_apply, PEquiv.toMatrix_apply, Pi.single_apply, Equiv.symm_apply_eq]

/-- Entrywise counting formula for an average of permutation operators applied to a standard basis
vector `Pi.single z 1`. -/
theorem inv_card_smul_sum_permMatrixHom_mulVec_single_apply {ι n R : Type*} [Fintype ι]
    [Fintype n] [DecidableEq n] [DivisionSemiring R] (f : ι → Equiv.Perm n) (z x : n) :
    (((Fintype.card ι : R)⁻¹ • ∑ g : ι, permMatrixHom (R := R) (f g)) *ᵥ Pi.single z 1) x =
      (Fintype.card ι : R)⁻¹ *
        ((Finset.univ.filter fun g : ι => f g z = x).card : R) := by
  simp only [smul_mulVec, sum_mulVec, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
    permMatrixHom_mulVec_single, Pi.single_apply, Finset.sum_boole]
  congr 1; congr 1
  exact congrArg Finset.card (Finset.filter_congr fun _ _ => eq_comm)

/-- For a finite permutation action `ρ : H →* Equiv.Perm n`, the diagonal entry at `z` of the
average applied to `Pi.single z 1` is strictly positive. -/
theorem inv_card_smul_sum_permMatrixHom_mulVec_single_apply_self_pos {H n R : Type*} [Monoid H]
    [Fintype H] [Fintype n] [DecidableEq n] [DivisionSemiring R] [PartialOrder R]
    [IsStrictOrderedRing R] [PosMulReflectLT R] (ρ : H →* Equiv.Perm n) (z : n) :
    0 < (((Fintype.card H : R)⁻¹ • ∑ g : H, permMatrixHom (R := R) (ρ g)) *ᵥ
      Pi.single z 1) z := by
  rw [inv_card_smul_sum_permMatrixHom_mulVec_single_apply]
  have hcard_pos : 0 < (Finset.univ.filter fun g : H => ρ g z = z).card :=
    Finset.card_pos.mpr ⟨1, by simp⟩
  exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)) (Nat.cast_pos.mpr hcard_pos)

/-- For a finite permutation action `ρ : H →* Equiv.Perm n` over a characteristic-zero division
semiring, applying the group average to any standard basis vector yields a nonzero vector. -/
theorem inv_card_smul_sum_permMatrixHom_mulVec_single_ne_zero {H n R : Type*} [Monoid H]
    [Fintype H] [Fintype n] [DecidableEq n] [DivisionSemiring R] [CharZero R]
    (ρ : H →* Equiv.Perm n) (z : n) :
    ((Fintype.card H : R)⁻¹ • ∑ g : H, permMatrixHom (R := R) (ρ g)) *ᵥ Pi.single z 1 ≠ 0 := by
  intro h0
  have hval := congrFun h0 z
  rw [inv_card_smul_sum_permMatrixHom_mulVec_single_apply, Pi.zero_apply] at hval
  have hcard_pos : 0 < (Finset.univ.filter fun g : H => ρ g z = z).card :=
    Finset.card_pos.mpr ⟨1, by simp⟩
  exact mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
    (Nat.cast_ne_zero.mpr hcard_pos.ne') hval

/-- Moving a diagonal matrix past the permutation matrix of `σ` relabels its diagonal entries by
`σ.symm`. -/
theorem diagonal_mul_permMatrix {m R : Type*} [Fintype m] [DecidableEq m] [NonAssocSemiring R]
    (σ : Equiv.Perm m) (x : m → R) :
    diagonal x * σ.permMatrix R = σ.permMatrix R * diagonal (x ∘ σ.symm) := by
  ext i j
  rw [diagonal_mul, mul_diagonal]
  simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
    Option.mem_def, Option.some.injEq, Function.comp_apply]
  split_ifs with h
  · subst h
    simp
  · simp

/-- Permuting the entries of a diagonal matrix over a semiring gives a conjugate matrix. -/
theorem isConj_diagonal_comp_perm {m R : Type*} [Fintype m] [DecidableEq m] [Semiring R]
    (d : m → R) (σ : Equiv.Perm m) : IsConj (diagonal d) (diagonal (d ∘ σ)) := by
  refine ⟨Units.map permMatrixHom (toUnits σ⁻¹), ?_⟩
  have h := (diagonal_mul_permMatrix σ (d ∘ σ)).symm
  rw [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] at h
  rwa [Units.coe_map, val_toUnits_apply, permMatrixHom_apply, inv_inv, SemiconjBy]

/-- The flip sends `e_(i,j) - e_(j,i)` to its negative: for `i ≠ j` this vector is an eigenvector
with eigenvalue `-1`. -/
theorem permMatrix_prodComm_mulVec_single_sub_single {n R : Type*} [Fintype n] [DecidableEq n]
    [Ring R] (i j : n) :
    Equiv.Perm.permMatrix R (Equiv.prodComm n n) *ᵥ (Pi.single (i, j) 1 - Pi.single (j, i) 1) =
      -(Pi.single (i, j) 1 - Pi.single (j, i) 1) := by
  funext p
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mulVec, Pi.single_apply,
    Prod.swap_eq_iff_eq_swap]

section Commutant

variable {n R : Type*} [Fintype n] [DecidableEq n]

section NonAssocSemiring

variable [NonAssocSemiring R] {M : Matrix n n R}

/-- A square matrix commutes with the permutation matrix of `σ` exactly when relabelling its rows
and columns simultaneously by `σ` leaves every entry unchanged. -/
theorem commute_permMatrix_iff {σ : Equiv.Perm n} :
    Commute M (σ.permMatrix R) ↔ ∀ i j, M (σ i) (σ j) = M i j := by
  rw [commute_iff_eq, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv, ← Matrix.ext_iff]
  refine forall_congr' fun i ↦ σ.surjective.forall.trans (forall_congr' fun j ↦ ?_)
  simp only [submatrix_apply, id_eq, Equiv.symm_apply_apply]
  exact eq_comm

/-- A square matrix commutes with the permutation matrix of `σ` exactly when it intertwines the
reindexing of vectors by `σ`: `M *ᵥ (x ∘ σ) = (M *ᵥ x) ∘ σ` for every vector `x`. -/
theorem forall_mulVec_comp_eq_iff_commute_permMatrix {σ : Equiv.Perm n} :
    (∀ x : n → R, M *ᵥ (x ∘ σ) = (M *ᵥ x) ∘ σ) ↔ Commute M (σ.permMatrix R) := by
  -- Relabelling by `σ` after multiplying is multiplying the relabelled matrix and vector.
  have h (x : n → R) : (M *ᵥ x) ∘ σ = M.submatrix σ σ *ᵥ (x ∘ σ) := by
    rw [submatrix_mulVec_equiv, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
  simp only [h]
  rw [← σ.injective.surjective_comp_right.forall (p := fun y ↦ M *ᵥ y = M.submatrix σ σ *ᵥ y),
    ← ext_iff_mulVec, commute_permMatrix_iff, ← Matrix.ext_iff]
  exact forall₂_congr fun _ _ ↦ eq_comm

/-- Applying an injective map `f` coordinatewise after a square matrix `M` gives a layer
`x ↦ f ∘ (M *ᵥ x)` that intertwines the reindexing of vectors by `σ` exactly when `M` commutes
with the permutation matrix of `σ`. Injectivity of `f` is needed for the forward direction: for a
constant `f` every layer intertwines every reindexing. -/
theorem forall_comp_mulVec_comp_eq_iff_commute_permMatrix {S : Type*} {f : R → S}
    (hf : Function.Injective f) {σ : Equiv.Perm n} :
    (∀ x : n → R, f ∘ (M *ᵥ (x ∘ σ)) = f ∘ (M *ᵥ x) ∘ σ) ↔ Commute M (σ.permMatrix R) := by
  rw [← forall_mulVec_comp_eq_iff_commute_permMatrix]
  exact forall_congr' fun _ ↦ hf.comp_left.eq_iff

/-- **The matrices commuting with every permutation matrix.** A square matrix commutes with all
permutation matrices exactly when it has a single entry `a` on the diagonal and a single entry `b`
off the diagonal. -/
theorem forall_commute_permMatrix_iff :
    (∀ σ : Equiv.Perm n, Commute M (σ.permMatrix R)) ↔
      ∃ a b : R, M = of fun i j ↦ if i = j then a else b := by
  simp only [commute_permMatrix_iff]
  refine ⟨fun h ↦ ?_, ?_⟩
  · -- The permutations move any diagonal position to any other, and any off-diagonal position to
    -- any other.
    have hdiag : Function.IsConst fun i ↦ M i i := fun i j ↦ by
      simpa using h (Equiv.swap j i) j j
    have hoff : Function.IsConstOn (fun p : n × n ↦ M p.1 p.2) {p | p.1 ≠ p.2} :=
      fun p hp q hq ↦ by
        obtain ⟨σ, hσ₁, hσ₂⟩ := MulAction.is_two_pretransitive_iff.mp
          (Equiv.Perm.isMultiplyPretransitive n 2) hq hp
        rw [Equiv.Perm.smul_def] at hσ₁ hσ₂
        simp only [← hσ₁, ← hσ₂, h]
    obtain ⟨a, ha⟩ := Function.isConst_iff_exists_forall_eq.mp hdiag
    obtain ⟨b, hb⟩ := Function.isConstOn_iff_exists_forall_eq.mp hoff
    refine ⟨a, b, ext fun i j ↦ ?_⟩
    rcases eq_or_ne i j with rfl | hij
    · simpa using ha i
    · simpa [hij] using hb (i, j) hij
  · rintro ⟨a, b, rfl⟩ σ i j
    simp

end NonAssocSemiring

/-- **The matrices commuting with every permutation matrix**, as combinations of the identity and
the all-ones matrix: over a ring, a square matrix commutes with all permutation matrices exactly
when it is `a • 1 + b • J`, with `J` the all-ones matrix. -/
theorem forall_commute_permMatrix_iff_exists_smul_one_add_smul [NonAssocRing R]
    {M : Matrix n n R} :
    (∀ σ : Equiv.Perm n, Commute M (σ.permMatrix R)) ↔
      ∃ a b : R, M = a • 1 + b • of fun _ _ ↦ 1 := by
  rw [forall_commute_permMatrix_iff]
  refine ⟨fun ⟨a, b, h⟩ ↦ ⟨a - b, b, ?_⟩, fun ⟨a, b, h⟩ ↦ ⟨a + b, b, ?_⟩⟩ <;>
    · subst h
      ext i j
      by_cases hij : i = j <;> simp [hij]

end Commutant

end Matrix

namespace LinearMap

/-- In the standard basis `Finsupp.basisSingleOne`, the matrix of the permutation endomorphism
`Finsupp.lmapDomain R R σ` is `Matrix.permMatrixHom σ`. -/
theorem toMatrix_basisSingleOne_lmapDomain {n R : Type*} [CommSemiring R] [Fintype n]
    [DecidableEq n] (σ : Equiv.Perm n) :
    LinearMap.toMatrix Finsupp.basisSingleOne Finsupp.basisSingleOne
      (Finsupp.lmapDomain R R σ) = Matrix.permMatrixHom (R := R) σ := by
  ext p q
  simp [LinearMap.toMatrix_apply, Finsupp.single_apply, Matrix.permMatrixHom_apply,
    PEquiv.toMatrix_apply, Equiv.Perm.inv_def, Equiv.eq_symm_apply, eq_comm]

end LinearMap

namespace Matrix

variable {n R : Type*} [DecidableEq n]
  [Semiring R] [PartialOrder R] [IsOrderedRing R]

/-- A nonnegative weighted sum of permutation matrices has entries on each included
permutation diagonal at least as large as that permutation's weight. -/
theorem weight_le_sum_permMatrix (s : Finset (Equiv.Perm n)) (w : Equiv.Perm n → R)
    (hw : ∀ τ ∈ s, 0 ≤ w τ) {σ : Equiv.Perm n} (hσ : σ ∈ s) (k : n) :
    w σ ≤ (∑ τ ∈ s, w τ • τ.permMatrix R) k (σ k) := by
  simpa [Matrix.sum_apply, smul_apply, smul_eq_mul, PEquiv.toMatrix_toPEquiv_apply] using
    (Finset.single_le_sum (f := fun τ ↦ w τ * τ.permMatrix R k (σ k))
      (fun τ hτ ↦ mul_nonneg (hw τ hτ) (τ.permMatrix_nonneg k (σ k))) hσ)

end Matrix

namespace Matrix

/-- A combination of permutation matrices over a set `s` of permutations with positive weights
`w`, each of which stays inside the support of `K` and which together cover the support, has the
zero pattern of `K`. -/
theorem sum_smul_permMatrix_apply_eq_zero_iff {n α R : Type*} [DecidableEq n] [Zero α]
    [Semiring R] [PartialOrder R] [IsOrderedRing R] {K : Matrix n n α}
    {s : Finset (Equiv.Perm n)} {w : Equiv.Perm n → R} (hw : ∀ σ ∈ s, 0 < w σ)
    (hsub : ∀ σ ∈ s, ∀ k, K k (σ k) ≠ 0) (hcover : ∀ i j, K i j ≠ 0 → ∃ σ ∈ s, σ i = j)
    (i j : n) :
    (∑ σ ∈ s, w σ • σ.permMatrix R) i j = 0 ↔ K i j = 0 := by
  constructor
  · intro hzero
    by_contra hij
    obtain ⟨σ, hσmem, hσij⟩ := hcover i j hij
    have hle : w σ ≤ (∑ σ ∈ s, w σ • σ.permMatrix R) i j := by
      simpa only [hσij] using
        weight_le_sum_permMatrix s w (fun τ hτ ↦ (hw τ hτ).le) hσmem i
    exact ((hw σ hσmem).trans_le hle).ne' hzero
  · intro hij
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    apply Finset.sum_eq_zero
    intro σ hσ
    have hσij : σ i ≠ j := by
      intro heq
      exact hsub σ hσ i (heq ▸ hij)
    simp only [PEquiv.toMatrix_toPEquiv_apply]
    simp [hσij]

end Matrix

namespace Matrix

open Equiv Finset

section PermIndicator

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [CommRing A]

/-- The permutation-matrix indicator of a square matrix `M`: the product over the rows `a` of
`∑_t M a t ∏_{u ≠ t} (1 - M a u)` times the same product over the columns. At a `0`/`1` matrix it
is `1` exactly when every row and every column has a single `1`, that is, at a permutation matrix
(`Matrix.permIndicator_of_ite_mem`). -/
def permIndicator (M : Matrix ι ι A) : A :=
  (∏ a, ∑ t, M a t * ∏ u ∈ univ.erase t, (1 - M a u)) *
    ∏ t, ∑ a, M a t * ∏ b ∈ univ.erase a, (1 - M b t)

theorem permIndicator_apply (M : Matrix ι ι A) :
    M.permIndicator = (∏ a, ∑ t, M a t * ∏ u ∈ univ.erase t, (1 - M a u)) *
      ∏ t, ∑ a, M a t * ∏ b ∈ univ.erase a, (1 - M b t) :=
  (rfl)

/-- A ring homomorphism commutes with the permutation-matrix indicator. -/
theorem _root_.RingHom.map_permIndicator {B F : Type*} [CommRing B] [FunLike F A B]
    [RingHomClass F A B] (f : F) (M : Matrix ι ι A) :
    f M.permIndicator = (M.map f).permIndicator := by
  simp [permIndicator_apply, map_prod, map_sum]

/-- At the indicator matrix of `T ⊆ ι × ι`, `Matrix.permIndicator` is `1` when `T` is the graph
`{(τ t, t)}` of a permutation `τ`, and `0` otherwise. -/
theorem permIndicator_of_ite_mem (T : Finset (ι × ι)) :
    (of fun a t ↦ if (a, t) ∈ T then (1 : A) else 0).permIndicator =
      if ∃ τ : Perm ι, ∀ a t, (a, t) ∈ T ↔ a = τ t then 1 else 0 := by
  have hrow := fun a ↦ univ.sum_ite_mul_prod_erase_one_sub_ite (R := A) fun t ↦ (a, t) ∈ T
  have hcol := fun t ↦ univ.sum_ite_mul_prod_erase_one_sub_ite (R := A) fun a ↦ (a, t) ∈ T
  rw [permIndicator_apply]
  simp only [of_apply, hrow, hcol, Fintype.prod_boole, ite_zero_mul_ite_zero, mul_one, card_eq_one]
  refine if_congr ⟨fun ⟨hr, hc⟩ ↦ ?_, fun ⟨τ, hτ⟩ ↦ ⟨fun a ↦ ⟨τ⁻¹ a, ?_⟩, fun t ↦ ⟨τ t, ?_⟩⟩⟩
    rfl rfl
  · choose f hf using hc
    have hmem : ∀ a t, (a, t) ∈ T ↔ a = f t := fun a t ↦ by
      simpa using congrArg (a ∈ ·) (hf t)
    have hinj : Function.Injective f := fun t₁ t₂ h ↦ by
      obtain ⟨u, hu⟩ := hr (f t₁)
      have h₁ : t₁ ∈ ({t | (f t₁, t) ∈ T} : Finset ι) := by simp [hmem]
      have h₂ : t₂ ∈ ({t | (f t₁, t) ∈ T} : Finset ι) := by simp [hmem, h]
      rw [hu, mem_singleton] at h₁ h₂
      rw [h₁, h₂]
    exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj), fun a t ↦ by
      simp [hmem]⟩
  · ext t
    simp only [mem_filter, mem_univ, true_and, mem_singleton, hτ, Perm.inv_def]
    exact ⟨fun h ↦ by rw [h, symm_apply_apply], fun h ↦ by rw [h, apply_symm_apply]⟩
  · ext a
    simp [hτ]

/-- The permutation-matrix indicator is `1` at a permutation matrix. -/
@[simp]
theorem permIndicator_permMatrix (σ : Perm ι) : (σ.permMatrix A).permIndicator = 1 := by
  have h : σ.permMatrix A = of fun a t ↦ if (a, t) ∈ ({p | σ p.1 = p.2} : Finset (ι × ι)) then
      (1 : A) else 0 := ext fun a t ↦ by simp [PEquiv.toMatrix_apply]
  rw [h, permIndicator_of_ite_mem, ite_eq_left_iff]
  exact fun hn ↦ absurd ⟨σ⁻¹, fun a t ↦ by simp [Perm.inv_def, eq_symm_apply]⟩ hn

/-- Summing `permIndicator · G` over the `0`/`1` matrices keeps exactly the permutation
matrices: the sum is that of `G` at the permutation matrices `τ.permMatrix A`. -/
theorem sum_permIndicator_mul (G : Matrix ι ι A → A) :
    ∑ T : Finset (ι × ι), (of fun a t ↦ if (a, t) ∈ T then (1 : A) else 0).permIndicator *
        G (of fun a t ↦ if (a, t) ∈ T then 1 else 0) =
      ∑ τ : Perm ι, G (τ.permMatrix A) := by
  let graph : Perm ι → Finset (ι × ι) := fun τ ↦ {p | p.1 = τ p.2}
  have hgraph : ∀ T : Finset (ι × ι),
      (∃ τ : Perm ι, ∀ a t, (a, t) ∈ T ↔ a = τ t) ↔ T ∈ univ.image graph := fun T ↦ by
    simp only [mem_image, mem_univ, true_and]
    refine exists_congr fun τ ↦ ⟨fun h ↦ ?_, fun h a t ↦ ?_⟩
    · ext ⟨a, t⟩
      simp [graph, h]
    · simp [← h, graph]
  have hinj : Function.Injective graph := fun τ₁ τ₂ h ↦ by
    ext t
    have hmem : (τ₁ t, t) ∈ graph τ₂ := by
      rw [← h]
      simp [graph]
    simpa [graph] using hmem
  simp only [permIndicator_of_ite_mem, hgraph, ite_mul, one_mul, zero_mul]
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_image fun τ₁ _ τ₂ _ h ↦ hinj h,
    ← Equiv.sum_comp (Equiv.inv (Perm ι))]
  refine sum_congr rfl fun τ _ ↦ congrArg G (ext fun a t ↦ ?_)
  simp [graph, PEquiv.toMatrix_apply, eq_symm_apply]

end PermIndicator

end Matrix
