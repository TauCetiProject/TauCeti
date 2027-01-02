/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Finset.Inversions.Subset
public import TauCeti.LinearAlgebra.Basis.Flag
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Basic
public import TauCeti.LinearAlgebra.Matrix.Idempotent.Basic
public import TauCeti.RingTheory.Idempotents.Radical

/-!
# Unitriangular matrices supported on the inversions of a set

Let `I` be a set of indices in a finite linear order. The inversions of `I` are the pairs `a < b`
with `a ∈ I` and `b ∉ I`, that is, the inversions (`Finset.inversions`) of the word
`i ↦ decide (i ∈ I)`. For a function `x` on them this file defines the unitriangular matrix `u_I(x)`
with entries `x` at the inversions of `I` and `0` at the other places off the diagonal.

The rows of these entries lie in `I` and the columns outside `I`, so the matrices multiply by adding
the entries: for fixed `I` they form a commutative group isomorphic to the additive group of
functions on the inversions of `I`. For `I = {0, …, j - 1}` in `Fin n` it is the unipotent radical
of the standard maximal parabolic subgroup with blocks of sizes `j` and `n - j`. The matrices
`u_I(x)`, multiplied by diagonal matrices, represent the left cosets in the double cosets of
minuscule diagonal matrices over a discrete valuation ring.

## Main definitions

* `Finset.inversionUnipotent I x`: the matrix `u_I(x)`, as an element of `GL ι A`.

## Main results

* `Finset.inversionUnipotent_apply_self`,
  `Finset.inversionUnipotent_apply_of_lt_of_mem_of_notMem`,
  `Finset.inversionUnipotent_apply_eq_zero`: the entries of `u_I(x)`.
* `Finset.inversionUnipotent_eq_radicalHom`: `u_I(x)` as an element of the unipotent radical
  attached to the projection to the coordinates in `I` (`IsIdempotentElem.radicalHom`).
* `Finset.inversionUnipotent_add`, `Finset.inversionUnipotent_injective`: the map `u_I` is an
  injective homomorphism from the additive group of functions on the inversions of `I`.
* `Finset.map_inversionUnipotent`: base change along a ring homomorphism.
* `Finset.echelonRow_basisFun_apply`: the rows of a reduced echelon matrix are columns of `u_I(x)`,
  for `I` the complement of the set of pivots.
* `Finset.exists_span_col_inversionUnipotent_eq`: every subspace of `F ^ n` is spanned by the
  columns `b ∉ I` of some `u_I(x)`.
-/

public section

open Matrix TauCeti TauCeti.UpperUnitriangularGroup

namespace Finset

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

section Ring

variable {A : Type*} [Ring A]

/-- The unipotent matrix `u_I(x)` in `GL ι A` with entries `x` at the inversions of `I`, the pairs
`a < b` with `a ∈ I` and `b ∉ I`. For `I = {0, …, j - 1}` in `Fin n` these are the positions of the
upper right block of size `j × (n - j)`. -/
noncomputable def inversionUnipotent (I : Finset ι)
    (x : (univ.inversions fun i ↦ decide (i ∈ I)) → A) : GL ι A :=
  (isUpperUnitriangular_unitDiagonalMatrixOfEntries
    (· ∈ univ.inversions fun i ↦ decide (i ∈ I))
    (fun _ h ↦ (mem_univ_inversions_decide_mem.1 h).1) x).toGL

-- Not `@[simp]`: the entries of `u_I(x)` are given by the `inversionUnipotent_apply` lemmas.
/-- The matrix of `u_I(x)`. -/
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

/-- The diagonal entries of `u_I(x)` are `1`. -/
@[simp]
theorem inversionUnipotent_apply_self (I : Finset ι)
    (x : (univ.inversions fun i ↦ decide (i ∈ I)) → A) (a : ι) :
    inversionUnipotent I x a a = 1 := by
  rw [coe_inversionUnipotent, unitDiagonalMatrixOfEntries_apply_self]

/-- The entry of `u_I(x)` at an inversion `(a, b)` of `I` is `x (a, b)`. -/
@[simp]
theorem inversionUnipotent_apply_of_lt_of_mem_of_notMem {I : Finset ι}
    (x : (univ.inversions fun i ↦ decide (i ∈ I)) → A) {a b : ι} (hab : a < b) (ha : a ∈ I)
    (hb : b ∉ I) :
    inversionUnipotent I x a b = x ⟨(a, b), mem_univ_inversions_decide_mem.2 ⟨hab, ha, hb⟩⟩ := by
  rw [coe_inversionUnipotent, unitDiagonalMatrixOfEntries_apply_of_mem _ _ hab.ne]

/-- The entries of `u_I(x)` off the diagonal and off the inversions of `I` are `0`. -/
@[simp]
theorem inversionUnipotent_apply_eq_zero {I : Finset ι}
    (x : (univ.inversions fun i ↦ decide (i ∈ I)) → A) {a b : ι} (hab : a ≠ b)
    (h : a < b → a ∈ I → b ∈ I) : inversionUnipotent I x a b = 0 := by
  rw [coe_inversionUnipotent, unitDiagonalMatrixOfEntries_apply_of_notMem _ _ hab (by simpa)]

/-- The rows of `u_I(x)` outside `I` are those of the identity matrix. -/
theorem inversionUnipotent_apply_of_notMem_left {I : Finset ι}
    (x : (univ.inversions fun i ↦ decide (i ∈ I)) → A) {a b : ι} (hab : a ≠ b) (ha : a ∉ I) :
    inversionUnipotent I x a b = 0 :=
  inversionUnipotent_apply_eq_zero x hab fun _ h ↦ absurd h ha

/-- The columns of `u_I(x)` in `I` are those of the identity matrix. -/
theorem inversionUnipotent_apply_of_mem_right {I : Finset ι}
    (x : (univ.inversions fun i ↦ decide (i ∈ I)) → A) {a b : ι} (hab : a ≠ b) (hb : b ∈ I) :
    inversionUnipotent I x a b = 0 :=
  inversionUnipotent_apply_eq_zero x hab fun _ _ ↦ hb

/-- The matrix `u_I(x)` is the element `1 + e X (1 - e)` of the unipotent radical attached to the
projection `e` to the coordinates in `I`, where `X` has the entries `x` at the inversions of `I` and
`0` elsewhere. -/
theorem inversionUnipotent_eq_radicalHom (I : Finset ι)
    (x : (univ.inversions fun i ↦ decide (i ∈ I)) → A) :
    inversionUnipotent I x = (isIdempotentElem_diagonal_indicator_one (I : Set ι)).radicalHom
      (Multiplicative.ofAdd (Matrix.of fun a b ↦
        if h : (a, b) ∈ univ.inversions fun i ↦ decide (i ∈ I) then x ⟨(a, b), h⟩ else 0)) := by
  ext a b
  rw [IsIdempotentElem.coe_radicalHom, toAdd_ofAdd, coe_inversionUnipotent,
    unitDiagonalMatrixOfEntries_apply, Matrix.mul_sub, Matrix.mul_one, Matrix.add_apply,
    Matrix.sub_apply, mul_diagonal, diagonal_mul, Matrix.one_apply, Matrix.of_apply]
  by_cases h : a < b ∧ a ∈ I ∧ b ∉ I
  · obtain ⟨hab, ha, hb⟩ := h
    simp [hab, hab.ne, ha, hb]
  · simp [h]

/-- `u_I(x + y) = u_I(x) u_I(y)`. -/
theorem inversionUnipotent_add (I : Finset ι)
    (x y : (univ.inversions fun i ↦ decide (i ∈ I)) → A) :
    inversionUnipotent I (x + y) = inversionUnipotent I x * inversionUnipotent I y := by
  simp only [inversionUnipotent_eq_radicalHom, ← map_mul, ← ofAdd_add]
  congr 2
  ext a b
  simp only [Matrix.of_apply, Matrix.add_apply, Pi.add_apply]
  split_ifs <;> simp

/-- `u_I(0) = 1`. -/
@[simp]
theorem inversionUnipotent_zero (I : Finset ι) :
    inversionUnipotent I (0 : (univ.inversions fun i ↦ decide (i ∈ I)) → A) = 1 := by
  simpa using inversionUnipotent_add I (0 : (univ.inversions fun i ↦ decide (i ∈ I)) → A) 0

/-- `u_I(-x) = u_I(x)⁻¹`. -/
@[simp]
theorem inversionUnipotent_neg (I : Finset ι)
    (x : (univ.inversions fun i ↦ decide (i ∈ I)) → A) :
    inversionUnipotent I (-x) = (inversionUnipotent I x)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← inversionUnipotent_add, neg_add_cancel, inversionUnipotent_zero]

/-- The matrix `u_I(x)` determines `x`. -/
theorem inversionUnipotent_injective (I : Finset ι) :
    Function.Injective (inversionUnipotent (A := A) I) := fun x y h ↦ by
  ext ⟨⟨a, b⟩, hp⟩
  obtain ⟨hab, ha, hb⟩ := mem_univ_inversions_decide_mem.1 hp
  simpa only [inversionUnipotent_apply_of_lt_of_mem_of_notMem _ hab ha hb] using
    congrArg (fun g : GL ι A ↦ (g : Matrix ι ι A) a b) h

/-- `u_I(x) = u_I(y)` exactly when `x = y`. -/
@[simp]
theorem inversionUnipotent_inj {I : Finset ι} {x y : (univ.inversions fun i ↦ decide (i ∈ I)) → A} :
    inversionUnipotent I x = inversionUnipotent I y ↔ x = y :=
  (inversionUnipotent_injective I).eq_iff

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

end CommRing

/-! ### Reduced echelon matrices -/

section Echelon

variable {n : ℕ}

/-- The free entries of a reduced echelon matrix with pivot set `S` are the inversions of the
complement of `S`, with the coordinates exchanged. -/
theorem swap_mem_echelonFreeEntries_iff {S : Finset (Fin n)} {p : Fin n × Fin n} :
    p.swap ∈ S.echelonFreeEntries ↔ p ∈ univ.inversions fun i ↦ decide (i ∈ Sᶜ) := by
  rw [mem_echelonFreeEntries, mem_univ_inversions_decide_mem, Prod.fst_swap, Prod.snd_swap,
    mem_compl, notMem_compl]
  tauto

/-- **Rows of echelon matrices as columns of `u_I(x)`.** The row with pivot `s` of the reduced
echelon matrix with pivot set `S` and free entries `a` is the column `s` of `u_I(x)`, for `I` the
complement of `S` and `x (i, j) = a (j, i)`. If `s` is not a pivot, both are the unit vector at
`s`. -/
theorem echelonRow_basisFun_apply {A : Type*} [Ring A] {S : Finset (Fin n)}
    (a : S.echelonFreeEntries → A) (s i : Fin n) :
    (Pi.basisFun A (Fin n)).echelonRow S a s i =
      inversionUnipotent Sᶜ (fun p ↦ a ⟨p.val.swap, swap_mem_echelonFreeEntries_iff.2 p.property⟩)
        i s := by
  have h := Module.Basis.repr_echelonRow (b := Pi.basisFun A (Fin n)) S a s i
  rw [Pi.basisFun_repr] at h
  rw [h, coe_inversionUnipotent, unitDiagonalMatrixOfEntries_apply]
  refine ite_congr rfl (fun _ ↦ rfl) fun _ ↦ dite_congr ?_ (fun _ ↦ rfl) fun _ ↦ rfl
  exact propext (swap_mem_echelonFreeEntries_iff (p := (i, s)))

/-- **Every subspace is spanned by columns of some `u_I(x)`.** For a subspace `W` of `F ^ n` there
are a set `I` and an `x` such that the columns `b ∉ I` of `u_I(x)` span `W`. They are the reduced
echelon basis of `W`, and `I` is the complement of its set of pivots. -/
theorem exists_span_col_inversionUnipotent_eq {F : Type*} [DivisionRing F]
    (W : Submodule F (Fin n → F)) :
    ∃ (I : Finset (Fin n)) (x : (univ.inversions fun i ↦ decide (i ∈ I)) → F),
      Submodule.span F ((inversionUnipotent I x : Matrix (Fin n) (Fin n) F).col '' {b | b ∉ I}) =
        W := by
  let e := Pi.basisFun F (Fin n)
  let a := e.flagCellEquiv (e.flagPivots W) ⟨W, rfl⟩
  have hW : Submodule.span F (Set.range fun s : e.flagPivots W ↦
      e.echelonRow (e.flagPivots W) a s) = W := by
    rw [← Module.Basis.coe_flagCellEquiv_symm_apply, Equiv.symm_apply_apply]
  let x (p : univ.inversions fun i ↦ decide (i ∈ (e.flagPivots W)ᶜ)) : F :=
    a ⟨p.val.swap, swap_mem_echelonFreeEntries_iff.2 p.property⟩
  have hcol (s : Fin n) : e.echelonRow (e.flagPivots W) a s =
      (inversionUnipotent (e.flagPivots W)ᶜ x : Matrix (Fin n) (Fin n) F).col s := by
    ext i
    rw [col_apply, echelonRow_basisFun_apply]
  have hS : {b | b ∉ (e.flagPivots W)ᶜ} = (e.flagPivots W : Set (Fin n)) := by
    ext b
    simp
  simp only [hcol] at hW
  exact ⟨(e.flagPivots W)ᶜ, x, by rwa [hS, Set.image_eq_range]⟩

end Echelon

end Finset
