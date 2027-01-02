/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Determinant
public import TauCeti.LinearAlgebra.Matrix.LDU
public import TauCeti.LinearAlgebra.Matrix.Triangular.StrictPart
import Mathlib.LinearAlgebra.Matrix.Kronecker
import TauCeti.Data.Matrix.Basis

/-!
# The module of strictly block upper triangular matrices

Let `b : m → α` rank the indices of the square matrices over `R` by a linear order. The strictly
block upper triangular matrices form a submodule of `Matrix m m R`, with the entries above the
diagonal blocks as coordinates. Multiplication by block upper triangular matrices on both sides
preserves it. If `g` and `h` have the diagonal blocks `g_a` and `h_a`, of size `n_a`, then the
determinant of `X ↦ g X h` on it is

`∏_{a < a'} det(g_a) ^ n_{a'} * det(h_{a'}) ^ n_a`.

For two rankings `b` and `c`, the matrices that are strictly block upper triangular for both have as
coordinates the entries at the pairs `(i, j)` with `b i < b j` and `c i < c j`.

## Main definitions

* `TauCeti.strictBlockTriangularSubmodule R b`: the strictly block upper triangular matrices.
* `TauCeti.strictBlockTriangularEquiv R b`: its coordinates, the entries above the diagonal blocks.
* `TauCeti.strictBlockTriangularInfEquiv R b c`: the coordinates of the matrices that are strictly
  block upper triangular for both `b` and `c`.
* `TauCeti.upperTriangularEquivProd m R`: an upper triangular matrix as its diagonal and its
  strictly upper triangular part.
* `Matrix.BlockTriangular.strictMulLeftRight`: the endomorphism `X ↦ g X h` of the strictly block
  upper triangular matrices, for block upper triangular `g` and `h`.

## Main results

* `Matrix.BlockTriangular.det_strictMulLeftRight`: the determinant of `X ↦ g X h`.
* `Matrix.BlockUnitriangular.det_strictMulLeftRight_eq_one`: it is `1` for block upper
  unitriangular `g` and `h`.
* `TauCeti.det_strictBlockTriangularSubmodule_inf_eq_prod`: the determinant of an endomorphism that
  scales each entry, on the matrices that are strictly block upper triangular for both `b` and `c`.
-/

public section

open Matrix
open scoped Kronecker

variable {m α R : Type*}

namespace TauCeti

section Submodule

variable [Semiring R] (b : m → α)

variable (R) in
/-- The strictly block upper triangular matrices for the ranking `b`: the Lie algebra of the
unipotent radical of the parabolic subgroup of block upper triangular matrices. -/
def strictBlockTriangularSubmodule [LE α] : Submodule R (Matrix m m R) where
  carrier := {M | M.StrictBlockTriangular b}
  zero_mem' := .zero
  add_mem' h h' := h.add h'
  smul_mem' _ _ h := h.smul _

variable {b} in
/-- Membership means that the entries on and below the diagonal blocks vanish. -/
@[simp]
theorem mem_strictBlockTriangularSubmodule [LE α] {M : Matrix m m R} :
    M ∈ strictBlockTriangularSubmodule R b ↔ M.StrictBlockTriangular b :=
  Iff.rfl

variable [LinearOrder α]

variable {b} in
/-- Left multiplication by a block upper triangular matrix preserves the strictly block upper
triangular matrices. -/
theorem mul_mem_strictBlockTriangularSubmodule [Fintype m] {g X : Matrix m m R}
    (hg : g.BlockTriangular b) (hX : X ∈ strictBlockTriangularSubmodule R b) :
    g * X ∈ strictBlockTriangularSubmodule R b :=
  mem_strictBlockTriangularSubmodule.2 <|
    hg.mul_strictBlockTriangular (mem_strictBlockTriangularSubmodule.1 hX)

variable (R) in
/-- The coordinates of a strictly block upper triangular matrix: its entries above the diagonal
blocks. -/
def strictBlockTriangularEquiv :
    strictBlockTriangularSubmodule R b ≃ₗ[R] ({p : m × m // b p.1 < b p.2} → R) where
  toFun X p := (X : Matrix m m R) p.val.1 p.val.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := ⟨Matrix.of fun i j ↦ if h : b i < b j then f ⟨(i, j), h⟩ else 0, fun i j h ↦ by
    simp [h.not_gt]⟩
  left_inv X := Subtype.ext <| Matrix.ext fun i j ↦ by
    by_cases h : b i < b j
    · simp [h]
    · simp [h, X.property (not_lt.1 h)]
  right_inv f := funext fun p ↦ by simp [p.property]

@[simp]
theorem strictBlockTriangularEquiv_apply (X : strictBlockTriangularSubmodule R b)
    (p : {p : m × m // b p.1 < b p.2}) :
    strictBlockTriangularEquiv R b X p = (X : Matrix m m R) p.val.1 p.val.2 :=
  (rfl)

@[simp]
theorem coe_strictBlockTriangularEquiv_symm_apply (f : {p : m × m // b p.1 < b p.2} → R) (i j : m) :
    ((strictBlockTriangularEquiv R b).symm f : Matrix m m R) i j =
      if h : b i < b j then f ⟨(i, j), h⟩ else 0 :=
  (rfl)

section Inf

variable {β : Type*} [LinearOrder β] (c : m → β)

variable (R) in
/-- The coordinates of a matrix that is strictly block upper triangular for two rankings `b` and
`c`: the entries at the pairs `(i, j)` with `b i < b j` and `c i < c j`. -/
noncomputable def strictBlockTriangularInfEquiv :
    ↥(strictBlockTriangularSubmodule R b ⊓ strictBlockTriangularSubmodule R c) ≃ₗ[R]
      ({p : m × m // b p.1 < b p.2 ∧ c p.1 < c p.2} → R) :=
  let e : Matrix m m R ≃ₗ[R] (m × m → R) :=
    (Matrix.ofLinearEquiv R).symm.trans (LinearEquiv.curry R R m m).symm
  -- By definition, `e` only uncurries the entries.
  have he (X : Matrix m m R) (p : m × m) : e X p = X p.1 p.2 := rfl
  let I : Set (m × m) := {p | b p.1 < b p.2 ∧ c p.1 < c p.2}
  have h : strictBlockTriangularSubmodule R b ⊓ strictBlockTriangularSubmodule R c =
      (⨅ p ∈ Iᶜ, LinearMap.ker (LinearMap.proj p : (m × m → R) →ₗ[R] R)).comap e.toLinearMap := by
    ext X
    simp only [Submodule.mem_inf, mem_strictBlockTriangularSubmodule, Submodule.mem_comap,
      Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.proj_apply,
      LinearEquiv.coe_toLinearMap, he]
    refine ⟨fun h p hp ↦ ?_, fun h ↦ ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩⟩
    · obtain hp | hp := not_and_or.1 hp
      · exact h.1 (not_lt.1 hp)
      · exact h.2 (not_lt.1 hp)
    · exact h (i, j) fun h' ↦ hij.not_gt h'.1
    · exact h (i, j) fun h' ↦ hij.not_gt h'.2
  have : DecidablePred (· ∈ I) := fun p ↦ inferInstanceAs (Decidable (_ ∧ _))
  (LinearEquiv.ofEq _ _ h).trans <| (e.ofSubmodule' _).trans <|
    LinearMap.iInfKerProjEquiv R (fun _ ↦ R) disjoint_compl_right (Set.union_compl_self I).ge

variable {b c}

@[simp]
theorem strictBlockTriangularInfEquiv_apply
    (X : ↥(strictBlockTriangularSubmodule R b ⊓ strictBlockTriangularSubmodule R c))
    (p : {p : m × m // b p.1 < b p.2 ∧ c p.1 < c p.2}) :
    strictBlockTriangularInfEquiv R b c X p = (X : Matrix m m R) p.val.1 p.val.2 :=
  -- Mathlib defines `LinearMap.iInfKerProjEquiv` as the restriction of a function to `I`, but it
  -- has no lemma for its values.
  (rfl)

@[simp]
theorem coe_strictBlockTriangularInfEquiv_symm_apply
    (f : {p : m × m // b p.1 < b p.2 ∧ c p.1 < c p.2} → R) (i j : m) :
    ((strictBlockTriangularInfEquiv R b c).symm f : Matrix m m R) i j =
      if h : b i < b j ∧ c i < c j then f ⟨(i, j), h⟩ else 0 := by
  obtain ⟨X, rfl⟩ := (strictBlockTriangularInfEquiv R b c).surjective f
  rw [LinearEquiv.symm_apply_apply]
  split_ifs with h
  · rw [strictBlockTriangularInfEquiv_apply]
  · obtain h | h := not_and_or.1 h
    · exact mem_strictBlockTriangularSubmodule.1 X.property.1 (not_lt.1 h)
    · exact mem_strictBlockTriangularSubmodule.1 X.property.2 (not_lt.1 h)

end Inf

/-- The strictly block upper triangular matrices form a free module. -/
instance free_strictBlockTriangularSubmodule [Finite m] :
    Module.Free R (strictBlockTriangularSubmodule R b) :=
  .of_basis (.ofEquivFun (strictBlockTriangularEquiv R b))

/-- The strictly block upper triangular matrices form a finitely generated module. -/
instance finite_strictBlockTriangularSubmodule [Finite m] :
    Module.Finite R (strictBlockTriangularSubmodule R b) :=
  .of_basis (.ofEquivFun (strictBlockTriangularEquiv R b))

end Submodule

/-- **The determinant of an endomorphism that scales the entries**, on the matrices that are
strictly block upper triangular for two rankings `b` and `c`: if the entry at `(i, j)` is multiplied
by `a i j`, then the determinant is the product of the `a i j` over the pairs with `b i < b j` and
`c i < c j`. -/
theorem det_strictBlockTriangularSubmodule_inf_eq_prod {β : Type*} [Fintype m] [LinearOrder α]
    [LinearOrder β] [CommRing R] {b : m → α} {c : m → β} (a : m → m → R)
    {f : Module.End R ↥(strictBlockTriangularSubmodule R b ⊓ strictBlockTriangularSubmodule R c)}
    (hf : ∀ X i j, (f X : Matrix m m R) i j = a i j * (X : Matrix m m R) i j) :
    LinearMap.det f = ∏ p : m × m with b p.1 < b p.2 ∧ c p.1 < c p.2, a p.1 p.2 := by
  classical
  let e := strictBlockTriangularInfEquiv R b c
  have h : e.toLinearMap ∘ₗ f ∘ₗ e.symm.toLinearMap =
      (diagonal fun p : {p : m × m // b p.1 < b p.2 ∧ c p.1 < c p.2} ↦
        a p.val.1 p.val.2).mulVecLin := by
    refine LinearMap.ext fun x ↦ funext fun p ↦ ?_
    obtain ⟨X, rfl⟩ := e.surjective x
    simp only [e, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
      strictBlockTriangularInfEquiv_apply, hf, mulVecLin_apply, mulVec_diagonal]
  rw [← LinearMap.det_conj f e, h, det_mulVecLin, det_diagonal]
  exact (Finset.prod_subtype (Finset.univ.filter fun p : m × m ↦ b p.1 < b p.2 ∧ c p.1 < c p.2)
    (fun p ↦ Finset.mem_filter_univ p) fun p ↦ a p.1 p.2).symm

section UpperTriangular

variable [CommSemiring R] [Fintype m] [LinearOrder m]

variable (m R) in
/-- An upper triangular matrix is given by its diagonal and its strictly upper triangular part. -/
def upperTriangularEquivProd :
    (blockTriangularSubalgebra R R (id : m → m)).toSubmodule ≃ₗ[R]
      (m → R) × strictBlockTriangularSubmodule R (id : m → m) where
  toFun X := (diag X.val, ⟨strictUpperPart X.val,
    mem_strictBlockTriangularSubmodule.2 fun i j (hij : j ≤ i) ↦ by simp [hij.not_gt]⟩)
  map_add' X Y := Prod.ext rfl <| Subtype.ext <| Matrix.ext fun i j ↦ by
    by_cases h : i < j <;> simp [h]
  map_smul' c X := Prod.ext rfl <| Subtype.ext <| Matrix.ext fun i j ↦ by
    by_cases h : i < j <;> simp [h]
  invFun Y := ⟨diagonal Y.1 + Y.2.val, (Subalgebra.mem_toSubmodule _).2 <|
    mem_blockTriangularSubalgebra.2 <| (blockTriangular_diagonal _).add
      (mem_strictBlockTriangularSubmodule.1 Y.2.property).blockTriangular⟩
  left_inv X := Subtype.ext <| Matrix.ext fun i j ↦ by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, h.ne]
    · simp
    · have hX : X.val i j = 0 :=
        mem_blockTriangularSubalgebra.1 ((Subalgebra.mem_toSubmodule _).1 X.property) h
      simp [h.ne', h.not_gt, hX]
  right_inv Y := by
    have h {i j : m} (hij : j ≤ i) : Y.2.val i j = 0 :=
      mem_strictBlockTriangularSubmodule.1 Y.2.property hij
    refine Prod.ext (funext fun i ↦ by simp [h]) <| Subtype.ext <| Matrix.ext fun i j ↦ ?_
    by_cases hij : i < j
    · simp [hij, hij.ne]
    · simp [hij, h (not_lt.1 hij)]

@[simp]
theorem upperTriangularEquivProd_apply_fst
    (X : (blockTriangularSubalgebra R R (id : m → m)).toSubmodule) :
    (upperTriangularEquivProd m R X).1 = diag (X : Matrix m m R) :=
  (rfl)

@[simp]
theorem coe_upperTriangularEquivProd_apply_snd
    (X : (blockTriangularSubalgebra R R (id : m → m)).toSubmodule) :
    ((upperTriangularEquivProd m R X).2 : Matrix m m R) = strictUpperPart (X : Matrix m m R) :=
  (rfl)

@[simp]
theorem coe_upperTriangularEquivProd_symm_apply
    (Y : (m → R) × strictBlockTriangularSubmodule R (id : m → m)) :
    ((upperTriangularEquivProd m R).symm Y : Matrix m m R) = diagonal Y.1 + (Y.2 : Matrix m m R) :=
  (rfl)

end UpperTriangular

end TauCeti

namespace Matrix

open TauCeti

section MulLeftRight

variable [LinearOrder α] [Fintype m]

section CommSemiring

variable [CommSemiring R] {b : m → α} {g h : Matrix m m R}

/-- For block upper triangular `g` and `h`, the endomorphism `X ↦ g X h` of the strictly block upper
triangular matrices. -/
def BlockTriangular.strictMulLeftRight (hg : g.BlockTriangular b) (hh : h.BlockTriangular b) :
    Module.End R (strictBlockTriangularSubmodule R b) :=
  (LinearMap.mulLeftRight R (g, h)).restrict fun _ hX ↦
    (hg.mul_strictBlockTriangular hX).mul_blockTriangular hh

@[simp]
theorem BlockTriangular.coe_strictMulLeftRight_apply (hg : g.BlockTriangular b)
    (hh : h.BlockTriangular b) (X : strictBlockTriangularSubmodule R b) :
    (hg.strictMulLeftRight hh X : Matrix m m R) = g * X * h :=
  (rfl)

end CommSemiring

variable [DecidableEq m] [CommRing R] {b : m → α} {g h : Matrix m m R}

/-- The matrix of `X ↦ g X h` in the coordinates of `strictBlockTriangularEquiv`. -/
private theorem toMatrix_strictMulLeftRight (hg : g.BlockTriangular b) (hh : h.BlockTriangular b)
    (p q : {p : m × m // b p.1 < b p.2}) :
    LinearMap.toMatrix (.ofEquivFun (strictBlockTriangularEquiv R b))
      (.ofEquivFun (strictBlockTriangularEquiv R b)) (hg.strictMulLeftRight hh) p q =
      g p.val.1 q.val.1 * h q.val.2 p.val.2 := by
  have he : ((strictBlockTriangularEquiv R b).symm (Pi.single q 1) : Matrix m m R) =
      single q.val.1 q.val.2 1 := by
    ext i j
    rw [coe_strictBlockTriangularEquiv_symm_apply, single_apply]
    by_cases hij : b i < b j
    · simp [hij, Pi.single_apply, Subtype.ext_iff, Prod.ext_iff, eq_comm]
    · have : ¬(q.val.1 = i ∧ q.val.2 = j) := fun h ↦ hij (h.1 ▸ h.2 ▸ q.property)
      simp [hij, this]
  rw [LinearMap.toMatrix_apply, Module.Basis.coe_ofEquivFun, Module.Basis.ofEquivFun_repr_apply,
    strictBlockTriangularEquiv_apply, BlockTriangular.coe_strictMulLeftRight_apply,
    he, mul_single_mul_apply, mul_one]

/-- Ranking the coordinates `(i, j)` of a strictly block upper triangular matrix by `b i`, and then
by `b j` in the reversed order. -/
private def pairRank (b : m → α) (p : {p : m × m // b p.1 < b p.2}) : α ×ₗ αᵒᵈ :=
  toLex (b p.val.1, OrderDual.toDual (b p.val.2))

omit [Fintype m] [DecidableEq m] in
/-- The coordinates of rank `(a, a')` are those above the diagonal in the block `(a, a')`. -/
private theorem pairRank_eq_toLex_iff {b : m → α} {p : {p : m × m // b p.1 < b p.2}} {a a' : α} :
    pairRank b p = toLex (a, OrderDual.toDual a') ↔ b p.val.1 = a ∧ b p.val.2 = a' := by
  simp [pairRank]

/-- The matrix of `X ↦ g X h` is block triangular. -/
private theorem blockTriangular_toMatrix_strictMulLeftRight (hg : g.BlockTriangular b)
    (hh : h.BlockTriangular b) :
    (LinearMap.toMatrix (.ofEquivFun (strictBlockTriangularEquiv R b))
      (.ofEquivFun (strictBlockTriangularEquiv R b)) (hg.strictMulLeftRight hh)).BlockTriangular
        (pairRank b) := fun p q hpq ↦ by
  rw [toMatrix_strictMulLeftRight]
  rcases Prod.Lex.toLex_lt_toLex.1 hpq with h₁ | ⟨-, h₂⟩
  · rw [hg h₁, zero_mul]
  · rw [hh (OrderDual.toDual_lt_toDual.1 h₂), mul_zero]

/-- The diagonal blocks of the matrix of `X ↦ g X h` are Kronecker products. -/
private theorem det_toSquareBlock_toMatrix_strictMulLeftRight (hg : g.BlockTriangular b)
    (hh : h.BlockTriangular b) {a a' : α} (haa' : a < a') :
    ((LinearMap.toMatrix (.ofEquivFun (strictBlockTriangularEquiv R b))
      (.ofEquivFun (strictBlockTriangularEquiv R b)) (hg.strictMulLeftRight hh)).toSquareBlock
        (pairRank b) (toLex (a, OrderDual.toDual a'))).det =
      (g.toSquareBlock b a).det ^ Fintype.card {j // b j = a'} *
        (h.toSquareBlock b a').det ^ Fintype.card {i // b i = a} := by
  let f : {i // b i = a} × {j // b j = a'} ≃
      {q // pairRank b q = toLex (a, OrderDual.toDual a')} :=
    { toFun x := ⟨⟨(x.1, x.2), by simpa [x.1.property, x.2.property] using haa'⟩,
        pairRank_eq_toLex_iff.2 ⟨x.1.property, x.2.property⟩⟩
      invFun q := (⟨q.val.val.1, (pairRank_eq_toLex_iff.1 q.property).1⟩,
        ⟨q.val.val.2, (pairRank_eq_toLex_iff.1 q.property).2⟩)
      left_inv _ := rfl
      right_inv _ := rfl }
  rw [← det_submatrix_equiv_self f, ← det_transpose (h.toSquareBlock b a'), ← det_kronecker]
  congr 1
  ext x y
  simp only [submatrix_apply, toSquareBlock_def, kroneckerMap_apply, transpose_apply]
  exact toMatrix_strictMulLeftRight hg hh (f x).val (f y).val

/-- **The determinant of `X ↦ g X h`** on the strictly block upper triangular matrices, for block
upper triangular `g` and `h` with diagonal blocks `g_a` and `h_a` of size `n_a`: it is
`∏_{a < a'} det(g_a) ^ n_{a'} * det(h_{a'}) ^ n_a`. -/
theorem BlockTriangular.det_strictMulLeftRight (hg : g.BlockTriangular b)
    (hh : h.BlockTriangular b) :
    LinearMap.det (hg.strictMulLeftRight hh) =
      ∏ p ∈ (Finset.univ.image b ×ˢ Finset.univ.image b) with p.1 < p.2,
        (g.toSquareBlock b p.1).det ^ Fintype.card {j // b j = p.2} *
          (h.toSquareBlock b p.2).det ^ Fintype.card {i // b i = p.1} := by
  rw [← LinearMap.det_toMatrix (.ofEquivFun (strictBlockTriangularEquiv R b)),
    (blockTriangular_toMatrix_strictMulLeftRight hg hh).det]
  refine Finset.prod_nbij' (fun c ↦ ((ofLex c).1, OrderDual.ofDual (ofLex c).2))
    (fun p ↦ toLex (p.1, OrderDual.toDual p.2)) ?_ ?_ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) ?_
  · intro c hc
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hc
    exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
      Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩, p.property⟩
  · rintro ⟨a, a'⟩ hp
    obtain ⟨hp, hlt⟩ := Finset.mem_filter.1 hp
    obtain ⟨⟨i, -, rfl⟩, ⟨j, -, rfl⟩⟩ :=
      (Finset.mem_product.1 hp).imp Finset.mem_image.1 Finset.mem_image.1
    exact Finset.mem_image.2 ⟨⟨(i, j), hlt⟩, Finset.mem_univ _, rfl⟩
  · intro c hc
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hc
    exact det_toSquareBlock_toMatrix_strictMulLeftRight hg hh p.property

/-- The determinant of `X ↦ u X v` is `1` for block upper unitriangular `u` and `v`. -/
theorem BlockUnitriangular.det_strictMulLeftRight_eq_one (hg : g.BlockUnitriangular b)
    (hh : h.BlockUnitriangular b) :
    LinearMap.det (hg.blockTriangular.strictMulLeftRight hh.blockTriangular) = 1 := by
  simp [BlockTriangular.det_strictMulLeftRight, hg.toSquareBlock_eq_one, hh.toSquareBlock_eq_one]

end MulLeftRight

end Matrix
