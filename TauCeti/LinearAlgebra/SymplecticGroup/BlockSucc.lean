/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SymplecticGroup.Sum
-- Non-public: `Matrix.trace_reindex_self` proves `Matrix.trace_sumBlockSucc`, and
-- `Matrix.submatrix_sumMap_J` and `Matrix.submatrix_sumCongr_mem_symplecticGroup_iff` transport
-- `Matrix.J` and `Matrix.symplecticGroup` along `finSumFinEquiv`.
import TauCeti.LinearAlgebra.Matrix.Trace.Basic
import TauCeti.LinearAlgebra.SymplecticGroup

/-!
# The block embedding of a symplectic group in the next one

The standard symplectic space `R^{2(n+1)}`, with coordinates indexed by `Fin (n + 1) ⊕ Fin (n + 1)`
and form `Matrix.J`, is the orthogonal direct sum of the standard symplectic space `R^{2n}` on
the coordinates `(inl i, inr i)` with `i < n` and the hyperbolic plane spanned by the last pair of
coordinates `(inl (last n), inr (last n))`.  A symplectic matrix of size `2n` therefore becomes one
of size `2(n+1)` by acting on the first summand and fixing the plane pointwise.  This file builds
that **block inclusion** `TauCeti.symplecticBlockSucc : Sp(2n, R) →* Sp(2(n+1), R)`, the step of the
chain `Sp(2, R) ⊂ Sp(4, R) ⊂ ⋯` along which representations of the symplectic groups are
restricted; it is the symplectic counterpart of `TauCeti.orthogonalBlockSucc`.

All results here are the `Fin n`, `Fin 1` specialization of the general symplectic direct sum
`Matrix.symplecticSum` and `SymplecticGroup.sum` from `TauCeti.LinearAlgebra.SymplecticGroup.Sum`,
reindexed along `finSumFinEquiv : Fin n ⊕ Fin 1 ≃ Fin (n + 1)`.  The combined coordinate splitting
is `TauCeti.finSuccSumFinSuccEquiv`; through it, `Matrix.J` is the block-diagonal matrix with
blocks the `Matrix.J` of the two summands (`TauCeti.fromBlocks_J_submatrix_finSuccSumFinSuccEquiv`),
and the extension `Matrix.sumBlockSucc M` of a matrix `M` is `Matrix.symplecticSum M 1` reindexed
along `finSumFinEquiv`.  The image of the inclusion is the pointwise stabilizer of the last
hyperbolic plane (`TauCeti.exists_symplecticBlockSucc_eq_iff_mulVec_single`).

## Main definitions

* `TauCeti.finSuccSumFinSuccEquiv`: the splitting of the coordinates of `R^{2(n+1)}` into those of
  `R^{2n}` and those of the last hyperbolic plane.
* `Matrix.sumBlockSucc`: the extension of a matrix indexed by `Fin n ⊕ Fin n` by the identity on
  the last hyperbolic plane.
* `TauCeti.symplecticBlockSucc`: the induced group homomorphism
  `Matrix.symplecticGroup (Fin n) R →* Matrix.symplecticGroup (Fin (n + 1)) R`.

## Main results

* `TauCeti.fromBlocks_J_submatrix_finSuccSumFinSuccEquiv`: the standard symplectic form of
  `R^{2(n+1)}` is the orthogonal sum of those of `R^{2n}` and of the last hyperbolic plane.
* `Matrix.sumBlockSucc_mem_symplecticGroup_iff`: the extension of a matrix is symplectic exactly
  when the matrix is.
* `TauCeti.symplecticBlockSucc_injective`: the block inclusion is injective.
* `TauCeti.exists_symplecticBlockSucc_eq_iff_mulVec_single`: a symplectic matrix of size
  `2(n+1)` is an extension exactly when it fixes the two last basis vectors.
* `Matrix.trace_sumBlockSucc`: extending a matrix adds `2` to its trace.
-/

public section

universe u

open Matrix

namespace TauCeti

variable (n : ℕ)

/-! ### Splitting the coordinates -/

/-- **The splitting of the coordinates of `R^{2(n+1)}`**: an index `inl i` or `inr i` with
`i < n` is an index of `R^{2n}`, and the two indices `inl (last n)` and `inr (last n)` are those of
the last hyperbolic plane, indexed by `Fin 1 ⊕ Fin 1`. -/
def finSuccSumFinSuccEquiv : Fin (n + 1) ⊕ Fin (n + 1) ≃ (Fin n ⊕ Fin n) ⊕ (Fin 1 ⊕ Fin 1) :=
  (Equiv.sumCongr finSumFinEquiv.symm finSumFinEquiv.symm).trans
    (Equiv.sumSumSumComm (Fin n) (Fin 1) (Fin n) (Fin 1))

@[simp]
theorem finSuccSumFinSuccEquiv_inl_castSucc (i : Fin n) :
    finSuccSumFinSuccEquiv n (Sum.inl i.castSucc) = Sum.inl (Sum.inl i) := by
  simp [finSuccSumFinSuccEquiv]

@[simp]
theorem finSuccSumFinSuccEquiv_inr_castSucc (i : Fin n) :
    finSuccSumFinSuccEquiv n (Sum.inr i.castSucc) = Sum.inl (Sum.inr i) := by
  simp [finSuccSumFinSuccEquiv]

@[simp]
theorem finSuccSumFinSuccEquiv_inl_last :
    finSuccSumFinSuccEquiv n (Sum.inl (Fin.last n)) = Sum.inr (Sum.inl 0) := by
  simp [finSuccSumFinSuccEquiv]

@[simp]
theorem finSuccSumFinSuccEquiv_inr_last :
    finSuccSumFinSuccEquiv n (Sum.inr (Fin.last n)) = Sum.inr (Sum.inr 0) := by
  simp [finSuccSumFinSuccEquiv]

@[simp]
theorem finSuccSumFinSuccEquiv_symm_inl_inl (i : Fin n) :
    (finSuccSumFinSuccEquiv n).symm (Sum.inl (Sum.inl i)) = Sum.inl i.castSucc := by
  rw [Equiv.symm_apply_eq, finSuccSumFinSuccEquiv_inl_castSucc]

@[simp]
theorem finSuccSumFinSuccEquiv_symm_inl_inr (i : Fin n) :
    (finSuccSumFinSuccEquiv n).symm (Sum.inl (Sum.inr i)) = Sum.inr i.castSucc := by
  rw [Equiv.symm_apply_eq, finSuccSumFinSuccEquiv_inr_castSucc]

@[simp]
theorem finSuccSumFinSuccEquiv_symm_inr_inl (i : Fin 1) :
    (finSuccSumFinSuccEquiv n).symm (Sum.inr (Sum.inl i)) = Sum.inl (Fin.last n) := by
  rw [Equiv.symm_apply_eq, finSuccSumFinSuccEquiv_inl_last, Subsingleton.elim i 0]

@[simp]
theorem finSuccSumFinSuccEquiv_symm_inr_inr (i : Fin 1) :
    (finSuccSumFinSuccEquiv n).symm (Sum.inr (Sum.inr i)) = Sum.inr (Fin.last n) := by
  rw [Equiv.symm_apply_eq, finSuccSumFinSuccEquiv_inr_last, Subsingleton.elim i 0]

variable (R : Type u) [CommRing R]

/-- **The standard symplectic form splits along the last hyperbolic plane**: read through
`TauCeti.finSuccSumFinSuccEquiv`, the matrix `Matrix.J` of `R^{2(n+1)}` is block diagonal, with the
`Matrix.J` of `R^{2n}` and the `Matrix.J` of the plane as its blocks. -/
theorem fromBlocks_J_submatrix_finSuccSumFinSuccEquiv :
    (fromBlocks (J (Fin n) R) 0 0 (J (Fin 1) R)).submatrix (finSuccSumFinSuccEquiv n)
        (finSuccSumFinSuccEquiv n) = J (Fin (n + 1)) R := by
  rw [finSuccSumFinSuccEquiv, Equiv.coe_trans, ← submatrix_submatrix, ← symplecticSum_def,
    symplecticSum_J]
  exact submatrix_sumMap_J R finSumFinEquiv.symm.injective

end TauCeti

/-! ### Extending a matrix by the identity on the last hyperbolic plane -/

namespace Matrix

open TauCeti

variable {n : ℕ} {R : Type u}

section ZeroOne

variable [Zero R] [One R]

/-- **The extension of a matrix on `R^{2n}` to `R^{2(n+1)}`** that acts by `M` on the coordinates
`inl i` and `inr i` with `i < n` and by the identity on the two last coordinates: it is
`Matrix.symplecticSum M 1`, reindexed along `finSumFinEquiv`. -/
def sumBlockSucc (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) :
    Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) R :=
  reindex (Equiv.sumCongr finSumFinEquiv finSumFinEquiv)
    (Equiv.sumCongr finSumFinEquiv finSumFinEquiv) (symplecticSum M 1)

theorem sumBlockSucc_def (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) :
    sumBlockSucc M =
      (fromBlocks M 0 0 1).submatrix (finSuccSumFinSuccEquiv n) (finSuccSumFinSuccEquiv n) := by
  rw [sumBlockSucc, symplecticSum_def, reindex_apply, submatrix_submatrix, finSuccSumFinSuccEquiv,
    Equiv.coe_trans, Equiv.sumCongr_symm]

/-- `Matrix.sumBlockSucc M` is `Matrix.symplecticSum M 1` reindexed along `finSumFinEquiv`. -/
theorem sumBlockSucc_eq_reindex_symplecticSum (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) :
    sumBlockSucc M = reindex (Equiv.sumCongr finSumFinEquiv finSumFinEquiv)
      (Equiv.sumCongr finSumFinEquiv finSumFinEquiv) (symplecticSum M 1) :=
  (rfl)

/-- Read through `TauCeti.finSuccSumFinSuccEquiv`, the extension is the block-diagonal matrix with
blocks `M` and `1`. -/
@[simp]
theorem sumBlockSucc_submatrix_symm (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) :
    (sumBlockSucc M).submatrix (finSuccSumFinSuccEquiv n).symm (finSuccSumFinSuccEquiv n).symm =
      fromBlocks M 0 0 1 := by
  simp [sumBlockSucc_def]

@[simp]
theorem sumBlockSucc_one :
    sumBlockSucc (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) = 1 := by
  rw [sumBlockSucc_eq_reindex_symplecticSum, symplecticSum_one, reindex_apply, submatrix_one_equiv]

@[simp]
theorem transpose_sumBlockSucc (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) :
    (sumBlockSucc M)ᵀ = sumBlockSucc Mᵀ := by
  rw [sumBlockSucc_eq_reindex_symplecticSum, sumBlockSucc_eq_reindex_symplecticSum,
    transpose_reindex, symplecticSum_transpose, transpose_one]

theorem sumBlockSucc_injective :
    Function.Injective (sumBlockSucc : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R → _) := by
  intro M N h
  rw [sumBlockSucc_eq_reindex_symplecticSum, sumBlockSucc_eq_reindex_symplecticSum] at h
  exact (symplecticSum_inj.1 ((reindex _ _).injective h)).1

end ZeroOne

/-- On the coordinates of `R^{2n}` the extension acts by `M`. -/
@[simp]
theorem sumBlockSucc_mulVec_symm_inl [NonUnitalNonAssocSemiring R] [One R]
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R)
    (v : Fin (n + 1) ⊕ Fin (n + 1) → R) (x : Fin n ⊕ Fin n) :
    (sumBlockSucc M *ᵥ v) ((finSuccSumFinSuccEquiv n).symm (Sum.inl x)) =
      (M *ᵥ fun y => v ((finSuccSumFinSuccEquiv n).symm (Sum.inl y))) x := by
  simp [sumBlockSucc_def, submatrix_mulVec_equiv, fromBlocks_mulVec, Function.comp_def]

section NonAssocSemiring

variable [NonAssocSemiring R]

theorem sumBlockSucc_mul (M N : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) :
    sumBlockSucc (M * N) = sumBlockSucc M * sumBlockSucc N := by
  rw [sumBlockSucc_eq_reindex_symplecticSum, sumBlockSucc_eq_reindex_symplecticSum,
    sumBlockSucc_eq_reindex_symplecticSum, reindex_apply, reindex_apply, reindex_apply,
    submatrix_mul_equiv, ← symplecticSum_mul, Matrix.mul_one]

/-- On the coordinates of the last hyperbolic plane the extension acts by the identity. -/
@[simp]
theorem sumBlockSucc_mulVec_symm_inr (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R)
    (v : Fin (n + 1) ⊕ Fin (n + 1) → R) (x : Fin 1 ⊕ Fin 1) :
    (sumBlockSucc M *ᵥ v) ((finSuccSumFinSuccEquiv n).symm (Sum.inr x)) =
      v ((finSuccSumFinSuccEquiv n).symm (Sum.inr x)) := by
  simp [sumBlockSucc_def, submatrix_mulVec_equiv, fromBlocks_mulVec, Function.comp_def]

end NonAssocSemiring

/-- Extending a matrix adds the trace `2` of the identity on the last hyperbolic plane. -/
@[simp]
theorem trace_sumBlockSucc [AddCommMonoidWithOne R] (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) :
    (sumBlockSucc M).trace = M.trace + 2 := by
  rw [sumBlockSucc_eq_reindex_symplecticSum, trace_reindex_self, trace_symplecticSum, trace_one]
  simp [one_add_one_eq_two]

/-- **The extension of a matrix is symplectic exactly when the matrix is.** -/
@[simp]
theorem sumBlockSucc_mem_symplecticGroup_iff [CommRing R]
    {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R} :
    sumBlockSucc M ∈ symplecticGroup (Fin (n + 1)) R ↔ M ∈ symplecticGroup (Fin n) R := by
  rw [sumBlockSucc_eq_reindex_symplecticSum, reindex_apply, Equiv.sumCongr_symm,
    submatrix_sumCongr_mem_symplecticGroup_iff, symplecticSum_mem_symplecticGroup_iff,
    and_iff_left (one_mem _)]

end Matrix

namespace TauCeti

variable (n : ℕ) (R : Type u) [CommRing R]

/-- **The symplectic block inclusion** `Sp(2n, R) →* Sp(2(n+1), R)`: a symplectic matrix acts on
the coordinates of `R^{2n}` and the last hyperbolic plane is fixed pointwise.  This is the step of
the chain `Sp(2, R) ⊂ Sp(4, R) ⊂ ⋯` along which representations of the symplectic groups are
restricted, the symplectic counterpart of `TauCeti.orthogonalBlockSucc`. -/
def symplecticBlockSucc :
    symplecticGroup (Fin n) R →* symplecticGroup (Fin (n + 1)) R where
  toFun g := ⟨sumBlockSucc (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R),
    sumBlockSucc_mem_symplecticGroup_iff.mpr g.property⟩
  map_one' := Subtype.ext sumBlockSucc_one
  map_mul' _ _ := Subtype.ext (sumBlockSucc_mul _ _)

/-- The symplectic block inclusion has the extended matrix as its underlying matrix. -/
@[simp]
theorem coe_symplecticBlockSucc (g : symplecticGroup (Fin n) R) :
    (symplecticBlockSucc n R g : Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) R) =
      sumBlockSucc (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) :=
  (rfl)

/-- The symplectic block inclusion is injective, so the chain `Sp(2, R) ⊂ Sp(4, R) ⊂ ⋯` is a chain
of subgroups. -/
theorem symplecticBlockSucc_injective : Function.Injective (symplecticBlockSucc n R) :=
  fun _ _ hgh => Subtype.ext (sumBlockSucc_injective (congrArg Subtype.val hgh))

/-- **The image of the symplectic block inclusion is the pointwise stabilizer of the last
hyperbolic plane**: a symplectic matrix of size `2(n+1)` lies in the image exactly when it fixes
the two last standard basis vectors. -/
theorem exists_symplecticBlockSucc_eq_iff_mulVec_single (g : symplecticGroup (Fin (n + 1)) R) :
    (∃ h : symplecticGroup (Fin n) R, symplecticBlockSucc n R h = g) ↔
      (g : Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) R) *ᵥ
          Pi.single (Sum.inl (Fin.last n)) 1 = Pi.single (Sum.inl (Fin.last n)) 1 ∧
        (g : Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) R) *ᵥ
          Pi.single (Sum.inr (Fin.last n)) 1 = Pi.single (Sum.inr (Fin.last n)) 1 := by
  set e := Equiv.sumCongr (finSumFinEquiv (m := n) (n := 1)) finSumFinEquiv
  let g' : symplecticGroup (Fin n ⊕ Fin 1) R :=
    ⟨reindex e.symm e.symm (g : Matrix _ _ R), by simp [e]⟩
  have hiff : (∃ h : symplecticGroup (Fin n) R, symplecticBlockSucc n R h = g) ↔
      ∃ h : symplecticGroup (Fin n) R, SymplecticGroup.sum (h, 1) = g' :=
    exists_congr fun h ↦ by
      simp only [Subtype.ext_iff, coe_symplecticBlockSucc, sumBlockSucc_eq_reindex_symplecticSum,
        SymplecticGroup.coe_sum, Submonoid.coe_one, g', ← reindex_symm]
      exact (reindex e e).eq_symm_apply.symm
  rw [hiff, SymplecticGroup.exists_sum_one_eq_iff_mulVec_single]
  have hsingle (z : Fin 1 ⊕ Fin 1) :
      ((g' : Matrix ((Fin n ⊕ Fin 1) ⊕ (Fin n ⊕ Fin 1)) ((Fin n ⊕ Fin 1) ⊕ (Fin n ⊕ Fin 1)) R) *ᵥ
            Pi.single (Sum.map Sum.inr Sum.inr z) 1 =
          Pi.single (Sum.map Sum.inr Sum.inr z) 1) ↔
        (g : Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) R) *ᵥ
            Pi.single (e (Sum.map Sum.inr Sum.inr z)) 1 =
          Pi.single (e (Sum.map Sum.inr Sum.inr z)) 1 := by
    have hcomp : Pi.single (Sum.map Sum.inr Sum.inr z) (1 : R) =
        (Pi.single (e (Sum.map Sum.inr Sum.inr z)) (1 : R)) ∘ e := by
      ext x
      simp [Pi.single_apply, e.injective.eq_iff]
    rw [hcomp]
    simp only [g', reindex_apply, Equiv.symm_symm, submatrix_mulVec_equiv, Function.comp_assoc,
      Equiv.self_comp_symm, Function.comp_id]
    exact ⟨fun h ↦ funext fun x ↦ by simpa using congrFun h (e.symm x),
      fun h ↦ funext fun x ↦ congrFun h (e x)⟩
  have hlast : Fin.natAdd n (0 : Fin 1) = Fin.last n := by ext; simp
  simp only [hsingle, Sum.forall, Fin.forall_fin_one, e, Equiv.sumCongr_apply, Sum.map_inl,
    Sum.map_inr, finSumFinEquiv_apply_right, hlast]

end TauCeti
