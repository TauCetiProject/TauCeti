/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.LinearAlgebra.Matrix.Control.Reachable
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Diagonal
import TauCeti.Data.Matrix.Block
import TauCeti.LinearAlgebra.Matrix.Charpoly.Companion
import TauCeti.LinearAlgebra.Matrix.Control.Pole.Placement
import TauCeti.LinearAlgebra.Matrix.Control.Similarity

/-!
# Bordered matrices up to conjugation by the smaller general linear group

A square matrix `x` indexed by `ι ⊕ Unit` is its leading block `x.toBlocks₁₁` bordered by one row
and one column. The group `GL ι R` acts on these matrices by conjugation through
`h ↦ diag(h, 1)` (`Matrix.ggpBlock`), which fixes the last standard basis vector
`e = Pi.single (Sum.inr ()) 1`. This is the action in the standard model of the unitary
Gan–Gross–Prasad pair. The characteristic polynomials of `x` and of `x.toBlocks₁₁` are invariant.

Over every commutative ring this file shows the following.

* The two invariants take all values: monic polynomials `p` and `q` of the right degrees are the
  characteristic polynomials of some `x` and its leading block
  (`Matrix.exists_charpoly_eq_and_charpoly_toBlocks₁₁_eq`).
* When `e` is a cyclic vector of `x`, that is when the pair `(x, e)` is controllable, they are the
  only invariants: two such matrices with the same invariants are conjugate by `ggpBlock h` for
  exactly one `h` (`Matrix.existsUnique_ggpBlock_mul_mul_ggpBlock_inv_eq`).

Both rest on the fact that `e` is cyclic for `x` exactly when the upper right column is cyclic for
the leading block (`Matrix.isControllable_single_inr_iff`), and on pole placement: changing the
last row of `x` changes neither the leading block nor this column, and the last row is determined
by the characteristic polynomial of `x`.

## Main definitions

* `Matrix.ggpBlock`: the embedding `h ↦ diag(h, 1)`.

## References

* P. D. Nelson, A. Venkatesh, *The orbit method and analysis of automorphic forms*, Acta Math.
  **226** (2021), 1–209: §14, Theorem 14.5 and Lemma 14.6.
-/

public section

open Module Polynomial

namespace Matrix

variable {R ι : Type*}

section GGPBlock

/-- The embedding `h ↦ diag(h, 1)` of the endomorphisms of `R^ι` into those of `R^ι ⊕ R`. The
matrix `ggpBlock h` acts by `h` on `R^ι` and fixes the last standard basis vector. -/
def ggpBlock [Zero R] [One R] (h : Matrix ι ι R) : Matrix (ι ⊕ Unit) (ι ⊕ Unit) R :=
  fromBlocks h 0 0 1

/-- The defining formula of `Matrix.ggpBlock`. -/
theorem ggpBlock_def [Zero R] [One R] (h : Matrix ι ι R) : ggpBlock h = fromBlocks h 0 0 1 :=
  (rfl)

theorem ggpBlock_injective [Zero R] [One R] :
    Function.Injective (ggpBlock : Matrix ι ι R → Matrix (ι ⊕ Unit) (ι ⊕ Unit) R) :=
  fun _ _ h => (fromBlocks_inj.1 h).1

@[simp]
theorem ggpBlock_one [DecidableEq ι] [Zero R] [One R] : ggpBlock (1 : Matrix ι ι R) = 1 :=
  fromBlocks_one

/-- Transposition commutes with `Matrix.ggpBlock`. -/
@[simp]
theorem transpose_ggpBlock [Zero R] [One R] (h : Matrix ι ι R) :
    (ggpBlock h)ᵀ = ggpBlock hᵀ := by
  simp [ggpBlock_def, fromBlocks_transpose]

section Semiring

variable [Fintype ι] [Semiring R]

theorem ggpBlock_mul (h h' : Matrix ι ι R) : ggpBlock (h * h') = ggpBlock h * ggpBlock h' := by
  simp [ggpBlock_def, fromBlocks_multiply]

/-- `ggpBlock h` fixes the last standard basis vector. -/
theorem ggpBlock_mulVec_single_inr [DecidableEq ι] (h : Matrix ι ι R) :
    ggpBlock h *ᵥ Pi.single (Sum.inr ()) 1 = Pi.single (Sum.inr ()) 1 := by
  ext (i | i) <;> simp [ggpBlock_def]

/-- The blocks of a product `diag(h, 1) * x * diag(h', 1)`. -/
theorem ggpBlock_mul_mul_ggpBlock (h h' : Matrix ι ι R) (x : Matrix (ι ⊕ Unit) (ι ⊕ Unit) R) :
    ggpBlock h * x * ggpBlock h' = fromBlocks (h * x.toBlocks₁₁ * h') (h * x.toBlocks₁₂)
      (x.toBlocks₂₁ * h') x.toBlocks₂₂ := by
  conv_lhs => rw [← x.fromBlocks_toBlocks]
  simp [ggpBlock_def, fromBlocks_multiply]

/-- Taking the leading block intertwines the two conjugation actions. -/
@[simp]
theorem toBlocks₁₁_ggpBlock_mul_mul_ggpBlock (h h' : Matrix ι ι R)
    (x : Matrix (ι ⊕ Unit) (ι ⊕ Unit) R) :
    (ggpBlock h * x * ggpBlock h').toBlocks₁₁ = h * x.toBlocks₁₁ * h' := by
  rw [ggpBlock_mul_mul_ggpBlock, toBlocks_fromBlocks₁₁]

end Semiring

section CommRing

variable [Fintype ι] [DecidableEq ι] [CommRing R]

@[simp]
theorem det_ggpBlock (h : Matrix ι ι R) : (ggpBlock h).det = h.det := by
  simp [ggpBlock_def]

/-- On invertible matrices, `Matrix.ggpBlock` is the block diagonal homomorphism
`TauCeti.fromBlocksGL` with second block `1`. -/
theorem coe_fromBlocksGL_one_right (h : GL ι R) :
    (TauCeti.fromBlocksGL (h, (1 : GL Unit R)) : Matrix (ι ⊕ Unit) (ι ⊕ Unit) R) =
      ggpBlock (h : Matrix ι ι R) := by
  simp [ggpBlock_def]

/-- Conjugation by `diag(h, 1)` preserves the characteristic polynomial. The simplifier applies this
before rewriting the coerced inverse. -/
@[simp↓]
theorem charpoly_ggpBlock_mul_mul_ggpBlock_inv (h : GL ι R)
    (x : Matrix (ι ⊕ Unit) (ι ⊕ Unit) R) :
    (ggpBlock (h : Matrix ι ι R) * x * ggpBlock (h⁻¹ : GL ι R)).charpoly = x.charpoly := by
  have hinv : (h⁻¹, (1 : GL Unit R)) = (h, 1)⁻¹ := by simp
  rw [← coe_fromBlocksGL_one_right, ← coe_fromBlocksGL_one_right, hinv, map_inv, coe_units_inv,
    charpoly_units_conj]

end CommRing

end GGPBlock

variable [Fintype ι] [DecidableEq ι] [CommRing R]

/-- The last standard basis vector is a cyclic vector of a bordered matrix if and only if its upper
right column is a cyclic vector of the leading block: for a bordered matrix `x` with last basis
vector `e`, the pair `(x, e)` is controllable if and only if `(x.toBlocks₁₁, x.toBlocks₁₂)` is. -/
theorem isControllable_single_inr_iff (x : Matrix (ι ⊕ Unit) (ι ⊕ Unit) R) :
    IsControllable x (replicateCol Unit (Pi.single (Sum.inr ()) 1)) ↔
      IsControllable x.toBlocks₁₁ x.toBlocks₁₂ := by
  simp only [isControllable_iff]
  constructor <;> intro h
  · -- The vectors whose restriction to `ι` is reachable form an invariant submodule.
    have hle : reachableSubspace x (replicateCol Unit (Pi.single (Sum.inr ()) 1)) ≤
        (reachableSubspace x.toBlocks₁₁ x.toBlocks₁₂).comap (LinearMap.funLeft R R Sum.inl) := by
      refine reachableSubspace_le (fun v => ?_) fun v hv => ?_
      · rw [Submodule.mem_comap]
        convert Submodule.zero_mem _
        ext i
        simp [LinearMap.funLeft, mulVec, dotProduct]
      · have hinl (v : ι ⊕ Unit → R) : LinearMap.funLeft R R Sum.inl v = v ∘ Sum.inl := rfl
        rw [Submodule.mem_comap, hinl] at hv ⊢
        rw [mulVec_comp_inl]
        exact add_mem (mulVec_mem_reachableSubspace_of_mem hv) (mulVec_mem_reachableSubspace _)
    refine eq_top_iff.2 fun w _ => ?_
    simpa [LinearMap.funLeft, Function.comp_def] using
      hle (h ▸ Submodule.mem_top : Sum.elim w 0 ∈ reachableSubspace x _)
  · set V := reachableSubspace x (replicateCol Unit (Pi.single (Sum.inr ()) 1))
    have hinr (c : Unit → R) : Sum.elim (0 : ι → R) c ∈ V := by
      convert mulVec_mem_reachableSubspace (A := x)
        (B := replicateCol Unit (Pi.single (Sum.inr ()) 1)) c
      ext (i | i) <;> simp [mulVec, dotProduct]
    have hadd (v : ι → R) (c : Unit → R) :
        Sum.elim v c = Sum.elim v 0 + Sum.elim (0 : ι → R) c := by
      ext (i | i) <;> simp
    -- Extending by zero sends the reachable subspace of the leading block into `V`.
    let j : (ι → R) →ₗ[R] (ι ⊕ Unit → R) :=
      (LinearEquiv.sumArrowLequivProdArrow ι Unit R R).symm.toLinearMap ∘ₗ LinearMap.inl R _ _
    have hj (v : ι → R) : j v = Sum.elim v 0 := rfl
    -- A vector of `V` may be cut off at its last coordinate.
    have hcut {v : ι ⊕ Unit → R} (hv : v ∈ V) : j (v ∘ Sum.inl) ∈ V := by
      rw [← Sum.elim_comp_inl_inr v, hadd] at hv
      exact (Submodule.add_mem_iff_left _ (hinr _)).1 hv
    have hle : reachableSubspace x.toBlocks₁₁ x.toBlocks₁₂ ≤ V.comap j := by
      refine reachableSubspace_le (fun c => ?_) fun v hv => ?_
      · have h := hcut (mulVec_mem_reachableSubspace_of_mem (hinr c))
        rwa [mulVec_comp_inl, Sum.elim_comp_inl, Sum.elim_comp_inr, mulVec_zero, zero_add] at h
      · have h := hcut (mulVec_mem_reachableSubspace_of_mem hv)
        rwa [mulVec_comp_inl, hj v, Sum.elim_comp_inl, Sum.elim_comp_inr, mulVec_zero,
          add_zero] at h
    refine eq_top_iff.2 fun v _ => ?_
    rw [← Sum.elim_comp_inl_inr v, hadd]
    exact add_mem (hle (h ▸ Submodule.mem_top)) (hinr _)

/-- Every monic polynomial of degree `Fintype.card ι` is the characteristic polynomial of the state
matrix of a controllable single-input pair with states indexed by `ι`. -/
private theorem exists_charpoly_eq_and_isControllable {q : R[X]} (hq : q.Monic)
    (hqd : q.natDegree = Fintype.card ι) :
    ∃ (A : Matrix ι ι R) (b : ι → R),
      A.charpoly = q ∧ IsControllable A (replicateCol Unit b) := by
  -- Take the endomorphism with characteristic polynomial `q` shifting the standard basis.
  let B := (Pi.basisFun R ι).reindex (Fintype.equivFin ι)
  obtain ⟨T, hT, hTB⟩ := B.exists_charpoly_eq_and_apply_basis_eq hq hqd
  have hT' : T.toMatrix'.charpoly = q := by
    rw [← hT, ← LinearMap.charpoly_toMatrix T (Pi.basisFun R ι), LinearMap.toMatrix_eq_toMatrix']
  cases isEmpty_or_nonempty ι with
  | inl _ => exact ⟨T.toMatrix', 0, hT', isControllable_of_isEmpty⟩
  | inr _ =>
    refine ⟨T.toMatrix', B ⟨0, Fintype.card_pos⟩, hT', ?_⟩
    have hpow (k : ℕ) (hk : k < Fintype.card ι) :
        T.toMatrix' ^ k *ᵥ B ⟨0, Fintype.card_pos⟩ = B ⟨k, hk⟩ := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', ← mulVec_mulVec, ih (by omega), LinearMap.toMatrix'_mulVec]
        exact hTB ⟨k, by omega⟩ hk
    rw [isControllable_iff, reachableSubspace_replicateCol, ← B.span_eq]
    exact congrArg _ (congrArg _ (funext fun j => hpow j j.isLt))

/-- **The two characteristic polynomials of a bordered matrix are arbitrary.** Over a commutative
ring, any two monic polynomials `p` and `q` whose degrees are the sizes of a bordered matrix and of
its leading block are the characteristic polynomials of such a matrix and of its leading block. -/
theorem exists_charpoly_eq_and_charpoly_toBlocks₁₁_eq {p q : R[X]} (hp : p.Monic) (hq : q.Monic)
    (hpd : p.natDegree = Fintype.card (ι ⊕ Unit)) (hqd : q.natDegree = Fintype.card ι) :
    ∃ x : Matrix (ι ⊕ Unit) (ι ⊕ Unit) R, x.charpoly = p ∧ x.toBlocks₁₁.charpoly = q := by
  obtain ⟨A, b, hA, hc⟩ : ∃ (A : Matrix ι ι R) (b : ι → R),
      A.charpoly = q ∧ IsControllable A (replicateCol Unit b) :=
    exists_charpoly_eq_and_isControllable hq hqd
  let x₀ : Matrix (ι ⊕ Unit) (ι ⊕ Unit) R := fromBlocks A (replicateCol Unit b) 0 0
  obtain ⟨f, hf, -⟩ := existsUnique_charpoly_add_vecMulVec x₀ (Pi.single (Sum.inr ()) 1)
    ((isControllable_single_inr_iff x₀).2 (by simpa [x₀] using hc)) p hp hpd
  refine ⟨_, hf, ?_⟩
  rw [← hA]
  congr 1
  ext i j
  simp [x₀, toBlocks₁₁, vecMulVec_apply]

/-- **Bordered matrices with a cyclic last basis vector are classified by two characteristic
polynomials.** Let `e` be the last standard basis vector and let `x`, `x'` be bordered matrices such
that the pairs `(x, e)` and `(x', e)` are controllable. If `x` and `x'` have the same characteristic
polynomial, and so do their leading blocks, then exactly one `h` in the smaller general linear
group conjugates `x` to `x'` through `diag(h, 1)`. -/
theorem existsUnique_ggpBlock_mul_mul_ggpBlock_inv_eq {x x' : Matrix (ι ⊕ Unit) (ι ⊕ Unit) R}
    (hx : IsControllable x (replicateCol Unit (Pi.single (Sum.inr ()) 1)))
    (hx' : IsControllable x' (replicateCol Unit (Pi.single (Sum.inr ()) 1)))
    (h : x.charpoly = x'.charpoly) (h₁₁ : x.toBlocks₁₁.charpoly = x'.toBlocks₁₁.charpoly) :
    ∃! g : GL ι R, ggpBlock (g : Matrix ι ι R) * x * ggpBlock (g⁻¹ : GL ι R) = x' := by
  have hcol (x : Matrix (ι ⊕ Unit) (ι ⊕ Unit) R) :
      x.toBlocks₁₂ = replicateCol Unit fun i => x (Sum.inl i) (Sum.inr ()) := by
    ext i j
    simp [toBlocks₁₂]
  obtain ⟨g, ⟨hg, hgb⟩, huniq⟩ := IsControllable.existsUnique_units_conj_eq_and_mulVec_eq
    (hcol x ▸ (isControllable_single_inr_iff x).1 hx)
    (hcol x' ▸ (isControllable_single_inr_iff x').1 hx') h₁₁
  replace hgb : (g : Matrix ι ι R) * x.toBlocks₁₂ = x'.toBlocks₁₂ := by
    rw [hcol x, hcol x', ← hgb, replicateCol_mulVec]
  refine ⟨g, ?_, fun g' hg' => huniq g' ⟨?_, ?_⟩⟩
  · nontriviality R
    -- The conjugate of `x` differs from `x'` by a change of the last row, which is `0` because the
    -- characteristic polynomials agree.
    set y := ggpBlock (g : Matrix ι ι R) * x * ggpBlock (g⁻¹ : GL ι R)
    have hy : x' + vecMulVec (Pi.single (Sum.inr ()) 1) ((y - x') (Sum.inr ())) = y := by
      have hblocks : y = fromBlocks x'.toBlocks₁₁ x'.toBlocks₁₂ y.toBlocks₂₁ y.toBlocks₂₂ := by
        rw [← hg, ← hgb, ← toBlocks₁₁_ggpBlock_mul_mul_ggpBlock]
        conv_lhs => rw [← y.fromBlocks_toBlocks]
        simp [y, ggpBlock_mul_mul_ggpBlock]
      ext (i | i) k
      · conv_rhs => rw [hblocks]
        cases k <;> simp [vecMulVec_apply, toBlocks₁₁, toBlocks₁₂]
      · simp [vecMulVec_apply]
    have hzero := (existsUnique_charpoly_add_vecMulVec x' _ hx' _ x'.charpoly_monic
      (charpoly_natDegree_eq_dim x')).unique (y₁ := (y - x') (Sum.inr ())) (y₂ := 0)
      (by rw [hy, charpoly_ggpBlock_mul_mul_ggpBlock_inv, h]) (by simp)
    exact hy.symm.trans (by rw [hzero, vecMulVec_zero, add_zero])
  · rw [← hg', toBlocks₁₁_ggpBlock_mul_mul_ggpBlock]
  · have hb := congrArg toBlocks₁₂ hg'
    rw [ggpBlock_mul_mul_ggpBlock, toBlocks_fromBlocks₁₂, hcol x, hcol x',
      ← replicateCol_mulVec] at hb
    exact replicateCol_injective hb

end Matrix
