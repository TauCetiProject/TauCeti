/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Diagonal
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Cartan.Exponents
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Kronecker
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary
import TauCeti.RingTheory.DiscreteValuationRing.FractionRing

/-!
# Smith types of sums, tensor products and duals

Over a discrete valuation ring the Cartan exponents of a direct sum form the sorted
concatenation of the two tuples. Tensor products use the sorted pairwise sums, and
the contragredient negates and reverses the tuple. The indexing equivalence in the
sum and product formulas is arbitrary. In particular the Hom matrix has the sorted
pairwise differences, which detect integrality and invertibility over the valuation ring.
-/

public section

open TauCeti

namespace Matrix.GeneralLinearGroup

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] {ϖ : R} {π : Kˣ}
  {m n l : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "D" => Matrix.GeneralLinearGroup.diagonal

/-- The dual map negates the exponents and reverses their order. -/
@[simp]
theorem cartanExponents_inverseTranspose (g : GL (Fin n) K) (i : Fin n) :
    (inverseTranspose g).cartanExponents R i = -g.cartanExponents R i.rev := by
  obtain ⟨ϖ, π, hϖ, hπ⟩ := IsDiscreteValuationRing.exists_irreducible_algebraMap_eq_unit R K
  obtain ⟨x, y, hg⟩ := g.exists_eq_map_mul_diagGL_zpow_cartanExponents_mul_map hϖ hπ
  have hd (d : Fin n → Kˣ) : inverseTranspose (D d) = (D d)⁻¹ := by
    rw [inverseTranspose_diagGL, ← map_inv, Pi.inv_def]
  conv_lhs =>
    rw [hg]
    simp only [map_mul, ← map_inverseTranspose, hd]
  rw [cartanExponents_mul_map_right, cartanExponents_mul_map_left, cartanExponents_inv,
    cartanExponents_diagGL_zpow hϖ hπ g.monotone_cartanExponents]

private theorem cartanExponents_pair
    (e : ι ≃ Fin l) (g : GL (Fin m) K) (h : GL (Fin n) K)
    (f : GL (Fin m) K × GL (Fin n) K →* GL ι K)
    (fr : GL (Fin m) R × GL (Fin n) R →* GL ι R)
    (hmap : ∀ x y, map (algebraMap R K) (fr (x, y)) =
      f (map (algebraMap R K) x, map (algebraMap R K) y))
    (a : ι → ℤ)
    (hd : ∀ u : Kˣ, f (D fun i ↦ u ^ g.cartanExponents R i,
      D fun i ↦ u ^ h.cartanExponents R i) = D fun i ↦ u ^ a i) :
    (reindex K e (f (g, h))).cartanExponents R = (a ∘ e.symm) ∘ Tuple.sort (a ∘ e.symm) := by
  obtain ⟨ϖ, π, hϖ, hπ⟩ := IsDiscreteValuationRing.exists_irreducible_algebraMap_eq_unit R K
  obtain ⟨x, y, hg⟩ := g.exists_eq_map_mul_diagGL_zpow_cartanExponents_mul_map hϖ hπ
  obtain ⟨v, w, hh⟩ := h.exists_eq_map_mul_diagGL_zpow_cartanExponents_mul_map hϖ hπ
  have he : reindex K e (D fun i ↦ π ^ a i) = D fun j ↦ π ^ (a ∘ e.symm) j := by
    apply Units.ext
    rw [reindex_apply, Units.coe_map, coe_diagonal_apply, coe_diagonal_apply,
      MonoidHom.coe_ofClass, MulEquiv.coe_toMulEquiv, Matrix.coe_reindexRingEquiv,
      Matrix.reindex_apply]
    exact Matrix.submatrix_diagonal_equiv (fun i ↦ ((π ^ a i : Kˣ) : K)) e.symm
  conv_lhs =>
    rw [hg, hh, ← Prod.mk_mul_mk, ← Prod.mk_mul_mk]
    simp only [map_mul, ← hmap, hd, reindex_map, he]
  rw [cartanExponents_mul_map_right, cartanExponents_mul_map_left,
    cartanExponents_diagGL_zpow_sort hϖ hπ]

/-- The direct sum has the merged tuple of Smith exponents, sorted in increasing order. -/
theorem cartanExponents_fromBlocksGL (e : Fin m ⊕ Fin n ≃ Fin l)
    (g : GL (Fin m) K) (h : GL (Fin n) K) :
    (reindex K e (fromBlocksGL (g, h))).cartanExponents R =
      let a := Sum.elim (g.cartanExponents R) (h.cartanExponents R) ∘ e.symm
      a ∘ Tuple.sort a := by
  refine cartanExponents_pair e g h fromBlocksGL fromBlocksGL
    (fun x y ↦ (algebraMap R K).map_fromBlocksGL (x, y))
    (Sum.elim (g.cartanExponents R) (h.cartanExponents R)) ?_
  intro u
  apply Units.ext
  simp only [coe_fromBlocksGL, coe_diagonal_apply]
  refine (Matrix.fromBlocks_diagonal
    (fun i ↦ ((u ^ g.cartanExponents R i : Kˣ) : K))
    (fun i ↦ ((u ^ h.cartanExponents R i : Kˣ) : K))).trans ?_
  congr 1
  exact (Sum.comp_elim (fun z : ℤ ↦ ((u ^ z : Kˣ) : K))
    (g.cartanExponents R) (h.cartanExponents R)).symm

/-- The tensor product has the sorted pairwise sums of Smith exponents. -/
theorem cartanExponents_kroneckerHom (e : Fin m × Fin n ≃ Fin l)
    (g : GL (Fin m) K) (h : GL (Fin n) K) :
    (reindex K e (kroneckerHom (g, h))).cartanExponents R =
      let a := fun i ↦ g.cartanExponents R (e.symm i).1 + h.cartanExponents R (e.symm i).2
      a ∘ Tuple.sort a := by
  refine cartanExponents_pair e g h kroneckerHom kroneckerHom
    (fun x y ↦ (algebraMap R K).map_kroneckerHom (x, y))
    (fun i ↦ g.cartanExponents R i.1 + h.cartanExponents R i.2) ?_
  intro u
  apply Units.ext
  simp only [coe_kroneckerHom, coe_diagonal_apply]
  simp_rw [_root_.zpow_add, Units.val_mul]
  exact Matrix.diagonal_kronecker_diagonal
    (fun i ↦ ((u ^ g.cartanExponents R i : Kˣ) : K))
    (fun i ↦ ((u ^ h.cartanExponents R i : Kˣ) : K))

/-- On the internal Hom, the exponents are all target minus source differences. -/
theorem cartanExponents_kroneckerHom_inverseTranspose (e : Fin m × Fin n ≃ Fin l)
    (g : GL (Fin m) K) (h : GL (Fin n) K) :
    (reindex K e (kroneckerHom (g, inverseTranspose h))).cartanExponents R =
      let a := fun i ↦ g.cartanExponents R (e.symm i).1 - h.cartanExponents R (e.symm i).2
      a ∘ Tuple.sort a := by
  let a := fun i ↦ g.cartanExponents R (e.symm i).1 - h.cartanExponents R (e.symm i).2
  let p := e.symm.trans (((Equiv.refl (Fin m)).prodCongr Fin.revPerm).trans e)
  have hp (i : Fin l) : a (p i) =
      g.cartanExponents R (e.symm i).1 + (inverseTranspose h).cartanExponents R (e.symm i).2 := by
    simp [a, p, sub_eq_add_neg]
  rw [cartanExponents_kroneckerHom]
  simpa only [Function.comp_def, hp] using
    Tuple.comp_perm_comp_sort_eq_comp_sort (f := a) (σ := p)

/-- A bound or other predicate holds on every Hom exponent exactly when it holds
on every pairwise difference, independently of the enumeration. -/
theorem forall_cartanExponents_kroneckerHom_inverseTranspose_iff
    (e : Fin m × Fin n ≃ Fin l) (g : GL (Fin m) K) (h : GL (Fin n) K) (p : ℤ → Prop) :
    (∀ i, p ((reindex K e (kroneckerHom (g, inverseTranspose h))).cartanExponents R i)) ↔
      ∀ i j, p (g.cartanExponents R i - h.cartanExponents R j) := by
  rw [cartanExponents_kroneckerHom_inverseTranspose]
  let a := fun i ↦ g.cartanExponents R (e.symm i).1 - h.cartanExponents R (e.symm i).2
  dsimp only [Function.comp_apply]
  exact (((Tuple.sort a).trans e.symm).forall_congr_right
    (q := fun ij ↦ p (g.cartanExponents R ij.1 - h.cartanExponents R ij.2))).trans Prod.forall

/-- The induced Hom matrix is integral exactly when every target exponent is
at least every source exponent. This also covers zero ranks. -/
theorem forall_mem_range_kroneckerHom_inverseTranspose_iff (e : Fin m × Fin n ≃ Fin l)
    (g : GL (Fin m) K) (h : GL (Fin n) K) :
    (∀ i j, (reindex K e (kroneckerHom (g, inverseTranspose h))).val i j ∈
      Set.range (algebraMap R K)) ↔ ∀ i j, h.cartanExponents R j ≤ g.cartanExponents R i := by
  rw [← cartanExponents_nonneg_iff,
    forall_cartanExponents_kroneckerHom_inverseTranspose_iff e g h (0 ≤ ·)]
  simp only [sub_nonneg]

/-- The Hom matrix is invertible over the valuation ring exactly when every target
exponent agrees with every source exponent. In positive ranks this means that the
two tuples are constant with the same value. -/
theorem kroneckerHom_inverseTranspose_mem_range_iff (e : Fin m × Fin n ≃ Fin l)
    (g : GL (Fin m) K) (h : GL (Fin n) K) :
    reindex K e (kroneckerHom (g, inverseTranspose h)) ∈ (map (algebraMap R K)).range ↔
      ∀ i j, g.cartanExponents R i = h.cartanExponents R j := by
  rw [← cartanExponents_eq_zero_iff, funext_iff]
  simp only [Pi.zero_apply]
  rw [forall_cartanExponents_kroneckerHom_inverseTranspose_iff e g h (· = 0)]
  simp only [sub_eq_zero]

end Matrix.GeneralLinearGroup
