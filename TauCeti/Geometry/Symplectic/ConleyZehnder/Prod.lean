/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Prod
public import TauCeti.Geometry.Symplectic.ConleyZehnder.FrameChange
public import TauCeti.Geometry.Symplectic.Prod.Basic

import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis.Prod

/-!
# The direct-sum axiom for paths of linear symplectic maps

Let `(V, ω)` and `(W, ω')` be finite-dimensional symplectic vector spaces, and `ω ⊕ ω'` the
direct-sum symplectic form on `V × W` (`TauCeti.SymplecticForm.prod`). Paths `Ψ` of linear maps of
`V` preserving `ω` and `Φ` of linear maps of `W` preserving `ω'` have the product path
`t ↦ Ψ t × Φ t` of linear maps of `V × W` preserving `ω ⊕ ω'`. This file proves the **direct-sum
axiom** of the coordinate-free Conley–Zehnder index (`TauCeti.SymplecticForm.conleyZehnderIndex`):
the index of the product path is the sum of the indices of `Ψ` and `Φ`
(`TauCeti.SymplecticForm.conleyZehnderIndex_prod`). Likewise the Maslov index of the product of two
loops of linear symplectic maps (`TauCeti.SymplecticForm.maslovIndex`) is the sum of their Maslov
indices (`TauCeti.SymplecticForm.maslovIndex_prod`). For instance, the linearized flow of a
Hamiltonian splitting as a sum `H(x, y) = H₁(x) + H₂(y)` along a periodic orbit is such a product.

Both are the direct-sum axioms of the matrix indices
(`TauCeti.GLSymplectic.conleyZehnderIndex_sum`, `TauCeti.GLSymplectic.maslovIndex_sum`) read in a
product basis. If `b` is a symplectic basis of `(V, ω)` indexed by `ι ⊕ ι` and `b'` a symplectic
basis of `(W, ω')` indexed by `κ ⊕ κ`, then the product basis of `V × W`, regrouped by
`Equiv.sumSumSumComm` to be indexed by `(ι ⊕ κ) ⊕ (ι ⊕ κ)`, is a symplectic basis of `ω ⊕ ω'`
(`TauCeti.SymplecticForm.toMatrix_prod_reindex_eq_J`), and in it the matrix of a product map
`A × B` is the symplectic direct sum `Matrix.symplecticSum` of the matrices of `A` and `B`
(`TauCeti.SymplecticForm.toGLSymplectic_prodMap`). The indices may be read in this basis, since
they may be read in any symplectic basis, whatever its index type
(`TauCeti.SymplecticForm.conleyZehnderIndex_eq`, `TauCeti.SymplecticForm.maslovIndex_eq`).

## Main results

* `TauCeti.SymplecticForm.toMatrix_prod_reindex_eq_J`: the regrouped product of symplectic bases
  is a symplectic basis of the direct sum.
* `TauCeti.SymplecticForm.toGLSymplectic_prodMap`: in it, product maps have block-diagonal
  symplectic matrices.
* `TauCeti.SymplecticForm.conleyZehnderIndex_prod`: the direct-sum axiom of the Conley–Zehnder
  index.
* `TauCeti.SymplecticForm.maslovIndex_prod`: the direct-sum axiom of the Maslov index of loops.

## References

* J. Robbin and D. Salamon, *The Maslov index for paths*, Topology **32** (1993), 827–844,
  Section 4 (the product property of the Conley–Zehnder index).
* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, third edition, Oxford Graduate
  Texts in Mathematics 27, Oxford University Press, 2017, Theorem 2.2.12 (the direct-sum axiom of
  the Maslov index of loops).
-/

public section

noncomputable section

open Matrix Module
open scoped unitInterval

namespace TauCeti.SymplecticForm

/-! ### Product bases and product maps -/

section Matrix

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
  (ω : SymplecticForm V) (ω' : SymplecticForm W)
  {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- **The product of symplectic bases.** For symplectic bases `b` of `(V, ω)`, indexed by `ι ⊕ ι`,
and `b'` of `(W, ω')`, indexed by `κ ⊕ κ`, the product basis of `V × W`, regrouped by
`Equiv.sumSumSumComm` to be indexed by `(ι ⊕ κ) ⊕ (ι ⊕ κ)`, is a symplectic basis of the direct sum
`ω ⊕ ω'`. -/
theorem toMatrix_prod_reindex_eq_J {b : Basis (ι ⊕ ι) ℝ V} {b' : Basis (κ ⊕ κ) ℝ W}
    (hb : LinearMap.BilinForm.toMatrix b ω.toBilinForm = J ι ℝ)
    (hb' : LinearMap.BilinForm.toMatrix b' ω'.toBilinForm = J κ ℝ) :
    LinearMap.BilinForm.toMatrix ((b.prod b').reindex (Equiv.sumSumSumComm ι κ ι κ).symm)
      (ω.prod ω').toBilinForm = J (ι ⊕ κ) ℝ := by
  rw [← LinearMap.BilinForm.toMatrix_prod_reindex_sumSumSumComm_eq_J hb hb']
  congr 1
  ext <;> simp

/-- **Matrices of product maps.** In the regrouped product of symplectic bases, the symplectic
matrix of the product `A × B` of linear maps preserving `ω` and `ω'` is the direct sum of their
symplectic matrices. -/
@[simp]
theorem toGLSymplectic_prodMap {b : Basis (ι ⊕ ι) ℝ V} {b' : Basis (κ ⊕ κ) ℝ W}
    (hb : LinearMap.BilinForm.toMatrix b ω.toBilinForm = J ι ℝ)
    (hb' : LinearMap.BilinForm.toMatrix b' ω'.toBilinForm = J κ ℝ) {A : V →ₗ[ℝ] V}
    {B : W →ₗ[ℝ] W} (hA : ∀ u v, ω (A u) (A v) = ω u v) (hB : ∀ u v, ω' (B u) (B v) = ω' u v)
    (h : ∀ u v, ω.prod ω' (A.prodMap B u) (A.prodMap B v) = ω.prod ω' u v) :
    (ω.prod ω').toGLSymplectic (ω.toMatrix_prod_reindex_eq_J ω' hb hb') (A.prodMap B) h =
      GLSymplectic.sum (ω.toGLSymplectic hb A hA, ω'.toGLSymplectic hb' B hB) := by
  have hM : (((ω.prod ω').toGLSymplectic (ω.toMatrix_prod_reindex_eq_J ω' hb hb') (A.prodMap B) h :
      GL ((ι ⊕ κ) ⊕ (ι ⊕ κ)) ℝ) : Matrix ((ι ⊕ κ) ⊕ (ι ⊕ κ)) ((ι ⊕ κ) ⊕ (ι ⊕ κ)) ℝ) =
      symplecticSum ((ω.toGLSymplectic hb A hA : GL (ι ⊕ ι) ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)
        ((ω'.toGLSymplectic hb' B hB : GL (κ ⊕ κ) ℝ) : Matrix (κ ⊕ κ) (κ ⊕ κ) ℝ) := by
    rw [coe_toGLSymplectic, coe_toGLSymplectic, coe_toGLSymplectic]
    ext ((i | i) | (i | i)) ((j | j) | (j | j)) <;>
      simp [LinearMap.toMatrix_apply, symplecticSum_def, Equiv.sumSumSumComm]
  exact Subtype.ext (Units.ext (hM.trans (GLSymplectic.coe_sum _ _).symm))

end Matrix

/-! ### The direct-sum axioms -/

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  (ω : SymplecticForm V) (ω' : SymplecticForm W)

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- The pointwise product of a path of linear maps preserving `ω` and a path of linear maps
preserving `ω'` runs through maps preserving the direct sum `ω ⊕ ω'`. -/
theorem prod_apply_path_prodMap_apply {A B : V →L[ℝ] V} {C D : W →L[ℝ] W} {Ψ : Path A B}
    {Φ : Path C D} (hΨ : ∀ t u v, ω (Ψ t u) (Ψ t v) = ω u v)
    (hΦ : ∀ t u v, ω' (Φ t u) (Φ t v) = ω' u v) (t : I) (u v : V × W) :
    ω.prod ω' ((Ψ.prod Φ).map (ContinuousLinearMap.prodMapL ℝ V V W W).continuous t u)
      ((Ψ.prod Φ).map (ContinuousLinearMap.prodMapL ℝ V V W W).continuous t v) =
      ω.prod ω' u v := by
  rw [Path.map_coe, Function.comp_apply, Path.prod_coe, ContinuousLinearMap.prodMapL_apply]
  simp [hΨ t, hΦ t]

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- The matrices of the product of two paths of linear symplectic maps, in the regrouped product
of symplectic bases, are at each time the direct sums of their matrices. -/
theorem matrixPath_prod_apply {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {b : Basis (ι ⊕ ι) ℝ V} {b' : Basis (κ ⊕ κ) ℝ W}
    (hb : LinearMap.BilinForm.toMatrix b ω.toBilinForm = J ι ℝ)
    (hb' : LinearMap.BilinForm.toMatrix b' ω'.toBilinForm = J κ ℝ) {A B : V →L[ℝ] V}
    {C D : W →L[ℝ] W} (Ψ : Path A B) (Φ : Path C D) (hΨ : ∀ t u v, ω (Ψ t u) (Ψ t v) = ω u v)
    (hΦ : ∀ t u v, ω' (Φ t u) (Φ t v) = ω' u v) (t : I) :
    (ω.prod ω').matrixPath (ω.toMatrix_prod_reindex_eq_J ω' hb hb')
        ((Ψ.prod Φ).map (ContinuousLinearMap.prodMapL ℝ V V W W).continuous)
        (ω.prod_apply_path_prodMap_apply ω' hΨ hΦ) t =
      GLSymplectic.sum (ω.matrixPath hb Ψ hΨ t, ω'.matrixPath hb' Φ hΦ t) := by
  rw [matrixPath_apply, matrixPath_apply, matrixPath_apply]
  exact ω.toGLSymplectic_prodMap ω' hb hb' (hΨ t) (hΦ t) _

/-- **The direct-sum axiom.** The Conley–Zehnder index of the product `t ↦ Ψ t × Φ t` of a path
`Ψ` of linear maps preserving `ω` and a path `Φ` of linear maps preserving `ω'`, a path of linear
maps preserving the direct sum `ω ⊕ ω'`, is the sum of the Conley–Zehnder indices of `Ψ` and
`Φ`. -/
theorem conleyZehnderIndex_prod {A B : V →L[ℝ] V} {C D : W →L[ℝ] W} (Ψ : Path A B)
    (Φ : Path C D) (hΨ : ∀ t u v, ω (Ψ t u) (Ψ t v) = ω u v)
    (hΦ : ∀ t u v, ω' (Φ t u) (Φ t v) = ω' u v) :
    (ω.prod ω').conleyZehnderIndex
        ((Ψ.prod Φ).map (ContinuousLinearMap.prodMapL ℝ V V W W).continuous)
        (ω.prod_apply_path_prodMap_apply ω' hΨ hΦ) =
      ω.conleyZehnderIndex Ψ hΨ + ω'.conleyZehnderIndex Φ hΦ := by
  obtain ⟨m, b, hb⟩ := ω.isAlt.exists_basis_toMatrix_eq_J ω.nondegenerate
  obtain ⟨m', b', hb'⟩ := ω'.isAlt.exists_basis_toMatrix_eq_J ω'.nondegenerate
  rw [(ω.prod ω').conleyZehnderIndex_eq (ω.toMatrix_prod_reindex_eq_J ω' hb hb'),
    ω.conleyZehnderIndex_eq hb, ω'.conleyZehnderIndex_eq hb',
    ← GLSymplectic.conleyZehnderIndex_sum]
  exact GLSymplectic.conleyZehnderIndex_congr _ _ (ω.matrixPath_prod_apply ω' hb hb' Ψ Φ hΨ hΦ)

/-- **The direct-sum axiom for loops.** The Maslov index of the product `t ↦ g t × h t` of a loop
`g` of linear maps preserving `ω` and a loop `h` of linear maps preserving `ω'`, a loop of linear
maps preserving the direct sum `ω ⊕ ω'`, is the sum of the Maslov indices of `g` and `h`. -/
theorem maslovIndex_prod {A : V →L[ℝ] V} {C : W →L[ℝ] W} (g : Path A A) (h : Path C C)
    (hg : ∀ t u v, ω (g t u) (g t v) = ω u v) (hh : ∀ t u v, ω' (h t u) (h t v) = ω' u v) :
    (ω.prod ω').maslovIndex ((g.prod h).map (ContinuousLinearMap.prodMapL ℝ V V W W).continuous)
        (ω.prod_apply_path_prodMap_apply ω' hg hh) =
      ω.maslovIndex g hg + ω'.maslovIndex h hh := by
  obtain ⟨m, b, hb⟩ := ω.isAlt.exists_basis_toMatrix_eq_J ω.nondegenerate
  obtain ⟨m', b', hb'⟩ := ω'.isAlt.exists_basis_toMatrix_eq_J ω'.nondegenerate
  rw [(ω.prod ω').maslovIndex_eq (ω.toMatrix_prod_reindex_eq_J ω' hb hb'),
    ω.maslovIndex_eq hb, ω'.maslovIndex_eq hb', ← neg_add, neg_inj,
    ← GLSymplectic.maslovIndex_sum]
  exact GLSymplectic.maslovIndex_congr _ _ (ω.matrixPath_prod_apply ω' hb hb' g h hg hh)

end TauCeti.SymplecticForm
