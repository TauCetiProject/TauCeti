/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.TypeA.TypeDD

/-!
# Matrices of maps of row vectors of `B ⊗ M`

Let `M` and `M'` be strictly unital type `A` modules over `A`, with bases `(e_x)` and `(e'_{x'})`
adapted to the idempotents, and `N`, `N'` type `DD` structures over `A` and `B`. The induced module
`B ⊗ (M ⊠ N)` of the type `D` structure `M ⊠ N` over `B` (`TauCeti.TypeDStructure.typeABoxTypeD`)
is the box tensor product over the idempotents of the `A∞` module `B ⊗ M` over `A ⊗ B` with `N`,
written in the basis (`TauCeti.TypeDStructure.toBoxRow`). This file writes maps from row vectors of
`B ⊗ M` to row vectors of `B ⊗ M'` as matrices over `B` on the generators `e_x ⊗ y` of `M ⊠ N` and
`e'_{x'} ⊗ y'` of `M' ⊠ N'`. Maps induced by morphisms of type `DD` structures have `M' = M`; maps
induced by morphisms of type `A` modules have `N' = N`.

An `R`-linear map `Φ` from the row vectors of `B ⊗ M` on the generators of `N` to those of `B ⊗ M'`
on the generators of `N'` has the matrix `TauCeti.TypeDStructure.boxRowMatrix`: its row at
`e_x ⊗ y` is the coordinate vector of `Φ (ι_t ⊗ e_x)`, where `ι_t ⊗ e_x` sits at `y` and `t` is the
`B`-idempotent of `y`. The coefficient matrix of `M ⊠ N` is the matrix of the box tensor
differential (`TauCeti.TypeDStructure.typeABoxTypeD_coeff_eq_boxRowMatrix`). When `Φ` is
`B`-linear and preserves the box tensor products over the idempotents, its matrix is a morphism of
type `D` structures from `M ⊠ N` to `M' ⊠ N'`
(`TauCeti.TypeDStructure.boxRowMatrix_mem_morphisms`) whose action `φ ↦ φ ⬝ boxRowMatrix Φ` on
induced modules is `Φ` (`TauCeti.TypeDStructure.toBoxRow_continuationMap_boxRowMatrix`). So
matrices compose as the maps do (`TauCeti.TypeDStructure.boxRowMatrix_mul_boxRowMatrix`), and the
morphism differential of the matrix of `Φ` is the matrix of `∂' ∘ Φ + Φ ∘ ∂`, with `∂` the box
tensor differential of `B ⊗ M` with `N` and `∂'` that of `B ⊗ M'` with `N'`
(`TauCeti.TypeDStructure.morphismDifferential_boxRowMatrix`).

## Main definitions

* `TauCeti.TypeDStructure.boxRowMatrix`: the matrix over `B` of a map from row vectors of `B ⊗ M`
  to row vectors of `B ⊗ M'`.

## Main results

* `TauCeti.TypeDStructure.boxRowMatrix_mem_morphisms`: the matrix of a `B`-linear map preserving
  the box tensor products is a morphism.
* `TauCeti.TypeDStructure.toBoxRow_continuationMap_boxRowMatrix`: its action on induced modules is
  the map.
* `TauCeti.TypeDStructure.boxRowMatrix_mul_boxRowMatrix`: matrices compose as the maps do.
* `TauCeti.TypeDStructure.morphismDifferential_boxRowMatrix`: the morphism differential of the
  matrix of `Φ` is the matrix of `∂' ∘ Φ + Φ ∘ ∂`.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bimodules in bordered Heegaard Floer homology*,
  Geom. Topol. **19** (2015), 525–724, [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), §2.3
  (box tensor products of modules with bimodules).
-/

public section

open scoped TensorProduct
open Finset MulOpposite

namespace TauCeti

namespace TypeDStructure

/-! ### Matrices of maps of row vectors -/

section BoxRowMatrix

variable {R A B M M' : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M'] {dA : A →ₗ[R] A} {dB : B →ₗ[R] B}
  {S T : Type*} {ιA : S → A} {ιB : T → B} {Y Y' : Type*} [Fintype Y] [Fintype Y'] [DecidableEq Y]
  (N : TypeDDStructure dA dB ιA ιB Y) (N' : TypeDDStructure dA dB ιA ιB Y')
  {X X' : Type*} (σ : X → S) (bM : Module.Basis X R M) (σ' : X' → S)
  (bM' : Module.Basis X' R M')

/-- The **matrix over `B` of a map of row vectors**, from those of `B ⊗ M` on the generators of `N`
to those of `B ⊗ M'` on the generators of `N'`, on the generators `e_x ⊗ y` of `M ⊠ N` and
`e'_{x'} ⊗ y'` of `M' ⊠ N'` (`TauCeti.TypeDStructure.boxGenerators`): its row at `e_x ⊗ y` is the
coordinate vector, on the generators of `M' ⊠ N'`, of the image under `Φ` of the row vector
`ι_t ⊗ e_x` at `y`, where `t` is the `B`-idempotent of `y`. The coefficient matrix of
`M ⊠ N` is the matrix of the box tensor differential of `B ⊗ M` with `N`
(`TauCeti.TypeDStructure.typeABoxTypeD_coeff_eq_boxRowMatrix`). -/
noncomputable def boxRowMatrix (Φ : (Y → B ⊗[R] M) →ₗ[R] Y' → B ⊗[R] M') :
    Matrix (N.boxGenerators σ) (N'.boxGenerators σ') B :=
  fun p q => N'.ofBoxRow σ' bM' (Φ (Pi.single p.val.2 (ιB (N.idem p.val.2).2 ⊗ₜ[R] bM p.val.1))) q

/-- The row of the matrix of `Φ` at `e_x ⊗ y` is the coordinate vector of `Φ (ι_t ⊗ e_x)`. -/
theorem boxRowMatrix_row (Φ : (Y → B ⊗[R] M) →ₗ[R] Y' → B ⊗[R] M') (p : N.boxGenerators σ) :
    boxRowMatrix N N' σ bM σ' bM' Φ p =
      N'.ofBoxRow σ' bM' (Φ (Pi.single p.val.2 (ιB (N.idem p.val.2).2 ⊗ₜ[R] bM p.val.1))) :=
  (rfl)

/-- The entry of the matrix of `Φ` at `(e_x ⊗ y, e'_{x'} ⊗ y')` is the coefficient of `e'_{x'}` in
the entry at `y'` of `Φ (ι_t ⊗ e_x)`. -/
theorem boxRowMatrix_apply (Φ : (Y → B ⊗[R] M) →ₗ[R] Y' → B ⊗[R] M') (p : N.boxGenerators σ)
    (q : N'.boxGenerators σ') :
    boxRowMatrix N N' σ bM σ' bM' Φ p q = (Algebra.TensorProduct.basis B bM').repr
      (Φ (Pi.single p.val.2 (ιB (N.idem p.val.2).2 ⊗ₜ[R] bM p.val.1)) q.val.2) q.val.1 := by
  rw [boxRowMatrix_row, ofBoxRow_apply]

/-- The matrix of a sum of maps is the sum of their matrices. -/
@[simp]
theorem boxRowMatrix_add (Φ Ψ : (Y → B ⊗[R] M) →ₗ[R] Y' → B ⊗[R] M') :
    boxRowMatrix N N' σ bM σ' bM' (Φ + Ψ) =
      boxRowMatrix N N' σ bM σ' bM' Φ + boxRowMatrix N N' σ bM σ' bM' Ψ := by
  ext p q
  simp [boxRowMatrix_apply]

/-- The matrix of the zero map is zero. -/
@[simp]
theorem boxRowMatrix_zero :
    boxRowMatrix N N' σ bM σ' bM' (0 : (Y → B ⊗[R] M) →ₗ[R] Y' → B ⊗[R] M') = 0 := by
  ext p q
  simp [boxRowMatrix_apply]

end BoxRowMatrix

section BoxRowMatrixLTensor

variable {R A B M M' M'' : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M'] [AddCommGroup M''] [Module R M'']
  [CharP R 2] {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {S T : Type*}
  {ιA : S → A} {ιB : T → B} {Y Y' Y'' : Type*} [Fintype Y] [Fintype Y'] [Fintype Y'']
  [DecidableEq Y] {N : TypeDDStructure dA dB ιA ιB Y} {N' : TypeDDStructure dA dB ιA ιB Y'}
  {N'' : TypeDDStructure dA dB ιA ιB Y''} [DecidableEq S] {X X' X'' : Type*}
  {σ : X → S} {bM : Module.Basis X R M} {σ' : X' → S} {bM' : Module.Basis X' R M'}
  {σ'' : X'' → S} {bM'' : Module.Basis X'' R M''} (hB : IsUngradedDGAlgebra dB)
  {Mm : UngradedAInfinityRightModule dA M} {Mm' : UngradedAInfinityRightModule dA M'}
  (hidemB : ∀ t, IsIdempotentElem (ιB t))
  (hbM : ∀ x s, Mm.act 1 (fun _ => ιA s) (bM x) = if σ x = s then bM x else 0)
  (hbM' : ∀ x s, Mm'.act 1 (fun _ => ιA s) (bM' x) = if σ' x = s then bM' x else 0)

include hidemB hbM in
/-- The row vector `ι_t ⊗ e_x` at `y`, for the `B`-idempotent `t` of `y`, lies in the box tensor
product over the idempotents. -/
private theorem single_mem_typeABoxTensor (p : N.boxGenerators σ) :
    Pi.single p.val.2 (ιB (N.idem p.val.2).2 ⊗ₜ[R] bM p.val.1) ∈
      N.typeABoxTensor (Mm.lTensor hB) := by
  refine mem_typeABoxTensor_iff.2 fun y => ?_
  by_cases hy : y = p.val.2
  · subst hy
    have h := Mm.lTensor_act_tmul_tmul hB 1 (fun _ => ιA (N.idem p.val.2).1)
      (fun _ => ιB (N.idem p.val.2).2) (ιB (N.idem p.val.2).2) (bM p.val.1)
    simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
      one_ne_zero, ↓reduceIte, add_zero] at h
    simp only [Pi.single_eq_same]
    rw [h, hbM]
    simp [p.property, (hidemB _).eq]
  · simp [hy]

variable {Φ : (Y → B ⊗[R] M) →ₗ[R] Y' → B ⊗[R] M'} (hΦ : ∀ (b : B) ψ, Φ (b • ψ) = b • Φ ψ)
  (hΦ' : ∀ ψ ∈ N.typeABoxTensor (Mm.lTensor hB), Φ ψ ∈ N'.typeABoxTensor (Mm'.lTensor hB))

include hidemB hbM hbM' hΦ' in
/-- The entries of the matrix of a map preserving the box tensor products over the idempotents are
fixed by right multiplication by the `B`-idempotents of their columns. -/
theorem boxRowMatrix_mul_idem (p : N.boxGenerators σ) (q : N'.boxGenerators σ') :
    boxRowMatrix N N' σ bM σ' bM' Φ p q * ιB (N'.idem q.val.2).2 =
      boxRowMatrix N N' σ bM σ' bM' Φ p q :=
  ofBoxRow_mul_idem hB hbM' (hΦ' _ (single_mem_typeABoxTensor hB hidemB hbM p)) q

omit [CharP R 2] [DecidableEq S] in
include hidemB hΦ in
/-- The entries of the matrix of a `B`-linear map are fixed by left multiplication by the
`B`-idempotents of their rows. -/
theorem idem_mul_boxRowMatrix (p : N.boxGenerators σ) (q : N'.boxGenerators σ') :
    ιB (N.idem p.val.2).2 * boxRowMatrix N N' σ bM σ' bM' Φ p q =
      boxRowMatrix N N' σ bM σ' bM' Φ p q := by
  have h : (Pi.single p.val.2 (ιB (N.idem p.val.2).2 ⊗ₜ[R] bM p.val.1) : Y → B ⊗[R] M) =
      ιB (N.idem p.val.2).2 • Pi.single p.val.2 (ιB (N.idem p.val.2).2 ⊗ₜ[R] bM p.val.1) := by
    rw [← Pi.single_smul, TensorProduct.smul_tmul', smul_eq_mul, (hidemB _).eq]
  simp only [boxRowMatrix_row]
  conv_rhs => rw [h, hΦ, map_smul, Pi.smul_apply, smul_eq_mul]

variable [Fintype X] [Fintype X']

omit [Fintype X] in
include hidemB hbM hbM' hΦ' in
/-- The row vector of the row of the matrix of `Φ` at `e_x ⊗ y` is `Φ (ι_t ⊗ e_x)`, for a map
preserving the box tensor products over the idempotents. -/
private theorem toBoxRow_boxRowMatrix_row (p : N.boxGenerators σ) :
    N'.toBoxRow σ' bM' (boxRowMatrix N N' σ bM σ' bM' Φ p) =
      Φ (Pi.single p.val.2 (ιB (N.idem p.val.2).2 ⊗ₜ[R] bM p.val.1)) := by
  rw [boxRowMatrix_row,
    toBoxRow_ofBoxRow hB hbM' (hΦ' _ (single_mem_typeABoxTensor hB hidemB hbM p))]

omit [CharP R 2] [DecidableEq Y] in
/-- A function on the generators of `M ⊠ N` fixed by right multiplication by their
`B`-idempotents is the combination of the idempotent coordinate vectors with its values. -/
private theorem eq_sum_smul_single_idem [DecidableEq (N.boxGenerators σ)]
    {φ : N.boxGenerators σ → B} (hφ : ∀ p, φ p * ιB (N.idem p.val.2).2 = φ p) :
    φ = ∑ p, φ p • Pi.single p (ιB (N.idem p.val.2).2) := by
  conv_lhs => rw [← Finset.univ_sum_single φ]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Pi.single_smul, smul_eq_mul, hφ]

include hidemB hbM hbM' hΦ hΦ' in
/-- **The action of the matrix of `Φ` on induced modules is `Φ`.** For a `B`-linear map `Φ`
preserving the box tensor products over the idempotents, and a function `φ` on the generators of
`M ⊠ N` fixed by their `B`-idempotents, the row vector of `φ ⬝ boxRowMatrix Φ` is `Φ` of the row
vector of `φ`. -/
theorem toBoxRow_continuationMap_boxRowMatrix {φ : N.boxGenerators σ → B}
    (hφ : ∀ p, φ p * ιB (N.idem p.val.2).2 = φ p) :
    N'.toBoxRow σ' bM' (continuationMap R B (boxRowMatrix N N' σ bM σ' bM' Φ) φ) =
      Φ (N.toBoxRow σ bM φ) := by
  classical
  rw [continuationMap_self_eq_vecMul, Matrix.vecMul_eq_sum, map_sum]
  conv_rhs => rw [eq_sum_smul_single_idem hφ, map_sum, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_smul, map_smul, hΦ, toBoxRow_single, toBoxRow_boxRowMatrix_row hB hidemB hbM hbM' hΦ']

omit [Fintype X] in
include hidemB hbM hbM' hΦ' in
/-- **The matrix of a composite is the product of the matrices**, for a `B`-linear map `Φ`
preserving the box tensor products over the idempotents and a `B`-linear map `Ψ`. -/
theorem boxRowMatrix_mul_boxRowMatrix [DecidableEq Y']
    {Ψ : (Y' → B ⊗[R] M') →ₗ[R] Y'' → B ⊗[R] M''} (hΨ : ∀ (b : B) ψ, Ψ (b • ψ) = b • Ψ ψ) :
    boxRowMatrix N N' σ bM σ' bM' Φ * boxRowMatrix N' N'' σ' bM' σ'' bM'' Ψ =
      boxRowMatrix N N'' σ bM σ'' bM'' (Ψ ∘ₗ Φ) := by
  classical
  funext p
  -- The image under `Φ` of `ι_t ⊗ e_x` at `y` is the combination of the generators of `M' ⊠ N'`
  -- with the coefficients of the row of the matrix of `Φ`.
  have hΦp : Φ (Pi.single p.val.2 (ιB (N.idem p.val.2).2 ⊗ₜ[R] bM p.val.1)) =
      ∑ q, boxRowMatrix N N' σ bM σ' bM' Φ p q •
        Pi.single q.val.2 (ιB (N'.idem q.val.2).2 ⊗ₜ[R] bM' q.val.1) := by
    rw [← toBoxRow_boxRowMatrix_row hB hidemB hbM hbM' hΦ' p]
    conv_lhs => rw [eq_sum_smul_single_idem (boxRowMatrix_mul_idem hB hidemB hbM hbM' hΦ' p)]
    simp only [map_sum, map_smul, toBoxRow_single]
  funext r
  rw [boxRowMatrix_row, LinearMap.comp_apply, hΦp, map_sum, map_sum, Matrix.mul_apply,
    Finset.sum_apply]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [hΨ, map_smul, ← boxRowMatrix_row, Pi.smul_apply, smul_eq_mul]

variable [DecidableEq X] [DecidableEq X'] (hMm : Mm.IsStrictlyUnital ιA)
  (hMm' : Mm'.IsStrictlyUnital ιA) {hbd : N.LTensorFinite hB Mm} (hιA : ∀ s, dA (ιA s) = 0)
  (hιB : ∀ t, dB (ιB t) = 0)

include hΦ hΦ' in
/-- **The matrix of a `B`-linear map preserving the box tensor products over the idempotents is a
morphism** from `M ⊠ N` to `M' ⊠ N'`. -/
theorem boxRowMatrix_mem_morphisms [DecidableEq Y'] {hbd' : N'.LTensorFinite hB Mm'} :
    boxRowMatrix N N' σ bM σ' bM' Φ ∈
      morphisms (N.typeABoxTypeD hB hMm hbd hιA hidemB hιB hbM)
        (N'.typeABoxTypeD hB hMm' hbd' hιA hidemB hιB hbM') :=
  mem_morphisms_iff.2 fun p q => by
    simp only [typeABoxTypeD_idem]
    exact ⟨idem_mul_boxRowMatrix hidemB hΦ p q, boxRowMatrix_mul_idem hB hidemB hbM hbM' hΦ' p q⟩

/-- The coefficient matrix of `M ⊠ N` is the matrix of the box tensor differential of `B ⊗ M`
with `N`. -/
theorem typeABoxTypeD_coeff_eq_boxRowMatrix :
    (N.typeABoxTypeD hB hMm hbd hιA hidemB hιB hbM).coeff =
      boxRowMatrix N N σ bM σ bM (N.typeABoxDifferential (Mm.lTensor hB)) := by
  ext p q
  rw [typeABoxTypeD_coeff, boxRowMatrix_apply]

include hΦ hΦ' in
/-- **The morphism differential of the matrix of `Φ`** is the matrix of `∂' ∘ Φ + Φ ∘ ∂`, where
`∂` is the box tensor differential of `B ⊗ M` with `N` and `∂'` that of `B ⊗ M'` with `N'`. -/
theorem morphismDifferential_boxRowMatrix [DecidableEq Y'] {hbd' : N'.LTensorFinite hB Mm'} :
    morphismDifferential (N.typeABoxTypeD hB hMm hbd hιA hidemB hιB hbM)
        (N'.typeABoxTypeD hB hMm' hbd' hιA hidemB hιB hbM') (boxRowMatrix N N' σ bM σ' bM' Φ) =
      boxRowMatrix N N' σ bM σ' bM' (N'.typeABoxDifferential (Mm'.lTensor hB) ∘ₗ Φ +
        Φ ∘ₗ N.typeABoxDifferential (Mm.lTensor hB)) := by
  funext p
  rw [← ofBoxRow_toBoxRow (N := N') (σ := σ') (bM := bM') (morphismDifferential _ _ _ p)]
  -- The row of the matrix of `Φ` lies in the induced module of `M' ⊠ N'`; its row vector is
  -- `Φ (ι_t ⊗ e_x)`.
  have hrow : boxRowMatrix N N' σ bM σ' bM' Φ p ∈
      (N'.typeABoxTypeD hB hMm' hbd' hιA hidemB hιB hbM').inducedModule :=
    mem_inducedModule_iff.2 fun q => by
      rw [typeABoxTypeD_idem]
      exact boxRowMatrix_mul_idem hB hidemB hbM hbM' hΦ' p q
  -- The row of the coefficient matrix of `M ⊠ N` is the box tensor differential of `1 ⊗ e_x ⊗ y`.
  have hgen := ((N.typeABoxTypeD hB hMm hbd hιA hidemB hιB hbM).generator hidemB p).property
  rw [coe_generator, typeABoxTypeD_idem] at hgen
  have hcoeff : (N.typeABoxTypeD hB hMm hbd hιA hidemB hιB hbM).coeff p =
      (N.typeABoxTypeD hB hMm hbd hιA hidemB hιB hbM).boxDifferential dB
        (Pi.single p (ιB (N.idem p.val.2).2)) := by
    have h := (N.typeABoxTypeD hB hMm hbd hιA hidemB hιB hbM).coe_inducedDifferential_generator
      hB hidemB hιB p
    rw [coe_inducedDifferential_apply, coe_generator, typeABoxTypeD_idem] at h
    exact h.symm
  have hδ : ((N.typeABoxTypeD hB hMm hbd hιA hidemB hιB hbM).coeff *
      boxRowMatrix N N' σ bM σ' bM' Φ) p =
      continuationMap R B (boxRowMatrix N N' σ bM σ' bM' Φ)
        ((N.typeABoxTypeD hB hMm hbd hιA hidemB hιB hbM).coeff p) := by
    rw [Matrix.mul_apply_eq_vecMul, continuationMap_self_eq_vecMul]
  rw [morphismDifferential_row, map_add,
    toBoxRow_boxDifferential_typeABoxTypeD hB hMm' hbd' hιA hidemB hιB hbM' hrow,
    toBoxRow_boxRowMatrix_row hB hidemB hbM hbM' hΦ' p, hδ,
    toBoxRow_continuationMap_boxRowMatrix hB hidemB hbM hbM' hΦ hΦ' fun r => by
      simpa only [typeABoxTypeD_idem] using
        (N.typeABoxTypeD hB hMm hbd hιA hidemB hιB hbM).coeff_mul_idem p r,
    hcoeff, toBoxRow_boxDifferential_typeABoxTypeD hB hMm hbd hιA hidemB hιB hbM hgen,
    toBoxRow_single, boxRowMatrix_row, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.comp_apply]

/-- **The matrix of a map fixing the box tensor product over the idempotents is the identity
morphism** of `M ⊠ N`. -/
theorem boxRowMatrix_eq_idMorphism {Φ : (Y → B ⊗[R] M) →ₗ[R] Y → B ⊗[R] M}
    (h : ∀ ψ ∈ N.typeABoxTensor (Mm.lTensor hB), Φ ψ = ψ) :
    boxRowMatrix N N σ bM σ bM Φ = (N.typeABoxTypeD hB hMm hbd hιA hidemB hιB hbM).idMorphism := by
  ext p q
  rw [boxRowMatrix_row, h _ (single_mem_typeABoxTensor hB hidemB hbM p), ← toBoxRow_single,
    ofBoxRow_toBoxRow, idMorphism_apply, typeABoxTypeD_idem, Pi.single_apply]
  by_cases hpq : p = q
  · subst hpq
    simp
  · simp [hpq, Ne.symm hpq]

end BoxRowMatrixLTensor

end TypeDStructure

end TauCeti
