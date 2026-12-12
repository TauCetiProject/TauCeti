/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.TypeA.Morphism
public import TauCeti.LowDimTopology.Bordered.TypeA.TypeDD

/-!
# Homotopy invariance of `M ⊠ N` in the type `DD` structure

Let `M` be a strictly unital type `A` module over `A`, with a basis adapted to the idempotents,
and `N` a type `DD` structure over `A` and `B`. The box tensor product `M ⊠ N` is a type `D`
structure over `B` (`TauCeti.TypeDStructure.typeABoxTypeD`), whose induced module
`B ⊗ (M ⊠ N)` is the box tensor product over the idempotents of the `A∞` module `B ⊗ M` over
`A ⊗ B` with `N`, written in the basis (`TauCeti.TypeDStructure.toBoxRow`). This file proves that
`M ⊠ N` is functorial and homotopy invariant in `N`, when `M` is bounded: a homotopy equivalence of
type `DD` structures induces a homotopy equivalence of type `D` structures over `B`.

* **Matrices of maps of row vectors.** An `R`-linear map `Φ` from the row vectors of `B ⊗ M` on
  the generators of `N` to those on the generators of `N'` has a matrix over `B` on the generators
  `e_x ⊗ y` of `M ⊠ N` and `M ⊠ N'` (`TauCeti.TypeDStructure.boxRowMatrix`): its row at `e_x ⊗ y` is
  the coordinate vector of `Φ (ι_t ⊗ e_x)`, where `ι_t ⊗ e_x` sits at `y` and `t` is the
  `B`-idempotent of `y`. The coefficient matrix of `M ⊠ N` is the matrix of the box tensor
  differential (`TauCeti.TypeDStructure.typeABoxTypeD_coeff_eq_boxRowMatrix`). When `Φ` is
  `B`-linear and preserves the box tensor products over the idempotents, its matrix is a morphism
  of type `D` structures (`TauCeti.TypeDStructure.boxRowMatrix_mem_morphisms`) whose action
  `φ ↦ φ ⬝ boxRowMatrix Φ` on induced modules is `Φ`
  (`TauCeti.TypeDStructure.toBoxRow_continuationMap_boxRowMatrix`).
  So matrices compose as the maps do
  (`TauCeti.TypeDStructure.boxRowMatrix_mul_boxRowMatrix`), and the morphism differential of the
  matrix of `Φ` is the matrix of `∂' ∘ Φ + Φ ∘ ∂`, with `∂` and `∂'` the box tensor differentials
  of `B ⊗ M` (`TauCeti.TypeDStructure.morphismDifferential_boxRowMatrix`).
* **The maps of morphisms.** A morphism `F` of type `DD` structures, a type `D` morphism over
  `A ⊗ B`, induces the map `T_F` of row vectors of `B ⊗ M`
  (`TauCeti.TypeDStructure.typeABoxMap`), which is `B`-linear when `M` is bounded
  (`TauCeti.TypeDStructure.typeABoxMap_lTensor_smul`): every term of `T_F` has an algebra input,
  and the operations of `B ⊗ M` with algebra inputs commute with the left action of `B`. Its
  matrix is the morphism `M ⊠ F` from `M ⊠ N` to `M ⊠ N'`
  (`TauCeti.TypeDStructure.typeABoxTypeDMap`). The identities `∂' ∘ T_F + T_F ∘ ∂ = T_{∂F}` and
  `T_{id} = id` of `TauCeti.LowDimTopology.Bordered.TypeA.Morphism` give `∂(M ⊠ F) = M ⊠ ∂F`
  (`TauCeti.TypeDStructure.morphismDifferential_typeABoxTypeDMap`) and `M ⊠ id = id`
  (`TauCeti.TypeDStructure.typeABoxTypeDMap_idMorphism`). The chain homotopy between `T_G ∘ T_F`
  and `T_{F G}` (`TauCeti.TypeDStructure.typeABoxCompHomotopy`) has the matrix
  `TauCeti.TypeDStructure.typeABoxTypeDCompHomotopy`, a homotopy between
  `(M ⊠ F) * (M ⊠ G)` and `M ⊠ (F * G)`
  (`TauCeti.TypeDStructure.morphismDifferential_typeABoxTypeDCompHomotopy`).
* **Homotopy invariance.** If `F : N → N'` and `G : N' → N` are homomorphisms with
  `∂H = F * G + id`, then `∂(K + M ⊠ H) = (M ⊠ F) * (M ⊠ G) + id` for the composite homotopy
  `K`
  (`TauCeti.TypeDStructure.morphismDifferential_typeABoxTypeDCompHomotopy_add_typeABoxTypeDMap`).
  Together with the same statement for `G * F`, a homotopy equivalence of type `DD` structures
  induces a homotopy equivalence `M ⊠ N ≃ M ⊠ N'` of type `D` structures over `B`.

The boundedness hypothesis is that of the module, the operations `m_{k+1}` of `M` vanishing for
`k ≥ K`; it is the one-sided condition under which `M ⊠ N` is defined for every type `DD`
structure `N`.

## Main definitions

* `TauCeti.TypeDStructure.boxRowMatrix`: the matrix over `B` of a map of row vectors of `B ⊗ M`.
* `TauCeti.TypeDStructure.typeABoxTypeDMap`: the morphism `M ⊠ F` of type `D` structures over `B`
  induced by a morphism `F` of type `DD` structures.
* `TauCeti.TypeDStructure.typeABoxTypeDCompHomotopy`: the homotopy between `(M ⊠ F) * (M ⊠ G)`
  and `M ⊠ (F * G)`.

## Main results

* `TauCeti.TypeDStructure.morphismDifferential_typeABoxTypeDMap`: `∂(M ⊠ F) = M ⊠ ∂F`.
* `TauCeti.TypeDStructure.typeABoxTypeDMap_idMorphism`: `M ⊠ id = id`.
* `TauCeti.TypeDStructure.morphismDifferential_typeABoxTypeDCompHomotopy`: composites are
  preserved up to homotopy.
* `TauCeti.TypeDStructure.morphismDifferential_typeABoxTypeDCompHomotopy_add_typeABoxTypeDMap`:
  homotopy invariance of `M ⊠ N` in the type `DD` structure.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bimodules in bordered Heegaard Floer homology*,
  Geom. Topol. **19** (2015), 525–724, [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), §2.3
  (box tensor products of modules with bimodules, and their homotopy invariance).
* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bordered Heegaard Floer homology*, Mem. Amer.
  Math. Soc. **254** (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687),
  §2.4 (functoriality and homotopy invariance of the box tensor product).
-/

public section

open scoped TensorProduct
open Finset MulOpposite

namespace TauCeti

namespace TypeDStructure

/-! ### Matrices of maps of row vectors -/

section BoxRowMatrix

variable {R A B M : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  [AddCommGroup M] [Module R M] {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {S T : Type*}
  {ιA : S → A} {ιB : T → B} {Y Y' : Type*} [Fintype Y] [Fintype Y'] [DecidableEq Y]
  (N : TypeDDStructure dA dB ιA ιB Y) (N' : TypeDDStructure dA dB ιA ιB Y')
  {X : Type*} (σ : X → S) (bM : Module.Basis X R M)

/-- The **matrix over `B` of a map of row vectors of `B ⊗ M`**, on the generators `e_x ⊗ y` of
`M ⊠ N` and `M ⊠ N'` (`TauCeti.TypeDStructure.boxGenerators`): its row at `e_x ⊗ y` is the
coordinate vector, on the generators of `M ⊠ N'`, of the image under `Φ` of the row vector
`ι_t ⊗ e_x` at `y`, where `t` is the `B`-idempotent of `y`. The coefficient matrix of
`M ⊠ N` is the matrix of the box tensor differential of `B ⊗ M` with `N`
(`TauCeti.TypeDStructure.typeABoxTypeD_coeff_eq_boxRowMatrix`). -/
noncomputable def boxRowMatrix (Φ : (Y → B ⊗[R] M) →ₗ[R] Y' → B ⊗[R] M) :
    Matrix (N.boxGenerators σ) (N'.boxGenerators σ) B :=
  fun p q => N'.ofBoxRow σ bM (Φ (Pi.single p.val.2 (ιB (N.idem p.val.2).2 ⊗ₜ[R] bM p.val.1))) q

/-- The row of the matrix of `Φ` at `e_x ⊗ y` is the coordinate vector of `Φ (ι_t ⊗ e_x)`. -/
theorem boxRowMatrix_row (Φ : (Y → B ⊗[R] M) →ₗ[R] Y' → B ⊗[R] M) (p : N.boxGenerators σ) :
    boxRowMatrix N N' σ bM Φ p =
      N'.ofBoxRow σ bM (Φ (Pi.single p.val.2 (ιB (N.idem p.val.2).2 ⊗ₜ[R] bM p.val.1))) :=
  (rfl)

/-- The entry of the matrix of `Φ` at `(e_x ⊗ y, e_{x'} ⊗ y')` is the coefficient of `e_{x'}` in
the entry at `y'` of `Φ (ι_t ⊗ e_x)`. -/
theorem boxRowMatrix_apply (Φ : (Y → B ⊗[R] M) →ₗ[R] Y' → B ⊗[R] M) (p : N.boxGenerators σ)
    (q : N'.boxGenerators σ) :
    boxRowMatrix N N' σ bM Φ p q = (Algebra.TensorProduct.basis B bM).repr
      (Φ (Pi.single p.val.2 (ιB (N.idem p.val.2).2 ⊗ₜ[R] bM p.val.1)) q.val.2) q.val.1 := by
  rw [boxRowMatrix_row, ofBoxRow_apply]

/-- The matrix of a sum of maps is the sum of their matrices. -/
@[simp]
theorem boxRowMatrix_add (Φ Ψ : (Y → B ⊗[R] M) →ₗ[R] Y' → B ⊗[R] M) :
    boxRowMatrix N N' σ bM (Φ + Ψ) = boxRowMatrix N N' σ bM Φ + boxRowMatrix N N' σ bM Ψ := by
  ext p q
  simp [boxRowMatrix_apply]

end BoxRowMatrix

section BoxRowMatrixLTensor

variable {R A B M : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  [AddCommGroup M] [Module R M] [CharP R 2] {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {S T : Type*}
  {ιA : S → A} {ιB : T → B} {Y Y' Y'' : Type*} [Fintype Y] [Fintype Y'] [Fintype Y'']
  [DecidableEq Y] {N : TypeDDStructure dA dB ιA ιB Y} {N' : TypeDDStructure dA dB ιA ιB Y'}
  {N'' : TypeDDStructure dA dB ιA ιB Y''} [DecidableEq S] {X : Type*}
  {σ : X → S} {bM : Module.Basis X R M} (hB : IsUngradedDGAlgebra dB)
  {Mm : UngradedAInfinityRightModule dA M}
  (hidemB : ∀ t, IsIdempotentElem (ιB t))
  (hbM : ∀ x s, Mm.act 1 (fun _ => ιA s) (bM x) = if σ x = s then bM x else 0)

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

variable {Φ : (Y → B ⊗[R] M) →ₗ[R] Y' → B ⊗[R] M} (hΦ : ∀ (b : B) ψ, Φ (b • ψ) = b • Φ ψ)
  (hΦ' : ∀ ψ ∈ N.typeABoxTensor (Mm.lTensor hB), Φ ψ ∈ N'.typeABoxTensor (Mm.lTensor hB))

include hidemB hbM hΦ' in
/-- The entries of the matrix of a map preserving the box tensor products over the idempotents are
fixed by right multiplication by the `B`-idempotents of their columns. -/
theorem boxRowMatrix_mul_idem (p : N.boxGenerators σ) (q : N'.boxGenerators σ) :
    boxRowMatrix N N' σ bM Φ p q * ιB (N'.idem q.val.2).2 = boxRowMatrix N N' σ bM Φ p q :=
  ofBoxRow_mul_idem hB hbM (hΦ' _ (single_mem_typeABoxTensor hB hidemB hbM p)) q

omit [CharP R 2] [DecidableEq S] in
include hidemB hΦ in
/-- The entries of the matrix of a `B`-linear map are fixed by left multiplication by the
`B`-idempotents of their rows. -/
theorem idem_mul_boxRowMatrix (p : N.boxGenerators σ) (q : N'.boxGenerators σ) :
    ιB (N.idem p.val.2).2 * boxRowMatrix N N' σ bM Φ p q = boxRowMatrix N N' σ bM Φ p q := by
  have h : (Pi.single p.val.2 (ιB (N.idem p.val.2).2 ⊗ₜ[R] bM p.val.1) : Y → B ⊗[R] M) =
      ιB (N.idem p.val.2).2 • Pi.single p.val.2 (ιB (N.idem p.val.2).2 ⊗ₜ[R] bM p.val.1) := by
    rw [← Pi.single_smul, TensorProduct.smul_tmul', smul_eq_mul, (hidemB _).eq]
  simp only [boxRowMatrix_row]
  conv_rhs => rw [h, hΦ, map_smul, Pi.smul_apply, smul_eq_mul]

variable [Fintype X]

include hidemB hbM hΦ hΦ' in
/-- **The action of the matrix of `Φ` on induced modules is `Φ`.** For a `B`-linear map `Φ`
preserving the box tensor products over the idempotents, and a function `φ` on the generators of
`M ⊠ N` fixed by their `B`-idempotents, the row vector of `φ ⬝ boxRowMatrix Φ` is `Φ` of the row
vector of `φ`. -/
theorem toBoxRow_continuationMap_boxRowMatrix {φ : N.boxGenerators σ → B}
    (hφ : ∀ p, φ p * ιB (N.idem p.val.2).2 = φ p) :
    N'.toBoxRow σ bM (continuationMap R B (boxRowMatrix N N' σ bM Φ) φ) =
      Φ (N.toBoxRow σ bM φ) := by
  classical
  have hφ' : φ = ∑ p, φ p • Pi.single p (ιB (N.idem p.val.2).2) := by
    conv_lhs => rw [← Finset.univ_sum_single φ]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Pi.single_smul, smul_eq_mul, hφ]
  have hc : continuationMap R B (boxRowMatrix N N' σ bM Φ) φ =
      ∑ p, φ p • boxRowMatrix N N' σ bM Φ p := by
    funext q
    refine Eq.trans (continuationMap_apply (R := R) (M := B)
      (boxRowMatrix N N' σ bM Φ : N.boxGenerators σ → N'.boxGenerators σ → B) φ q) ?_
    simp [Finset.sum_apply]
  rw [hc, map_sum]
  conv_rhs => rw [hφ', map_sum, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_smul, map_smul, hΦ, toBoxRow_single, boxRowMatrix_row,
    toBoxRow_ofBoxRow hB hbM (hΦ' _ (single_mem_typeABoxTensor hB hidemB hbM p))]

include hidemB hbM hΦ' in
/-- **The matrix of a composite is the product of the matrices**, for `B`-linear maps preserving
the box tensor products over the idempotents. -/
theorem boxRowMatrix_mul_boxRowMatrix [DecidableEq Y'] {Ψ : (Y' → B ⊗[R] M) →ₗ[R] Y'' → B ⊗[R] M}
    (hΨ : ∀ (b : B) ψ, Ψ (b • ψ) = b • Ψ ψ)
    (hΨ' : ∀ ψ ∈ N'.typeABoxTensor (Mm.lTensor hB), Ψ ψ ∈ N''.typeABoxTensor (Mm.lTensor hB)) :
    boxRowMatrix N N' σ bM Φ * boxRowMatrix N' N'' σ bM Ψ = boxRowMatrix N N'' σ bM (Ψ ∘ₗ Φ) := by
  funext p
  rw [← ofBoxRow_toBoxRow (N := N'') (σ := σ) (bM := bM)
    ((boxRowMatrix N N' σ bM Φ * boxRowMatrix N' N'' σ bM Ψ) p)]
  have hrow : (boxRowMatrix N N' σ bM Φ * boxRowMatrix N' N'' σ bM Ψ) p =
      continuationMap R B (boxRowMatrix N' N'' σ bM Ψ) (boxRowMatrix N N' σ bM Φ p) := by
    funext q
    refine Eq.trans ?_ (continuationMap_apply (R := R) (M := B)
      (boxRowMatrix N' N'' σ bM Ψ : N'.boxGenerators σ → N''.boxGenerators σ → B) _ q).symm
    simp [Matrix.mul_apply]
  rw [hrow, toBoxRow_continuationMap_boxRowMatrix hB hidemB hbM hΨ hΨ'
      (boxRowMatrix_mul_idem hB hidemB hbM hΦ' p), boxRowMatrix_row,
    toBoxRow_ofBoxRow hB hbM (hΦ' _ (single_mem_typeABoxTensor hB hidemB hbM p)), boxRowMatrix_row,
    LinearMap.comp_apply]

variable [DecidableEq X] (hMm : Mm.IsStrictlyUnital ιA) {hbd : N.LTensorFinite hB Mm}
  (hιA : ∀ s, dA (ιA s) = 0) (hιB : ∀ t, dB (ιB t) = 0)

include hΦ hΦ' in
/-- **The matrix of a `B`-linear map preserving the box tensor products over the idempotents is a
morphism** from `M ⊠ N` to `M ⊠ N'`. -/
theorem boxRowMatrix_mem_morphisms [DecidableEq Y'] {hbd' : N'.LTensorFinite hB Mm} :
    boxRowMatrix N N' σ bM Φ ∈ morphisms (N.typeABoxTypeD hB hMm hbd hιA hidemB hιB hbM)
      (N'.typeABoxTypeD hB hMm hbd' hιA hidemB hιB hbM) :=
  mem_morphisms_iff.2 fun p q => by
    simp only [typeABoxTypeD_idem]
    exact ⟨idem_mul_boxRowMatrix hidemB hΦ p q, boxRowMatrix_mul_idem hB hidemB hbM hΦ' p q⟩

/-- The coefficient matrix of `M ⊠ N` is the matrix of the box tensor differential of `B ⊗ M`
with `N`. -/
theorem typeABoxTypeD_coeff_eq_boxRowMatrix :
    (N.typeABoxTypeD hB hMm hbd hιA hidemB hιB hbM).coeff =
      boxRowMatrix N N σ bM (N.typeABoxDifferential (Mm.lTensor hB)) := by
  ext p q
  rw [typeABoxTypeD_coeff, boxRowMatrix_apply]

include hΦ hΦ' in
/-- **The morphism differential of the matrix of `Φ`** is the matrix of `∂' ∘ Φ + Φ ∘ ∂`, where
`∂` and `∂'` are the box tensor differentials of `B ⊗ M` with `N` and `N'`. -/
theorem morphismDifferential_boxRowMatrix [DecidableEq Y'] {hbd' : N'.LTensorFinite hB Mm} :
    morphismDifferential (N.typeABoxTypeD hB hMm hbd hιA hidemB hιB hbM)
        (N'.typeABoxTypeD hB hMm hbd' hιA hidemB hιB hbM) (boxRowMatrix N N' σ bM Φ) =
      boxRowMatrix N N' σ bM (N'.typeABoxDifferential (Mm.lTensor hB) ∘ₗ Φ +
        Φ ∘ₗ N.typeABoxDifferential (Mm.lTensor hB)) := by
  funext p
  rw [← ofBoxRow_toBoxRow (N := N') (σ := σ) (bM := bM) (morphismDifferential _ _ _ p)]
  -- The row of the matrix of `Φ` lies in the induced module of `M ⊠ N'`; its row vector is
  -- `Φ (ι_t ⊗ e_x)`.
  have hrow : boxRowMatrix N N' σ bM Φ p ∈
      (N'.typeABoxTypeD hB hMm hbd' hιA hidemB hιB hbM).inducedModule :=
    mem_inducedModule_iff.2 fun q => by
      rw [typeABoxTypeD_idem]
      exact boxRowMatrix_mul_idem hB hidemB hbM hΦ' p q
  have hΦg : N'.toBoxRow σ bM (boxRowMatrix N N' σ bM Φ p) =
      Φ (Pi.single p.val.2 (ιB (N.idem p.val.2).2 ⊗ₜ[R] bM p.val.1)) := by
    rw [boxRowMatrix_row,
      toBoxRow_ofBoxRow hB hbM (hΦ' _ (single_mem_typeABoxTensor hB hidemB hbM p))]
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
  have hδ : ((N.typeABoxTypeD hB hMm hbd hιA hidemB hιB hbM).coeff * boxRowMatrix N N' σ bM Φ) p =
      continuationMap R B (boxRowMatrix N N' σ bM Φ)
        ((N.typeABoxTypeD hB hMm hbd hιA hidemB hιB hbM).coeff p) := by
    funext q
    refine Eq.trans ?_ (continuationMap_apply (R := R) (M := B)
      (boxRowMatrix N N' σ bM Φ : N.boxGenerators σ → N'.boxGenerators σ → B) _ q).symm
    simp [Matrix.mul_apply]
  rw [morphismDifferential_row, map_add,
    toBoxRow_boxDifferential_typeABoxTypeD hB hMm hbd' hιA hidemB hιB hbM hrow, hΦg, hδ,
    toBoxRow_continuationMap_boxRowMatrix hB hidemB hbM hΦ hΦ' fun r => by
      simpa only [typeABoxTypeD_idem] using
        (N.typeABoxTypeD hB hMm hbd hιA hidemB hιB hbM).coeff_mul_idem p r,
    hcoeff, toBoxRow_boxDifferential_typeABoxTypeD hB hMm hbd hιA hidemB hιB hbM hgen,
    toBoxRow_single, boxRowMatrix_row, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.comp_apply]

/-- **The matrix of a map fixing the box tensor product over the idempotents is the identity
morphism** of `M ⊠ N`. -/
theorem boxRowMatrix_eq_idMorphism {Φ : (Y → B ⊗[R] M) →ₗ[R] Y → B ⊗[R] M}
    (h : ∀ ψ ∈ N.typeABoxTensor (Mm.lTensor hB), Φ ψ = ψ) :
    boxRowMatrix N N σ bM Φ = (N.typeABoxTypeD hB hMm hbd hιA hidemB hιB hbM).idMorphism := by
  ext p q
  rw [boxRowMatrix_row, h _ (single_mem_typeABoxTensor hB hidemB hbM p), ← toBoxRow_single,
    ofBoxRow_toBoxRow, idMorphism_apply, typeABoxTypeD_idem, Pi.single_apply]
  by_cases hpq : p = q
  · subst hpq
    simp
  · simp [hpq, Ne.symm hpq]

end BoxRowMatrixLTensor

/-! ### The morphisms of `M ⊠ N` induced by morphisms of type `DD` structures -/

section Map

variable {R A B M : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  [AddCommGroup M] [Module R M] [CharP R 2] {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {S T : Type*}
  {ιA : S → A} {ιB : T → B} {Y Y' Y'' : Type*} [Fintype Y] [Fintype Y'] [Fintype Y'']
  [DecidableEq Y] [DecidableEq Y']
  (hB : IsUngradedDGAlgebra dB) (Mm : UngradedAInfinityRightModule dA M)

/-- **The maps induced by morphisms of type `DD` structures are `B`-linear**, for a bounded
module: on the row vectors of `B ⊗ M`, `T_F (b • φ) = b • T_F φ`. Every term of `T_F` has an
algebra input, the entry of `F`, and the operations of `B ⊗ M` with algebra inputs commute with
the left action of `B`. -/
theorem typeABoxMap_lTensor_smul {K : ℕ} (hK : ∀ n, K ≤ n → Mm.act n = 0)
    (N : TypeDDStructure dA dB ιA ιB Y) (N' : TypeDDStructure dA dB ιA ιB Y')
    (F : Matrix Y Y' (A ⊗[R] B)) (b : B) (φ : Y → B ⊗[R] M) :
    typeABoxMap N N' (Mm.lTensor hB) F (b • φ) = b • typeABoxMap N N' (Mm.lTensor hB) F φ := by
  have hK' := Mm.lTensor_act_eq_zero_of_le hB hK
  funext z
  rw [Pi.smul_apply, typeABoxMap_apply_eq_sum_of_act_eq_zero N N' _ F hK',
    typeABoxMap_apply_eq_sum_of_act_eq_zero N N' _ F hK']
  simp only [smul_sum, smul_ite, smul_zero]
  refine sum_congr rfl fun n _ => sum_congr rfl fun l _ => sum_congr rfl fun x _ => ?_
  have hn : n ≠ 0 := l.pos.ne'
  have he : Sum.elim (b • φ) 0 (x 0) = b • Sum.elim φ 0 (x 0) := by
    rcases x 0 with a | a <;> simp
  simp [he, UngradedAInfinityRightModule.lTensor_act_smul, hn]

/-- **The homotopy between composites is `B`-linear**, for a bounded module and a homomorphism
`G`: it is a component of the map induced into the mapping cone of `G`. -/
theorem typeABoxCompHomotopy_lTensor_smul [DecidableEq Y''] {K : ℕ} (hK : ∀ n, K ≤ n → Mm.act n = 0)
    (N : TypeDDStructure dA dB ιA ιB Y) {N' : TypeDDStructure dA dB ιA ιB Y'}
    {N'' : TypeDDStructure dA dB ιA ιB Y''} (F : Matrix Y Y' (A ⊗[R] B))
    {G : Matrix Y' Y'' (A ⊗[R] B)} (hG : G ∈ morphisms N' N'')
    (hG' : morphismDifferential N' N'' G = 0) (b : B) (φ : Y → B ⊗[R] M) :
    typeABoxCompHomotopy N N' N'' (Mm.lTensor hB) F G (b • φ) =
      b • typeABoxCompHomotopy N N' N'' (Mm.lTensor hB) F G φ := by
  funext z
  rw [Pi.smul_apply, typeABoxCompHomotopy_apply_eq_typeABoxMap _ _ _ hG hG',
    typeABoxCompHomotopy_apply_eq_typeABoxMap _ _ _ hG hG', typeABoxMap_lTensor_smul hB Mm hK,
    Pi.smul_apply]

variable {X : Type*} (N : TypeDDStructure dA dB ιA ιB Y) (N' : TypeDDStructure dA dB ιA ιB Y')
  (N'' : TypeDDStructure dA dB ιA ιB Y'') (σ : X → S) (bM : Module.Basis X R M)

/-- **The morphism `M ⊠ F` of type `D` structures over `B`** induced by a morphism `F` of type
`DD` structures from `N` to `N'`: the matrix (`TauCeti.TypeDStructure.boxRowMatrix`) of the map
`T_F` of row vectors of `B ⊗ M` (`TauCeti.TypeDStructure.typeABoxMap`). Its entry at
`(e_x ⊗ y, e_{x'} ⊗ y')` is the coefficient of `e_{x'}` in the sum, over the paths
`y = y₀ → ⋯ → yᵢ` along `δ` and `y'₀ → ⋯ → y'ⱼ = y'` along `δ'`, of
`m_{i+j+2}(ι_t ⊗ e_x, δ, …, δ, F yᵢ y'₀, δ', …, δ')`. For a bounded module it is a morphism from
`M ⊠ N` to `M ⊠ N'` (`TauCeti.TypeDStructure.typeABoxTypeDMap_mem_morphisms`), whose action on
induced modules is `T_F` (`TauCeti.TypeDStructure.toBoxRow_continuationMap_typeABoxTypeDMap`). -/
noncomputable def typeABoxTypeDMap (F : Matrix Y Y' (A ⊗[R] B)) :
    Matrix (N.boxGenerators σ) (N'.boxGenerators σ) B :=
  boxRowMatrix N N' σ bM (typeABoxMap N N' (Mm.lTensor hB) F)

/-- **The homotopy between `(M ⊠ F) * (M ⊠ G)` and `M ⊠ (F * G)`**, for morphisms `F` from `N` to
`N'` and `G` from `N'` to `N''` of type `DD` structures: the matrix of the chain homotopy
`TauCeti.TypeDStructure.typeABoxCompHomotopy` between `T_G ∘ T_F` and `T_{F G}`
(`TauCeti.TypeDStructure.morphismDifferential_typeABoxTypeDCompHomotopy`). -/
noncomputable def typeABoxTypeDCompHomotopy [DecidableEq Y''] (F : Matrix Y Y' (A ⊗[R] B))
    (G : Matrix Y' Y'' (A ⊗[R] B)) : Matrix (N.boxGenerators σ) (N''.boxGenerators σ) B :=
  boxRowMatrix N N'' σ bM (typeABoxCompHomotopy N N' N'' (Mm.lTensor hB) F G)

/-- The entry of `M ⊠ F` at `(e_x ⊗ y, e_{x'} ⊗ y')` is the coefficient of `e_{x'}` in the entry at
`y'` of `T_F (ι_t ⊗ e_x)`. -/
theorem typeABoxTypeDMap_apply (F : Matrix Y Y' (A ⊗[R] B)) (p : N.boxGenerators σ)
    (q : N'.boxGenerators σ) :
    typeABoxTypeDMap hB Mm N N' σ bM F p q = (Algebra.TensorProduct.basis B bM).repr
      (typeABoxMap N N' (Mm.lTensor hB) F
        (Pi.single p.val.2 (ιB (N.idem p.val.2).2 ⊗ₜ[R] bM p.val.1)) q.val.2) q.val.1 :=
  boxRowMatrix_apply N N' σ bM _ p q

variable [DecidableEq S] [Fintype X] [DecidableEq X]

variable {N N' N'' σ bM} {Mm} {K : ℕ} (hK : ∀ n, K ≤ n → Mm.act n = 0)
  (hMm : Mm.IsStrictlyUnital ιA) {hbd : N.LTensorFinite hB Mm} {hbd' : N'.LTensorFinite hB Mm}
  (hιA : ∀ s, dA (ιA s) = 0)
  (hidemB : ∀ t, IsIdempotentElem (ιB t)) (hιB : ∀ t, dB (ιB t) = 0)
  (hbM : ∀ x s, Mm.act 1 (fun _ => ιA s) (bM x) = if σ x = s then bM x else 0)


omit [CharP R 2] [DecidableEq S] in
include hιA hιB in
/-- The idempotents `ιA s ⊗ ιB t` of a type `DD` structure are cycles when the `ιA s` and `ιB t`
are. -/
private theorem tensorDifferential_idem_eq_zero (st : S × T) :
    ungradedTensorDifferential dA dB (ιA st.1 ⊗ₜ[R] ιB st.2) = 0 := by
  simp [ungradedTensorDifferential_tmul, hιA, hιB]

omit [DecidableEq S] in
include hMm hιA hιB in
/-- The map induced by a morphism of type `DD` structures preserves the box tensor products of
`B ⊗ M` over the idempotents. -/
private theorem typeABoxMap_lTensor_mem {F : Matrix Y Y' (A ⊗[R] B)} (hF : F ∈ morphisms N N')
    (ψ : Y → B ⊗[R] M) :
    typeABoxMap N N' (Mm.lTensor hB) F ψ ∈ N'.typeABoxTensor (Mm.lTensor hB) :=
  typeABoxMap_mem_typeABoxTensor (UngradedAInfinityRightModule.IsStrictlyUnital.lTensor Mm hB hMm)
    (tensorDifferential_idem_eq_zero hιA hιB) hF ψ

include hK hMm hιA hιB in
/-- **`M ⊠ F` is a morphism** from `M ⊠ N` to `M ⊠ N'` for a morphism `F` of type `DD` structures
and a bounded module. -/
theorem typeABoxTypeDMap_mem_morphisms {F : Matrix Y Y' (A ⊗[R] B)} (hF : F ∈ morphisms N N') :
    typeABoxTypeDMap hB Mm N N' σ bM F ∈ morphisms (N.typeABoxTypeD hB hMm hbd hιA hidemB hιB hbM)
      (N'.typeABoxTypeD hB hMm hbd' hιA hidemB hιB hbM) :=
  boxRowMatrix_mem_morphisms hB hidemB hbM (typeABoxMap_lTensor_smul hB Mm hK N N' F)
    (fun ψ _ => typeABoxMap_lTensor_mem hB hMm hιA hιB hF ψ) hMm hιA hιB

omit [DecidableEq X] in
include hK hMm hιA hidemB hιB hbM in
/-- **The action of `M ⊠ F` on induced modules is `T_F`**: for a function `φ` on the generators of
`M ⊠ N` fixed by their `B`-idempotents, the row vector of `φ ⬝ (M ⊠ F)` is `T_F` of the row
vector of `φ`. -/
theorem toBoxRow_continuationMap_typeABoxTypeDMap {F : Matrix Y Y' (A ⊗[R] B)}
    (hF : F ∈ morphisms N N') {φ : N.boxGenerators σ → B}
    (hφ : ∀ p, φ p * ιB (N.idem p.val.2).2 = φ p) :
    N'.toBoxRow σ bM (continuationMap R B (typeABoxTypeDMap hB Mm N N' σ bM F) φ) =
      typeABoxMap N N' (Mm.lTensor hB) F (N.toBoxRow σ bM φ) :=
  toBoxRow_continuationMap_boxRowMatrix hB hidemB hbM (typeABoxMap_lTensor_smul hB Mm hK N N' F)
    (fun ψ _ => typeABoxMap_lTensor_mem hB hMm hιA hιB hF ψ) hφ

omit [DecidableEq S] [Fintype X] [DecidableEq X] in
include hK in
/-- **Additivity of `M ⊠ F` in `F`**, for a bounded module. -/
theorem typeABoxTypeDMap_add (F G : Matrix Y Y' (A ⊗[R] B)) :
    typeABoxTypeDMap hB Mm N N' σ bM (F + G) =
      typeABoxTypeDMap hB Mm N N' σ bM F + typeABoxTypeDMap hB Mm N N' σ bM G := by
  simp only [typeABoxTypeDMap, typeABoxMap_add_of_act_eq_zero N N' _
    (Mm.lTensor_act_eq_zero_of_le hB hK), boxRowMatrix_add]

include hK in
/-- **`∂(M ⊠ F) = M ⊠ ∂F`**: the morphism differential of `M ⊠ F` over `B` is the morphism induced
by the morphism differential of `F` over `A ⊗ B`, for a morphism `F` of type `DD` structures and
a bounded module. So homomorphisms of type `DD` structures induce homomorphisms of type `D`
structures over `B`, and homotopies induce homotopies
(`TauCeti.TypeDStructure.morphismDifferential_typeABoxTypeDMap_eq_add`). -/
theorem morphismDifferential_typeABoxTypeDMap {F : Matrix Y Y' (A ⊗[R] B)}
    (hF : F ∈ morphisms N N') :
    morphismDifferential (N.typeABoxTypeD hB hMm hbd hιA hidemB hιB hbM)
        (N'.typeABoxTypeD hB hMm hbd' hιA hidemB hιB hbM) (typeABoxTypeDMap hB Mm N N' σ bM F) =
      typeABoxTypeDMap hB Mm N N' σ bM (morphismDifferential N N' F) := by
  rw [typeABoxTypeDMap, morphismDifferential_boxRowMatrix hB hidemB hbM
    (typeABoxMap_lTensor_smul hB Mm hK N N' F)
    (fun ψ _ => typeABoxMap_lTensor_mem hB hMm hιA hιB hF ψ) hMm hιA hιB, typeABoxTypeDMap]
  congr 1
  exact LinearMap.ext fun φ =>
    typeABoxDifferential_typeABoxMap_of_act_eq_zero N N' _ (Mm.lTensor_act_eq_zero_of_le hB hK) F φ

include hK in
/-- **Homotopic homomorphisms of type `DD` structures induce homotopic homomorphisms** of type `D`
structures over `B`, for a bounded module: if `∂H = F + G`, then `∂(M ⊠ H) = M ⊠ F + M ⊠ G`. -/
theorem morphismDifferential_typeABoxTypeDMap_eq_add {F G H : Matrix Y Y' (A ⊗[R] B)}
    (hH : H ∈ morphisms N N') (hFG : morphismDifferential N N' H = F + G) :
    morphismDifferential (N.typeABoxTypeD hB hMm hbd hιA hidemB hιB hbM)
        (N'.typeABoxTypeD hB hMm hbd' hιA hidemB hιB hbM) (typeABoxTypeDMap hB Mm N N' σ bM H) =
      typeABoxTypeDMap hB Mm N N' σ bM F + typeABoxTypeDMap hB Mm N N' σ bM G := by
  rw [morphismDifferential_typeABoxTypeDMap hB hK hMm hιA hidemB hιB hbM hH, hFG,
    typeABoxTypeDMap_add hB hK]

include hK in
/-- **`M ⊠ id = id`**: the identity morphism of a type `DD` structure induces the identity
morphism of `M ⊠ N`, for a bounded module. -/
theorem typeABoxTypeDMap_idMorphism :
    typeABoxTypeDMap hB Mm N N σ bM N.idMorphism =
      (N.typeABoxTypeD hB hMm hbd hιA hidemB hιB hbM).idMorphism :=
  boxRowMatrix_eq_idMorphism hB hidemB hbM hMm hιA hιB fun _ hψ =>
    typeABoxMap_idMorphism_of_act_eq_zero
      (UngradedAInfinityRightModule.IsStrictlyUnital.lTensor Mm hB hMm)
      (Mm.lTensor_act_eq_zero_of_le hB hK) hψ

omit [DecidableEq X] in
include hK hMm hιA hidemB hιB hbM in
/-- **Composites of the induced morphisms are the matrices of composites of maps**: for morphisms
`F` and `G` of type `DD` structures and a bounded module, `(M ⊠ F) * (M ⊠ G)` is the matrix of
`T_G ∘ T_F`. -/
private theorem typeABoxTypeDMap_mul_typeABoxTypeDMap [DecidableEq Y''] {F : Matrix Y Y' (A ⊗[R] B)}
    {G : Matrix Y' Y'' (A ⊗[R] B)} (hF : F ∈ morphisms N N') (hG : G ∈ morphisms N' N'') :
    typeABoxTypeDMap hB Mm N N' σ bM F * typeABoxTypeDMap hB Mm N' N'' σ bM G =
      boxRowMatrix N N'' σ bM (typeABoxMap N' N'' (Mm.lTensor hB) G ∘ₗ
        typeABoxMap N N' (Mm.lTensor hB) F) :=
  boxRowMatrix_mul_boxRowMatrix hB hidemB hbM
    (fun ψ _ => typeABoxMap_lTensor_mem hB hMm hιA hιB hF ψ)
    (typeABoxMap_lTensor_smul hB Mm hK N' N'' G)
    (fun ψ _ => typeABoxMap_lTensor_mem hB hMm hιA hιB hG ψ)

include hK in
/-- **The homotopy between composites is a morphism** from `M ⊠ N` to `M ⊠ N''`, for a
homomorphism `G` of type `DD` structures and a bounded module. -/
theorem typeABoxTypeDCompHomotopy_mem_morphisms [DecidableEq Y'']
    {hbd'' : N''.LTensorFinite hB Mm} (F : Matrix Y Y' (A ⊗[R] B))
    {G : Matrix Y' Y'' (A ⊗[R] B)} (hG : G ∈ morphisms N' N'')
    (hG' : morphismDifferential N' N'' G = 0) :
    typeABoxTypeDCompHomotopy hB Mm N N' N'' σ bM F G ∈
      morphisms (N.typeABoxTypeD hB hMm hbd hιA hidemB hιB hbM)
        (N''.typeABoxTypeD hB hMm hbd'' hιA hidemB hιB hbM) :=
  boxRowMatrix_mem_morphisms hB hidemB hbM (typeABoxCompHomotopy_lTensor_smul hB Mm hK N F hG hG')
    (fun ψ _ => typeABoxCompHomotopy_mem_typeABoxTensor
      (UngradedAInfinityRightModule.IsStrictlyUnital.lTensor Mm hB hMm)
      (tensorDifferential_idem_eq_zero hιA hιB) F hG ψ) hMm hιA hιB

include hK in
/-- **Composites of homomorphisms of type `DD` structures induce composites up to homotopy**, for
a bounded module: for homomorphisms `F` from `N` to `N'` and `G` from `N'` to `N''`,
`∂K = (M ⊠ F) * (M ⊠ G) + M ⊠ (F * G)` with `K` the homotopy
`TauCeti.TypeDStructure.typeABoxTypeDCompHomotopy`. -/
theorem morphismDifferential_typeABoxTypeDCompHomotopy [DecidableEq Y'']
    {hbd'' : N''.LTensorFinite hB Mm} {F : Matrix Y Y' (A ⊗[R] B)}
    {G : Matrix Y' Y'' (A ⊗[R] B)} (hF : F ∈ morphisms N N')
    (hF' : morphismDifferential N N' F = 0) (hG : G ∈ morphisms N' N'')
    (hG' : morphismDifferential N' N'' G = 0) :
    morphismDifferential (N.typeABoxTypeD hB hMm hbd hιA hidemB hιB hbM)
        (N''.typeABoxTypeD hB hMm hbd'' hιA hidemB hιB hbM)
        (typeABoxTypeDCompHomotopy hB Mm N N' N'' σ bM F G) =
      typeABoxTypeDMap hB Mm N N' σ bM F * typeABoxTypeDMap hB Mm N' N'' σ bM G +
        typeABoxTypeDMap hB Mm N N'' σ bM (F * G) := by
  rw [typeABoxTypeDCompHomotopy, morphismDifferential_boxRowMatrix hB hidemB hbM
    (typeABoxCompHomotopy_lTensor_smul hB Mm hK N F hG hG')
    (fun ψ _ => typeABoxCompHomotopy_mem_typeABoxTensor
      (UngradedAInfinityRightModule.IsStrictlyUnital.lTensor Mm hB hMm)
      (tensorDifferential_idem_eq_zero hιA hιB) F hG ψ) hMm hιA hιB,
    typeABoxTypeDMap_mul_typeABoxTypeDMap hB hK hMm hιA hidemB hιB hbM hF hG, typeABoxTypeDMap,
    ← boxRowMatrix_add]
  congr 1
  exact LinearMap.ext fun φ =>
    (typeABoxMap_typeABoxMap_add_typeABoxMap_mul_of_act_eq_zero N N' N'' _
      (Mm.lTensor_act_eq_zero_of_le hB hK) hF' hG hG' φ).symm

include hK in
/-- **Homotopy invariance of `M ⊠ N` in the type `DD` structure**, for a bounded module. Let `F`
from `N` to `N'` and `G` from `N'` to `N` be homomorphisms of type `DD` structures and `H` a
homotopy between `F * G` and the identity, `∂H = F * G + id`. Then the induced homomorphisms
`M ⊠ F` and `M ⊠ G` of type `D` structures over `B` satisfy
`∂(K + M ⊠ H) = (M ⊠ F) * (M ⊠ G) + id`, where `K` is
`TauCeti.TypeDStructure.typeABoxTypeDCompHomotopy`; it is a morphism
(`TauCeti.TypeDStructure.typeABoxTypeDCompHomotopy_mem_morphisms`), as is `M ⊠ H`
(`TauCeti.TypeDStructure.typeABoxTypeDMap_mem_morphisms`). With the same statement for `G * F`,
a homotopy equivalence of type `DD` structures induces a homotopy equivalence `M ⊠ N ≃ M ⊠ N'`. -/
theorem morphismDifferential_typeABoxTypeDCompHomotopy_add_typeABoxTypeDMap
    {F : Matrix Y Y' (A ⊗[R] B)} {G : Matrix Y' Y (A ⊗[R] B)} {H : Matrix Y Y (A ⊗[R] B)}
    (hF : F ∈ morphisms N N') (hF' : morphismDifferential N N' F = 0) (hG : G ∈ morphisms N' N)
    (hG' : morphismDifferential N' N G = 0) (hH : H ∈ morphisms N N)
    (hFG : morphismDifferential N N H = F * G + N.idMorphism) :
    morphismDifferential (N.typeABoxTypeD hB hMm hbd hιA hidemB hιB hbM)
        (N.typeABoxTypeD hB hMm hbd hιA hidemB hιB hbM)
        (typeABoxTypeDCompHomotopy hB Mm N N' N σ bM F G + typeABoxTypeDMap hB Mm N N σ bM H) =
      typeABoxTypeDMap hB Mm N N' σ bM F * typeABoxTypeDMap hB Mm N' N σ bM G +
        (N.typeABoxTypeD hB hMm hbd hιA hidemB hιB hbM).idMorphism := by
  rw [map_add, morphismDifferential_typeABoxTypeDCompHomotopy hB hK hMm hιA hidemB hιB hbM
      hF hF' hG hG',
    morphismDifferential_typeABoxTypeDMap_eq_add hB hK hMm hιA hidemB hιB hbM hH hFG,
    typeABoxTypeDMap_idMorphism hB hK hMm hιA hidemB hιB hbM, add_assoc,
    ← add_assoc (typeABoxTypeDMap hB Mm N N σ bM (F * G)), add_self_eq_zero_of_charTwo R,
    zero_add]

end Map

end TypeDStructure

end TauCeti
