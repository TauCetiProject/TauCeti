/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.TypeA.Morphism
public import TauCeti.LowDimTopology.Bordered.TypeA.TypeDD.RowMatrix

/-!
# Homotopy invariance of `M ⊠ N` in the type `DD` structure

Let `M` be a strictly unital type `A` module over `A` with a basis adapted to the idempotents.
Assume the idempotents of `A` and `B` are cycles and the base ring has characteristic two.
For a type `DD` structure `N` over `A` and `B`, the box product `M ⊠ N` is a type `D` structure
over `B` whenever `TauCeti.TypeDStructure.LTensorFinite` holds. A matrix `F` from `N` to `N'`
induces a map `T_F` of row vectors of `B ⊗ M`. Its matrix in the chosen basis is `M ⊠ F`
(`TauCeti.TypeDStructure.typeABoxTypeDMap`).

For `M ⊠ F` to be a morphism it suffices that the target idempotents fix the columns of `F`,
written `F * N'.idMorphism = F`. This holds for every morphism by
`TauCeti.TypeDStructure.mul_idMorphism`. The same condition on `G` suffices for the matrix
of the composite-homotopy operator for `F` and `G` to be a morphism.

The row operators for maps and composite homotopies are `B`-linear even without boundedness.
They are off-diagonal blocks of twisted differentials. The length-zero term stays on the
diagonal, and a twisted differential with infinitely many nonzero terms is zero by convention.
The identity law (`TauCeti.TypeDStructure.typeABoxTypeDMap_idMorphism`) requires only the
finiteness used to form `M ⊠ N`.

When `M` is bounded, so that `m_{k+1} = 0` for all sufficiently large `k`, the operations along
all the block matrices truncate. In this case the box tensor product preserves

* differentials, by `TauCeti.TypeDStructure.morphismDifferential_typeABoxTypeDMap`,
* composites of homomorphisms up to homotopy, by
  `TauCeti.TypeDStructure.morphismDifferential_typeABoxTypeDCompHomotopy`, and
* homotopy equivalences, by applying
  `TauCeti.TypeDStructure.morphismDifferential_typeABoxTypeDCompHomotopy_add_typeABoxTypeDMap`
  to the two composites of a pair of homotopy inverses.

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
open Finset

namespace TauCeti.TypeDStructure

variable {R A B M : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  [AddCommGroup M] [Module R M] [CharP R 2] {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {S T : Type*}
  {ιA : S → A} {ιB : T → B} {Y Y' Y'' : Type*} [Fintype Y] [Fintype Y'] [Fintype Y'']
  [DecidableEq Y] [DecidableEq Y']
  (hB : IsUngradedDGAlgebra dB) (Mm : UngradedAInfinityRightModule dA M)

/-! ### Scalar multiplication on row vectors -/

section Rows

open UngradedAInfinityRightModule

/-- An off-diagonal entry is a finite sum of positive-length terms, possibly the empty sum. -/
private theorem exists_sum_twistedDifferential_inr
    (β : Matrix (Y ⊕ Y') (Y ⊕ Y') (A ⊗[R] B)) :
    ∃ s : Finset ℕ, 0 ∉ s ∧ ∀ (φ : Y → B ⊗[R] M) (z : Y'),
      ((Mm.lTensor hB).matrix (Y ⊕ Y')).twistedDifferential β (Sum.elim φ 0) (.inr z) =
        ∑ n ∈ s, (Mm.lTensor hB).matrixAct (Y ⊕ Y') n (fun _ => β) (Sum.elim φ 0) (.inr z) := by
  by_cases hfin : (Function.support fun n =>
      ((Mm.lTensor hB).matrix (Y ⊕ Y')).act n fun _ => β).Finite
  · refine ⟨hfin.toFinset.erase 0, notMem_erase _ _, fun φ z => ?_⟩
    rw [twistedDifferential_def, finsum_eq_sum _ hfin, LinearMap.sum_apply, Finset.sum_apply]
    -- A length-zero path cannot go from the left summand to the right.
    simp only [matrix_act]
    symm
    apply sum_erase
    simp [matrixAct_zero_apply]
  · refine ⟨∅, notMem_empty _, fun φ z => ?_⟩
    rw [twistedDifferential_def, finsum_of_infinite_support hfin, LinearMap.zero_apply,
      Pi.zero_apply, sum_empty]

/-- The off-diagonal block of a twisted differential commutes with left multiplication by `B`. -/
private theorem twistedDifferential_lTensor_smul_inr
    (β : Matrix (Y ⊕ Y') (Y ⊕ Y') (A ⊗[R] B)) (b : B) (φ : Y → B ⊗[R] M) (z : Y') :
    ((Mm.lTensor hB).matrix (Y ⊕ Y')).twistedDifferential β (Sum.elim (b • φ) 0) (.inr z) =
      b • ((Mm.lTensor hB).matrix (Y ⊕ Y')).twistedDifferential β (Sum.elim φ 0) (.inr z) := by
  obtain ⟨s, hs, hβ⟩ := exists_sum_twistedDifferential_inr hB Mm β
  rw [hβ, hβ, smul_sum]
  refine sum_congr rfl fun n hn => ?_
  have hn' : n ≠ 0 := ne_of_mem_of_not_mem hn hs
  simp only [matrixAct_apply, smul_sum, smul_ite, smul_zero]
  refine sum_congr rfl fun x _ => ?_
  cases x 0 <;> simp [lTensor_act_smul, hn']

/-- The row map `T_F` induced by any matrix `F` commutes with left multiplication by `B`. -/
theorem typeABoxMap_lTensor_smul
    (N : TypeDDStructure dA dB ιA ιB Y) (N' : TypeDDStructure dA dB ιA ιB Y')
    (F : Matrix Y Y' (A ⊗[R] B)) (b : B) (φ : Y → B ⊗[R] M) :
    typeABoxMap N N' (Mm.lTensor hB) F (b • φ) = b • typeABoxMap N N' (Mm.lTensor hB) F φ := by
  funext z
  rw [Pi.smul_apply, typeABoxMap_apply, typeABoxMap_apply, twistedDifferential_lTensor_smul_inr]

/-- The composite-homotopy operator for any matrices `F` and `G` commutes with left multiplication
by `B`. -/
theorem typeABoxCompHomotopy_lTensor_smul [DecidableEq Y'']
    (N : TypeDDStructure dA dB ιA ιB Y) (N' : TypeDDStructure dA dB ιA ιB Y')
    (N'' : TypeDDStructure dA dB ιA ιB Y'') (F : Matrix Y Y' (A ⊗[R] B))
    (G : Matrix Y' Y'' (A ⊗[R] B)) (b : B) (φ : Y → B ⊗[R] M) :
    typeABoxCompHomotopy N N' N'' (Mm.lTensor hB) F G (b • φ) =
      b • typeABoxCompHomotopy N N' N'' (Mm.lTensor hB) F G φ := by
  funext z
  rw [Pi.smul_apply, typeABoxCompHomotopy_apply, typeABoxCompHomotopy_apply,
    twistedDifferential_lTensor_smul_inr]

end Rows

/-! ### Matrices of row operators -/

variable {X : Type*} (N : TypeDDStructure dA dB ιA ιB Y) (N' : TypeDDStructure dA dB ιA ιB Y')
  (N'' : TypeDDStructure dA dB ιA ιB Y'') (σ : X → S) (bM : Module.Basis X R M)

/-- The matrix `M ⊠ F` over `B` of the row map `T_F` (`TauCeti.TypeDStructure.typeABoxMap`).
When the operations along the block matrix with diagonal `δ, δ'` and off-diagonal `F` vanish
from some arity on, the entry at `(e_x ⊗ y, e_{x'} ⊗ y')` is the coefficient of `e_{x'}` in
the sum of
`m_{i+j+2}(ι_t ⊗ e_x, δ, …, δ, F yᵢ y'₀, δ', …, δ')`
over paths `y = y₀ → ⋯ → yᵢ` and `y'₀ → ⋯ → y'ⱼ = y'`, with `t` the `B`-idempotent of `y`.
Otherwise `M ⊠ F` is zero by convention. -/
noncomputable def typeABoxTypeDMap (F : Matrix Y Y' (A ⊗[R] B)) :
    Matrix (N.boxGenerators σ) (N'.boxGenerators σ) B :=
  boxRowMatrix N N' σ bM (typeABoxMap N N' (Mm.lTensor hB) F)

/-- The matrix of the composite-homotopy operator
`TauCeti.TypeDStructure.typeABoxCompHomotopy` of `T_F` and `T_G`. For homomorphisms `F` and `G`
and a bounded module this is a homotopy between `(M ⊠ F) * (M ⊠ G)` and `M ⊠ (F * G)`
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

/-- The entry of the composite homotopy at `(e_x ⊗ y, e_{x''} ⊗ y'')` is the coefficient of
`e_{x''}` in the entry at `y''` of the composite-homotopy operator applied to `ι_t ⊗ e_x`. -/
theorem typeABoxTypeDCompHomotopy_apply [DecidableEq Y''] (F : Matrix Y Y' (A ⊗[R] B))
    (G : Matrix Y' Y'' (A ⊗[R] B)) (p : N.boxGenerators σ) (q : N''.boxGenerators σ) :
    typeABoxTypeDCompHomotopy hB Mm N N' N'' σ bM F G p q =
      (Algebra.TensorProduct.basis B bM).repr (typeABoxCompHomotopy N N' N'' (Mm.lTensor hB) F G
        (Pi.single p.val.2 (ιB (N.idem p.val.2).2 ⊗ₜ[R] bM p.val.1)) q.val.2) q.val.1 :=
  boxRowMatrix_apply N N'' σ bM _ p q

/-- The zero matrix induces the zero matrix. -/
@[simp]
theorem typeABoxTypeDMap_zero : typeABoxTypeDMap hB Mm N N' σ bM 0 = 0 := by
  simp [typeABoxTypeDMap]

variable {N N' N'' σ bM Mm} {K : ℕ} (hK : ∀ n, K ≤ n → Mm.act n = 0)

include hK in
/-- For a bounded module, `M ⊠ F` is additive in `F`. -/
theorem typeABoxTypeDMap_add (F G : Matrix Y Y' (A ⊗[R] B)) :
    typeABoxTypeDMap hB Mm N N' σ bM (F + G) =
      typeABoxTypeDMap hB Mm N N' σ bM F + typeABoxTypeDMap hB Mm N N' σ bM G := by
  simp only [typeABoxTypeDMap, typeABoxMap_add_of_act_eq_zero N N' _
    (Mm.lTensor_act_eq_zero_of_le hB hK), boxRowMatrix_add]

/-! ### Support over the idempotents -/

variable (hMm : Mm.IsStrictlyUnital ιA) (hιA : ∀ s, dA (ιA s) = 0)

section Support

open UngradedAInfinityRightModule

/-- The operations with at least one algebra input are independent of the differential on `B`. -/
private theorem lTensor_act_succ_eq {dB' : B →ₗ[R] B} (hB' : IsUngradedDGAlgebra dB') (n : ℕ) :
    (Mm.lTensor hB).act (n + 1) = (Mm.lTensor hB').act (n + 1) := by
  refine MultilinearMap.ext_tmul (R := R) (ι := Fin (n + 1)) (A := A) (B := B)
    (N := B ⊗[R] M →ₗ[R] B ⊗[R] M) fun a b => ?_
  exact TensorProduct.ext' fun b₀ m => by simp

include hMm hιA

/-- An off-diagonal block lands in the summand specified by a right unit of its column. -/
private theorem act_one_twistedDifferential_inr
    (β : Matrix (Y ⊕ Y') (Y ⊕ Y') (A ⊗[R] B)) (φ : Y → B ⊗[R] M) (z : Y')
    (s : S) (b : B) (hβ : ∀ y, β y (.inr z) * (ιA s ⊗ₜ[R] b) = β y (.inr z)) :
    (Mm.lTensor hB).act 1 (fun _ => ιA s ⊗ₜ[R] b)
        (((Mm.lTensor hB).matrix (Y ⊕ Y')).twistedDifferential β (Sum.elim φ 0) (.inr z)) =
      ((Mm.lTensor hB).matrix (Y ⊕ Y')).twistedDifferential β (Sum.elim φ 0) (.inr z) := by
  -- Use the zero differential on B in positive length so that the right unit is a cycle.
  have h₀ : IsUngradedDGAlgebra (0 : B →ₗ[R] B) := ⟨by simp, by simp⟩
  have hunit := IsStrictlyUnital.lTensor (ιB := id) Mm h₀ hMm
  obtain ⟨u, hu, hsum⟩ := exists_sum_twistedDifferential_inr hB Mm β
  rw [hsum, map_sum]
  refine sum_congr rfl fun n hn => ?_
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_mem_of_not_mem hn hu)
  rw [matrixAct_apply, map_sum]
  refine sum_congr rfl fun x _ => ?_
  split_ifs with hx
  · have he := hβ (x (Fin.last n).castSucc)
    rw [← hx, ← Fin.succ_last] at he
    rw [lTensor_act_succ_eq (Mm := Mm) hB h₀ 0, lTensor_act_succ_eq (Mm := Mm) hB h₀ n]
    have h := hunit.act_one_act (s := (s, b)) (n := n)
      (ungradedTensorDifferential_tmul_eq_zero (hιA s) (LinearMap.zero_apply _))
      (fun i => β (x i.castSucc) (x i.succ)) (Sum.elim φ 0 (x 0))
    simpa only [id_eq, he, Function.update_eq_self] using h
  · exact map_zero _

/-- The row map lands in the box product over the idempotents of its target. -/
private theorem typeABoxMap_lTensor_mem {F : Matrix Y Y' (A ⊗[R] B)}
    (hF : F * N'.idMorphism = F) (ψ : Y → B ⊗[R] M) :
    typeABoxMap N N' (Mm.lTensor hB) F ψ ∈ N'.typeABoxTensor (Mm.lTensor hB) :=
  mem_typeABoxTensor_iff.mpr fun z => by
    rw [typeABoxMap_apply]
    refine act_one_twistedDifferential_inr hB hMm hιA _ _ _ _ _ ?_
    rintro (y | y)
    · simpa only [idMorphism_def, Matrix.mul_diagonal, Matrix.fromBlocks_apply₁₂] using
        congrFun (congrFun hF y) z
    · exact N'.coeff_mul_idem y z

/-- The composite-homotopy operator lands in the box product over the final idempotents. -/
private theorem typeABoxCompHomotopy_lTensor_mem [DecidableEq Y''] (F : Matrix Y Y' (A ⊗[R] B))
    {G : Matrix Y' Y'' (A ⊗[R] B)} (hG : G * N''.idMorphism = G) (ψ : Y → B ⊗[R] M) :
    typeABoxCompHomotopy N N' N'' (Mm.lTensor hB) F G ψ ∈
      N''.typeABoxTensor (Mm.lTensor hB) :=
  mem_typeABoxTensor_iff.mpr fun z => by
    rw [typeABoxCompHomotopy_apply]
    refine act_one_twistedDifferential_inr hB hMm hιA _ _ _ _ _ ?_
    rintro (_ | y | y)
    · exact zero_mul _
    · simpa only [idMorphism_def, Matrix.mul_diagonal, Matrix.fromBlocks_apply₂₂,
        Matrix.fromBlocks_apply₁₂] using congrFun (congrFun hG y) z
    · exact N''.coeff_mul_idem y z

end Support

variable [DecidableEq S] [Fintype X]
  (hidemB : ∀ t, IsIdempotentElem (ιB t)) (hιB : ∀ t, dB (ιB t) = 0)
  (hbM : ∀ x s, Mm.act 1 (fun _ => ιA s) (bM x) = if σ x = s then bM x else 0)

/-! ### Coordinates on the box generators -/

section Coordinates

/-- Multiplication by the induced matrix gives the coordinates of the image under `T_F`. -/
private theorem continuationMap_typeABoxTypeDMap (F : Matrix Y Y' (A ⊗[R] B))
    {φ : N.boxGenerators σ → B} (hφ : ∀ p, φ p * ιB (N.idem p.val.2).2 = φ p) :
    continuationMap R B (typeABoxTypeDMap hB Mm N N' σ bM F) φ =
      N'.ofBoxRow σ bM (typeABoxMap N N' (Mm.lTensor hB) F (N.toBoxRow σ bM φ)) := by
  classical
  rw [continuationMap_self_eq_vecMul, Matrix.vecMul_eq_sum]
  conv_rhs => rw [← univ_sum_single φ, map_sum, map_sum, map_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [typeABoxTypeDMap, boxRowMatrix_row, ← map_smul, ← typeABoxMap_lTensor_smul,
    ← Pi.single_smul, TensorProduct.smul_tmul', smul_eq_mul, hφ, toBoxRow_single]

include hMm hιA hbM

/-- On rows fixed by their `B`-idempotents, multiplication by `M ⊠ F` acts by `T_F` when the
target idempotents fix the columns of `F`. -/
theorem toBoxRow_continuationMap_typeABoxTypeDMap {F : Matrix Y Y' (A ⊗[R] B)}
    (hF : F * N'.idMorphism = F) {φ : N.boxGenerators σ → B}
    (hφ : ∀ p, φ p * ιB (N.idem p.val.2).2 = φ p) :
    N'.toBoxRow σ bM (continuationMap R B (typeABoxTypeDMap hB Mm N N' σ bM F) φ) =
      typeABoxMap N N' (Mm.lTensor hB) F (N.toBoxRow σ bM φ) := by
  rw [continuationMap_typeABoxTypeDMap hB F hφ,
    toBoxRow_ofBoxRow hB hbM (typeABoxMap_lTensor_mem hB hMm hιA hF _)]

/-- The product of induced matrices represents the composite of the row maps when the intermediate
idempotents fix the columns of `F`. -/
private theorem typeABoxTypeDMap_mul_typeABoxTypeDMap [DecidableEq Y''] {F : Matrix Y Y' (A ⊗[R] B)}
    (G : Matrix Y' Y'' (A ⊗[R] B)) (hF : F * N'.idMorphism = F) :
    typeABoxTypeDMap hB Mm N N' σ bM F * typeABoxTypeDMap hB Mm N' N'' σ bM G =
      boxRowMatrix N N'' σ bM (typeABoxMap N' N'' (Mm.lTensor hB) G ∘ₗ
        typeABoxMap N N' (Mm.lTensor hB) F) := by
  funext p
  rw [typeABoxTypeDMap, Matrix.mul_apply_eq_vecMul, ← continuationMap_self_eq_vecMul (R := R),
    boxRowMatrix_row]
  have hψ := typeABoxMap_lTensor_mem (N := N) hB hMm hιA hF
    (Pi.single p.val.2 (ιB (N.idem p.val.2).2 ⊗ₜ[R] bM p.val.1))
  rw [continuationMap_typeABoxTypeDMap hB G (ofBoxRow_mul_idem hB hbM hψ),
    toBoxRow_ofBoxRow hB hbM hψ, boxRowMatrix_row, LinearMap.comp_apply]

end Coordinates

/-! ### Morphisms and identities for finite box products -/

variable [DecidableEq X]

section Finite

variable {hbd : N.LTensorFinite hB Mm} {hbd' : N'.LTensorFinite hB Mm}

/-- When both box products are defined and the target idempotents fix the columns of `F`,
`M ⊠ F` is a morphism from `M ⊠ N` to `M ⊠ N'`. -/
theorem typeABoxTypeDMap_mem_morphisms {F : Matrix Y Y' (A ⊗[R] B)}
    (hF : F * N'.idMorphism = F) :
    typeABoxTypeDMap hB Mm N N' σ bM F ∈ morphisms (N.typeABoxTypeD hB hMm hbd hιA hidemB hιB hbM)
      (N'.typeABoxTypeD hB hMm hbd' hιA hidemB hιB hbM) :=
  boxRowMatrix_mem_morphisms hB hidemB hbM (typeABoxMap_lTensor_smul hB Mm N N' F)
    (fun ψ _ => typeABoxMap_lTensor_mem hB hMm hιA hF ψ) hMm hιA hιB

/-- When the endpoint box products are defined and the target idempotents fix the columns of
`G`, the composite-homotopy matrix is a morphism from `M ⊠ N` to `M ⊠ N''` for every `F`. -/
theorem typeABoxTypeDCompHomotopy_mem_morphisms [DecidableEq Y'']
    {hbd'' : N''.LTensorFinite hB Mm} (F : Matrix Y Y' (A ⊗[R] B))
    {G : Matrix Y' Y'' (A ⊗[R] B)} (hG : G * N''.idMorphism = G) :
    typeABoxTypeDCompHomotopy hB Mm N N' N'' σ bM F G ∈
      morphisms (N.typeABoxTypeD hB hMm hbd hιA hidemB hιB hbM)
        (N''.typeABoxTypeD hB hMm hbd'' hιA hidemB hιB hbM) :=
  boxRowMatrix_mem_morphisms hB hidemB hbM (typeABoxCompHomotopy_lTensor_smul hB Mm N N' N'' F G)
    (fun ψ _ => typeABoxCompHomotopy_lTensor_mem hB hMm hιA F hG ψ) hMm hιA hιB

/-- The identity induces the identity whenever the box product is defined. -/
theorem typeABoxTypeDMap_idMorphism :
    typeABoxTypeDMap hB Mm N N σ bM N.idMorphism =
      (N.typeABoxTypeD hB hMm hbd hιA hidemB hιB hbM).idMorphism := by
  obtain ⟨K, hK⟩ := (N.lTensorFinite_iff hB Mm).mp hbd
  exact boxRowMatrix_eq_idMorphism hB hidemB hbM hMm hιA hιB fun _ hψ =>
    typeABoxMap_idMorphism (K := K)
      (UngradedAInfinityRightModule.IsStrictlyUnital.lTensor Mm hB hMm)
      (fun n hn => hK n hn _ fun _ => Or.inl rfl) hψ

end Finite

/-! ### Differentials and homotopies for a bounded module -/

section Bounded

/-- For a bounded module, `∂(M ⊠ F) = M ⊠ ∂F` whenever the target idempotents fix the columns of
`F`. In particular, homomorphisms of type `DD` structures induce homomorphisms of type `D`
structures over `B`. -/
theorem morphismDifferential_typeABoxTypeDMap {F : Matrix Y Y' (A ⊗[R] B)}
    (hF : F * N'.idMorphism = F) :
    morphismDifferential
        (N.typeABoxTypeD hB hMm (N.lTensorFinite_of_act_eq_zero hB Mm hK) hιA hidemB hιB hbM)
        (N'.typeABoxTypeD hB hMm (N'.lTensorFinite_of_act_eq_zero hB Mm hK) hιA hidemB hιB hbM)
        (typeABoxTypeDMap hB Mm N N' σ bM F) =
      typeABoxTypeDMap hB Mm N N' σ bM (morphismDifferential N N' F) := by
  rw [typeABoxTypeDMap, morphismDifferential_boxRowMatrix hB hidemB hbM
    (typeABoxMap_lTensor_smul hB Mm N N' F)
    (fun ψ _ => typeABoxMap_lTensor_mem hB hMm hιA hF ψ) hMm hιA hιB, typeABoxTypeDMap]
  refine congrArg (boxRowMatrix N N' σ bM) (LinearMap.ext fun φ => ?_)
  exact typeABoxDifferential_typeABoxMap_of_act_eq_zero N N' _
    (Mm.lTensor_act_eq_zero_of_le hB hK) F φ

/-- For a bounded module, `∂H = F + G` implies `∂(M ⊠ H) = M ⊠ F + M ⊠ G` whenever the target
idempotents fix the columns of `H`. -/
theorem morphismDifferential_typeABoxTypeDMap_eq_add {F G H : Matrix Y Y' (A ⊗[R] B)}
    (hH : H * N'.idMorphism = H) (hFG : morphismDifferential N N' H = F + G) :
    morphismDifferential
        (N.typeABoxTypeD hB hMm (N.lTensorFinite_of_act_eq_zero hB Mm hK) hιA hidemB hιB hbM)
        (N'.typeABoxTypeD hB hMm (N'.lTensorFinite_of_act_eq_zero hB Mm hK) hιA hidemB hιB hbM)
        (typeABoxTypeDMap hB Mm N N' σ bM H) =
      typeABoxTypeDMap hB Mm N N' σ bM F + typeABoxTypeDMap hB Mm N N' σ bM G := by
  rw [morphismDifferential_typeABoxTypeDMap hB hK hMm hιA hidemB hιB hbM hH, hFG,
    typeABoxTypeDMap_add hB hK]

/-- For a bounded module, the induced maps preserve composites up to homotopy.
It suffices that `F` is a cycle fixed on the right by the intermediate idempotents and `G`
is a homomorphism. Then `∂K = (M ⊠ F) * (M ⊠ G) + M ⊠ (F * G)` for the homotopy
`K` given by `TauCeti.TypeDStructure.typeABoxTypeDCompHomotopy`. -/
theorem morphismDifferential_typeABoxTypeDCompHomotopy [DecidableEq Y'']
    {F : Matrix Y Y' (A ⊗[R] B)} {G : Matrix Y' Y'' (A ⊗[R] B)}
    (hF : F * N'.idMorphism = F) (hF' : morphismDifferential N N' F = 0)
    (hG : G ∈ morphisms N' N'') (hG' : morphismDifferential N' N'' G = 0) :
    morphismDifferential
        (N.typeABoxTypeD hB hMm (N.lTensorFinite_of_act_eq_zero hB Mm hK) hιA hidemB hιB hbM)
        (N''.typeABoxTypeD hB hMm (N''.lTensorFinite_of_act_eq_zero hB Mm hK) hιA hidemB hιB hbM)
        (typeABoxTypeDCompHomotopy hB Mm N N' N'' σ bM F G) =
      typeABoxTypeDMap hB Mm N N' σ bM F * typeABoxTypeDMap hB Mm N' N'' σ bM G +
        typeABoxTypeDMap hB Mm N N'' σ bM (F * G) := by
  rw [typeABoxTypeDCompHomotopy, morphismDifferential_boxRowMatrix hB hidemB hbM
    (typeABoxCompHomotopy_lTensor_smul hB Mm N N' N'' F G)
    (fun ψ _ => typeABoxCompHomotopy_lTensor_mem hB hMm hιA F (mul_idMorphism hG) ψ) hMm hιA hιB,
    typeABoxTypeDMap_mul_typeABoxTypeDMap hB hMm hιA hbM G hF, typeABoxTypeDMap,
    ← boxRowMatrix_add]
  refine congrArg (boxRowMatrix N N'' σ bM) (LinearMap.ext fun φ => ?_)
  exact (typeABoxMap_typeABoxMap_add_typeABoxMap_mul_of_act_eq_zero N N' N'' _
    (Mm.lTensor_act_eq_zero_of_le hB hK) hF' hG hG' φ).symm

/-- **Homotopy invariance in the type `DD` structure.** For a bounded module and homomorphisms
`F : N → N'` and `G : N' → N`, a homotopy `∂H = F * G + id` induces a homotopy
`∂(K + M ⊠ H) = (M ⊠ F) * (M ⊠ G) + id`, with `K` the composite homotopy. The formula only
requires right support for `F` and `H`. Applying it also to `G * F` transports a homotopy
equivalence to a homotopy equivalence of type `D` structures over `B`. -/
theorem morphismDifferential_typeABoxTypeDCompHomotopy_add_typeABoxTypeDMap
    {F : Matrix Y Y' (A ⊗[R] B)} {G : Matrix Y' Y (A ⊗[R] B)} {H : Matrix Y Y (A ⊗[R] B)}
    (hF : F * N'.idMorphism = F) (hF' : morphismDifferential N N' F = 0) (hG : G ∈ morphisms N' N)
    (hG' : morphismDifferential N' N G = 0) (hH : H * N.idMorphism = H)
    (hFG : morphismDifferential N N H = F * G + N.idMorphism) :
    morphismDifferential
        (N.typeABoxTypeD hB hMm (N.lTensorFinite_of_act_eq_zero hB Mm hK) hιA hidemB hιB hbM)
        (N.typeABoxTypeD hB hMm (N.lTensorFinite_of_act_eq_zero hB Mm hK) hιA hidemB hιB hbM)
        (typeABoxTypeDCompHomotopy hB Mm N N' N σ bM F G + typeABoxTypeDMap hB Mm N N σ bM H) =
      typeABoxTypeDMap hB Mm N N' σ bM F * typeABoxTypeDMap hB Mm N' N σ bM G +
        (N.typeABoxTypeD hB hMm (N.lTensorFinite_of_act_eq_zero hB Mm hK)
          hιA hidemB hιB hbM).idMorphism := by
  rw [map_add, morphismDifferential_typeABoxTypeDCompHomotopy hB hK hMm hιA hidemB hιB hbM
      hF hF' hG hG',
    morphismDifferential_typeABoxTypeDMap_eq_add hB hK hMm hιA hidemB hιB hbM hH hFG,
    typeABoxTypeDMap_idMorphism hB hMm hιA hidemB hιB hbM, add_assoc,
    ← add_assoc (typeABoxTypeDMap hB Mm N N σ bM (F * G)), add_self_eq_zero_of_charTwo R,
    zero_add]

end Bounded

end TauCeti.TypeDStructure
