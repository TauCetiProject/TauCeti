/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.NilHecke.Restriction.Socle
public import TauCeti.Algebra.TensorProduct.External
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Coinvariant.Blocks
import Mathlib.RingTheory.Flat.Basic
import TauCeti.Algebra.NilHecke.Polynomial.Concatenation

/-!
# The head of a parabolic nilHecke restriction is an outer tensor product

Restrict the coinvariant module `L` of `n + m` strands to `NHₙ ⊗ NHₘ`, the first factor acting
on the first `n` strands and the second on the last `m`. Splitting the variables into the first
`n` and the last `m` gives a surjective algebra map
`TauCeti.PolynomialCoinvariant.splitBlocks : L → L(n) ⊗ L(m)` onto the tensor product of the
coinvariant algebras of `n` and of `m` variables. It intertwines the action of `NHₙ ⊗ NHₘ` with
the outer tensor product action `a ⊗ b ↦ (a •) ⊗ (b •)` of `TauCeti.Algebra.TensorProduct.External`
(`TauCeti.NilHeckeAlgebra.splitBlocks_smul`). This holds over every commutative ring.

Over a field, the outer tensor product `L(n) ⊠ L(m)` is a simple `NHₙ ⊗ NHₘ`-module, since each
factor algebra acts through all linear endomorphisms of its coinvariant module. So the kernel of
the splitting map is a maximal submodule; as the restriction has a unique maximal submodule, its
Jacobson radical, that kernel is the radical. Hence the head of the restriction is
`L(n) ⊠ L(m)` (`TauCeti.NilHeckeAlgebra.quotientJacobsonEquivTensorProduct`). This is the
ungraded identification of the head in Kato's theorem; the grading shift `⟨-nm⟩` of the
normalised modules and the identification of the socle are not treated here.

## Main definitions

* `TauCeti.NilHeckeAlgebra.splitBlocksLinearMap`: the splitting map
  `TauCeti.PolynomialCoinvariant.splitBlocks`, linear over `NHₙ ⊗ NHₘ`.
* `TauCeti.NilHeckeAlgebra.quotientJacobsonEquivTensorProduct`: over a field, the head of the
  restriction is isomorphic to `L(n) ⊠ L(m)`.

## Main results

* `TauCeti.NilHeckeAlgebra.isSimpleModule_tensorProduct`: over a field, `L(n) ⊠ L(m)` is a
  simple `NHₙ ⊗ NHₘ`-module.
* `TauCeti.NilHeckeAlgebra.ker_splitBlocksLinearMap`: over a field, the kernel of the splitting
  map is the Jacobson radical of the restriction.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.2 and Proposition 3.11, for Kato's theorem on parabolic restrictions.
-/

public section

noncomputable section

namespace TauCeti.NilHeckeAlgebra

open _root_.MvPolynomial PolynomialCoinvariant
open scoped TensorProduct TauCeti.Algebra.TensorProduct.External

variable {R : Type*} [CommRing R] {n m : ℕ}

/-! ### The block actions on the split coinvariants -/

/-- The two blocks of `Fin (n + m)` are the images of `Sum.inl` and `Sum.inr` under
`finSumFinEquiv`. -/
private theorem finSumFinEquiv_comp_inl_inr :
    (finSumFinEquiv ∘ Sum.inl : Fin n → Fin (n + m)) = Fin.castAdd m ∧
      (finSumFinEquiv ∘ Sum.inr : Fin m → Fin (n + m)) = Fin.natAdd n :=
  ⟨funext fun _ ↦ by simp, funext fun _ ↦ by simp⟩

/-- **The first block acts on the first factor.** -/
theorem splitBlocks_blockMap_zero_smul (a : NilHeckeAlgebra R n)
    (q : PolynomialCoinvariant R (Fin (n + m))) :
    splitBlocks R n m (blockMap 0 n (n + m) (by omega) a • q) =
      (a ⊗ₜ[R] (1 : NilHeckeAlgebra R m)) • splitBlocks R n m q := by
  refine LinearMap.congr_fun (linearMap_ext_mk_rename_mul_rename finSumFinEquiv
    (f := (splitBlocks R n m).toLinearMap ∘ₗ coinvariantRepresentation R (n + m)
      (blockMap 0 n (n + m) (by omega) a))
    (g := (BialgebraModule.tensorPairAction R _ _ (a ⊗ₜ[R] (1 : NilHeckeAlgebra R m))) ∘ₗ
      (splitBlocks R n m).toLinearMap) fun p q ↦ ?_) q
  have key := polynomialRepresentation_blockMap_rename_mul_rename (R := R) (a := 0)
    (by omega : 0 + n ≤ n + m) (g := Fin.natAdd n)
    (fun i t ↦ Fin.ne_of_val_ne (by simp; omega)) a p q
  have hl : (Fin.castLE (by omega : 0 + n ≤ n + m) ∘ Fin.natAdd 0 : Fin n → Fin (n + m)) =
      Fin.castAdd m := funext fun _ ↦ Fin.ext (by simp)
  simp only [hl] at key
  simp only [finSumFinEquiv_comp_inl_inr, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    coinvariantRepresentation_mk, key, splitBlocks_mk_rename_mul_rename,
    BialgebraModule.tensorPairAction_tmul, one_smul, smul_eq_coinvariantRepresentation]

/-- **The last block acts on the second factor.** -/
theorem splitBlocks_blockMap_smul (b : NilHeckeAlgebra R m)
    (q : PolynomialCoinvariant R (Fin (n + m))) :
    splitBlocks R n m (blockMap n m (n + m) (by omega) b • q) =
      ((1 : NilHeckeAlgebra R n) ⊗ₜ[R] b) • splitBlocks R n m q := by
  refine LinearMap.congr_fun (linearMap_ext_mk_rename_mul_rename finSumFinEquiv
    (f := (splitBlocks R n m).toLinearMap ∘ₗ coinvariantRepresentation R (n + m)
      (blockMap n m (n + m) (by omega) b))
    (g := (BialgebraModule.tensorPairAction R _ _ ((1 : NilHeckeAlgebra R n) ⊗ₜ[R] b)) ∘ₗ
      (splitBlocks R n m).toLinearMap) fun p q ↦ ?_) q
  have key := polynomialRepresentation_blockMap_rename_mul_rename (R := R) (a := n)
    (le_refl (n + m)) (g := Fin.castAdd m) (fun i t ↦ Fin.ne_of_val_ne (by simp; omega)) b q p
  have hr : (Fin.castLE (le_refl (n + m)) ∘ Fin.natAdd n : Fin m → Fin (n + m)) =
      Fin.natAdd n := funext fun _ ↦ Fin.ext (by simp)
  simp only [hr] at key
  rw [mul_comm (rename (Fin.natAdd n) q),
    mul_comm (rename (Fin.natAdd n) (polynomialRepresentation R m b q))] at key
  simp only [finSumFinEquiv_comp_inl_inr, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    coinvariantRepresentation_mk, key, splitBlocks_mk_rename_mul_rename,
    BialgebraModule.tensorPairAction_tmul, one_smul, smul_eq_coinvariantRepresentation]

variable (R n m) in
/-- The splitting map as a map of `NHₙ ⊗ NHₘ`-modules, from the restriction of the coinvariant
module of `n + m` strands to the outer tensor product `L(n) ⊠ L(m)`. -/
def splitBlocksLinearMap : PolynomialCoinvariant R (Fin (n + m)) →ₗ[NilHeckeAlgebra R n ⊗[R]
    NilHeckeAlgebra R m] PolynomialCoinvariant R (Fin n) ⊗[R] PolynomialCoinvariant R (Fin m) :=
  Algebra.TensorProduct.linearMapOfFactors _ (splitBlocks R n m).toLinearMap
    (fun a q ↦ by
      rw [tensorProduct_smul_eq_concat_smul, concat_tmul, map_one, mul_one,
        AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, splitBlocks_blockMap_zero_smul])
    (fun b q ↦ by
      rw [tensorProduct_smul_eq_concat_smul, concat_tmul, map_one, one_mul,
        AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, splitBlocks_blockMap_smul])

/-- The module map is the splitting map. -/
@[simp]
theorem coe_splitBlocksLinearMap : ⇑(splitBlocksLinearMap R n m) = splitBlocks R n m := by
  ext q
  rw [splitBlocksLinearMap, Algebra.TensorProduct.linearMapOfFactors_apply,
    AlgHom.toLinearMap_apply]

/-- The module map is the splitting map. -/
theorem splitBlocksLinearMap_apply (q : PolynomialCoinvariant R (Fin (n + m))) :
    splitBlocksLinearMap R n m q = splitBlocks R n m q := by
  rw [coe_splitBlocksLinearMap]

/-- **The splitting map intertwines the actions of `NHₙ ⊗ NHₘ`**: by concatenation on the
coinvariants of `n + m` variables, and by the outer tensor product action on
`L(n) ⊗ L(m)`. -/
theorem splitBlocks_smul (z : NilHeckeAlgebra R n ⊗[R] NilHeckeAlgebra R m)
    (q : PolynomialCoinvariant R (Fin (n + m))) :
    splitBlocks R n m (z • q) = z • splitBlocks R n m q := by
  simpa using (splitBlocksLinearMap R n m).map_smul z q

/-! ### The head over a field -/

variable {K : Type*} [Field K]

/-- **The outer tensor product of coinvariant modules is simple.** Over a field, `NHₙ ⊗ NHₘ`
acts on `L(n) ⊠ L(m)` through all of its linear endomorphisms. -/
theorem isSimpleModule_tensorProduct :
    IsSimpleModule (NilHeckeAlgebra K n ⊗[K] NilHeckeAlgebra K m)
      (PolynomialCoinvariant K (Fin n) ⊗[K] PolynomialCoinvariant K (Fin m)) := by
  have hsurj {l : ℕ} : Function.Surjective (Algebra.lsmul K K (PolynomialCoinvariant K (Fin l)) :
      NilHeckeAlgebra K l →ₐ[K] Module.End K (PolynomialCoinvariant K (Fin l))) := by
    -- `Algebra.lsmul` is the coinvariant representation, by definition of the module structure.
    have h : (Algebra.lsmul K K (PolynomialCoinvariant K (Fin l)) :
        NilHeckeAlgebra K l → Module.End K (PolynomialCoinvariant K (Fin l))) =
          coinvariantRepresentation K l := by
      funext a
      ext q
      simp
    rw [h]
    exact coinvariantRepresentation_surjective
  have hpair := BialgebraModule.tensorPairAction_surjective (A := NilHeckeAlgebra K n)
    (B := NilHeckeAlgebra K m) K _ _ hsurj hsurj
  have : Nontrivial (PolynomialCoinvariant K (Fin n) ⊗[K] PolynomialCoinvariant K (Fin m)) :=
    TensorProduct.nontrivial_of_linearMap_injective_of_flat_left _ _ _
      (Algebra.linearMap K (PolynomialCoinvariant K (Fin m))) algebraMap_injective
  have hs : IsSimpleModule (Module.End K (PolynomialCoinvariant K (Fin n) ⊗[K]
      PolynomialCoinvariant K (Fin m))) (PolynomialCoinvariant K (Fin n) ⊗[K]
      PolynomialCoinvariant K (Fin m)) := inferInstance
  -- Every nonzero vector is sent to every vector by a linear endomorphism, which is the action
  -- of an element of `NHₙ ⊗ NHₘ`: the outer action is `tensorPairAction` by definition.
  refine isSimpleModule_iff_toSpanSingleton_surjective.2 ⟨this, fun v hv w ↦ ?_⟩
  obtain ⟨φ, hφ⟩ := (isSimpleModule_iff_toSpanSingleton_surjective.1 hs).2 v hv w
  obtain ⟨z, rfl⟩ := hpair φ
  exact ⟨z, hφ⟩

/-- **The kernel of the splitting map is the radical.** Over a field, the elements of the
coinvariant module of `n + m` strands killed by the splitting map form the Jacobson radical of
its restriction to `NHₙ ⊗ NHₘ`. -/
theorem ker_splitBlocksLinearMap :
    LinearMap.ker (splitBlocksLinearMap K n m) =
      Module.jacobson (NilHeckeAlgebra K n ⊗[K] NilHeckeAlgebra K m)
        (PolynomialCoinvariant K (Fin (n + m))) := by
  have := isSimpleModule_tensorProduct (K := K) (n := n) (m := m)
  have hcoatom : IsCoatom (LinearMap.ker (splitBlocksLinearMap K n m)) :=
    LinearMap.isCoatom_ker_of_surjective (f := splitBlocksLinearMap K n m)
      (by rw [coe_splitBlocksLinearMap]; exact splitBlocks_surjective)
  exact (hcoatom.le_iff_eq isCoatom_jacobson_tensorProduct.1 |>.1
    (le_jacobson_tensorProduct_iff.2 hcoatom.1)).symm

variable (K) in
/-- **The head of the parabolic restriction is the outer tensor product.** Over a field, the
quotient of the coinvariant module of `n + m` strands, restricted to `NHₙ ⊗ NHₘ`, by its Jacobson
radical is isomorphic to `L(n) ⊠ L(m)`, by the splitting map. -/
def quotientJacobsonEquivTensorProduct :
    (PolynomialCoinvariant K (Fin (n + m)) ⧸
      Module.jacobson (NilHeckeAlgebra K n ⊗[K] NilHeckeAlgebra K m)
        (PolynomialCoinvariant K (Fin (n + m)))) ≃ₗ[NilHeckeAlgebra K n ⊗[K] NilHeckeAlgebra K m]
      PolynomialCoinvariant K (Fin n) ⊗[K] PolynomialCoinvariant K (Fin m) :=
  (Submodule.quotEquivOfEq _ _ ker_splitBlocksLinearMap.symm).trans
    (LinearMap.quotKerEquivOfSurjective _
      (by rw [coe_splitBlocksLinearMap]; exact splitBlocks_surjective))

/-- The head identification is the splitting map on representatives. -/
@[simp]
theorem quotientJacobsonEquivTensorProduct_mk (q : PolynomialCoinvariant K (Fin (n + m))) :
    quotientJacobsonEquivTensorProduct K (Submodule.Quotient.mk q) = splitBlocks K n m q := by
  rw [quotientJacobsonEquivTensorProduct, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk, splitBlocksLinearMap_apply]

/-- The inverse head identification sends a pure tensor of classes to the class of the product
of the two polynomials placed on the two blocks. -/
@[simp]
theorem quotientJacobsonEquivTensorProduct_symm_tmul (p : MvPolynomial (Fin n) K)
    (q : MvPolynomial (Fin m) K) :
    (quotientJacobsonEquivTensorProduct K).symm (mk K (Fin n) p ⊗ₜ mk K (Fin m) q) =
      Submodule.Quotient.mk (mk K (Fin (n + m)) (rename (Fin.castAdd m) p *
        rename (Fin.natAdd n) q)) := by
  rw [LinearEquiv.symm_apply_eq, quotientJacobsonEquivTensorProduct_mk,
    splitBlocks_mk_rename_mul_rename]

end TauCeti.NilHeckeAlgebra
