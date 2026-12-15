/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.NilHecke.Restriction.Socle
public import TauCeti.Algebra.TensorProduct.External
import Mathlib.RingTheory.Flat.Basic
import TauCeti.RingTheory.MvPolynomial.Basic

/-!
# The head of a parabolic nilHecke restriction is an outer tensor product

Restrict the coinvariant module `L` of `n + m` strands to `NHₙ ⊗ NHₘ`, the first factor acting
on the first `n` strands and the second on the last `m`. Splitting the variables into the first
`n` and the last `m` gives a surjective algebra map
`TauCeti.NilHeckeAlgebra.splitBlocks : L → L(n) ⊗ L(m)` onto the tensor product of the
coinvariant algebras of `n` and of `m` variables (`TauCeti.PolynomialCoinvariant.sumTensor`
after renaming the variables). It intertwines the action of `NHₙ ⊗ NHₘ` with the outer tensor
product action `a ⊗ b ↦ (a •) ⊗ (b •)` of `TauCeti.Algebra.TensorProduct.External`
(`TauCeti.NilHeckeAlgebra.splitBlocks_smul`). This holds over every commutative ring.

Over a field, the outer tensor product `L(n) ⊠ L(m)` is a simple `NHₙ ⊗ NHₘ`-module, since each
factor algebra acts through all linear endomorphisms of its coinvariant module. So the kernel of
the splitting map is a maximal submodule; as the restriction has a unique maximal submodule, its
Jacobson radical, that kernel is the radical. Hence the head of the restriction is
`L(n) ⊠ L(m)` (`TauCeti.NilHeckeAlgebra.quotientJacobsonEquivTensorProduct`). This is the
ungraded identification of the head in Kato's theorem; the grading shift `⟨-nm⟩` of the
normalised modules and the identification of the socle are not treated here.

## Main definitions

* `TauCeti.NilHeckeAlgebra.splitBlocks`: the algebra map `L → L(n) ⊗ L(m)`.
* `TauCeti.NilHeckeAlgebra.splitBlocksLinearMap`: the same map, linear over `NHₙ ⊗ NHₘ`.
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

/-! ### Divided differences on one block of variables -/

/-- A divided difference in two variables of the first block commutes with multiplication by a
polynomial in the second block. -/
private theorem demazure_castAdd_rename_mul_rename {i j : Fin n} (h : i ≠ j)
    (p : MvPolynomial (Fin n) R) (q : MvPolynomial (Fin m) R) :
    demazure R ((Fin.castAdd_injective n m).ne h)
        (rename (Fin.castAdd m) p * rename (Fin.natAdd n) q) =
      rename (Fin.castAdd m) (demazure R h p) * rename (Fin.natAdd n) q := by
  have hq : rename (Equiv.swap (Fin.castAdd m i) (Fin.castAdd m j))
      (rename (Fin.natAdd n) q) = rename (Fin.natAdd n) q := by
    rw [rename_rename]
    exact congrArg (fun f ↦ rename f q) (funext fun k ↦ Equiv.swap_apply_of_ne_of_ne
      (Fin.ne_of_val_ne (by have := i.isLt; simp; omega))
      (Fin.ne_of_val_ne (by have := j.isLt; simp; omega)))
  rw [mul_comm, demazure_mul_of_rename_eq _ hq, rename_demazure h (Fin.castAdd_injective n m),
    mul_comm]

/-- A divided difference in two variables of the second block commutes with multiplication by a
polynomial in the first block. -/
private theorem demazure_natAdd_rename_mul_rename {i j : Fin m} (h : i ≠ j)
    (p : MvPolynomial (Fin n) R) (q : MvPolynomial (Fin m) R) :
    demazure R ((Fin.natAdd_injective m n).ne h)
        (rename (Fin.castAdd m) p * rename (Fin.natAdd n) q) =
      rename (Fin.castAdd m) p * rename (Fin.natAdd n) (demazure R h q) := by
  have hp : rename (Equiv.swap (Fin.natAdd n i) (Fin.natAdd n j))
      (rename (Fin.castAdd m) p) = rename (Fin.castAdd m) p := by
    rw [rename_rename]
    exact congrArg (fun f ↦ rename f p) (funext fun k ↦ Equiv.swap_apply_of_ne_of_ne
      (Fin.ne_of_val_ne (by have := k.isLt; simp; omega))
      (Fin.ne_of_val_ne (by have := k.isLt; simp; omega)))
  rw [demazure_mul_of_rename_eq _ hp, rename_demazure h (Fin.natAdd_injective m n)]

/-! ### The polynomial representation on products -/

/-- The first `n` strands act on a product of a polynomial in the first `n` variables and a
polynomial in the last `m` variables through the first factor. -/
theorem polynomialRepresentation_blockMap_zero_rename_mul_rename (a : NilHeckeAlgebra R n)
    (p : MvPolynomial (Fin n) R) (q : MvPolynomial (Fin m) R) :
    polynomialRepresentation R (n + m) (blockMap 0 n (n + m) (by omega) a)
        (rename (Fin.castAdd m) p * rename (Fin.natAdd n) q) =
      rename (Fin.castAdd m) (polynomialRepresentation R n a p) * rename (Fin.natAdd n) q := by
  have ha : a ∈ Algebra.adjoin R (Set.range (x (R := R) (n := n)) ∪ Set.range d) := by
    rw [adjoin_range_x_union_range_d]
    trivial
  induction ha using Algebra.adjoin_induction generalizing p with
  | mem a ha =>
    rcases ha with ⟨i, rfl⟩ | ⟨r, rfl⟩
    · have hi : (⟨0 + i, by omega⟩ : Fin (n + m)) = Fin.castAdd m i := Fin.ext (by simp)
      simp only [blockMap_x, polynomialRepresentation_x, LinearMap.mulLeft_apply, hi, map_mul,
        rename_X, mul_assoc]
    · simpa [demazureSymmetric_apply] using
        demazure_castAdd_rename_mul_rename (m := m) (i := ⟨r, by omega⟩) (j := ⟨r + 1, by omega⟩)
          (Fin.ne_of_val_ne (by simp)) p q
  | algebraMap c => simp [Algebra.algebraMap_eq_smul_one]
  | add a b _ _ ha hb => simp [ha, hb, add_mul]
  | mul a b _ _ ha hb => simp [ha, hb]

/-- The last `m` strands act on a product of a polynomial in the first `n` variables and a
polynomial in the last `m` variables through the second factor. -/
theorem polynomialRepresentation_blockMap_rename_mul_rename (b : NilHeckeAlgebra R m)
    (p : MvPolynomial (Fin n) R) (q : MvPolynomial (Fin m) R) :
    polynomialRepresentation R (n + m) (blockMap n m (n + m) (by omega) b)
        (rename (Fin.castAdd m) p * rename (Fin.natAdd n) q) =
      rename (Fin.castAdd m) p * rename (Fin.natAdd n) (polynomialRepresentation R m b q) := by
  have hb : b ∈ Algebra.adjoin R (Set.range (x (R := R) (n := m)) ∪ Set.range d) := by
    rw [adjoin_range_x_union_range_d]
    trivial
  induction hb using Algebra.adjoin_induction generalizing q with
  | mem b hb =>
    rcases hb with ⟨i, rfl⟩ | ⟨r, rfl⟩
    · have hi : (⟨n + i, by omega⟩ : Fin (n + m)) = Fin.natAdd n i := rfl
      simp only [blockMap_x, polynomialRepresentation_x, LinearMap.mulLeft_apply, hi, map_mul,
        rename_X, mul_left_comm]
    · simpa [demazureSymmetric_apply] using
        demazure_natAdd_rename_mul_rename (n := n) (i := ⟨r, by omega⟩) (j := ⟨r + 1, by omega⟩)
          (Fin.ne_of_val_ne (by simp)) p q
  | algebraMap c => simp [Algebra.algebraMap_eq_smul_one]
  | add a b _ _ ha hb => simp [ha, hb, mul_add]
  | mul a b _ _ ha hb => simp [ha, hb]

/-! ### Splitting the variables into two blocks -/

variable (R n m) in
/-- **Splitting the coinvariants of `n + m` variables into two blocks.** The algebra map from
the coinvariant algebra of `n + m` variables to the tensor product of those of the first `n` and
of the last `m` variables, sending `xᵢ` to `xᵢ ⊗ 1` for `i < n` and to `1 ⊗ xᵢ₋ₙ` otherwise. -/
def splitBlocks : PolynomialCoinvariant R (Fin (n + m)) →ₐ[R]
    PolynomialCoinvariant R (Fin n) ⊗[R] PolynomialCoinvariant R (Fin m) :=
  (sumTensor R (Fin n) (Fin m)).comp
    (PolynomialCoinvariant.renameEquiv R finSumFinEquiv.symm).toAlgHom

/-- The splitting map sends a polynomial in the first `n` variables to its class in the first
factor. -/
@[simp]
theorem splitBlocks_mk_rename_castAdd (p : MvPolynomial (Fin n) R) :
    splitBlocks R n m (mk R (Fin (n + m)) (rename (Fin.castAdd m) p)) = mk R (Fin n) p ⊗ₜ 1 := by
  have hp : rename finSumFinEquiv.symm (rename (Fin.castAdd m) p) =
      rename Sum.inl (R := R) p := by
    rw [rename_rename]
    exact congrArg (fun f ↦ rename f p) (funext fun i ↦ by simp)
  simp [splitBlocks, hp]

/-- The splitting map sends a polynomial in the last `m` variables to its class in the second
factor. -/
@[simp]
theorem splitBlocks_mk_rename_natAdd (q : MvPolynomial (Fin m) R) :
    splitBlocks R n m (mk R (Fin (n + m)) (rename (Fin.natAdd n) q)) = 1 ⊗ₜ mk R (Fin m) q := by
  have hq : rename finSumFinEquiv.symm (rename (Fin.natAdd n) q) =
      rename Sum.inr (R := R) q := by
    rw [rename_rename]
    exact congrArg (fun f ↦ rename f q) (funext fun i ↦ by simp)
  simp [splitBlocks, hq]

/-- The splitting map sends a product of polynomials in the two blocks to the pure tensor of
their classes. -/
theorem splitBlocks_mk_rename_mul_rename (p : MvPolynomial (Fin n) R)
    (q : MvPolynomial (Fin m) R) :
    splitBlocks R n m (mk R (Fin (n + m)) (rename (Fin.castAdd m) p * rename (Fin.natAdd n) q)) =
      mk R (Fin n) p ⊗ₜ mk R (Fin m) q := by
  simp [Algebra.TensorProduct.tmul_mul_tmul]

/-- The splitting map is surjective. -/
theorem splitBlocks_surjective : Function.Surjective (splitBlocks R n m) := by
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
    obtain ⟨p, rfl⟩ := mk_surjective a
    obtain ⟨q, rfl⟩ := mk_surjective b
    exact ⟨_, splitBlocks_mk_rename_mul_rename p q⟩
  | add y z hy hz =>
    obtain ⟨a, rfl⟩ := hy
    obtain ⟨b, rfl⟩ := hz
    exact ⟨a + b, map_add _ _ _⟩

/-- Two linear maps out of the coinvariants of `n + m` variables agree once they agree on the
classes of products of polynomials in the two blocks. -/
private theorem linearMap_ext_mk_rename_mul_rename {M : Type*} [AddCommGroup M] [Module R M]
    {f g : PolynomialCoinvariant R (Fin (n + m)) →ₗ[R] M}
    (h : ∀ (p : MvPolynomial (Fin n) R) (q : MvPolynomial (Fin m) R),
      f (mk R _ (rename (Fin.castAdd m) p * rename (Fin.natAdd n) q)) =
        g (mk R _ (rename (Fin.castAdd m) p * rename (Fin.natAdd n) q)))
    (y : PolynomialCoinvariant R (Fin (n + m))) : f y = g y := by
  obtain ⟨p, rfl⟩ := mk_surjective y
  induction mem_span_rename_mul_rename finSumFinEquiv p using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨p, q⟩, rfl⟩ := hx
    have hl : (finSumFinEquiv ∘ Sum.inl : Fin n → Fin (n + m)) = Fin.castAdd m := by
      funext i
      simp
    have hr : (finSumFinEquiv ∘ Sum.inr : Fin m → Fin (n + m)) = Fin.natAdd n := by
      funext i
      simp
    simpa only [hl, hr] using h p q
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | smul c x _ hx => simp only [map_smul, hx]

/-- **The first block acts on the first factor.** -/
theorem splitBlocks_blockMap_zero_smul (a : NilHeckeAlgebra R n)
    (q : PolynomialCoinvariant R (Fin (n + m))) :
    splitBlocks R n m (blockMap 0 n (n + m) (by omega) a • q) =
      (a ⊗ₜ[R] (1 : NilHeckeAlgebra R m)) • splitBlocks R n m q := by
  refine linearMap_ext_mk_rename_mul_rename
    (f := (splitBlocks R n m).toLinearMap ∘ₗ coinvariantRepresentation R (n + m)
      (blockMap 0 n (n + m) (by omega) a))
    (g := (BialgebraModule.tensorPairAction R _ _ (a ⊗ₜ[R] (1 : NilHeckeAlgebra R m))) ∘ₗ
      (splitBlocks R n m).toLinearMap) (fun p q ↦ ?_) q
  rw [LinearMap.comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    AlgHom.toLinearMap_apply, coinvariantRepresentation_mk,
    polynomialRepresentation_blockMap_zero_rename_mul_rename, splitBlocks_mk_rename_mul_rename,
    splitBlocks_mk_rename_mul_rename, BialgebraModule.tensorPairAction_tmul, one_smul,
    smul_eq_coinvariantRepresentation, coinvariantRepresentation_mk]

/-- **The last block acts on the second factor.** -/
theorem splitBlocks_blockMap_smul (b : NilHeckeAlgebra R m)
    (q : PolynomialCoinvariant R (Fin (n + m))) :
    splitBlocks R n m (blockMap n m (n + m) (by omega) b • q) =
      ((1 : NilHeckeAlgebra R n) ⊗ₜ[R] b) • splitBlocks R n m q := by
  refine linearMap_ext_mk_rename_mul_rename
    (f := (splitBlocks R n m).toLinearMap ∘ₗ coinvariantRepresentation R (n + m)
      (blockMap n m (n + m) (by omega) b))
    (g := (BialgebraModule.tensorPairAction R _ _ ((1 : NilHeckeAlgebra R n) ⊗ₜ[R] b)) ∘ₗ
      (splitBlocks R n m).toLinearMap) (fun p q ↦ ?_) q
  rw [LinearMap.comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    AlgHom.toLinearMap_apply, coinvariantRepresentation_mk,
    polynomialRepresentation_blockMap_rename_mul_rename, splitBlocks_mk_rename_mul_rename,
    splitBlocks_mk_rename_mul_rename, BialgebraModule.tensorPairAction_tmul, one_smul,
    smul_eq_coinvariantRepresentation, coinvariantRepresentation_mk]

/-- **The splitting map intertwines the actions of `NHₙ ⊗ NHₘ`**: by concatenation on the
coinvariants of `n + m` variables, and by the outer tensor product action on
`L(n) ⊗ L(m)`. -/
theorem splitBlocks_smul (z : NilHeckeAlgebra R n ⊗[R] NilHeckeAlgebra R m)
    (q : PolynomialCoinvariant R (Fin (n + m))) :
    splitBlocks R n m (z • q) = z • splitBlocks R n m q := by
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
    have hab : a ⊗ₜ[R] b = (a ⊗ₜ[R] (1 : NilHeckeAlgebra R m)) *
        ((1 : NilHeckeAlgebra R n) ⊗ₜ[R] b) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [tensorProduct_smul_eq_concat_smul, concat_tmul, mul_smul,
      splitBlocks_blockMap_zero_smul, splitBlocks_blockMap_smul, ← mul_smul, ← hab]
  | add y z hy hz => rw [add_smul, map_add, hy, hz, add_smul]

variable (R n m) in
/-- The splitting map as a map of `NHₙ ⊗ NHₘ`-modules, from the restriction of the coinvariant
module of `n + m` strands to the outer tensor product `L(n) ⊠ L(m)`. -/
def splitBlocksLinearMap : PolynomialCoinvariant R (Fin (n + m)) →ₗ[NilHeckeAlgebra R n ⊗[R]
    NilHeckeAlgebra R m] PolynomialCoinvariant R (Fin n) ⊗[R] PolynomialCoinvariant R (Fin m) where
  toFun := splitBlocks R n m
  map_add' := map_add _
  map_smul' := splitBlocks_smul

/-- The module map is the splitting map. -/
@[simp]
theorem splitBlocksLinearMap_apply (q : PolynomialCoinvariant R (Fin (n + m))) :
    splitBlocksLinearMap R n m q = splitBlocks R n m q :=
  (rfl)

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
  refine { eq_bot_or_eq_top := fun N ↦ ?_ }
  -- A submodule is stable under every linear endomorphism, so it is a submodule over
  -- `Module.End K`, for which the tensor product is simple.
  let N' : Submodule (Module.End K (PolynomialCoinvariant K (Fin n) ⊗[K]
      PolynomialCoinvariant K (Fin m))) (PolynomialCoinvariant K (Fin n) ⊗[K]
      PolynomialCoinvariant K (Fin m)) :=
    { carrier := N
      add_mem' := N.add_mem
      zero_mem' := N.zero_mem
      smul_mem' := fun φ v hv ↦ by
        obtain ⟨z, rfl⟩ := hpair φ
        exact N.smul_mem z hv }
  have hs : IsSimpleModule (Module.End K (PolynomialCoinvariant K (Fin n) ⊗[K]
      PolynomialCoinvariant K (Fin m))) (PolynomialCoinvariant K (Fin n) ⊗[K]
      PolynomialCoinvariant K (Fin m)) := inferInstance
  refine (hs.eq_bot_or_eq_top N').imp (fun h ↦ ?_) (fun h ↦ ?_)
  · exact eq_bot_iff.2 fun v hv ↦ (Submodule.mem_bot _).1 (h ▸ (show v ∈ N' from hv))
  · exact eq_top_iff.2 fun v _ ↦ show v ∈ N' from h ▸ Submodule.mem_top

/-- **The kernel of the splitting map is the radical.** Over a field, the elements of the
coinvariant module of `n + m` strands killed by the splitting map form the Jacobson radical of
its restriction to `NHₙ ⊗ NHₘ`. -/
theorem ker_splitBlocksLinearMap :
    LinearMap.ker (splitBlocksLinearMap K n m) =
      Module.jacobson (NilHeckeAlgebra K n ⊗[K] NilHeckeAlgebra K m)
        (PolynomialCoinvariant K (Fin (n + m))) := by
  have := isSimpleModule_tensorProduct (K := K) (n := n) (m := m)
  have hcoatom : IsCoatom (LinearMap.ker (splitBlocksLinearMap K n m)) :=
    LinearMap.isCoatom_ker_of_surjective (f := splitBlocksLinearMap K n m) splitBlocks_surjective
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
    (LinearMap.quotKerEquivOfSurjective _ splitBlocks_surjective)

/-- The head identification is the splitting map on representatives. -/
@[simp]
theorem quotientJacobsonEquivTensorProduct_mk (q : PolynomialCoinvariant K (Fin (n + m))) :
    quotientJacobsonEquivTensorProduct K (Submodule.Quotient.mk q) = splitBlocks K n m q :=
  (rfl)

end TauCeti.NilHeckeAlgebra
