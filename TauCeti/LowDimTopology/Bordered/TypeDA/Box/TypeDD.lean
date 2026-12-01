/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.TypeDA.Basic
public import TauCeti.LowDimTopology.Bordered.TypeDD
import TauCeti.Algebra.BigOperators.Group.List
import TauCeti.Algebra.BigOperators.Ring.List
import TauCeti.LinearAlgebra.Multilinear.CompSplit
import TauCeti.LinearAlgebra.Multilinear.ContractNth
import TauCeti.LinearAlgebra.Multilinear.TensorProduct
public import TauCeti.LowDimTopology.Bordered.TypeDA.Invariance
import TauCeti.RingTheory.Idempotents.Corner.Peirce
public import TauCeti.RingTheory.Idempotents.TensorProduct
public import TauCeti.RingTheory.TensorProduct.Basic

/-!
# The box tensor product of a type `DA` bimodule with a type `DD` structure

A bordered three-manifold with two boundary components has a type `DD` bimodule over the algebras
of its two boundary surfaces, and gluing to its first boundary component a bordered cobordism with
a type `DA` bimodule gives again a manifold with two boundary components. By the pairing theorem
of Lipshitz, Ozsváth and Thurston (not proved here), its type `DD` bimodule is homotopy equivalent
to the box tensor product. This file constructs that box tensor product `P ⊠ N` of a type `DA`
bimodule `^B P_A` (`TauCeti.TypeDAStructure`) with a type `DD` structure `N` over `A` and `C`
(`TauCeti.TypeDDStructure`, a type `D` structure over `A ⊗ C`), over a ring of characteristic
two. It is a type `DD` structure over `B` and `C`.

Following Lipshitz, Ozsváth and Thurston, `C` acts on `P ⊠ N` through `N` alone. So `P ⊠ N` is
the box tensor product of `N`, as a type `D` structure over `A ⊗ C`, with the type `DA` bimodule
`P ⊗ [I_C]` over `B ⊗ C` and `A ⊗ C` obtained by tensoring `P` with the identity bimodule of `C`.

* **The extension `P ⊗ [I_C]`** (`TauCeti.TypeDAStructure.rTensor`). When the idempotents `ιC u`
  of the differential algebra `(C, dC)` are cycles summing to `1`, the generators `y ⊗ u` lie over
  the idempotents `ιB (idem y) ⊗ ιC u`, and the operations on pure tensors are
  `δ¹(y ⊗ u, a₁ ⊗ c₁, …, aₙ ⊗ cₙ) = ∑ (y', u'), δ¹(y, a₁, …, aₙ) ⊗ ιC u * c₁ ⋯ cₙ * ιC u'`
  (`TauCeti.TypeDAStructure.rTensor_coeff_tmul_apply`). Its structure relation of length `n` on
  pure tensors is that of `P` placed in the idempotent blocks of `c₁ ⋯ cₙ`, plus twice the Leibniz
  expansion of `dC (c₁ ⋯ cₙ)`; every term of the relation is multilinear in the inputs, so it
  holds on all inputs. If `P` is compatible with right idempotents, so is `P ⊗ [I_C]`
  (`TauCeti.TypeDAStructure.IsRightIdemCompatible.rTensor`), and the extension of the identity
  bimodule of `A` is the identity bimodule of `A ⊗ C` (`TauCeti.TypeDAStructure.rTensor_identity`).
* **The box tensor product `P ⊠ N`** (`TauCeti.TypeDAStructure.boxTensorTypeDD`) is the box tensor
  product over the idempotents of `A ⊗ C` (`TauCeti.TypeDAStructure.boxTensorTypeD`) of
  `P ⊗ [I_C]` with `N`. Its generators `(y ⊗ u) ⊗ x` with matching idempotents
  `(idemA y, u) = idem x` are relabelled as the generators `y ⊗ x` with `idemA y = (idem x).1`,
  the idempotent `u` of `C` being determined by `x`. It is defined when `N` is bounded or the
  operations of `P` vanish from some arity on, and it is bounded when `N` and `δ¹₁` of `P` strictly
  increase heights (`TauCeti.TypeDAStructure.isBounded_boxTensorTypeDD_of_lt`).
* **The identity bimodule is a unit:** `[I] ⊠ N` is `N`, with the generators `(idem x).1 ⊗ x`
  (`TauCeti.TypeDAStructure.boxTensorTypeDD_identity_coeff`,
  `TauCeti.TypeDAStructure.boxTensorTypeDD_identity_idem`).
* **Homotopy invariance in the type `DD` structure.** If `P` is strictly unital
  (`TauCeti.TypeDAStructure.IsStrictlyUnital`), so is `P ⊗ [I_C]`
  (`TauCeti.TypeDAStructure.IsStrictlyUnital.rTensor`): on pure tensors in the other inputs, an
  operation with an input `ιA t ⊗ ιC v` is an operation of `P` with the input `ιA t`. A matrix `F`
  from a type `DD` structure `N` to `N'` induces the morphism `P ⊠ F` from `P ⊠ N` to `P ⊠ N'`
  (`TauCeti.TypeDAStructure.boxTensorTypeDDMorphism`), the morphism `(P ⊗ [I_C]) ⊠_I F` relabelled.
  The homotopy invariance of `(P ⊗ [I_C]) ⊠_I N` in `N`
  (`TauCeti.LowDimTopology.Bordered.TypeDA.Invariance`) then shows that `∂(P ⊠ F) = P ⊠ ∂F`, that
  `P ⊠ id = id`, and that if `∂H = F * G + id` for homomorphisms `F` and `G`, then
  `(P ⊠ F) * (P ⊠ G) + id = ∂L` for a morphism `L` of `P ⊠ N`, when the operations of `P` vanish
  from some arity on or `N` and `N'` have heights. So a homotopy equivalence of type `DD`
  structures induces a homotopy equivalence of their box tensor products with `P`. The invariance
  in `P` is not treated here.

## Main definitions

* `TauCeti.TypeDAStructure.rTensor`: the type `DA` bimodule `P ⊗ [I_C]` over `B ⊗ C` and `A ⊗ C`.
* `TauCeti.TypeDAStructure.boxTensorTypeDD`: the type `DD` structure `P ⊠ N` over `B` and `C`.
* `TauCeti.TypeDAStructure.boxTensorTypeDDMorphism`: the morphism `P ⊠ F` from `P ⊠ N` to
  `P ⊠ N'`.

## Main results

* `TauCeti.TypeDAStructure.rTensor_coeff_tmul_apply`: the operations of `P ⊗ [I_C]` on pure
  tensors.
* `TauCeti.TypeDAStructure.IsRightIdemCompatible.rTensor`: `P ⊗ [I_C]` is compatible with right
  idempotents when `P` is.
* `TauCeti.TypeDAStructure.rTensor_identity`: `[I_A] ⊗ [I_C] = [I_{A ⊗ C}]`.
* `TauCeti.TypeDAStructure.boxTensorTypeDD_coeff`: the coefficients of `P ⊠ N`.
* `TauCeti.TypeDAStructure.isBounded_boxTensorTypeDD_of_lt`: boundedness of `P ⊠ N`.
* `TauCeti.TypeDAStructure.boxTensorTypeDD_identity_coeff`,
  `TauCeti.TypeDAStructure.boxTensorTypeDD_identity_idem`: `[I] ⊠ N` is `N`.
* `TauCeti.TypeDAStructure.IsStrictlyUnital.rTensor`: `P ⊗ [I_C]` is strictly unital when `P` is.
* `TauCeti.TypeDAStructure.boxTensorTypeDDMorphism_mem_morphisms`,
  `TauCeti.TypeDAStructure.morphismDifferential_boxTensorTypeDDMorphism_of_coeff_eq_zero`,
  `TauCeti.TypeDAStructure.morphismDifferential_boxTensorTypeDDMorphism_of_lt`,
  `TauCeti.TypeDAStructure.IsStrictlyUnital.boxTensorTypeDDMorphism_idMorphism`: `P ⊠ F` is a
  morphism, `∂(P ⊠ F) = P ⊠ ∂F` and `P ⊠ id = id`.
* `exists_boxTensorTypeDDMorphism_mul_boxTensorTypeDDMorphism_add_idMorphism_of_coeff_eq_zero`
  and `exists_boxTensorTypeDDMorphism_mul_boxTensorTypeDDMorphism_add_idMorphism_of_lt`, in the
  namespace `TauCeti.TypeDAStructure`: homotopy invariance of `P ⊠ N` in the type `DD` structure
  `N`.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bimodules in bordered Heegaard Floer homology*,
  Geom. Topol. **19** (2015), 525–724, [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), §2.2
  (type `DD` structures as type `D` structures over a tensor product of algebras, strictly unital
  bimodules) and §2.3 (box tensor products of bimodules and their invariance under homotopy
  equivalences).
-/

public section

open Finset
open scoped Kronecker TensorProduct

namespace TauCeti

namespace TypeDAStructure

variable {R A B C : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B] [Ring C]
  [Algebra R C] {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {dC : C →ₗ[R] C} {S U : Type*} {ιB : S → B}
  {ιC : U → C} {Y : Type*}

/-! ### Extending a type `DA` bimodule by the identity of a second algebra -/

section RTensor

variable (ιC) in
/-- The bilinear map `(M, c) ↦ M ⊗ₖₜ (ιC u * c * ιC u')_{u, u'}`, the Kronecker product of a
coefficient matrix of `P` with the idempotent blocks of an element of `C`
(`TauCeti.blockLinear`): a coefficient matrix of `P ⊗ [I_C]`. -/
private noncomputable def blockTensor :
    Matrix Y Y B →ₗ[R] C →ₗ[R] Matrix (Y × U) (Y × U) (B ⊗[R] C) :=
  (Matrix.kroneckerTMulBilinear (R := R) R).compl₂ (blockLinear ιC)

private theorem blockTensor_eq (M : Matrix Y Y B) (c : C) :
    blockTensor (R := R) ιC M c = M ⊗ₖₜ[R] blockLinear (R := R) ιC c :=
  (rfl)

private theorem blockTensor_apply (M : Matrix Y Y B) (c : C) (p q : Y × U) :
    blockTensor (R := R) ιC M c p q = M p.1 q.1 ⊗ₜ[R] (ιC p.2 * c * ιC q.2) := by
  rw [blockTensor_eq, Matrix.kroneckerMap_apply, blockLinear_apply]

private theorem blockTensor_mul [Fintype Y] [Fintype U] (hιι : ∀ u, ιC u * ιC u = ιC u)
    (hsum : ∑ u, ιC u = 1) (M M' : Matrix Y Y B) (c c' : C) :
    blockTensor (R := R) ιC M c * blockTensor ιC M' c' = blockTensor ιC (M * M') (c * c') := by
  rw [blockTensor_eq, blockTensor_eq, ← Matrix.mul_kroneckerTMul_mul,
    blockLinear_mul_blockLinear hιι hsum, blockTensor_eq]

/-- The differential `dB ⊗ 1 + 1 ⊗ dC` of a block: the idempotents of `C` are cycles. -/
private theorem map_blockTensor (hC : IsUngradedDGAlgebra dC) (hι : ∀ u, dC (ιC u) = 0)
    (M : Matrix Y Y B) (c : C) :
    (blockTensor (R := R) ιC M c).map (ungradedTensorDifferential dB dC) =
      blockTensor ιC (M.map dB) c + blockTensor ιC M (dC c) := by
  have hblock : (blockLinear (R := R) ιC c).map dC = blockLinear (R := R) ιC (dC c) := by
    ext s t
    simp [hC.map_mul, hι]
  rw [blockTensor_eq, Matrix.kroneckerTMul_map_ungradedTensorDifferential, hblock,
    blockTensor_eq, blockTensor_eq]

variable [Fintype Y] (P : TypeDAStructure dA dB ιB Y)

variable (ιC) in
/-- The operations of `P ⊗ [I_C]`:
`δ¹(y ⊗ u, a₁ ⊗ c₁, …, aₙ ⊗ cₙ) = ∑ (y', u'), δ¹(y, a₁, …, aₙ) ⊗ ιC u * c₁ ⋯ cₙ * ιC u'`. -/
private noncomputable def rTensorCoeff (n : ℕ) :
    MultilinearMap (RingHom.id R) (fun _ : Fin n => A ⊗[R] C) (Matrix (Y × U) (Y × U) (B ⊗[R] C)) :=
  (TensorProduct.lift (blockTensor ιC)).compMultilinearMap
    ((P.coeff n).tensorMap (MultilinearMap.mkPiAlgebraFin R n C))

private theorem rTensorCoeff_tmul (n : ℕ) (a : Fin n → A) (c : Fin n → C) :
    rTensorCoeff ιC P n (fun i => a i ⊗ₜ[R] c i) =
      blockTensor ιC (P.coeff n a) (List.ofFn c).prod := by
  simp [rTensorCoeff, MultilinearMap.tensorMap_apply_tmul, MultilinearMap.mkPiAlgebraFin_apply]

/-- To compare linear images of an entry of the operations of `P ⊗ [I_C]`, it suffices to compare
them on pure tensors. -/
private theorem rTensorCoeff_entry_ext {W : Type*} [AddCommGroup W] [Module R W]
    (L₁ L₂ : B ⊗[R] C →ₗ[R] W) {n : ℕ} (p q : Y × U)
    (h : ∀ (a : Fin n → A) (c : Fin n → C),
      L₁ (rTensorCoeff ιC P n (fun i => a i ⊗ₜ[R] c i) p q) =
        L₂ (rTensorCoeff ιC P n (fun i => a i ⊗ₜ[R] c i) p q))
    (x : Fin n → A ⊗[R] C) : L₁ (rTensorCoeff ιC P n x p q) = L₂ (rTensorCoeff ιC P n x p q) := by
  have := MultilinearMap.ext_tmul
    (f := (L₁ ∘ₗ Matrix.entryLinearMap R (B ⊗[R] C) p q).compMultilinearMap (rTensorCoeff ιC P n))
    (g := (L₂ ∘ₗ Matrix.entryLinearMap R (B ⊗[R] C) p q).compMultilinearMap (rTensorCoeff ιC P n))
    fun a c => by simpa using h a c
  simpa using congrArg (· x) this

/-- The differential terms of `P ⊗ [I_C]` on pure tensors: those of `P`, and the Leibniz
expansion of `dC (c₁ ⋯ cₙ)`. -/
private theorem ungradedStasheffDiff_rTensorCoeff_tmul (hC : IsUngradedDGAlgebra dC) (n : ℕ)
    (a : Fin n → A) (c : Fin n → C) :
    ungradedStasheffDiff (rTensorCoeff ιC P) (ungradedTensorDifferential dA dC) n
        (fun i => a i ⊗ₜ[R] c i) =
      blockTensor ιC (ungradedStasheffDiff P.coeff dA n a) (List.ofFn c).prod +
        blockTensor ιC (P.coeff n a) (dC (List.ofFn c).prod) := by
  rw [ungradedStasheffDiff_def, ungradedStasheffDiff_def, map_prod_ofFn_of_leibniz dC hC.map_mul,
    map_sum, LinearMap.sum_apply, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  -- Updating a tuple of pure tensors at `l` by a pure tensor updates both factor tuples.
  have hu (x : A) (y : C) : Function.update (fun i => a i ⊗ₜ[R] c i) l (x ⊗ₜ[R] y) =
      fun i => Function.update a l x i ⊗ₜ[R] Function.update c l y i :=
    funext fun i => (Function.apply_update₂ (fun _ => (· ⊗ₜ[R] ·)) a c l x y i).symm
  rw [ungradedTensorDifferential_tmul, MultilinearMap.map_update_add, hu, hu, rTensorCoeff_tmul,
    rTensorCoeff_tmul, Function.update_eq_self, Function.update_eq_self]

/-- The product terms of `P ⊗ [I_C]` on pure tensors: contracting adjacent pure tensors multiplies
adjacent entries of both factor tuples, and keeps the ordered product of the `C` entries. -/
private theorem ungradedStasheffMul_rTensorCoeff_tmul (n : ℕ) (a : Fin n → A) (c : Fin n → C) :
    ungradedStasheffMul (rTensorCoeff ιC P) n (fun i => a i ⊗ₜ[R] c i) =
      blockTensor ιC (ungradedStasheffMul P.coeff n a) (List.ofFn c).prod := by
  cases n with
  | zero => simp
  | succ n =>
    rw [ungradedStasheffMul_succ, ungradedStasheffMul_succ, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [funext (Algebra.TensorProduct.contractNth_tmul (R := R) l.castSucc a c), rTensorCoeff_tmul,
      List.prod_ofFn_contractNth]

variable [Fintype U]

/-- The composite terms of `P ⊗ [I_C]` on pure tensors. -/
private theorem typeDAComp_rTensorCoeff_tmul (hιι : ∀ u, ιC u * ιC u = ιC u)
    (hsum : ∑ u, ιC u = 1) (n : ℕ) (a : Fin n → A) (c : Fin n → C) :
    typeDAComp (rTensorCoeff ιC P) n (fun i => a i ⊗ₜ[R] c i) =
      blockTensor ιC (typeDAComp P.coeff n a) (List.ofFn c).prod := by
  rw [typeDAComp_def, typeDAComp_def, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [rTensorCoeff_tmul, blockTensor_mul hιι hsum,
    List.prod_ofFn_mul_prod_ofFn (Nat.lt_succ_iff.mp k.isLt) c]

/-- **The structure relations of `P ⊗ [I_C]`.** On pure tensors the relation of length `n` is the
relation of `P` placed in the blocks of `c₁ ⋯ cₙ`, plus twice the Leibniz expansion of
`dC (c₁ ⋯ cₙ)`, once from the differential of the coefficients and once from the differential
terms; it vanishes in characteristic two. Every term is multilinear in the inputs, so the
relation holds on all inputs. -/
private theorem rTensorCoeff_stasheff [CharP R 2] (hC : IsUngradedDGAlgebra dC)
    (hι : ∀ u, dC (ιC u) = 0) (hιι : ∀ u, ιC u * ιC u = ιC u) (hsum : ∑ u, ιC u = 1) (n : ℕ)
    (x : Fin n → A ⊗[R] C) :
    typeDAComp (rTensorCoeff ιC P) n x +
          (rTensorCoeff ιC P n x).map (ungradedTensorDifferential dB dC) +
        ungradedStasheffDiff (rTensorCoeff ιC P) (ungradedTensorDifferential dA dC) n x +
      ungradedStasheffMul (rTensorCoeff ιC P) n x = 0 := by
  set F := rTensorCoeff ιC P
  -- The relation as a multilinear map in the inputs.
  set Φ : MultilinearMap (RingHom.id R) (fun _ : Fin n => A ⊗[R] C)
      (Matrix (Y × U) (Y × U) (B ⊗[R] C)) :=
    ∑ k : Fin (n + 1), (F k).mulSplit (F (n - k)) (by omega) +
        (ungradedTensorDifferential dB dC).mapMatrix.compMultilinearMap (F n) +
      ungradedStasheffDiffMultilinear F (ungradedTensorDifferential dA dC) n +
      ungradedStasheffMulMultilinear F n with hΦ
  have heval (x : Fin n → A ⊗[R] C) : Φ x =
      typeDAComp F n x + (F n x).map (ungradedTensorDifferential dB dC) +
        ungradedStasheffDiff F (ungradedTensorDifferential dA dC) n x +
      ungradedStasheffMul F n x := by
    simp only [hΦ, _root_.add_apply, _root_.sum_apply,
      MultilinearMap.mulSplit_apply, LinearMap.compMultilinearMap_apply,
      LinearMap.mapMatrix_apply, ungradedStasheffDiffMultilinear_apply,
      ungradedStasheffMulMultilinear_apply, typeDAComp_def]
  have hzero : Φ = 0 := MultilinearMap.ext_tmul fun a c => by
    rw [heval, _root_.zero_apply, typeDAComp_rTensorCoeff_tmul P hιι hsum,
      rTensorCoeff_tmul, map_blockTensor hC hι, ungradedStasheffDiff_rTensorCoeff_tmul P hC,
      ungradedStasheffMul_rTensorCoeff_tmul]
    -- The relation of `P` in the blocks of `c₁ ⋯ cₙ`, and the Leibniz term twice.
    calc _ = blockTensor ιC (typeDAComp P.coeff n a + (P.coeff n a).map dB +
            ungradedStasheffDiff P.coeff dA n a + ungradedStasheffMul P.coeff n a)
            (List.ofFn c).prod +
          (blockTensor ιC (P.coeff n a) (dC (List.ofFn c).prod) +
            blockTensor ιC (P.coeff n a) (dC (List.ofFn c).prod)) := by
          simp only [map_add, LinearMap.add_apply]
          abel
      _ = 0 := by
          rw [P.stasheff n a, map_zero, LinearMap.zero_apply, zero_add,
            add_self_eq_zero_of_charTwo R]
  rw [← heval, hzero, _root_.zero_apply]

variable [CharP R 2]

variable (ιC) in
/-- **The extension `P ⊗ [I_C]` of a type `DA` bimodule by the identity of `C`.** For a type `DA`
bimodule `^B P_A` and a differential algebra `(C, dC)` whose idempotents `ιC u` are cycles summing
to `1`, over a ring of characteristic two, the type `DA` bimodule over `B ⊗ C` and `A ⊗ C` with
the generators `y ⊗ u`, lying over the idempotents `ιB (idem y) ⊗ ιC u`, and the operations

`δ¹(y ⊗ u, a₁ ⊗ c₁, …, aₙ ⊗ cₙ) = ∑ (y', u'), δ¹(y, a₁, …, aₙ) ⊗ ιC u * c₁ ⋯ cₙ * ιC u'`

(`TauCeti.TypeDAStructure.rTensor_coeff_tmul_apply`). This is the exterior tensor product of `P`
with the identity bimodule of `C`; for `P` the identity bimodule of `A` it is the identity bimodule
of `A ⊗ C` (`TauCeti.TypeDAStructure.rTensor_identity`). -/
noncomputable def rTensor (hC : IsUngradedDGAlgebra dC) (hι : ∀ u, dC (ιC u) = 0)
    (hιι : ∀ u, ιC u * ιC u = ιC u) (hsum : ∑ u, ιC u = 1) :
    TypeDAStructure (ungradedTensorDifferential dA dC) (ungradedTensorDifferential dB dC)
      (fun su : S × U => ιB su.1 ⊗ₜ[R] ιC su.2) (Y × U) where
  idem p := (P.idem p.1, p.2)
  coeff := rTensorCoeff ιC P
  idem_mul_coeff n x p q := by
    refine rTensorCoeff_entry_ext P (LinearMap.mulLeft R (ιB (P.idem p.1) ⊗ₜ[R] ιC p.2))
      LinearMap.id p q (fun a c => ?_) x
    simp only [rTensorCoeff_tmul, blockTensor_apply, LinearMap.mulLeft_apply, LinearMap.id_apply,
      Algebra.TensorProduct.tmul_mul_tmul, P.idem_mul_coeff, ← mul_assoc, hιι]
  coeff_mul_idem n x p q := by
    refine rTensorCoeff_entry_ext P (LinearMap.mulRight R (ιB (P.idem q.1) ⊗ₜ[R] ιC q.2))
      LinearMap.id p q (fun a c => ?_) x
    simp only [rTensorCoeff_tmul, blockTensor_apply, LinearMap.mulRight_apply, LinearMap.id_apply,
      Algebra.TensorProduct.tmul_mul_tmul, P.coeff_mul_idem, mul_assoc, hιι]
  stasheff := rTensorCoeff_stasheff P hC hι hιι hsum

variable {hC : IsUngradedDGAlgebra dC} {hι : ∀ u, dC (ιC u) = 0} {hιι : ∀ u, ιC u * ιC u = ιC u}
  {hsum : ∑ u, ιC u = 1}

private theorem rTensor_coeff : (P.rTensor ιC hC hι hιι hsum).coeff = rTensorCoeff ιC P :=
  (rfl)

@[simp]
theorem rTensor_idem (p : Y × U) : (P.rTensor ιC hC hι hιι hsum).idem p = (P.idem p.1, p.2) :=
  (rfl)

/-- **The operations of `P ⊗ [I_C]` on pure tensors**:
`δ¹(y ⊗ u, a₁ ⊗ c₁, …, aₙ ⊗ cₙ)` has the coefficient `δ¹(y, a) y' ⊗ ιC u * c₁ ⋯ cₙ * ιC u'` at
`y' ⊗ u'`. -/
@[simp]
theorem rTensor_coeff_tmul_apply (n : ℕ) (a : Fin n → A) (c : Fin n → C) (p q : Y × U) :
    (P.rTensor ιC hC hι hιι hsum).coeff n (fun i => a i ⊗ₜ[R] c i) p q =
      P.coeff n a p.1 q.1 ⊗ₜ[R] (ιC p.2 * (List.ofFn c).prod * ιC q.2) := by
  rw [rTensor_coeff, rTensorCoeff_tmul, blockTensor_apply]

/-- **The operation `δ¹₁` of `P ⊗ [I_C]`**: from `y ⊗ u` to `y' ⊗ u'` it is
`δ¹₁(y) y' ⊗ ιC u * ιC u'`. -/
theorem rTensor_coeff_zero_apply (a : Fin 0 → A ⊗[R] C) (p q : Y × U) :
    (P.rTensor ιC hC hι hιι hsum).coeff 0 a p q = P.coeff 0 0 p.1 q.1 ⊗ₜ[R] (ιC p.2 * ιC q.2) := by
  rw [Subsingleton.elim a fun i => (0 : Fin 0 → A) i ⊗ₜ[R] (0 : Fin 0 → C) i,
    rTensor_coeff_tmul_apply, List.ofFn_zero, List.prod_nil, mul_one]

/-- The operations of `P ⊗ [I_C]` of arity `n` vanish when those of `P` do; in particular
`P ⊗ [I_C]` can be boxed with every type `D` structure when the operations of `P` vanish from some
arity on. -/
theorem rTensor_coeff_eq_zero {n : ℕ} (h : P.coeff n = 0) :
    (P.rTensor ιC hC hι hιι hsum).coeff n = 0 := by
  rw [rTensor_coeff, rTensorCoeff, h, MultilinearMap.tensorMap_zero_left,
    LinearMap.compMultilinearMap_zero]

variable {P} in
/-- **Right idempotents of `P ⊗ [I_C]`.** If `P` is compatible with right idempotents `idemA` and
the idempotents of `C` are orthogonal, then `P ⊗ [I_C]` is compatible with the right idempotents
`(idemA y, u)` of its generators `y ⊗ u`, for the idempotents `ιA t ⊗ ιC u` of `A ⊗ C`. -/
theorem IsRightIdemCompatible.rTensor {T : Type*} {ιA : T → A} {idemA : Y → T}
    (hP : P.IsRightIdemCompatible ιA idemA) (hιo : ∀ u v, u ≠ v → ιC u * ιC v = 0) :
    (P.rTensor ιC hC hι hιι hsum).IsRightIdemCompatible
      (fun tu : T × U => ιA tu.1 ⊗ₜ[R] ιC tu.2) (fun p => (idemA p.1, p.2)) where
  coeff_zero_eq_zero a {p q} h := by
    rw [rTensor_coeff_zero_apply]
    by_cases hy : idemA p.1 = idemA q.1
    · rw [hιo _ _ fun hu => h (Prod.ext hy hu), TensorProduct.tmul_zero]
    · rw [hP.coeff_zero_eq_zero _ hy, TensorProduct.zero_tmul]
  coeff_update_last_mul n x p q := by
    set e := ιA (idemA q.1) ⊗ₜ[R] ιC q.2
    -- Multiplying the last input on the right by `e` is a linear map in that input.
    have hupd (x : Fin (n + 1) → A ⊗[R] C) : Function.update x (Fin.last n) (x (Fin.last n) * e) =
        fun i => Function.update (fun _ => LinearMap.id) (Fin.last n)
          (LinearMap.mulRight R e) i (x i) := by
      funext i
      by_cases hi : i = Fin.last n
      · subst hi
        simp
      · simp [hi]
    have hpure (a : Fin (n + 1) → A) (c : Fin (n + 1) → C) :
        (fun i => Function.update (fun _ => LinearMap.id) (Fin.last n)
          (LinearMap.mulRight R e) i (a i ⊗ₜ[R] c i)) =
        fun i => Function.update a (Fin.last n) (a (Fin.last n) * ιA (idemA q.1)) i ⊗ₜ[R]
          Function.update c (Fin.last n) (c (Fin.last n) * ιC q.2) i := by
      rw [← hupd]
      funext i
      by_cases hi : i = Fin.last n
      · subst hi
        simp [e, Algebra.TensorProduct.tmul_mul_tmul]
      · simp [hi]
    have hext := MultilinearMap.ext_tmul
      (f := (Matrix.entryLinearMap R (B ⊗[R] C) p q).compMultilinearMap
        (((P.rTensor ιC hC hι hιι hsum).coeff (n + 1)).compLinearMap
          (Function.update (fun _ => LinearMap.id) (Fin.last n) (LinearMap.mulRight R e))))
      (g := (Matrix.entryLinearMap R (B ⊗[R] C) p q).compMultilinearMap
        ((P.rTensor ιC hC hι hιι hsum).coeff (n + 1))) fun a c => by
      simp only [LinearMap.compMultilinearMap_apply, MultilinearMap.compLinearMap_apply,
        Matrix.entryLinearMap_apply, hpure, rTensor_coeff_tmul_apply, hP.coeff_update_last_mul,
        List.prod_ofFn_update_last_mul, mul_assoc, hιι]
    simpa [hupd] using congrArg (· x) hext

variable {P} in
/-- **Strict unitality of `P ⊗ [I_C]`.** If `P` is strictly unital for right idempotents `idemA`
and the idempotents of `C` are orthogonal, then `P ⊗ [I_C]` is strictly unital for the right
idempotents `(idemA y, u)` of its generators `y ⊗ u` and the idempotents `ιA t ⊗ ιC v` of `A ⊗ C`.
The operation `δ¹₂(y ⊗ u, ιA t ⊗ ιC v)` has the coefficient `δ¹₂(y, ιA t) y' ⊗ ιC u * ιC v * ιC u'`
at `y' ⊗ u'`, and an operation with at least two inputs, one of them `ιA t ⊗ ιC v`, is on pure
tensors in the other inputs an operation of `P` with the input `ιA t`, hence zero. -/
theorem IsStrictlyUnital.rTensor [DecidableEq Y] [DecidableEq U] {T : Type*} [DecidableEq T]
    {ιA : T → A} {idemA : Y → T} (hPu : P.IsStrictlyUnital ιA idemA)
    (hιo : ∀ u v, u ≠ v → ιC u * ιC v = 0) :
    (P.rTensor ιC hC hι hιι hsum).IsStrictlyUnital (fun tu : T × U => ιA tu.1 ⊗ₜ[R] ιC tu.2)
      (fun p => (idemA p.1, p.2)) where
  coeff_one_apply := by
    rintro ⟨t, v⟩ ⟨y, u⟩ ⟨y', u'⟩
    have hx : (fun _ : Fin 1 => ιA t ⊗ₜ[R] ιC v) =
        fun i => (fun _ : Fin 1 => ιA t) i ⊗ₜ[R] (fun _ : Fin 1 => ιC v) i :=
      rfl
    simp only [hx, rTensor_coeff_tmul_apply, hPu.coeff_one_apply, rTensor_idem, Prod.mk.injEq,
      List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
    by_cases hy : y = y' ∧ idemA y = t
    · rw [ite_eq_left hy]
      by_cases hu : u = v ∧ v = u'
      · obtain ⟨rfl, rfl⟩ := hu
        rw [hιι, hιι, ite_eq_left ⟨⟨hy.1, rfl⟩, hy.2, rfl⟩]
      · rw [ite_eq_right fun h => hu ⟨h.2.2, h.2.2.symm.trans h.1.2⟩]
        rcases not_and_or.mp hu with h | h
        · rw [hιo _ _ h, zero_mul, TensorProduct.tmul_zero]
        · rw [mul_assoc, hιo _ _ h, mul_zero, TensorProduct.tmul_zero]
    · rw [ite_eq_right hy, TensorProduct.zero_tmul, ite_eq_right fun h => hy ⟨h.1.1, h.2.1⟩]
  coeff_eq_zero {n} hn x i s hi := by
    -- With the input `ιA s.1 ⊗ ιC s.2` at `i` fixed, the operation is multilinear in the other
    -- inputs, and it vanishes on their pure tensors by the strict unitality of `P`.
    set e := ιA s.1 ⊗ₜ[R] ιC s.2
    set f := (P.rTensor ιC hC hι hιι hsum).coeff n
    have hres : f.domDomRestrict (· ≠ i) (fun _ => e) = 0 := MultilinearMap.ext_tmul fun a c => by
      set a' : Fin n → A := fun j => if h : j ≠ i then a ⟨j, h⟩ else ιA s.1
      set c' : Fin n → C := fun j => if h : j ≠ i then c ⟨j, h⟩ else ιC s.2
      have hac : (fun j => if h : j ≠ i then a ⟨j, h⟩ ⊗ₜ[R] c ⟨j, h⟩ else e) =
          fun j => a' j ⊗ₜ[R] c' j := by
        funext j
        simp only [a', c']
        split_ifs <;> rfl
      ext p q
      rw [MultilinearMap.domDomRestrict_apply, hac, rTensor_coeff_tmul_apply,
        hPu.coeff_eq_zero hn a' i s.1 (by simp [a']), Matrix.zero_apply, TensorProduct.zero_tmul]
      rfl
    calc f x = f.domDomRestrict (· ≠ i) (fun _ => e) (fun j => x j) := by
          rw [MultilinearMap.domDomRestrict_apply]
          congr 1
          funext j
          by_cases h : j = i
          · subst h
            simp [hi]
          · simp [h]
      _ = 0 := by rw [hres, _root_.zero_apply]

end RTensor

/-! ### The box tensor product with a type `DD` structure -/

section BoxTensorTypeDD

variable [Fintype Y] [Fintype U] [DecidableEq U] [CharP R 2] {T : Type*} [DecidableEq T]
  {ιA : T → A} {idemA : Y → T} (P : TypeDAStructure dA dB ιB Y) {X : Type*} [Fintype X]
  [DecidableEq X] (N : TypeDDStructure dA dC ιA ιC X)

/-- The generators `(y ⊗ u) ⊗ x` of `(P ⊗ [I_C]) ⊠_I N` are the generators `y ⊗ x` with matching
idempotents of `A`, the idempotent `u` of `C` being that of `x`. -/
private def boxTensorTypeDDEquiv :
    {p : (Y × U) × X // (idemA p.1.1, p.1.2) = N.idem p.2} ≃
      {p : Y × X // idemA p.1 = (N.idem p.2).1} where
  toFun p := ⟨(p.val.1.1, p.val.2), congrArg Prod.fst p.property⟩
  invFun p := ⟨((p.val.1, (N.idem p.val.2).2), p.val.2), Prod.ext p.property rfl⟩
  left_inv p := Subtype.ext (Prod.ext (Prod.ext rfl (congrArg Prod.snd p.property).symm) rfl)
  right_inv _ := rfl

/-- **The box tensor product `P ⊠ N` of a type `DA` bimodule with a type `DD` structure.** For a
type `DA` bimodule `^B P_A` compatible with right idempotents `idemA`, and a type `DD` structure
`N` over `A` and `C` (`TauCeti.TypeDDStructure`), with orthogonal idempotents on both sides and
those of `C` cycles summing to `1`, over a ring of characteristic two: the type `DD` structure
over `B` and `C` on the generators `y ⊗ x` with matching idempotents `idemA y = (idem x).1` of
`A`. It is the box tensor product over the idempotents of `A ⊗ C`
(`TauCeti.TypeDAStructure.boxTensorTypeD`) of the extension `P ⊗ [I_C]`
(`TauCeti.TypeDAStructure.rTensor`) with `N`, as a type `D` structure over `A ⊗ C`; the generator
`y ⊗ x` lies over the idempotent `ιB (idem y) ⊗ ιC (idem x).2`. It is defined when `N` is bounded
or the operations of `P` vanish from some arity on. When `P` and `N` are the bimodules of bordered
three-manifolds, the type `DD` bimodule of the manifold glued along a boundary component is
homotopy equivalent to `P ⊠ N` by the pairing theorem of Lipshitz, Ozsváth and Thurston, which
this file does not prove. -/
noncomputable def boxTensorTypeDD (hP : P.IsRightIdemCompatible ιA idemA)
    (hιA : ∀ s t, s ≠ t → ιA s * ιA t = 0) (hdB : IsUngradedDGAlgebra dB)
    (hC : IsUngradedDGAlgebra dC) (hι : ∀ u, dC (ιC u) = 0) (hιι : ∀ u, ιC u * ιC u = ιC u)
    (hsum : ∑ u, ιC u = 1) (hιo : ∀ u v, u ≠ v → ιC u * ιC v = 0)
    (h : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0) :
    TypeDDStructure dB dC ιB ιC {p : Y × X // idemA p.1 = (N.idem p.2).1} :=
  ((P.rTensor ιC hC hι hιι hsum).boxTensorTypeD N (hP.rTensor hιo)
    (Algebra.TensorProduct.tmul_mul_tmul_eq_zero_of_ne hιA hιo) (hdB.tensorProduct hC)
    (h.imp_right fun ⟨K, hK⟩ => ⟨K, fun k hk => P.rTensor_coeff_eq_zero (hK k hk)⟩)).reindex
    (boxTensorTypeDDEquiv N)

variable {hP : P.IsRightIdemCompatible ιA idemA} {hιA : ∀ s t, s ≠ t → ιA s * ιA t = 0}
  {hdB : IsUngradedDGAlgebra dB} {hC : IsUngradedDGAlgebra dC} {hι : ∀ u, dC (ιC u) = 0}
  {hιι : ∀ u, ιC u * ιC u = ιC u} {hsum : ∑ u, ιC u = 1} {hιo : ∀ u v, u ≠ v → ιC u * ιC v = 0}
  {h : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0}

/-- The generator `y ⊗ x` of `P ⊠ N` lies over the idempotent `ιB (idem y) ⊗ ιC (idem x).2`. -/
@[simp]
theorem boxTensorTypeDD_idem (p : {p : Y × X // idemA p.1 = (N.idem p.2).1}) :
    (P.boxTensorTypeDD N hP hιA hdB hC hι hιι hsum hιo h).idem p =
      (P.idem p.val.1, (N.idem p.val.2).2) := by
  rw [boxTensorTypeDD, TypeDStructure.reindex_idem, boxTensorTypeD_idem, rTensor_idem]
  -- The relabelling sends `y ⊗ x` back to `(y ⊗ (idem x).2) ⊗ x` by definition.
  rfl

/-- **The coefficients of `P ⊠ N`** are those of the box tensor product of `P ⊗ [I_C]` with `N`,
at the generators `(y ⊗ (idem x).2) ⊗ x`. -/
@[simp]
theorem boxTensorTypeDD_coeff (p q : {p : Y × X // idemA p.1 = (N.idem p.2).1}) :
    (P.boxTensorTypeDD N hP hιA hdB hC hι hιι hsum hιo h).coeff p q =
      (P.rTensor ιC hC hι hιι hsum).boxCoeff N ((p.val.1, (N.idem p.val.2).2), p.val.2)
        ((q.val.1, (N.idem q.val.2).2), q.val.2) := by
  rw [boxTensorTypeDD, TypeDStructure.reindex_coeff, boxTensorTypeD_coeff]
  -- The relabelling sends `y ⊗ x` back to `(y ⊗ (idem x).2) ⊗ x` by definition.
  rfl

/-- **Boundedness of `P ⊠ N`.** If the coefficients of `N` strictly increase a height on its
generators and those of `δ¹₁` of `P` strictly increase a height on its generators, then the type
`DD` structure `P ⊠ N` is bounded. -/
theorem isBounded_boxTensorTypeDD_of_lt [DecidableEq Y] (g : Y → ℕ)
    (hg : ∀ a y y', P.coeff 0 a y y' ≠ 0 → g y < g y') (k : X → ℕ)
    (hk : ∀ x x', N.coeff x x' ≠ 0 → k x < k x') :
    (P.boxTensorTypeDD N hP hιA hdB hC hι hιι hsum hιo h).IsBounded := by
  -- The operation `δ¹₁` of `P ⊗ [I_C]` from `y ⊗ u` to `y' ⊗ u'` is `δ¹₁(y) y' ⊗ ιC u * ιC u'`.
  have hg' (a : Fin 0 → A ⊗[R] C) (p q : Y × U)
      (hpq : (P.rTensor ιC hC hι hιι hsum).coeff 0 a p q ≠ 0) : g p.1 < g q.1 := by
    rw [rTensor_coeff_zero_apply] at hpq
    exact hg _ _ _ fun h0 => hpq (by rw [h0, TensorProduct.zero_tmul])
  refine TypeDStructure.isBounded_of_lt _
    (fun p => (univ.sup (fun p : Y × U => g p.1) + 1) * k p.val.2 + g p.val.1) fun p q hpq => ?_
  rw [boxTensorTypeDD_coeff] at hpq
  exact (P.rTensor ιC hC hι hιι hsum).lt_of_boxCoeff_ne_zero N (fun p => g p.1)
    (fun a p q => hg' a p q) k hk hpq

end BoxTensorTypeDD

/-! ### Homotopy invariance in the type `DD` structure -/

section Invariance

variable [Fintype Y] [Fintype U] [CharP R 2] {T : Type*}
  {ιA : T → A} (idemA : Y → T) (P : TypeDAStructure dA dB ιB Y) (hC : IsUngradedDGAlgebra dC)
  (hι : ∀ u, dC (ιC u) = 0) (hιι : ∀ u, ιC u * ιC u = ιC u) (hsum : ∑ u, ιC u = 1)
  {X X' : Type*} [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X']
  (N : TypeDDStructure dA dC ιA ιC X) (N' : TypeDDStructure dA dC ιA ιC X')

/-- The **morphism `P ⊠ F`** from `P ⊠ N` to `P ⊠ N'` induced by a matrix `F` from a type `DD`
structure `N` to a type `DD` structure `N'` over `A` and `C`: the morphism `(P ⊗ [I_C]) ⊠_I F`
(`TauCeti.TypeDAStructure.boxTensorMorphism`) of the box tensor products over the idempotents of
`A ⊗ C`, on the generators `y ⊗ x` with `idemA y = (idem x).1`, relabelled as for
`TauCeti.TypeDAStructure.boxTensorTypeDD`. -/
noncomputable def boxTensorTypeDDMorphism (F : Matrix X X' (A ⊗[R] C)) :
    Matrix {p : Y × X // idemA p.1 = (N.idem p.2).1} {q : Y × X' // idemA q.1 = (N'.idem q.2).1}
      (B ⊗[R] C) :=
  Matrix.reindex (boxTensorTypeDDEquiv N) (boxTensorTypeDDEquiv N')
    ((P.rTensor ιC hC hι hιι hsum).boxTensorMorphism (fun p => (idemA p.1, p.2)) N N' F)

/-- **The coefficients of `P ⊠ F`** are those of `(P ⊗ [I_C]) ⊠ F`, at the generators
`(y ⊗ (idem x).2) ⊗ x`. -/
@[simp]
theorem boxTensorTypeDDMorphism_apply (F : Matrix X X' (A ⊗[R] C))
    (p : {p : Y × X // idemA p.1 = (N.idem p.2).1})
    (q : {q : Y × X' // idemA q.1 = (N'.idem q.2).1}) :
    P.boxTensorTypeDDMorphism idemA hC hι hιι hsum N N' F p q =
      (P.rTensor ιC hC hι hιι hsum).boxMorphism N N' F ((p.val.1, (N.idem p.val.2).2), p.val.2)
        ((q.val.1, (N'.idem q.val.2).2), q.val.2) := by
  rw [boxTensorTypeDDMorphism, Matrix.reindex_apply, Matrix.submatrix_apply,
    boxTensorMorphism_apply]
  -- The relabelling sends `y ⊗ x` back to `(y ⊗ (idem x).2) ⊗ x` by definition.
  rfl

variable [DecidableEq U] [DecidableEq T] {idemA P N N' hC hι hιι hsum}
  {hP : P.IsRightIdemCompatible ιA idemA} {hιA : ∀ s t, s ≠ t → ιA s * ιA t = 0}
  {hdB : IsUngradedDGAlgebra dB} {hιo : ∀ u v, u ≠ v → ιC u * ιC v = 0}

/-- `P ⊠ N` is the relabelled box tensor product over the idempotents of `P ⊗ [I_C]` with `N`. -/
private theorem boxTensorTypeDD_eq_reindex (h : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0) :
    P.boxTensorTypeDD N hP hιA hdB hC hι hιι hsum hιo h =
      ((P.rTensor ιC hC hι hιι hsum).boxTensorTypeD N (hP.rTensor hιo)
        (Algebra.TensorProduct.tmul_mul_tmul_eq_zero_of_ne hιA hιo) (hdB.tensorProduct hC)
        (h.imp_right fun ⟨K, hK⟩ => ⟨K, fun k hk => P.rTensor_coeff_eq_zero (hK k hk)⟩)).reindex
        (boxTensorTypeDDEquiv N) :=
  (rfl)

/-- **`P ⊠ F` is a morphism** from `P ⊠ N` to `P ⊠ N'`. -/
theorem boxTensorTypeDDMorphism_mem_morphisms
    (h : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0)
    (h' : N'.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0) (F : Matrix X X' (A ⊗[R] C)) :
    P.boxTensorTypeDDMorphism idemA hC hι hιι hsum N N' F ∈
      TypeDStructure.morphisms (P.boxTensorTypeDD N hP hιA hdB hC hι hιι hsum hιo h)
        (P.boxTensorTypeDD N' hP hιA hdB hC hι hιι hsum hιo h') := by
  rw [boxTensorTypeDD_eq_reindex, boxTensorTypeDD_eq_reindex, boxTensorTypeDDMorphism,
    TypeDStructure.reindex_mem_morphisms_reindex_iff]
  exact (P.rTensor ιC hC hι hιι hsum).boxTensorMorphism_mem_morphisms _ _ _ _ _ F

/-- **`P ⊠ id = id` for a strictly unital bimodule**: the morphism induced by the identity morphism
of `N` is the identity morphism of `P ⊠ N`. -/
theorem IsStrictlyUnital.boxTensorTypeDDMorphism_idMorphism [DecidableEq Y]
    (hPu : P.IsStrictlyUnital ιA idemA) (h : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0) :
    P.boxTensorTypeDDMorphism idemA hC hι hιι hsum N N N.idMorphism =
      (P.boxTensorTypeDD N hP hιA hdB hC hι hιι hsum hιo h).idMorphism := by
  rw [boxTensorTypeDD_eq_reindex, TypeDStructure.idMorphism_reindex, boxTensorTypeDDMorphism,
    (hPu.rTensor hιo).boxTensorMorphism_idMorphism]

/-- **`P ⊠ –` commutes with the differential of morphisms, for a bounded bimodule.** If the
operations `δ¹_{k+1}` of `P` vanish for `k ≥ K`, then for every morphism `F` from `N` to `N'` the
differential of `P ⊠ F` is `P ⊠ ∂F`. In particular `P ⊠ F` is a homomorphism when `F` is. -/
theorem morphismDifferential_boxTensorTypeDDMorphism_of_coeff_eq_zero {K : ℕ}
    (hPK : ∀ k, K ≤ k → P.coeff k = 0) {F : Matrix X X' (A ⊗[R] C)}
    (hF : F ∈ TypeDStructure.morphisms N N') :
    TypeDStructure.morphismDifferential
        (P.boxTensorTypeDD N hP hιA hdB hC hι hιι hsum hιo (Or.inr ⟨K, hPK⟩))
        (P.boxTensorTypeDD N' hP hιA hdB hC hι hιι hsum hιo (Or.inr ⟨K, hPK⟩))
        (P.boxTensorTypeDDMorphism idemA hC hι hιι hsum N N' F) =
      P.boxTensorTypeDDMorphism idemA hC hι hιι hsum N N'
        (TypeDStructure.morphismDifferential N N' F) := by
  rw [boxTensorTypeDD_eq_reindex, boxTensorTypeDD_eq_reindex, boxTensorTypeDDMorphism,
    TypeDStructure.morphismDifferential_reindex,
    (P.rTensor ιC hC hι hιι hsum).morphismDifferential_boxTensorMorphism_of_coeff_eq_zero _ _ _ _ _
      (fun k hk => P.rTensor_coeff_eq_zero (hPK k hk)) hF,
    boxTensorTypeDDMorphism]

/-- **`P ⊠ –` commutes with the differential of morphisms, for bounded type `DD` structures.** If
heights on the generators of `N` and of `N'` strictly increase along their nonzero coefficients,
then for every morphism `F` from `N` to `N'` the differential of `P ⊠ F` is `P ⊠ ∂F`, whatever the
operations of `P`. -/
theorem morphismDifferential_boxTensorTypeDDMorphism_of_lt
    (h : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0)
    (h' : N'.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0) (g : X → ℕ)
    (hg : ∀ x y, N.coeff x y ≠ 0 → g x < g y) (g' : X' → ℕ)
    (hg' : ∀ x y, N'.coeff x y ≠ 0 → g' x < g' y) {F : Matrix X X' (A ⊗[R] C)}
    (hF : F ∈ TypeDStructure.morphisms N N') :
    TypeDStructure.morphismDifferential (P.boxTensorTypeDD N hP hιA hdB hC hι hιι hsum hιo h)
        (P.boxTensorTypeDD N' hP hιA hdB hC hι hιι hsum hιo h')
        (P.boxTensorTypeDDMorphism idemA hC hι hιι hsum N N' F) =
      P.boxTensorTypeDDMorphism idemA hC hι hιι hsum N N'
        (TypeDStructure.morphismDifferential N N' F) := by
  rw [boxTensorTypeDD_eq_reindex, boxTensorTypeDD_eq_reindex, boxTensorTypeDDMorphism,
    TypeDStructure.morphismDifferential_reindex,
    (P.rTensor ιC hC hι hιι hsum).morphismDifferential_boxTensorMorphism_of_lt _ _ _ _ _ g hg g' hg'
      hF,
    boxTensorTypeDDMorphism]

/-- The core of the homotopy invariance theorems: relabelling the homotopy invariance of the box
tensor product `Q` of `P ⊗ [I_C]` with `N` over the idempotents of `A ⊗ C`. -/
private theorem exists_boxTensorTypeDDMorphism_mul_boxTensorTypeDDMorphism_add_idMorphism_of_eq
    [DecidableEq Y] (h : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0)
    {Q : TypeDStructure (ungradedTensorDifferential dB dC) (fun su : S × U => ιB su.1 ⊗ₜ[R] ιC su.2)
      {p : (Y × U) × X // (idemA p.1.1, p.1.2) = N.idem p.2}}
    (hQ : P.boxTensorTypeDD N hP hιA hdB hC hι hιι hsum hιo h = Q.reindex (boxTensorTypeDDEquiv N))
    {F : Matrix X X' (A ⊗[R] C)} {G : Matrix X' X (A ⊗[R] C)}
    {L : Matrix {p : (Y × U) × X // (idemA p.1.1, p.1.2) = N.idem p.2}
      {p : (Y × U) × X // (idemA p.1.1, p.1.2) = N.idem p.2} (B ⊗[R] C)}
    (hL : L ∈ TypeDStructure.morphisms Q Q)
    (hkey : (P.rTensor ιC hC hι hιι hsum).boxTensorMorphism (fun p => (idemA p.1, p.2)) N N' F *
          (P.rTensor ιC hC hι hιι hsum).boxTensorMorphism (fun p => (idemA p.1, p.2)) N' N G +
        Q.idMorphism = TypeDStructure.morphismDifferential Q Q L) :
    ∃ L ∈ TypeDStructure.morphisms (P.boxTensorTypeDD N hP hιA hdB hC hι hιι hsum hιo h)
        (P.boxTensorTypeDD N hP hιA hdB hC hι hιι hsum hιo h),
      P.boxTensorTypeDDMorphism idemA hC hι hιι hsum N N' F *
          P.boxTensorTypeDDMorphism idemA hC hι hιι hsum N' N G +
        (P.boxTensorTypeDD N hP hιA hdB hC hι hιι hsum hιo h).idMorphism =
      TypeDStructure.morphismDifferential (P.boxTensorTypeDD N hP hιA hdB hC hι hιι hsum hιo h)
        (P.boxTensorTypeDD N hP hιA hdB hC hι hιι hsum hιo h) L := by
  refine ⟨Matrix.reindex (boxTensorTypeDDEquiv N) (boxTensorTypeDDEquiv N) L, ?_, ?_⟩
  · rw [hQ, TypeDStructure.reindex_mem_morphisms_reindex_iff]
    exact hL
  · rw [hQ, TypeDStructure.morphismDifferential_reindex, ← hkey,
      TypeDStructure.idMorphism_reindex, boxTensorTypeDDMorphism, boxTensorTypeDDMorphism]
    simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.submatrix_add,
      Pi.add_apply]

/-- **Homotopy invariance of the box tensor product of a bounded type `DA` bimodule with a type
`DD` structure, in the type `DD` structure.** Over a ring of characteristic two, let `P` be
strictly unital and compatible with right idempotents `idemA`, the idempotents of `A` and of `C`
orthogonal, those of `C` cycles summing to `1`, and the operations `δ¹_{k+1}` of `P` vanish for
`k ≥ K`. Let `F` from `N` to `N'` and `G` from `N'` to `N` be homomorphisms of type `DD` structures,
and `H` a morphism with `∂H = F * G + id`. Then `(P ⊠ F) * (P ⊠ G)` is homotopic to the identity
of `P ⊠ N`:

`(P ⊠ F) * (P ⊠ G) + id = ∂L`

for a morphism `L` from `P ⊠ N` to itself. Together with the same statement for `G * F`, and with
`P ⊠ F` and `P ⊠ G` homomorphisms
(`TauCeti.TypeDAStructure.morphismDifferential_boxTensorTypeDDMorphism_of_coeff_eq_zero`), a
homotopy equivalence from `N` to `N'` induces one from `P ⊠ N` to `P ⊠ N'`. -/
theorem exists_boxTensorTypeDDMorphism_mul_boxTensorTypeDDMorphism_add_idMorphism_of_coeff_eq_zero
    [DecidableEq Y] (hPu : P.IsStrictlyUnital ιA idemA) {K : ℕ}
    (hPK : ∀ k, K ≤ k → P.coeff k = 0) {F : Matrix X X' (A ⊗[R] C)}
    {G : Matrix X' X (A ⊗[R] C)} {H : Matrix X X (A ⊗[R] C)}
    (hF : F ∈ TypeDStructure.morphisms N N')
    (hF' : TypeDStructure.morphismDifferential N N' F = 0)
    (hG : G ∈ TypeDStructure.morphisms N' N)
    (hG' : TypeDStructure.morphismDifferential N' N G = 0)
    (hH : H ∈ TypeDStructure.morphisms N N)
    (hH' : TypeDStructure.morphismDifferential N N H = F * G + N.idMorphism) :
    ∃ L ∈ TypeDStructure.morphisms
        (P.boxTensorTypeDD N hP hιA hdB hC hι hιι hsum hιo (Or.inr ⟨K, hPK⟩))
        (P.boxTensorTypeDD N hP hιA hdB hC hι hιι hsum hιo (Or.inr ⟨K, hPK⟩)),
      P.boxTensorTypeDDMorphism idemA hC hι hιι hsum N N' F *
          P.boxTensorTypeDDMorphism idemA hC hι hιι hsum N' N G +
        (P.boxTensorTypeDD N hP hιA hdB hC hι hιι hsum hιo (Or.inr ⟨K, hPK⟩)).idMorphism =
      TypeDStructure.morphismDifferential
        (P.boxTensorTypeDD N hP hιA hdB hC hι hιι hsum hιo (Or.inr ⟨K, hPK⟩))
        (P.boxTensorTypeDD N hP hιA hdB hC hι hιι hsum hιo (Or.inr ⟨K, hPK⟩)) L := by
  set P' := P.rTensor ιC hC hι hιι hsum
  have hPK' : ∀ k, K ≤ k → P'.coeff k = 0 := fun k hk => P.rTensor_coeff_eq_zero (hPK k hk)
  exact exists_boxTensorTypeDDMorphism_mul_boxTensorTypeDDMorphism_add_idMorphism_of_eq
    (Or.inr ⟨K, hPK⟩) (boxTensorTypeDD_eq_reindex _)
    (Submodule.add_mem _ (P'.submatrix_boxCompHomotopy_mem_morphisms _ _ _ _ _ F G)
      (P'.boxTensorMorphism_mem_morphisms _ _ _ _ _ H))
    (P'.boxTensorMorphism_mul_boxTensorMorphism_add_idMorphism_of_coeff_eq_zero (hPu.rTensor hιo)
      _ _ _ _ hPK' hF hF' hG hG' hH hH')

/-- **Homotopy invariance of the box tensor product of a type `DA` bimodule with bounded type
`DD` structures, in the type `DD` structure.** Over a ring of characteristic two, let `P` be
strictly unital and compatible with right idempotents `idemA`, the idempotents of `A` and of `C`
orthogonal, those of `C` cycles summing to `1`, and heights on the generators of `N` and of `N'`
strictly increase along their nonzero coefficients. Let `F` from `N` to `N'` and `G` from `N'` to
`N` be homomorphisms of type `DD` structures, and `H` a morphism with `∂H = F * G + id`. Then

`(P ⊠ F) * (P ⊠ G) + id = ∂L`

for a morphism `L` from `P ⊠ N` to itself, whatever the operations of `P`. -/
theorem exists_boxTensorTypeDDMorphism_mul_boxTensorTypeDDMorphism_add_idMorphism_of_lt
    [DecidableEq Y] (hPu : P.IsStrictlyUnital ιA idemA)
    (h : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0) (g : X → ℕ)
    (hg : ∀ x y, N.coeff x y ≠ 0 → g x < g y) (g' : X' → ℕ)
    (hg' : ∀ x y, N'.coeff x y ≠ 0 → g' x < g' y) {F : Matrix X X' (A ⊗[R] C)}
    {G : Matrix X' X (A ⊗[R] C)} {H : Matrix X X (A ⊗[R] C)}
    (hF : F ∈ TypeDStructure.morphisms N N')
    (hF' : TypeDStructure.morphismDifferential N N' F = 0)
    (hG : G ∈ TypeDStructure.morphisms N' N)
    (hG' : TypeDStructure.morphismDifferential N' N G = 0)
    (hH : H ∈ TypeDStructure.morphisms N N)
    (hH' : TypeDStructure.morphismDifferential N N H = F * G + N.idMorphism) :
    ∃ L ∈ TypeDStructure.morphisms (P.boxTensorTypeDD N hP hιA hdB hC hι hιι hsum hιo h)
        (P.boxTensorTypeDD N hP hιA hdB hC hι hιι hsum hιo h),
      P.boxTensorTypeDDMorphism idemA hC hι hιι hsum N N' F *
          P.boxTensorTypeDDMorphism idemA hC hι hιι hsum N' N G +
        (P.boxTensorTypeDD N hP hιA hdB hC hι hιι hsum hιo h).idMorphism =
      TypeDStructure.morphismDifferential (P.boxTensorTypeDD N hP hιA hdB hC hι hιι hsum hιo h)
        (P.boxTensorTypeDD N hP hιA hdB hC hι hιι hsum hιo h) L := by
  set P' := P.rTensor ιC hC hι hιι hsum
  have hN : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P'.coeff k = 0 :=
    h.imp_right fun ⟨K, hK⟩ => ⟨K, fun k hk => P.rTensor_coeff_eq_zero (hK k hk)⟩
  exact exists_boxTensorTypeDDMorphism_mul_boxTensorTypeDDMorphism_add_idMorphism_of_eq h
    (boxTensorTypeDD_eq_reindex h)
    (Submodule.add_mem _ (P'.submatrix_boxCompHomotopy_mem_morphisms _ _ _ hN hN F G)
      (P'.boxTensorMorphism_mem_morphisms _ _ _ hN hN H))
    (P'.boxTensorMorphism_mul_boxTensorMorphism_add_idMorphism_of_lt (hPu.rTensor hιo) _ _ _ _
      g hg g' hg' hF hF' hG hG' hH hH')

end Invariance

/-! ### The identity bimodule is a unit -/

section Identity

variable [Fintype U] [CharP R 2] {T : Type*} [Fintype T] {ιA : T → A}

/-- **`[I_A] ⊗ [I_C] = [I_{A ⊗ C}]`.** The extension of the identity bimodule of `A` by the identity
of `C` is the identity bimodule of `A ⊗ C`, for its idempotents `ιA t ⊗ ιC u`: both have the
generators `t ⊗ u`, and their single operation `δ¹₂` has the coefficient
`ιA t * a * ιA t' ⊗ ιC u * c * ιC u'` from `t ⊗ u` to `t' ⊗ u'` at the input `a ⊗ c`. -/
theorem rTensor_identity (hdA : IsUngradedDGAlgebra dA) (hιA : ∀ t, dA (ιA t) = 0)
    (hιAι : ∀ t, ιA t * ιA t = ιA t) (hsumA : ∑ t, ιA t = 1) (hC : IsUngradedDGAlgebra dC)
    (hι : ∀ u, dC (ιC u) = 0) (hιι : ∀ u, ιC u * ιC u = ιC u) (hsum : ∑ u, ιC u = 1) :
    (identity ιA hdA hιA hιAι hsumA).rTensor ιC hC hι hιι hsum =
      identity (fun tu : T × U => ιA tu.1 ⊗ₜ[R] ιC tu.2) (hdA.tensorProduct hC)
        (fun tu : T × U => ungradedTensorDifferential_tmul_eq_zero (hιA tu.1) (hι tu.2))
        (fun tu : T × U => (IsIdempotentElem.tmul (hιAι tu.1) (hιι tu.2)).eq)
        (Algebra.TensorProduct.sum_tmul_eq_one hsumA hsum) := by
  refine TypeDAStructure.ext (funext fun p => by rw [rTensor_idem, identity_idem, identity_idem])
    (funext fun n => MultilinearMap.ext_tmul fun a c => ?_)
  ext p q
  rw [rTensor_coeff_tmul_apply]
  rcases eq_or_ne n 1 with rfl | hn
  · simp [Algebra.TensorProduct.tmul_mul_tmul]
  · rw [identity_coeff_eq_zero _ _ _ _ hn, identity_coeff_eq_zero _ _ _ _ hn]
    simp

variable [DecidableEq U] [DecidableEq T] {X : Type*} [Fintype X] [DecidableEq X]

/-- **`[I] ⊠ N` is `N`.** For the identity bimodule `[I]` of `A`
(`TauCeti.TypeDAStructure.identity`), whose idempotents are orthogonal cycles summing to `1`, and a
type `DD` structure `N` over `A` and `C`, the generators of `[I] ⊠ N` are the pairs
`(idem x).1 ⊗ x`, identified with the generators `x` of `N` by `p ↦ p.2`, and this identification
carries the coefficients of `[I] ⊠ N` to those of `N`. It also carries the idempotents
(`TauCeti.TypeDAStructure.boxTensorTypeDD_identity_idem`), so it is an isomorphism of type `DD`
structures. -/
theorem boxTensorTypeDD_identity_coeff (hdA : IsUngradedDGAlgebra dA) (hιA : ∀ t, dA (ιA t) = 0)
    (hιAι : ∀ t, ιA t * ιA t = ιA t) (hsumA : ∑ t, ιA t = 1)
    (hιAo : ∀ s t, s ≠ t → ιA s * ιA t = 0) (hC : IsUngradedDGAlgebra dC)
    (hι : ∀ u, dC (ιC u) = 0) (hιι : ∀ u, ιC u * ιC u = ιC u) (hsum : ∑ u, ιC u = 1)
    (hιo : ∀ u v, u ≠ v → ιC u * ιC v = 0) (N : TypeDDStructure dA dC ιA ιC X)
    (p q : {p : T × X // id p.1 = (N.idem p.2).1}) :
    ((identity ιA hdA hιA hιAι hsumA).boxTensorTypeDD N
        (isRightIdemCompatible_identity hdA hιA hιAι hsumA) hιAo hdA hC hι hιι hsum hιo
        (Or.inr (exists_forall_ge_identity_coeff_eq_zero hdA hιA hιAι hsumA))).coeff p q =
      N.coeff p.val.2 q.val.2 := by
  rw [boxTensorTypeDD_coeff, rTensor_identity hdA hιA hιAι hsumA hC hι hιι hsum,
    boxCoeff_identity (hdA.tensorProduct hC)
      (fun tu : T × U => ungradedTensorDifferential_tmul_eq_zero (hιA tu.1) (hι tu.2))
      (fun tu : T × U => (IsIdempotentElem.tmul (hιAι tu.1) (hιι tu.2)).eq)
      (Algebra.TensorProduct.sum_tmul_eq_one hsumA hsum)
      (Algebra.TensorProduct.tmul_mul_tmul_eq_zero_of_ne hιAo hιo),
    ite_eq_left ⟨Prod.ext p.property rfl, Prod.ext q.property rfl⟩]

/-- The idempotent of a generator `(idem x).1 ⊗ x` of `[I] ⊠ N` is the idempotent of `x`. -/
theorem boxTensorTypeDD_identity_idem (hdA : IsUngradedDGAlgebra dA) (hιA : ∀ t, dA (ιA t) = 0)
    (hιAι : ∀ t, ιA t * ιA t = ιA t) (hsumA : ∑ t, ιA t = 1)
    (hιAo : ∀ s t, s ≠ t → ιA s * ιA t = 0) (hC : IsUngradedDGAlgebra dC)
    (hι : ∀ u, dC (ιC u) = 0) (hιι : ∀ u, ιC u * ιC u = ιC u) (hsum : ∑ u, ιC u = 1)
    (hιo : ∀ u v, u ≠ v → ιC u * ιC v = 0) (N : TypeDDStructure dA dC ιA ιC X)
    (p : {p : T × X // id p.1 = (N.idem p.2).1}) :
    ((identity ιA hdA hιA hιAι hsumA).boxTensorTypeDD N
        (isRightIdemCompatible_identity hdA hιA hιAι hsumA) hιAo hdA hC hι hιι hsum hιo
        (Or.inr (exists_forall_ge_identity_coeff_eq_zero hdA hιA hιAι hsumA))).idem p =
      N.idem p.val.2 := by
  rw [boxTensorTypeDD_idem, identity_idem]
  exact Prod.ext p.property rfl

end Identity

end TypeDAStructure

end TauCeti
