/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.TypeA.BoxTypeDA
public import TauCeti.LowDimTopology.Bordered.TypeDA.Identity
public import TauCeti.LowDimTopology.Bordered.TypeDA.Equivalence
public import TauCeti.LowDimTopology.Bordered.TypeDD
import TauCeti.Algebra.BigOperators.Group.List
import TauCeti.Algebra.BigOperators.Ring.List
import TauCeti.LinearAlgebra.Multilinear.Comp.Split
import TauCeti.LinearAlgebra.Multilinear.ContractNth
import TauCeti.LinearAlgebra.Multilinear.TensorProduct
import TauCeti.LowDimTopology.Bordered.TypeDA.Box.Bounded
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
  operations of `P` vanish from some arity on. It is bounded when `P` is left bounded and `N` is
  bounded (`TauCeti.TypeDAStructure.IsLeftBounded.isBounded_boxTensorTypeDD`), since `P ⊗ [I_C]` is
  then left bounded (`TauCeti.TypeDAStructure.IsLeftBounded.rTensor`); in particular when `N` and
  `δ¹₁` of `P` strictly increase heights
  (`TauCeti.TypeDAStructure.isBounded_boxTensorTypeDD_of_lt`).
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
  structures induces a homotopy equivalence of their box tensor products with `P`.
* **Homotopy invariance in the type `DA` bimodule.** A homomorphism `f : P → P'` of type `DA`
  bimodules extends to a homomorphism `f ⊗ [I_C]` from `P ⊗ [I_C]` to `P' ⊗ [I_C]`
  (`TauCeti.TypeDAHom.rTensor`), with the coefficients of `f` placed in the idempotent blocks of
  the products of the `C` inputs, and so does a homotopy (`TauCeti.TypeDAHom.Homotopy.rTensor`).
  As for `P ⊗ [I_C]`, the relations of `f ⊗ [I_C]` on pure tensors are those of `f` plus twice a
  Leibniz expansion. The extension respects composites and identities
  (`TauCeti.TypeDAHom.rTensor_comp`, `TauCeti.TypeDAHom.rTensor_id`). The morphisms `f ⊠ N` and
  `H ⊠ N` of `P ⊠ N` (`TauCeti.TypeDAHom.boxTensorTypeDDMorphism`) are `(f ⊗ [I_C]) ⊠_I N` and
  `(H ⊗ [I_C]) ⊠_I N` relabelled, and the homotopy invariance of `Q ⊠_I N` in the type `DA`
  bimodule `Q` (`TauCeti.LowDimTopology.Bordered.TypeDA.Equivalence`) gives
  `∂(H ⊠ N) = (f ⊠ N) * (g ⊠ N) + id` for a homotopy `H` between `g ∘ f` and the identity, when
  `N` is bounded or the operations of `P` and the coefficients of `f`, `g` and `H` vanish from
  some arity on. So, with the idempotents of `A` and of `C` orthogonal, a homotopy equivalence of
  type `DA` bimodules compatible with right idempotents induces a homotopy equivalence of their
  box tensor products with `N`, when `N` is bounded or the operations of both bimodules and the
  coefficients of both maps and both homotopies vanish from some arity on.

## Main definitions

* `TauCeti.TypeDAStructure.rTensor`: the type `DA` bimodule `P ⊗ [I_C]` over `B ⊗ C` and `A ⊗ C`.
* `TauCeti.TypeDAStructure.boxTensorTypeDD`: the type `DD` structure `P ⊠ N` over `B` and `C`.
* `TauCeti.TypeDAStructure.boxTensorTypeDDEquiv`: the generators of `(P ⊗ [I_C]) ⊠_I N` are those
  of `P ⊠ N`.
* `TauCeti.TypeDAStructure.boxTensorTypeDDMorphism`: the morphism `P ⊠ F` from `P ⊠ N` to
  `P ⊠ N'`.
* `TauCeti.TypeDAHom.rTensor` and `TauCeti.TypeDAHom.Homotopy.rTensor`: the extensions
  `f ⊗ [I_C]` and `H ⊗ [I_C]` of a homomorphism and of a homotopy.
* `TauCeti.TypeDAHom.boxTensorTypeDDMorphism` and
  `TauCeti.TypeDAHom.Homotopy.boxTensorTypeDDMorphism`: the morphisms `f ⊠ N` and `H ⊠ N` from
  `P ⊠ N` to `P' ⊠ N`.

## Main results

* `TauCeti.TypeDAStructure.rTensor_coeff_tmul_apply`: the operations of `P ⊗ [I_C]` on pure
  tensors.
* `TauCeti.TypeDAStructure.IsRightIdemCompatible.rTensor`: `P ⊗ [I_C]` is compatible with right
  idempotents when `P` is.
* `TauCeti.TypeDAStructure.IsLeftBounded.rTensor`: `P ⊗ [I_C]` is left bounded when `P` is.
* `TauCeti.TypeDAStructure.rTensor_identity`: `[I_A] ⊗ [I_C] = [I_{A ⊗ C}]`.
* `TauCeti.TypeDAStructure.boxTensorTypeDD_coeff`: the coefficients of `P ⊠ N`.
* `TauCeti.TypeDAStructure.IsLeftBounded.isBounded_boxTensorTypeDD`,
  `TauCeti.TypeDAStructure.isBounded_boxTensorTypeDD_or` and
  `TauCeti.TypeDAStructure.isBounded_boxTensorTypeDD_of_lt`: boundedness of `P ⊠ N`.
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
* `TauCeti.TypeDAHom.rTensor_comp` and `TauCeti.TypeDAHom.rTensor_id`:
  `(g ∘ f) ⊗ [I_C] = (g ⊗ [I_C]) ∘ (f ⊗ [I_C])` and `id ⊗ [I_C] = id`.
* `TauCeti.TypeDAHom.morphismDifferential_boxTensorTypeDDMorphism_eq_zero` and
  `TauCeti.TypeDAHom.Homotopy.morphismDifferential_boxTensorTypeDDMorphism_eq_add`: `f ⊠ N` is a
  homomorphism of type `DD` structures, and `∂(H ⊠ N) = f ⊠ N + g ⊠ N`.
* `TauCeti.TypeDAHom.boxTensorTypeDDMorphism_comp` and
  `TauCeti.TypeDAHom.boxTensorTypeDDMorphism_id`: `(g ∘ f) ⊠ N = (f ⊠ N) * (g ⊠ N)` and
  `id ⊠ N = id`.
* `TauCeti.TypeDAHom.Homotopy.morphismDifferential_boxTensorTypeDDMorphism_eq_mul_add_idMorphism`:
  homotopy invariance of `P ⊠ N` in the type `DA` bimodule `P`.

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
  {ιC : U → C} {Y Y' Y'' : Type*}

/-! ### Extending a type `DA` bimodule by the identity of a second algebra -/

section RTensor

variable (ιC) in
/-- The bilinear map `(M, c) ↦ M ⊗ₖₜ (ιC u * c * ιC u')_{u, u'}`, the Kronecker product of a
coefficient matrix of `P` or of a morphism with the idempotent blocks of an element of `C`
(`TauCeti.blockLinear`): a coefficient matrix of `P ⊗ [I_C]` or of the extended morphism. -/
private noncomputable def blockTensor :
    Matrix Y Y' B →ₗ[R] C →ₗ[R] Matrix (Y × U) (Y' × U) (B ⊗[R] C) :=
  (Matrix.kroneckerTMulBilinear (R := R) R).compl₂ (blockLinear ιC)

private theorem blockTensor_eq (M : Matrix Y Y' B) (c : C) :
    blockTensor (R := R) ιC M c = M ⊗ₖₜ[R] blockLinear (R := R) ιC c :=
  (rfl)

private theorem blockTensor_apply (M : Matrix Y Y' B) (c : C) (p : Y × U) (q : Y' × U) :
    blockTensor (R := R) ιC M c p q = M p.1 q.1 ⊗ₜ[R] (ιC p.2 * c * ιC q.2) := by
  rw [blockTensor_eq, Matrix.kroneckerMap_apply, blockLinear_apply]

private theorem blockTensor_mul [Fintype Y'] [Fintype U] (hιι : ∀ u, ιC u * ιC u = ιC u)
    (hsum : ∑ u, ιC u = 1) (M : Matrix Y Y' B) (M' : Matrix Y' Y'' B) (c c' : C) :
    blockTensor (R := R) ιC M c * blockTensor ιC M' c' = blockTensor ιC (M * M') (c * c') := by
  rw [blockTensor_eq, blockTensor_eq, ← Matrix.mul_kroneckerTMul_mul,
    blockLinear_mul_blockLinear hιι hsum, blockTensor_eq]

/-- The differential `dB ⊗ 1 + 1 ⊗ dC` of a block: the idempotents of `C` are cycles. -/
private theorem map_blockTensor (hC : IsUngradedDGAlgebra dC) (hι : ∀ u, dC (ιC u) = 0)
    (M : Matrix Y Y' B) (c : C) :
    (blockTensor (R := R) ιC M c).map (ungradedTensorDifferential dB dC) =
      blockTensor ιC (M.map dB) c + blockTensor ιC M (dC c) := by
  have hblock : (blockLinear (R := R) ιC c).map dC = blockLinear (R := R) ιC (dC c) := by
    ext s t
    simp [hC.map_mul, hι]
  rw [blockTensor_eq, Matrix.kroneckerTMul_map_ungradedTensorDifferential, hblock,
    blockTensor_eq, blockTensor_eq]

variable (ιC) in
/-- The extension of a family of coefficient matrices by the identity of `C`:
`φ(a₁ ⊗ c₁, …, aₙ ⊗ cₙ)` from `y ⊗ u` to `y' ⊗ u'` is `φ(a₁, …, aₙ) y y' ⊗ ιC u * c₁ ⋯ cₙ * ιC u'`.
For the operations of `P` these are the operations of `P ⊗ [I_C]`, and for the coefficients of a
homomorphism `f` those of `f ⊗ [I_C]`. -/
private noncomputable def rTensorFamily
    (φ : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (Matrix Y Y' B)) (n : ℕ) :
    MultilinearMap (RingHom.id R) (fun _ : Fin n => A ⊗[R] C)
      (Matrix (Y × U) (Y' × U) (B ⊗[R] C)) :=
  (TensorProduct.lift (blockTensor ιC)).compMultilinearMap
    ((φ n).tensorMap (MultilinearMap.mkPiAlgebraFin R n C))

section Family

variable (φ : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (Matrix Y Y' B))

private theorem rTensorFamily_tmul (n : ℕ) (a : Fin n → A) (c : Fin n → C) :
    rTensorFamily ιC φ n (fun i => a i ⊗ₜ[R] c i) = blockTensor ιC (φ n a) (List.ofFn c).prod := by
  simp [rTensorFamily, MultilinearMap.tensorMap_apply_tmul, MultilinearMap.mkPiAlgebraFin_apply]

/-- To compare linear images of an entry of the extension of a family, it suffices to compare
them on pure tensors. -/
private theorem rTensorFamily_entry_ext {W : Type*} [AddCommGroup W] [Module R W]
    (L₁ L₂ : B ⊗[R] C →ₗ[R] W) {n : ℕ} (p : Y × U) (q : Y' × U)
    (h : ∀ (a : Fin n → A) (c : Fin n → C),
      L₁ (rTensorFamily ιC φ n (fun i => a i ⊗ₜ[R] c i) p q) =
        L₂ (rTensorFamily ιC φ n (fun i => a i ⊗ₜ[R] c i) p q))
    (x : Fin n → A ⊗[R] C) : L₁ (rTensorFamily ιC φ n x p q) = L₂ (rTensorFamily ιC φ n x p q) := by
  have := MultilinearMap.ext_tmul
    (f := (L₁ ∘ₗ Matrix.entryLinearMap R (B ⊗[R] C) p q).compMultilinearMap (rTensorFamily ιC φ n))
    (g := (L₂ ∘ₗ Matrix.entryLinearMap R (B ⊗[R] C) p q).compMultilinearMap (rTensorFamily ιC φ n))
    fun a c => by simpa using h a c
  simpa using congrArg (· x) this

/-- The coefficients of the extension of a family from `y ⊗ u` lie in the summand of
`ιB (idem y) ⊗ ιC u` on the left when those of the family from `y` lie in that of `ιB (idem y)`. -/
private theorem idem_mul_rTensorFamily (hιι : ∀ u, ιC u * ιC u = ιC u) (idem : Y → S)
    (h : ∀ n a y y', ιB (idem y) * φ n a y y' = φ n a y y') (n : ℕ) (x : Fin n → A ⊗[R] C)
    (p : Y × U) (q : Y' × U) :
    (ιB (idem p.1) ⊗ₜ[R] ιC p.2) * rTensorFamily ιC φ n x p q = rTensorFamily ιC φ n x p q := by
  refine rTensorFamily_entry_ext φ (LinearMap.mulLeft R (ιB (idem p.1) ⊗ₜ[R] ιC p.2))
    LinearMap.id p q (fun a c => ?_) x
  simp only [rTensorFamily_tmul, blockTensor_apply, LinearMap.mulLeft_apply, LinearMap.id_apply,
    Algebra.TensorProduct.tmul_mul_tmul, h, ← mul_assoc, hιι]

/-- The coefficients of the extension of a family to `y' ⊗ u'` lie in the summand of
`ιB (idem y') ⊗ ιC u'` on the right when those of the family to `y'` lie in that of
`ιB (idem y')`. -/
private theorem rTensorFamily_mul_idem (hιι : ∀ u, ιC u * ιC u = ιC u) (idem : Y' → S)
    (h : ∀ n a y y', φ n a y y' * ιB (idem y') = φ n a y y') (n : ℕ) (x : Fin n → A ⊗[R] C)
    (p : Y × U) (q : Y' × U) :
    rTensorFamily ιC φ n x p q * (ιB (idem q.1) ⊗ₜ[R] ιC q.2) = rTensorFamily ιC φ n x p q := by
  refine rTensorFamily_entry_ext φ (LinearMap.mulRight R (ιB (idem q.1) ⊗ₜ[R] ιC q.2))
    LinearMap.id p q (fun a c => ?_) x
  simp only [rTensorFamily_tmul, blockTensor_apply, LinearMap.mulRight_apply, LinearMap.id_apply,
    Algebra.TensorProduct.tmul_mul_tmul, h, mul_assoc, hιι]

/-- The extension of a family vanishes in arity `n` when the family does. -/
private theorem rTensorFamily_eq_zero {n : ℕ} (h : φ n = 0) : rTensorFamily ιC φ n = 0 := by
  rw [rTensorFamily, h, MultilinearMap.tensorMap_zero_left, LinearMap.compMultilinearMap_zero]

variable {φ} in
/-- The extension of a family vanishes from some arity on when the family does: the form of the
boundedness hypotheses of box tensor products, with `p` the boundedness of the other factor. -/
private theorem or_exists_rTensorFamily_eq_zero {p : Prop}
    (h : p ∨ ∃ K, ∀ k, K ≤ k → φ k = 0) : p ∨ ∃ K, ∀ k, K ≤ k → rTensorFamily ιC φ k = 0 :=
  h.imp_right fun ⟨K, hK⟩ => ⟨K, fun k hk => rTensorFamily_eq_zero φ (hK k hk)⟩

/-- The extension of a family is additive in the family. -/
private theorem rTensorFamily_add
    (ψ : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (Matrix Y Y' B)) (n : ℕ) :
    rTensorFamily ιC (fun k => φ k + ψ k) n = rTensorFamily ιC φ n + rTensorFamily ιC ψ n :=
  MultilinearMap.ext_tmul fun a c => by
    simp only [rTensorFamily_tmul, _root_.add_apply, map_add, LinearMap.add_apply]

/-- The differential terms of the extension of a family on pure tensors: those of the family, and
the Leibniz expansion of `dC (c₁ ⋯ cₙ)`. -/
private theorem ungradedStasheffDiff_rTensorFamily_tmul (hC : IsUngradedDGAlgebra dC) (n : ℕ)
    (a : Fin n → A) (c : Fin n → C) :
    ungradedStasheffDiff (rTensorFamily ιC φ) (ungradedTensorDifferential dA dC) n
        (fun i => a i ⊗ₜ[R] c i) =
      blockTensor ιC (ungradedStasheffDiff φ dA n a) (List.ofFn c).prod +
        blockTensor ιC (φ n a) (dC (List.ofFn c).prod) := by
  rw [ungradedStasheffDiff_def, ungradedStasheffDiff_def, map_prod_ofFn_of_leibniz dC hC.map_mul,
    map_sum, LinearMap.sum_apply, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  -- Updating a tuple of pure tensors at `l` by a pure tensor updates both factor tuples.
  have hu (x : A) (y : C) : Function.update (fun i => a i ⊗ₜ[R] c i) l (x ⊗ₜ[R] y) =
      fun i => Function.update a l x i ⊗ₜ[R] Function.update c l y i :=
    funext fun i => (Function.apply_update₂ (fun _ => (· ⊗ₜ[R] ·)) a c l x y i).symm
  rw [ungradedTensorDifferential_tmul, MultilinearMap.map_update_add, hu, hu, rTensorFamily_tmul,
    rTensorFamily_tmul, Function.update_eq_self, Function.update_eq_self]

/-- The product terms of the extension of a family on pure tensors: contracting adjacent pure
tensors multiplies adjacent entries of both factor tuples, and keeps the ordered product of the
`C` entries. -/
private theorem ungradedStasheffMul_rTensorFamily_tmul (n : ℕ) (a : Fin n → A) (c : Fin n → C) :
    ungradedStasheffMul (rTensorFamily ιC φ) n (fun i => a i ⊗ₜ[R] c i) =
      blockTensor ιC (ungradedStasheffMul φ n a) (List.ofFn c).prod := by
  cases n with
  | zero => simp
  | succ n =>
    rw [ungradedStasheffMul_succ, ungradedStasheffMul_succ, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [funext (Algebra.TensorProduct.contractNth_tmul (R := R) l.castSucc a c), rTensorFamily_tmul,
      List.prod_ofFn_contractNth]

/-- The products of the extensions of two families along the splits of `n` inputs, on pure
tensors: the extension of the products of the families. -/
private theorem sum_rTensorFamily_mul_rTensorFamily_tmul [Fintype Y'] [Fintype U]
    (hιι : ∀ u, ιC u * ιC u = ιC u) (hsum : ∑ u, ιC u = 1)
    (ψ : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (Matrix Y' Y'' B)) (n : ℕ)
    (a : Fin n → A) (c : Fin n → C) :
    ∑ k : Fin (n + 1), rTensorFamily ιC φ k
        (fun l => (fun i => a i ⊗ₜ[R] c i) ⟨l, l.isLt.trans_le k.is_le⟩) *
      rTensorFamily ιC ψ (n - k)
        (fun l => (fun i => a i ⊗ₜ[R] c i) ⟨k + l, lt_tsub_iff_left.mp l.isLt⟩) =
      blockTensor ιC (∑ k : Fin (n + 1), φ k (fun l => a ⟨l, l.isLt.trans_le k.is_le⟩) *
        ψ (n - k) (fun l => a ⟨k + l, lt_tsub_iff_left.mp l.isLt⟩)) (List.ofFn c).prod := by
  rw [map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [rTensorFamily_tmul, blockTensor_mul hιι hsum,
    List.prod_ofFn_mul_prod_ofFn (Nat.lt_succ_iff.mp k.isLt) c]

/-- **Right idempotents of the extension of a family.** If a family is compatible with right
idempotents `idemA` and `idemA'` and the idempotents of `C` are orthogonal, its extension by the
identity of `C` is compatible with the right idempotents `(idemA y, u)` and `(idemA' y', u')` of
the generators `y ⊗ u` and `y' ⊗ u'`, for the idempotents `ιA t ⊗ ιC u` of `A ⊗ C`. -/
private theorem isRightIdemCompatibleFamily_rTensorFamily {T : Type*} {ιA : T → A}
    {idemA : Y → T} {idemA' : Y' → T} (hφ : IsRightIdemCompatibleFamily φ ιA idemA idemA')
    (hιι : ∀ u, ιC u * ιC u = ιC u) (hιo : ∀ u v, u ≠ v → ιC u * ιC v = 0) :
    IsRightIdemCompatibleFamily (rTensorFamily ιC φ) (fun tu : T × U => ιA tu.1 ⊗ₜ[R] ιC tu.2)
      (fun p => (idemA p.1, p.2)) (fun p => (idemA' p.1, p.2)) where
  coeff_zero_eq_zero a {p q} h := by
    rw [Subsingleton.elim a fun i => (0 : Fin 0 → A) i ⊗ₜ[R] (0 : Fin 0 → C) i,
      rTensorFamily_tmul, blockTensor_apply, List.ofFn_zero, List.prod_nil, mul_one]
    by_cases hy : idemA p.1 = idemA' q.1
    · rw [hιo _ _ fun hu => h (Prod.ext hy hu), TensorProduct.tmul_zero]
    · rw [hφ.coeff_zero_eq_zero _ hy, TensorProduct.zero_tmul]
  coeff_update_last_mul n x p q := by
    set e := ιA (idemA' q.1) ⊗ₜ[R] ιC q.2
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
        fun i => Function.update a (Fin.last n) (a (Fin.last n) * ιA (idemA' q.1)) i ⊗ₜ[R]
          Function.update c (Fin.last n) (c (Fin.last n) * ιC q.2) i := by
      rw [← hupd]
      funext i
      by_cases hi : i = Fin.last n
      · subst hi
        simp [e, Algebra.TensorProduct.tmul_mul_tmul]
      · simp [hi]
    have hext := MultilinearMap.ext_tmul
      (f := (Matrix.entryLinearMap R (B ⊗[R] C) p q).compMultilinearMap
        ((rTensorFamily ιC φ (n + 1)).compLinearMap
          (Function.update (fun _ => LinearMap.id) (Fin.last n) (LinearMap.mulRight R e))))
      (g := (Matrix.entryLinearMap R (B ⊗[R] C) p q).compMultilinearMap
        (rTensorFamily ιC φ (n + 1))) fun a c => by
      simp only [LinearMap.compMultilinearMap_apply, MultilinearMap.compLinearMap_apply,
        Matrix.entryLinearMap_apply, hpure, rTensorFamily_tmul, blockTensor_apply,
        hφ.coeff_update_last_mul, List.prod_ofFn_update_last_mul, mul_assoc, hιι]
    simpa [hupd] using congrArg (· x) hext

end Family

variable [Fintype Y] (P : TypeDAStructure dA dB ιB Y)

/-- The composite terms of `P ⊗ [I_C]` on pure tensors. -/
private theorem typeDAComp_rTensorFamily_tmul [Fintype U] (hιι : ∀ u, ιC u * ιC u = ιC u)
    (hsum : ∑ u, ιC u = 1) (n : ℕ) (a : Fin n → A) (c : Fin n → C) :
    typeDAComp (rTensorFamily ιC P.coeff) n (fun i => a i ⊗ₜ[R] c i) =
      blockTensor ιC (typeDAComp P.coeff n a) (List.ofFn c).prod := by
  rw [typeDAComp_def, typeDAComp_def]
  exact sum_rTensorFamily_mul_rTensorFamily_tmul P.coeff hιι hsum P.coeff n a c

variable [Fintype U]

/-- **The structure relations of `P ⊗ [I_C]`.** On pure tensors the relation of length `n` is the
relation of `P` placed in the blocks of `c₁ ⋯ cₙ`, plus twice the Leibniz expansion of
`dC (c₁ ⋯ cₙ)`, once from the differential of the coefficients and once from the differential
terms; it vanishes in characteristic two. Every term is multilinear in the inputs, so the
relation holds on all inputs. -/
private theorem rTensorFamily_stasheff [CharP R 2] (hC : IsUngradedDGAlgebra dC)
    (hι : ∀ u, dC (ιC u) = 0) (hιι : ∀ u, ιC u * ιC u = ιC u) (hsum : ∑ u, ιC u = 1) (n : ℕ)
    (x : Fin n → A ⊗[R] C) :
    typeDAComp (rTensorFamily ιC P.coeff) n x +
          (rTensorFamily ιC P.coeff n x).map (ungradedTensorDifferential dB dC) +
        ungradedStasheffDiff (rTensorFamily ιC P.coeff) (ungradedTensorDifferential dA dC) n x +
      ungradedStasheffMul (rTensorFamily ιC P.coeff) n x = 0 := by
  set F := rTensorFamily ιC P.coeff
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
    rw [heval, _root_.zero_apply, typeDAComp_rTensorFamily_tmul P hιι hsum,
      rTensorFamily_tmul, map_blockTensor hC hι, ungradedStasheffDiff_rTensorFamily_tmul _ hC,
      ungradedStasheffMul_rTensorFamily_tmul]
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
  coeff := rTensorFamily ιC P.coeff
  idem_mul_coeff := idem_mul_rTensorFamily P.coeff hιι P.idem P.idem_mul_coeff
  coeff_mul_idem := rTensorFamily_mul_idem P.coeff hιι P.idem P.coeff_mul_idem
  stasheff := rTensorFamily_stasheff P hC hι hιι hsum

variable {hC : IsUngradedDGAlgebra dC} {hι : ∀ u, dC (ιC u) = 0} {hιι : ∀ u, ιC u * ιC u = ιC u}
  {hsum : ∑ u, ιC u = 1}

private theorem rTensor_coeff : (P.rTensor ιC hC hι hιι hsum).coeff = rTensorFamily ιC P.coeff :=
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
  rw [rTensor_coeff, rTensorFamily_tmul, blockTensor_apply]

/-- The block matrix of `P ⊗ [I_C]` on pure tensors `aᵢ ⊗ cᵢ`: its entry from `y ⊗ u` to `y' ⊗ u'`
between the cut points `x ≤ x'` is the entry of the block matrix of `P`, tensored with
`ιC u * c_{x+1} ⋯ c_{x'} * ιC u'`. -/
theorem blockMatrix_rTensor_tmul_apply {n : ℕ} (a : Fin n → A) (c : Fin n → C)
    (x x' : Fin (n + 1)) (p p' : Y × U) :
    (P.rTensor ιC hC hι hιι hsum).blockMatrix (fun i => a i ⊗ₜ[R] c i) x x' p p' =
      P.blockMatrix a x x' p.1 p'.1 ⊗ₜ[R] (ιC p.2 * (List.ofFn fun l : Fin ((x' : ℕ) - x) =>
        c ⟨x + l, by have := x'.isLt; have := l.isLt; omega⟩).prod * ιC p'.2) := by
  by_cases h : (x : ℕ) ≤ x'
  · rw [blockMatrix_apply_of_le _ _ h, blockMatrix_apply_of_le _ _ h, rTensor_coeff_tmul_apply]
  · rw [blockMatrix_apply_of_lt _ _ (not_le.mp h), blockMatrix_apply_of_lt _ _ (not_le.mp h),
      Matrix.zero_apply, Matrix.zero_apply, TensorProduct.zero_tmul]

/-- **The operation `δ¹₁` of `P ⊗ [I_C]`**: from `y ⊗ u` to `y' ⊗ u'` it is
`δ¹₁(y) y' ⊗ ιC u * ιC u'`. -/
theorem rTensor_coeff_zero_apply (a : Fin 0 → A ⊗[R] C) (p q : Y × U) :
    (P.rTensor ιC hC hι hιι hsum).coeff 0 a p q = P.coeff 0 0 p.1 q.1 ⊗ₜ[R] (ιC p.2 * ιC q.2) := by
  rw [Subsingleton.elim a fun i => (0 : Fin 0 → A) i ⊗ₜ[R] (0 : Fin 0 → C) i,
    rTensor_coeff_tmul_apply, List.ofFn_zero, List.prod_nil, mul_one]

/-- The operations of `P ⊗ [I_C]` of arity `n` vanish when those of `P` do. -/
theorem rTensor_coeff_eq_zero {n : ℕ} (h : P.coeff n = 0) :
    (P.rTensor ιC hC hι hιι hsum).coeff n = 0 := by
  rw [rTensor_coeff, rTensorFamily_eq_zero _ h]

/-- The operations of `P ⊗ [I_C]` vanish from some arity on when those of `P` do, so that
`P ⊗ [I_C]` can then be boxed with every type `D` structure. -/
theorem exists_forall_ge_rTensor_coeff_eq_zero (h : ∃ K, ∀ k, K ≤ k → P.coeff k = 0) :
    ∃ K, ∀ k, K ≤ k → (P.rTensor ιC hC hι hιι hsum).coeff k = 0 :=
  h.imp fun _ hK k hk => P.rTensor_coeff_eq_zero (hK k hk)

variable {P} in
/-- **`P ⊗ [I_C]` is left bounded when `P` is.** Along each path of idempotents of `C`, the iterates
of the operation `δ¹₁` of `P ⊗ [I_C]` are linear images of those of `P`. -/
theorem IsLeftBounded.rTensor [DecidableEq Y] [DecidableEq U] (hP : P.IsLeftBounded) :
    (P.rTensor ιC hC hι hιι hsum).IsLeftBounded := by
  obtain ⟨K, hK⟩ := P.toTypeD.isBounded_iff.mp (P.isLeftBounded_iff.mp hP)
  refine (isLeftBounded_iff _).mpr ((TypeDStructure.isBounded_iff _).mpr ⟨K, fun k hk p q => ?_⟩)
  -- Split a path of generators `y ⊗ u` into a path of idempotents `u` and a path of generators `y`.
  rw [TypeDStructure.iteratedCoeff_def, Finset.sum_filter,
    ← (Equiv.arrowProdEquivProdArrow _ (fun _ => Y) (fun _ => U)).symm.sum_comp,
    Fintype.sum_prod_type_right]
  refine Finset.sum_eq_zero fun v _ => ?_
  -- Along the path `v` the terms are the values of one multilinear map on the paths of `P`.
  have h := P.toTypeD.lift_iteratedCoeff k ((PiTensorProduct.tprod R).compLinearMap fun t =>
    (TensorProduct.mk R B C).flip (ιC (v t.castSucc) * ιC (v t.succ))) p.1 q.1
  rw [hK k hk, map_zero, Finset.sum_filter] at h
  by_cases hv : v 0 = p.2 ∧ v (Fin.last k) = q.2
  · refine Eq.trans (Finset.sum_congr rfl fun r _ => ?_) h.symm
    refine if_congr (by simp [Equiv.arrowProdEquivProdArrow, Prod.ext_iff, hv.1, hv.2]) ?_ rfl
    rw [MultilinearMap.compLinearMap_apply]
    refine congrArg _ (funext fun t => ?_)
    rw [toTypeD_coeff, rTensor_coeff_zero_apply, toTypeD_coeff, Subsingleton.elim Fin.elim0 0,
      LinearMap.flip_apply, TensorProduct.mk_apply]
    simp only [Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_symm_mk]
  · refine Finset.sum_eq_zero fun r _ => ite_eq_right fun hr => hv ?_
    simp only [Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_symm_mk, Prod.ext_iff] at hr
    exact ⟨hr.1.2, hr.2.2⟩

variable {P} in
/-- **Right idempotents of `P ⊗ [I_C]`.** If `P` is compatible with right idempotents `idemA` and
the idempotents of `C` are orthogonal, then `P ⊗ [I_C]` is compatible with the right idempotents
`(idemA y, u)` of its generators `y ⊗ u`, for the idempotents `ιA t ⊗ ιC u` of `A ⊗ C`. -/
theorem IsRightIdemCompatible.rTensor {T : Type*} {ιA : T → A} {idemA : Y → T}
    (hP : P.IsRightIdemCompatible ιA idemA) (hιo : ∀ u v, u ≠ v → ιC u * ιC v = 0) :
    (P.rTensor ιC hC hι hιι hsum).IsRightIdemCompatible
      (fun tu : T × U => ιA tu.1 ⊗ₜ[R] ιC tu.2) (fun p => (idemA p.1, p.2)) :=
  isRightIdemCompatibleFamily_rTensorFamily P.coeff hP hιι hιo

variable {P} in
/-- **Strict unitality of `P ⊗ [I_C]`.** If `P` is strictly unital for right idempotents `idemA`
and the idempotents of `C` are orthogonal, then `P ⊗ [I_C]` is strictly unital for the right
idempotents `(idemA y, u)` of its generators `y ⊗ u` and the idempotents `ιA t ⊗ ιC v` of `A ⊗ C`.
The operation `δ¹₂(y ⊗ u, ιA t ⊗ ιC v)` has the coefficient `δ¹₂(y, ιA t) y' ⊗ ιC u * ιC v * ιC u'`
at `y' ⊗ u'`, and the operations with at least two inputs vanish when one input is
`ιA t ⊗ ιC v`. -/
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
    -- The operations of `P ⊗ [I_C]` are `P.coeff n` tensored with the product in `C`, and
    -- `P.coeff n` vanishes when its input `i` is `ιA s.1`.
    rw [rTensor_coeff, rTensorFamily, LinearMap.compMultilinearMap_apply,
      MultilinearMap.tensorMap_apply_eq_zero _ (fun a ha => hPu.coeff_eq_zero hn a i s.1 ha) hi,
      map_zero]

end RTensor

/-! ### The box tensor product with a type `DD` structure -/

section BoxTensorTypeDD

variable [Fintype Y] [Fintype U] [DecidableEq U] [CharP R 2] {T : Type*} [DecidableEq T]
  {ιA : T → A} {idemA : Y → T} (P : TypeDAStructure dA dB ιB Y) {X : Type*} [Fintype X]
  [DecidableEq X] (N : TypeDDStructure dA dC ιA ιC X)

/-- The generators `(y ⊗ u) ⊗ x` of `(P ⊗ [I_C]) ⊠_I N` are the generators `y ⊗ x` with matching
idempotents of `A`, the idempotent `u` of `C` being that of `x`. -/
def boxTensorTypeDDEquiv :
    {p : (Y × U) × X // (idemA p.1.1, p.1.2) = N.idem p.2} ≃
      {p : Y × X // idemA p.1 = (N.idem p.2).1} where
  toFun p := ⟨(p.val.1.1, p.val.2), congrArg Prod.fst p.property⟩
  invFun p := ⟨((p.val.1, (N.idem p.val.2).2), p.val.2), Prod.ext p.property rfl⟩
  left_inv p := Subtype.ext (Prod.ext (Prod.ext rfl (congrArg Prod.snd p.property).symm) rfl)
  right_inv _ := rfl

omit [Fintype Y] [Fintype U] [DecidableEq U] [CharP R 2] [DecidableEq T] [DecidableEq X] in
@[simp]
theorem coe_boxTensorTypeDDEquiv_apply
    (p : {p : (Y × U) × X // (idemA p.1.1, p.1.2) = N.idem p.2}) :
    (boxTensorTypeDDEquiv N p : Y × X) = (p.val.1.1, p.val.2) :=
  (rfl)

omit [Fintype Y] [Fintype U] [DecidableEq U] [CharP R 2] [DecidableEq T] [DecidableEq X] in
@[simp]
theorem coe_boxTensorTypeDDEquiv_symm_apply (p : {p : Y × X // idemA p.1 = (N.idem p.2).1}) :
    ((boxTensorTypeDDEquiv N).symm p : (Y × U) × X) = ((p.val.1, (N.idem p.val.2).2), p.val.2) :=
  (rfl)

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
    (h.imp_right P.exists_forall_ge_rTensor_coeff_eq_zero)).reindex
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

variable {P N} in
/-- **`P ⊠ N` is bounded** when `P` is left bounded and `N` is bounded, so that it can be paired in
turn with every type `DA` bimodule. -/
theorem IsLeftBounded.isBounded_boxTensorTypeDD [DecidableEq Y] (hPl : P.IsLeftBounded)
    (hN : N.IsBounded) (hP : P.IsRightIdemCompatible ιA idemA)
    (hιA : ∀ s t, s ≠ t → ιA s * ιA t = 0) (hdB : IsUngradedDGAlgebra dB)
    (hC : IsUngradedDGAlgebra dC) (hι : ∀ u, dC (ιC u) = 0) (hιι : ∀ u, ιC u * ιC u = ιC u)
    (hsum : ∑ u, ιC u = 1) (hιo : ∀ u v, u ≠ v → ιC u * ιC v = 0) :
    (P.boxTensorTypeDD N hP hιA hdB hC hι hιι hsum hιo (.inl hN)).IsBounded := by
  rw [boxTensorTypeDD, TypeDStructure.isBounded_reindex_iff]
  exact hPl.rTensor.isBounded_boxTensorTypeD hN _ _ _

variable {P N} in
/-- **One-sided boundedness passes to `P ⊠ N`**: if `P` is left bounded unless a condition `p`
holds, and `N` is bounded unless `p` holds, then `P ⊠ N` is bounded unless `p` holds. -/
theorem isBounded_boxTensorTypeDD_or [DecidableEq Y] {p : Prop} (hPl : P.IsLeftBounded ∨ p)
    (hN : N.IsBounded ∨ p) (hP : P.IsRightIdemCompatible ιA idemA)
    (hιA : ∀ s t, s ≠ t → ιA s * ιA t = 0) (hdB : IsUngradedDGAlgebra dB)
    (hC : IsUngradedDGAlgebra dC) (hι : ∀ u, dC (ιC u) = 0) (hιι : ∀ u, ιC u * ιC u = ιC u)
    (hsum : ∑ u, ιC u = 1) (hιo : ∀ u v, u ≠ v → ιC u * ιC v = 0)
    (h : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0) :
    (P.boxTensorTypeDD N hP hιA hdB hC hι hιι hsum hιo h).IsBounded ∨ p :=
  (and_or_right.mpr ⟨hPl, hN⟩).imp_left fun hb =>
    hb.1.isBounded_boxTensorTypeDD hb.2 hP hιA hdB hC hι hιι hsum hιo

/-- **Boundedness of `P ⊠ N`.** If the coefficients of `N` strictly increase a height on its
generators and those of `δ¹₁` of `P` strictly increase a height on its generators, then the type
`DD` structure `P ⊠ N` is bounded. -/
theorem isBounded_boxTensorTypeDD_of_lt [DecidableEq Y] (g : Y → ℕ)
    (hg : ∀ a y y', P.coeff 0 a y y' ≠ 0 → g y < g y') (k : X → ℕ)
    (hk : ∀ x x', N.coeff x x' ≠ 0 → k x < k x') :
    (P.boxTensorTypeDD N hP hιA hdB hC hι hιι hsum hιo h).IsBounded :=
  (P.isLeftBounded_of_lt g hg).isBounded_boxTensorTypeDD (N.isBounded_of_lt k hk) hP hιA hdB hC hι
    hιι hsum hιo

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

/-- `P ⊠ N` is the box tensor product over the idempotents of `A ⊗ C` of `P ⊗ [I_C]` with `N`,
relabelled along `TauCeti.TypeDAStructure.boxTensorTypeDDEquiv`. -/
theorem boxTensorTypeDD_eq_reindex (h : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0) :
    P.boxTensorTypeDD N hP hιA hdB hC hι hιι hsum hιo h =
      ((P.rTensor ιC hC hι hιι hsum).boxTensorTypeD N (hP.rTensor hιo)
        (Algebra.TensorProduct.tmul_mul_tmul_eq_zero_of_ne hιA hιo) (hdB.tensorProduct hC)
        (h.imp_right P.exists_forall_ge_rTensor_coeff_eq_zero)).reindex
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
    h.imp_right P.exists_forall_ge_rTensor_coeff_eq_zero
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

/-! ### Extending morphisms by the identity of the second algebra -/

section MorphismRTensor

variable [Fintype Y] [Fintype Y'] (P : TypeDAStructure dA dB ιB Y)
  (P' : TypeDAStructure dA dB ιB Y')
  (φ : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (Matrix Y Y' B))
  [Fintype U] [CharP R 2]

/-- **The differential of morphisms of an extended family.** On pure tensors the differential of
morphisms of the extension of `φ`, from `P ⊗ [I_C]` to `P' ⊗ [I_C]`, is the differential of
morphisms of `φ` placed in the blocks of `c₁ ⋯ cₙ`, plus twice the Leibniz expansion of
`dC (c₁ ⋯ cₙ)`, once from the differential of the coefficients and once from the differential
terms; it vanishes in characteristic two. Both sides are multilinear in the inputs, so they agree
on all inputs. -/
private theorem morphismDifferential_rTensorFamily (hC : IsUngradedDGAlgebra dC)
    (hι : ∀ u, dC (ιC u) = 0) (hιι : ∀ u, ιC u * ιC u = ιC u) (hsum : ∑ u, ιC u = 1) (n : ℕ)
    (x : Fin n → A ⊗[R] C) :
    (P.rTensor ιC hC hι hιι hsum).morphismDifferential (P'.rTensor ιC hC hι hιι hsum)
        (rTensorFamily ιC φ) n x =
      rTensorFamily ιC (morphismDifferentialMultilinear P P' φ) n x := by
  rw [← morphismDifferentialMultilinear_apply]
  refine DFunLike.congr_fun (MultilinearMap.ext_tmul fun a c => ?_) x
  rw [morphismDifferentialMultilinear_apply, rTensorFamily_tmul,
    morphismDifferentialMultilinear_apply]
  -- The differential of morphisms of `φ` in the blocks of `c₁ ⋯ cₙ`, and the Leibniz term twice.
  calc _ = blockTensor ιC (P.morphismDifferential P' φ n a) (List.ofFn c).prod +
        (blockTensor ιC (φ n a) (dC (List.ofFn c).prod) +
          blockTensor ιC (φ n a) (dC (List.ofFn c).prod)) := by
        rw [morphismDifferential_def, morphismDifferential_def, Finset.sum_add_distrib,
          Finset.sum_add_distrib, rTensor_coeff, rTensor_coeff,
          sum_rTensorFamily_mul_rTensorFamily_tmul P.coeff hιι hsum φ,
          sum_rTensorFamily_mul_rTensorFamily_tmul φ hιι hsum P'.coeff, rTensorFamily_tmul,
          map_blockTensor hC hι, ungradedStasheffDiff_rTensorFamily_tmul φ hC,
          ungradedStasheffMul_rTensorFamily_tmul]
        simp only [map_add, LinearMap.add_apply]
        abel
    _ = _ := by rw [add_self_eq_zero_of_charTwo R, add_zero]

end MorphismRTensor

end TypeDAStructure

namespace TypeDAHom

variable {R A B C : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B] [Ring C]
  [Algebra R C] {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {dC : C →ₗ[R] C} {S U : Type*} {ιB : S → B}
  {ιC : U → C} {Y Y' Y'' : Type*} [Fintype Y] [Fintype Y'] [Fintype Y''] [Fintype U] [CharP R 2]
  {P : TypeDAStructure dA dB ιB Y} {P' : TypeDAStructure dA dB ιB Y'}
  {P'' : TypeDAStructure dA dB ιB Y''}

open TypeDAStructure (rTensorFamily rTensorFamily_tmul blockTensor_apply
  or_exists_rTensorFamily_eq_zero)

section RTensor

variable (ιC) in
/-- **The extension `f ⊗ [I_C]` of a homomorphism of type `DA` bimodules by the identity of `C`**,
a homomorphism from `P ⊗ [I_C]` to `P' ⊗ [I_C]` (`TauCeti.TypeDAStructure.rTensor`) with the
coefficients

`(f ⊗ [I_C])¹(y ⊗ u, a₁ ⊗ c₁, …, aₙ ⊗ cₙ) = ∑ (y', u'), f¹(y, a₁, …, aₙ) ⊗ ιC u * c₁ ⋯ cₙ * ιC u'`

(`TauCeti.TypeDAHom.rTensor_coeff_tmul_apply`). -/
noncomputable def rTensor (f : TypeDAHom P P') (hC : IsUngradedDGAlgebra dC)
    (hι : ∀ u, dC (ιC u) = 0) (hιι : ∀ u, ιC u * ιC u = ιC u) (hsum : ∑ u, ιC u = 1) :
    TypeDAHom (P.rTensor ιC hC hι hιι hsum) (P'.rTensor ιC hC hι hιι hsum) where
  coeff := rTensorFamily ιC f.coeff
  idem_mul_coeff := TypeDAStructure.idem_mul_rTensorFamily f.coeff hιι P.idem f.idem_mul_coeff
  coeff_mul_idem := TypeDAStructure.rTensorFamily_mul_idem f.coeff hιι P'.idem f.coeff_mul_idem
  morphismDifferential_eq_zero n x := by
    have h0 : TypeDAStructure.morphismDifferentialMultilinear P P' f.coeff = fun _ => 0 :=
      funext fun k => MultilinearMap.ext fun a => by
        rw [TypeDAStructure.morphismDifferentialMultilinear_apply, f.morphismDifferential_eq_zero,
          _root_.zero_apply]
    rw [TypeDAStructure.morphismDifferential_rTensorFamily, h0,
      TypeDAStructure.rTensorFamily_eq_zero _ rfl, _root_.zero_apply]

variable {hC : IsUngradedDGAlgebra dC} {hι : ∀ u, dC (ιC u) = 0} {hιι : ∀ u, ιC u * ιC u = ιC u}
  {hsum : ∑ u, ιC u = 1}

private theorem rTensor_coeff (f : TypeDAHom P P') :
    (f.rTensor ιC hC hι hιι hsum).coeff = rTensorFamily ιC f.coeff :=
  (rfl)

/-- **The coefficients of `f ⊗ [I_C]` on pure tensors**: from `y ⊗ u` to `y' ⊗ u'`, the
coefficient of `f` from `y` to `y'` tensored with `ιC u * c₁ ⋯ cₙ * ιC u'`. -/
@[simp]
theorem rTensor_coeff_tmul_apply (f : TypeDAHom P P') (n : ℕ) (a : Fin n → A) (c : Fin n → C)
    (p : Y × U) (q : Y' × U) :
    (f.rTensor ιC hC hι hιι hsum).coeff n (fun i => a i ⊗ₜ[R] c i) p q =
      f.coeff n a p.1 q.1 ⊗ₜ[R] (ιC p.2 * (List.ofFn c).prod * ιC q.2) := by
  rw [rTensor_coeff, rTensorFamily_tmul, blockTensor_apply]

/-- The coefficients of `f ⊗ [I_C]` of arity `n` vanish when those of `f` do. -/
theorem rTensor_coeff_eq_zero {f : TypeDAHom P P'} {n : ℕ} (h : f.coeff n = 0) :
    (f.rTensor ιC hC hι hιι hsum).coeff n = 0 :=
  TypeDAStructure.rTensorFamily_eq_zero _ h

/-- **Right idempotents of `f ⊗ [I_C]`.** If the coefficients of `f` are compatible with right
idempotents `idemA` and `idemA'` and the idempotents of `C` are orthogonal, then those of
`f ⊗ [I_C]` are compatible with the right idempotents `(idemA y, u)` and `(idemA' y', u')` of the
generators `y ⊗ u` and `y' ⊗ u'`, for the idempotents `ιA t ⊗ ιC u` of `A ⊗ C`. -/
theorem isRightIdemCompatibleFamily_rTensor {T : Type*} {ιA : T → A} {idemA : Y → T}
    {idemA' : Y' → T} {f : TypeDAHom P P'}
    (hf : IsRightIdemCompatibleFamily f.coeff ιA idemA idemA')
    (hιo : ∀ u v, u ≠ v → ιC u * ιC v = 0) :
    IsRightIdemCompatibleFamily (f.rTensor ιC hC hι hιι hsum).coeff
      (fun tu : T × U => ιA tu.1 ⊗ₜ[R] ιC tu.2) (fun p => (idemA p.1, p.2))
      (fun p => (idemA' p.1, p.2)) :=
  TypeDAStructure.isRightIdemCompatibleFamily_rTensorFamily f.coeff hf hιι hιo

/-- **Extending by the identity of `C` respects composites**: `(g ∘ f) ⊗ [I_C]` is
`(g ⊗ [I_C]) ∘ (f ⊗ [I_C])`. -/
theorem rTensor_comp (hdB : IsUngradedDGAlgebra dB) (g : TypeDAHom P' P'') (f : TypeDAHom P P') :
    (g.comp f hdB).rTensor ιC hC hι hιι hsum =
      (g.rTensor ιC hC hι hιι hsum).comp (f.rTensor ιC hC hι hιι hsum) (hdB.tensorProduct hC) := by
  refine TypeDAHom.ext (funext fun n => MultilinearMap.ext_tmul fun a c => ?_)
  rw [comp_coeff_apply, rTensor_coeff, rTensorFamily_tmul, comp_coeff_apply]
  exact (TypeDAStructure.sum_rTensorFamily_mul_rTensorFamily_tmul f.coeff hιι hsum g.coeff n a
    c).symm

/-- **Extending by the identity of `C` preserves identities**: `id ⊗ [I_C]` is the identity
homomorphism of `P ⊗ [I_C]`, when the idempotents of `C` are orthogonal. -/
theorem rTensor_id [DecidableEq Y] [DecidableEq U] (hιB : ∀ s, IsIdempotentElem (ιB s))
    (hdιB : ∀ s, dB (ιB s) = 0) (hιo : ∀ u v, u ≠ v → ιC u * ιC v = 0) :
    (id P hιB hdιB).rTensor ιC hC hι hιι hsum =
      id (P.rTensor ιC hC hι hιι hsum) (fun su : S × U => (hιB su.1).tmul (hιι su.2))
        (fun su : S × U => ungradedTensorDifferential_tmul_eq_zero (hdιB su.1) (hι su.2)) := by
  refine TypeDAHom.ext (funext fun n => MultilinearMap.ext_tmul fun a c => ?_)
  ext p q
  rw [rTensor_coeff_tmul_apply, id_coeff_apply, id_coeff_apply]
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [↓reduceIte, Matrix.diagonal_apply, TypeDAStructure.rTensor_idem, List.ofFn_zero,
      List.prod_nil, mul_one]
    by_cases hy : p.1 = q.1
    · by_cases hu : p.2 = q.2
      · rw [ite_eq_left hy, ite_eq_left (Prod.ext hy hu), hu, hιι]
      · rw [ite_eq_right fun h => hu (congrArg Prod.snd h), hιo _ _ hu, TensorProduct.tmul_zero]
    · rw [ite_eq_right hy, ite_eq_right fun h => hy (congrArg Prod.fst h), TensorProduct.zero_tmul]
  · simp [hn]

end RTensor

namespace Homotopy

variable {f g : TypeDAHom P P'}

variable (ιC) in
/-- **The extension `H ⊗ [I_C]` of a homotopy** between homomorphisms `f` and `g` of type `DA`
bimodules: a homotopy between `f ⊗ [I_C]` and `g ⊗ [I_C]` (`TauCeti.TypeDAHom.rTensor`), with
the coefficients of `H` placed in the idempotent blocks of the products of the `C` inputs. -/
noncomputable def rTensor (H : f.Homotopy g) (hC : IsUngradedDGAlgebra dC)
    (hι : ∀ u, dC (ιC u) = 0) (hιι : ∀ u, ιC u * ιC u = ιC u) (hsum : ∑ u, ιC u = 1) :
    (f.rTensor ιC hC hι hιι hsum).Homotopy (g.rTensor ιC hC hι hιι hsum) where
  coeff := rTensorFamily ιC H.coeff
  idem_mul_coeff := TypeDAStructure.idem_mul_rTensorFamily H.coeff hιι P.idem H.idem_mul_coeff
  coeff_mul_idem := TypeDAStructure.rTensorFamily_mul_idem H.coeff hιι P'.idem H.coeff_mul_idem
  morphismDifferential_eq n x := by
    have hfg : TypeDAStructure.morphismDifferentialMultilinear P P' H.coeff =
        fun k => f.coeff k + g.coeff k :=
      funext fun k => MultilinearMap.ext fun a => by
        rw [TypeDAStructure.morphismDifferentialMultilinear_apply, H.morphismDifferential_eq,
          _root_.add_apply]
    rw [TypeDAStructure.morphismDifferential_rTensorFamily, hfg,
      TypeDAStructure.rTensorFamily_add, _root_.add_apply, TypeDAHom.rTensor_coeff,
      TypeDAHom.rTensor_coeff]

variable {hC : IsUngradedDGAlgebra dC} {hι : ∀ u, dC (ιC u) = 0} {hιι : ∀ u, ιC u * ιC u = ιC u}
  {hsum : ∑ u, ιC u = 1}

private theorem rTensor_coeff (H : f.Homotopy g) :
    (H.rTensor ιC hC hι hιι hsum).coeff = rTensorFamily ιC H.coeff :=
  (rfl)

/-- **The coefficients of `H ⊗ [I_C]` on pure tensors**: from `y ⊗ u` to `y' ⊗ u'`, the
coefficient of `H` from `y` to `y'` tensored with `ιC u * c₁ ⋯ cₙ * ιC u'`. -/
@[simp]
theorem rTensor_coeff_tmul_apply (H : f.Homotopy g) (n : ℕ) (a : Fin n → A) (c : Fin n → C)
    (p : Y × U) (q : Y' × U) :
    (H.rTensor ιC hC hι hιι hsum).coeff n (fun i => a i ⊗ₜ[R] c i) p q =
      H.coeff n a p.1 q.1 ⊗ₜ[R] (ιC p.2 * (List.ofFn c).prod * ιC q.2) := by
  rw [rTensor_coeff, rTensorFamily_tmul, blockTensor_apply]

/-- The coefficients of `H ⊗ [I_C]` of arity `n` vanish when those of `H` do. -/
theorem rTensor_coeff_eq_zero {H : f.Homotopy g} {n : ℕ} (h : H.coeff n = 0) :
    (H.rTensor ιC hC hι hιι hsum).coeff n = 0 :=
  TypeDAStructure.rTensorFamily_eq_zero _ h

/-- **Right idempotents of `H ⊗ [I_C]`.** If the coefficients of `H` are compatible with right
idempotents `idemA` and `idemA'` and the idempotents of `C` are orthogonal, then those of
`H ⊗ [I_C]` are compatible with the right idempotents `(idemA y, u)` and `(idemA' y', u')`. -/
theorem isRightIdemCompatibleFamily_rTensor {T : Type*} {ιA : T → A} {idemA : Y → T}
    {idemA' : Y' → T} {H : f.Homotopy g} (hH : IsRightIdemCompatibleFamily H.coeff ιA idemA idemA')
    (hιo : ∀ u v, u ≠ v → ιC u * ιC v = 0) :
    IsRightIdemCompatibleFamily (H.rTensor ιC hC hι hιι hsum).coeff
      (fun tu : T × U => ιA tu.1 ⊗ₜ[R] ιC tu.2) (fun p => (idemA p.1, p.2))
      (fun p => (idemA' p.1, p.2)) :=
  TypeDAStructure.isRightIdemCompatibleFamily_rTensorFamily H.coeff hH hιι hιo

end Homotopy

/-! ### Homotopy invariance of `P ⊠ N` in the type `DA` bimodule -/

section BoxTensorTypeDD

variable {T : Type*} {ιA : T → A} {X : Type*} [Fintype X] [DecidableEq X]
  (N : TypeDDStructure dA dC ιA ιC X) (idemA : Y → T) (idemA' : Y' → T)
  (hC : IsUngradedDGAlgebra dC) (hι : ∀ u, dC (ιC u) = 0) (hιι : ∀ u, ιC u * ιC u = ιC u)
  (hsum : ∑ u, ιC u = 1)

/-- The **morphism `f ⊠ N`** from `P ⊠ N` to `P' ⊠ N` (`TauCeti.TypeDAStructure.boxTensorTypeDD`)
induced by a homomorphism `f : P → P'` of type `DA` bimodules: the morphism `(f ⊗ [I_C]) ⊠_I N`
(`TauCeti.TypeDAHom.boxTensorMorphism`) of the box tensor products over the idempotents of
`A ⊗ C`, on the generators `y ⊗ x` with `idemA y = (idem x).1` and `y' ⊗ x'` with
`idemA' y' = (idem x').1`, relabelled as for `TauCeti.TypeDAStructure.boxTensorTypeDD`. -/
noncomputable def boxTensorTypeDDMorphism (f : TypeDAHom P P') :
    Matrix {p : Y × X // idemA p.1 = (N.idem p.2).1} {q : Y' × X // idemA' q.1 = (N.idem q.2).1}
      (B ⊗[R] C) :=
  Matrix.reindex (TypeDAStructure.boxTensorTypeDDEquiv N) (TypeDAStructure.boxTensorTypeDDEquiv N)
    ((f.rTensor ιC hC hι hιι hsum).boxTensorMorphism N (fun p => (idemA p.1, p.2))
      (fun p => (idemA' p.1, p.2)))

/-- **The coefficients of `f ⊠ N`** are those of `(f ⊗ [I_C]) ⊠ N`, at the generators
`(y ⊗ (idem x).2) ⊗ x`. -/
@[simp]
theorem boxTensorTypeDDMorphism_apply (f : TypeDAHom P P')
    (p : {p : Y × X // idemA p.1 = (N.idem p.2).1})
    (q : {q : Y' × X // idemA' q.1 = (N.idem q.2).1}) :
    f.boxTensorTypeDDMorphism N idemA idemA' hC hι hιι hsum p q =
      (f.rTensor ιC hC hι hιι hsum).boxMorphism N ((p.val.1, (N.idem p.val.2).2), p.val.2)
        ((q.val.1, (N.idem q.val.2).2), q.val.2) := by
  rw [boxTensorTypeDDMorphism, Matrix.reindex_apply, Matrix.submatrix_apply,
    boxTensorMorphism_apply]
  -- The relabelling sends `y ⊗ x` back to `(y ⊗ (idem x).2) ⊗ x` by definition.
  rfl

/-- The **morphism `H ⊠ N`** from `P ⊠ N` to `P' ⊠ N` induced by a homotopy `H` between
homomorphisms of type `DA` bimodules: the morphism `(H ⊗ [I_C]) ⊠_I N`
(`TauCeti.TypeDAHom.Homotopy.boxTensorMorphism`), relabelled as for
`TauCeti.TypeDAStructure.boxTensorTypeDD`. -/
noncomputable def Homotopy.boxTensorTypeDDMorphism {f g : TypeDAHom P P'} (H : f.Homotopy g) :
    Matrix {p : Y × X // idemA p.1 = (N.idem p.2).1} {q : Y' × X // idemA' q.1 = (N.idem q.2).1}
      (B ⊗[R] C) :=
  Matrix.reindex (TypeDAStructure.boxTensorTypeDDEquiv N) (TypeDAStructure.boxTensorTypeDDEquiv N)
    ((H.rTensor ιC hC hι hιι hsum).boxTensorMorphism N (fun p => (idemA p.1, p.2))
      (fun p => (idemA' p.1, p.2)))

/-- **The coefficients of `H ⊠ N`** are those of `(H ⊗ [I_C]) ⊠ N`, at the generators
`(y ⊗ (idem x).2) ⊗ x`. -/
@[simp]
theorem Homotopy.boxTensorTypeDDMorphism_apply {f g : TypeDAHom P P'} (H : f.Homotopy g)
    (p : {p : Y × X // idemA p.1 = (N.idem p.2).1})
    (q : {q : Y' × X // idemA' q.1 = (N.idem q.2).1}) :
    H.boxTensorTypeDDMorphism N idemA idemA' hC hι hιι hsum p q =
      (H.rTensor ιC hC hι hιι hsum).boxMorphism N ((p.val.1, (N.idem p.val.2).2), p.val.2)
        ((q.val.1, (N.idem q.val.2).2), q.val.2) := by
  rw [Homotopy.boxTensorTypeDDMorphism, Matrix.reindex_apply, Matrix.submatrix_apply,
    Homotopy.boxTensorMorphism_apply]
  -- The relabelling sends `y ⊗ x` back to `(y ⊗ (idem x).2) ⊗ x` by definition.
  rfl

variable [DecidableEq U] [DecidableEq T] {N idemA idemA' hC hι hιι hsum} {idemA'' : Y'' → T}
  {hP : P.IsRightIdemCompatible ιA idemA}
  {hP' : P'.IsRightIdemCompatible ιA idemA'} {hιA : ∀ s t, s ≠ t → ιA s * ιA t = 0}
  {hdB : IsUngradedDGAlgebra dB} {hιo : ∀ u v, u ≠ v → ιC u * ιC v = 0}

/-- **`f ⊠ N` is a morphism** from `P ⊠ N` to `P' ⊠ N`. -/
theorem boxTensorTypeDDMorphism_mem_morphisms (f : TypeDAHom P P')
    (hNP : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0)
    (hNP' : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P'.coeff k = 0) :
    f.boxTensorTypeDDMorphism N idemA idemA' hC hι hιι hsum ∈
      TypeDStructure.morphisms (P.boxTensorTypeDD N hP hιA hdB hC hι hιι hsum hιo hNP)
        (P'.boxTensorTypeDD N hP' hιA hdB hC hι hιι hsum hιo hNP') := by
  rw [TypeDAStructure.boxTensorTypeDD_eq_reindex, TypeDAStructure.boxTensorTypeDD_eq_reindex,
    boxTensorTypeDDMorphism, TypeDStructure.reindex_mem_morphisms_reindex_iff]
  exact (f.rTensor ιC hC hι hιι hsum).boxTensorMorphism_mem_morphisms N _ _ _ _ _ _

/-- **`H ⊠ N` is a morphism** from `P ⊠ N` to `P' ⊠ N`. -/
theorem Homotopy.boxTensorTypeDDMorphism_mem_morphisms {f g : TypeDAHom P P'} (H : f.Homotopy g)
    (hNP : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0)
    (hNP' : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P'.coeff k = 0) :
    H.boxTensorTypeDDMorphism N idemA idemA' hC hι hιι hsum ∈
      TypeDStructure.morphisms (P.boxTensorTypeDD N hP hιA hdB hC hι hιι hsum hιo hNP)
        (P'.boxTensorTypeDD N hP' hιA hdB hC hι hιι hsum hιo hNP') := by
  rw [TypeDAStructure.boxTensorTypeDD_eq_reindex, TypeDAStructure.boxTensorTypeDD_eq_reindex,
    Homotopy.boxTensorTypeDDMorphism, TypeDStructure.reindex_mem_morphisms_reindex_iff]
  exact (H.rTensor ιC hC hι hιι hsum).boxTensorMorphism_mem_morphisms N _ _ _ _ _ _

/-- **A compatible homomorphism of type `DA` bimodules induces a homomorphism of type `DD`
structures.** If the coefficients of `f : P → P'` are compatible with right idempotents `idemA`
and `idemA'`, and `N` is bounded or the coefficients of `P`, `P'` and `f` vanish from some arity
on, then `f ⊠ N` is a cycle of the differential of morphisms from `P ⊠ N` to `P' ⊠ N`. -/
theorem morphismDifferential_boxTensorTypeDDMorphism_eq_zero (f : TypeDAHom P P')
    (hf : IsRightIdemCompatibleFamily f.coeff ιA idemA idemA')
    (hNP : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0)
    (hNP' : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P'.coeff k = 0)
    (hNf : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → f.coeff k = 0) :
    TypeDStructure.morphismDifferential (P.boxTensorTypeDD N hP hιA hdB hC hι hιι hsum hιo hNP)
        (P'.boxTensorTypeDD N hP' hιA hdB hC hι hιι hsum hιo hNP')
        (f.boxTensorTypeDDMorphism N idemA idemA' hC hι hιι hsum) = 0 := by
  rw [TypeDAStructure.boxTensorTypeDD_eq_reindex, TypeDAStructure.boxTensorTypeDD_eq_reindex,
    boxTensorTypeDDMorphism, TypeDStructure.morphismDifferential_reindex,
    (f.rTensor ιC hC hι hιι hsum).morphismDifferential_boxTensorMorphism_eq_zero N _ _
      (isRightIdemCompatibleFamily_rTensor hf hιo) _ _ _ _
      (or_exists_rTensorFamily_eq_zero hNf)]
  simp only [Matrix.reindex_apply, Matrix.submatrix_zero, Pi.zero_apply]

omit [DecidableEq U] in
/-- **`(g ∘ f) ⊠ N` is a product.** If the coefficients of `f` are compatible with right
idempotents `idemA` and `idemA'`, the idempotents of `A` and of `C` are orthogonal, and `N` is
bounded or the coefficients of `f` and `g` vanish from some arity on, then
`(g ∘ f) ⊠ N = (f ⊠ N) * (g ⊠ N)`. -/
theorem boxTensorTypeDDMorphism_comp (g : TypeDAHom P' P'') (f : TypeDAHom P P')
    (hf : IsRightIdemCompatibleFamily f.coeff ιA idemA idemA')
    (hιA : ∀ s t, s ≠ t → ιA s * ιA t = 0) (hιo : ∀ u v, u ≠ v → ιC u * ιC v = 0)
    (hNf : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → f.coeff k = 0)
    (hNg : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → g.coeff k = 0) :
    (g.comp f hdB).boxTensorTypeDDMorphism N idemA idemA'' hC hι hιι hsum =
      f.boxTensorTypeDDMorphism N idemA idemA' hC hι hιι hsum *
        g.boxTensorTypeDDMorphism N idemA' idemA'' hC hι hιι hsum := by
  classical
  rw [boxTensorTypeDDMorphism, boxTensorTypeDDMorphism, boxTensorTypeDDMorphism, rTensor_comp,
    boxTensorMorphism_comp N (hdB.tensorProduct hC) _ _
      (isRightIdemCompatibleFamily_rTensor hf hιo)
      (Algebra.TensorProduct.tmul_mul_tmul_eq_zero_of_ne hιA hιo)
      (or_exists_rTensorFamily_eq_zero hNf) (or_exists_rTensorFamily_eq_zero hNg)]
  simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]

/-- **`id ⊠ N = id`**: the morphism induced by the identity homomorphism of `P` is the identity
morphism of `P ⊠ N`. -/
theorem boxTensorTypeDDMorphism_id [DecidableEq Y] (hιB : ∀ s, IsIdempotentElem (ιB s))
    (hdιB : ∀ s, dB (ιB s) = 0) (hNP : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0) :
    (id P hιB hdιB).boxTensorTypeDDMorphism N idemA idemA hC hι hιι hsum =
      (P.boxTensorTypeDD N hP hιA hdB hC hι hιι hsum hιo hNP).idMorphism := by
  rw [boxTensorTypeDDMorphism, rTensor_id hιB hdιB hιo, boxTensorMorphism_id,
    TypeDAStructure.boxTensorTypeDD_eq_reindex, TypeDStructure.idMorphism_reindex]

/-- **A compatible homotopy of type `DA` bimodules induces a homotopy of type `DD` structures.**
If `H` is a homotopy between homomorphisms `f` and `g` from `P` to `P'` whose coefficients are
compatible with right idempotents `idemA` and `idemA'`, the idempotents `ιB s` of `B` are
idempotent cycles, and `N` is bounded or the coefficients of `P`, `P'`, `f`, `g` and `H` vanish
from some arity on, then

`∂(H ⊠ N) = f ⊠ N + g ⊠ N`

for the differential of morphisms from `P ⊠ N` to `P' ⊠ N`. -/
theorem Homotopy.morphismDifferential_boxTensorTypeDDMorphism_eq_add
    (hιB : ∀ s, IsIdempotentElem (ιB s)) (hdιB : ∀ s, dB (ιB s) = 0) {f g : TypeDAHom P P'}
    (H : f.Homotopy g) (hH : IsRightIdemCompatibleFamily H.coeff ιA idemA idemA')
    (hNP : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0)
    (hNP' : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P'.coeff k = 0)
    (hNf : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → f.coeff k = 0)
    (hNg : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → g.coeff k = 0)
    (hNH : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → H.coeff k = 0) :
    TypeDStructure.morphismDifferential (P.boxTensorTypeDD N hP hιA hdB hC hι hιι hsum hιo hNP)
        (P'.boxTensorTypeDD N hP' hιA hdB hC hι hιι hsum hιo hNP')
        (H.boxTensorTypeDDMorphism N idemA idemA' hC hι hιι hsum) =
      f.boxTensorTypeDDMorphism N idemA idemA' hC hι hιι hsum +
        g.boxTensorTypeDDMorphism N idemA idemA' hC hι hιι hsum := by
  rw [TypeDAStructure.boxTensorTypeDD_eq_reindex, TypeDAStructure.boxTensorTypeDD_eq_reindex,
    Homotopy.boxTensorTypeDDMorphism, TypeDStructure.morphismDifferential_reindex,
    (H.rTensor ιC hC hι hιι hsum).morphismDifferential_boxTensorMorphism_eq_add N
      (fun su : S × U => (hιB su.1).tmul (hιι su.2))
      (fun su : S × U => ungradedTensorDifferential_tmul_eq_zero (hdιB su.1) (hι su.2)) _ _
      (Homotopy.isRightIdemCompatibleFamily_rTensor hH hιo) _ _ _ _
      (or_exists_rTensorFamily_eq_zero hNf) (or_exists_rTensorFamily_eq_zero hNg)
      (or_exists_rTensorFamily_eq_zero hNH),
    TypeDAHom.boxTensorTypeDDMorphism, TypeDAHom.boxTensorTypeDDMorphism]
  simp only [Matrix.reindex_apply, Matrix.submatrix_add, Pi.add_apply]

/-- **Homotopy invariance of the box tensor product of a type `DA` bimodule with a type `DD`
structure, in the type `DA` bimodule.** Over a ring of characteristic two, let `f : P → P'` and
`g : P' → P` be homomorphisms of type `DA` bimodules and `H` a homotopy between `g ∘ f` and the
identity of `P`, with idempotents `ιB s` of `B` that are idempotent cycles of `dB`. Suppose that
the idempotents of `A` and of `C` are orthogonal and those of `C` are cycles summing to `1`, that
`P` is compatible with right idempotents `idemA`, that the coefficients of `f` and of `H` are
compatible with right idempotents (from `idemA` to `idemA'`, and from `idemA` to itself), and that
the type `DD` structure `N` is bounded or the coefficients of `P`, `f`, `g` and `H` vanish from
some arity on. Then `H ⊠ N` is a homotopy between `(f ⊠ N) * (g ⊠ N)` and the identity of
`P ⊠ N`:

`∂(H ⊠ N) = (f ⊠ N) * (g ⊠ N) + id`.

Applied also with the roles of `P` and `P'` exchanged, a homotopy equivalence from `P` to `P'`
whose maps and homotopies are compatible with right idempotents induces a homotopy equivalence of
type `DD` structures from `P ⊠ N` to `P' ⊠ N`
(`TauCeti.TypeDAHom.morphismDifferential_boxTensorTypeDDMorphism_eq_zero`). -/
theorem Homotopy.morphismDifferential_boxTensorTypeDDMorphism_eq_mul_add_idMorphism
    [DecidableEq Y] (hιB : ∀ s, IsIdempotentElem (ιB s)) (hdιB : ∀ s, dB (ιB s) = 0)
    {f : TypeDAHom P P'} {g : TypeDAHom P' P} (H : (g.comp f hdB).Homotopy (id P hιB hdιB))
    (hf : IsRightIdemCompatibleFamily f.coeff ιA idemA idemA')
    (hH : IsRightIdemCompatibleFamily H.coeff ιA idemA idemA)
    (hNP : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0)
    (hNf : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → f.coeff k = 0)
    (hNg : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → g.coeff k = 0)
    (hNH : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → H.coeff k = 0) :
    TypeDStructure.morphismDifferential (P.boxTensorTypeDD N hP hιA hdB hC hι hιι hsum hιo hNP)
        (P.boxTensorTypeDD N hP hιA hdB hC hι hιι hsum hιo hNP)
        (H.boxTensorTypeDDMorphism N idemA idemA hC hι hιι hsum) =
      f.boxTensorTypeDDMorphism N idemA idemA' hC hι hιι hsum *
          g.boxTensorTypeDDMorphism N idemA' idemA hC hι hιι hsum +
        (P.boxTensorTypeDD N hP hιA hdB hC hι hιι hsum hιo hNP).idMorphism := by
  have hιB' (su : S × U) : IsIdempotentElem (ιB su.1 ⊗ₜ[R] ιC su.2) := (hιB su.1).tmul (hιι su.2)
  have hdιB' (su : S × U) : ungradedTensorDifferential dB dC (ιB su.1 ⊗ₜ[R] ιC su.2) = 0 :=
    ungradedTensorDifferential_tmul_eq_zero (hdιB su.1) (hι su.2)
  -- `H ⊗ [I_C]`, as a homotopy between `(g ⊗ [I_C]) ∘ (f ⊗ [I_C])` and the identity.
  have key := Homotopy.morphismDifferential_boxTensorMorphism_eq_mul_add_idMorphism N hιB' hdιB'
    (hdB.tensorProduct hC)
    ((H.rTensor ιC hC hι hιι hsum).cast (rTensor_comp hdB g f) (rTensor_id hιB hdιB hιo))
    (hP.rTensor hιo) (TypeDAHom.isRightIdemCompatibleFamily_rTensor hf hιo)
    (by rw [Homotopy.cast_coeff]; exact Homotopy.isRightIdemCompatibleFamily_rTensor hH hιo)
    (Algebra.TensorProduct.tmul_mul_tmul_eq_zero_of_ne hιA hιo)
    (or_exists_rTensorFamily_eq_zero hNP) (or_exists_rTensorFamily_eq_zero hNf)
    (or_exists_rTensorFamily_eq_zero hNg)
    (by rw [Homotopy.cast_coeff]; exact or_exists_rTensorFamily_eq_zero hNH)
  rw [Homotopy.boxTensorMorphism_cast] at key
  rw [TypeDAStructure.boxTensorTypeDD_eq_reindex, Homotopy.boxTensorTypeDDMorphism,
    TypeDStructure.morphismDifferential_reindex, key, TypeDStructure.idMorphism_reindex,
    TypeDAHom.boxTensorTypeDDMorphism, TypeDAHom.boxTensorTypeDDMorphism]
  simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.submatrix_add,
    Pi.add_apply]

end BoxTensorTypeDD

end TypeDAHom

end TauCeti
