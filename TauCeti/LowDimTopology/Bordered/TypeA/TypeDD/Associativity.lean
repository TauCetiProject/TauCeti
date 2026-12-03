/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import TauCeti.Algebra.Homology.AInfinity.Module.Right.LTensor
public import TauCeti.LowDimTopology.Bordered.TypeA.Basic
public import TauCeti.LowDimTopology.Bordered.TypeA.BoxTypeDA
public import TauCeti.LowDimTopology.Bordered.TypeDA.Box.TypeDD
import TauCeti.Algebra.BigOperators.Group.List
import TauCeti.LinearAlgebra.Multilinear.TensorProduct
import TauCeti.LowDimTopology.Bordered.TypeA.Associativity
import TauCeti.LowDimTopology.Bordered.TypeDA.Box.TypeDD.Associativity
import TauCeti.RingTheory.Idempotents.Corner.Peirce

/-!
# Associativity of the box tensor product of a type `A` module with a type `DD` structure

Gluing a bordered three-manifold with one boundary component, whose type `A` module is `M` over
`B`, a bordered cobordism, whose type `DA` bimodule is `P = ^B P_A`, and a bordered three-manifold
with two boundary components, whose type `DD` structure is `N` over `A` and `E`, can be done in
either order. This file proves that the two box tensor products agree,
`(M ⊠ P) ⊠ N = M ⊠ (P ⊠ N)`,
for an `A∞` module `M` whose operations vanish from some arity on, over a ring of characteristic
two, when `N` is bounded or the operations of `P` vanish from some arity on.

Both sides are type `D` structures over `E`, realized through the differential `E`-modules they
induce (`TauCeti.LowDimTopology.Bordered.TypeA.TypeDD`): for a type `DD` structure `N'` over `B`
and `E`, the box tensor product `M ⊠ N'` is read on the box tensor differential of the `A∞` module
`E ⊗ M` over `B ⊗ E` (`TauCeti.UngradedAInfinityRightModule.lTensor`) with `N'`. So

* `(M ⊠ P) ⊠ N` is the box tensor differential of `E ⊗ (M ⊠ P)` with `N`, on the row vectors
  `X → E ⊗ (Y → M)`, where `M ⊠ P` is `TauCeti.TypeDAStructure.typeABoxModule`;
* `M ⊠ (P ⊠ N)` is the box tensor differential of `E ⊗ M` with `P ⊠ N`
  (`TauCeti.TypeDAStructure.boxTensorTypeDD`), on the row vectors over the generators `y ⊗ x` of
  `P ⊠ N` with matching idempotents of `A`.

The second kind of row vectors embeds in the first by reassociation
(`TauCeti.TypeDStructure.typeABoxTypeDDRowAssoc`), and the main theorem
(`TauCeti.TypeDAStructure.typeABoxDifferential_lTensor_typeABoxModule`) says that this embedding
intertwines the two differentials on the row vectors whose entries lie in the summands of the
idempotents of `E` of their generators. The proof has three steps.

* **`E ⊗ (M ⊠ P)` is `(E ⊗ M) ⊠ (P ⊗ [I_E])`.** Sending an element of `E ⊗ (M ⊠ P)`, a row vector
  over `Y` with entries in `E ⊗ M`, to the row vector over `Y × U` whose entry at `(y, u)` is the
  entry at `y` multiplied on the right by `ιE u`, carries the operations of `E ⊗ (M ⊠ P)` to those
  of the box tensor product of `E ⊗ M` with the extension `P ⊗ [I_E]`
  (`TauCeti.TypeDAStructure.rTensor_typeABoxAct_lTensor_apply`). On pure tensors, along a cut of
  the inputs `aᵢ ⊗ eᵢ` into `k` blocks, the sum over the paths `v₀ → ⋯ → v_k = u` of idempotents of
  `E` of `e₀ ιE v₀ (ιE v₀ ε₁ ιE v₁) ⋯ (ιE vₖ₋₁ εₖ ιE vₖ)` is `e₀ ε₁ ⋯ εₖ ιE u`, and along a
  nondecreasing cut `ε₁ ⋯ εₖ = e₁ ⋯ eₙ`, as for the coefficients of type `DA` bimodules
  (`TauCeti.TypeDAStructure.rTensor_boxTypeDA_coeff_apply`).
* **Associativity over `A ⊗ E`.** The box tensor differential of `(E ⊗ M) ⊠ (P ⊗ [I_E])` with `N`,
  a type `D` structure over `A ⊗ E`, is that of `E ⊗ M` with `(P ⊗ [I_E]) ⊠ N`
  (`TauCeti.TypeDAStructure.typeABoxDifferential_typeABoxModule`).
* **Restricting to the matching generators.** `P ⊠ N` is the restriction of `(P ⊗ [I_E]) ⊠ N` to
  the generators with matching idempotents, relabelled; no coefficient leads from them to the
  others, so the box tensor differential of a row vector supported on them is that of the
  restriction there and vanishes elsewhere
  (`TauCeti.TypeDStructure.typeABoxDifferential_restrict_apply_of_act_eq_zero`,
  `TauCeti.TypeDStructure.typeABoxDifferential_apply_eq_zero_of_act_eq_zero`). Cutting each entry
  of `E ⊗ M` along the idempotents of `E`, which sum to `1`, recovers it.

## Main definitions

* `TauCeti.TypeDStructure.typeABoxTypeDDRowAssoc`: the reassociation of the row vectors of
  `M ⊠ (P ⊠ N)` as row vectors of `(M ⊠ P) ⊠ N`.

## Main results

* `TauCeti.TypeDStructure.typeABoxDifferential_comp_apply`: maps of modules intertwining the
  operations intertwine the box tensor differentials.
* `TauCeti.TypeDStructure.typeABoxDifferential_restrict_apply_of_act_eq_zero`,
  `TauCeti.TypeDStructure.typeABoxDifferential_apply_eq_zero_of_act_eq_zero`,
  `TauCeti.TypeDStructure.typeABoxDifferential_reindex_apply`: box tensor differentials of
  restrictions and relabellings of type `D` structures.
* `TauCeti.TypeDAStructure.rTensor_typeABoxAct_lTensor_apply`: the operations of `E ⊗ (M ⊠ P)` are
  those of `(E ⊗ M) ⊠ (P ⊗ [I_E])`.
* `TauCeti.TypeDAStructure.typeABoxDifferential_lTensor_typeABoxModule`: associativity,
  `(M ⊠ P) ⊠ N = M ⊠ (P ⊠ N)`.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bimodules in bordered Heegaard Floer homology*,
  Geom. Topol. **19** (2015), 525–724, [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), §2.3
  (box tensor products of modules with bimodules and their associativity) and §2.2 (type `DD`
  structures as type `D` structures over a tensor product of algebras).
-/

public section

open Finset
open scoped TensorProduct

namespace TauCeti

namespace TypeDStructure

variable {R A M : Type*} [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M] [Module R M]
  {d : A →ₗ[R] A} {S : Type*} {ι : S → A} {X : Type*} [Fintype X] [DecidableEq X]
  (N : TypeDStructure d ι X) (Mm : UngradedAInfinityRightModule d M)

/-- **Box tensor differentials commute with maps of modules.** A linear map `e : M → M'`
intertwining the operations of two `A∞` modules intertwines their box tensor differentials with
`N`, applied to the row vectors entrywise, when the operations of both matrix modules along the
coefficient matrix of `N` vanish from some arity on. -/
theorem typeABoxDifferential_comp_apply {M' : Type*} [AddCommGroup M'] [Module R M']
    (Mm' : UngradedAInfinityRightModule d M') (e : M →ₗ[R] M')
    (he : ∀ n a m, Mm'.act n a (e m) = e (Mm.act n a m)) {K : ℕ}
    (hK : ∀ n, K ≤ n → (Mm.matrixAct X n fun _ => N.coeff) = 0)
    (hK' : ∀ n, K ≤ n → (Mm'.matrixAct X n fun _ => N.coeff) = 0) (φ : X → M) (z : X) :
    N.typeABoxDifferential Mm' (fun x => e (φ x)) z = e (N.typeABoxDifferential Mm φ z) := by
  rw [N.typeABoxDifferential_apply_eq_sum Mm' hK', N.typeABoxDifferential_apply_eq_sum Mm hK]
  simp only [map_sum]
  refine sum_congr rfl fun n _ => sum_congr rfl fun x _ => ?_
  split_ifs
  · exact he _ _ _
  · exact (map_zero e).symm

variable {p : X → Prop} [DecidablePred p] (hp : ∀ x y, p x → ¬p y → N.coeff x y = 0)

include hp in
/-- **The box tensor differential of a restriction.** If no coefficient of `N` leads from the
generators satisfying `p` to the others, the box tensor differential of the restriction of `N` to
them is that of `N` on row vectors vanishing off them, when the operations of `M` vanish from some
arity on. -/
theorem typeABoxDifferential_restrict_apply_of_act_eq_zero {K : ℕ}
    (hK : ∀ n, K ≤ n → Mm.act n = 0) {φ : X → M} (hφ : ∀ x, ¬p x → φ x = 0) (z : {x // p x}) :
    (N.restrict p hp).typeABoxDifferential Mm (fun x => φ x) z = N.typeABoxDifferential Mm φ z := by
  rw [typeABoxDifferential_def, typeABoxDifferential_def,
    UngradedAInfinityRightModule.twistedDifferential_eq_sum _ (K := K) fun n hn => by
      rw [UngradedAInfinityRightModule.matrix_act,
        Mm.matrixAct_eq_zero_of_act_eq_zero _ (hK n hn), _root_.zero_apply],
    UngradedAInfinityRightModule.twistedDifferential_eq_sum _ (K := K) fun n hn => by
      rw [UngradedAInfinityRightModule.matrix_act,
        Mm.matrixAct_eq_zero_of_act_eq_zero _ (hK n hn), _root_.zero_apply]]
  simp only [LinearMap.sum_apply, Finset.sum_apply, UngradedAInfinityRightModule.matrix_act]
  refine sum_congr rfl fun n _ => ?_
  refine (Mm.matrixAct_apply_of_injective_of_forall_notMem_range Subtype.val_injective _ _
    (fun _ _ _ => by rw [restrict_coeff]) (fun _ a b hb => hp _ _ a.property fun hpb =>
      hb ⟨⟨b, hpb⟩, rfl⟩) (fun a ha => hφ a fun hpa => ha ⟨⟨a, hpa⟩, rfl⟩) z).symm

omit [DecidablePred p] in
include hp in
/-- **The box tensor differential does not leave a closed set of generators.** If no coefficient
of `N` leads from the generators satisfying `p` to the others, the box tensor differential of a
row vector vanishing off them vanishes off them, when the operations of `M` vanish from some arity
on. -/
theorem typeABoxDifferential_apply_eq_zero_of_act_eq_zero {K : ℕ}
    (hK : ∀ n, K ≤ n → Mm.act n = 0) {φ : X → M} (hφ : ∀ x, ¬p x → φ x = 0) {z : X}
    (hz : ¬p z) : N.typeABoxDifferential Mm φ z = 0 := by
  rw [N.typeABoxDifferential_apply_eq_sum_of_act_eq_zero Mm hK]
  refine sum_eq_zero fun n _ => sum_eq_zero fun x _ => ?_
  split_ifs with hxz
  · by_cases hx0 : p (x 0)
    · -- A path from a generator satisfying `p` to one that does not steps out of `p`.
      obtain ⟨l, hl⟩ : ∃ l : Fin n, p (x l.castSucc) ∧ ¬p (x l.succ) := by
        by_contra! hne
        have hmem (k : Fin (n + 1)) : p (x k) := by
          induction k using Fin.induction with
          | zero => exact hx0
          | succ k ih => exact hne k ih
        exact hz (hxz ▸ hmem (Fin.last n))
      rw [(Mm.act n).map_coord_zero l (hp _ _ hl.1 hl.2), LinearMap.zero_apply]
    · rw [hφ _ hx0, map_zero]
  · rfl

/-- **The box tensor differential of a relabelling.** Relabelling the generators of `N` along an
equivalence `e : X ≃ X'` relabels its box tensor differential. -/
theorem typeABoxDifferential_reindex_apply {X' : Type*} [Fintype X'] [DecidableEq X'] (e : X ≃ X')
    (φ : X → M) (z : X) :
    (N.reindex e).typeABoxDifferential Mm (φ ∘ e.symm) (e z) = N.typeABoxDifferential Mm φ z := by
  have hcoeff : (N.reindex e).coeff = Matrix.reindex e e N.coeff := by
    ext x y
    rw [reindex_coeff, Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [typeABoxDifferential_def, typeABoxDifferential_def, hcoeff,
    UngradedAInfinityRightModule.twistedDifferential_reindex_apply]

/-! ### Reassociating row vectors -/

section RowAssoc

variable {R A E M : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring E] [Algebra R E]
  [AddCommGroup M] [Module R M] {dA : A →ₗ[R] A} {dE : E →ₗ[R] E} {T U : Type*} [DecidableEq T]
  {ιA : T → A} {ιE : U → E} {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
  (N : TypeDDStructure dA dE ιA ιE X) (idemA : Y → T)

/-- The **reassociation of row vectors** of box tensor products with a type `DD` structure `N` over
`A` and `E`, for a type `A` module `M` and generators `Y` with right idempotents `idemA` (those of
a type `DA` bimodule `P`). A row vector `φ` of `M ⊠ (P ⊠ N)`, over the generators `y ⊗ x` of
`P ⊠ N` with `idemA y = (idem x).1` and with entries in `E ⊗ M`, goes to the row vector of
`(M ⊠ P) ⊠ N` over `X` whose entry at `x` is the element of `E ⊗ (M ⊠ P)`, a row vector over `Y`
with entries in `E ⊗ M`, with the entries `φ (y ⊗ x)` at the `y` matching `x` and `0` at the
others. -/
noncomputable def typeABoxTypeDDRowAssoc :
    ({p : Y × X // idemA p.1 = (N.idem p.2).1} → E ⊗[R] M) →ₗ[R] X → E ⊗[R] (Y → M) :=
  LinearMap.pi fun x => (TensorProduct.piRight R R E fun _ : Y => M).symm.toLinearMap ∘ₗ
    LinearMap.pi fun y => if h : idemA y = (N.idem x).1 then LinearMap.proj ⟨(y, x), h⟩ else 0

/-- The entries of the reassociated row vector: `φ (y ⊗ x)` at `y` in the entry at `x` when `y`
matches `x`, and `0` otherwise. -/
@[simp]
theorem piRight_typeABoxTypeDDRowAssoc_apply
    (φ : {p : Y × X // idemA p.1 = (N.idem p.2).1} → E ⊗[R] M) (x : X) (y : Y) :
    TensorProduct.piRight R R E (fun _ : Y => M) (N.typeABoxTypeDDRowAssoc idemA φ x) y =
      if h : idemA y = (N.idem x).1 then φ ⟨(y, x), h⟩ else 0 := by
  simp only [typeABoxTypeDDRowAssoc, LinearMap.pi_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
  split_ifs <;> rfl

end RowAssoc

end TypeDStructure

namespace TypeDAStructure

variable {R A B E : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B] [Ring E]
  [Algebra R E] {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {dE : E →ₗ[R] E} {S U : Type*} {ιB : S → B}
  {ιE : U → E} {Y : Type*} [Fintype Y] [DecidableEq Y] [Fintype U] [DecidableEq U]
  (P : TypeDAStructure dA dB ιB Y) {M : Type*} [AddCommGroup M] [Module R M]
  (Mm : UngradedAInfinityRightModule dB M) [CharP R 2] {hE : IsUngradedDGAlgebra dE}
  {hι : ∀ u, dE (ιE u) = 0} {hιι : ∀ u, ιE u * ιE u = ιE u} {hsum : ∑ u, ιE u = 1}

/-! ### Extending `M ⊠ P` by a differential algebra -/

section LTensor

/-- One cut of the operations of `(E ⊗ M) ⊠ (P ⊗ [I_E])` on pure tensors: along a cut `x` of the
inputs `aᵢ ⊗ eᵢ` into `k` blocks, the operation of the matrix module of `E ⊗ M` on the row vector
`(y, u) ↦ e₀ ιE u ⊗ ψ y` is the operation of the matrix module of `M` on `ψ`, tensored with
`e₀ ε₁ ⋯ εₖ ιE u`, where `εₜ` is the ordered product of the `eᵢ` in the `t`-th block, plus the
term `d_E e₀ ιE u ⊗ ψ y` of `m₁` when `k = 0`. -/
private theorem lTensor_matrix_act_rTensor_blockMatrix_tmul_apply {n k : ℕ} (a : Fin n → A)
    (e : Fin n → E) (x : Fin (k + 1) → Fin (n + 1)) (e₀ : E) (ψ : Y → M) (y : Y) (u : U) :
    ((Mm.lTensor hE).matrix (Y × U)).act k
        (fun t => (P.rTensor ιE hE hι hιι hsum).blockMatrix (fun i => a i ⊗ₜ[R] e i)
          (x t.castSucc) (x t.succ)) (fun p => (e₀ * ιE p.2) ⊗ₜ[R] ψ p.1) (y, u) =
      (e₀ * (List.ofFn fun t : Fin k => (List.ofFn fun l : Fin ((x t.succ : ℕ) - x t.castSucc) =>
          e ⟨x t.castSucc + l, by have := (x t.succ).isLt; have := l.isLt; omega⟩).prod).prod *
          ιE u) ⊗ₜ[R] (Mm.matrix Y).act k (fun t => P.blockMatrix a (x t.castSucc) (x t.succ))
            ψ y +
        if k = 0 then (dE e₀ * ιE u) ⊗ₜ[R] ψ y else 0 := by
  set L : Fin k → E := fun t => (List.ofFn fun l : Fin ((x t.succ : ℕ) - x t.castSucc) =>
    e ⟨x t.castSucc + l, by have := (x t.succ).isLt; have := l.isLt; omega⟩).prod with hL
  rw [UngradedAInfinityRightModule.matrix_act, UngradedAInfinityRightModule.matrix_act,
    UngradedAInfinityRightModule.matrixAct_apply, UngradedAInfinityRightModule.matrixAct_apply]
  simp only [blockMatrix_rTensor_tmul_apply, UngradedAInfinityRightModule.lTensor_act_tmul_tmul]
  -- A path of generators `(y, u)` is a path in `Y` together with a path in `U`.
  rw [← (Equiv.arrowProdEquivProdArrow _ _ _).symm.sum_comp, Fintype.sum_prod_type]
  simp only [Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_symm_mk, Prod.mk.injEq, ite_add_zero,
    sum_add_distrib, TensorProduct.tmul_sum]
  congr 1
  · refine sum_congr rfl fun w _ => ?_
    by_cases hw : w (Fin.last k) = y
    · -- Summing over the paths in `U` ending at `u` multiplies out the idempotents.
      simp only [hw, true_and, ite_true]
      rw [mul_assoc e₀, ← TauCeti.sum_ite_idem_mul_prod_ofFn hιι hsum u L, Finset.mul_sum,
        TensorProduct.sum_tmul]
      refine sum_congr rfl fun v _ => ?_
      split_ifs <;> simp [hL, mul_assoc]
    · simp [hw]
  · split_ifs with hk
    · subst hk
      rw [← (Equiv.funUnique (Fin 1) Y).symm.sum_comp]
      simp [← (Equiv.funUnique (Fin 1) U).symm.sum_comp, hE.map_mul, hι, ite_and]
    · simp

/-- The operations of `E ⊗ (M ⊠ P)` and of `(E ⊗ M) ⊠ (P ⊗ [I_E])` on pure tensors: both sum,
over the cuts of the inputs `aᵢ ⊗ eᵢ`, the operations of the matrix module of `M` along the blocks
of `P`, tensored with `e₀ e₁ ⋯ eₙ ιE u`, plus the term `d_E e₀ ιE u ⊗ ψ y` of `m₁`. -/
private theorem rTensor_typeABoxAct_lTensor_tmul_apply (hM : ∃ K, ∀ k, K ≤ k → Mm.act k = 0)
    {n : ℕ} (a : Fin n → A) (e : Fin n → E) (e₀ : E) (ψ : Y → M) (y : Y) (u : U) :
    (P.rTensor ιE hE hι hιι hsum).typeABoxAct (Mm.lTensor hE) n (fun i => a i ⊗ₜ[R] e i)
        (fun p => (e₀ * ιE p.2) ⊗ₜ[R] ψ p.1) (y, u) =
      (LinearMap.mulRight R (ιE u)).rTensor M (TensorProduct.piRight R R E (fun _ : Y => M)
        (((P.typeABoxModule Mm hM).lTensor hE).act n (fun i => a i ⊗ₜ[R] e i) (e₀ ⊗ₜ[R] ψ)) y) := by
  have ⟨K, hK⟩ := hM
  have hK' : ∀ k, K + 1 ≤ k → Mm.act k = 0 := fun k hk => hK k (by omega)
  have hKE : ∀ k, K + 1 ≤ k → (Mm.lTensor hE).act k = 0 := fun k hk =>
    Mm.lTensor_act_eq_zero hE (by omega) (hK k (by omega))
  rw [UngradedAInfinityRightModule.lTensor_act_tmul_tmul, typeABoxModule_act, map_add,
    Pi.add_apply, map_add]
  simp only [TensorProduct.piRight_apply, TensorProduct.piRightHom_tmul, LinearMap.rTensor_tmul,
    LinearMap.mulRight_apply]
  rw [(P.rTensor ιE hE hι hιι hsum).typeABoxAct_apply (Mm.lTensor hE) hKE,
    P.typeABoxAct_apply Mm hK']
  simp only [Finset.sum_apply, apply_ite (fun f : Y × U → E ⊗[R] M => f (y, u)),
    apply_ite (fun f : Y → M => f y), Pi.zero_apply,
    lTensor_matrix_act_rTensor_blockMatrix_tmul_apply, TensorProduct.tmul_sum,
    TensorProduct.tmul_ite, ite_add_zero, sum_add_distrib]
  congr 1
  · -- Along a nondecreasing cut the products of the blocks multiply out to `e₁ ⋯ eₙ`; a cut
    -- with a decreasing step meets a vanishing entry of the block matrix.
    refine sum_congr rfl fun k _ => sum_congr rfl fun x _ => ?_
    split_ifs with hx
    · by_cases hmono : ∀ t : Fin k, x t.castSucc ≤ x t.succ
      · rw [List.prod_ofFn_prod_ofFn_blocks e x hmono hx.1 hx.2]
      · obtain ⟨t, ht⟩ := not_forall.mp hmono
        rw [((Mm.matrix Y).act k).map_coord_zero t (P.blockMatrix_apply_of_lt a (not_le.mp ht))]
        simp
    · rfl
  · -- The term `d_E e₀ ⊗ ψ` of `m₁` comes from the cut of no inputs into no blocks.
    rw [sum_range_succ', sum_eq_zero fun k _ => sum_eq_zero fun x _ => by simp, zero_add]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [← (Equiv.funUnique (Fin 1) (Fin 1)).symm.sum_comp]
      simp
    · rw [ite_eq_right fun h => absurd h hn.ne', map_zero, Pi.zero_apply, map_zero]
      refine sum_eq_zero fun x _ => ite_eq_right fun h => absurd
        (congrArg Fin.val (h.1.symm.trans h.2)) ?_
      simp only [Fin.val_zero, Fin.val_last]
      omega

/-- **The operations of `E ⊗ (M ⊠ P)` are those of `(E ⊗ M) ⊠ (P ⊗ [I_E])`.** Let `M` be an `A∞`
module over `B` whose operations vanish from some arity on, `^B P_A` a type `DA` bimodule and `E`
a differential algebra whose idempotents `ιE u` are cycles summing to `1`, over a ring of
characteristic two. Send an element `ξ` of `E ⊗ (M ⊠ P)`, a row vector over `Y` with entries in
`E ⊗ M`, to the row vector over `Y × U` whose entry at `(y, u)` is the entry of `ξ` at `y`
multiplied on the right by `ιE u` in the factor `E`. This map carries the operations of the
`A∞` module `E ⊗ (M ⊠ P)` over `A ⊗ E` to those of the box tensor product of the `A∞` module
`E ⊗ M` over `B ⊗ E` with the extension `P ⊗ [I_E]`. -/
theorem rTensor_typeABoxAct_lTensor_apply (hM : ∃ K, ∀ k, K ≤ k → Mm.act k = 0) (n : ℕ)
    (c : Fin n → A ⊗[R] E) (ξ : E ⊗[R] (Y → M)) (y : Y) (u : U) :
    (P.rTensor ιE hE hι hιι hsum).typeABoxAct (Mm.lTensor hE) n c
        (fun p => (LinearMap.mulRight R (ιE p.2)).rTensor M
          (TensorProduct.piRight R R E (fun _ : Y => M) ξ p.1)) (y, u) =
      (LinearMap.mulRight R (ιE u)).rTensor M (TensorProduct.piRight R R E (fun _ : Y => M)
        (((P.typeABoxModule Mm hM).lTensor hE).act n c ξ) y) := by
  -- Both sides are additive in `ξ`, so it suffices to treat pure tensors `e₀ ⊗ ψ`.
  induction ξ using TensorProduct.inductionOn with
  | add ξ ξ' hξ hξ' =>
    have hadd : (fun p : Y × U => (LinearMap.mulRight R (ιE p.2)).rTensor M
        (TensorProduct.piRight R R E (fun _ : Y => M) (ξ + ξ') p.1)) =
        (fun p : Y × U => (LinearMap.mulRight R (ιE p.2)).rTensor M
          (TensorProduct.piRight R R E (fun _ : Y => M) ξ p.1)) +
        (fun p : Y × U => (LinearMap.mulRight R (ιE p.2)).rTensor M
          (TensorProduct.piRight R R E (fun _ : Y => M) ξ' p.1)) := by
      funext p
      simp only [map_add, Pi.add_apply]
    rw [hadd, map_add, Pi.add_apply, hξ, hξ', map_add, map_add, Pi.add_apply, map_add]
  | tmul e₀ ψ =>
    have hv : (fun p : Y × U => (LinearMap.mulRight R (ιE p.2)).rTensor M
        (TensorProduct.piRight R R E (fun _ : Y => M) (e₀ ⊗ₜ[R] ψ) p.1)) =
        fun p => (e₀ * ιE p.2) ⊗ₜ[R] ψ p.1 := by
      funext p
      simp
    rw [hv]
    -- Both sides are multilinear in the inputs, so it suffices to treat pure tensors `aᵢ ⊗ eᵢ`.
    exact MultilinearMap.map_apply_eq_map_apply_of_tmul
      (f := (P.rTensor ιE hE hι hιι hsum).typeABoxAct (Mm.lTensor hE) n)
      (g := ((P.typeABoxModule Mm hM).lTensor hE).act n)
      (LinearMap.proj (y, u) ∘ₗ LinearMap.applyₗ fun p : Y × U => (e₀ * ιE p.2) ⊗ₜ[R] ψ p.1)
      ((LinearMap.mulRight R (ιE u)).rTensor M ∘ₗ LinearMap.proj y ∘ₗ
        (TensorProduct.piRight R R E fun _ : Y => M).toLinearMap ∘ₗ
        LinearMap.applyₗ (e₀ ⊗ₜ[R] ψ))
      (fun a e => P.rTensor_typeABoxAct_lTensor_tmul_apply Mm hM a e e₀ ψ y u) c

end LTensor

/-! ### Associativity -/

section Associativity

variable {T : Type*} [DecidableEq T] {ιA : T → A} {idemA : Y → T} {X : Type*} [Fintype X]
  [DecidableEq X] (N : TypeDDStructure dA dE ιA ιE X)

variable (ιE) in
/-- The map from `E ⊗ (M ⊠ P)` to the row vectors of `(E ⊗ M) ⊠ (P ⊗ [I_E])` of
`rTensor_typeABoxAct_lTensor_apply`: the entry at `(y, u)` is the entry at `y`, multiplied on the
right by `ιE u` in the factor `E`. -/
private noncomputable def lTensorRow : E ⊗[R] (Y → M) →ₗ[R] Y × U → E ⊗[R] M :=
  LinearMap.pi fun q : Y × U => (LinearMap.mulRight R (ιE q.2)).rTensor M ∘ₗ
    LinearMap.proj q.1 ∘ₗ (TensorProduct.piRight R R E fun _ : Y => M).toLinearMap

omit [Fintype U] [DecidableEq U] [CharP R 2] in
private theorem lTensorRow_apply (ξ : E ⊗[R] (Y → M)) (q : Y × U) :
    lTensorRow ιE ξ q = (LinearMap.mulRight R (ιE q.2)).rTensor M
      (TensorProduct.piRight R R E (fun _ : Y => M) ξ q.1) :=
  (rfl)

/-- The row vector `φ` of `M ⊠ (P ⊠ N)` extended by zero from the generators `y ⊗ x` of `P ⊠ N`
to all generators `(y ⊗ u) ⊗ x` of `(P ⊗ [I_E]) ⊠ N`. -/
private noncomputable def extendRow (φ : {p : Y × X // idemA p.1 = (N.idem p.2).1} → E ⊗[R] M) :
    (Y × U) × X → E ⊗[R] M :=
  fun q => if hq : (idemA q.1.1, q.1.2) = N.idem q.2 then φ (boxTensorTypeDDEquiv N ⟨q, hq⟩)
    else 0

omit [Fintype U] [DecidableEq X] [CharP R 2] in
/-- `lTensorRow` sends the reassociated row vector of `φ` to the extension of `φ` by zero, when the
entries of `φ` lie in the summands of the idempotents of `E` of their generators. -/
private theorem lTensorRow_typeABoxTypeDDRowAssoc (hιo : ∀ u v, u ≠ v → ιE u * ιE v = 0)
    (φ : {p : Y × X // idemA p.1 = (N.idem p.2).1} → E ⊗[R] M)
    (hφ : ∀ q, (LinearMap.mulRight R (ιE (N.idem q.val.2).2)).rTensor M (φ q) = φ q) (x : X)
    (q : Y × U) :
    lTensorRow ιE (N.typeABoxTypeDDRowAssoc idemA φ x) q = extendRow N φ (q, x) := by
  obtain ⟨y, u⟩ := q
  rw [lTensorRow_apply, TypeDStructure.piRight_typeABoxTypeDDRowAssoc_apply, extendRow]
  dsimp only
  by_cases hy : idemA y = (N.idem x).1
  · by_cases hu : u = (N.idem x).2
    · subst hu
      have hq : (idemA y, (N.idem x).2) = N.idem x := Prod.ext hy rfl
      have he : boxTensorTypeDDEquiv N ⟨((y, (N.idem x).2), x), hq⟩ = ⟨(y, x), hy⟩ :=
        Subtype.ext (coe_boxTensorTypeDDEquiv_apply N _)
      rw [dite_eq_left hy, dite_eq_left hq, he]
      exact hφ ⟨(y, x), hy⟩
    · -- The idempotents `ιE (idem x).2` and `ιE u` are orthogonal.
      rw [dite_eq_left hy, dite_eq_right fun hq => hu (congrArg Prod.snd hq), ← hφ ⟨(y, x), hy⟩,
        ← LinearMap.comp_apply, ← LinearMap.rTensor_comp, ← LinearMap.mulRight_mul,
        hιo _ _ (Ne.symm hu)]
      simp
  · rw [dite_eq_right hy, dite_eq_right fun hq => hy (congrArg Prod.fst hq), map_zero]

omit [DecidableEq T] in
/-- The box tensor differentials of `E ⊗ (M ⊠ P)` and of `(E ⊗ M) ⊠ (P ⊗ [I_E])` along `N` are
finite sums when the operations of `M` vanish from some arity on and `N` is bounded or the
operations of `P` vanish from some arity on. -/
private theorem exists_matrixAct_lTensor_typeABoxModule_eq_zero
    (hM : ∃ K, ∀ k, K ≤ k → Mm.act k = 0)
    (hME : ∃ K, ∀ k, K ≤ k → (Mm.lTensor hE).act k = 0)
    (h : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0) :
    ∃ K, (∀ n, K ≤ n →
      (((P.typeABoxModule Mm hM).lTensor hE).matrixAct X n fun _ => N.coeff) = 0) ∧
      ∀ n, K ≤ n → (((P.rTensor ιE hE hι hιι hsum).typeABoxModule (Mm.lTensor hE) hME).matrixAct
        X n fun _ => N.coeff) = 0 := by
  rcases h with hN | ⟨L, hL⟩
  · obtain ⟨K, hK⟩ := N.isBounded_iff.mp hN
    exact ⟨K, fun n hn => N.matrixAct_eq_zero_of_iteratedCoeff_eq_zero _ (hK n hn)
      fun _ => Or.inl rfl, fun n hn => N.matrixAct_eq_zero_of_iteratedCoeff_eq_zero _ (hK n hn)
      fun _ => Or.inl rfl⟩
  · obtain ⟨K₁, hK₁⟩ := P.exists_forall_ge_typeABoxModule_act_eq_zero Mm hM ⟨L, hL⟩
    obtain ⟨K₂, hK₂⟩ := (P.rTensor ιE hE hι hιι hsum).exists_forall_ge_typeABoxModule_act_eq_zero
      (Mm.lTensor hE) hME ⟨L, fun l hl => P.rTensor_coeff_eq_zero (hL l hl)⟩
    refine ⟨K₁ + K₂ + 1, fun n hn => ?_, fun n hn => ?_⟩
    · rw [UngradedAInfinityRightModule.matrixAct_eq_zero_of_act_eq_zero _ _
        (UngradedAInfinityRightModule.lTensor_act_eq_zero _ hE (by omega) (hK₁ n (by omega))),
        _root_.zero_apply]
    · rw [UngradedAInfinityRightModule.matrixAct_eq_zero_of_act_eq_zero _ _ (hK₂ n (by omega)),
        _root_.zero_apply]

omit [DecidableEq T] in
/-- **Associativity before restricting to matching generators**: the box tensor differential of
`E ⊗ (M ⊠ P)` with `N`, carried by `lTensorRow`, is that of `E ⊗ M` with `(P ⊗ [I_E]) ⊠ N`. -/
private theorem lTensorRow_typeABoxDifferential_apply (hdB : IsUngradedDGAlgebra dB)
    (hM : ∃ K, ∀ k, K ≤ k → Mm.act k = 0) (hME : ∃ K, ∀ k, K ≤ k → (Mm.lTensor hE).act k = 0)
    (h : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0)
    (h' : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → (P.rTensor ιE hE hι hιι hsum).coeff k = 0)
    (ψ : X → E ⊗[R] (Y → M)) (x : X) (q : Y × U) :
    lTensorRow ιE (N.typeABoxDifferential ((P.typeABoxModule Mm hM).lTensor hE) ψ x) q =
      ((P.rTensor ιE hE hι hιι hsum).boxTypeD N (hdB.tensorProduct hE) h').typeABoxDifferential
        (Mm.lTensor hE) (fun p => lTensorRow ιE (ψ p.2) p.1) (q, x) := by
  obtain ⟨K, hK₁, hK₂⟩ := P.exists_matrixAct_lTensor_typeABoxModule_eq_zero Mm N hM hME h
  rw [← N.typeABoxDifferential_comp_apply ((P.typeABoxModule Mm hM).lTensor hE)
    ((P.rTensor ιE hE hι hιι hsum).typeABoxModule (Mm.lTensor hE) hME) (lTensorRow ιE)
    (fun n c ξ => funext fun q => by
      rw [typeABoxModule_act, lTensorRow_apply]
      exact P.rTensor_typeABoxAct_lTensor_apply Mm hM n c ξ q.1 q.2) hK₁ hK₂]
  exact (P.rTensor ιE hE hι hιι hsum).typeABoxDifferential_typeABoxModule N (Mm.lTensor hE)
    (hdB.tensorProduct hE) hME h' _ x q

/-- The box tensor differential of `E ⊗ M` with `(P ⊗ [I_E]) ⊠ N` on the extension of `φ` by zero:
at a generator `(y ⊗ (idem x).2) ⊗ x` with `idemA y = (idem x).1` it is the box tensor
differential of `E ⊗ M` with `P ⊠ N` at `y ⊗ x`, and at the other generators it vanishes. -/
private theorem typeABoxDifferential_extendRow (hdB : IsUngradedDGAlgebra dB)
    (hP : P.IsRightIdemCompatible ιA idemA) (hιA : ∀ s t, s ≠ t → ιA s * ιA t = 0)
    (hιo : ∀ u v, u ≠ v → ιE u * ιE v = 0) (hME : ∃ K, ∀ k, K ≤ k → (Mm.lTensor hE).act k = 0)
    (h : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0)
    (h' : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → (P.rTensor ιE hE hι hιι hsum).coeff k = 0)
    (φ : {p : Y × X // idemA p.1 = (N.idem p.2).1} → E ⊗[R] M) (y : Y) (u : U) (x : X) :
    ((P.rTensor ιE hE hι hιι hsum).boxTypeD N (hdB.tensorProduct hE) h').typeABoxDifferential
        (Mm.lTensor hE) (extendRow N φ) ((y, u), x) =
      if hyu : idemA y = (N.idem x).1 ∧ u = (N.idem x).2 then
        (P.boxTensorTypeDD N hP hιA hdB hE hι hιι hsum hιo h).typeABoxDifferential
          (Mm.lTensor hE) φ ⟨(y, x), hyu.1⟩
      else 0 := by
  obtain ⟨K, hK⟩ := hME
  -- No coefficient leads from the matching generators to the others, and the extension of `φ`
  -- vanishes off them.
  have hp (q q' : (Y × U) × X) (hq : (idemA q.1.1, q.1.2) = N.idem q.2)
      (hq' : ¬(idemA q'.1.1, q'.1.2) = N.idem q'.2) :
      ((P.rTensor ιE hE hι hιι hsum).boxTypeD N (hdB.tensorProduct hE) h').coeff q q' = 0 := by
    rw [boxTypeD_coeff]
    exact (P.rTensor ιE hE hι hιι hsum).boxCoeff_eq_zero_of_isRightIdemCompatible N
      (hP.rTensor hιo) (Algebra.TensorProduct.tmul_mul_tmul_eq_zero_of_ne hιA hιo) hq hq'
  have hext0 (q : (Y × U) × X) (hq : ¬(idemA q.1.1, q.1.2) = N.idem q.2) :
      extendRow N φ q = 0 := dite_eq_right hq
  split_ifs with hyu
  · obtain ⟨hy, rfl⟩ := hyu
    -- `P ⊠ N` is the restriction of `(P ⊗ [I_E]) ⊠ N` to the matching generators, relabelled.
    have hφe : φ = (fun z : {q : (Y × U) × X // (idemA q.1.1, q.1.2) = N.idem q.2} =>
        extendRow N φ z) ∘ (boxTensorTypeDDEquiv N).symm := by
      funext z
      rw [Function.comp_apply, extendRow, dite_eq_left ((boxTensorTypeDDEquiv N).symm z).property,
        Subtype.coe_eta, Equiv.apply_symm_apply]
    generalize extendRow N φ = ψ at hφe hext0 ⊢
    rw [boxTensorTypeDD_eq_reindex, hφe, ← (boxTensorTypeDDEquiv N).apply_symm_apply ⟨(y, x), hy⟩,
      TypeDStructure.typeABoxDifferential_reindex_apply, boxTensorTypeD_eq_restrict,
      TypeDStructure.typeABoxDifferential_restrict_apply_of_act_eq_zero _ _ _ hK hext0,
      coe_boxTensorTypeDDEquiv_symm_apply]
  · refine TypeDStructure.typeABoxDifferential_apply_eq_zero_of_act_eq_zero _ _ hp hK hext0
      fun hq => hyu ⟨congrArg Prod.fst hq, congrArg Prod.snd hq⟩

/-- **Associativity of the box tensor product of a type `A` module with a type `DD` structure,
`(M ⊠ P) ⊠ N = M ⊠ (P ⊠ N)`.** Let `M` be an `A∞` module over `B` whose operations vanish from
some arity on, `^B P_A` a type `DA` bimodule compatible with right idempotents `idemA` over
orthogonal idempotents of `A`, and `N` a type `DD` structure over `A` and a differential algebra
`E` whose idempotents are orthogonal cycles summing to `1`, with `N` bounded or the operations of
`P` vanishing from some arity on, over a ring of characteristic two. Read `(M ⊠ P) ⊠ N` on the box
tensor differential of the `A∞` module `E ⊗ (M ⊠ P)` with `N`, and `M ⊠ (P ⊠ N)` on that of
`E ⊗ M` with the type `DD` structure `P ⊠ N`. Then the reassociation of row vectors
(`TauCeti.TypeDStructure.typeABoxTypeDDRowAssoc`) intertwines the two differentials on every row
vector `φ` of `M ⊠ (P ⊠ N)` whose entry at each generator `y ⊗ x` lies in the summand
`E ιE u ⊗ M` of the idempotent `u = (idem x).2` of `E` over which `y ⊗ x` lies. -/
theorem typeABoxDifferential_lTensor_typeABoxModule (hdB : IsUngradedDGAlgebra dB)
    (hP : P.IsRightIdemCompatible ιA idemA) (hιA : ∀ s t, s ≠ t → ιA s * ιA t = 0)
    (hE : IsUngradedDGAlgebra dE) (hι : ∀ u, dE (ιE u) = 0) (hιι : ∀ u, ιE u * ιE u = ιE u)
    (hsum : ∑ u, ιE u = 1) (hιo : ∀ u v, u ≠ v → ιE u * ιE v = 0)
    (hM : ∃ K, ∀ k, K ≤ k → Mm.act k = 0) (h : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0)
    (φ : {p : Y × X // idemA p.1 = (N.idem p.2).1} → E ⊗[R] M)
    (hφ : ∀ q, (LinearMap.mulRight R (ιE (N.idem q.val.2).2)).rTensor M (φ q) = φ q) :
    N.typeABoxDifferential ((P.typeABoxModule Mm hM).lTensor hE)
        (N.typeABoxTypeDDRowAssoc idemA φ) =
      N.typeABoxTypeDDRowAssoc idemA
        ((P.boxTensorTypeDD N hP hιA hdB hE hι hιι hsum hιo h).typeABoxDifferential
          (Mm.lTensor hE) φ) := by
  have hME : ∃ K, ∀ k, K ≤ k → (Mm.lTensor hE).act k = 0 :=
    let ⟨K, hK⟩ := hM
    ⟨K + 1, fun k hk => Mm.lTensor_act_eq_zero hE (by omega) (hK k (by omega))⟩
  have h' : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → (P.rTensor ιE hE hι hιι hsum).coeff k = 0 :=
    h.imp_right fun ⟨K, hK⟩ => ⟨K, fun k hk => P.rTensor_coeff_eq_zero (hK k hk)⟩
  -- Cut each entry along the idempotents of `E`, which sum to `1`.
  have hdecomp (t : E ⊗[R] M) : t = ∑ u, (LinearMap.mulRight R (ιE u)).rTensor M t := by
    induction t using TensorProduct.inductionOn with
    | tmul e m => simp [← TensorProduct.sum_tmul, ← Finset.mul_sum, hsum]
    | add t t' ht ht' =>
      rw [Finset.sum_congr rfl fun u _ => map_add _ t t', sum_add_distrib, ← ht, ← ht']
  have hrow : (fun p : (Y × U) × X => lTensorRow ιE (N.typeABoxTypeDDRowAssoc idemA φ p.2) p.1) =
      extendRow N φ := funext fun p => lTensorRow_typeABoxTypeDDRowAssoc N hιo φ hφ p.2 p.1
  funext x
  refine (TensorProduct.piRight R R E fun _ : Y => M).injective (funext fun y => ?_)
  rw [TypeDStructure.piRight_typeABoxTypeDDRowAssoc_apply]
  refine (hdecomp _).trans ?_
  -- The cut entries are the entries of `(E ⊗ M) ⊠ ((P ⊗ [I_E]) ⊠ N)` on the extension of `φ` by
  -- zero, and only the idempotent `(idem x).2` contributes.
  trans ∑ u, if hyu : idemA y = (N.idem x).1 ∧ u = (N.idem x).2 then
      (P.boxTensorTypeDD N hP hιA hdB hE hι hιι hsum hιo h).typeABoxDifferential
        (Mm.lTensor hE) φ ⟨(y, x), hyu.1⟩ else 0
  · refine Finset.sum_congr rfl fun u _ => ?_
    rw [← lTensorRow_apply (q := (y, u)), P.lTensorRow_typeABoxDifferential_apply Mm N hdB hM hME h
      h', hrow]
    exact P.typeABoxDifferential_extendRow Mm N hdB hP hιA hιo hME h h' φ y u x
  · split_ifs with hy
    · rw [Finset.sum_eq_single (N.idem x).2 (fun u _ hu => dite_eq_right fun hyu => hu hyu.2)
        (by simp), dite_eq_left ⟨hy, rfl⟩]
    · exact sum_eq_zero fun u _ => dite_eq_right fun hyu => hy hyu.1

end Associativity

end TypeDAStructure

end TauCeti
