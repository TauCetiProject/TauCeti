/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.TypeA.Morphism
public import TauCeti.LowDimTopology.Bordered.TypeDA.Basic
import TauCeti.Algebra.BigOperators.Finprod

/-!
# The box tensor product of a type `DA` bimodule with morphisms of type `D` structures

For a type `DA` bimodule `P = ^B P_A` with generators `Y` and type `D` structures `N` and `N'`
over `A` with generators `X` and `X'`, the box tensor products `P ⊠ N` and `P ⊠ N'` are type `D`
structures over `B` (`TauCeti.TypeDAStructure.boxTypeD`). This file makes `P ⊠ –` act on
morphisms. A morphism `F` from `N` to `N'`, a matrix of coefficients, induces the morphism `P ⊠ F`
from `P ⊠ N` to `P ⊠ N'` (`TauCeti.TypeDAStructure.boxMorphism`): its coefficient from `(y, x)` to
`(y', x')` is the sum, over the paths `x = x₀ → ⋯ → xᵢ` in `X` and `x'₀ → ⋯ → x'ⱼ = x'` in `X'`,
of the coefficient from `y` to `y'` of

`δ¹_{i+j+2}(y, δ x₀ x₁, …, δ xᵢ₋₁ xᵢ, F xᵢ x'₀, δ' x'₀ x'₁, …, δ' x'ⱼ₋₁ x'ⱼ)`,

where `δ` and `δ'` are the coefficient matrices of `N` and `N'`. In the definition the paths run in
`X ⊕ X'`, along the block-diagonal matrix `fromBlocks δ 0 0 δ'` with the block
`fromBlocks 0 F 0 0` inserted at one step `l`; such a path contributes only when it stays in `X` up
to step `l` and in `X'` after it.

The results below assume that `N` is bounded or the operations of `P` vanish from some arity on, and
likewise for `N'`. These are the conditions under which `P ⊠ N` and `P ⊠ N'` are defined, and no
other boundedness is needed. If the operations of `P` do not vanish from some arity on, then both
`N` and `N'` are bounded. A path in `X ⊕ X'` crosses from `X` to `X'` at most once, so a long one
contains a long path in `X` or in `X'`, and the sum is finite
(`TauCeti.TypeDAStructure.exists_forall_ge_boxMorphism_eq_sum`). In general it is a `finsum`, `0` by
convention when infinitely many of its terms are nonzero.

* **Associativity.** The map induced by `F` on the box tensor products of the type `A` module
  `M ⊠ P` (`TauCeti.TypeDAStructure.boxModule`) with `N` and `N'`
  (`TauCeti.TypeDStructure.typeABoxMap`) is the action of `P ⊠ F` on the box tensor products of `M`
  with `P ⊠ N` and `P ⊠ N'`: `(M ⊠ P) ⊠ F = M ⊠ (P ⊠ F)`
  (`TauCeti.TypeDAStructure.typeABoxMap_boxModule_apply`). This is the counterpart for morphisms of
  the associativity `(M ⊠ P) ⊠ N = M ⊠ (P ⊠ N)` of
  `TauCeti.TypeDAStructure.typeABoxDifferential_boxModule_apply`.
* **The differential.** The differential of morphisms commutes with `P ⊠ –`: `∂(P ⊠ F) = P ⊠ ∂F`
  (`TauCeti.TypeDAStructure.morphismDifferential_boxMorphism`). For the type `A` module `B ⊠ P` the
  induced maps satisfy `∂' ∘ T_F + T_F ∘ ∂ = T_{∂F}`
  (`TauCeti.TypeDStructure.typeABoxDifferential_typeABoxMap_of_act_eq_zero`,
  `TauCeti.TypeDStructure.typeABoxDifferential_typeABoxMap_of_isBounded`), and by associativity, for
  the map and for the differential, this identity evaluated at the generator `1 ⊗ (y, x)` is the row
  of `∂(P ⊠ F) = P ⊠ ∂F` at `(y, x)`.
* **Homomorphisms and homotopies.** Since `P ⊠ –` is additive
  (`TauCeti.TypeDAStructure.boxMorphism_add`) and sends `0` to `0`, a homomorphism of type `D`
  structures (`∂F = 0`) induces a homomorphism, and homotopic homomorphisms (`∂H = F + G`) induce
  homotopic homomorphisms, with homotopy `P ⊠ H`.

The composite `(P ⊠ F) * (P ⊠ G)` agrees with `P ⊠ (F * G)` only up to homotopy, which is the
subject of `TauCeti.LowDimTopology.Bordered.TypeDA.Composition`. The functor `P ⊠ –` sends the
identity morphism to the identity only for strictly unital bimodules, over the idempotents; see
`TauCeti.LowDimTopology.Bordered.TypeDA.Invariance`.

## Main definitions

* `TauCeti.TypeDAStructure.boxMorphism`: the morphism `P ⊠ F` from `P ⊠ N` to `P ⊠ N'`.

## Main results

* `TauCeti.TypeDAStructure.boxMorphism_mem_morphisms`: `P ⊠ F` is compatible with the idempotents
  of `P ⊠ N` and `P ⊠ N'`.
* `TauCeti.TypeDAStructure.exists_forall_ge_boxMorphism_eq_sum`: `P ⊠ F` as a finite sum over
  paths.
* `TauCeti.TypeDAStructure.boxMorphism_add`: `P ⊠ (F + G) = P ⊠ F + P ⊠ G`.
* `TauCeti.TypeDAStructure.typeABoxMap_boxModule_apply`: `(M ⊠ P) ⊠ F = M ⊠ (P ⊠ F)`.
* `TauCeti.TypeDAStructure.morphismDifferential_boxMorphism`: `∂(P ⊠ F) = P ⊠ ∂F`.
* `TauCeti.TypeDAStructure.morphismDifferential_boxMorphism_eq_zero` and
  `TauCeti.TypeDAStructure.morphismDifferential_boxMorphism_eq_add`: `P ⊠ –` sends homomorphisms to
  homomorphisms and homotopies to homotopies.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bordered Heegaard Floer homology*, Mem. Amer.
  Math. Soc. **254** (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687),
  Chapter 2 (morphisms of type `D` structures and the functoriality of box tensor products).
* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bimodules in bordered Heegaard Floer homology*,
  Geom. Topol. **19** (2015), [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), Section 2
  (type `DA` bimodules, their box tensor products and the induced maps on morphisms).
-/

public section

open Finset MulOpposite

namespace TauCeti

namespace TypeDAStructure

variable {R A B : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {S : Type*} {ιB : S → B} {Y : Type*} [Fintype Y]
  {T : Type*} {ιA : T → A} {X X' : Type*} [Fintype X] [DecidableEq X] [Fintype X']
  [DecidableEq X'] (P : TypeDAStructure dA dB ιB Y) (N : TypeDStructure dA ιA X)
  (N' : TypeDStructure dA ιA X')

/-- The **morphism `P ⊠ F`** from `P ⊠ N` to `P ⊠ N'` induced by a matrix `F` from `N` to `N'`:
the coefficient from `(y, x)` to `(y', x')` is the sum, over the lengths `n`, the steps `l < n` and
the paths `r` in `X ⊕ X'` from `x` to `x'`, of the coefficient from `y` to `y'` of `δ¹_{n+1}`
evaluated on the entries of `fromBlocks δ 0 0 δ'` along `r`, with the entry of `fromBlocks 0 F 0 0`
at step `l`. The sum over `n` is finite when the operations of `P` vanish from some arity on or
`N` and `N'` are bounded (`TauCeti.TypeDAStructure.exists_forall_ge_boxMorphism_eq_sum`); this
`finsum` is `0` by convention when infinitely many of its terms are nonzero. -/
noncomputable def boxMorphism (F : Matrix X X' A) : Matrix (Y × X) (Y × X') B :=
  fun p q => ∑ᶠ n, ∑ l : Fin n, ∑ r : Fin (n + 1) → X ⊕ X',
    if r 0 = Sum.inl p.2 ∧ r (Fin.last n) = Sum.inr q.2 then
      P.coeff n (fun t => Function.update (fun _ => Matrix.fromBlocks N.coeff 0 0 N'.coeff) l
        (Matrix.fromBlocks 0 F 0 0) t (r t.castSucc) (r t.succ)) p.1 q.1
    else 0

/-- Unfolding `P ⊠ F` as a sum over lengths, steps and paths. -/
theorem boxMorphism_apply (F : Matrix X X' A) (p : Y × X) (q : Y × X') :
    P.boxMorphism N N' F p q = ∑ᶠ n, ∑ l : Fin n, ∑ r : Fin (n + 1) → X ⊕ X',
      if r 0 = Sum.inl p.2 ∧ r (Fin.last n) = Sum.inr q.2 then
        P.coeff n (fun t => Function.update (fun _ => Matrix.fromBlocks N.coeff 0 0 N'.coeff) l
          (Matrix.fromBlocks 0 F 0 0) t (r t.castSucc) (r t.succ)) p.1 q.1
      else 0 :=
  (rfl)

/-- When the sums over paths of length at least `K` between any two generators vanish, the
coefficients of `P ⊠ F` are the sums over the lengths `n < K`. -/
theorem boxMorphism_eq_sum (F : Matrix X X' A) {K : ℕ}
    (hK : ∀ n, K ≤ n → ∀ (l : Fin n) (x : X) (x' : X'), (∑ r : Fin (n + 1) → X ⊕ X',
      if r 0 = Sum.inl x ∧ r (Fin.last n) = Sum.inr x' then
        P.coeff n (fun t => Function.update (fun _ => Matrix.fromBlocks N.coeff 0 0 N'.coeff) l
          (Matrix.fromBlocks 0 F 0 0) t (r t.castSucc) (r t.succ))
      else 0) = 0)
    (p : Y × X) (q : Y × X') :
    P.boxMorphism N N' F p q = ∑ n ∈ range K, ∑ l : Fin n, ∑ r : Fin (n + 1) → X ⊕ X',
      if r 0 = Sum.inl p.2 ∧ r (Fin.last n) = Sum.inr q.2 then
        P.coeff n (fun t => Function.update (fun _ => Matrix.fromBlocks N.coeff 0 0 N'.coeff) l
          (Matrix.fromBlocks 0 F 0 0) t (r t.castSucc) (r t.succ)) p.1 q.1
      else 0 := by
  refine finsum_eq_sum_of_support_subset _ fun n hn => ?_
  rw [Function.mem_support] at hn
  simp only [coe_range, Set.mem_Iio]
  by_contra hlt
  refine hn (sum_eq_zero fun l _ => ?_)
  have h := congrFun (congrFun (hK n (not_lt.mp hlt) l p.2 q.2) p.1) q.1
  rw [Matrix.sum_apply, Matrix.zero_apply] at h
  refine Eq.trans (sum_congr rfl fun r _ => ?_) h
  split_ifs <;> simp only [Matrix.zero_apply]

/-- `P ⊠ 0 = 0`: every term has an entry of the zero matrix. -/
@[simp]
theorem boxMorphism_zero : P.boxMorphism N N' 0 = 0 := by
  ext p q
  rw [boxMorphism_apply, Matrix.zero_apply]
  refine finsum_eq_zero_of_forall_eq_zero fun n => sum_eq_zero fun l _ => sum_eq_zero fun r _ => ?_
  rw [MultilinearMap.map_coord_zero _ l (by simp), Matrix.zero_apply, ite_self]

/-- **The terms of `P ⊠ F` vanish from some length on**, uniformly in `F`, when `N` is bounded or
the operations of `P` vanish from some arity on, and likewise for `N'`. If both `N` and `N'` are
bounded, a long path contains a long path in `N` or in `N'`, and the sums over these vanish;
otherwise the operations of `P` vanish from some arity on. -/
private theorem exists_forall_sum_coeff_update_eq_zero
    (hN : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0)
    (hN' : N'.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0) :
    ∃ K, ∀ (F : Matrix X X' A) (n : ℕ), K ≤ n → ∀ (l : Fin n) (x : X) (x' : X'),
      (∑ r : Fin (n + 1) → X ⊕ X', if r 0 = Sum.inl x ∧ r (Fin.last n) = Sum.inr x' then
        P.coeff n (fun t => Function.update (fun _ => Matrix.fromBlocks N.coeff 0 0 N'.coeff) l
          (Matrix.fromBlocks 0 F 0 0) t (r t.castSucc) (r t.succ))
      else 0) = 0 := by
  rcases and_or_right.mpr ⟨hN, hN'⟩ with ⟨hN, hN'⟩ | ⟨K, hK⟩
  · obtain ⟨K, hK⟩ := hN.exists_fromBlocks_map_ι_pow_eq_zero hN'
    refine ⟨2 * K, fun F n hn l x x' => ?_⟩
    -- The sum is a path sum of the maps `r ↦ r • δ¹_{n+1}`, evaluated at `1` on the generator `x`.
    have h := congrFun (LinearMap.congr_fun
      (ungradedMatrixAct_update_eq_zero_of_map_ι_pow_eq_zero (hK 0) hn
        ((LinearMap.ringLmapEquivSelf R R (Matrix Y Y B)).symm.toLinearMap.compMultilinearMap
          (P.coeff n)) l (Matrix.fromBlocks 0 F 0 0)) (Pi.single (Sum.inl x) 1)) (Sum.inr x')
    rw [ungradedMatrixAct_single_apply] at h
    simpa using h
  · exact ⟨K, fun F n hn l x x' => sum_eq_zero fun r _ => by rw [hK n hn, zero_apply, ite_self]⟩

/-- **`P ⊠ F` as a finite sum.** If `N` is bounded or the operations of `P` vanish from some arity
on, and likewise for `N'`, there is a `K₀` such that for every matrix `F` and every `K ≥ K₀` the
coefficients of `P ⊠ F` are the sums over the lengths `n < K`. -/
theorem exists_forall_ge_boxMorphism_eq_sum
    (hN : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0)
    (hN' : N'.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0) :
    ∃ K₀, ∀ K, K₀ ≤ K → ∀ (F : Matrix X X' A) (p : Y × X) (q : Y × X'),
      P.boxMorphism N N' F p q = ∑ n ∈ range K, ∑ l : Fin n, ∑ r : Fin (n + 1) → X ⊕ X',
        if r 0 = Sum.inl p.2 ∧ r (Fin.last n) = Sum.inr q.2 then
          P.coeff n (fun t => Function.update (fun _ => Matrix.fromBlocks N.coeff 0 0 N'.coeff) l
            (Matrix.fromBlocks 0 F 0 0) t (r t.castSucc) (r t.succ)) p.1 q.1
        else 0 :=
  let ⟨K₀, hK₀⟩ := P.exists_forall_sum_coeff_update_eq_zero N N' hN hN'
  ⟨K₀, fun _ hK F p q => P.boxMorphism_eq_sum N N' F (fun n hn => hK₀ F n (hK.trans hn)) p q⟩

/-- **Additivity of `P ⊠ F`** in the matrix `F`, when `N` is bounded or the operations of `P` vanish
from some arity on, and likewise for `N'`. -/
theorem boxMorphism_add (hN : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0)
    (hN' : N'.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0)
    (F G : Matrix X X' A) :
    P.boxMorphism N N' (F + G) = P.boxMorphism N N' F + P.boxMorphism N N' G := by
  obtain ⟨K, hK⟩ := P.exists_forall_ge_boxMorphism_eq_sum N N' hN hN'
  -- The entries along a path are those of `δ` and `δ'`, with one entry of `F + G` at step `l`.
  have hupd (E : Matrix (X ⊕ X') (X ⊕ X') A) (n : ℕ) (l : Fin n) (r : Fin (n + 1) → X ⊕ X') :
      (fun t => Function.update (fun _ => Matrix.fromBlocks N.coeff 0 0 N'.coeff) l E t
        (r t.castSucc) (r t.succ)) =
      Function.update (fun t => Matrix.fromBlocks N.coeff 0 0 N'.coeff (r t.castSucc) (r t.succ))
        l (E (r l.castSucc) (r l.succ)) :=
    funext (Function.apply_update (fun t (E' : Matrix (X ⊕ X') (X ⊕ X') A) =>
      E' (r t.castSucc) (r t.succ)) _ l E)
  have hE : Matrix.fromBlocks (0 : Matrix X X A) (F + G) (0 : Matrix X' X A) (0 : Matrix X' X' A) =
      Matrix.fromBlocks 0 F 0 0 + Matrix.fromBlocks 0 G 0 0 := by
    simp [Matrix.fromBlocks_add]
  ext p q
  simp only [Matrix.add_apply, hK K le_rfl, hE, hupd, MultilinearMap.map_update_add, ite_add_zero,
    Finset.sum_add_distrib]

/-- The coefficients of `P ⊠ F` from `(y, x)` lie in the summand of the idempotent of `y` on the
left. -/
theorem idem_mul_boxMorphism (F : Matrix X X' A) (p : Y × X) (q : Y × X') :
    ιB (P.idem p.1) * P.boxMorphism N N' F p q = P.boxMorphism N N' F p q :=
  mul_finsum_of_forall fun n => by
    simp only [Finset.mul_sum, mul_ite, mul_zero, P.idem_mul_coeff]

/-- The coefficients of `P ⊠ F` to `(y', x')` lie in the summand of the idempotent of `y'` on the
right. -/
theorem boxMorphism_mul_idem (F : Matrix X X' A) (p : Y × X) (q : Y × X') :
    P.boxMorphism N N' F p q * ιB (P.idem q.1) = P.boxMorphism N N' F p q :=
  finsum_mul_of_forall fun n => by
    simp only [Finset.sum_mul, ite_mul, zero_mul, P.coeff_mul_idem]

/-- **`P ⊠ F` is a morphism** from `P ⊠ N` to `P ⊠ N'`: its coefficients are compatible with the
idempotents of the generators of `P`. -/
theorem boxMorphism_mem_morphisms [CharP R 2] (hdB : IsUngradedDGAlgebra dB)
    (hN : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0)
    (hN' : N'.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0) (F : Matrix X X' A) :
    P.boxMorphism N N' F ∈
      TypeDStructure.morphisms (P.boxTypeD N hdB hN) (P.boxTypeD N' hdB hN') :=
  TypeDStructure.mem_morphisms_iff.mpr fun p q => by
    simp only [boxTypeD_idem]
    exact ⟨P.idem_mul_boxMorphism N N' F p q, P.boxMorphism_mul_idem N N' F p q⟩

section Associativity

variable {M : Type*} [AddCommGroup M] [Module R M] [Module Bᵐᵒᵖ M] [SMulCommClass R Bᵐᵒᵖ M]
  [IsScalarTower R Bᵐᵒᵖ M] [CharP R 2] {dM : M →ₗ[R] M}

/-- **Associativity of the box tensor product with a morphism.** Let `N` be bounded or the
operations of `P` vanish from some arity on, and likewise for `N'`. The map induced by a matrix `F`
from `N` to `N'` on the box tensor products of the type `A` module `M ⊠ P` is the action of `P ⊠ F`
on the box tensor products of `M` with `P ⊠ N` and `P ⊠ N'`: `(M ⊠ P) ⊠ F = M ⊠ (P ⊠ F)`, under the
identification of the row vectors `X → Y → M` with the row vectors `Y × X → M`. -/
theorem typeABoxMap_boxModule_apply (hM : IsUngradedDGRightModule dB dM)
    (hN : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0)
    (hN' : N'.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0)
    (F : Matrix X X' A) (φ : X → Y → M) (z : X') (y' : Y) :
    TypeDStructure.typeABoxMap N N' (P.boxModule hM) F φ z y' =
      continuationMap R M (P.boxMorphism N N' F) (fun p => φ p.2 p.1) (y', z) := by
  -- Both sides are sums over paths, the terms of the induced map are the operations `δ¹_{n+1}` of
  -- `P` acting on `φ`, and only the paths starting in `X` contribute.
  -- A common bound on the lengths of the paths that contribute to either side.
  obtain ⟨K₁, hK₁⟩ := P.exists_forall_ge_boxMorphism_eq_sum N N' hN hN'
  obtain ⟨K₂, hK₂⟩ : ∃ K, ∀ n, K ≤ n → ((P.boxModule hM).matrixAct (X ⊕ X') n fun _ =>
      Matrix.fromBlocks N.coeff F 0 N'.coeff) = 0 := by
    rcases and_or_right.mpr ⟨hN, hN'⟩ with ⟨hN, hN'⟩ | hP
    · exact (hN.exists_matrixAct_fromBlocks_eq_zero hN' _).imp fun _ hK => hK F
    · exact (P.exists_forall_ge_boxModule_act_eq_zero hM hP).imp fun _ hK n hn => by
        rw [UngradedAInfinityRightModule.matrixAct_eq_zero_of_act_eq_zero _ _ (hK n hn), zero_apply]
  set K := K₁ + K₂
  -- Each term of the induced map is an operation `δ¹_{n+1}` of `P`, with `n ≥ 1` since `F` occurs.
  have hterm (n : ℕ) (l : Fin n) (r : Fin (n + 1) → X ⊕ X') :
      (if r (Fin.last n) = Sum.inr z then
          (P.boxModule hM).act n (fun t => Function.update
            (fun _ => Matrix.fromBlocks N.coeff 0 0 N'.coeff) l
            (Matrix.fromBlocks 0 F 0 0) t (r t.castSucc) (r t.succ)) (Sum.elim φ 0 (r 0))
        else 0) y' =
        ∑ p : Y × X, if r 0 = Sum.inl p.2 ∧ r (Fin.last n) = Sum.inr z then
          op (P.coeff n (fun t => Function.update
            (fun _ => Matrix.fromBlocks N.coeff 0 0 N'.coeff) l
            (Matrix.fromBlocks 0 F 0 0) t (r t.castSucc) (r t.succ)) p.1 y') • φ p.2 p.1
        else 0 := by
    have hc (G : Matrix Y Y B) (ψ : Y → M) :
        continuationMap R M G ψ y' = ∑ y, op (G y y') • ψ y :=
      continuationMap_apply (R := R) (M := M) G ψ y'
    split_ifs with hz
    · rw [boxModule_act_apply, ite_eq_right l.pos.ne', zero_add]
      simp only [hc]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun y _ => ?_
      rcases r 0 with x₀ | x₀
      · simp [hz]
      · simp
    · simp [hz]
  rw [TypeDStructure.typeABoxMap_apply_eq_sum N N' _ F (K := K) (fun n hn => hK₂ n (by omega)),
    Finset.sum_apply]
  simp only [Finset.sum_apply, hterm]
  rw [continuationMap_apply (R := R) (M := M) (P.boxMorphism N N' F)]
  simp only [hK₁ K (Nat.le_add_right _ _), Finset.op_sum, Finset.sum_smul, apply_ite op, op_zero,
    ite_smul, zero_smul]
  -- Reorder `∑ p, ∑ n, ∑ l, ∑ r` into `∑ n, ∑ l, ∑ r, ∑ p`.
  rw [Finset.sum_comm (s := univ) (t := range K)]
  exact Finset.sum_congr rfl fun n _ =>
    (Finset.sum_congr rfl fun l _ => Finset.sum_comm).trans Finset.sum_comm

end Associativity

/-! ### The differential of `P ⊠ F` -/

section Differential

variable [CharP R 2]

/-- **The map induced by a matrix on a generator of `B ⊠ P`.** Let `N` be bounded or the operations
of `P` vanish from some arity on, and likewise for `N'`. For the type `A` module `B ⊠ P` of the
differential algebra `B` over itself, the map induced by a matrix `F` from `N` to `N'` sends the
generator `1 ⊗ p` of `B ⊠ (P ⊠ N)`, the row vector supported at `p` with value `1`, to the row of
`P ⊠ F` at `p`. -/
theorem typeABoxMap_boxModule_single [DecidableEq Y] (hdB : IsUngradedDGAlgebra dB)
    (hN : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0)
    (hN' : N'.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0)
    (F : Matrix X X' A) (p : Y × X) :
    TypeDStructure.typeABoxMap N N' (P.boxModule hdB.isUngradedDGRightModule) F
        (fun x y => Pi.single (M := fun _ : Y × X => B) p 1 (y, x)) =
      fun z y' => P.boxMorphism N N' F p (y', z) := by
  funext z y'
  rw [P.typeABoxMap_boxModule_apply N N' _ hN hN']
  simp only [Prod.mk.eta]
  rw [continuationMap_single_apply (R := R) (M := B) (P.boxMorphism N N' F), op_smul_eq_mul,
    one_mul]

/-- **`P ⊠ –` commutes with the differential of morphisms.** Over a ring of characteristic two, let
`N` be bounded or the operations of `P` vanish from some arity on, and likewise for `N'`, so that
`P ⊠ N` and `P ⊠ N'` are defined. Then for every matrix `F` from `N` to `N'` the differential of the
morphism `P ⊠ F` from `P ⊠ N` to `P ⊠ N'` is `P ⊠ ∂F`. -/
theorem morphismDifferential_boxMorphism (hdB : IsUngradedDGAlgebra dB)
    (hN : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0)
    (hN' : N'.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0)
    (F : Matrix X X' A) :
    TypeDStructure.morphismDifferential (P.boxTypeD N hdB hN) (P.boxTypeD N' hdB hN')
        (P.boxMorphism N N' F) =
      P.boxMorphism N N' (TypeDStructure.morphismDifferential N N' F) := by
  classical
  -- This is the identity `∂' ∘ T_F + T_F ∘ ∂ = T_{∂F}` for the type `A` module `B ⊠ P`, read on
  -- the generators `1 ⊗ p` through associativity.
  have hB := hdB.isUngradedDGRightModule
  have htypeA (φ : X → Y → B) :
      N'.typeABoxDifferential (P.boxModule hB)
          (TypeDStructure.typeABoxMap N N' (P.boxModule hB) F φ) +
        TypeDStructure.typeABoxMap N N' (P.boxModule hB) F
          (N.typeABoxDifferential (P.boxModule hB) φ) =
      TypeDStructure.typeABoxMap N N' (P.boxModule hB)
        (TypeDStructure.morphismDifferential N N' F) φ := by
    rcases and_or_right.mpr ⟨hN, hN'⟩ with ⟨hN, hN'⟩ | hP
    · exact TypeDStructure.typeABoxDifferential_typeABoxMap_of_isBounded _ hN hN' F φ
    · obtain ⟨K, hK⟩ := P.exists_forall_ge_boxModule_act_eq_zero hB hP
      exact TypeDStructure.typeABoxDifferential_typeABoxMap_of_act_eq_zero N N' _ hK F φ
  ext p q
  -- The generator `1 ⊗ p` of `B ⊠ (P ⊠ N)`, as a row vector of `B ⊠ P` over `N`.
  set e : X → Y → B := fun x y => Pi.single (M := fun _ : Y × X => B) p 1 (y, x)
  -- The map induced by `G` sends it to the row of `P ⊠ G` at `p`.
  have hmap (G : Matrix X X' A) :
      TypeDStructure.typeABoxMap N N' (P.boxModule hB) G e =
        fun z y' => P.boxMorphism N N' G p (y', z) :=
    P.typeABoxMap_boxModule_single N N' hdB hN hN' G p
  -- The box tensor differential sends it to the row of `P ⊠ N` at `p`.
  have hrow : N.typeABoxDifferential (P.boxModule hB) e = fun x y => P.boxCoeff N p (y, x) :=
    P.typeABoxDifferential_boxModule_single N hdB hN p
  have h₀ := congrFun (congrFun (htypeA e) q.2) q.1
  rw [hmap, hrow, hmap, Pi.add_apply, Pi.add_apply,
    P.typeABoxDifferential_boxModule_apply N' hB hN',
    P.typeABoxMap_boxModule_apply N N' hB hN hN',
    continuationMap_apply (R := R) (M := B) (P.boxCoeff N'),
    continuationMap_apply (R := R) (M := B) (P.boxMorphism N N' F)] at h₀
  simp only [Prod.mk.eta, op_smul_eq_mul] at h₀
  rw [TypeDStructure.morphismDifferential_apply, boxTypeD_coeff, boxTypeD_coeff, ← h₀]
  simp only [Matrix.add_apply, Matrix.map_apply, Matrix.mul_apply]

/-- **A homomorphism tensored with a bimodule is a homomorphism.** Let `N` be bounded or the
operations of `P` vanish from some arity on, and likewise for `N'`. If `∂F = 0`, then
`∂(P ⊠ F) = 0`. -/
theorem morphismDifferential_boxMorphism_eq_zero (hdB : IsUngradedDGAlgebra dB)
    (hN : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0)
    (hN' : N'.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0)
    {F : Matrix X X' A} (hF : TypeDStructure.morphismDifferential N N' F = 0) :
    TypeDStructure.morphismDifferential (P.boxTypeD N hdB hN) (P.boxTypeD N' hdB hN')
      (P.boxMorphism N N' F) = 0 := by
  rw [morphismDifferential_boxMorphism, hF, boxMorphism_zero]

/-- **Homotopic homomorphisms tensored with a bimodule are homotopic.** Let `N` be bounded or the
operations of `P` vanish from some arity on, and likewise for `N'`. If `∂H = F + G`, then
`∂(P ⊠ H) = P ⊠ F + P ⊠ G`. -/
theorem morphismDifferential_boxMorphism_eq_add (hdB : IsUngradedDGAlgebra dB)
    (hN : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0)
    (hN' : N'.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0)
    {F G H : Matrix X X' A} (hH : TypeDStructure.morphismDifferential N N' H = F + G) :
    TypeDStructure.morphismDifferential (P.boxTypeD N hdB hN) (P.boxTypeD N' hdB hN')
      (P.boxMorphism N N' H) = P.boxMorphism N N' F + P.boxMorphism N N' G := by
  rw [morphismDifferential_boxMorphism, hH, P.boxMorphism_add N N' hN hN']

end Differential

end TypeDAStructure

end TauCeti
