/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.TypeA.BoxTypeDA
import TauCeti.Algebra.BigOperators.Fin
import TauCeti.Algebra.Order.BigOperators.Fin
import TauCeti.Data.Fin.Basic
import TauCeti.LinearAlgebra.Multilinear.Family

/-!
# Associativity of the box tensor product with a type `DA` bimodule

Gluing three bordered pieces along two surfaces can be done in either order, and the bordered
invariants reflect this as the associativity `(M ⊠ P) ⊠ N = M ⊠ (P ⊠ N)` of box tensor products,
for a type `A` module `M` over `B`, a type `DA` bimodule `P = ^B P_A` and a type `D` structure `N`
over `A`. For a differential module `M` this is
`TauCeti.TypeDAStructure.typeABoxDifferential_boxModule`. This file proves it for an `A∞` module
`M` whose operations vanish from some arity on, so that `M ⊠ P` is the type `A` module
`TauCeti.TypeDAStructure.typeABoxModule`, with higher operations, over a ring of characteristic two.
As for differential modules, one of `N` and `P` is bounded, which makes `P ⊠ N`
(`TauCeti.TypeDAStructure.boxTypeD`) and the box tensor differential of `M ⊠ P` with `N` finite
sums.

Both sides are sums over the paths `x₀ → x₁ → ⋯ → xₙ` of generators of `N`. On the left the
operation `m_{n+1}` of `M ⊠ P` cuts the coefficients `δ x₀ x₁, …, δ xₙ₋₁ xₙ` of `N` along such a
path into `k` consecutive, possibly empty, blocks at `0 = c₀ ≤ c₁ ≤ ⋯ ≤ c_k = n`, feeds each block
to the operations `δ¹` of `P`, and the resulting coefficient matrices to `m_{k+1}` of the matrix
module of `M`. On the right the coefficient of `P ⊠ N` from `y ⊗ x` to `y' ⊗ x'` sums the operations
of `P` on the iterates `δ^j` of `N` from `x` to `x'`, which are sums over the paths of length `j`,
and the box tensor differential of `M` with `P ⊠ N` feeds `k` of these coefficients to `m_{k+1}`.
The matrix module of the generators `Y × X` of `P ⊠ N` is the matrix module over `X` of the matrix
module over `Y` (`TauCeti.UngradedAInfinityRightModule.matrixAct_prod_apply`), so both sides are
sums of `m_{k+1}` over the paths `w₀ → ⋯ → w_k` and the tuples `(j₀, …, j_{k-1})` of block lengths.
Two reindexings identify them.

* A path of length `n = j₀ + ⋯ + j_{k-1}` cut at the partial sums of the `jₜ` is the concatenation
  of `k` paths of lengths `jₜ`, from `wₜ` to `wₜ₊₁`. This is proved by induction on `k`, splitting
  off the last block.
* The nondecreasing cuts `0 = c₀ ≤ ⋯ ≤ c_k = n` are exactly the partial sums of the tuples of block
  lengths with total `n`; a cut with a decreasing step meets an entry of the block matrix below the
  diagonal and contributes nothing.

Under either boundedness hypothesis the iterates contribute only for block lengths below some `J`,
so only paths of length less than `K * J` contribute, where `M` has no operations of arity `K` or
more.

Nothing in this argument uses the structure equation of `N`: it is an identity of twisted
differentials of matrix modules, valid for any matrix `Γ` over `A` in place of the coefficient
matrix of `N` once the evaluations `TauCeti.TypeDAStructure.pathCoeff` of the operations of `P`
along the paths of `Γ` vanish from some length on
(`TauCeti.TypeDAStructure.twistedDifferential_matrix_typeABoxModule_apply`). The block matrix of a
type `DA` bimodule, which fails the structure equation, is such a matrix; this is how the
associativity of box tensor products of type `DA` bimodules reduces to this file.

## Main definitions

* `TauCeti.TypeDAStructure.pathCoeff`: the evaluations of the operations of `P` along the paths of
  a matrix over `A`.

## Main results

* `TauCeti.TypeDAStructure.boxCoeff_eq_sum_pathCoeff`: the coefficient matrix of `P ⊠ N` as a sum
  of these evaluations.
* `TauCeti.TypeDAStructure.twistedDifferential_matrix_typeABoxModule_apply`: associativity for the
  matrix module of `M ⊠ P` twisted by any matrix over `A`.
* `TauCeti.TypeDAStructure.typeABoxDifferential_typeABoxModule_apply`: associativity on row
  vectors, for the coefficient matrix of `P ⊠ N`.
* `TauCeti.TypeDAStructure.typeABoxDifferential_typeABoxModule`: associativity,
  `(M ⊠ P) ⊠ N = M ⊠ (P ⊠ N)`, through the type `D` structure `P ⊠ N`.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bimodules in bordered Heegaard Floer homology*,
  Geom. Topol. **19** (2015), 525–724, [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), §2.3
  (box tensor products of type `A` modules with type `DA` bimodules and of type `DA` bimodules with
  type `D` structures, their boundedness hypotheses, and the associativity of box tensor
  products).
-/

public section

open Finset

namespace TauCeti

namespace TypeDAStructure

variable {R A B : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {S : Type*} {ιB : S → B} {Y : Type*} [Fintype Y]
  (P : TypeDAStructure dA dB ιB Y) {T : Type*} {ιA : T → A} {X : Type*}

variable (Γ : Matrix X X A)

/-- The entries of `Γ` along the block of length `len` of a path `x` starting at `s`. -/
private noncomputable def pathBlock {n : ℕ} (x : Fin (n + 1) → X) (s len : ℕ) (h : s + len ≤ n) :
    Fin len → A :=
  fun l => Γ (x ⟨s + l, by have := l.isLt; omega⟩) (x ⟨s + l + 1, by have := l.isLt; omega⟩)

omit [Ring A] in
/-- Blocks of two paths agreeing on the block are equal. -/
private theorem pathBlock_congr {n n' : ℕ} {x : Fin (n + 1) → X} {x' : Fin (n' + 1) → X}
    {s s' len : ℕ}
    (hs : s = s') (h : s + len ≤ n) (h' : s' + len ≤ n')
    (hx : ∀ i (hi : i ≤ s + len), x ⟨i, by omega⟩ = x' ⟨i, by omega⟩) :
    pathBlock Γ x s len h = pathBlock Γ x' s' len h' := by
  subst hs
  funext l
  simp only [pathBlock]
  rw [hx _ (by have := l.isLt; omega), hx _ (by have := l.isLt; omega)]

/-- The entry of the block matrix of the entries of `Γ` along a path between two cut points is the
coefficient matrix of `P` on the block of the path between them. -/
private theorem blockMatrix_eq_pathBlock {n : ℕ} (x : Fin (n + 1) → X) {c c' : Fin (n + 1)}
    {s len : ℕ}
    (hc : (c : ℕ) = s) (hc' : (c' : ℕ) = s + len) (h : s + len ≤ n) :
    P.blockMatrix (fun l => Γ (x l.castSucc) (x l.succ)) c c' =
      P.coeff len (pathBlock Γ x s len h) := by
  rw [P.blockMatrix_apply_of_le _ (by omega)]
  refine multilinearFamily_congr P.coeff (by omega) fun l => ?_
  simp only [pathBlock]
  congr 2 <;> ext <;> simp [hc]

variable [Fintype X] [DecidableEq X]

/-- The **evaluations of the operations of `P` along the paths of a matrix** `Γ` over `A`: the
entry from `x` to `x'` of `pathCoeff Γ len` is the sum, over the paths
`x = r₀ → r₁ → ⋯ → r_len = x'`, of the coefficient matrix `δ_len(Γ r₀ r₁, …, Γ r_{len-1} r_len)`
of `P`. For the coefficient matrix of a type `D` structure `N` it is `δ¹_{len+1}` evaluated on the
iterate `δ^len` of `N` (`TauCeti.TypeDAStructure.pathCoeff_coeff_apply`), and the coefficient
matrix of `P ⊠ N` is the sum of these over `len`. -/
noncomputable def pathCoeff (len : ℕ) : Matrix X X (Matrix Y Y B) :=
  Matrix.of fun x x' => ∑ r : Fin (len + 1) → X with r 0 = x ∧ r (Fin.last len) = x',
    P.coeff len fun t => Γ (r t.castSucc) (r t.succ)

theorem pathCoeff_apply (len : ℕ) (x x' : X) :
    P.pathCoeff Γ len x x' = ∑ r : Fin (len + 1) → X with r 0 = x ∧ r (Fin.last len) = x',
      P.coeff len fun t => Γ (r t.castSucc) (r t.succ) :=
  (rfl)

/-- The evaluations of the operations of `P` along the paths of the coefficient matrix of a type
`D` structure `N` are those of `δ¹_{len+1}` on the iterates `δ^len` of `N`. -/
theorem pathCoeff_coeff_apply (N : TypeDStructure dA ιA X) (len : ℕ) (x x' : X) :
    P.pathCoeff N.coeff len x x' =
      PiTensorProduct.lift (P.coeff len) (N.iteratedCoeff len x x') := by
  rw [pathCoeff_apply, TypeDStructure.lift_iteratedCoeff]

/-- The evaluations of the operations of `P` along the paths of length `len` vanish when the
operation `δ¹_{len+1}` of `P` does. -/
theorem pathCoeff_eq_zero {len : ℕ} (h : P.coeff len = 0) : P.pathCoeff Γ len = 0 := by
  ext x x' : 2
  simp [pathCoeff_apply, h]

/-- The coefficient matrix of `P ⊠ N` is the sum over `len < J` of the evaluations of the operations
of `P` along the paths of length `len` of the coefficient matrix of `N`, when these vanish from
length `J` on. -/
theorem boxCoeff_eq_sum_pathCoeff (N : TypeDStructure dA ιA X) {J : ℕ}
    (hJ : ∀ len, J ≤ len → P.pathCoeff N.coeff len = 0) (p q : Y × X) :
    P.boxCoeff N p q = ∑ len ∈ range J, P.pathCoeff N.coeff len p.2 q.2 p.1 q.1 := by
  rw [P.boxCoeff_eq_sum N (K := J) fun len hlen x x' => by
    rw [← pathCoeff_coeff_apply, hJ len hlen, Matrix.zero_apply]]
  simp only [pathCoeff_coeff_apply]

/-- Splitting a path at `L`: the sum over paths of length `L + a` is the sum over pairs of a
path `x'` of length `L` and a path `r` of length `a` with `r 0 = x' L`. -/
private theorem sum_pathBlock_snoc_left {W : Type*} [AddCommGroup W] [Module R W] {k : ℕ}
    (j : Fin (k + 1) → ℕ)
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin (k + 1) => Matrix Y Y B) W) (a z : X)
    (hn : Fin.partialSum j (Fin.last (k + 1)) =
      Fin.partialSum (Fin.init j) (Fin.last k) + j (Fin.last k)) :
    ∑ x : Fin (Fin.partialSum (Fin.init j) (Fin.last k) + (j (Fin.last k) + 1)) → X,
      (if x 0 = a ∧
          x (Fin.last (Fin.partialSum (Fin.init j) (Fin.last k) + j (Fin.last k))) = z then
        f (fun t => P.coeff (j t) (pathBlock
          (n := Fin.partialSum (Fin.init j) (Fin.last k) + j (Fin.last k)) Γ x
          (Fin.partialSum j t.castSucc) (j t)
          (hn ▸ Fin.partialSum_castSucc_add_le (fun _ => Nat.zero_le _) t))) else 0) =
    ∑ x' : Fin (Fin.partialSum (Fin.init j) (Fin.last k) + 1) → X,
      ∑ r : Fin (j (Fin.last k) + 1) → X,
        if x' 0 = a ∧ x' (Fin.last _) = r 0 ∧ r (Fin.last _) = z then
          f (Fin.snoc (fun t => P.coeff (Fin.init j t) (pathBlock Γ x'
            (Fin.partialSum (Fin.init j) t.castSucc) (Fin.init j t)
            (Fin.partialSum_castSucc_add_le (fun _ => Nat.zero_le _) t)))
            (P.coeff (j (Fin.last k)) fun l => Γ (r l.castSucc) (r l.succ))) else 0 := by
  have hL : Fin.partialSum j (Fin.last k).castSucc = Fin.partialSum (Fin.init j) (Fin.last k) :=
    (Fin.partialSum_init (Fin.last k)).symm
  have key (p q s : Prop) [Decidable p] [Decidable q] [Decidable s] (v : W) :
      (if p ∧ q ∧ s then v else 0) = if q then (if p ∧ s then v else 0) else 0 := by
    split_ifs <;> tauto
  simp only [key]
  rw [Fin.sum_sum_ite_apply_last_eq_apply_zero rfl]
  refine Finset.sum_congr rfl fun w _ => ?_
  refine if_congr Iff.rfl (congrArg f (funext fun t => ?_)) rfl
  refine Fin.lastCases ?_ (fun t => ?_) t
  · rw [Fin.snoc_last]
    refine congrArg _ (funext fun l => ?_)
    exact congrArg₂ Γ (congrArg w (Fin.ext (by simp [hL])))
      (congrArg w (Fin.ext (by simp [hL, add_assoc])))
  · rw [Fin.snoc_castSucc]
    exact congrArg _ (pathBlock_congr Γ (Fin.partialSum_init t.castSucc).symm _ _ fun i hi => rfl)

/-- Splitting a path of the indices of `Γ` at its last step, the evaluations of `f` on the
matrices `pathCoeff` along it become evaluations of `f` with its last input fixed. -/
private theorem sum_pathCoeff_snoc {W : Type*} [AddCommGroup W] [Module R W] {k : ℕ}
    (j : Fin (k + 1) → ℕ)
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin (k + 1) => Matrix Y Y B) W) (a z : X) :
    ∑ w : Fin (k + 1 + 1) → X, (if w 0 = a ∧ w (Fin.last (k + 1)) = z then
      f (fun t => P.pathCoeff Γ (j t) (w t.castSucc) (w t.succ)) else 0) =
    ∑ m : X, ∑ w : Fin (k + 1) → X, if w 0 = a ∧ w (Fin.last k) = m then
      (LinearMap.applyₗ (P.pathCoeff Γ (j (Fin.last k)) m z)).compMultilinearMap f.curryRight
        (fun t => P.pathCoeff Γ (Fin.init j t) (w t.castSucc) (w t.succ)) else 0 := by
  conv_lhs => rw [← (Fin.snocEquiv fun _ => X).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Fintype.sum_eq_single z fun b hb => ?_, Fintype.sum_eq_single (w (Fin.last k)) fun m hm => ?_]
  · have hw0 : Fin.snoc (α := fun _ => X) w z 0 = w 0 := Fin.snoc_castSucc (i := 0) ..
    simp only [Fin.snocEquiv_apply, Fin.snoc_last, hw0, and_true,
      LinearMap.compMultilinearMap_apply,
      LinearMap.applyₗ_apply_apply, MultilinearMap.curryRight_apply]
    refine if_congr Iff.rfl (congrArg f (funext fun t => ?_)) rfl
    refine Fin.lastCases ?_ (fun t => ?_) t
    · simp
    · simp only [Fin.succ_castSucc, Fin.snoc_castSucc]
      rfl
  · rw [ite_eq_right fun h => hm h.2.symm]
  · simp only [Fin.snocEquiv_apply, Fin.snoc_last]
    rw [ite_eq_right fun h => hb h.2]

/-- The last block: evaluating on the matrix `pathCoeff` from the endpoint of a path sums over the
paths `r` continuing it. -/
private theorem sum_pathCoeff_last {W : Type*} [AddCommGroup W] [Module R W] {k n : ℕ}
    (j : Fin (k + 1) → ℕ)
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin (k + 1) => Matrix Y Y B) W) (a z : X)
    (G : (Fin (n + 1) → X) → Fin k → Matrix Y Y B) :
    ∑ m : X, ∑ x : Fin (n + 1) → X, (if x 0 = a ∧ x (Fin.last n) = m then
      (LinearMap.applyₗ (P.pathCoeff Γ (j (Fin.last k)) m z)).compMultilinearMap f.curryRight
        (G x) else 0) =
    ∑ x : Fin (n + 1) → X, ∑ r : Fin (j (Fin.last k) + 1) → X,
      if x 0 = a ∧ x (Fin.last n) = r 0 ∧ r (Fin.last _) = z then
        f (Fin.snoc (G x) (P.coeff (j (Fin.last k)) fun l => Γ (r l.castSucc) (r l.succ)))
      else 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_eq_single (x (Fin.last n)) fun m hm => ?_]
  swap
  · exact ite_eq_right fun h => hm h.2.symm
  rw [LinearMap.compMultilinearMap_apply, LinearMap.applyₗ_apply_apply, pathCoeff_apply, map_sum]
  simp only [and_true, MultilinearMap.curryRight_apply]
  split_ifs with ha
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [ha, true_and, eq_comm (a := r 0)]
  · exact (Finset.sum_eq_zero fun r _ => ite_eq_right fun h => absurd h.1 ha).symm

/-- **Cutting paths into blocks.** For lengths `j₀, …, j_{k-1}` with total `n`, summing a
multilinear map `f` over the paths of length `n`, evaluated on the coefficient matrices of `P` on
the `k` consecutive blocks of the entries of `Γ` along the path, is summing `f` over the paths
`w₀ → ⋯ → w_k` of the matrices `pathCoeff Γ (j t)`: a path of length `n` is the concatenation of its
blocks. -/
private theorem sum_pathBlock {W : Type*} [AddCommGroup W] [Module R W] (k : ℕ) (j : Fin k → ℕ)
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin k => Matrix Y Y B) W) (a z : X) (n : ℕ)
    (hn : Fin.partialSum j (Fin.last k) = n) :
    ∑ x : Fin (n + 1) → X, (if x 0 = a ∧ x (Fin.last n) = z then
      f (fun t => P.coeff (j t) (pathBlock Γ x (Fin.partialSum j t.castSucc) (j t)
        (hn ▸ Fin.partialSum_castSucc_add_le (fun _ => Nat.zero_le _) t))) else 0) =
    ∑ w : Fin (k + 1) → X, if w 0 = a ∧ w (Fin.last k) = z then
      f (fun t => P.pathCoeff Γ (j t) (w t.castSucc) (w t.succ)) else 0 := by
  induction k generalizing n z with
  | zero =>
    obtain rfl : n = 0 := by rw [← hn]; rfl
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 2
    funext t
    exact t.elim0
  | succ k ih =>
    have hps : Fin.partialSum j (Fin.last (k + 1)) =
        Fin.partialSum (Fin.init j) (Fin.last k) + j (Fin.last k) := by
      rw [← Fin.succ_last, Fin.partialSum_succ, Fin.partialSum_init]
    obtain rfl := hn.symm.trans hps
    refine (sum_pathBlock_snoc_left P Γ j f a z hps).trans ?_
    rw [sum_pathCoeff_snoc P Γ j f a z,
      Finset.sum_congr rfl fun m _ => (ih (Fin.init j) _ m _ rfl).symm, sum_pathCoeff_last]

/-- Under either boundedness hypothesis the evaluations of the operations of `P` along the paths
of the coefficient matrix of a type `D` structure `N` vanish from some length on. -/
private theorem exists_pathCoeff_coeff_eq_zero (N : TypeDStructure dA ιA X)
    (h : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0) :
    ∃ J, ∀ len, J ≤ len → P.pathCoeff N.coeff len = 0 := by
  rcases h with hN | ⟨K, hK⟩
  · obtain ⟨J, hJ⟩ := N.isBounded_iff.mp hN
    exact ⟨J, fun len hlen => Matrix.ext fun x x' => by
      simp [pathCoeff_coeff_apply, hJ len hlen]⟩
  · exact ⟨K, fun len hlen => P.pathCoeff_eq_zero N.coeff (hK len hlen)⟩

/-- A path cut into `k < K` blocks of lengths less than `J` has length less than `K * J`. -/
private theorem partialSum_last_lt_mul {k K J : ℕ} (hk : k < K) (hJ : 1 ≤ J) {j : Fin k → ℕ}
    (hj : j ∈ Fintype.piFinset fun _ : Fin k => range J) :
    Fin.partialSum j (Fin.last k) < K * J := by
  have := Finset.sum_le_card_nsmul univ j (J - 1)
    fun t _ => Nat.le_sub_one_of_lt (Finset.mem_range.mp (Fintype.mem_piFinset.mp hj t))
  rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
  rw [Fin.partialSum_last]
  exact this.trans_lt
    ((Nat.mul_le_mul_left k (Nat.sub_le J 1)).trans_lt (Nat.mul_lt_mul_of_pos_right hk hJ))

variable (N : TypeDStructure dA ιA X)

section Assoc

variable [DecidableEq Y] {M : Type*} [AddCommGroup M] [Module R M]
  (Mm : UngradedAInfinityRightModule dB M)

/-- A cut point sequence from partial sums. -/
private def cutOfPartialSum {k n : ℕ} (j : Fin k → ℕ) (hn : Fin.partialSum j (Fin.last k) = n)
    (t : Fin (k + 1)) : Fin (n + 1) :=
  ⟨Fin.partialSum j t,
    Nat.lt_succ_of_le (hn ▸ Fin.monotone_partialSum (fun _ => Nat.zero_le _) (Fin.le_last t))⟩

/-- The summand `T` of the operations of `M ⊠ P` along the entries of `Γ` on paths, at a cut. -/
private noncomputable def cutTerm {k n : ℕ} (φ : X → Y → M) (z : X) (y' : Y)
    (c : Fin (k + 1) → Fin (n + 1)) : M :=
  ∑ x : Fin (n + 1) → X with x (Fin.last n) = z,
    (Mm.matrix Y).act k (fun t => P.blockMatrix (fun l => Γ (x l.castSucc) (x l.succ))
      (c t.castSucc) (c t.succ)) (φ (x 0)) y'

/-- A cut of the inputs with a decreasing step contributes nothing. -/
private theorem cutTerm_eq_zero {k n : ℕ} (φ : X → Y → M) (z : X) (y' : Y)
    {c : Fin (k + 1) → Fin (n + 1)} (hc : ¬ Monotone c) : P.cutTerm Γ Mm φ z y' c = 0 := by
  obtain ⟨t, ht⟩ : ∃ t : Fin k, c t.succ < c t.castSucc := by
    by_contra! h
    exact hc (Fin.monotone_iff_le_succ.mpr h)
  refine Finset.sum_eq_zero fun x _ => ?_
  rw [((Mm.matrix Y).act k).map_coord_zero t (P.blockMatrix_apply_of_lt _ ht),
    LinearMap.zero_apply, Pi.zero_apply]

/-- The contribution of the cut at the partial sums of `j` is the operation of the matrix module
of the matrix module of `M` along the matrices `pathCoeff Γ (j t)`. -/
private theorem cutTerm_cutOfPartialSum {k n : ℕ} (j : Fin k → ℕ)
    (hn : Fin.partialSum j (Fin.last k) = n) (φ : X → Y → M) (z : X) (y' : Y) :
    P.cutTerm Γ Mm φ z y' (cutOfPartialSum j hn) =
      (Mm.matrix Y).matrixAct X k (fun t => P.pathCoeff Γ (j t)) φ z y' := by
  rw [UngradedAInfinityRightModule.matrixAct_apply, Finset.sum_apply, cutTerm,
    Finset.sum_filter]
  -- Sort the paths by their starting points.
  rw [← Finset.sum_fiberwise (s := univ) (g := fun x : Fin (n + 1) → X => x 0),
    ← Finset.sum_fiberwise (s := univ) (g := fun w : Fin (k + 1) → X => w 0)]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hFC := P.sum_pathBlock Γ k j
    ((LinearMap.proj y' ∘ₗ LinearMap.applyₗ (φ a)).compMultilinearMap ((Mm.matrix Y).act k))
    a z n hn
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.applyₗ_apply_apply, LinearMap.coe_proj, Function.eval] at hFC
  simp only [Finset.sum_filter, apply_ite (fun m : Y → M => m y'), Pi.zero_apply, ← ite_and]
  refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_) (hFC.trans (Finset.sum_congr rfl
    fun w _ => ?_))
  · split_ifs with h
    · have hblock : (fun t => P.blockMatrix (fun l => Γ (x l.castSucc) (x l.succ))
          (cutOfPartialSum j hn t.castSucc) (cutOfPartialSum j hn t.succ)) =
          fun t => P.coeff (j t) (pathBlock Γ x (Fin.partialSum j t.castSucc) (j t)
            (hn ▸ Fin.partialSum_castSucc_add_le (fun _ => Nat.zero_le _) t)) :=
        funext fun t => P.blockMatrix_eq_pathBlock Γ x rfl (Fin.partialSum_succ j t) _
      rw [h.1, hblock]
    · rfl
  · split_ifs with h
    · rw [h.1]
    · rfl

/-- **Cuts are compositions.** The nondecreasing cuts `0 = c₀ ≤ ⋯ ≤ c_k = n` are the partial sums
of the tuples of block lengths `j` with total `n`, and the contribution of a cut vanishes unless it
is nondecreasing with blocks shorter than the bound `J` of the iterates. -/
private theorem sum_cutTerm (k n J : ℕ) (hJ : ∀ len, J ≤ len → P.pathCoeff Γ len = 0)
    (φ : X → Y → M) (z : X) (y' : Y) :
    ∑ c : Fin (k + 1) → Fin (n + 1) with c 0 = 0 ∧ c (Fin.last k) = Fin.last n,
      P.cutTerm Γ Mm φ z y' c =
    ∑ j ∈ Fintype.piFinset (fun _ : Fin k => range J) with Fin.partialSum j (Fin.last k) = n,
      (Mm.matrix Y).matrixAct X k (fun t => P.pathCoeff Γ (j t)) φ z y' := by
  symm
  refine Finset.sum_bij_ne_zero (fun j hj _ => cutOfPartialSum j (Finset.mem_filter.mp hj).2)
    (fun j hj _ => ?_) (fun j₁ _ _ j₂ _ _ h => funext fun t => ?_) (fun c hc hT => ?_)
    (fun j hj _ => (P.cutTerm_cutOfPartialSum Γ Mm j _ φ z y').symm)
  · simp only [Finset.mem_filter, Finset.mem_univ, Fin.ext_iff, cutOfPartialSum,
      Fin.partialSum_zero, Fin.val_zero, Fin.val_last, (Finset.mem_filter.mp hj).2, and_self]
  · have := congrArg (fun c : Fin (k + 1) → Fin (n + 1) => (c t.succ : ℕ) - c t.castSucc) h
    simpa [cutOfPartialSum, Fin.partialSum_succ] using this
  · obtain ⟨hc0, hcl⟩ := (Finset.mem_filter.mp hc).2
    have hmono : Monotone c := by
      by_contra hm
      exact hT (P.cutTerm_eq_zero Γ Mm φ z y' hm)
    set j : Fin k → ℕ := fun t => (c t.succ : ℕ) - c t.castSucc with hj
    have hps (t : Fin (k + 1)) : Fin.partialSum j t = c t := by
      induction t using Fin.induction with
      | zero => simp [hc0]
      | succ t ih =>
        have := Fin.le_def.mp (hmono (Fin.castSucc_le_succ t))
        rw [Fin.partialSum_succ, ih]
        simp only [hj]
        omega
    have hjn : Fin.partialSum j (Fin.last k) = n := by rw [hps, hcl, Fin.val_last]
    have hcj : cutOfPartialSum j hjn = c := funext fun t => Fin.ext (hps t)
    have hH : (Mm.matrix Y).matrixAct X k (fun t => P.pathCoeff Γ (j t)) φ z y' ≠ 0 := by
      rwa [← P.cutTerm_cutOfPartialSum Γ Mm j hjn, hcj]
    refine ⟨j, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun t => Finset.mem_range.mpr ?_,
      hjn⟩, hH, hcj⟩
    by_contra hJt
    exact hH (by rw [((Mm.matrix Y).matrixAct X k).map_coord_zero t (hJ _ (not_lt.mp hJt)),
      LinearMap.zero_apply, Pi.zero_apply, Pi.zero_apply])

variable [CharP R 2]

/-- The operations of `M ⊠ P` along the entries of `Γ`, on paths of length `n`, sum the
operations of the matrix module of the matrix module of `M` along the matrices `pathCoeff Γ`, over
the tuples of block lengths with total `n`. -/
private theorem typeABoxModule_matrixAct_apply (hM : ∃ K, ∀ k, K ≤ k → Mm.act k = 0) {K J : ℕ}
    (hK : ∀ k, K ≤ k → Mm.act k = 0) (hJ : ∀ len, J ≤ len → P.pathCoeff Γ len = 0) (n : ℕ)
    (φ : X → Y → M) (z : X) (y' : Y) :
    (P.typeABoxModule Mm hM).matrixAct X n (fun _ => Γ) φ z y' =
      ∑ k ∈ range K, ∑ j ∈ Fintype.piFinset (fun _ : Fin k => range J)
        with Fin.partialSum j (Fin.last k) = n,
        (Mm.matrix Y).matrixAct X k (fun t => P.pathCoeff Γ (j t)) φ z y' := by
  simp_rw [← P.sum_cutTerm Γ Mm _ n J hJ φ z y', cutTerm]
  rw [UngradedAInfinityRightModule.matrixAct_apply, Finset.sum_apply]
  simp only [typeABoxModule_act, P.typeABoxAct_apply Mm hK, apply_ite (fun m : Y → M => m y'),
    Finset.sum_apply, Pi.zero_apply]
  simp only [← Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact Finset.sum_comm

/-- **Associativity of the box tensor product, for any twisting matrix.** For an `A∞` right module
`M` over `B` whose operations vanish from some arity on, a type `DA` bimodule `P = ^B P_A` and a
matrix `Γ` over `A` along whose paths the operations of `P` vanish from length `J` on, the
differential of the matrix module of `M ⊠ P` twisted by `Γ` is the differential of the matrix module
of `M` over `Y × X` twisted by the matrix whose entry from `(y, x)` to `(y', x')` is the sum over
`len < J` of the entry from `y` to `y'` of `pathCoeff Γ len x x'`. No structure equation is
asked of `Γ`. -/
theorem twistedDifferential_matrix_typeABoxModule_apply (hM : ∃ K, ∀ k, K ≤ k → Mm.act k = 0)
    {J : ℕ} (hJ : ∀ len, J ≤ len → P.pathCoeff Γ len = 0) (φ : X → Y → M) (z : X) (y' : Y) :
    ((P.typeABoxModule Mm hM).matrix X).twistedDifferential Γ φ z y' =
      (Mm.matrix (Y × X)).twistedDifferential
        (Matrix.of fun p q => ∑ len ∈ range J, P.pathCoeff Γ len p.2 q.2 p.1 q.1)
        (fun p => φ p.2 p.1) (y', z) := by
  obtain ⟨K, hK⟩ := hM
  -- Bounding the block lengths by `J + 1 ≥ 1` changes nothing, as `pathCoeff Γ J` vanishes.
  have hJ1 : ∀ len, J + 1 ≤ len → P.pathCoeff Γ len = 0 := fun len hlen => hJ len (by omega)
  have hsum : (Matrix.of fun (p q : Y × X) => ∑ len ∈ range J, P.pathCoeff Γ len p.2 q.2 p.1 q.1) =
      Matrix.of fun (p q : Y × X) => ∑ len ∈ range (J + 1), P.pathCoeff Γ len p.2 q.2 p.1 q.1 := by
    ext p q
    simp [Finset.sum_range_succ, hJ J le_rfl]
  rw [hsum]
  -- Paths of `Γ` cut into fewer than `K` blocks of lengths at most `J` have length less than
  -- `K * (J + 1)`, so the operations of `M ⊠ P` along `Γ` vanish from there on.
  have hvanish (n : ℕ) (hn : K * (J + 1) ≤ n) :
      (P.typeABoxModule Mm ⟨K, hK⟩).matrixAct X n (fun _ => Γ) = 0 := by
    refine LinearMap.ext fun φ => funext fun z => funext fun y' => ?_
    rw [P.typeABoxModule_matrixAct_apply Γ Mm _ hK hJ1]
    refine Finset.sum_eq_zero fun k hk => Finset.sum_eq_zero fun j hj => ?_
    obtain ⟨hjJ, hjn⟩ := Finset.mem_filter.mp hj
    exact absurd (hjn ▸ partialSum_last_lt_mul (Finset.mem_range.mp hk) (by omega) hjJ)
      (not_lt.mpr hn)
  have hKY (k : ℕ) (hk : K ≤ k) (Δ : Matrix (Y × X) (Y × X) B) :
      ((Mm.matrix (Y × X)).act k fun _ => Δ) = 0 := by
    rw [UngradedAInfinityRightModule.matrix_act,
      Mm.matrixAct_eq_zero_of_act_eq_zero _ (hK k hk)]
    rfl
  rw [UngradedAInfinityRightModule.twistedDifferential_eq_sum _ (K := K * (J + 1)) fun n hn => by
      rw [UngradedAInfinityRightModule.matrix_act, hvanish n hn],
    UngradedAInfinityRightModule.twistedDifferential_eq_sum _ fun k hk => hKY k hk _]
  have hC : (Matrix.of fun x x' => (Matrix.of fun (p q : Y × X) =>
      ∑ len ∈ range (J + 1), P.pathCoeff Γ len p.2 q.2 p.1 q.1).submatrix (·, x) (·, x')) =
      ∑ len ∈ range (J + 1), P.pathCoeff Γ len := by
    ext x x' y y'
    simp [Matrix.sum_apply]
  simp only [LinearMap.sum_apply, Finset.sum_apply, UngradedAInfinityRightModule.matrix_act,
    P.typeABoxModule_matrixAct_apply Γ Mm _ hK hJ1,
    UngradedAInfinityRightModule.matrixAct_prod_apply,
    hC, MultilinearMap.map_sum_finset]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  exact Finset.sum_fiberwise_of_maps_to (fun j hj => Finset.mem_range.mpr
    (partialSum_last_lt_mul (Finset.mem_range.mp hk) (by omega) hj)) _

/-- **Associativity of the box tensor product, on row vectors.** For an `A∞` right module `M`
over `B` whose operations vanish from some arity on, a type `DA` bimodule `P = ^B P_A` and a type
`D` structure `N` over `A`, one of `N` and `P` bounded, the box tensor differential of the type `A`
module `M ⊠ P` with `N` is the differential of the matrix module of `M` over the generators
`y ⊗ x` twisted by the coefficient matrix of `P ⊠ N`: on a row vector `φ`, standing for
`∑ m ⊗ y ⊗ x` with coefficients `φ x y`, both sides agree at every generator `y' ⊗ z`. -/
theorem typeABoxDifferential_typeABoxModule_apply (hM : ∃ K, ∀ k, K ≤ k → Mm.act k = 0)
    (h : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0) (φ : X → Y → M) (z : X) (y' : Y) :
    N.typeABoxDifferential (P.typeABoxModule Mm hM) φ z y' =
      (Mm.matrix (Y × X)).twistedDifferential (P.boxCoeff N) (fun p => φ p.2 p.1) (y', z) := by
  obtain ⟨J, hJ⟩ := P.exists_pathCoeff_coeff_eq_zero N h
  have hC : (Matrix.of fun (p q : Y × X) =>
      ∑ len ∈ range J, P.pathCoeff N.coeff len p.2 q.2 p.1 q.1) = P.boxCoeff N := by
    ext p q
    rw [Matrix.of_apply, P.boxCoeff_eq_sum_pathCoeff N hJ]
  rw [TypeDStructure.typeABoxDifferential_def,
    P.twistedDifferential_matrix_typeABoxModule_apply N.coeff Mm hM hJ, hC]

/-- **Associativity of the box tensor product**, `(M ⊠ P) ⊠ N = M ⊠ (P ⊠ N)`, for an `A∞` module
`M` whose operations vanish from some arity on: the box tensor differential of the type `A` module
`M ⊠ P` with `N` is the box tensor differential of `M` with the type `D` structure `P ⊠ N`, under
the identification of the row vectors `X → Y → M` with the row vectors `Y × X → M`. -/
theorem typeABoxDifferential_typeABoxModule (hdB : IsUngradedDGAlgebra dB)
    (hM : ∃ K, ∀ k, K ≤ k → Mm.act k = 0) (h : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0)
    (φ : X → Y → M) (z : X) (y' : Y) :
    N.typeABoxDifferential (P.typeABoxModule Mm hM) φ z y' =
      (P.boxTypeD N hdB h).typeABoxDifferential Mm (fun p => φ p.2 p.1) (y', z) := by
  rw [P.typeABoxDifferential_typeABoxModule_apply N Mm hM h,
    TypeDStructure.typeABoxDifferential_def, boxTypeD_coeff]

end Assoc

end TypeDAStructure

end TauCeti
