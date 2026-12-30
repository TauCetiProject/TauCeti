/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.TypeA.BoxTypeDA
import TauCeti.Algebra.BigOperators.Fin
import TauCeti.Algebra.Order.BigOperators.Fin
import TauCeti.Data.Fin.Crossing
import TauCeti.Data.Fin.PartialProd
import TauCeti.LinearAlgebra.Multilinear.Family
import TauCeti.LinearAlgebra.TensorAlgebra.MatrixPower

/-!
# Associativity of the box tensor product with a type `DA` bimodule

Gluing three bordered pieces along two surfaces can be done in either order, and the bordered
invariants reflect this as the associativity `(M ⊠ P) ⊠ N = M ⊠ (P ⊠ N)` of box tensor products,
for a type `A` module `M` over `B`, a type `DA` bimodule `P = ^B P_A` and a type `D` structure `N`
over `A`. For a differential module `M` this is
`TauCeti.TypeDAStructure.typeABoxDifferential_boxModule`. This file proves it for an `A∞` module
`M`, so that `M ⊠ P` is the type `A` module `TauCeti.TypeDAStructure.typeABoxModule`, with higher
operations, over a ring of characteristic two. The hypotheses are that the three box tensor products
of two of the factors are finite sums:

* for `M ⊠ P`, that `P` is left bounded (`TauCeti.TypeDAStructure.IsLeftBounded`) or the operations
  of `M` vanish from some arity on;
* for `M ⊠ N`, that `N` is bounded or the operations of `M` vanish from some arity on;
* for `P ⊠ N` (`TauCeti.TypeDAStructure.boxTypeD`), that `N` is bounded or the operations of `P`
  vanish from some arity on.

So associativity holds for every `M` when `P` is left bounded and `N` is bounded, and, when the
operations of `M` vanish from some arity on, as soon as `N` is bounded or the operations of `P`
vanish from some arity on.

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

Block lengths only contribute below some `J`, so for each number `k` of blocks only the paths of
length at most `k * J` contribute, and the identification holds for each `k`, for any multilinear
map in place of `m_{k+1}` (`TauCeti.TypeDAStructure.ungradedMatrixAct_sum_pathCoeff`). Both sides
are then double sums over `k` and `n` of the same terms, and they are finite in two ways. If `M` has
no operations of arity `K` or more, only `k < K` and `n ≤ K * J` contribute. If instead `N` is
bounded, say `δ^L` of `N` vanishes, only the `n < L` contribute; a tuple of `k ≥ L * K` lengths with
total less than `L` has `K` consecutive ones equal to zero, where `P` acts by the iterate of length
`K` of `δ¹₁`, which vanishes for some `K` if `P` is left bounded. The same count shows that `P ⊠ N`
is bounded (`TauCeti.TypeDAStructure.IsLeftBounded.isNilpotent_map_ι_sum_pathCoeff`).

Nothing in this argument uses the structure equation of `N`: it is an identity of twisted
differentials of matrix modules, valid for any matrix `Γ` over `A` in place of the coefficient
matrix of `N`, with boundedness of `N` replaced by the vanishing of the path sums along `Γ` from
some length on, once the evaluations `TauCeti.TypeDAStructure.pathCoeff` of the operations of `P`
along the paths of `Γ` vanish from some length on
(`TauCeti.TypeDAStructure.twistedDifferential_matrix_typeABoxModule_apply`); the condition on path
sums is not needed when the operations of `M` vanish from some arity on. It holds when `Γ` is
nilpotent over the tensor algebra of `A`
(`TauCeti.ungradedMatrixAct_eq_zero_of_map_ι_pow_eq_zero`). The block matrix of a left bounded
type `DA` bimodule, which need not satisfy the structure equation, is such a matrix
(`TauCeti.TypeDAStructure.IsLeftBounded.exists_ungradedMatrixAct_prod_blockMatrix_eq_zero`); this is
how the associativity of box tensor products of type `DA` bimodules reduces to this file.

## Main definitions

* `TauCeti.TypeDAStructure.pathCoeff`: the evaluations of the operations of `P` along the paths of
  a matrix over `A`.

## Main results

* `TauCeti.TypeDAStructure.boxCoeff_eq_sum_pathCoeff`: the coefficient matrix of `P ⊠ N` as a sum
  of these evaluations.
* `TauCeti.TypeDAStructure.exists_forall_ge_pathCoeff_eq_zero`: these evaluations vanish from some
  length on, for a matrix nilpotent over the tensor algebra and for a `P` whose operations vanish
  from some arity on.
* `TauCeti.TypeDAStructure.ungradedMatrixAct_sum_pathCoeff`: path sums along these evaluations are
  path sums of sums over cuts.
* `TauCeti.TypeDAStructure.IsLeftBounded.isNilpotent_map_ι_sum_pathCoeff`: for a left bounded `P`
  and a matrix nilpotent over the tensor algebra, the truncated sums of these evaluations are
  nilpotent too.
* `TauCeti.TypeDAStructure.twistedDifferential_matrix_typeABoxModule_apply`: associativity for the
  matrix module of `M ⊠ P` twisted by a matrix over `A` along which the path sums vanish from some
  length on, or by any matrix over `A` when the operations of `M` vanish from some arity on, once
  the evaluations of the operations of `P` along its paths vanish from some length on.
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

/-- Summing the matrices `pathCoeff Γ len` entrywise into a matrix on `Y × X` and reading that as a
matrix on `X` with entries matrices on `Y` gives back their sum. -/
private theorem submatrix_sum_pathCoeff (J : ℕ) :
    (Matrix.of fun x x' => (Matrix.of fun (p q : Y × X) =>
      ∑ len ∈ range J, P.pathCoeff Γ len p.2 q.2 p.1 q.1).submatrix (·, x) (·, x')) =
      ∑ len ∈ range J, P.pathCoeff Γ len := by
  ext x x' y y'
  simp [Matrix.sum_apply]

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

/-- **Long paths of a nilpotent matrix contribute nothing.** If the power of `Γ` of exponent
`j₀ + ⋯ + j_{k-1}` over the tensor algebra vanishes, so do the evaluations of a multilinear map on
the matrices `pathCoeff Γ (j t)`, summed over the paths between two points: together with the
operations of `P` it is a multilinear map of the entries of `Γ`. -/
private theorem sum_pathCoeff_eq_zero_of_map_ι_pow_eq_zero {W : Type*} [AddCommGroup W] [Module R W]
    {k : ℕ} (j : Fin k → ℕ)
    (hj : Γ.map (TensorAlgebra.ι R) ^ Fin.partialSum j (Fin.last k) = 0)
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin k => Matrix Y Y B) W) (a z : X) :
    ∑ w : Fin (k + 1) → X, (if w 0 = a ∧ w (Fin.last k) = z then
      f (fun t => P.pathCoeff Γ (j t) (w t.castSucc) (w t.succ)) else 0) = 0 := by
  rw [← P.sum_pathBlock Γ k j f a z _ rfl]
  -- The entries of all the blocks, in order, are the entries along the path.
  let e : (Σ t, Fin (j t)) ≃ Fin (Fin.partialSum j (Fin.last k)) :=
    finSigmaFinEquiv.trans (finCongr (Fin.partialSum_last j).symm)
  have he (s : Σ t, Fin (j t)) : Fin.partialSum j s.1.castSucc + s.2 = (e s : ℕ) := by
    simp only [e, Equiv.trans_apply, finCongr_apply, Fin.val_cast, finSigmaFinEquiv_apply]
    exact congrArg (· + (s.2 : ℕ)) (Fin.partialSum_eq_sum_castLE j s.1.castSucc)
  rw [← Finset.sum_filter, ← Matrix.sum_path_multilinearMap_eq_zero_of_map_ι_pow_eq_zero hj
    ((f.compMultilinearMap fun t => P.coeff (j t)).domDomCongr e) a z]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [MultilinearMap.domDomCongr_apply, MultilinearMap.compMultilinearMap_apply]
  refine congrArg f (funext fun t => congrArg _ (funext fun l => ?_))
  exact congrArg₂ Γ (congrArg x (Fin.ext (he ⟨t, l⟩)))
    (congrArg x (Fin.ext (congrArg (· + 1) (he ⟨t, l⟩))))

/-- **Long paths of a nilpotent matrix contribute nothing to the path sums.** If the power of `Γ`
of exponent `j₀ + ⋯ + j_{k-1}` over the tensor algebra vanishes, so do the path sums over `X` of a
multilinear map on the matrices `pathCoeff Γ (j t)`. -/
private theorem ungradedMatrixAct_pathCoeff_eq_zero_of_map_ι_pow_eq_zero [DecidableEq Y]
    {M M' : Type*} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M'] {k : ℕ}
    (j : Fin k → ℕ)
    (hj : Γ.map (TensorAlgebra.ι R) ^ Fin.partialSum j (Fin.last k) = 0)
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin k => Matrix Y Y B) (M →ₗ[R] M')) :
    (ungradedMatrixAct X k f fun t => P.pathCoeff Γ (j t)) = 0 := by
  refine LinearMap.ext fun φ => funext fun z => ?_
  rw [ungradedMatrixAct_apply_eq_sum_apply]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [P.sum_pathCoeff_eq_zero_of_map_ι_pow_eq_zero Γ j hj, LinearMap.zero_apply]

/-- **Many blocks of a short path contain a run of empty ones.** If the iterate `δ^K` of the type
`D` structure underlying `P` vanishes, then so do the evaluations of the path sums over `Y` of a
multilinear map in `k ≥ (j₀ + ⋯ + j_{k-1} + 1) * K` variables on the matrices `pathCoeff Γ (j t)`:
some `K` consecutive `jₜ` are zero, and there `P` acts by `δ¹₁`. -/
private theorem sum_pathCoeff_eq_zero_of_mul_le [DecidableEq Y] {M M' : Type*} [AddCommGroup M]
    [Module R M] [AddCommGroup M'] [Module R M'] {K k : ℕ}
    (hK : ∀ y y', P.toTypeD.iteratedCoeff K y y' = 0) (j : Fin k → ℕ)
    (hk : (Fin.partialSum j (Fin.last k) + 1) * K ≤ k)
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin k => B) (M →ₗ[R] M')) (a z : X) :
    ∑ w : Fin (k + 1) → X, (if w 0 = a ∧ w (Fin.last k) = z then
      ungradedMatrixAct Y k f (fun t => P.pathCoeff Γ (j t) (w t.castSucc) (w t.succ)) else 0) =
      0 := by
  rw [← P.sum_pathBlock Γ k j (ungradedMatrixAct Y k f) a z _ rfl]
  refine Finset.sum_eq_zero fun x _ => ite_eq_right_iff.mpr fun _ => ?_
  obtain ⟨s, hs, hconst⟩ :=
    (Fin.monotone_partialSumFin j rfl).exists_forall_apply_add_eq (by rwa [Fintype.card_fin])
  refine ungradedMatrixAct_eq_zero_of_window hs (fun g => ?_) f
  refine P.toTypeD.ungradedMatrixAct_eq_zero_of_iteratedCoeff_eq_zero g hK fun l => Or.inl ?_
  have hj : j ⟨s + l, by omega⟩ = 0 := by
    have h₀ := congrArg Fin.val (hconst l l.isLt.le)
    have h₁ := congrArg Fin.val (hconst (l + 1) l.isLt)
    have h₂ := Fin.partialSum_succ j ⟨s + l, by omega⟩
    simp only [Fin.val_partialSumFin] at h₀ h₁
    have h₃ : Fin.partialSum j (Fin.succ ⟨s + l, by omega⟩) =
      Fin.partialSum j (Fin.castSucc ⟨s + l, by omega⟩) := h₁.trans h₀.symm
    omega
  rw [toTypeD_coeff]
  exact P.coeff_congr hj fun i => absurd i.isLt (by omega)

/-- **A left bounded bimodule along a nilpotent matrix.** If `P` is left bounded and `Γ` is
nilpotent over the tensor algebra, the path sums, over `X` and over the generators of `P`, of a
multilinear map in `k` variables on the matrices `pathCoeff Γ (j t)` vanish for all large `k`,
whatever the lengths `j` are. If the total length is large, the paths of `Γ` contribute nothing.
Otherwise most of the `jₜ` are zero, and a long run of them gives a long iterate of `δ¹₁` of `P`. -/
private theorem IsLeftBounded.exists_ungradedMatrixAct_pathCoeff_eq_zero [DecidableEq Y]
    {P : TypeDAStructure dA dB ιB Y} (hP : P.IsLeftBounded)
    (hΓ : IsNilpotent (Γ.map (TensorAlgebra.ι R))) :
    ∃ K, ∀ {M M' : Type*} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M'] {k : ℕ}
      (f : MultilinearMap (RingHom.id R) (fun _ : Fin k => B) (M →ₗ[R] M')), K ≤ k →
      ∀ j : Fin k → ℕ, (ungradedMatrixAct X k (ungradedMatrixAct Y k f) fun t =>
        P.pathCoeff Γ (j t)) = 0 := by
  obtain ⟨L, hL⟩ := hΓ
  obtain ⟨K, hK⟩ := P.toTypeD.isBounded_iff.mp (P.isLeftBounded_iff.mp hP)
  refine ⟨L * K, fun f hk j => ?_⟩
  rcases le_or_gt L (Fin.partialSum j (Fin.last _)) with hj | hj
  · exact P.ungradedMatrixAct_pathCoeff_eq_zero_of_map_ι_pow_eq_zero Γ j (pow_eq_zero_of_le hj hL) _
  refine LinearMap.ext fun φ => funext fun z => ?_
  rw [ungradedMatrixAct_apply_eq_sum_apply]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [P.sum_pathCoeff_eq_zero_of_mul_le Γ (hK K le_rfl) j ((Nat.mul_le_mul_right K hj).trans hk),
    LinearMap.zero_apply]

/-- **The truncation at `J` of `P ⊠ Γ` is nilpotent over the tensor algebra** when `P` is left
bounded and `Γ` is nilpotent over the tensor algebra, whatever `J` is. Here the truncation is the
matrix over `B` on `Y × X` whose entry from `(y, x)` to `(y', x')` is the sum over `len < J` of the
entry from `y` to `y'` of `pathCoeff Γ len x x'`. For the coefficient matrix of a type `D`
structure `N` whose `pathCoeff N.coeff` vanishes from length `J` on, it is the coefficient matrix
of `P ⊠ N` (`TauCeti.TypeDAStructure.boxCoeff_eq_sum_pathCoeff`), and nilpotence is boundedness
(`TauCeti.TypeDStructure.isBounded_iff_isNilpotent`). -/
theorem IsLeftBounded.isNilpotent_map_ι_sum_pathCoeff [DecidableEq Y]
    {P : TypeDAStructure dA dB ιB Y} (hP : P.IsLeftBounded)
    (hΓ : IsNilpotent (Γ.map (TensorAlgebra.ι R))) (J : ℕ) :
    IsNilpotent ((Matrix.of fun (p q : Y × X) =>
      ∑ len ∈ range J, P.pathCoeff Γ len p.2 q.2 p.1 q.1).map (TensorAlgebra.ι R)) := by
  obtain ⟨K, hK⟩ := hP.exists_ungradedMatrixAct_pathCoeff_eq_zero Γ hΓ
  refine ⟨K, map_ι_pow_eq_zero_of_ungradedMatrixAct_eq_zero fun f =>
    LinearMap.ext fun φ => funext fun ⟨y, z⟩ => ?_⟩
  rw [ungradedMatrixAct_prod_apply, P.submatrix_sum_pathCoeff, MultilinearMap.map_sum_finset,
    Finset.sum_eq_zero fun j _ => hK f le_rfl j]
  rfl

/-- The evaluations of the operations of `P` along the paths of `Γ` vanish from some length on when
`Γ` is nilpotent over the tensor algebra or the operations of `P` vanish from some arity on. The
first condition holds for the coefficient matrix of a bounded type `D` structure
(`TauCeti.TypeDStructure.isBounded_iff_isNilpotent`) and for the block matrix of a left bounded type
`DA` bimodule (`TauCeti.TypeDAStructure.IsLeftBounded.isNilpotent_map_ι_blockMatrix`). -/
theorem exists_forall_ge_pathCoeff_eq_zero
    (h : IsNilpotent (Γ.map (TensorAlgebra.ι R)) ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0) :
    ∃ J, ∀ len, J ≤ len → P.pathCoeff Γ len = 0 := by
  rcases h with ⟨J, hJ⟩ | ⟨K, hK⟩
  · refine ⟨J, fun len hlen => Matrix.ext fun x x' => ?_⟩
    rw [pathCoeff_apply, Matrix.sum_path_multilinearMap_eq_zero_of_map_ι_pow_eq_zero
      (pow_eq_zero_of_le hlen hJ), Matrix.zero_apply]
  · exact ⟨K, fun len hlen => P.pathCoeff_eq_zero Γ (hK len hlen)⟩

/-! ### Path sums of sums over cuts -/

section CutSum

variable {V V' : Type*} [AddCommGroup V] [Module R V] [AddCommGroup V'] [Module R V'] {k : ℕ}
  (g : MultilinearMap (RingHom.id R) (fun _ : Fin k => Matrix Y Y B) (V →ₗ[R] V'))

/-- The contribution of a cut `c` to the path sum of the sums of `g` over cuts, along the entries
of `Γ` on the paths of length `n` ending at `z`. -/
private noncomputable def cutTerm {n : ℕ} (φ : X → V) (z : X) (c : Fin (k + 1) → Fin (n + 1)) :
    V' :=
  ∑ x : Fin (n + 1) → X with x (Fin.last n) = z,
    g (fun t => P.blockMatrix (fun l => Γ (x l.castSucc) (x l.succ)) (c t.castSucc) (c t.succ))
      (φ (x 0))

/-- A cut of the inputs with a decreasing step contributes nothing. -/
private theorem cutTerm_eq_zero {n : ℕ} (φ : X → V) (z : X) {c : Fin (k + 1) → Fin (n + 1)}
    (hc : ¬ Monotone c) : P.cutTerm Γ g φ z c = 0 := by
  refine Finset.sum_eq_zero fun x _ => ?_
  rw [P.apply_blockMatrix_eq_zero_of_not_monotone _ g hc, LinearMap.zero_apply]

variable [DecidableEq Y]

/-- The contribution of the cut at the partial sums of `j` is the path sum of `g` along the
matrices `pathCoeff Γ (j t)`. -/
private theorem cutTerm_partialSumFin {n : ℕ} (j : Fin k → ℕ)
    (hn : Fin.partialSum j (Fin.last k) = n) (φ : X → V) (z : X) :
    P.cutTerm Γ g φ z (Fin.partialSumFin j hn) =
      ungradedMatrixAct X k g (fun t => P.pathCoeff Γ (j t)) φ z := by
  rw [ungradedMatrixAct_apply, cutTerm, Finset.sum_filter]
  -- Sort the paths by their starting points.
  rw [← Finset.sum_fiberwise (s := univ) (g := fun x : Fin (n + 1) → X => x 0),
    ← Finset.sum_fiberwise (s := univ) (g := fun w : Fin (k + 1) → X => w 0)]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hFC := P.sum_pathBlock Γ k j ((LinearMap.applyₗ (φ a)).compMultilinearMap g) a z n hn
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.applyₗ_apply_apply] at hFC
  simp only [Finset.sum_filter, ← ite_and]
  refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_) (hFC.trans (Finset.sum_congr rfl
    fun w _ => ?_))
  · split_ifs with h
    · have hblock : (fun t => P.blockMatrix (fun l => Γ (x l.castSucc) (x l.succ))
          (Fin.partialSumFin j hn t.castSucc) (Fin.partialSumFin j hn t.succ)) =
          fun t => P.coeff (j t) (pathBlock Γ x (Fin.partialSum j t.castSucc) (j t)
            (hn ▸ Fin.partialSum_castSucc_add_le (fun _ => Nat.zero_le _) t)) :=
        funext fun t => P.blockMatrix_eq_pathBlock Γ x (Fin.val_partialSumFin j hn _)
          ((Fin.val_partialSumFin j hn _).trans (Fin.partialSum_succ j t)) _
      rw [h.1, hblock]
    · rfl
  · split_ifs with h
    · rw [h.1]
    · rfl

/-- **Cuts are compositions.** The nondecreasing cuts `0 = c₀ ≤ ⋯ ≤ c_k = n` are the partial sums
of the tuples of block lengths `j` with total `n`, and the contribution of a cut vanishes unless it
is nondecreasing with blocks shorter than the bound `J` of the evaluations `pathCoeff Γ`. -/
private theorem sum_cutTerm {J : ℕ} (hJ : ∀ len, J ≤ len → P.pathCoeff Γ len = 0) (n : ℕ)
    (φ : X → V) (z : X) :
    ∑ c : Fin (k + 1) → Fin (n + 1) with c 0 = 0 ∧ c (Fin.last k) = Fin.last n,
      P.cutTerm Γ g φ z c =
    ∑ j ∈ Fintype.piFinset (fun _ : Fin k => range J) with Fin.partialSum j (Fin.last k) = n,
      ungradedMatrixAct X k g (fun t => P.pathCoeff Γ (j t)) φ z := by
  symm
  refine Finset.sum_bij_ne_zero (fun j hj _ => Fin.partialSumFin j (Finset.mem_filter.mp hj).2)
    (fun j hj _ => ?_) (fun j₁ _ _ j₂ _ _ h => funext fun t => ?_) (fun c hc hT => ?_)
    (fun j hj _ => (P.cutTerm_partialSumFin Γ g j _ φ z).symm)
  · simp only [Finset.mem_filter, Finset.mem_univ, Fin.ext_iff, Fin.val_partialSumFin,
      Fin.partialSum_zero, Fin.val_zero, Fin.val_last, (Finset.mem_filter.mp hj).2, and_self]
  · have := congrArg (fun c : Fin (k + 1) → Fin (n + 1) => (c t.succ : ℕ) - c t.castSucc) h
    simpa [Fin.partialSum_succ] using this
  · obtain ⟨hc0, hcl⟩ := (Finset.mem_filter.mp hc).2
    have hmono : Monotone c := by
      by_contra hm
      exact hT (P.cutTerm_eq_zero Γ g φ z hm)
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
    have hcj : Fin.partialSumFin j hjn = c := funext fun t =>
      Fin.ext ((Fin.val_partialSumFin j hjn t).trans (hps t))
    have hH : ungradedMatrixAct X k g (fun t => P.pathCoeff Γ (j t)) φ z ≠ 0 := by
      rwa [← P.cutTerm_partialSumFin Γ g j hjn, hcj]
    refine ⟨j, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun t => Finset.mem_range.mpr ?_,
      hjn⟩, hH, hcj⟩
    by_contra hJt
    exact hH (by rw [(ungradedMatrixAct X k g).map_coord_zero t (hJ _ (not_lt.mp hJt)),
      LinearMap.zero_apply, Pi.zero_apply])

/-- The path sum over `Γ` of the sums of `g` over the cuts of `n` inputs is the sum of the path
sums of `g` along the matrices `pathCoeff Γ (j t)`, over the tuples of block lengths `j` with
total `n`. -/
private theorem ungradedMatrixAct_cutSum {J : ℕ} (hJ : ∀ len, J ≤ len → P.pathCoeff Γ len = 0)
    (n : ℕ) :
    (ungradedMatrixAct X n (P.cutSum g n) fun _ => Γ) =
      ∑ j ∈ Fintype.piFinset (fun _ : Fin k => range J) with Fin.partialSum j (Fin.last k) = n,
        ungradedMatrixAct X k g (fun t => P.pathCoeff Γ (j t)) := by
  refine LinearMap.ext fun φ => funext fun z => ?_
  rw [ungradedMatrixAct_apply, LinearMap.sum_apply, Finset.sum_apply, ← P.sum_cutTerm Γ g hJ n φ z]
  simp only [cutTerm, cutSum_apply, ← Finset.sum_filter, LinearMap.sum_apply]
  exact Finset.sum_comm

omit [DecidableEq Y] in
/-- The path sums over `Γ` of the sums of `g` over cuts into `k` blocks vanish beyond length
`k * J`, when the evaluations `pathCoeff Γ` vanish from length `J` on. -/
private theorem ungradedMatrixAct_cutSum_eq_zero_of_mul_lt {J : ℕ}
    (hJ : ∀ len, J ≤ len → P.pathCoeff Γ len = 0) {n : ℕ} (hn : k * J < n) :
    (ungradedMatrixAct X n (P.cutSum g n) fun _ => Γ) = 0 := by
  classical
  rw [P.ungradedMatrixAct_cutSum Γ g hJ]
  refine Finset.sum_eq_zero fun j hj => ?_
  obtain ⟨hjJ, hjn⟩ := Finset.mem_filter.mp hj
  have := Fin.partialSum_le_nsmul
    (fun t => (Finset.mem_range.mp (Fintype.mem_piFinset.mp hjJ t)).le) (Fin.last k)
  rw [hjn, Fin.val_last, smul_eq_mul] at this
  omega

/-- **Path sums along the evaluations of `P` are path sums of sums over cuts.** Let `Γ` be a matrix
over `A` along whose paths the operations of a type `DA` bimodule `P` vanish from length `J` on.
The path sum of a multilinear map `g` in `k` coefficient matrices, along the matrix
`∑ len < J, pathCoeff Γ len`, is the sum over the lengths `n` of the path sums along `Γ` of the
sums `TauCeti.TypeDAStructure.cutSum` of `g` over the cuts into `k` blocks: a path of blocks
is a path of `Γ` with a cut. Only the lengths `n ≤ k * J` contribute, and any larger range of
lengths gives the same sum. -/
theorem ungradedMatrixAct_sum_pathCoeff {J : ℕ} (hJ : ∀ len, J ≤ len → P.pathCoeff Γ len = 0)
    {N : ℕ} (hN : k * J < N) :
    (ungradedMatrixAct X k g fun _ => ∑ len ∈ range J, P.pathCoeff Γ len) =
      ∑ n ∈ range N, ungradedMatrixAct X n (P.cutSum g n) fun _ => Γ := by
  rw [MultilinearMap.map_sum_finset, Finset.sum_congr rfl fun n _ =>
    P.ungradedMatrixAct_cutSum Γ g hJ n]
  exact (Finset.sum_fiberwise_of_maps_to (fun j hj => Finset.mem_range.mpr
    ((Fin.partialSum_le_nsmul (fun t => (Finset.mem_range.mp (Fintype.mem_piFinset.mp hj t)).le)
      (Fin.last k)).trans_lt hN)) _).symm

end CutSum

variable (N : TypeDStructure dA ιA X)

section Assoc

variable [DecidableEq Y] {M : Type*} [AddCommGroup M] [Module R M]
  (Mm : UngradedAInfinityRightModule dB M)

/-- **One-sided boundedness makes both sides of the associativity finite.** Fix a matrix `Γ` over
`A` along whose paths the operations of `P` vanish from length `J` on. If the operations of `M`
vanish from some arity on, or if `P` is left bounded and the path sums along `Γ` vanish from some
length on, then the path sums over `Γ` of the operations of `M` on the cuts of `n` inputs into `k`
blocks vanish as soon as `k` or `n` is large. -/
private theorem exists_ungradedMatrixAct_cutSum_matrixAct_eq_zero
    (hMP : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm.act k = 0)
    (hMΓ : (∃ L, ∀ n, L ≤ n → ∀ f : MultilinearMap (RingHom.id R) (fun _ : Fin n => A)
      ((Y → M) →ₗ[R] Y → M), (ungradedMatrixAct X n f fun _ => Γ) = 0) ∨
        ∃ K, ∀ k, K ≤ k → Mm.act k = 0)
    {J : ℕ} (hJ : ∀ len, J ≤ len → P.pathCoeff Γ len = 0) :
    ∃ K L, ∀ k n, K ≤ k ∨ L ≤ n →
      (ungradedMatrixAct X n (P.cutSum (Mm.matrixAct Y k) n) fun _ => Γ) = 0 := by
  have hbdd : (∃ K, ∀ k, K ≤ k → Mm.act k = 0) → ∃ K L, ∀ k n, K ≤ k ∨ L ≤ n →
      (ungradedMatrixAct X n (P.cutSum (Mm.matrixAct Y k) n) fun _ => Γ) = 0 := by
    rintro ⟨K, hK⟩
    refine ⟨K, K * J + 1, fun k n hkn => ?_⟩
    rcases le_or_gt K k with hk | hk
    · rw [Mm.matrixAct_eq_zero_of_act_eq_zero Y (hK k hk), cutSum_zero, map_zero, zero_apply]
    · have := Nat.mul_le_mul_right J hk.le
      exact P.ungradedMatrixAct_cutSum_eq_zero_of_mul_lt Γ _ hJ (by omega)
  rcases hMP with hP | hM
  · rcases hMΓ with ⟨L, hL⟩ | hM
    · choose K hK using fun n => hP.exists_cutSum_ungradedMatrixAct_eq_zero n
      refine ⟨(range L).sup K, L, fun k n hkn => ?_⟩
      rcases le_or_gt L n with hn | hn
      · exact hL n hn _
      · rw [Mm.matrixAct_def, hK n (Mm.act k) ((Finset.le_sup (Finset.mem_range.mpr hn)).trans
          (hkn.resolve_right (not_le.mpr hn))), map_zero, zero_apply]
    · exact hbdd hM
  · exact hbdd hM

variable [CharP R 2]

/-- **Associativity of the box tensor product, for a twisting matrix with no structure equation.**
Let `M` be an `A∞` right module over `B`, `P = ^B P_A` a type `DA` bimodule and `Γ` a matrix over
`A` along whose paths the operations of `P` vanish from length `J` on. Suppose that `P` is left
bounded or the operations of `M` vanish from some arity on, and that the latter holds or the path
sums along `Γ` vanish from some length on, for instance because `Γ` is nilpotent over the tensor
algebra of `A` (`TauCeti.ungradedMatrixAct_eq_zero_of_map_ι_pow_eq_zero`). Then the differential of
the matrix module of `M ⊠ P` twisted by `Γ` is the differential of the matrix module of `M` over
`Y × X` twisted by the matrix whose entry from `(y, x)` to `(y', x')` is the sum over `len < J` of
the entry from `y` to `y'` of `pathCoeff Γ len x x'`. No structure equation is asked of `Γ`. -/
theorem twistedDifferential_matrix_typeABoxModule_apply
    (hMP : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm.act k = 0)
    (hMΓ : (∃ L, ∀ n, L ≤ n → ∀ f : MultilinearMap (RingHom.id R) (fun _ : Fin n => A)
      ((Y → M) →ₗ[R] Y → M), (ungradedMatrixAct X n f fun _ => Γ) = 0) ∨
        ∃ K, ∀ k, K ≤ k → Mm.act k = 0)
    {J : ℕ} (hJ : ∀ len, J ≤ len → P.pathCoeff Γ len = 0) (φ : X → Y → M) (z : X) (y' : Y) :
    ((P.typeABoxModule Mm hMP).matrix X).twistedDifferential Γ φ z y' =
      (Mm.matrix (Y × X)).twistedDifferential
        (Matrix.of fun p q => ∑ len ∈ range J, P.pathCoeff Γ len p.2 q.2 p.1 q.1)
        (fun p => φ p.2 p.1) (y', z) := by
  -- Both sides sum the path sums `T k n` over `Γ` of the operations of `M` on the cuts of `n`
  -- inputs into `k` blocks, which vanish unless `k < K` and `n < L`.
  obtain ⟨K, L, hKL⟩ := P.exists_ungradedMatrixAct_cutSum_matrixAct_eq_zero Γ Mm hMP hMΓ hJ
  set T : ℕ → ℕ → (X → Y → M) →ₗ[R] X → Y → M := fun k n =>
    ungradedMatrixAct X n (P.cutSum (Mm.matrixAct Y k) n) fun _ => Γ
  -- The operations of `M ⊠ P` sum over the numbers `k` of blocks.
  have hleft (n : ℕ) : ((P.typeABoxModule Mm hMP).matrix X).act n (fun _ => Γ) =
      ∑ k ∈ range K, T k n := by
    obtain ⟨K₀, hK₀⟩ := P.exists_forall_ge_typeABoxAct_eq_sum_cutSum Mm hMP n
    rw [UngradedAInfinityRightModule.matrix_act, UngradedAInfinityRightModule.matrixAct_def,
      typeABoxModule_act, hK₀ (K₀ + K) (by omega), map_sum, _root_.sum_apply]
    exact (Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk =>
      hKL k n (Or.inl (by simpa using hk))).symm
  -- The operations of `M` along the matrix of `P ⊠ Γ` sum over the lengths `n` of the paths.
  have hright (k : ℕ) (ψ : Y × X → M) (y : Y) (x : X) :
      (Mm.matrix (Y × X)).act k (fun _ => Matrix.of fun p q =>
        ∑ len ∈ range J, P.pathCoeff Γ len p.2 q.2 p.1 q.1) ψ (y, x) =
      (∑ n ∈ range L, T k n) (fun x y => ψ (y, x)) x y := by
    rw [UngradedAInfinityRightModule.matrix_act, UngradedAInfinityRightModule.matrixAct_prod_apply,
      UngradedAInfinityRightModule.matrixAct_def, UngradedAInfinityRightModule.matrix_act,
      P.submatrix_sum_pathCoeff,
      P.ungradedMatrixAct_sum_pathCoeff Γ _ hJ (N := k * J + 1 + L) (by omega)]
    rw [← Finset.sum_subset (Finset.range_mono (show L ≤ k * J + 1 + L by omega)) fun n _ hn =>
      hKL k n (Or.inr (by simpa using hn))]
  rw [UngradedAInfinityRightModule.twistedDifferential_eq_sum _ (K := L) fun n hn => by
      rw [hleft, Finset.sum_eq_zero fun k _ => hKL k n (Or.inr hn)],
    UngradedAInfinityRightModule.twistedDifferential_eq_sum _ (K := K) fun k hk =>
      LinearMap.ext fun ψ => funext fun p => by
        rw [hright, Finset.sum_eq_zero fun n _ => hKL k n (Or.inl hk)]
        rfl]
  simp only [hleft, LinearMap.sum_apply, Finset.sum_apply, hright]
  exact Finset.sum_comm

/-- **Associativity of the box tensor product, on row vectors.** Let `M` be an `A∞` right module
over `B`, `P = ^B P_A` a type `DA` bimodule and `N` a type `D` structure over `A`. Suppose that each
of the three products of two of them is finite: `P` is left bounded or the operations of `M` vanish
from some arity on; `N` is bounded or the operations of `M` vanish from some arity on; and `N` is
bounded or the operations of `P` vanish from some arity on. Then the box tensor differential of the
type `A` module `M ⊠ P` with `N` is the differential of the matrix module of `M` over the generators
`y ⊗ x` twisted by the coefficient matrix of `P ⊠ N`: on a row vector `φ`, standing for
`∑ m ⊗ y ⊗ x` with coefficients `φ x y`, both sides agree at every generator `y' ⊗ z`. -/
theorem typeABoxDifferential_typeABoxModule_apply
    (hMP : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm.act k = 0)
    (hMN : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → Mm.act k = 0)
    (h : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0) (φ : X → Y → M) (z : X) (y' : Y) :
    N.typeABoxDifferential (P.typeABoxModule Mm hMP) φ z y' =
      (Mm.matrix (Y × X)).twistedDifferential (P.boxCoeff N) (fun p => φ p.2 p.1) (y', z) := by
  obtain ⟨J, hJ⟩ := P.exists_forall_ge_pathCoeff_eq_zero N.coeff
    (h.imp_left N.isBounded_iff_isNilpotent.mp)
  have hC : (Matrix.of fun (p q : Y × X) =>
      ∑ len ∈ range J, P.pathCoeff N.coeff len p.2 q.2 p.1 q.1) = P.boxCoeff N := by
    ext p q
    rw [Matrix.of_apply, P.boxCoeff_eq_sum_pathCoeff N hJ]
  rw [TypeDStructure.typeABoxDifferential_def,
    P.twistedDifferential_matrix_typeABoxModule_apply N.coeff Mm hMP (hMN.imp_left fun hN =>
      let ⟨L, hL⟩ := hN.exists_ungradedMatrixAct_eq_zero
      ⟨L, fun _ hn f => hL f hn⟩) hJ, hC]

/-- **Associativity of the box tensor product**, `(M ⊠ P) ⊠ N = M ⊠ (P ⊠ N)`: the box tensor
differential of the type `A` module `M ⊠ P` with `N` is the box tensor differential of `M` with the
type `D` structure `P ⊠ N`, under the identification of the row vectors `X → Y → M` with the row
vectors `Y × X → M`. It holds as soon as each of the three products of two factors is finite. So it
holds for every `A∞` module `M` when `P` is left bounded and `N` is bounded, and, when the
operations of `M` vanish from some arity on, as soon as `N` is bounded or the operations of `P`
vanish from some arity on. -/
theorem typeABoxDifferential_typeABoxModule (hdB : IsUngradedDGAlgebra dB)
    (hMP : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm.act k = 0)
    (hMN : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → Mm.act k = 0)
    (h : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0)
    (φ : X → Y → M) (z : X) (y' : Y) :
    N.typeABoxDifferential (P.typeABoxModule Mm hMP) φ z y' =
      (P.boxTypeD N hdB h).typeABoxDifferential Mm (fun p => φ p.2 p.1) (y', z) := by
  rw [P.typeABoxDifferential_typeABoxModule_apply N Mm hMP hMN h,
    TypeDStructure.typeABoxDifferential_def, boxTypeD_coeff]

end Assoc

end TypeDAStructure

end TauCeti
