/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.TypeA.Associativity
import TauCeti.Data.Fin.Crossing
import TauCeti.LinearAlgebra.Pi.Prod
import TauCeti.LowDimTopology.Bordered.TypeA.BoxTypeDA.Level
import TauCeti.LowDimTopology.Bordered.TypeDA.Box.Bounded

/-!
# The box tensor product of two type `DA` bimodules

Gluing two bordered three-manifolds, each with two boundary components, along one boundary component
gives a bordered three-manifold with two boundary components, and its type `DA` bimodule is the box
tensor product of theirs over the idempotents of the algebra of the glued boundary. This file
constructs the box tensor product `P ⊠ Q` over `R` of type `DA` bimodules `P = ^B P_A` and
`Q = ^A Q_C` (`TauCeti.TypeDAStructure`) over ungraded differential algebras and a ring of
characteristic two, and proves its associativity with differential right `B`-modules and with type
`D` structures.

One of the two bimodules has to be bounded: either `Q` is left bounded
(`TauCeti.TypeDAStructure.IsLeftBounded`), with no condition on `P`, or the operations of `P` vanish
from some arity on, with no condition on `Q`. In the first case the operations of `P ⊠ Q` are finite
sums one arity at a time: for each number `n` of inputs, the iterated operations of `Q` on
`c₁, …, cₙ` vanish from some length on.

As for `P ⊠ N` in `TauCeti.LowDimTopology.Bordered.TypeDA.Basic`, the tensor product in `P ⊠ Q` is
taken over `R` on all the generator pairs `y ⊗ z`: the elementary tensors whose idempotents over `A`
do not match are among the generators of `P ⊠ Q`, while they vanish in the tensor product over the
idempotents. That tensor product over the idempotents, the bimodule of the glued manifold, is the
restriction `TauCeti.TypeDAStructure.boxTensorTypeDA` of `P ⊠ Q` to the generators with matching
idempotents, in `TauCeti.LowDimTopology.Bordered.TypeDA.Box.Tensor`.

On the generators `y ⊗ z`, written `(y, z)`, the operation `δ¹(y ⊗ z, c₁, …, cₙ)` of `P ⊠ Q` cuts
`c₁, …, cₙ` into `k` consecutive, possibly empty, blocks, applies the operations of `Q` to `z` and
the blocks in turn, and feeds the `k` resulting elements of `A` to the operation `δ¹_{k+1}` of `P`
on `y`. In coefficient matrices, the entry of `δ_n(c₁, …, cₙ)` from `(y, z)` to `(y', z')` is the
sum, over the cuts `0 = x₀ ≤ x₁ ≤ ⋯ ≤ x_k = n` and the paths `z = w₀ → w₁ → ⋯ → w_k = z'` of
generators of `Q`, of the entry from `y` to `y'` of `δ_k` of `P` on the entries from `wₜ` to `wₜ₊₁`
of the coefficient matrices of `Q` on the blocks between `xₜ` and `xₜ₊₁`
(`TauCeti.TypeDAStructure.exists_forall_ge_boxTypeDACoeff_eq_sum`, and
`TauCeti.TypeDAStructure.boxTypeDACoeff_eq_sum` for a bounded `P`). The cuts are the paths along the
block matrix `TauCeti.TypeDAStructure.blockMatrix` of `Q`.

The construction goes through the type `A` modules of
`TauCeti.LowDimTopology.Bordered.TypeA.BoxTypeDA`, with no bookkeeping of cuts. For a differential
right `B`-module `M`, the type `A` module `(M ⊠ P) ⊠ Q` (`TauCeti.TypeDAStructure.typeABoxModule`
of `Q` over the module `TauCeti.TypeDAStructure.boxModule` of `P`) lives on the row vectors
`Z → Y → M`, and

* for `M = B`, the coefficient matrices of `P ⊠ Q` are read off its operations on the unit rows
  (`TauCeti.TypeDAStructure.boxTypeDACoeff`);
* for every `M`, its operations are those of `M ⊠ (P ⊠ Q)`: the differential of `M` and the right
  action of the coefficient matrices of `P ⊠ Q`
  (`TauCeti.TypeDAStructure.typeABoxAct_boxModule_apply`);
* hence the `A∞` relations of `(B ⊠ P) ⊠ Q` on the unit rows are the type `DA` structure relations
  of `P ⊠ Q` (`TauCeti.TypeDAStructure.boxTypeDACoeff_stasheff`), and `P ⊠ Q` is a type `DA`
  bimodule (`TauCeti.TypeDAStructure.boxTypeDA`) with `(M ⊠ P) ⊠ Q = M ⊠ (P ⊠ Q)`
  (`TauCeti.TypeDAStructure.typeABoxModule_boxModule_act_apply`).

If the coefficients of `Q` never lower a level `ℓ` on its generators, neither do the operations of
`(B ⊠ P) ⊠ Q` (`TauCeti.TypeDAStructure.typeABoxAct_apply_eq_zero_of_lt` and
`TauCeti.TypeDAStructure.typeABoxAct_apply_eq_of_restrict`, in
`TauCeti.LowDimTopology.Bordered.TypeA.BoxTypeDA.Level`). Read at the unit rows, `P ⊠ Q` never
lowers the level either (`TauCeti.TypeDAStructure.boxTypeDACoeff_eq_zero_of_lt`), and between two
generators its coefficients only see the generators of `Q` whose levels lie in between
(`TauCeti.TypeDAStructure.boxTypeDACoeff_eq_boxTypeDACoeff_of_restrict`).

If `Q` is compatible with right idempotents `idemC` of `C`
(`TauCeti.TypeDAStructure.IsRightIdemCompatible`), so is `P ⊠ Q`, with the right idempotent
`idemC z` at `(y, z)` (`TauCeti.TypeDAStructure.IsRightIdemCompatible.boxTypeDA`). Along a cut,
`δ¹₁` of `P ⊠ Q` only sees empty blocks, coefficients of `δ¹₁` of `Q` along a path of generators,
which preserve `idemC`; and the last input `cₙ` lies in one block, which the empty blocks after it
connect to the target `z'`, so `cₙ` only enters through `cₙ * ιC (idemC z')`.

If the operations of `P` and of `Q` vanish from some arity on, so do those of `P ⊠ Q`
(`TauCeti.TypeDAStructure.boxTypeDACoeff_eq_zero_of_mul_lt`), so that it can be paired again. For a
type `D` structure `N` over `C`, bounded or not, the box tensor differential of `M ⊠ (P ⊠ Q)` with
`N` is that of `(M ⊠ P) ⊠ Q` with `N`
(`TauCeti.TypeDAStructure.typeABoxDifferential_boxModule_boxTypeDA`). The type `D` structures
`(P ⊠ Q) ⊠ N` and `P ⊠ (Q ⊠ N)` therefore have the same coefficients
(`TauCeti.TypeDAStructure.boxCoeff_boxTypeDA`): both are read off the box tensor differential of `B`
with them, which is the box tensor differential of `(B ⊠ P) ⊠ Q` with `N` by the associativities
with type `A` modules. The hypotheses are one-sided, one for each pair of factors: `Q` is left
bounded or the operations of `P` vanish from some arity on; `N` is bounded or the operations of `P`
vanish from some arity on; and `N` is bounded or the operations of `Q` vanish from some arity on.
They make all four box tensor products defined. In particular no bound on the operations of `P` and
`Q` is needed when `Q` is left bounded and `N` is bounded.

## Main definitions

* `TauCeti.TypeDAStructure.boxTypeDACoeff`: the coefficient matrices of `P ⊠ Q`.
* `TauCeti.TypeDAStructure.boxTypeDA`: the type `DA` bimodule `P ⊠ Q`.

## Main results

* `TauCeti.TypeDAStructure.exists_forall_ge_boxTypeDACoeff_eq_sum` and
  `TauCeti.TypeDAStructure.boxTypeDACoeff_eq_sum`: the coefficients of `P ⊠ Q` as sums over cuts and
  paths, under either hypothesis and for a bounded `P`.
* `TauCeti.TypeDAStructure.boxTypeDACoeff_stasheff`: the structure relations of `P ⊠ Q`.
* `TauCeti.TypeDAStructure.toTypeD_boxTypeDA`: the type `D` structure underlying `P ⊠ Q` is
  `P ⊠ Q.toTypeD`.
* `TauCeti.TypeDAStructure.IsLeftBounded.boxTypeDA` and
  `TauCeti.TypeDAStructure.isLeftBounded_boxTypeDA_or`: `P ⊠ Q` is left bounded when `P` and `Q`
  are, and the form for one-sided boundedness conditions.
* `TauCeti.TypeDAStructure.typeABoxAct_boxModule_apply` and
  `TauCeti.TypeDAStructure.typeABoxModule_boxModule_act_apply`: associativity
  `(M ⊠ P) ⊠ Q = M ⊠ (P ⊠ Q)` with differential modules.
* `TauCeti.TypeDAStructure.boxTypeDACoeff_eq_zero_of_mul_lt` and
  `TauCeti.TypeDAStructure.or_exists_forall_ge_boxTypeDA_coeff_eq_zero`: the operations of `P ⊠ Q`
  vanish from some arity on when those of `P` and `Q` do, and the form for one-sided boundedness
  conditions.
* `TauCeti.TypeDAStructure.boxTypeDACoeff_eq_zero_of_lt` and
  `TauCeti.TypeDAStructure.boxTypeDACoeff_eq_boxTypeDACoeff_of_restrict`: `P ⊠ Q` does not lower a
  level that `Q` does not lower, and its coefficients on an interval of levels of `Q`.
* `TauCeti.TypeDAStructure.boxTypeDACoeff_restrict_left` and
  `TauCeti.TypeDAStructure.boxTypeDACoeff_restrict_right`: restricting `P` or `Q` to generators
  closed under the operations restricts `P ⊠ Q`.
* `TauCeti.TypeDAStructure.IsRightIdemCompatible.boxTypeDA`: `P ⊠ Q` is compatible with the right
  idempotents of `Q`.
* `TauCeti.TypeDAStructure.typeABoxDifferential_boxModule_boxTypeDA` and
  `TauCeti.TypeDAStructure.boxCoeff_boxTypeDA`: associativity `(P ⊠ Q) ⊠ N = P ⊠ (Q ⊠ N)` with type
  `D` structures.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bimodules in bordered Heegaard Floer homology*,
  Geom. Topol. **19** (2015), 525–724, [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), §2.3
  (box tensor products of type `DA` bimodules, their boundedness hypotheses, and the associativity
  of box tensor products).
-/

public section

open Finset MulOpposite

namespace TauCeti

namespace TypeDAStructure

variable {R A B C : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B] [Ring C]
  [Algebra R C] {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {dC : C →ₗ[R] C} {S T : Type*} {ιB : S → B}
  {ιA : T → A} {Y Z : Type*} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
  (P : TypeDAStructure dA dB ιB Y) (Q : TypeDAStructure dC dA ιA Z) [CharP R 2]

/-! ### The operations of `(M ⊠ P) ⊠ Q` -/

section Module

variable {M : Type*} [AddCommGroup M] [Module R M] [Module Bᵐᵒᵖ M] [SMulCommClass R Bᵐᵒᵖ M]
  [IsScalarTower R Bᵐᵒᵖ M] {dM : M →ₗ[R] M}

omit [DecidableEq Y] in
/-- The contribution of one cut `x` to the operations of `(M ⊠ P) ⊠ Q`, as a sum over the paths
`w` of generators of `Q`, split into the differential of `M` and the action of the coefficient
matrices of `P`. -/
private theorem ite_matrixAct_boxModule_apply (hM : IsUngradedDGRightModule dB dM) {n k : ℕ}
    (c : Fin n → C) (x : Fin (k + 1) → Fin (n + 1)) (ψ : Z → Y → M) (z' : Z) (y' : Y) :
    (if x 0 = 0 ∧ x (Fin.last k) = Fin.last n then
      ((P.boxModule hM).matrix Z).act k (fun t => Q.blockMatrix c (x t.castSucc) (x t.succ)) ψ
      else 0) z' y' =
    ∑ w : Fin (k + 1) → Z,
      ((if x 0 = 0 ∧ x (Fin.last k) = Fin.last n ∧ w (Fin.last k) = z' then
        (if k = 0 then dM (ψ (w 0) y') else 0) else 0) +
      if x 0 = 0 ∧ x (Fin.last k) = Fin.last n ∧ w (Fin.last k) = z' then
        ∑ y, op (P.coeff k (fun t => Q.blockMatrix c (x t.castSucc) (x t.succ)
          (w t.castSucc) (w t.succ)) y y') • ψ (w 0) y else 0) := by
  by_cases hx : x 0 = 0 ∧ x (Fin.last k) = Fin.last n
  · rw [ite_eq_left hx, UngradedAInfinityRightModule.matrix_act,
      UngradedAInfinityRightModule.matrixAct_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hw : w (Fin.last k) = z'
    · have h3 : x 0 = 0 ∧ x (Fin.last k) = Fin.last n ∧ w (Fin.last k) = z' := ⟨hx.1, hx.2, hw⟩
      simp only [hw, h3, and_self, ite_true, boxModule_act_apply, Pi.add_apply]
      refine congrArg₂ (· + ·) ?_ (continuationMap_apply _ _ _)
      split_ifs <;> simp only [Pi.zero_apply]
    · rw [ite_eq_right hw, ite_eq_right fun h => hw h.2.2, ite_eq_right fun h => hw h.2.2,
        Pi.zero_apply, add_zero]
  · rw [ite_eq_right hx]
    simp only [Pi.zero_apply]
    exact (Finset.sum_eq_zero fun w _ => by
      rw [ite_eq_right fun h => hx ⟨h.1, h.2.1⟩, ite_eq_right fun h => hx ⟨h.1, h.2.1⟩,
        add_zero]).symm

omit [DecidableEq Y] in
/-- The operations of `(M ⊠ P) ⊠ Q` as sums over the cuts `x` of the inputs into blocks and the
paths `w` of generators of `Q`, wherever they are sums over the cuts into fewer than `K + 1` blocks
of the operations of `M ⊠ P`: only the empty cut, when `n = 0`, along a constant path, carries the
differential of `M`. -/
private theorem typeABoxAct_boxModule_apply_of_eq_sum (hM : IsUngradedDGRightModule dB dM)
    {K n : ℕ} {c : Fin n → C} {ψ : Z → Y → M}
    (h : Q.typeABoxAct (P.boxModule hM) n c ψ =
      ∑ k ∈ range (K + 1), ∑ x : Fin (k + 1) → Fin (n + 1),
        if x 0 = 0 ∧ x (Fin.last k) = Fin.last n then
          ((P.boxModule hM).matrix Z).act k
            (fun t => Q.blockMatrix c (x t.castSucc) (x t.succ)) ψ else 0) (z' : Z) (y' : Y) :
    Q.typeABoxAct (P.boxModule hM) n c ψ z' y' =
      (if n = 0 then dM (ψ z' y') else 0) +
        ∑ k ∈ range (K + 1), ∑ x : Fin (k + 1) → Fin (n + 1), ∑ w : Fin (k + 1) → Z,
          if x 0 = 0 ∧ x (Fin.last k) = Fin.last n ∧ w (Fin.last k) = z' then
            ∑ y, op (P.coeff k (fun t => Q.blockMatrix c (x t.castSucc) (x t.succ)
              (w t.castSucc) (w t.succ)) y y') • ψ (w 0) y
          else 0 := by
  rw [h]
  simp only [Finset.sum_apply, P.ite_matrixAct_boxModule_apply Q hM, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single 0 (fun k _ hk => Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero
      fun w _ => by simp [hk]) (by simp),
    Fintype.sum_eq_single (fun _ => 0) fun x hx => Finset.sum_eq_zero fun w _ =>
      ite_eq_right fun h => hx (funext fun t => by rw [Fin.fin_one_eq_zero t]; exact h.1),
    Fintype.sum_eq_single (fun _ => z') fun w hw =>
      ite_eq_right fun h => hw (funext fun t => by rw [Fin.fin_one_eq_zero t]; exact h.2.2)]
  have hlast : (0 : Fin (n + 1)) = Fin.last n ↔ n = 0 := by simp [Fin.ext_iff, eq_comm]
  by_cases hn : n = 0 <;> simp [hn, hlast]

omit [DecidableEq Y] in
/-- One-sided boundedness makes the operations of `(M ⊠ P) ⊠ Q` finite sums over cuts and paths: for
each number `n` of inputs, they are the sums over the cuts into at most `K` blocks, for every large
`K`. -/
private theorem exists_forall_ge_typeABoxAct_boxModule_apply
    (hM : IsUngradedDGRightModule dB dM)
    (hP : Q.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0) (n : ℕ) :
    ∃ K₀, ∀ K, K₀ ≤ K → ∀ (c : Fin n → C) (ψ : Z → Y → M) (z' : Z) (y' : Y),
      Q.typeABoxAct (P.boxModule hM) n c ψ z' y' =
        (if n = 0 then dM (ψ z' y') else 0) +
          ∑ k ∈ range (K + 1), ∑ x : Fin (k + 1) → Fin (n + 1), ∑ w : Fin (k + 1) → Z,
            if x 0 = 0 ∧ x (Fin.last k) = Fin.last n ∧ w (Fin.last k) = z' then
              ∑ y, op (P.coeff k (fun t => Q.blockMatrix c (x t.castSucc) (x t.succ)
                (w t.castSucc) (w t.succ)) y y') • ψ (w 0) y
            else 0 :=
  let ⟨K₀, hK₀⟩ := Q.exists_forall_ge_typeABoxAct_apply (P.boxModule hM)
    (hP.imp_right (P.exists_forall_ge_boxModule_act_eq_zero hM)) n
  ⟨K₀, fun K hK c ψ => P.typeABoxAct_boxModule_apply_of_eq_sum Q hM (hK₀ (K + 1) (by omega) c ψ)⟩

end Module

/-! ### The coefficient matrices -/

omit [Fintype Y] [Fintype Z] [CharP R 2] in
/-- The matrix of an `R`-linear endomorphism `L` of the row vectors `Z → Y → B` on the unit rows:
its entry from `(y, z)` to `(y', z')` is the `(z', y')` component of `L` at the row vector
supported at `(y, z)` with value `1`. -/
private noncomputable def unitRowMatrix :
    ((Z → Y → B) →ₗ[R] Z → Y → B) →ₗ[R] Matrix (Y × Z) (Y × Z) B where
  toFun L := Matrix.of fun p q =>
    L (fun z y => Pi.single (M := fun _ : Y × Z => B) p 1 (y, z)) q.2 q.1
  map_add' L L' := by
    ext p q
    simp
  map_smul' r L := by
    ext p q
    simp

/-- The **coefficient matrices of the box tensor product** `P ⊠ Q` of two type `DA` bimodules
`^B P_A` and `^A Q_C`, on the generators `y ⊗ z` written `(y, z)`: the entry of `δ_n(c₁, …, cₙ)`
from `(y, z)` to `(y', z')` is the `(z', y')` component of the operation `m_{n+1}(·, c₁, …, cₙ)` of
the type `A` module `(B ⊠ P) ⊠ Q` at the unit row at `(y, z)`, the row vector supported at `(y, z)`
with value `1` (`TauCeti.TypeDAStructure.boxTypeDACoeff_apply`). When `Q` is left bounded or the
operations of `P` vanish from some arity on it is the sum, over the cuts of `c₁, …, cₙ` into
consecutive, possibly empty, blocks and the paths of generators of `Q` along them, of the operations
of `P` on the coefficients of `Q` on the blocks
(`TauCeti.TypeDAStructure.exists_forall_ge_boxTypeDACoeff_eq_sum`); otherwise it is a junk value. -/
noncomputable def boxTypeDACoeff (hdB : IsUngradedDGAlgebra dB) (n : ℕ) :
    MultilinearMap (RingHom.id R) (fun _ : Fin n => C) (Matrix (Y × Z) (Y × Z) B) :=
  unitRowMatrix.compMultilinearMap (Q.typeABoxAct (P.boxModule hdB.isUngradedDGRightModule) n)

/-- The coefficient matrices of `P ⊠ Q` read the operations of `(B ⊠ P) ⊠ Q` on the unit rows:
the entry from `(y, z)` to `(y', z')` is the `(z', y')` component of the operation at the row
vector supported at `(y, z)` with value `1`. -/
theorem boxTypeDACoeff_apply (hdB : IsUngradedDGAlgebra dB) (n : ℕ) (c : Fin n → C)
    (p q : Y × Z) :
    P.boxTypeDACoeff Q hdB n c p q =
      Q.typeABoxAct (P.boxModule hdB.isUngradedDGRightModule) n c
        (fun z y => Pi.single (M := fun _ : Y × Z => B) p 1 (y, z)) q.2 q.1 :=
  (rfl)

/-- The sum formula for the coefficients of `P ⊠ Q`, from that for the operations of `(B ⊠ P) ⊠ Q`
on the unit rows. -/
private theorem boxTypeDACoeff_eq_sum_of_typeABoxAct (hdB : IsUngradedDGAlgebra dB) {K n : ℕ}
    {c : Fin n → C} {p q : Y × Z}
    (h : Q.typeABoxAct (P.boxModule hdB.isUngradedDGRightModule) n c
        (fun z y => Pi.single (M := fun _ : Y × Z => B) p 1 (y, z)) q.2 q.1 =
      (if n = 0 then dB (Pi.single (M := fun _ : Y × Z => B) p 1 (q.1, q.2)) else 0) +
        ∑ k ∈ range (K + 1), ∑ x : Fin (k + 1) → Fin (n + 1), ∑ w : Fin (k + 1) → Z,
          if x 0 = 0 ∧ x (Fin.last k) = Fin.last n ∧ w (Fin.last k) = q.2 then
            ∑ y, op (P.coeff k (fun t => Q.blockMatrix c (x t.castSucc) (x t.succ)
              (w t.castSucc) (w t.succ)) y q.1) •
                Pi.single (M := fun _ : Y × Z => B) p 1 (y, w 0)
          else 0) :
    P.boxTypeDACoeff Q hdB n c p q =
      ∑ k ∈ range (K + 1), ∑ x : Fin (k + 1) → Fin (n + 1), ∑ w : Fin (k + 1) → Z,
        if x 0 = 0 ∧ x (Fin.last k) = Fin.last n ∧ w 0 = p.2 ∧ w (Fin.last k) = q.2 then
          P.coeff k (fun t => Q.blockMatrix c (x t.castSucc) (x t.succ) (w t.castSucc) (w t.succ))
            p.1 q.1
        else 0 := by
  rw [P.boxTypeDACoeff_apply Q hdB, h]
  -- The unit row has no differential.
  simp only [Prod.mk.eta, Pi.single_apply, apply_ite dB, hdB.map_one, map_zero, ite_self,
    zero_add]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun x _ =>
    Finset.sum_congr rfl fun w _ => ?_
  by_cases hw : w 0 = p.2
  · simp only [hw, Prod.ext_iff, and_true, smul_ite, smul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, op_smul_eq_mul, one_mul, true_and]
  · simp only [Prod.ext_iff, hw, and_false, ite_false, smul_zero, Finset.sum_const_zero, ite_self,
      false_and]

/-- **The coefficients of `P ⊠ Q` as finite sums over cuts and paths.** If `Q` is left bounded or
the operations of `P` vanish from some arity on, then for each `n` there is a `K₀` such that, for
every `K ≥ K₀`, the entry of `δ_n(c₁, …, cₙ)` of `P ⊠ Q` from `(y, z)` to `(y', z')` is the sum,
over the lengths `k < K`, the paths `0 = x₀ → x₁ → ⋯ → x_k = n` and the paths
`z = w₀ → w₁ → ⋯ → w_k = z'` of generators of `Q`, of the entry from `y` to `y'` of the operation
`δ_k` of `P` on the entries from `wₜ` to `wₜ₊₁` of the block matrix of `Q` from `xₜ` to `xₜ₊₁`. Only
the nondecreasing paths `x`, which cut `c₁, …, cₙ` into the blocks between consecutive `xₜ`,
contribute. When the operations of `P` vanish from arity `K` on, this holds for that `K` and all `n`
(`TauCeti.TypeDAStructure.boxTypeDACoeff_eq_sum`). -/
theorem exists_forall_ge_boxTypeDACoeff_eq_sum (hdB : IsUngradedDGAlgebra dB)
    (hP : Q.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0) (n : ℕ) :
    ∃ K₀, ∀ K, K₀ ≤ K → ∀ (c : Fin n → C) (p q : Y × Z), P.boxTypeDACoeff Q hdB n c p q =
        ∑ k ∈ range K, ∑ x : Fin (k + 1) → Fin (n + 1), ∑ w : Fin (k + 1) → Z,
          if x 0 = 0 ∧ x (Fin.last k) = Fin.last n ∧ w 0 = p.2 ∧ w (Fin.last k) = q.2 then
            P.coeff k (fun t => Q.blockMatrix c (x t.castSucc) (x t.succ) (w t.castSucc) (w t.succ))
              p.1 q.1
          else 0 := by
  obtain ⟨K₀, hK₀⟩ :=
    P.exists_forall_ge_typeABoxAct_boxModule_apply Q hdB.isUngradedDGRightModule hP n
  refine ⟨K₀ + 1, fun K hK c p q => ?_⟩
  obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_lt (Nat.lt_of_succ_le hK)
  exact P.boxTypeDACoeff_eq_sum_of_typeABoxAct Q hdB (hK₀ _ (by omega) c _ q.2 q.1)

/-- **The coefficients of `P ⊠ Q` as sums over cuts and paths, for a bounded `P`.** If the
operations of `P` vanish from arity `K` on, the formula of
`TauCeti.TypeDAStructure.exists_forall_ge_boxTypeDACoeff_eq_sum` holds for that `K` and every
number `n` of inputs. -/
theorem boxTypeDACoeff_eq_sum (hdB : IsUngradedDGAlgebra dB) {K : ℕ}
    (hK : ∀ k, K ≤ k → P.coeff k = 0) (n : ℕ) (c : Fin n → C) (p q : Y × Z) :
    P.boxTypeDACoeff Q hdB n c p q =
      ∑ k ∈ range K, ∑ x : Fin (k + 1) → Fin (n + 1), ∑ w : Fin (k + 1) → Z,
        if x 0 = 0 ∧ x (Fin.last k) = Fin.last n ∧ w 0 = p.2 ∧ w (Fin.last k) = q.2 then
          P.coeff k (fun t => Q.blockMatrix c (x t.castSucc) (x t.succ) (w t.castSucc) (w t.succ))
            p.1 q.1
        else 0 := by
  obtain ⟨K₀, hK₀⟩ := P.exists_forall_ge_boxTypeDACoeff_eq_sum Q hdB (.inr ⟨K, hK⟩) n
  rw [hK₀ (K + K₀) (Nat.le_add_left _ _)]
  -- The operations of length at least `K` vanish.
  exact Finset.eventually_constant_sum (fun k hk => by simp [hK k hk]) (Nat.le_add_right _ _)

/-- A coefficient matrix of `P ⊠ Q` only depends on the length and the entries of its tuple of
inputs. -/
private theorem boxTypeDACoeff_congr (hdB : IsUngradedDGAlgebra dB) {m n : ℕ} (h : m = n)
    {b : Fin m → C} {a : Fin n → C} (hab : ∀ l, b l = a (Fin.cast h l)) :
    P.boxTypeDACoeff Q hdB m b = P.boxTypeDACoeff Q hdB n a := by
  subst h
  congr 1
  exact funext hab

/-! ### Associativity with differential modules -/

section ModuleAssociativity

variable {M : Type*} [AddCommGroup M] [Module R M] [Module Bᵐᵒᵖ M] [SMulCommClass R Bᵐᵒᵖ M]
  [IsScalarTower R Bᵐᵒᵖ M] {dM : M →ₗ[R] M}

/-- **Associativity `(M ⊠ P) ⊠ Q = M ⊠ (P ⊠ Q)`, on row vectors.** For a differential right
`B`-module `(M, dM)` and type `DA` bimodules `^B P_A` and `^A Q_C`, with `Q` left bounded or the
operations of `P` vanishing from some arity on, the operation `m_{n+1}(·, c₁, …, cₙ)` of the type
`A` module `(M ⊠ P) ⊠ Q` is that of `M ⊠ (P ⊠ Q)`: the differential of `M` when `n = 0`, plus the
right action of the coefficient matrix `δ_n(c₁, …, cₙ)` of `P ⊠ Q`, on a row vector `ψ` standing for
`∑ ψ z y ⊗ y ⊗ z`. -/
theorem typeABoxAct_boxModule_apply (hdB : IsUngradedDGAlgebra dB)
    (hM : IsUngradedDGRightModule dB dM)
    (hP : Q.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0) (n : ℕ)
    (c : Fin n → C) (ψ : Z → Y → M) (z' : Z) (y' : Y) :
    Q.typeABoxAct (P.boxModule hM) n c ψ z' y' =
      (if n = 0 then dM (ψ z' y') else 0) +
        continuationMap R M (P.boxTypeDACoeff Q hdB n c) (fun p => ψ p.2 p.1) (y', z') := by
  obtain ⟨K₁, hK₁⟩ := P.exists_forall_ge_typeABoxAct_boxModule_apply Q hM hP n
  obtain ⟨K₂, hK₂⟩ := P.exists_forall_ge_boxTypeDACoeff_eq_sum Q hdB hP n
  let K := K₁ + K₂
  rw [hK₁ K (Nat.le_add_right _ _)]
  congr 1
  -- The coefficient matrix is the sum, over the cuts and the paths, of matrices with one entry
  -- for each pair of generators of `P`, whose right actions are the terms on the left.
  have hmat : P.boxTypeDACoeff Q hdB n c =
      ∑ k ∈ range (K + 1), ∑ x : Fin (k + 1) → Fin (n + 1), ∑ w : Fin (k + 1) → Z,
        Matrix.of fun p q =>
          if x 0 = 0 ∧ x (Fin.last k) = Fin.last n ∧ w 0 = p.2 ∧ w (Fin.last k) = q.2 then
            P.coeff k (fun t => Q.blockMatrix c (x t.castSucc) (x t.succ) (w t.castSucc)
              (w t.succ)) p.1 q.1
          else 0 := by
    ext p q
    rw [hK₂ (K + 1) (by omega)]
    simp only [Matrix.sum_apply, Matrix.of_apply]
  rw [hmat]
  simp only [continuationMap_sum, LinearMap.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun x _ =>
    Finset.sum_congr rfl fun w _ => ?_
  refine Eq.trans ?_ (continuationMap_apply _ _ _).symm
  rw [Fintype.sum_prod_type]
  by_cases hC : x 0 = 0 ∧ x (Fin.last k) = Fin.last n ∧ w (Fin.last k) = z'
  · rw [ite_eq_left hC]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_eq_single (w 0) (fun z _ hz => by
      rw [Matrix.of_apply, ite_eq_right fun h => hz h.2.2.1.symm, op_zero, zero_smul])
      (by simp), Matrix.of_apply, ite_eq_left ⟨hC.1, hC.2.1, rfl, hC.2.2⟩]
  · rw [ite_eq_right hC]
    exact (Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun z _ => by
      rw [Matrix.of_apply, ite_eq_right fun h => hC ⟨h.1, h.2.1, h.2.2.2⟩, op_zero,
        zero_smul]).symm

end ModuleAssociativity

/-! ### The structure relations -/

section Relations

/-- The composite terms of the `A∞` relation of `(B ⊠ P) ⊠ Q` on the unit row at `p₀` are the
composite terms of the structure relation of `P ⊠ Q` and, from `m₁` acting last, the differential
of its coefficient matrix. -/
private theorem ungradedStasheffComp_typeABoxAct_single_apply (hdB : IsUngradedDGAlgebra dB)
    (hP : Q.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0) (n : ℕ) (c : Fin n → C)
    (p₀ q₀ : Y × Z) :
    ungradedStasheffComp (Q.typeABoxAct (P.boxModule hdB.isUngradedDGRightModule)) n c
        (fun z y => Pi.single (M := fun _ : Y × Z => B) p₀ 1 (y, z)) q₀.2 q₀.1 =
      (typeDAComp (P.boxTypeDACoeff Q hdB) n c + (P.boxTypeDACoeff Q hdB n c).map dB) p₀ q₀ := by
  set F := P.boxTypeDACoeff Q hdB
  -- On the unit row at `p₀` the operations give the row of the coefficients at `p₀`; on any row
  -- they are the differential of `B` and the right action of the coefficient matrices.
  have hrow (k : ℕ) (b : Fin k → C) :
      Q.typeABoxAct (P.boxModule hdB.isUngradedDGRightModule) k b
        (fun z y => Pi.single (M := fun _ : Y × Z => B) p₀ 1 (y, z)) =
        fun z y => F k b p₀ (y, z) := by
    funext z y
    exact (P.boxTypeDACoeff_apply Q hdB k b p₀ (y, z)).symm
  have hact (m : ℕ) (a : Fin m → C) (ψ : Z → Y → B) :
      Q.typeABoxAct (P.boxModule hdB.isUngradedDGRightModule) m a ψ q₀.2 q₀.1 =
        (if m = 0 then dB (ψ q₀.2 q₀.1) else 0) + ∑ p, ψ p.2 p.1 * F m a p q₀ := by
    rw [P.typeABoxAct_boxModule_apply Q hdB _ hP]
    exact congrArg _ ((continuationMap_apply _ _ _).trans
      (Finset.sum_congr rfl fun p _ => by rw [op_smul_eq_mul]))
  rw [ungradedStasheffComp_def, Finset.sum_apply, Finset.sum_apply, typeDAComp_def,
    Matrix.add_apply, Matrix.sum_apply, Matrix.map_apply]
  simp only [hrow, hact, Finset.sum_add_distrib, Matrix.mul_apply]
  rw [add_comm]
  congr 1
  -- Only the last composite has `m₁` acting last.
  rw [Finset.sum_eq_single (Fin.last n) (fun k _ hk => ite_eq_right (by
    have := Fin.val_lt_last hk; omega)) (by simp), ite_eq_left (by simp)]
  exact congrArg dB (congrFun (congrFun (P.boxTypeDACoeff_congr Q hdB (Fin.val_last n)
    fun l => congrArg c (Fin.ext rfl)) p₀) q₀)

/-- **The structure relations of `P ⊠ Q`.** If `dB` is a differential and `Q` is left bounded or the
operations of `P` vanish from some arity on, over a ring of characteristic two, the coefficient
matrices of `P ⊠ Q` satisfy the type `DA` structure relations over `(B, dB)` and `(C, dC)`. They are
the `A∞` relations of the type `A` module `(B ⊠ P) ⊠ Q` on the unit rows. -/
theorem boxTypeDACoeff_stasheff (hdB : IsUngradedDGAlgebra dB)
    (hP : Q.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0) (n : ℕ) (c : Fin n → C) :
    typeDAComp (P.boxTypeDACoeff Q hdB) n c + (P.boxTypeDACoeff Q hdB n c).map dB +
        ungradedStasheffDiff (P.boxTypeDACoeff Q hdB) dC n c +
      ungradedStasheffMul (P.boxTypeDACoeff Q hdB) n c = 0 := by
  have hB := hdB.isUngradedDGRightModule
  ext p₀ q₀
  have h := congrFun (congrFun ((Q.typeABoxModule (P.boxModule hB)
    (hP.imp_right (P.exists_forall_ge_boxModule_act_eq_zero hB))).stasheff n c
    (fun z y => Pi.single (M := fun _ : Y × Z => B) p₀ 1 (y, z))) q₀.2) q₀.1
  simp only [typeABoxModule_act, Pi.add_apply, Pi.zero_apply] at h
  -- The differential and product terms only involve the operations on the unit row.
  have hdiff : ungradedStasheffDiff (Q.typeABoxAct (P.boxModule hB)) dC n c
      (fun z y => Pi.single (M := fun _ : Y × Z => B) p₀ 1 (y, z)) q₀.2 q₀.1 =
      ungradedStasheffDiff (P.boxTypeDACoeff Q hdB) dC n c p₀ q₀ := by
    rw [ungradedStasheffDiff_apply, ungradedStasheffDiff_def, Finset.sum_apply, Finset.sum_apply,
      Matrix.sum_apply]
    exact Finset.sum_congr rfl fun l _ => (P.boxTypeDACoeff_apply Q hdB n _ p₀ q₀).symm
  have hmul : ungradedStasheffMul (Q.typeABoxAct (P.boxModule hB)) n c
      (fun z y => Pi.single (M := fun _ : Y × Z => B) p₀ 1 (y, z)) q₀.2 q₀.1 =
      ungradedStasheffMul (P.boxTypeDACoeff Q hdB) n c p₀ q₀ := by
    cases n with
    | zero => simp
    | succ n =>
      rw [ungradedStasheffMul_succ_apply, ungradedStasheffMul_succ, Finset.sum_apply,
        Finset.sum_apply, Matrix.sum_apply]
      exact Finset.sum_congr rfl fun l _ => (P.boxTypeDACoeff_apply Q hdB n _ p₀ q₀).symm
  rw [P.ungradedStasheffComp_typeABoxAct_single_apply Q hdB hP, hdiff, hmul] at h
  simpa only [Matrix.add_apply, Matrix.zero_apply] using h

end Relations

/-! ### The type `DA` bimodule `P ⊠ Q` -/

section Bimodule

/-- The coefficients of `P ⊠ Q` from `(y, z)` lie in the summand of the idempotent of `y` on the
left. -/
theorem idem_mul_boxTypeDACoeff (hdB : IsUngradedDGAlgebra dB)
    (hP : Q.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0) (n : ℕ) (c : Fin n → C) (p q : Y × Z) :
    ιB (P.idem p.1) * P.boxTypeDACoeff Q hdB n c p q = P.boxTypeDACoeff Q hdB n c p q := by
  obtain ⟨K, hK⟩ := P.exists_forall_ge_boxTypeDACoeff_eq_sum Q hdB hP n
  simp only [hK K le_rfl, Finset.mul_sum, mul_ite, mul_zero,
    P.idem_mul_coeff]

/-- The coefficients of `P ⊠ Q` to `(y', z')` lie in the summand of the idempotent of `y'` on the
right. -/
theorem boxTypeDACoeff_mul_idem (hdB : IsUngradedDGAlgebra dB)
    (hP : Q.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0) (n : ℕ) (c : Fin n → C) (p q : Y × Z) :
    P.boxTypeDACoeff Q hdB n c p q * ιB (P.idem q.1) = P.boxTypeDACoeff Q hdB n c p q := by
  obtain ⟨K, hK⟩ := P.exists_forall_ge_boxTypeDACoeff_eq_sum Q hdB hP n
  simp only [hK K le_rfl, Finset.sum_mul, ite_mul, zero_mul,
    P.coeff_mul_idem]

/-- **The box tensor product `P ⊠ Q` of two type `DA` bimodules** `^B P_A` and `^A Q_C`, a type `DA`
bimodule `^B (P ⊠ Q)_C` on the generators `y ⊗ z`, written `(y, z)`, with the idempotent of `y` and
the coefficient matrices `TauCeti.TypeDAStructure.boxTypeDACoeff`: `δ¹(y ⊗ z, c₁, …, cₙ)` feeds the
outputs of the operations of `Q` on consecutive, possibly empty, blocks of `c₁, …, cₙ` to the
operations of `P`. It is defined when `dB` is a differential and either `Q` is left bounded, with no
condition on `P`, or the operations of `P` vanish from some arity on, with no condition on `Q`, over
a ring of characteristic two. The tensor product is taken over `R` on all the generator pairs,
including those whose idempotents over `A` do not match, which vanish in the box tensor product over
the idempotents. -/
noncomputable def boxTypeDA (hdB : IsUngradedDGAlgebra dB)
    (hP : Q.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0) :
    TypeDAStructure dC dB ιB (Y × Z) where
  idem p := P.idem p.1
  coeff := P.boxTypeDACoeff Q hdB
  idem_mul_coeff := P.idem_mul_boxTypeDACoeff Q hdB hP
  coeff_mul_idem := P.boxTypeDACoeff_mul_idem Q hdB hP
  stasheff := P.boxTypeDACoeff_stasheff Q hdB hP

@[simp]
theorem boxTypeDA_idem (hdB : IsUngradedDGAlgebra dB)
    (hP : Q.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0) (p : Y × Z) :
    (P.boxTypeDA Q hdB hP).idem p = P.idem p.1 :=
  (rfl)

@[simp]
theorem boxTypeDA_coeff (hdB : IsUngradedDGAlgebra dB)
    (hP : Q.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0) :
    (P.boxTypeDA Q hdB hP).coeff = P.boxTypeDACoeff Q hdB :=
  (rfl)

/-- **The type `D` structure underlying `P ⊠ Q`** is the box tensor product of `P` with the type `D`
structure underlying `Q`: with no input over `C`, every block of a cut is empty. -/
@[simp]
theorem toTypeD_boxTypeDA (hdB : IsUngradedDGAlgebra dB)
    (hP : Q.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0) :
    (P.boxTypeDA Q hdB hP).toTypeD =
      P.boxTypeD Q.toTypeD hdB (hP.imp_left Q.isLeftBounded_iff.mp) := by
  refine TypeDStructure.ext (by ext; simp) (Matrix.ext fun p q => ?_)
  obtain ⟨K, hK⟩ := P.exists_forall_ge_boxTypeDACoeff_eq_sum Q hdB hP 0
  obtain ⟨J, hJ⟩ := P.exists_forall_ge_pathCoeff_eq_zero Q.toTypeD.coeff
    (hP.imp_left fun hQ => Q.toTypeD.isBounded_iff_isNilpotent.mp (Q.isLeftBounded_iff.mp hQ))
  rw [toTypeD_coeff, boxTypeDA_coeff, boxTypeD_coeff, hK (K + J) (Nat.le_add_right _ _),
    P.boxCoeff_eq_sum_pathCoeff Q.toTypeD fun len hlen => hJ len (le_of_add_le_right hlen)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pathCoeff_apply, Matrix.sum_apply, Finset.sum_filter,
    Fintype.sum_eq_single (fun _ => 0) fun x hx =>
      absurd (funext fun t => Subsingleton.elim (α := Fin 1) (x t) 0) hx]
  refine Finset.sum_congr rfl fun w _ => if_congr (by simp) ?_ rfl
  exact congrArg (fun F : Fin k → A => P.coeff k F p.1 q.1) (funext fun t =>
    congrFun (congrFun (Q.blockMatrix_self Fin.elim0 0) _) _)

variable {P Q} in
/-- **`P ⊠ Q` is left bounded** when `P` and `Q` are. -/
theorem IsLeftBounded.boxTypeDA (hP : P.IsLeftBounded) (hQ : Q.IsLeftBounded)
    (hdB : IsUngradedDGAlgebra dB) : (P.boxTypeDA Q hdB (.inl hQ)).IsLeftBounded := by
  rw [isLeftBounded_iff, toTypeD_boxTypeDA]
  exact hP.isBounded_boxTypeD (Q.isLeftBounded_iff.mp hQ) hdB

variable {P Q} in
/-- **One-sided boundedness passes to `P ⊠ Q`.** If each of `P` and `Q` is left bounded unless a
condition `p` holds, then so is `P ⊠ Q`. When `P ⊠ Q` is the second factor of a box tensor product,
`p` says that the operations of the first factor vanish from some arity on. -/
theorem isLeftBounded_boxTypeDA_or {p : Prop} (hP : P.IsLeftBounded ∨ p)
    (hQ : Q.IsLeftBounded ∨ p) (hdB : IsUngradedDGAlgebra dB)
    (h : Q.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0) :
    (P.boxTypeDA Q hdB h).IsLeftBounded ∨ p :=
  (and_or_right.mpr ⟨hP, hQ⟩).imp_left fun hb => hb.1.boxTypeDA hb.2 hdB

/-- **The operations of `P ⊠ Q` vanish from some arity on when those of `P` and `Q` do.** If the
operations of `P` vanish from arity `K` on and those of `Q` from arity `L` on, those of `P ⊠ Q`
vanish beyond arity `K * L`: a cut of `c₁, …, cₙ` into fewer than `K` blocks has a block of length
at least `L` once `n > K * L`. So `P ⊠ Q` can in turn be paired with type `D` structures and with
type `DA` bimodules. -/
theorem boxTypeDACoeff_eq_zero_of_mul_lt (hdB : IsUngradedDGAlgebra dB) {K L : ℕ}
    (hK : ∀ k, K ≤ k → P.coeff k = 0) (hL : ∀ l, L ≤ l → Q.coeff l = 0) {n : ℕ}
    (hn : K * L < n) : P.boxTypeDACoeff Q hdB n = 0 := by
  refine MultilinearMap.ext fun c => Matrix.ext fun p q => ?_
  rw [P.boxTypeDACoeff_eq_sum Q hdB hK, zero_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k hk => Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero
    fun w _ => ?_
  split_ifs with hx
  swap
  · rfl
  -- Some block of the cut carries no operation of `Q`: it is decreasing or of length `≥ L`.
  obtain ⟨t, ht⟩ := Q.exists_blockMatrix_apply_eq_zero hL c hx.1 hx.2.1
    ((Nat.mul_le_mul_right L (Finset.mem_range.mp hk).le).trans_lt hn)
  rw [(P.coeff k).map_coord_zero t (by rw [ht, Matrix.zero_apply]), Matrix.zero_apply]

/-- The operations of `P ⊠ Q` vanish from some arity on when those of `P` and `Q` do, so that
`P ⊠ Q` can be paired again. -/
theorem exists_forall_ge_boxTypeDA_coeff_eq_zero (hdB : IsUngradedDGAlgebra dB)
    (h : Q.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0)
    (hP : ∃ K, ∀ k, K ≤ k → P.coeff k = 0) (hQ : ∃ L, ∀ l, L ≤ l → Q.coeff l = 0) :
    ∃ K, ∀ k, K ≤ k → (P.boxTypeDA Q hdB h).coeff k = 0 :=
  let ⟨K, hK⟩ := hP
  let ⟨L, hL⟩ := hQ
  ⟨K * L + 1, fun k hk => by
    rw [boxTypeDA_coeff, P.boxTypeDACoeff_eq_zero_of_mul_lt Q hdB hK hL (by omega)]⟩

/-- If the conditions that the operations of `P` and of `Q` vanish from some arity on both have the
alternative `p`, so does that for `P ⊠ Q`. When `P ⊠ Q` is the first factor of a box tensor product,
`p` says that the second factor is bounded. -/
theorem or_exists_forall_ge_boxTypeDA_coeff_eq_zero {p : Prop} (hdB : IsUngradedDGAlgebra dB)
    (h : Q.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0)
    (hP : p ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0) (hQ : p ∨ ∃ L, ∀ l, L ≤ l → Q.coeff l = 0) :
    p ∨ ∃ K, ∀ k, K ≤ k → (P.boxTypeDA Q hdB h).coeff k = 0 :=
  (or_and_left.mpr ⟨hP, hQ⟩).imp_right fun hb =>
    P.exists_forall_ge_boxTypeDA_coeff_eq_zero Q hdB h hb.1 hb.2

/-! ### Box tensor products with a bimodule whose operations do not lower a level -/

section Level

variable (hdB : IsUngradedDGAlgebra dB) {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
  [DecidableEq W] {D : TypeDAStructure dC dA ιA V}

variable {α : Type*} [LinearOrder α] (ℓ : V → α)
  (hD : ∀ n c v v', ℓ v' < ℓ v → D.coeff n c v v' = 0)
include hD

/-- **`P ⊠ D` does not lower a level that `D` does not lower.** Let `D` be left bounded or the
operations of `P` vanish from some arity on. If the coefficients of `D` vanish from generators of
higher level `ℓ` to generators of lower level, so do those of `P ⊠ D`, from `(y, v)` to `(y', v')`
with `ℓ v' < ℓ v`. -/
theorem boxTypeDACoeff_eq_zero_of_lt (hP : D.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0)
    (n : ℕ) (c : Fin n → C) {p q : Y × V} (h : ℓ q.2 < ℓ p.2) :
    P.boxTypeDACoeff D hdB n c p q = 0 := by
  rw [boxTypeDACoeff_apply, D.typeABoxAct_apply_eq_zero_of_lt _ ℓ hD
    (hP.imp_right (P.exists_forall_ge_boxModule_act_eq_zero _)) n c _ q.2 fun z hz => ?_,
    Pi.zero_apply]
  -- The unit row at `p` is supported only at `p.2`.
  obtain ⟨y', hy'⟩ := Function.ne_iff.1 hz
  obtain rfl : (y', z) = p := by
    by_contra hp
    exact hy' (Pi.single_eq_of_ne hp _)
  exact h

/-- **`P ⊠ D` on an interval of levels.** Let `D` and `D'` be type `DA` bimodules, each left bounded
unless the operations of `P` vanish from some arity on. Let `e : W → V` be injective, with the
coefficients of `D'` on `W` those of `D` between the images of `e`, and let `u` and `u'` be
generators of `D'` such that every generator of `D` whose level lies between those of `e u` and
`e u'` is in the image of `e`. Then the coefficient of `P ⊠ D` from `(y, e u)` to `(y', e u')` is
that of `P ⊠ D'` from `(y, u)` to `(y', u')`: the paths of generators of `D` along which the level
weakly increases stay in the image of `e`, and the others contribute nothing. -/
theorem boxTypeDACoeff_eq_boxTypeDACoeff_of_restrict {D' : TypeDAStructure dC dA ιA W}
    (hP : D.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0)
    (hP' : D'.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0)
    {e : W → V} (he : Function.Injective e)
    (hDD' : ∀ n c u u', D.coeff n c (e u) (e u') = D'.coeff n c u u') (n : ℕ) (c : Fin n → C)
    (y y' : Y) (u u' : W) (hconv : ∀ v, ℓ (e u) ≤ ℓ v → ℓ v ≤ ℓ (e u') → v ∈ Set.range e) :
    P.boxTypeDACoeff D hdB n c (y, e u) (y', e u') =
      P.boxTypeDACoeff D' hdB n c (y, u) (y', u') := by
  rw [boxTypeDACoeff_apply, boxTypeDACoeff_apply, D.typeABoxAct_apply_eq_of_restrict _ ℓ hD
    (hP.imp_right (P.exists_forall_ge_boxModule_act_eq_zero _))
    (hP'.imp_right (P.exists_forall_ge_boxModule_act_eq_zero _)) he hDD' n c _ u'
      fun z v hz h₀ h₁ => ?_]
  · -- The unit row at `(y, e u)` restricts along `e` to the unit row at `(y, u)`.
    have hφ : (fun z y'' => Pi.single (M := fun _ : Y × V => B) (y, e u) 1 (y'', z)) ∘ e =
        fun z y'' => Pi.single (M := fun _ : Y × W => B) (y, u) 1 (y'', z) := by
      funext z y''
      simp only [Function.comp_apply, Pi.single_apply, Prod.mk.injEq, he.eq_iff]
    rw [hφ]
  -- The unit row at `(y, e u)` is supported only at `e u`.
  obtain ⟨y'', hy''⟩ := Function.ne_iff.1 hz
  obtain ⟨-, rfl⟩ : (y'', z) = (y, e u) := by
    by_contra hp
    exact hy'' (Pi.single_eq_of_ne hp _)
  exact hconv v h₀ h₁

end Level

/-! ### Restricting the factors to generators closed under the operations -/

section Restrict

/-- **Restricting `P` restricts `P ⊠ Q`.** Let `Q` be left bounded or the operations of `P` vanish
from some arity on. If the generators of `P` satisfying `r` are closed under its operations, the
coefficients of the box tensor product of the restriction of `P` to them with `Q` are those of
`P ⊠ Q`. -/
theorem boxTypeDACoeff_restrict_left {r : Y → Prop} [DecidablePred r]
    (hr : ∀ n a y y', r y → ¬r y' → P.coeff n a y y' = 0) (hdB : IsUngradedDGAlgebra dB)
    (hP : Q.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0) (n : ℕ) (c : Fin n → C)
    (y y' : {y // r y}) (z z' : Z) :
    (P.restrict r hr).boxTypeDACoeff Q hdB n c (y, z) (y', z') =
      P.boxTypeDACoeff Q hdB n c (y, z) (y', z') := by
  have hP' : Q.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → (P.restrict r hr).coeff k = 0 :=
    hP.imp_right fun ⟨K, hK⟩ => ⟨K, fun k hk => MultilinearMap.ext fun a =>
      Matrix.ext fun y y' => by
        rw [restrict_coeff, hK k hk, zero_apply, Matrix.zero_apply, zero_apply, Matrix.zero_apply]⟩
  obtain ⟨K₁, hK₁⟩ := P.exists_forall_ge_boxTypeDACoeff_eq_sum Q hdB hP n
  obtain ⟨K₂, hK₂⟩ := (P.restrict r hr).exists_forall_ge_boxTypeDACoeff_eq_sum Q hdB hP' n
  rw [hK₁ (max K₁ K₂) (le_max_left _ _), hK₂ (max K₁ K₂) (le_max_right _ _)]
  simp only [restrict_coeff]

/-- **Restricting `Q` restricts `P ⊠ Q`.** Let `Q` be left bounded or the operations of `P` vanish
from some arity on. If the generators of `Q` satisfying `r` are closed under its operations, the
coefficients of the box tensor product of `P` with the restriction of `Q` to them are those of
`P ⊠ Q`: the paths of generators of `Q` which leave them do not come back. -/
theorem boxTypeDACoeff_restrict_right {r : Z → Prop} [DecidablePred r]
    (hr : ∀ n c z z', r z → ¬r z' → Q.coeff n c z z' = 0) (hdB : IsUngradedDGAlgebra dB)
    (hP : Q.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0) (n : ℕ) (c : Fin n → C)
    (y y' : Y) (z z' : {z // r z}) :
    P.boxTypeDACoeff (Q.restrict r hr) hdB n c (y, z) (y', z') =
      P.boxTypeDACoeff Q hdB n c (y, z) (y', z') := by
  -- The operations of `Q` do not lower the level which is `true` where `r` holds.
  refine (P.boxTypeDACoeff_eq_boxTypeDACoeff_of_restrict hdB (fun z => decide (r z))
    (fun n c v v' h => ?_) hP (hP.imp_left fun h => h.restrict hr) Subtype.val_injective
    (fun n c u u' => (Q.restrict_coeff n c u u').symm) n c y y' z z' fun v hv _ => ?_).symm
  · rw [Bool.lt_iff, decide_eq_false_iff_not, decide_eq_true_iff] at h
    exact hr n c v v' h.2 h.1
  · exact ⟨⟨v, by simpa [Bool.le_iff_imp, z.property] using hv⟩, rfl⟩

end Restrict

/-! ### Compatibility with the right idempotents of `Q` -/

section RightIdem

variable {U : Type*} {ιC : U → C} {idemC : Z → U}

omit [DecidableEq Y] [DecidableEq Z] [CharP R 2] in
/-- One term of the coefficient of `δ_{n+1}(c₁, …, cₙ₊₁)` of `P ⊠ Q` from `(y, z)` to `(y', z')`,
along a cut `x` of the inputs and a path `w` of generators of `Q` from `z` to `z'`, does not change
when `cₙ₊₁` is replaced by `cₙ₊₁ * ιC (idemC z')`. If the cut has a decreasing step, both terms
vanish. Otherwise `cₙ₊₁` lies in exactly one block `l`, which ends at `n + 1`, and the blocks after
it are empty. If their path keeps the right idempotent `idemC z'`, the entry of block `l` does not
see the change; if not, one of them is a coefficient of `δ¹₁` of `Q` between generators with
different right idempotents, and both terms vanish. -/
private theorem coeff_blockMatrix_update_last_mul (hQ : Q.IsRightIdemCompatible ιC idemC) {n k : ℕ}
    (c : Fin (n + 1) → C) {x : Fin (k + 1) → Fin (n + 2)} {w : Fin (k + 1) → Z} {z' : Z}
    (hx0 : x 0 = 0) (hxl : x (Fin.last k) = Fin.last (n + 1)) (hw : w (Fin.last k) = z')
    (y y' : Y) :
    P.coeff k (fun t => Q.blockMatrix (Function.update c (Fin.last n)
        (c (Fin.last n) * ιC (idemC z'))) (x t.castSucc) (x t.succ) (w t.castSucc) (w t.succ))
        y y' =
      P.coeff k (fun t => Q.blockMatrix c (x t.castSucc) (x t.succ) (w t.castSucc) (w t.succ))
        y y' := by
  by_cases hdec : ∃ l : Fin k, x l.succ < x l.castSucc
  · obtain ⟨l, hl⟩ := hdec
    rw [(P.coeff k).map_coord_zero l (by rw [Q.blockMatrix_apply_of_lt _ hl, Matrix.zero_apply]),
      (P.coeff k).map_coord_zero l (by rw [Q.blockMatrix_apply_of_lt _ hl, Matrix.zero_apply])]
  push Not at hdec
  have hmono : Monotone x := Fin.monotone_iff_le_succ.mpr hdec
  -- The input `cₙ₊₁` lies in exactly one block `l`, which ends at `n + 1`.
  obtain ⟨l, hl⟩ := Fin.exists_castSucc_le_and_lt_succ (fun t => (x t : ℕ)) (c := n)
    (by simp [hx0]) (by simp [hxl])
  have hxl' : x l.succ = Fin.last (n + 1) := Fin.ext (by have := (x l.succ).isLt; simp; omega)
  have hmono' : Monotone fun t => (x t : ℕ) := Fin.monotone_iff_le_succ.mpr hdec
  have hother (t : Fin k) (ht : t ≠ l) :
      Q.blockMatrix (Function.update c (Fin.last n) (c (Fin.last n) * ιC (idemC z')))
        (x t.castSucc) (x t.succ) = Q.blockMatrix c (x t.castSucc) (x t.succ) :=
    Q.blockMatrix_update_of_not_le_lt c _ fun h => ht (hmono'.eq_of_castSucc_le_and_lt_succ h hl)
  by_cases hidem : idemC (w l.succ) = idemC z'
  · refine congrFun (congrFun (congrArg _ (funext fun t => ?_)) y) y'
    rcases eq_or_ne t l with rfl | ht
    · rw [hxl', ← hidem]
      exact Q.blockMatrix_update_last_mul_apply hQ c _ _ _
    · rw [hother t ht]
  -- Some empty block after `l` changes the right idempotent, and both terms vanish there.
  obtain ⟨t, hlt, -, ht⟩ := Fin.exists_le_castSucc_and_succ_le_and_ne (idemC ∘ w)
    (Fin.le_last l.succ) (by simpa [hw] using hidem)
  have hxt (s : Fin (k + 1)) (hs : l.succ ≤ s) : x s = Fin.last (n + 1) :=
    Fin.last_le_iff.mp (hxl' ▸ hmono hs)
  have htl : t ≠ l := fun h => by subst h; exact absurd hlt (by simp [Fin.le_def])
  have hzero : Q.blockMatrix c (x t.castSucc) (x t.succ) (w t.castSucc) (w t.succ) = 0 := by
    rw [hxt _ hlt, hxt _ (hlt.trans (Fin.castSucc_le_succ t))]
    exact Q.blockMatrix_self_apply_eq_zero hQ c _ ht
  rw [(P.coeff k).map_coord_zero t (by rw [hother t htl]; exact hzero),
    (P.coeff k).map_coord_zero t hzero]

variable {Q} in
/-- **`P ⊠ Q` is compatible with the right idempotents of `Q`.** If `Q` is compatible with right
idempotents `idemC`, so is `P ⊠ Q`, with the right idempotent `idemC z` at the generator
`(y, z)`. -/
theorem IsRightIdemCompatible.boxTypeDA (hQ : Q.IsRightIdemCompatible ιC idemC)
    (hdB : IsUngradedDGAlgebra dB)
    (hP : Q.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0) :
    (P.boxTypeDA Q hdB hP).IsRightIdemCompatible ιC fun p => idemC p.2 where
  coeff_zero_eq_zero c p q hpq := by
    obtain ⟨K, hK⟩ := P.exists_forall_ge_boxTypeDACoeff_eq_sum Q hdB hP 0
    rw [boxTypeDA_coeff, hK K le_rfl]
    refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero
      fun w _ => ite_eq_right_iff.mpr fun hx => ?_
    -- Some step of the path of generators changes the right idempotent; its block is empty.
    obtain ⟨t, -, -, ht⟩ := Fin.exists_le_castSucc_and_succ_le_and_ne (idemC ∘ w)
      (Fin.zero_le (Fin.last k)) (by simpa [hx.2.2.1, hx.2.2.2] using hpq)
    have hxt : x t.succ = x t.castSucc :=
      Fin.ext (by have := (x t.succ).isLt; have := (x t.castSucc).isLt; omega)
    rw [(P.coeff k).map_coord_zero t (by rw [hxt, Q.blockMatrix_self_apply_eq_zero hQ c _ ht]),
      Matrix.zero_apply]
  coeff_update_last_mul n c p q := by
    obtain ⟨K, hK⟩ := P.exists_forall_ge_boxTypeDACoeff_eq_sum Q hdB hP (n + 1)
    rw [boxTypeDA_coeff, hK K le_rfl, hK K le_rfl]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl
      fun w _ => ?_
    split_ifs with hx
    · exact P.coeff_blockMatrix_update_last_mul Q hQ c hx.1 hx.2.1 hx.2.2.2 _ _
    · rfl

end RightIdem

variable {M : Type*} [AddCommGroup M] [Module R M] [Module Bᵐᵒᵖ M] [SMulCommClass R Bᵐᵒᵖ M]
  [IsScalarTower R Bᵐᵒᵖ M] {dM : M →ₗ[R] M}

/-- **Associativity of the box tensor product**, `(M ⊠ P) ⊠ Q = M ⊠ (P ⊠ Q)`, for a differential
right `B`-module `M` and type `DA` bimodules `^B P_A` and `^A Q_C`, with `Q` left bounded or the
operations of `P` vanishing from some arity on: the operations of the type `A` module `(M ⊠ P) ⊠ Q`
are those of `M ⊠ (P ⊠ Q)`, under the identification of the row vectors `Z → Y → M` with the row
vectors `Y × Z → M`. -/
theorem typeABoxModule_boxModule_act_apply (hdB : IsUngradedDGAlgebra dB)
    (hM : IsUngradedDGRightModule dB dM)
    (hP : Q.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0) (n : ℕ)
    (c : Fin n → C) (ψ : Z → Y → M) (z : Z) (y : Y) :
    (Q.typeABoxModule (P.boxModule hM)
        (hP.imp_right (P.exists_forall_ge_boxModule_act_eq_zero hM))).act n c ψ z y =
      ((P.boxTypeDA Q hdB hP).boxModule hM).act n c (fun p => ψ p.2 p.1) (y, z) := by
  rw [typeABoxModule_act, P.typeABoxAct_boxModule_apply Q hdB hM hP, boxModule_act_apply,
    Pi.add_apply, boxTypeDA_coeff]
  congr 1
  split_ifs <;> simp only [Pi.zero_apply]

end Bimodule

/-! ### Associativity with type `D` structures -/

section TypeDAssociativity

variable {U : Type*} {ιC : U → C} {X : Type*} [Fintype X] [DecidableEq X]
  (N : TypeDStructure dC ιC X) {M : Type*} [AddCommGroup M] [Module R M] [Module Bᵐᵒᵖ M]
  [SMulCommClass R Bᵐᵒᵖ M] [IsScalarTower R Bᵐᵒᵖ M] {dM : M →ₗ[R] M}

/-- **Associativity `(M ⊠ (P ⊠ Q)) ⊠ N = ((M ⊠ P) ⊠ Q) ⊠ N`.** For a differential right `B`-module
`M`, type `DA` bimodules `^B P_A` and `^A Q_C`, with `Q` left bounded or the operations of `P`
vanishing from some arity on, and a type `D` structure `N` over `C`, the box tensor differential of
the type `A` module `M ⊠ (P ⊠ Q)` with `N` is that of `(M ⊠ P) ⊠ Q` with `N`, under the
identification of the row vectors `X → Y × Z → M` with the row vectors `X → Z → Y → M`. The
operations of the two matrix modules along `δ` correspond under this identification, so their sums
do too, finite or not. -/
theorem typeABoxDifferential_boxModule_boxTypeDA (hdB : IsUngradedDGAlgebra dB)
    (hM : IsUngradedDGRightModule dB dM)
    (hP : Q.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0)
    (φ : X → Y × Z → M) (x : X) (y : Y) (z : Z) :
    N.typeABoxDifferential ((P.boxTypeDA Q hdB hP).boxModule hM) φ x (y, z) =
      N.typeABoxDifferential (Q.typeABoxModule (P.boxModule hM)
        (hP.imp_right (P.exists_forall_ge_boxModule_act_eq_zero hM)))
          (fun u z y => φ u (y, z)) x z y := by
  -- The identification of the row vectors, `ψ ↦ fun u (y, z) => ψ u z y`; `he` and `he'` unfold
  -- it and its inverse.
  let e : (X → Z → Y → M) ≃ₗ[R] X → Y × Z → M :=
    LinearEquiv.piCongrRight fun _ => (LinearEquiv.curryProdComm R M Z Y).symm
  have he (ψ : X → Z → Y → M) (u : X) (p : Y × Z) : e ψ u p = ψ u p.2 p.1 := by
    simp [e]
  have he' (ψ : X → Y × Z → M) : e.symm ψ = fun u z y => ψ u (y, z) := by
    ext
    simp [e]
  have hact (n : ℕ) : ((P.boxTypeDA Q hdB hP).boxModule hM).matrixAct X n (fun _ => N.coeff) =
      LinearEquiv.arrowCongr e e ((Q.typeABoxModule (P.boxModule hM)
        (hP.imp_right (P.exists_forall_ge_boxModule_act_eq_zero hM))).matrixAct X n
          fun _ => N.coeff) := by
    refine LinearMap.ext fun ψ => funext fun u => funext fun p => ?_
    rw [LinearEquiv.arrowCongr_apply, he, he', UngradedAInfinityRightModule.matrixAct_apply,
      UngradedAInfinityRightModule.matrixAct_apply]
    simp only [Finset.sum_apply]
    refine Finset.sum_congr rfl fun w _ => ?_
    split_ifs
    · rw [P.typeABoxModule_boxModule_act_apply Q hdB hM hP]
    · simp only [Pi.zero_apply]
  have key : N.typeABoxDifferential ((P.boxTypeDA Q hdB hP).boxModule hM) =
      LinearEquiv.arrowCongr e e (N.typeABoxDifferential (Q.typeABoxModule (P.boxModule hM)
        (hP.imp_right (P.exists_forall_ge_boxModule_act_eq_zero hM)))) := by
    simp only [TypeDStructure.typeABoxDifferential_def]
    exact UngradedAInfinityRightModule.twistedDifferential_eq_arrowCongr _ _ e
      (by simpa only [UngradedAInfinityRightModule.matrix_act] using hact)
  rw [key, LinearEquiv.arrowCongr_apply, he, he']

/-- **Associativity `(P ⊠ Q) ⊠ N = P ⊠ (Q ⊠ N)`.** Let `^B P_A` and `^A Q_C` be type `DA`
bimodules and `N` a type `D` structure over `C`. Suppose that each pair of factors satisfies a
one-sided boundedness condition: `Q` is left bounded or the operations of `P` vanish from some arity
on; `N` is bounded or the operations of `P` vanish from some arity on; and `N` is bounded or the
operations of `Q` vanish from some arity on. Then the coefficient of the type `D` structure
`(P ⊠ Q) ⊠ N` from `(y ⊗ z) ⊗ x` to `(y' ⊗ z') ⊗ x'` is that of `P ⊠ (Q ⊠ N)` from `y ⊗ (z ⊗ x)` to
`y' ⊗ (z' ⊗ x')`. -/
theorem boxCoeff_boxTypeDA (hdA : IsUngradedDGAlgebra dA) (hdB : IsUngradedDGAlgebra dB)
    (hPQ : Q.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0)
    (hPN : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0)
    (hQN : N.IsBounded ∨ ∃ L, ∀ l, L ≤ l → Q.coeff l = 0) (y y' : Y) (z z' : Z) (x x' : X) :
    (P.boxTypeDA Q hdB hPQ).boxCoeff N ((y, z), x) ((y', z'), x') =
      P.boxCoeff (Q.boxTypeD N hdA hQN) (y, (z, x)) (y', (z', x')) := by
  have hB := hdB.isUngradedDGRightModule
  -- Both coefficients are read off the box tensor differential of `B` on the unit rows.
  have h₁ := congrFun (congrFun ((P.boxTypeDA Q hdB hPQ).typeABoxDifferential_boxModule_single
    N hdB (P.or_exists_forall_ge_boxTypeDA_coeff_eq_zero Q hdB hPQ hPN hQN) ((y, z), x)) x')
      (y', z')
  have h₂ := congrFun (congrFun (P.typeABoxDifferential_boxModule_single
    (Q.boxTypeD N hdA hQN) hdB (isBounded_boxTypeD_or hPQ hPN hdA hQN) (y, (z, x))) (z', x')) y'
  have hPM := P.exists_forall_ge_boxModule_act_eq_zero hB
  rw [← h₁, ← h₂, P.typeABoxDifferential_boxModule_boxTypeDA Q N hdB hB hPQ,
    Q.typeABoxDifferential_typeABoxModule N (P.boxModule hB) hdA (hPQ.imp_right hPM)
      (hPN.imp_right hPM) hQN]
  -- The two unit rows agree once the generators are regrouped.
  have he : (fun (q : Z × X) (u : Y) =>
      Pi.single (M := fun _ : (Y × Z) × X => B) ((y, z), x) 1 ((u, q.1), q.2)) =
      fun q u => Pi.single (M := fun _ : Y × (Z × X) => B) (y, (z, x)) 1 (u, q) := by
    funext q u
    simp only [Pi.single_apply, Prod.ext_iff, and_assoc]
  rw [he]

end TypeDAssociativity

end TypeDAStructure

end TauCeti
