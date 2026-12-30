/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.TypeDA.LeftBounded
import TauCeti.Data.Fin.Crossing
import TauCeti.Data.Fin.SuccAbove
import TauCeti.Data.Fin.Tuple.Basic
import TauCeti.Data.Matrix.Update
import TauCeti.LinearAlgebra.Multilinear.Family

/-!
# The box tensor product of a type `A` module with a type `DA` bimodule

Gluing a bordered three-manifold with one boundary component to one with two boundary components
gives a bordered three-manifold whose type `A` module is the box tensor product `M ⊠_I P`, over the
ring of idempotents of `B`, of the type `A` module `M` of the first with the type `DA` bimodule `P`
of the second. This file constructs the ambient tensor product `M ⊠ P`, over the ground ring `R`,
for an `A∞` right module `M` over `(B, dB)` and a type `DA` bimodule `P = ^B P_A`
(`TauCeti.TypeDAStructure`), over a ring of characteristic two, when one of the two is bounded:
either `P` is left bounded (`TauCeti.TypeDAStructure.IsLeftBounded`), with no condition on `M`, or
the operations of `M` vanish from some arity on, with no condition on `P`. For a differential module
`M` this is `TauCeti.TypeDAStructure.boxModule`.

As in `TauCeti.LowDimTopology.Bordered.TypeDA.Basic`, the tensor product in `M ⊠ P` is taken over
`R` on the generators of `P`. When moreover `M` is strictly unital for the units `ιB` of `B` and the
idempotents `ιB s` are cycles, `M ⊠_I P` is the restriction of `M ⊠ P` to a submodule,
`TauCeti.TypeDAStructure.typeABoxTensorModule` in
`TauCeti.LowDimTopology.Bordered.TypeA.BoxTypeDA.Tensor.Basic`.

In a basis `Y` of generators of `P`, the elements of `M ⊠ P` are the row vectors `ψ : Y → M`,
standing for `∑ y, ψ y ⊗ y`. The operation `m_{n+1}(ψ, a₁, …, aₙ)` of `M ⊠ P` cuts `a₁, …, aₙ`
into `k` consecutive, possibly empty, blocks, feeds each block to the operations `δ¹` of `P`, and
the resulting `k` coefficient matrices to the operation `m_{k+1}` of `M`:

`m_{n+1}(ψ, a₁, …, aₙ) = ∑_k ∑_{0 = x₀ ≤ x₁ ≤ ⋯ ≤ x_k = n}`
`  m_{k+1}(ψ, δ(a_{x₀+1}, …, a_{x₁}), …, δ(a_{x_{k-1}+1}, …, a_{x_k}))`,

where `m_{k+1}` is the operation of the matrix module of `M`
(`TauCeti.UngradedAInfinityRightModule.matrix`) over `Matrix Y Y B`. Empty blocks contribute the
coefficient matrix `δ₀` of `δ¹₁`, which may appear any number of times. If the operations of `M`
vanish from some arity on, so do the terms of the sum. If instead `P` is left bounded, say the
iterate of `δ¹₁` of length `K` vanishes, then so do the terms with `k ≥ (n + 1) K`: a cut of
`a₁, …, aₙ` into that many blocks has `K` consecutive empty ones
(`TauCeti.TypeDAStructure.IsLeftBounded.exists_ungradedMatrixAct_blockMatrix_eq_zero`). This bound
depends on `n`, so the operations of `M ⊠ P` are then finite sums, one arity at a time
(`TauCeti.TypeDAStructure.exists_forall_ge_typeABoxAct_apply`).

The cuts are the paths from `0` to `n` along the **block matrix** of `a₁, …, aₙ`
(`TauCeti.TypeDAStructure.blockMatrix`), indexed by `0, …, n`, whose entry from `x` to `x' ≥ x` is
the coefficient matrix of the block `a_{x+1}, …, a_{x'}`. So `m_{n+1}(ψ, a)` is the component at
`n` of the differential of the matrix module over `0, …, n` twisted by the block matrix, applied to
`ψ` placed at `0` (`TauCeti.TypeDAStructure.typeABoxAct_apply_eq_twistedDifferential`). This is how
the `A∞` relations are proved, with no bookkeeping of cuts:

* the composite terms of the relation of length `n` are the component at `n` of the square of the
  twisted differential, since composing the operations on `a₁, …, aᵢ` and on `aᵢ₊₁, …, aₙ` is
  passing through `i` along the paths from `0` to `n`;
* the square of a twisted differential inserts the curvature `d Γ + Γ * Γ` of the block matrix `Γ`
  once (`TauCeti.UngradedAInfinityRightModule.twistedDifferential_twistedDifferential_eq_sum`);
* the entry of `Γ * Γ` from `x` to `x'` cuts the block between them in two, so by the structure
  relations of `P` the curvature is the matrix of the differential and product terms of the blocks;
* inserting these once gives the differential and product terms of the relation: a product
  `aᵢ aᵢ₊₁` inside a block is a product in the contracted tuple, along a path that does not stop
  at `i + 1`.

If `P` is compatible with right idempotents `idemA`
(`TauCeti.TypeDAStructure.IsRightIdemCompatible`), the entries of the block matrix see them: an
empty block, a coefficient of `δ¹₁`, vanishes between generators with different right idempotents
(`TauCeti.TypeDAStructure.blockMatrix_self_apply_eq_zero`), and the entry to `y'` of a block ending
at the last input `aₙ` only sees its summand `aₙ * ιA (idemA y')`
(`TauCeti.TypeDAStructure.blockMatrix_update_last_mul_apply`).

If `M` is strictly unital for the units `ιB` of `B` and `P` is strictly unital for the idempotents
`ιA` of `A` (`TauCeti.TypeDAStructure.IsStrictlyUnital`), then so is `M ⊠ P`
(`TauCeti.TypeDAStructure.isStrictlyUnital_typeABoxModule`): a block of length at least two through
an idempotent input has vanishing coefficient matrix, and the block of an idempotent input alone has
only units and zeros as entries, which kill the higher operations of the matrix module of `M`. For
the same reason only the cut of `ιA s` into a single block contributes to `m₂(ψ, ιA s)`
(`TauCeti.TypeDAStructure.typeABoxAct_one_idem_apply`).

The operations of `M ⊠ D` for a bimodule `D` whose coefficients never lower a level on its
generators, such as a mapping cone, are studied in
`TauCeti.LowDimTopology.Bordered.TypeA.BoxTypeDA.Level`.

## Main definitions

* `TauCeti.TypeDAStructure.blockMatrix`: the block matrix of a tuple of inputs.
* `TauCeti.TypeDAStructure.cutSum`: the sum of a multilinear map over the cuts of the inputs into a
  given number of blocks.
* `TauCeti.TypeDAStructure.typeABoxAct`: the operations of `M ⊠ P`.
* `TauCeti.TypeDAStructure.typeABoxModule`: the `A∞` module `M ⊠ P`.

## Main results

* `TauCeti.TypeDAStructure.IsLeftBounded.exists_ungradedMatrixAct_blockMatrix_eq_zero`: for a left
  bounded `P` and each number of inputs, the iterated operations of `P` vanish from some length on,
  also as path sums over the pairs of a generator and a cut point
  (`TauCeti.TypeDAStructure.IsLeftBounded.exists_ungradedMatrixAct_prod_blockMatrix_eq_zero`);
  so do the sums over cuts
  (`TauCeti.TypeDAStructure.IsLeftBounded.exists_cutSum_ungradedMatrixAct_eq_zero`).
* `TauCeti.TypeDAStructure.IsLeftBounded.isNilpotent_map_ι_blockMatrix`: the block matrix of a
  left bounded bimodule is nilpotent over the tensor algebra.
* `TauCeti.TypeDAStructure.typeABoxAct_apply` and
  `TauCeti.TypeDAStructure.exists_forall_ge_typeABoxAct_apply`: the operations of `M ⊠ P` as sums
  over cuts, for a bounded `M` and under either hypothesis.
* `TauCeti.TypeDAStructure.typeABoxAct_apply_eq_twistedDifferential`: the operations of `M ⊠ P` as
  a twisted differential along the block matrix.
* `TauCeti.TypeDAStructure.twistedDifferential_blockMatrix_single_zero_apply` and
  `TauCeti.TypeDAStructure.twistedDifferential_blockMatrix_single_apply_last`: its components at
  the intermediate points `j` are the operations on the first `j` inputs, and those starting at `j`
  are the operations on the last `n - j` inputs.
* `TauCeti.TypeDAStructure.apply_blockMatrix_eq_zero_of_not_monotone`: a path along the block
  matrix with a decreasing step contributes nothing.
* `TauCeti.TypeDAStructure.blockMatrix_mul_blockMatrix_apply_of_le`: products of block matrices
  are the composite terms of the structure relations of `P`.
* `TauCeti.TypeDAStructure.blockMatrix_self_apply_eq_zero` and
  `TauCeti.TypeDAStructure.blockMatrix_update_last_mul_apply`: the block matrix of a bimodule
  compatible with right idempotents.
* `TauCeti.TypeDAStructure.typeABoxModule_toUngradedAInfinityRightModule`: for a differential module
  `M`, `M ⊠ P` is `TauCeti.TypeDAStructure.boxModule`.
* `TauCeti.TypeDAStructure.isStrictlyUnital_typeABoxModule`: `M ⊠ P` is strictly unital.
* `TauCeti.TypeDAStructure.typeABoxAct_one_idem_apply`: the operation `m₂(·, ιA s)` of `M ⊠ P`.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bimodules in bordered Heegaard Floer homology*,
  Geom. Topol. **19** (2015), 525–724, [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), §2.3
  (box tensor products of type `A` modules with type `DA` bimodules, and their boundedness
  hypotheses).
-/

public section

open Finset MulOpposite

namespace TauCeti

namespace TypeDAStructure

variable {R A B : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {S : Type*} {ιB : S → B} {Y : Type*} [Fintype Y]
  (P : TypeDAStructure dA dB ιB Y)

/-- The **block matrix** of a tuple `a₁, …, aₙ`: the matrix indexed by `0, …, n` whose entry
from `x` to `x' ≥ x` is the coefficient matrix `δ_{x' - x}(a_{x+1}, …, a_{x'})` of the block of
inputs between `x` and `x'`, and whose entries below the diagonal vanish. A path from `0` to `n`
along its nonzero entries cuts `a₁, …, aₙ` into consecutive, possibly empty, blocks. -/
noncomputable def blockMatrix {n : ℕ} (a : Fin n → A) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) (Matrix Y Y B) := fun x x' =>
  if h : (x : ℕ) ≤ x' then
    P.coeff ((x' : ℕ) - x) fun l => a ⟨x + l, by have := x'.isLt; have := l.isLt; omega⟩
  else 0

/-- The entries of the block matrix: coefficient matrices of blocks on and above the diagonal,
zero below it. -/
theorem blockMatrix_apply {n : ℕ} (a : Fin n → A) (x x' : Fin (n + 1)) :
    P.blockMatrix a x x' = if h : (x : ℕ) ≤ x' then
      P.coeff ((x' : ℕ) - x) (fun l => a ⟨x + l, by have := x'.isLt; have := l.isLt; omega⟩)
    else 0 :=
  (rfl)

/-- The entries of the block matrix below the diagonal vanish. -/
theorem blockMatrix_apply_of_lt {n : ℕ} (a : Fin n → A) {x x' : Fin (n + 1)} (h : x' < x) :
    P.blockMatrix a x x' = 0 :=
  dite_eq_right (not_le.mpr h)

/-- The entry of the block matrix from `x` to `x' ≥ x` is the coefficient matrix of the block of
inputs between `x` and `x'`. -/
theorem blockMatrix_apply_of_le {n : ℕ} (a : Fin n → A) {x x' : Fin (n + 1)} (h : (x : ℕ) ≤ x') :
    P.blockMatrix a x x' =
      P.coeff ((x' : ℕ) - x) (fun l => a ⟨x + l, by have := x'.isLt; have := l.isLt; omega⟩) :=
  dite_eq_left h

/-- **Windows of the block matrix.** The entry of the block matrix of `a₁, …, aₙ` from `s + u` to
`s + u'` is the entry from `u` to `u'` of the block matrix of the window `a_{s+1}, …, a_{s+m}`. -/
theorem blockMatrix_apply_add {n m : ℕ} (a : Fin n → A) {s : ℕ} (hs : s + m ≤ n)
    (u u' : Fin (m + 1)) :
    P.blockMatrix a ⟨s + u, by omega⟩ ⟨s + u', by omega⟩ =
      P.blockMatrix (fun l : Fin m => a ⟨s + l, by omega⟩) u u' := by
  by_cases h : (u : ℕ) ≤ u'
  · rw [P.blockMatrix_apply_of_le a (by simpa using h), P.blockMatrix_apply_of_le _ h]
    exact P.coeff_congr (by simp; omega) fun l => congrArg a (Fin.ext (by simp; omega))
  · rw [P.blockMatrix_apply_of_lt a (Fin.lt_def.mpr (by simp; omega)),
      P.blockMatrix_apply_of_lt _ (Fin.lt_def.mpr (by omega))]

/-- **A cut into few blocks meets a vanishing entry.** If the operations of `P` vanish from arity
`L` on, every cut `0 = x₀ → x₁ → ⋯ → x_k = n` of `a₁, …, aₙ` with `k * L < n` meets a vanishing
entry of the block matrix: it has a decreasing step or a block of length at least `L`. -/
theorem exists_blockMatrix_apply_eq_zero {L : ℕ} (hL : ∀ l, L ≤ l → P.coeff l = 0) {n k : ℕ}
    (a : Fin n → A) {x : Fin (k + 1) → Fin (n + 1)} (hx0 : x 0 = 0)
    (hxl : x (Fin.last k) = Fin.last n) (hn : k * L < n) :
    ∃ t : Fin k, P.blockMatrix a (x t.castSucc) (x t.succ) = 0 := by
  by_contra hne
  push Not at hne
  have hstep (t : Fin k) :
      (x t.castSucc : ℕ) ≤ x t.succ ∧ (x t.succ : ℕ) < x t.castSucc + L := by
    have hle : (x t.castSucc : ℕ) ≤ x t.succ := by
      by_contra hlt
      exact hne t (P.blockMatrix_apply_of_lt a (Fin.lt_def.mpr (not_le.mp hlt)))
    refine ⟨hle, ?_⟩
    by_contra hge
    exact hne t (by rw [P.blockMatrix_apply_of_le a hle, hL _ (by omega), zero_apply])
  -- Along such a cut the endpoint after `t` blocks is at most `t * L`.
  have hbound (t : Fin (k + 1)) : (x t : ℕ) ≤ t * L := by
    induction t using Fin.induction with
    | zero => simp [hx0]
    | succ t ih =>
      have := hstep t
      rw [Fin.val_succ, add_mul, one_mul]
      rw [Fin.val_castSucc] at ih
      omega
  have hlast := hbound (Fin.last k)
  rw [hxl, Fin.val_last, Fin.val_last] at hlast
  omega

/-- A path along the block matrix of `a` with a decreasing step contributes nothing to a
multilinear map of its entries. -/
theorem apply_blockMatrix_eq_zero_of_not_monotone {W : Type*} [AddCommGroup W] [Module R W]
    {n k : ℕ} (a : Fin n → A) (g : MultilinearMap (RingHom.id R) (fun _ : Fin k => Matrix Y Y B) W)
    {x : Fin (k + 1) → Fin (n + 1)} (hx : ¬ Monotone x) :
    g (fun t => P.blockMatrix a (x t.castSucc) (x t.succ)) = 0 := by
  obtain ⟨t, ht⟩ : ∃ t : Fin k, x t.succ < x t.castSucc := by
    by_contra! h
    exact hx (Fin.monotone_iff_le_succ.mpr h)
  exact g.map_coord_zero t (P.blockMatrix_apply_of_lt a ht)

/-- The entries of the block matrix to `y'` lie in the summand of the idempotent of `y'` on the
right. -/
theorem blockMatrix_apply_mul_idem {n : ℕ} (a : Fin n → A) (x x' : Fin (n + 1)) (y y' : Y) :
    P.blockMatrix a x x' y y' * ιB (P.idem y') = P.blockMatrix a x x' y y' := by
  rw [blockMatrix_apply]
  split_ifs
  · exact P.coeff_mul_idem _ _ _ _
  · rw [Matrix.zero_apply, zero_mul]

/-- Changing an input outside the block from `x` to `x'` does not change the entry. -/
theorem blockMatrix_update_of_not_le_lt {n : ℕ} (a : Fin n → A) {i : Fin n} (u : A)
    {x x' : Fin (n + 1)} (h : ¬ ((x : ℕ) ≤ i ∧ (i : ℕ) < x')) :
    P.blockMatrix (Function.update a i u) x x' = P.blockMatrix a x x' := by
  simp only [blockMatrix_apply]
  split_ifs with hxx'
  · congr 1
    funext l
    refine Function.update_of_ne (fun heq => h ?_) _ _
    have := congrArg Fin.val heq
    simp only at this
    omega
  · rfl

/-- Changing an input inside the block from `x` to `x'` changes the corresponding input of the
coefficient. -/
private theorem blockMatrix_update_of_le_lt {n : ℕ} (a : Fin n → A) {i : Fin n} (u : A)
    {x x' : Fin (n + 1)} (h : (x : ℕ) ≤ i ∧ (i : ℕ) < x') :
    P.blockMatrix (Function.update a i u) x x' =
      P.coeff ((x' : ℕ) - x) (Function.update
        (fun l => a ⟨x + l, by have := x'.isLt; have := l.isLt; omega⟩)
        ⟨i - x, by omega⟩ u) := by
  rw [blockMatrix_apply_of_le P _ (by omega)]
  congr 1
  funext l
  simp only [Function.update_apply, Fin.ext_iff]
  split_ifs with h₁ h₂ h₂
  · rfl
  · omega
  · omega
  · rfl

/-- **Empty blocks preserve the right idempotents.** If `P` is compatible with right idempotents
`idemA`, the entry of an empty block of the block matrix, a coefficient of `δ¹₁`, vanishes between
generators with different right idempotents. -/
theorem blockMatrix_self_apply_eq_zero {T : Type*} {ιA : T → A} {idemA : Y → T}
    (hP : P.IsRightIdemCompatible ιA idemA) {n : ℕ} (a : Fin n → A) (x : Fin (n + 1)) {y y' : Y}
    (h : idemA y ≠ idemA y') : P.blockMatrix a x x y y' = 0 := by
  rw [P.blockMatrix_apply_of_le a le_rfl,
    P.coeff_congr (Nat.sub_self _) (a := Fin.elim0) fun l => absurd l.isLt (by simp)]
  exact hP.coeff_zero_eq_zero _ h

/-- **The last block only sees the right idempotent summand of the last input.** If `P` is
compatible with right idempotents `idemA`, the entry to `y'` of the block of the block matrix of
`a₁, …, aₙ₊₁` from `x` to `n + 1` does not change when `aₙ₊₁` is replaced by
`aₙ₊₁ * ιA (idemA y')`. -/
theorem blockMatrix_update_last_mul_apply {T : Type*} {ιA : T → A} {idemA : Y → T}
    (hP : P.IsRightIdemCompatible ιA idemA) {n : ℕ} (a : Fin (n + 1) → A) (x : Fin (n + 2))
    (y y' : Y) :
    P.blockMatrix (Function.update a (Fin.last n) (a (Fin.last n) * ιA (idemA y'))) x
        (Fin.last (n + 1)) y y' =
      P.blockMatrix a x (Fin.last (n + 1)) y y' := by
  -- The empty block at `n + 1` does not contain the changed input.
  by_cases hx : (x : ℕ) ≤ n
  swap
  · rw [P.blockMatrix_update_of_not_le_lt a _ (by simp only [Fin.val_last]; omega)]
  have hlen : ((Fin.last (n + 1) : ℕ) - x) = n - x + 1 := by simp only [Fin.val_last]; omega
  have hle : (x : ℕ) ≤ Fin.last (n + 1) := by simp only [Fin.val_last]; omega
  -- The block is `a_{x+1}, …, a_{n+1}`, of length `(n - x) + 1`, ending at the changed input.
  let f : Fin (n - x + 1) → A := fun l => a ⟨x + l, by omega⟩
  rw [P.blockMatrix_apply_of_le _ hle, P.blockMatrix_apply_of_le _ hle,
    P.coeff_congr hlen (a := Function.update f (Fin.last _) (f (Fin.last _) * ιA (idemA y'))),
    P.coeff_congr hlen (a := f), hP.coeff_update_last_mul]
  · exact fun _ => rfl
  · intro l
    simp only [f, Function.update_apply, Fin.ext_iff, Fin.val_last, Fin.val_cast]
    split_ifs with h₁ h₂ h₂
    · exact congrArg (· * ιA (idemA y')) (congrArg a (Fin.ext (by simp only [Fin.val_last]; omega)))
    · omega
    · omega
    · rfl

private theorem blockMatrix_update_add {n : ℕ} (a : Fin n → A) {i : Fin n} (u v : A)
    {x x' : Fin (n + 1)} (h : (x : ℕ) ≤ i ∧ (i : ℕ) < x') :
    P.blockMatrix (Function.update a i (u + v)) x x' =
      P.blockMatrix (Function.update a i u) x x' + P.blockMatrix (Function.update a i v) x x' := by
  simp only [P.blockMatrix_update_of_le_lt a _ h, MultilinearMap.map_update_add]

private theorem blockMatrix_update_smul {n : ℕ} (a : Fin n → A) {i : Fin n} (c : R) (u : A)
    {x x' : Fin (n + 1)} (h : (x : ℕ) ≤ i ∧ (i : ℕ) < x') :
    P.blockMatrix (Function.update a i (c • u)) x x' =
      c • P.blockMatrix (Function.update a i u) x x' := by
  simp only [P.blockMatrix_update_of_le_lt a _ h, MultilinearMap.map_update_smul, RingHom.id_apply]

/-- Along a path from `0` to `n` without decreasing steps, changing the input `aᵢ` changes only
the entry of the step across `i`. -/
private theorem blockMatrix_update_comp {n k : ℕ} (a : Fin n → A) {i : Fin n} (u : A)
    {x : Fin (k + 1) → Fin (n + 1)} {l : Fin k}
    (huniq : ∀ l' : Fin k, (x l'.castSucc : ℕ) ≤ i ∧ (i : ℕ) < x l'.succ → l' = l) :
    (fun t : Fin k => P.blockMatrix (Function.update a i u) (x t.castSucc) (x t.succ)) =
      Function.update (fun t : Fin k => P.blockMatrix a (x t.castSucc) (x t.succ)) l
        (P.blockMatrix (Function.update a i u) (x l.castSucc) (x l.succ)) := by
  funext t
  rcases eq_or_ne t l with rfl | ht
  · rw [Function.update_self]
  · rw [Function.update_of_ne ht,
      P.blockMatrix_update_of_not_le_lt a u fun h => ht (huniq t h)]

/-! ### Sums over cuts -/

/-- **Summing over cuts.** For a multilinear map `g` in `k` coefficient matrices over `B`, the
multilinear map in `a₁, …, aₙ` that sums `g`, over the cuts of `a₁, …, aₙ` into `k` consecutive,
possibly empty, blocks, on the coefficient matrices `δ` of the blocks. The cuts are the paths
`0 = x₀ → x₁ → ⋯ → x_k = n` along the block matrix; those with a decreasing step contribute nothing
(`TauCeti.TypeDAStructure.apply_blockMatrix_eq_zero_of_not_monotone`). -/
noncomputable def cutSum {W : Type*} [AddCommGroup W] [Module R W] {k : ℕ}
    (g : MultilinearMap (RingHom.id R) (fun _ : Fin k => Matrix Y Y B) W) (n : ℕ) :
    MultilinearMap (RingHom.id R) (fun _ : Fin n => A) W where
  toFun a := ∑ x : Fin (k + 1) → Fin (n + 1), if x 0 = 0 ∧ x (Fin.last k) = Fin.last n then
    g (fun t => P.blockMatrix a (x t.castSucc) (x t.succ)) else 0
  map_update_add' := by
    intro inst a i u v
    obtain rfl : inst = instDecidableEqFin n := Subsingleton.elim _ _
    rw [← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    split_ifs with hx
    · rcases Fin.exists_succ_lt_castSucc_or_existsUnique_castSucc_le_and_lt_succ
        (fun t => (x t : ℕ)) (c := i) (by simp [hx.1]) (by simp [hx.2])
        with ⟨l, hl⟩ | ⟨l, hl, huniq⟩
      · have hz (w : Fin n → A) : g (fun t => P.blockMatrix w (x t.castSucc) (x t.succ)) = 0 :=
          g.map_coord_zero l (P.blockMatrix_apply_of_lt w (Fin.lt_def.mpr hl))
        simp only [hz, add_zero]
      · rw [P.blockMatrix_update_comp a _ huniq, P.blockMatrix_update_comp a _ huniq,
          P.blockMatrix_update_comp a _ huniq, P.blockMatrix_update_add a u v hl,
          MultilinearMap.map_update_add]
    · rw [add_zero]
  map_update_smul' := by
    intro inst a i c u
    obtain rfl : inst = instDecidableEqFin n := Subsingleton.elim _ _
    rw [smul_sum]
    refine sum_congr rfl fun x _ => ?_
    split_ifs with hx
    · rcases Fin.exists_succ_lt_castSucc_or_existsUnique_castSucc_le_and_lt_succ
        (fun t => (x t : ℕ)) (c := i) (by simp [hx.1]) (by simp [hx.2])
        with ⟨l, hl⟩ | ⟨l, hl, huniq⟩
      · have hz (w : Fin n → A) : g (fun t => P.blockMatrix w (x t.castSucc) (x t.succ)) = 0 :=
          g.map_coord_zero l (P.blockMatrix_apply_of_lt w (Fin.lt_def.mpr hl))
        simp only [hz, smul_zero]
      · rw [P.blockMatrix_update_comp a _ huniq, P.blockMatrix_update_comp a _ huniq,
          P.blockMatrix_update_smul a c u hl, MultilinearMap.map_update_smul]
    · rw [smul_zero]

/-- The sum of `g` over the cuts of `a₁, …, aₙ` into `k` blocks, as a sum over the paths
`0 = x₀ → x₁ → ⋯ → x_k = n` along the block matrix. -/
theorem cutSum_apply {W : Type*} [AddCommGroup W] [Module R W] {k : ℕ}
    (g : MultilinearMap (RingHom.id R) (fun _ : Fin k => Matrix Y Y B) W) {n : ℕ} (a : Fin n → A) :
    P.cutSum g n a = ∑ x : Fin (k + 1) → Fin (n + 1),
      if x 0 = 0 ∧ x (Fin.last k) = Fin.last n then
        g (fun t => P.blockMatrix a (x t.castSucc) (x t.succ)) else 0 :=
  (rfl)

/-- The sums of the zero map over cuts vanish. -/
@[simp]
theorem cutSum_zero {W : Type*} [AddCommGroup W] [Module R W] {k : ℕ} (n : ℕ) :
    P.cutSum (0 : MultilinearMap (RingHom.id R) (fun _ : Fin k => Matrix Y Y B) W) n = 0 :=
  MultilinearMap.ext fun a => by simp [cutSum_apply]

/-- Sums over cuts are additive in the multilinear map. -/
theorem cutSum_add {W : Type*} [AddCommGroup W] [Module R W] {k : ℕ}
    (g g' : MultilinearMap (RingHom.id R) (fun _ : Fin k => Matrix Y Y B) W) (n : ℕ) :
    P.cutSum (g + g') n = P.cutSum g n + P.cutSum g' n :=
  MultilinearMap.ext fun a => by
    simp only [cutSum_apply, _root_.add_apply, ← sum_add_distrib, ← ite_add_zero]

/-- Sums over cuts commute with scalars in the multilinear map. -/
theorem cutSum_smul {W : Type*} [AddCommGroup W] [Module R W] {k : ℕ} (c : R)
    (g : MultilinearMap (RingHom.id R) (fun _ : Fin k => Matrix Y Y B) W) (n : ℕ) :
    P.cutSum (c • g) n = c • P.cutSum g n :=
  MultilinearMap.ext fun a => by
    simp only [cutSum_apply, _root_.smul_apply, smul_sum, smul_ite, smul_zero]

/-! ### Matrices along which the twisted differential is finite -/

/-- The upper triangular matrices over `0, …, n` whose diagonal entries are the coefficient matrix
`δ₀` of `δ¹₁`, its derivative `dB δ₀`, or zero. They contain the block matrix, its derivative and
its curvature. -/
private def twistMatrices (n : ℕ) : Set (Matrix (Fin (n + 1)) (Fin (n + 1)) (Matrix Y Y B)) :=
  {F | (∀ x x', x' < x → F x x' = 0) ∧
    ∀ x, F x x = 0 ∨ F x x = P.toTypeD.coeff ∨ F x x = P.toTypeD.coeff.map dB}

/-- The diagonal entries of the block matrix, those of the empty blocks, are the coefficient
matrix of `δ¹₁`. -/
theorem blockMatrix_self {n : ℕ} (a : Fin n → A) (x : Fin (n + 1)) :
    P.blockMatrix a x x = P.toTypeD.coeff := by
  rw [P.blockMatrix_apply_of_le a le_rfl, toTypeD_coeff]
  exact P.coeff_congr (Nat.sub_self _) fun l => absurd l.isLt (by simp)

private theorem blockMatrix_mem_twistMatrices {n : ℕ} (a : Fin n → A) :
    P.blockMatrix a ∈ P.twistMatrices n :=
  ⟨fun _ _ h => P.blockMatrix_apply_of_lt a h, fun x => Or.inr (Or.inl (P.blockMatrix_self a x))⟩

private theorem map_blockMatrix_mem_twistMatrices {n : ℕ} (a : Fin n → A) :
    (dB.mapMatrix.mapMatrix : Matrix (Fin (n + 1)) (Fin (n + 1)) (Matrix Y Y B) →ₗ[R] _)
      (P.blockMatrix a) ∈ P.twistMatrices n := by
  refine ⟨fun x x' h => ?_, fun x => Or.inr (Or.inr ?_)⟩ <;>
    rw [LinearMap.mapMatrix_apply, Matrix.map_apply]
  · rw [P.blockMatrix_apply_of_lt a h, map_zero]
  · rw [P.blockMatrix_self, LinearMap.mapMatrix_apply]

variable [DecidableEq Y]

/-- **Sums over cuts as path sums.** For `g` with values in linear maps, the sum over the cuts of
`a₁, …, aₙ` is the component at `n` of the path sum of `g` over `0, …, n` along the block matrix,
on the row vectors at `0`. -/
theorem cutSum_apply_eq_ungradedMatrixAct {V V' : Type*} [AddCommGroup V] [Module R V]
    [AddCommGroup V'] [Module R V'] {k : ℕ}
    (g : MultilinearMap (RingHom.id R) (fun _ : Fin k => Matrix Y Y B) (V →ₗ[R] V')) {n : ℕ}
    (a : Fin n → A) (v : V) :
    P.cutSum g n a v =
      ungradedMatrixAct (Fin (n + 1)) k g (fun _ => P.blockMatrix a) (Pi.single 0 v)
        (Fin.last n) := by
  rw [ungradedMatrixAct_single_apply, cutSum_apply, LinearMap.sum_apply]
  exact sum_congr rfl fun x _ => by split_ifs <;> rfl

/-- **Long path sums meet a run of empty blocks.** If the iterate `δ^K` of the type `D` structure
underlying `P` vanishes, then so do the sums, over the paths in `0, …, n` and in `Y`, of a
multilinear map in `k ≥ (n + 1) * K` variables along matrices of `twistMatrices`: a nondecreasing
path in `0, …, n` stays at one point for `K` consecutive steps, whose entries are diagonal. -/
private theorem ungradedMatrixAct_eq_zero_of_mem_twistMatrices {M M' : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M'] {K n k : ℕ}
    (hK : ∀ y z, P.toTypeD.iteratedCoeff K y z = 0) (hk : (n + 1) * K ≤ k)
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin k => B) (M →ₗ[R] M'))
    {F : Fin k → Matrix (Fin (n + 1)) (Fin (n + 1)) (Matrix Y Y B)}
    (hF : ∀ l, F l ∈ P.twistMatrices n) :
    ungradedMatrixAct (Fin (n + 1)) k (ungradedMatrixAct Y k f) F = 0 := by
  refine LinearMap.ext fun φ => funext fun z => ?_
  rw [ungradedMatrixAct_apply]
  refine sum_eq_zero fun x _ => ?_
  suffices h : ungradedMatrixAct Y k f (fun l => F l (x l.castSucc) (x l.succ)) = 0 by
    rw [h, LinearMap.zero_apply, ite_self]
  by_cases hx : Monotone x
  · obtain ⟨s, hs, hconst⟩ := hx.exists_forall_apply_add_eq (by rwa [Fintype.card_fin])
    refine ungradedMatrixAct_eq_zero_of_window hs (fun g => ?_) f
    have hdiag (l : Fin K) : F ⟨s + l, by omega⟩ (x (Fin.castSucc ⟨s + l, by omega⟩))
        (x (Fin.succ ⟨s + l, by omega⟩)) = F ⟨s + l, by omega⟩ (x ⟨s, by omega⟩)
          (x ⟨s, by omega⟩) :=
      congrArg₂ _ (hconst l l.isLt.le) (hconst (l + 1) l.isLt)
    simp only [hdiag]
    by_cases h0 : ∃ l : Fin K, F ⟨s + l, by omega⟩ (x ⟨s, by omega⟩) (x ⟨s, by omega⟩) = 0
    · obtain ⟨l, hl⟩ := h0
      exact MultilinearMap.map_coord_zero _ l hl
    · push Not at h0
      exact P.toTypeD.ungradedMatrixAct_eq_zero_of_iteratedCoeff_eq_zero g hK fun l =>
        ((hF _).2 _).resolve_left (h0 l)
  · rw [Fin.monotone_iff_le_succ] at hx
    push Not at hx
    obtain ⟨l, hl⟩ := hx
    exact MultilinearMap.map_coord_zero _ l ((hF l).1 _ _ hl)

/-- **The iterated operations of a left bounded bimodule vanish from some length on**, for each
number `n` of algebra inputs: the sums of a multilinear map `f` in `k` variables over the cuts of
`a₁, …, aₙ` into `k` consecutive, possibly empty, blocks and over the paths of generators, of `f` on
the coefficients of the blocks, vanish for all large `k`, whatever `f` and `a₁, …, aₙ` are. -/
theorem IsLeftBounded.exists_ungradedMatrixAct_blockMatrix_eq_zero {P : TypeDAStructure dA dB ιB Y}
    (hP : P.IsLeftBounded) (n : ℕ) :
    ∃ K, ∀ {M M' : Type*} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M'] {k : ℕ}
      (f : MultilinearMap (RingHom.id R) (fun _ : Fin k => B) (M →ₗ[R] M')), K ≤ k →
      ∀ a : Fin n → A, (ungradedMatrixAct (Fin (n + 1)) k (ungradedMatrixAct Y k f) fun _ =>
        P.blockMatrix a) = 0 :=
  let ⟨K, hK⟩ := P.toTypeD.isBounded_iff.mp (P.isLeftBounded_iff.mp hP)
  ⟨(n + 1) * K, fun f hk a => P.ungradedMatrixAct_eq_zero_of_mem_twistMatrices (hK K le_rfl) hk f
    fun _ => P.blockMatrix_mem_twistMatrices a⟩

/-- **The iterated operations of a left bounded bimodule vanish from some length on**, with the
paths of cuts and of generators read as paths in `Y × {0, …, n}`: the path sums of a multilinear map
`f` in `k` variables along the block matrix of `a₁, …, aₙ`, read as a matrix over `B` on
`Y × {0, …, n}`, vanish for all large `k`, whatever `f` and `a₁, …, aₙ` are. -/
theorem IsLeftBounded.exists_ungradedMatrixAct_prod_blockMatrix_eq_zero
    {P : TypeDAStructure dA dB ιB Y} (hP : P.IsLeftBounded) (n : ℕ) :
    ∃ K, ∀ {M M' : Type*} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M'] {k : ℕ}
      (f : MultilinearMap (RingHom.id R) (fun _ : Fin k => B) (M →ₗ[R] M')), K ≤ k →
      ∀ a : Fin n → A, (ungradedMatrixAct (Y × Fin (n + 1)) k f fun _ =>
        Matrix.of fun p q => P.blockMatrix a p.2 q.2 p.1 q.1) = 0 := by
  obtain ⟨K, hK⟩ := hP.exists_ungradedMatrixAct_blockMatrix_eq_zero n
  refine ⟨K, fun f hk a => LinearMap.ext fun φ => funext fun ⟨y, x⟩ => ?_⟩
  have hB : (Matrix.of fun x x' => (Matrix.of fun p q : Y × Fin (n + 1) =>
      P.blockMatrix a p.2 q.2 p.1 q.1).submatrix (·, x) (·, x')) = P.blockMatrix a := by
    ext
    simp
  rw [ungradedMatrixAct_prod_apply, hB, hK f hk a]
  simp only [LinearMap.zero_apply, Pi.zero_apply]

/-- **The block matrix of a left bounded bimodule is nilpotent over the tensor algebra**, read as a
matrix on `Y × {0, …, n}`: long iterated operations of `P` on `a₁, …, aₙ` vanish. -/
theorem IsLeftBounded.isNilpotent_map_ι_blockMatrix {P : TypeDAStructure dA dB ιB Y}
    (hP : P.IsLeftBounded) {n : ℕ} (a : Fin n → A) :
    IsNilpotent ((Matrix.of fun (p q : Y × Fin (n + 1)) =>
      P.blockMatrix a p.2 q.2 p.1 q.1).map (TensorAlgebra.ι R)) :=
  let ⟨K, hK⟩ := hP.exists_ungradedMatrixAct_prod_blockMatrix_eq_zero n
  ⟨K, map_ι_pow_eq_zero_of_ungradedMatrixAct_eq_zero fun f => hK f le_rfl a⟩

/-- **Sums over cuts into many blocks vanish** for a left bounded bimodule, for each number `n` of
algebra inputs: the sum over the cuts into `k` blocks of the path sum of a multilinear map `f` in
`k` variables vanishes for all large `k`, whatever `f` is. -/
theorem IsLeftBounded.exists_cutSum_ungradedMatrixAct_eq_zero {P : TypeDAStructure dA dB ιB Y}
    (hP : P.IsLeftBounded) (n : ℕ) :
    ∃ K, ∀ {M M' : Type*} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M'] {k : ℕ}
      (f : MultilinearMap (RingHom.id R) (fun _ : Fin k => B) (M →ₗ[R] M')), K ≤ k →
      P.cutSum (ungradedMatrixAct Y k f) n = 0 :=
  let ⟨K, hK⟩ := hP.exists_ungradedMatrixAct_blockMatrix_eq_zero n
  ⟨K, fun f hk => MultilinearMap.ext fun a => LinearMap.ext fun ψ => by
    rw [cutSum_apply_eq_ungradedMatrixAct, hK f hk a]
    rfl⟩

variable {M : Type*} [AddCommGroup M] [Module R M] (Mm : UngradedAInfinityRightModule dB M)

/-- The operations of the matrix modules of `M` over `0, …, m`, for `m ≤ n`, vanish from arity `K`
on along the matrices of `twistMatrices`. This is the finiteness behind the operations of `M ⊠ P`
with at most `n` inputs and their `A∞` relations. -/
private def IsFiniteUpTo (K n : ℕ) : Prop :=
  ∀ k, K ≤ k → ∀ m ≤ n, ∀ F : Fin k → Matrix (Fin (m + 1)) (Fin (m + 1)) (Matrix Y Y B),
    (∀ l, F l ∈ P.twistMatrices m) → ((Mm.matrix Y).matrix (Fin (m + 1))).act k F = 0

/-- If the operations of `M` vanish from arity `K` on, so do those of its matrix modules. -/
private theorem isFiniteUpTo_of_act_eq_zero {K : ℕ} (hK : ∀ k, K ≤ k → Mm.act k = 0) (n : ℕ) :
    P.IsFiniteUpTo Mm K n := fun k hk m _ F _ => by
  rw [UngradedAInfinityRightModule.matrix_act, (Mm.matrix Y).matrixAct_eq_zero_of_act_eq_zero _ (by
    rw [UngradedAInfinityRightModule.matrix_act]
    exact Mm.matrixAct_eq_zero_of_act_eq_zero Y (hK k hk)), zero_apply]

variable {P Mm} in
/-- The arity from which the operations vanish may be raised. -/
private theorem IsFiniteUpTo.mono {K K' n : ℕ} (h : P.IsFiniteUpTo Mm K n) (hK : K ≤ K') :
    P.IsFiniteUpTo Mm K' n :=
  fun k hk => h k (hK.trans hk)

/-- **One-sided boundedness makes `M ⊠ P` finite**: for each number `n` of inputs, the operations
vanish from some arity on when `P` is left bounded or those of `M` vanish from some arity on. -/
private theorem exists_isFiniteUpTo (h : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm.act k = 0)
    (n : ℕ) : ∃ K, P.IsFiniteUpTo Mm K n := by
  rcases h with hP | ⟨K, hK⟩
  · obtain ⟨K, hK⟩ := P.toTypeD.isBounded_iff.mp (P.isLeftBounded_iff.mp hP)
    refine ⟨(n + 1) * K, fun k hk m hm F hF => ?_⟩
    rw [UngradedAInfinityRightModule.matrix_act, UngradedAInfinityRightModule.matrixAct_def,
      UngradedAInfinityRightModule.matrix_act, UngradedAInfinityRightModule.matrixAct_def]
    exact P.ungradedMatrixAct_eq_zero_of_mem_twistMatrices (hK K le_rfl)
      ((Nat.mul_le_mul_right K (by omega)).trans hk) _ hF
  · exact ⟨K, P.isFiniteUpTo_of_act_eq_zero Mm hK n⟩

/-- Along a path with a decreasing step, the operation of the matrix module along the block
matrix vanishes: the entry of that step lies below the diagonal. -/
private theorem act_blockMatrix_eq_zero_of_lt {n k : ℕ} (w : Fin n → A)
    {x : Fin (k + 1) → Fin (n + 1)} {l : Fin k} (hl : x l.succ < x l.castSucc) :
    (Mm.matrix Y).act k (fun t => P.blockMatrix w (x t.castSucc) (x t.succ)) = 0 :=
  ((Mm.matrix Y).act k).map_coord_zero l (P.blockMatrix_apply_of_lt w hl)

/-- Along a path with a decreasing step `l₀`, the operation of the matrix module along the block
matrix with the entry of a step `l` replaced by `G` vanishes, provided `G = 0` when `l = l₀`. -/
private theorem act_update_blockMatrix_eq_zero_of_lt {n k : ℕ} (w : Fin n → A)
    {x : Fin (k + 1) → Fin (n + 1)} {l₀ : Fin k} (hl₀ : x l₀.succ < x l₀.castSucc) (l : Fin k)
    {G : Matrix Y Y B} (hG : l = l₀ → G = 0) :
    (Mm.matrix Y).act k
      (Function.update (fun t => P.blockMatrix w (x t.castSucc) (x t.succ)) l G) = 0 := by
  rcases eq_or_ne l l₀ with rfl | hl
  · exact ((Mm.matrix Y).act k).map_coord_zero l (by rw [Function.update_self, hG rfl])
  · exact ((Mm.matrix Y).act k).map_coord_zero l₀
      (by rw [Function.update_of_ne hl.symm, P.blockMatrix_apply_of_lt w hl₀])

private theorem cutSum_act_apply (k n : ℕ) (a : Fin n → A) (ψ : Y → M) :
    P.cutSum (Mm.matrixAct Y k) n a ψ =
      ((Mm.matrix Y).matrixAct (Fin (n + 1)) k fun _ => P.blockMatrix a) (Pi.single 0 ψ)
        (Fin.last n) := by
  rw [cutSum_apply_eq_ungradedMatrixAct, (Mm.matrix Y).matrixAct_def,
    UngradedAInfinityRightModule.matrix_act]

private theorem cutSum_act_eq_zero {K k m n : ℕ} (h : P.IsFiniteUpTo Mm K n) (hk : K ≤ k)
    (hm : m ≤ n) : P.cutSum (Mm.matrixAct Y k) m = 0 := by
  refine MultilinearMap.ext fun a => LinearMap.ext fun ψ => ?_
  rw [cutSum_act_apply, ← UngradedAInfinityRightModule.matrix_act,
    h k hk m hm _ fun _ => P.blockMatrix_mem_twistMatrices a]
  rfl

/-- The operation `m_{n+1}` of `M ⊠ P`: the sum, over the cuts of `a₁, …, aₙ` into `k`
consecutive, possibly empty, blocks, of the operation `m_{k+1}` of the matrix module of `M` on `ψ`
and the coefficient matrices `δ` of the blocks. It is a `finsum` over `k`. When `P` is left bounded
or the operations of `M` vanish from some arity on, only finitely many terms are nonzero, and the
operation is the finite sum of `TauCeti.TypeDAStructure.exists_forall_ge_typeABoxAct_apply`; see
also `TauCeti.TypeDAStructure.typeABoxAct_apply` for a bounded `M`. In general the `finsum` is `0`
by convention when infinitely many of its terms, as multilinear maps in `a₁, …, aₙ`, are nonzero. -/
noncomputable def typeABoxAct (n : ℕ) :
    MultilinearMap (RingHom.id R) (fun _ : Fin n => A) ((Y → M) →ₗ[R] Y → M) :=
  ∑ᶠ k, P.cutSum (Mm.matrixAct Y k) n

private theorem typeABoxAct_eq_sum {K m n : ℕ} (h : P.IsFiniteUpTo Mm K n) (hm : m ≤ n) :
    P.typeABoxAct Mm m = ∑ k ∈ range K, P.cutSum (Mm.matrixAct Y k) m := by
  refine finsum_eq_sum_of_support_subset _ fun k hk => ?_
  simp only [coe_range, Set.mem_Iio]
  by_contra hlt
  exact hk (P.cutSum_act_eq_zero Mm h (not_lt.mp hlt) hm)

/-- **The operations of `M ⊠ P` as finite sums of sums over cuts.** If `P` is left bounded or the
operations of `M` vanish from some arity on, then for each `n` there is a `K₀` such that the
operation `m_{n+1}` of `M ⊠ P` is, for every `K ≥ K₀`, the sum over `k < K` of the sums over the
cuts into `k` blocks of the operation `m_{k+1}` of the matrix module of `M`. -/
theorem exists_forall_ge_typeABoxAct_eq_sum_cutSum
    (h : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm.act k = 0) (n : ℕ) :
    ∃ K₀, ∀ K, K₀ ≤ K → P.typeABoxAct Mm n = ∑ k ∈ range K, P.cutSum (Mm.matrixAct Y k) n :=
  let ⟨K₀, hK₀⟩ := P.exists_isFiniteUpTo Mm h n
  ⟨K₀, fun _ hK => P.typeABoxAct_eq_sum Mm (hK₀.mono hK) le_rfl⟩

/-- The twisted differential along the block matrix is the sum of the operations of the matrix
module over `0, …, n` along it, up to the arity from which they vanish. -/
private theorem twistedDifferential_blockMatrix_eq_sum {K n : ℕ} (h : P.IsFiniteUpTo Mm K n)
    (a : Fin n → A) :
    ((Mm.matrix Y).matrix (Fin (n + 1))).twistedDifferential (P.blockMatrix a) =
      ∑ k ∈ range K, ((Mm.matrix Y).matrix (Fin (n + 1))).act k fun _ => P.blockMatrix a :=
  ((Mm.matrix Y).matrix (Fin (n + 1))).twistedDifferential_eq_sum
    fun k hk => h k hk n le_rfl _ fun _ => P.blockMatrix_mem_twistMatrices a

/-- **The operations of `M ⊠ P` as a twisted differential.** If `P` is left bounded or the
operations of `M` vanish from some arity on, the operation `m_{n+1}(ψ, a)` is the component at `n`
of the differential of the matrix module over `0, …, n`, twisted by the block matrix of `a`, applied
to `ψ` placed at `0`. -/
theorem typeABoxAct_apply_eq_twistedDifferential
    (h : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm.act k = 0) (n : ℕ) (a : Fin n → A) (ψ : Y → M) :
    P.typeABoxAct Mm n a ψ = ((Mm.matrix Y).matrix (Fin (n + 1))).twistedDifferential
      (P.blockMatrix a) (Pi.single 0 ψ) (Fin.last n) := by
  obtain ⟨K, hK⟩ := P.exists_isFiniteUpTo Mm h n
  rw [P.typeABoxAct_eq_sum Mm hK le_rfl, P.twistedDifferential_blockMatrix_eq_sum Mm hK]
  simp only [_root_.sum_apply, LinearMap.sum_apply, Finset.sum_apply,
    cutSum_act_apply, UngradedAInfinityRightModule.matrix_act]

/-- The paths of the block matrix ending at `j` stay below `j`: the component at `j` of the
operations along the block matrix of `a₁, …, aₙ`, on a row vector at `0`, are those along the
block matrix of `a₁, …, aⱼ`. -/
private theorem matrixAct_blockMatrix_single_apply_castLE {n k : ℕ} (a : Fin n → A)
    (j : Fin (n + 1)) (ψ : Y → M) :
    ((Mm.matrix Y).matrixAct (Fin (n + 1)) k fun _ => P.blockMatrix a) (Pi.single 0 ψ) j =
      ((Mm.matrix Y).matrixAct (Fin (j + 1)) k fun _ =>
        P.blockMatrix (fun l : Fin j => a ⟨l, by have := j.isLt; omega⟩)) (Pi.single 0 ψ)
        (Fin.last j) := by
  have hj : (j : ℕ) + 1 ≤ n + 1 := j.isLt
  have he : Function.Injective (Fin.castLE hj) := Fin.castLE_injective hj
  have hz : j = Fin.castLE hj (Fin.last j) := Fin.ext rfl
  conv_lhs => rw [hz]
  rw [(Mm.matrix Y).matrixAct_apply_of_injective he _
    (fun _ => P.blockMatrix (fun l : Fin j => a ⟨l, by have := j.isLt; omega⟩))
    (fun _ _ _ => rfl)]
  · rw [show (Pi.single 0 ψ ∘ Fin.castLE hj : Fin (j + 1) → Y → M) = Pi.single 0 ψ from
      funext fun x => by
        rw [Function.comp_apply, Pi.single_apply, Pi.single_apply]
        exact if_congr (by rw [Fin.ext_iff, Fin.ext_iff]; simp) rfl rfl]
  · intro _ x y hx
    refine P.blockMatrix_apply_of_lt a ?_
    rw [Fin.lt_def]
    by_contra hxy
    exact hx ⟨⟨x, by have := y.isLt; simp only [Fin.val_castLE] at hxy; omega⟩, Fin.ext rfl⟩

/-- The paths of the block matrix starting at `j` stay above `j`: the component at `n` of the
operations along the block matrix of `a₁, …, aₙ`, on a row vector at `j`, are those along the
block matrix of `aⱼ₊₁, …, aₙ`. -/
private theorem matrixAct_blockMatrix_single_apply_last {n k : ℕ} (a : Fin n → A)
    (j : Fin (n + 1)) (ψ : Y → M) :
    ((Mm.matrix Y).matrixAct (Fin (n + 1)) k fun _ => P.blockMatrix a) (Pi.single j ψ)
        (Fin.last n) =
      ((Mm.matrix Y).matrixAct (Fin (n - j + 1)) k fun _ =>
        P.blockMatrix (fun l : Fin (n - j) => a ⟨j + l, by omega⟩)) (Pi.single 0 ψ)
        (Fin.last (n - j)) := by
  have hjn : (j : ℕ) ≤ n := Nat.lt_succ_iff.mp j.isLt
  set e : Fin (n - j + 1) → Fin (n + 1) := fun x => ⟨j + x, by omega⟩ with he_def
  have he : Function.Injective e := fun x y h => Fin.ext (by
    have := congrArg Fin.val h
    simp only [he_def] at this
    omega)
  have hz : Fin.last n = e (Fin.last (n - j)) := Fin.ext (by simp [he_def]; omega)
  conv_lhs => rw [hz]
  rw [(Mm.matrix Y).matrixAct_apply_of_injective_of_forall_notMem_range he _
    (fun _ => P.blockMatrix (fun l : Fin (n - j) => a ⟨j + l, by omega⟩))]
  · rw [show (Pi.single j ψ ∘ e : Fin (n - j + 1) → Y → M) = Pi.single 0 ψ from
      funext fun x => by
        rw [Function.comp_apply, Pi.single_apply, Pi.single_apply]
        exact if_congr (by rw [Fin.ext_iff, Fin.ext_iff]; simp [he_def]) rfl rfl]
  · intro _ x y
    simp only [blockMatrix_apply, he_def]
    by_cases h : (x : ℕ) ≤ y
    · rw [dite_eq_left (by omega), dite_eq_left h]
      exact multilinearFamily_congr P.coeff (by omega) fun l =>
        congrArg a (Fin.ext (by simp; omega))
    · rw [dite_eq_right (by omega), dite_eq_right h]
  · intro _ x y hy
    refine P.blockMatrix_apply_of_lt a ?_
    rw [Fin.lt_def]
    by_contra hxy
    exact hy ⟨⟨y - j, by simp only [he_def] at hxy; omega⟩,
      Fin.ext (by simp only [he_def] at hxy ⊢; omega)⟩
  · intro x hx
    refine Pi.single_eq_of_ne (fun h => hx ⟨0, ?_⟩) _
    rw [h]
    exact Fin.ext (by simp [he_def])

/-- **The operations of `M ⊠ P` on the first inputs**, when `P` is left bounded or the operations of
`M` vanish from some arity on. Along the block matrix of `a₁, …, aₙ`, the component at `j` of the
twisted differential, on a row vector `ψ` at `0`, is the operation `m_{j+1}(ψ, a₁, …, aⱼ)` of
`M ⊠ P`: the paths from `0` to `j` only cut the first `j` inputs. For `j = n` this is
`TauCeti.TypeDAStructure.typeABoxAct_apply_eq_twistedDifferential`. -/
theorem twistedDifferential_blockMatrix_single_zero_apply
    (h : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm.act k = 0) {n : ℕ}
    (a : Fin n → A) (ψ : Y → M) (j : Fin (n + 1)) :
    ((Mm.matrix Y).matrix (Fin (n + 1))).twistedDifferential (P.blockMatrix a) (Pi.single 0 ψ) j =
      P.typeABoxAct Mm j (fun l => a ⟨l, by have := j.isLt; omega⟩) ψ := by
  obtain ⟨K, hK⟩ := P.exists_isFiniteUpTo Mm h n
  rw [P.typeABoxAct_eq_sum Mm hK (Nat.lt_succ_iff.mp j.isLt),
    P.twistedDifferential_blockMatrix_eq_sum Mm hK]
  simp only [_root_.sum_apply, LinearMap.sum_apply, Finset.sum_apply,
    cutSum_act_apply, UngradedAInfinityRightModule.matrix_act,
    P.matrixAct_blockMatrix_single_apply_castLE Mm a j]

/-- **The operations of `M ⊠ P` on the last inputs**, when `P` is left bounded or the operations of
`M` vanish from some arity on. Along the block matrix of `a₁, …, aₙ`, the component at `n` of the
twisted differential, on a row vector `ψ` at `j`, is the operation `m_{n-j+1}(ψ, aⱼ₊₁, …, aₙ)` of
`M ⊠ P`: the paths from `j` to `n` only cut the last `n - j` inputs. -/
theorem twistedDifferential_blockMatrix_single_apply_last
    (h : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm.act k = 0) {n : ℕ}
    (a : Fin n → A) (j : Fin (n + 1)) (ψ : Y → M) :
    ((Mm.matrix Y).matrix (Fin (n + 1))).twistedDifferential (P.blockMatrix a) (Pi.single j ψ)
        (Fin.last n) =
      P.typeABoxAct Mm (n - j) (fun l => a ⟨j + l, by omega⟩) ψ := by
  obtain ⟨K, hK⟩ := P.exists_isFiniteUpTo Mm h n
  rw [P.typeABoxAct_eq_sum Mm hK (Nat.sub_le n j), P.twistedDifferential_blockMatrix_eq_sum Mm hK]
  simp only [_root_.sum_apply, LinearMap.sum_apply, Finset.sum_apply,
    cutSum_act_apply, UngradedAInfinityRightModule.matrix_act,
    P.matrixAct_blockMatrix_single_apply_last Mm a j]

/-- If `P` is left bounded or the operations of `M` vanish from some arity on, **the composite terms
of the `A∞` relations of `M ⊠ P`** are the component at `n` of the
square of the twisted differential along the block matrix: composing `m_{i+1}` on `a₁, …, aᵢ`
with `m_{n-i+1}` on `aᵢ₊₁, …, aₙ` is passing through `i` along the paths from `0` to `n`. -/
private theorem ungradedStasheffComp_typeABoxAct
    (h : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm.act k = 0)
    (n : ℕ) (a : Fin n → A) (ψ : Y → M) :
    ungradedStasheffComp (P.typeABoxAct Mm) n a ψ =
      ((Mm.matrix Y).matrix (Fin (n + 1))).twistedDifferential (P.blockMatrix a)
        (((Mm.matrix Y).matrix (Fin (n + 1))).twistedDifferential (P.blockMatrix a)
          (Pi.single 0 ψ)) (Fin.last n) := by
  set D := ((Mm.matrix Y).matrix (Fin (n + 1))).twistedDifferential (P.blockMatrix a)
  -- The first operation ends at `j`, the second starts there.
  have hfirst (j : Fin (n + 1)) :
      P.typeABoxAct Mm j (fun l => a ⟨l, by have := j.isLt; omega⟩) ψ = D (Pi.single 0 ψ) j :=
    (P.twistedDifferential_blockMatrix_single_zero_apply Mm h a ψ j).symm
  have hsecond (j : Fin (n + 1)) (ψ' : Y → M) :
      P.typeABoxAct Mm (n - j) (fun l => a ⟨j + l, by omega⟩) ψ' =
        D (Pi.single j ψ') (Fin.last n) :=
    (P.twistedDifferential_blockMatrix_single_apply_last Mm h a j ψ').symm
  rw [ungradedStasheffComp_def]
  simp only [hfirst, hsecond]
  rw [← Finset.sum_apply, ← map_sum, Finset.univ_sum_single]

omit [DecidableEq Y] in
/-- **Products of block matrices.** The entry from `x` to `x' ≥ x` of the square of the block
matrix is the composite term of the type `DA` relation on the block between `x` and `x'`: a path
`x → y → x'` cuts the block at `y`. -/
theorem blockMatrix_mul_blockMatrix_apply_of_le {n : ℕ} (a : Fin n → A) {x x' : Fin (n + 1)}
    (h : (x : ℕ) ≤ x') :
    (P.blockMatrix a * P.blockMatrix a) x x' = typeDAComp P.coeff ((x' : ℕ) - x)
      (fun l => a ⟨x + l, by have := x'.isLt; have := l.isLt; omega⟩) := by
  rw [Matrix.mul_apply, typeDAComp_def]
  symm
  refine Fintype.sum_of_injective (fun k : Fin ((x' : ℕ) - x + 1) =>
    (⟨x + k, by have := x'.isLt; have := k.isLt; omega⟩ : Fin (n + 1)))
    (fun k k' hk => Fin.ext (by have := congrArg Fin.val hk; simp only at this; omega)) _ _
    (fun y hy => ?_) fun k => ?_
  · -- Off the interval from `x` to `x'` one of the two entries vanishes.
    by_cases hxy : (x : ℕ) ≤ y
    · rw [P.blockMatrix_apply_of_lt a (x := y) (x' := x') ?_, Matrix.mul_zero]
      rw [Fin.lt_def]
      by_contra hyx
      exact hy ⟨⟨y - x, by omega⟩, Fin.ext (by simp only; omega)⟩
    · rw [P.blockMatrix_apply_of_lt a (Fin.lt_def.mpr (not_le.mp hxy)), Matrix.zero_mul]
  · rw [P.blockMatrix_apply_of_le a (by simp only; omega), P.blockMatrix_apply_of_le a (by
      simp only; have := k.isLt; omega)]
    congr 1
    · exact multilinearFamily_congr P.coeff (by simp) fun l => congrArg a (Fin.ext (by simp))
    · exact multilinearFamily_congr P.coeff (by simp only; omega) fun l =>
        congrArg a (Fin.ext (by simp; omega))

omit [DecidableEq Y] in
/-- **The differential terms of a block, indexed by the inputs.** The differential term of the type
`DA` relation on the block between `x` and `x'` is the sum, over the inputs `aᵢ` of the block, of
the entries of the block matrix of the tuple with `aᵢ` replaced by `dA aᵢ`. -/
private theorem ungradedStasheffDiff_block {n : ℕ} (a : Fin n → A) {x x' : Fin (n + 1)}
    (h : (x : ℕ) ≤ x') :
    ungradedStasheffDiff P.coeff dA ((x' : ℕ) - x)
        (fun l => a ⟨x + l, by have := x'.isLt; have := l.isLt; omega⟩) =
      ∑ i : Fin n, if (x : ℕ) ≤ i ∧ (i : ℕ) < x' then
        P.blockMatrix (Function.update a i (dA (a i))) x x' else 0 := by
  rw [ungradedStasheffDiff_def]
  refine Fintype.sum_of_injective (fun l : Fin ((x' : ℕ) - x) =>
    (⟨x + l, by have := x'.isLt; have := l.isLt; omega⟩ : Fin n))
    (fun l l' hl => Fin.ext (by have := congrArg Fin.val hl; simp only at this; omega)) _ _
    (fun i hi => ?_) fun l => ?_
  · refine ite_eq_right ?_
    rintro ⟨h₁, h₂⟩
    exact hi ⟨⟨i - x, by omega⟩, Fin.ext (by simp only; omega)⟩
  · rw [ite_eq_left ⟨by simp, by simp only; have := l.isLt; omega⟩,
      P.blockMatrix_update_of_le_lt a _ ⟨by simp, by simp only; have := l.isLt; omega⟩]
    congr 2
    exact Fin.ext (by simp)

omit [DecidableEq Y] in
/-- **The product terms of a block, indexed by the inputs.** The product term of the type `DA`
relation on the block between `x` and `x'` is the sum, over the pairs `aᵢ, aᵢ₊₁` of consecutive
inputs of the block, of the entries from `x` to `x' - 1` of the block matrix of the tuple with
`aᵢ` and `aᵢ₊₁` replaced by `aᵢ aᵢ₊₁`. -/
private theorem ungradedStasheffMul_block {m : ℕ} (a : Fin (m + 1) → A) {x x' : Fin (m + 2)}
    (h : (x : ℕ) ≤ x') :
    (ungradedStasheffMul P.coeff ((x' : ℕ) - x)
        (fun l => a ⟨x + l, by have := x'.isLt; have := l.isLt; omega⟩) : Matrix Y Y B) =
      ∑ i : Fin m, if hi : (x : ℕ) ≤ i ∧ (i : ℕ) + 2 ≤ x' then
        P.blockMatrix (Fin.contractNth i.castSucc (· * ·) a) ⟨x, by omega⟩
          ⟨x' - 1, by have := x'.isLt; omega⟩ else 0 := by
  rcases Nat.eq_zero_or_pos ((x' : ℕ) - x) with hc | hc
  · refine (ungradedStasheffMul_congr P.coeff hc (a := fun l : Fin 0 => a ⟨x + l, by omega⟩)
      fun l => congrArg a (Fin.ext rfl)).trans ?_
    rw [ungradedStasheffMul_zero]
    exact (Finset.sum_eq_zero fun i _ => dite_eq_right (by omega)).symm
  obtain ⟨c, hc'⟩ : ∃ c, (x' : ℕ) - x = c + 1 := ⟨(x' : ℕ) - x - 1, by omega⟩
  refine (ungradedStasheffMul_congr P.coeff hc' (a := fun l : Fin (c + 1) => a ⟨x + l, by omega⟩)
      fun l => congrArg a (Fin.ext rfl)).trans ?_
  rw [ungradedStasheffMul_succ]
  refine Fintype.sum_of_injective (fun j : Fin c => (⟨x + j, by omega⟩ : Fin m))
    (fun j j' hj => Fin.ext (by have := congrArg Fin.val hj; simp only at this; omega)) _ _
    (fun i hi => ?_) fun j => ?_
  · refine dite_eq_right ?_
    rintro ⟨h₁, h₂⟩
    exact hi ⟨⟨i - x, by omega⟩, Fin.ext (by simp only; omega)⟩
  · rw [dite_eq_left ⟨by simp, by simp only; omega⟩,
      P.blockMatrix_apply_of_le _ (by simp only; omega)]
    exact multilinearFamily_congr P.coeff (by simp only; omega) fun l => by
      rw [Fin.contractNth_castSucc_window_apply _ a (by omega) j l]
      exact congrArg _ (Fin.ext (by simp))

/-- The entry from `x` to `x'` of the differential terms of the block matrix: on the diagonal and
above, the differential term of the type `DA` relation on the block between `x` and `x'`. -/
private noncomputable def diffMatrix {n : ℕ} (a : Fin n → A) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) (Matrix Y Y B) := fun x x' =>
  if h : (x : ℕ) ≤ x' then ungradedStasheffDiff P.coeff dA ((x' : ℕ) - x)
    (fun l => a ⟨x + l, by have := x'.isLt; have := l.isLt; omega⟩) else 0

/-- The entry from `x` to `x'` of the product terms of the block matrix: on the diagonal and
above, the product term of the type `DA` relation on the block between `x` and `x'`. -/
private noncomputable def mulMatrix {n : ℕ} (a : Fin n → A) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) (Matrix Y Y B) := fun x x' =>
  if h : (x : ℕ) ≤ x' then ungradedStasheffMul P.coeff ((x' : ℕ) - x)
    (fun l => a ⟨x + l, by have := x'.isLt; have := l.isLt; omega⟩) else 0

omit [DecidableEq Y] in
/-- **The curvature of the block matrix.** Over a ring of characteristic two, the structure
relations of `P`, one for each block, say that the curvature `d Γ + Γ * Γ` of the block matrix
`Γ` is the matrix of the differential and product terms of the blocks. -/
private theorem curvature_blockMatrix [CharP R 2] {n : ℕ} (a : Fin n → A) :
    ((dB.mapMatrix : Matrix Y Y B →ₗ[R] Matrix Y Y B).mapMatrix :
        Matrix (Fin (n + 1)) (Fin (n + 1)) (Matrix Y Y B) →ₗ[R] _) (P.blockMatrix a) +
      P.blockMatrix a * P.blockMatrix a = P.diffMatrix a + P.mulMatrix a := by
  ext1 x x'
  rw [Matrix.add_apply, Matrix.add_apply, LinearMap.mapMatrix_apply, Matrix.map_apply]
  by_cases h : (x : ℕ) ≤ x'
  · rw [P.blockMatrix_mul_blockMatrix_apply_of_le a h, P.blockMatrix_apply_of_le a h, diffMatrix,
      mulMatrix, dite_eq_left h, dite_eq_left h, LinearMap.mapMatrix_apply]
    have hrel := P.stasheff ((x' : ℕ) - x)
      (fun l => a ⟨x + l, by have := x'.isLt; have := l.isLt; omega⟩)
    refine (add_eq_zero_iff_eq_of_charTwo R).mp ?_
    rw [← hrel]
    abel
  · have hlt : x' < x := Fin.lt_def.mpr (not_le.mp h)
    rw [P.blockMatrix_apply_of_lt a hlt, Matrix.mul_apply, diffMatrix, mulMatrix, dite_eq_right h,
      dite_eq_right h, LinearMap.map_zero, zero_add, add_zero]
    refine Finset.sum_eq_zero fun y _ => ?_
    by_cases hxy : x ≤ y
    · rw [P.blockMatrix_apply_of_lt a (x := y) (x' := x') (lt_of_lt_of_le hlt hxy), Matrix.mul_zero]
    · rw [P.blockMatrix_apply_of_lt a (not_le.mp hxy), Matrix.zero_mul]

omit [DecidableEq Y] in
private theorem diffMatrix_apply {n : ℕ} (a : Fin n → A) (x x' : Fin (n + 1)) :
    P.diffMatrix a x x' = ∑ i : Fin n, if (x : ℕ) ≤ i ∧ (i : ℕ) < x' then
      P.blockMatrix (Function.update a i (dA (a i))) x x' else 0 := by
  by_cases h : (x : ℕ) ≤ x'
  · rw [diffMatrix, dite_eq_left h, P.ungradedStasheffDiff_block a h]
  · rw [diffMatrix, dite_eq_right h]
    exact (Finset.sum_eq_zero fun i _ => ite_eq_right (by omega)).symm

/-- **The differential terms along one path.** Along a path from `0` to `n`, replacing the entry
of each step by the differential terms of its block and summing over the steps is summing over
the inputs `aᵢ` the operations along the block matrix with `aᵢ` replaced by `dA aᵢ`. -/
private theorem sum_act_update_diffEntry {n k : ℕ} (a : Fin n → A) (i : Fin n)
    {x : Fin (k + 1) → Fin (n + 1)} (hx0 : x 0 = 0) (hxl : x (Fin.last k) = Fin.last n) :
    ∑ l : Fin k, (Mm.matrix Y).act k (Function.update
        (fun t => P.blockMatrix a (x t.castSucc) (x t.succ)) l
        (if (x l.castSucc : ℕ) ≤ i ∧ (i : ℕ) < x l.succ then
          P.blockMatrix (Function.update a i (dA (a i))) (x l.castSucc) (x l.succ) else 0)) =
      (Mm.matrix Y).act k (fun t => P.blockMatrix (Function.update a i (dA (a i)))
        (x t.castSucc) (x t.succ)) := by
  rcases Fin.exists_succ_lt_castSucc_or_existsUnique_castSucc_le_and_lt_succ (fun t => (x t : ℕ))
      (c := i) (by simp [hx0]) (by simp [hxl]) with ⟨l₀, hl₀⟩ | ⟨l₀, hl₀, huniq⟩
  · -- A decreasing step kills every term.
    rw [P.act_blockMatrix_eq_zero_of_lt Mm _ (Fin.lt_def.mpr hl₀)]
    exact Finset.sum_eq_zero fun l _ => P.act_update_blockMatrix_eq_zero_of_lt Mm a
      (Fin.lt_def.mpr hl₀) l fun h => by subst h; exact ite_eq_right (by omega)
  · -- Only the step across `i` contributes.
    rw [Finset.sum_eq_single l₀ (fun l _ hl => ((Mm.matrix Y).act k).map_coord_zero l (by
        rw [Function.update_self, ite_eq_right fun h => hl (huniq l h)]))
        (fun h => (h (Finset.mem_univ _)).elim), ite_eq_left hl₀,
      P.blockMatrix_update_comp a _ huniq]

/-- **The differential terms of the `A∞` relations of `M ⊠ P`, of a given length.** -/
private theorem sum_matrixAct_update_diffMatrix {n k : ℕ} (a : Fin n → A) (ψ : Y → M) :
    ∑ l : Fin k, ((Mm.matrix Y).matrixAct (Fin (n + 1)) k
        (Function.update (fun _ => P.blockMatrix a) l (P.diffMatrix a))) (Pi.single 0 ψ)
        (Fin.last n) =
      ∑ i : Fin n, P.cutSum (Mm.matrixAct Y k) n (Function.update a i (dA (a i))) ψ := by
  simp only [UngradedAInfinityRightModule.matrixAct_single_apply, cutSum_act_apply,
    Matrix.update_apply_path, P.diffMatrix_apply, MultilinearMap.map_update_sum,
    LinearMap.sum_apply]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : x 0 = 0 ∧ x (Fin.last k) = Fin.last n
  · simp only [hx, and_self, ↓reduceIte]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← LinearMap.sum_apply, P.sum_act_update_diffEntry Mm a i hx.1 hx.2]
  · simp [hx]

omit [DecidableEq Y] in
private theorem mulMatrix_eq_zero (a : Fin 0 → A) : P.mulMatrix a = 0 := by
  ext1 x x'
  rw [mulMatrix, Matrix.zero_apply]
  split_ifs with h
  · refine (ungradedStasheffMul_congr P.coeff (n := 0) (by omega)
      (a := fun l : Fin 0 => a ⟨x + l, by omega⟩) fun l => congrArg a (Fin.ext rfl)).trans ?_
    exact ungradedStasheffMul_zero _ _
  · rfl

omit [DecidableEq Y] in
private theorem mulMatrix_apply {m : ℕ} (a : Fin (m + 1) → A) (x x' : Fin (m + 2)) :
    P.mulMatrix a x x' = ∑ i : Fin m, if hi : (x : ℕ) ≤ i ∧ (i : ℕ) + 2 ≤ x' then
      P.blockMatrix (Fin.contractNth i.castSucc (· * ·) a) ⟨x, by omega⟩
        ⟨x' - 1, by have := x'.isLt; omega⟩ else 0 := by
  by_cases h : (x : ℕ) ≤ x'
  · rw [mulMatrix, dite_eq_left h, P.ungradedStasheffMul_block a h]
  · rw [mulMatrix, dite_eq_right h]
    exact (Finset.sum_eq_zero fun i _ => dite_eq_right (by omega)).symm

omit [DecidableEq Y] in
/-- The curvature of the block matrix lies in `twistMatrices`: its entries on and below the
diagonal vanish, by the structure relations of `P` (`curvature_blockMatrix`). -/
private theorem curvature_mem_twistMatrices [CharP R 2] {n : ℕ} (a : Fin n → A) :
    (dB.mapMatrix.mapMatrix : Matrix (Fin (n + 1)) (Fin (n + 1)) (Matrix Y Y B) →ₗ[R] _)
      (P.blockMatrix a) + P.blockMatrix a * P.blockMatrix a ∈ P.twistMatrices n := by
  rw [P.curvature_blockMatrix a]
  have h {x x' : Fin (n + 1)} (h : (x' : ℕ) ≤ x) : (P.diffMatrix a + P.mulMatrix a) x x' = 0 := by
    rw [Matrix.add_apply, P.diffMatrix_apply,
      Finset.sum_eq_zero fun i _ => ite_eq_right (by omega), zero_add]
    cases n with
    | zero => rw [P.mulMatrix_eq_zero, Matrix.zero_apply]
    | succ m =>
      exact (P.mulMatrix_apply a x x').trans
        (Finset.sum_eq_zero fun i _ => dite_eq_right (by omega))
  exact ⟨fun x x' hx => h hx.le, fun x => Or.inl (h le_rfl)⟩

/-- The values of the embedding of `0, …, m` into `0, …, m + 1` skipping `i + 1`. -/
private theorem val_succAbove_of_val_eq {m : ℕ} (i : Fin m) {p : Fin (m + 2)}
    (hp : (p : ℕ) = i + 1) (z : Fin (m + 1)) :
    ((p.succAbove z : Fin (m + 2)) : ℕ) = if (z : ℕ) ≤ i then (z : ℕ) else (z : ℕ) + 1 := by
  rw [Fin.val_succAbove, hp]
  exact if_congr Nat.lt_succ_iff rfl rfl

omit [DecidableEq Y] in
/-- Away from the contracted pair, the block matrix of the contracted tuple is that of the tuple,
read through the embedding skipping `i + 1`. -/
private theorem blockMatrix_contractNth {m : ℕ} (a : Fin (m + 1) → A) (i : Fin m)
    {p : Fin (m + 2)} (hp : (p : ℕ) = i + 1) {z z' : Fin (m + 1)}
    (h : ¬ ((z : ℕ) ≤ i ∧ (i : ℕ) < z')) :
    P.blockMatrix (Fin.contractNth i.castSucc (· * ·) a) z z' =
      P.blockMatrix a (p.succAbove z) (p.succAbove z') := by
  have hz := val_succAbove_of_val_eq i hp z
  have hz' := val_succAbove_of_val_eq i hp z'
  simp only [blockMatrix_apply]
  by_cases hzz : (z : ℕ) ≤ z'
  · by_cases hzi : (z' : ℕ) ≤ i
    · -- The block lies below the contracted pair.
      have e₁ : ((p.succAbove z : Fin (m + 2)) : ℕ) = z := by
        rw [hz]; exact ite_eq_left (by omega)
      have e₂ : ((p.succAbove z' : Fin (m + 2)) : ℕ) = z' := by
        rw [hz']; exact ite_eq_left hzi
      rw [dite_eq_left hzz, dite_eq_left (by rw [e₁, e₂]; exact hzz)]
      refine multilinearFamily_congr P.coeff (by rw [e₁, e₂]) fun l => ?_
      rw [Fin.contractNth_apply_of_lt _ _ _ _ (by simp only [Fin.val_castSucc]; omega)]
      refine congrArg a (Fin.ext ?_)
      simp only [Fin.val_castSucc, Fin.val_cast]
      rw [e₁]
    · -- The block lies above the contracted pair.
      have e₁ : ((p.succAbove z : Fin (m + 2)) : ℕ) = z + 1 := by
        rw [hz]; exact ite_eq_right (by omega)
      have e₂ : ((p.succAbove z' : Fin (m + 2)) : ℕ) = z' + 1 := by
        rw [hz']; exact ite_eq_right hzi
      rw [dite_eq_left hzz, dite_eq_left (by rw [e₁, e₂]; omega)]
      refine multilinearFamily_congr P.coeff (by rw [e₁, e₂]; omega) fun l => ?_
      rw [Fin.contractNth_apply_of_gt _ _ _ _ (by simp only [Fin.val_castSucc]; omega)]
      refine congrArg a (Fin.ext ?_)
      simp only [Fin.val_succ, Fin.val_cast]
      rw [e₁]
      omega
  · have hlt := Fin.lt_def.mp ((Fin.strictMono_succAbove p) (Fin.lt_def.mpr (not_le.mp hzz)))
    rw [dite_eq_right hzz, dite_eq_right (by omega)]

/-- **The product terms along one path.** Along a path from `0` to `m` in `0, …, m`, read in
`0, …, m + 1` through the embedding skipping `i + 1`, replacing the entry of each step by the
product term contracting `aᵢ` and `aᵢ₊₁` and summing over the steps gives the operation along
the block matrix of the contracted tuple. -/
private theorem sum_act_update_mulEntry {m k : ℕ} (a : Fin (m + 1) → A) (i : Fin m)
    {p : Fin (m + 2)} (hp : (p : ℕ) = i + 1)
    {y : Fin (k + 1) → Fin (m + 1)} (hy0 : y 0 = 0) (hyl : y (Fin.last k) = Fin.last m) :
    ∑ l : Fin k, (Mm.matrix Y).act k (Function.update
        (fun t => P.blockMatrix a (p.succAbove (y t.castSucc)) (p.succAbove (y t.succ))) l
        (if hi : ((p.succAbove (y l.castSucc) : Fin (m + 2)) : ℕ) ≤ i ∧
              (i : ℕ) + 2 ≤ p.succAbove (y l.succ)
          then P.blockMatrix (Fin.contractNth i.castSucc (· * ·) a)
            ⟨p.succAbove (y l.castSucc), by omega⟩
            ⟨(p.succAbove (y l.succ) : ℕ) - 1, by
              have := (p.succAbove (y l.succ)).isLt; omega⟩
          else 0)) =
      (Mm.matrix Y).act k (fun t =>
        P.blockMatrix (Fin.contractNth i.castSucc (· * ·) a) (y t.castSucc) (y t.succ)) := by
  have hv (z : Fin (m + 1)) := val_succAbove_of_val_eq i hp z
  rcases Fin.exists_succ_lt_castSucc_or_existsUnique_castSucc_le_and_lt_succ (fun t => (y t : ℕ))
      (c := i) (by simp [hy0]) (by simp [hyl]) with ⟨l₀, hl₀⟩ | ⟨l₀, hl₀, huniq⟩
  · -- A decreasing step kills every term.
    have hp₀ := Fin.strictMono_succAbove p (Fin.lt_def.mpr hl₀)
    rw [P.act_blockMatrix_eq_zero_of_lt Mm _ (Fin.lt_def.mpr hl₀)]
    exact Finset.sum_eq_zero fun l _ => P.act_update_blockMatrix_eq_zero_of_lt Mm a
      (x := fun t => p.succAbove (y t)) hp₀ l fun h => by
        subst h; exact dite_eq_right (by have := Fin.lt_def.mp hp₀; omega)
  · -- Only the step across the contracted pair contributes.
    rw [Finset.sum_eq_single l₀ (fun l _ hl => ((Mm.matrix Y).act k).map_coord_zero l (by
        rw [Function.update_self, dite_eq_right]
        rintro ⟨h₁, h₂⟩
        refine hl (huniq l ⟨?_, ?_⟩)
        · rw [hv] at h₁; split_ifs at h₁ <;> omega
        · rw [hv] at h₂; split_ifs at h₂ <;> omega))
        (fun h => (h (Finset.mem_univ _)).elim)]
    have h₁ : ((p.succAbove (y l₀.castSucc) : Fin (m + 2)) : ℕ) = y l₀.castSucc := by
      rw [hv]; exact ite_eq_left hl₀.1
    have h₂ : ((p.succAbove (y l₀.succ) : Fin (m + 2)) : ℕ) = y l₀.succ + 1 := by
      rw [hv]; exact ite_eq_right (by omega)
    rw [dite_eq_left (by omega)]
    congr 1
    funext t
    rcases eq_or_ne t l₀ with rfl | ht
    · rw [Function.update_self]
      congr 1
      · exact Fin.ext h₁
      · exact Fin.ext (by simp only; omega)
    · rw [Function.update_of_ne ht, P.blockMatrix_contractNth a i hp fun h => ht (huniq t h)]

/-- **Paths through `i + 1` carry no contracted pair at `i`.** Along a path in `0, …, m + 1`
visiting `i + 1`, no step carries both `aᵢ` and `aᵢ₊₁`, so replacing the entry of a step by the
product term contracting them gives zero. -/
private theorem sum_act_update_mulEntry_eq_zero {m k : ℕ} (a : Fin (m + 1) → A) (i : Fin m)
    {p : Fin (m + 2)} (hp : (p : ℕ) = i + 1) {x : Fin (k + 1) → Fin (m + 2)} {q : Fin (k + 1)}
    (hq : x q = p) :
    ∑ l : Fin k, (Mm.matrix Y).act k (Function.update
        (fun t => P.blockMatrix a (x t.castSucc) (x t.succ)) l
        (if hi : (x l.castSucc : ℕ) ≤ i ∧ (i : ℕ) + 2 ≤ x l.succ
          then P.blockMatrix (Fin.contractNth i.castSucc (· * ·) a) ⟨x l.castSucc, by omega⟩
            ⟨(x l.succ : ℕ) - 1, by have := (x l.succ).isLt; omega⟩
          else 0)) = 0 := by
  refine Finset.sum_eq_zero fun l _ => ?_
  by_cases hdec : ∃ l₀ : Fin k, x l₀.succ < x l₀.castSucc
  · -- A decreasing step kills the term.
    obtain ⟨l₀, hl₀⟩ := hdec
    exact P.act_update_blockMatrix_eq_zero_of_lt Mm a hl₀ l fun h => by
      subst h; exact dite_eq_right (by have := Fin.lt_def.mp hl₀; omega)
  · -- A nondecreasing path through `i + 1` has no step from at most `i` to at least `i + 2`.
    push Not at hdec
    have hm : Monotone x := Fin.monotone_iff_le_succ.mpr hdec
    refine ((Mm.matrix Y).act k).map_coord_zero l ?_
    rw [Function.update_self, dite_eq_right]
    rintro ⟨h₁, h₂⟩
    rcases le_or_gt q l.castSucc with hql | hql
    · have := Fin.le_def.mp (hm hql)
      rw [hq] at this
      omega
    · have := Fin.le_def.mp (hm (Fin.castSucc_lt_iff_succ_le.mp hql))
      rw [hq] at this
      omega

/-- **The product terms of the `A∞` relations of `M ⊠ P`, of a given length.** A path in
`0, …, m + 1` along which one step carries a contracted pair `aᵢ aᵢ₊₁` does not visit `i + 1`, so
it is a path in `0, …, m` read through the embedding skipping `i + 1`. -/
private theorem sum_matrixAct_update_mulMatrix {m k : ℕ} (a : Fin (m + 1) → A) (ψ : Y → M) :
    ∑ l : Fin k, ((Mm.matrix Y).matrixAct (Fin (m + 2)) k
        (Function.update (fun _ => P.blockMatrix a) l (P.mulMatrix a))) (Pi.single 0 ψ)
        (Fin.last (m + 1)) =
      ∑ i : Fin m, P.cutSum (Mm.matrixAct Y k) m (Fin.contractNth i.castSucc (· * ·) a) ψ := by
  simp only [UngradedAInfinityRightModule.matrixAct_single_apply, cutSum_act_apply,
    Matrix.update_apply_path, P.mulMatrix_apply, MultilinearMap.map_update_sum,
    LinearMap.sum_apply]
  -- Bring the sum over the contracted pairs `i` outside.
  simp only [← Finset.sum_filter]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun x _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Finset.sum_filter]
  -- For a fixed pair, compare the paths in `0, …, m` with those in `0, …, m + 1`.
  set p : Fin (m + 2) := ⟨i + 1, by omega⟩
  have hp : (p : ℕ) = i + 1 := rfl
  symm
  refine Fintype.sum_of_injective (fun y => p.succAbove ∘ y)
    (fun y y' h => funext fun q => Fin.succAbove_right_injective (congrFun h q)) _ _
    (fun x hx => ?_) fun y => ?_
  · -- A path through `i + 1` carries no contracted pair at `i`.
    split_ifs with hc
    · obtain ⟨q, hq⟩ : ∃ q, x q = p := by
        by_contra hq
        push Not at hq
        exact hx ⟨fun q => (Fin.exists_succAbove_eq (hq q)).choose,
          funext fun q => (Fin.exists_succAbove_eq (hq q)).choose_spec⟩
      rw [← LinearMap.sum_apply, P.sum_act_update_mulEntry_eq_zero Mm a i hp hq,
        LinearMap.zero_apply]
    · rfl
  · -- A path in `0, …, m` gives a path in `0, …, m + 1` with the same ends.
    have hc0 : p.succAbove (y 0) = 0 ↔ y 0 = 0 :=
      Fin.succAbove_eq_zero_iff (Fin.ne_of_val_ne (by rw [hp]; simp))
    have hcl : p.succAbove (y (Fin.last k)) = Fin.last (m + 1) ↔ y (Fin.last k) = Fin.last m :=
      Fin.succAbove_eq_last_iff (Fin.ne_of_val_ne (by rw [hp, Fin.val_last]; omega))
    simp only [Function.comp_apply]
    by_cases hy : y 0 = 0 ∧ y (Fin.last k) = Fin.last m
    · rw [ite_eq_left hy, ite_eq_left ⟨hc0.mpr hy.1, hcl.mpr hy.2⟩, ← LinearMap.sum_apply,
        P.sum_act_update_mulEntry Mm a i hp hy.1 hy.2]
    · rw [ite_eq_right hy, ite_eq_right fun h => hy ⟨hc0.mp h.1, hcl.mp h.2⟩]

/-- **The curvature insertions are the differential and product terms.** If the operations of the
matrix modules of `M` vanish from some arity on along the matrices of `twistMatrices`, inserting the
differential and product terms of the blocks once into the operations along the block matrix
gives the differential and product terms of the `A∞` relations of `M ⊠ P`. -/
private theorem sum_matrixAct_update_curvature {K n : ℕ} (hK : P.IsFiniteUpTo Mm K n)
    (a : Fin n → A) (ψ : Y → M) :
    (∑ k ∈ range K, ∑ l : Fin k, ((Mm.matrix Y).matrix (Fin (n + 1))).act k
        (Function.update (fun _ => P.blockMatrix a) l (P.diffMatrix a + P.mulMatrix a))
        (Pi.single 0 ψ)) (Fin.last n) =
      ungradedStasheffDiff (P.typeABoxAct Mm) dA n a ψ +
        ungradedStasheffMul (P.typeABoxAct Mm) n a ψ := by
  simp only [MultilinearMap.map_update_add, LinearMap.add_apply, Finset.sum_add_distrib,
    Finset.sum_apply, Pi.add_apply, UngradedAInfinityRightModule.matrix_act]
  congr 1
  · rw [ungradedStasheffDiff_apply]
    simp only [P.typeABoxAct_eq_sum Mm hK le_rfl, _root_.sum_apply, LinearMap.sum_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => P.sum_matrixAct_update_diffMatrix Mm a ψ
  · cases n with
    | zero =>
      rw [ungradedStasheffMul_zero_apply]
      refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => ?_
      rw [P.mulMatrix_eq_zero, MultilinearMap.map_update_zero, LinearMap.zero_apply,
        Pi.zero_apply]
    | succ m =>
      rw [ungradedStasheffMul_succ_apply]
      simp only [P.typeABoxAct_eq_sum Mm hK m.le_succ, _root_.sum_apply, LinearMap.sum_apply]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => P.sum_matrixAct_update_mulMatrix Mm a ψ

/-- **The box tensor product `M ⊠ P` of a type `A` module with a type `DA` bimodule.** Let `M` be
an `A∞` right module over `(B, dB)` and `P = ^B P_A` a type `DA` bimodule, over a ring of
characteristic two, and suppose that `P` is left bounded or that the operations of `M` vanish from
some arity on. The row vectors `Y → M`, standing for `∑ y, ψ y ⊗ y`, form an `A∞` right module over
`(A, dA)`. Its operation `m_{n+1}(ψ, a₁, …, aₙ)` (`TauCeti.TypeDAStructure.typeABoxAct`) sums, over
the ways of cutting `a₁, …, aₙ` into consecutive, possibly empty, blocks, the operations of the
matrix module of `M` on `ψ` and the coefficient matrices `δ` of `P` on the blocks. All row vectors
occur, since the tensor product is taken over `R` on the generators of `P`. When moreover `M` is
strictly unital for the units `ιB` of `B` and the idempotents `ιB s` are cycles, the box tensor
product over the idempotents is the restriction
`TauCeti.TypeDAStructure.typeABoxTensorModule`. -/
noncomputable def typeABoxModule [CharP R 2]
    (h : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm.act k = 0) :
    UngradedAInfinityRightModule dA (Y → M) where
  act := P.typeABoxAct Mm
  stasheff n a ψ := by
    -- The composite terms are the square of the twisted differential along the block matrix,
    -- which inserts its curvature once; by the structure relations of `P` the curvature is made of
    -- the differential and product terms of the blocks, and these insertions are the
    -- differential and product terms of the relation. In characteristic two the sum vanishes.
    obtain ⟨K, hK⟩ := P.exists_isFiniteUpTo Mm h n
    have hupd {E} (hE : E ∈ P.twistMatrices n) (k : ℕ) (hk : K ≤ k) (l : Fin k) :=
      hK k hk n le_rfl (Function.update (fun _ => P.blockMatrix a) l E)
        ((Function.forall_update_iff _ fun _ F => F ∈ P.twistMatrices n).2
          ⟨hE, fun _ _ => P.blockMatrix_mem_twistMatrices a⟩)
    rw [P.ungradedStasheffComp_typeABoxAct Mm h,
      ((Mm.matrix Y).matrix (Fin (n + 1))).twistedDifferential_twistedDifferential_eq_sum
        (fun k hk => hK k hk n le_rfl _ fun _ => P.blockMatrix_mem_twistMatrices a)
        (hupd (P.map_blockMatrix_mem_twistMatrices a)) (hupd (P.curvature_mem_twistMatrices a)),
      P.curvature_blockMatrix a, P.sum_matrixAct_update_curvature Mm hK]
    rw [add_assoc, add_self_eq_zero_of_charTwo R]

@[simp]
theorem typeABoxModule_act [CharP R 2] (h : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm.act k = 0) :
    (P.typeABoxModule Mm h).act = P.typeABoxAct Mm :=
  (rfl)

private theorem typeABoxAct_apply_of_isFiniteUpTo {K n : ℕ} (hK : P.IsFiniteUpTo Mm K n)
    (a : Fin n → A) (ψ : Y → M) :
    P.typeABoxAct Mm n a ψ = ∑ k ∈ range K, ∑ x : Fin (k + 1) → Fin (n + 1),
      if x 0 = 0 ∧ x (Fin.last k) = Fin.last n then
        (Mm.matrix Y).act k (fun t => P.blockMatrix a (x t.castSucc) (x t.succ)) ψ else 0 := by
  rw [P.typeABoxAct_eq_sum Mm hK le_rfl, _root_.sum_apply, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun k _ => (P.cutSum_act_apply Mm k n a ψ).trans
    ((Mm.matrix Y).matrixAct_single_apply (Fin (n + 1)) k _ 0 ψ (Fin.last n))

/-- **The operations of `M ⊠ P` as finite sums over paths.** If `P` is left bounded or the
operations of `M` vanish from some arity on, then for each `n` there is a `K₀` such that
`m_{n+1}(ψ, a₁, …, aₙ)` is, for every `K ≥ K₀`, the sum over the lengths `k < K` and the paths
`0 = x₀ → x₁ → ⋯ → x_k = n` of `m_{k+1}` of the matrix module of `M` on `ψ` and the entries of the
block matrix along the path. When the operations of `M` vanish from arity `K` on, this holds for
that `K` and all `n` (`TauCeti.TypeDAStructure.typeABoxAct_apply`). -/
theorem exists_forall_ge_typeABoxAct_apply
    (h : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm.act k = 0) (n : ℕ) :
    ∃ K₀, ∀ K, K₀ ≤ K → ∀ (a : Fin n → A) (ψ : Y → M),
      P.typeABoxAct Mm n a ψ = ∑ k ∈ range K, ∑ x : Fin (k + 1) → Fin (n + 1),
        if x 0 = 0 ∧ x (Fin.last k) = Fin.last n then
          (Mm.matrix Y).act k (fun t => P.blockMatrix a (x t.castSucc) (x t.succ)) ψ else 0 :=
  let ⟨K₀, hK₀⟩ := P.exists_isFiniteUpTo Mm h n
  ⟨K₀, fun _ hK => P.typeABoxAct_apply_of_isFiniteUpTo Mm (hK₀.mono hK)⟩

/-- **The operations of `M ⊠ P` as sums over paths.** If the operations of `M` vanish from arity
`K` on, `m_{n+1}(ψ, a₁, …, aₙ)` is the sum, over the lengths `k < K` and the paths
`0 = x₀ → x₁ → ⋯ → x_k = n`, of `m_{k+1}` of the matrix module of `M` on `ψ` and the entries of
the block matrix along the path; only the nondecreasing paths, which cut `a₁, …, aₙ` into the
blocks between consecutive `xⱼ`, contribute. -/
theorem typeABoxAct_apply {K : ℕ} (hK : ∀ k, K ≤ k → Mm.act k = 0) (n : ℕ) (a : Fin n → A)
    (ψ : Y → M) :
    P.typeABoxAct Mm n a ψ = ∑ k ∈ range K, ∑ x : Fin (k + 1) → Fin (n + 1),
      if x 0 = 0 ∧ x (Fin.last k) = Fin.last n then
        (Mm.matrix Y).act k (fun t => P.blockMatrix a (x t.castSucc) (x t.succ)) ψ else 0 :=
  P.typeABoxAct_apply_of_isFiniteUpTo Mm (P.isFiniteUpTo_of_act_eq_zero Mm hK n) a ψ

/-- **Naturality of `M ⊠ P` in `M`.** A linear map `e : M → M'` intertwining the operations of two
`A∞` modules intertwines the operations of `M ⊠ P` and `M' ⊠ P`, applied to the row vectors
entrywise, when `P` is left bounded or the operations of both modules vanish from some arity on. -/
theorem typeABoxAct_comp_apply {M' : Type*} [AddCommGroup M'] [Module R M']
    (Mm' : UngradedAInfinityRightModule dB M') (e : M →ₗ[R] M')
    (he : ∀ n a m, Mm'.act n a (e m) = e (Mm.act n a m))
    (h : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm.act k = 0)
    (h' : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm'.act k = 0) (n : ℕ) (a : Fin n → A)
    (ψ : Y → M) (y : Y) :
    P.typeABoxAct Mm' n a (fun y => e (ψ y)) y = e (P.typeABoxAct Mm n a ψ y) := by
  obtain ⟨K, hK⟩ := P.exists_forall_ge_typeABoxAct_apply Mm h n
  obtain ⟨K', hK'⟩ := P.exists_forall_ge_typeABoxAct_apply Mm' h' n
  rw [hK' (max K K') (le_max_right _ _), hK (max K K') (le_max_left _ _)]
  simp only [Finset.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun x _ => ?_
  split_ifs
  · rw [UngradedAInfinityRightModule.matrix_act, UngradedAInfinityRightModule.matrix_act,
      UngradedAInfinityRightModule.matrixAct_apply, UngradedAInfinityRightModule.matrixAct_apply,
      map_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs
    · exact he _ _ _
    · exact (map_zero e).symm
  · exact (map_zero e).symm

/-- **The operations of `M ⊠ P` vanish from some arity on when those of `M` and `P` do.** If the
operations of `M` vanish from arity `K` on and those of `P` from arity `L` on, those of `M ⊠ P`
vanish beyond arity `K * L`: a cut of `a₁, …, aₙ` into fewer than `K` blocks has a decreasing step
or a block of length at least `L` once `n > K * L`. -/
theorem typeABoxAct_eq_zero_of_mul_lt {K L : ℕ} (hK : ∀ k, K ≤ k → Mm.act k = 0)
    (hL : ∀ l, L ≤ l → P.coeff l = 0) {n : ℕ} (hn : K * L < n) : P.typeABoxAct Mm n = 0 := by
  refine MultilinearMap.ext fun a => LinearMap.ext fun ψ => ?_
  rw [P.typeABoxAct_apply Mm hK, zero_apply, LinearMap.zero_apply]
  refine Finset.sum_eq_zero fun k hk => Finset.sum_eq_zero fun x _ => ?_
  split_ifs with hx
  · obtain ⟨t, ht⟩ := P.exists_blockMatrix_apply_eq_zero hL a hx.1 hx.2
      ((Nat.mul_le_mul_right L (Finset.mem_range.mp hk).le).trans_lt hn)
    rw [((Mm.matrix Y).act k).map_coord_zero t ht, LinearMap.zero_apply]
  · rfl

/-- The operations of `M ⊠ P` vanish from some arity on when those of `M` and `P` do, so that
`M ⊠ P` can be paired again. -/
theorem exists_forall_ge_typeABoxModule_act_eq_zero [CharP R 2]
    (hM : ∃ K, ∀ k, K ≤ k → Mm.act k = 0) (hP : ∃ L, ∀ l, L ≤ l → P.coeff l = 0) :
    ∃ K, ∀ k, K ≤ k → (P.typeABoxModule Mm (Or.inr hM)).act k = 0 :=
  let ⟨K, hK⟩ := hM
  let ⟨L, hL⟩ := hP
  ⟨K * L + 1, fun k hk => by
    rw [typeABoxModule_act, P.typeABoxAct_eq_zero_of_mul_lt Mm hK hL (by omega)]⟩

variable {P} in
/-- If the conditions that the operations of `M` and of `P` vanish from some arity on both have the
alternative `p`, so does that for `M ⊠ P`. When `M ⊠ P` is the first factor of a box tensor product,
`p` says that the second factor is bounded. -/
theorem or_exists_forall_ge_typeABoxModule_act_eq_zero [CharP R 2] {p : Prop}
    (hMP : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm.act k = 0)
    (hM : p ∨ ∃ K, ∀ k, K ≤ k → Mm.act k = 0) (hP : p ∨ ∃ L, ∀ l, L ≤ l → P.coeff l = 0) :
    p ∨ ∃ K, ∀ k, K ≤ k → (P.typeABoxModule Mm hMP).act k = 0 :=
  (or_and_left.mpr ⟨hM, hP⟩).imp_right fun h =>
    P.exists_forall_ge_typeABoxModule_act_eq_zero Mm h.1 h.2

/-- **For a differential module, `M ⊠ P` is `TauCeti.TypeDAStructure.boxModule`.**
A differential module, viewed as an `A∞` module, has no operations beyond `m₂`, so only the cuts
of `a₁, …, aₙ` into at most one block contribute: `m₁ ψ = dM ψ + ψ ⬝ δ₀` and
`m_{n+1}(ψ, a) = ψ ⬝ δₙ(a)`. -/
theorem typeABoxModule_toUngradedAInfinityRightModule [CharP R 2] [Module Bᵐᵒᵖ M]
    [SMulCommClass R Bᵐᵒᵖ M] [IsScalarTower R Bᵐᵒᵖ M] {dM : M →ₗ[R] M}
    (hM : IsUngradedDGRightModule dB dM) :
    P.typeABoxModule hM.toUngradedAInfinityRightModule
        (Or.inr ⟨2, fun _ => hM.toUngradedAInfinityRightModule_act_eq_zero_of_two_le⟩) =
      P.boxModule hM := by
  refine UngradedAInfinityRightModule.ext (funext fun n => MultilinearMap.ext fun a =>
    LinearMap.ext fun ψ => funext fun z => ?_)
  rw [typeABoxModule_act, P.typeABoxAct_eq_sum _ (P.isFiniteUpTo_of_act_eq_zero _
    (fun _ => hM.toUngradedAInfinityRightModule_act_eq_zero_of_two_le) n) le_rfl,
    boxModule_act_apply]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, _root_.add_apply,
    LinearMap.add_apply, Pi.add_apply, cutSum_act_apply]
  congr 1
  · -- The empty cut, with no block, contributes the differential of `M` when `n = 0`.
    rw [UngradedAInfinityRightModule.matrixAct_zero_apply, UngradedAInfinityRightModule.matrix_act,
      UngradedAInfinityRightModule.matrixAct_zero_apply,
      IsUngradedDGRightModule.toUngradedAInfinityRightModule_act_zero, Pi.single_apply]
    have hlast : Fin.last n = 0 ↔ n = 0 := by simp [Fin.ext_iff]
    split_ifs with h₁ h₂ h₂
    · rfl
    · exact absurd (hlast.mp h₁) h₂
    · exact absurd (hlast.mpr h₂) h₁
    · simp
  · -- The cut into a single block contributes the right action of `δₙ(a)`.
    rw [UngradedAInfinityRightModule.matrixAct_one_apply,
      Fintype.sum_eq_single 0 fun x hx => by rw [Pi.single_eq_of_ne hx, map_zero],
      Pi.single_eq_same, UngradedAInfinityRightModule.matrix_act,
      UngradedAInfinityRightModule.matrixAct_one_apply,
      continuationMap_apply (R := R) (M := M) (P.coeff n a)]
    have hΓ : P.blockMatrix a 0 (Fin.last n) = P.coeff n a := by
      rw [P.blockMatrix_apply_of_le a (by simp)]
      exact multilinearFamily_congr P.coeff (by simp) fun l =>
        congrArg a (Fin.ext (by simp only [Fin.val_zero, zero_add]; rfl))
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [IsUngradedDGRightModule.toUngradedAInfinityRightModule_act_one, hΓ]

/-! ### Strict units -/

section StrictUnit

variable {T : Type*} [DecidableEq T] {ιA : T → A} {idemA : Y → T}

/-- **A block through an idempotent input kills its cut.** Let `M` be strictly unital for the
units `ιB` and `P` strictly unital for the idempotents `ιA`, and let the step `t` of a cut of
`a₁, …, aₙ` contain an input `aᵢ = ιA s`. If that block has length at least two, its coefficient
matrix vanishes. If it is `aᵢ` alone, its coefficient matrix `δ¹₂(·, ιA s)` has only units and
zeros as entries, which kill the operation `m_{k+1}` of the matrix module for `k ≥ 2`. -/
private theorem matrix_act_blockMatrix_eq_zero_of_eq_idem (hMm : Mm.IsStrictlyUnital ιB)
    (hPu : P.IsStrictlyUnital ιA idemA) {n k : ℕ} {a : Fin n → A} {i : Fin n} {s : T}
    (hi : a i = ιA s) {x : Fin (k + 1) → Fin (n + 1)} {t : Fin k}
    (ht : (x t.castSucc : ℕ) ≤ i ∧ (i : ℕ) < x t.succ)
    (hk : 2 ≤ k ∨ 2 ≤ (x t.succ : ℕ) - x t.castSucc) :
    (Mm.matrix Y).act k (fun t => P.blockMatrix a (x t.castSucc) (x t.succ)) = 0 := by
  have hle : (x t.castSucc : ℕ) ≤ x t.succ := by omega
  by_cases hL : 2 ≤ (x t.succ : ℕ) - x t.castSucc
  · -- A block of length at least two through `ιA s` has vanishing coefficient matrix.
    refine ((Mm.matrix Y).act k).map_coord_zero t ?_
    rw [P.blockMatrix_apply_of_le a hle]
    exact hPu.coeff_eq_zero hL _ ⟨i - x t.castSucc, by omega⟩ s
      (by rw [← hi]; exact congrArg a (Fin.ext (by simp only; omega)))
  · -- The block `aᵢ = ιA s` alone has only units and zeros as entries.
    have hcoeff : P.blockMatrix a (x t.castSucc) (x t.succ) = P.coeff 1 fun _ => ιA s := by
      rw [P.blockMatrix_apply_of_le a hle]
      exact P.coeff_congr (by omega) fun l => by
        rw [← hi]
        exact congrArg a (Fin.ext (by have := l.isLt; simp only; omega))
    refine hMm.matrix_act_eq_zero Y (hk.resolve_right hL) (i := t) fun y y' => ?_
    rw [hcoeff, hPu.coeff_one_apply]
    split_ifs
    · exact Or.inr ⟨_, rfl⟩
    · exact Or.inl rfl

/-- **`M ⊠ P` is strictly unital** when `M` is strictly unital for the units `ιB` of `B` and `P` is
strictly unital for the idempotents `ιA` of `A`: the operations `m_{n+1}`, `n ≥ 2`, of `M ⊠ P`
vanish as soon as some input is an idempotent `ιA s`. -/
theorem isStrictlyUnital_typeABoxModule [CharP R 2] (hMm : Mm.IsStrictlyUnital ιB)
    (hPu : P.IsStrictlyUnital ιA idemA)
    (h : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm.act k = 0) :
    (P.typeABoxModule Mm h).IsStrictlyUnital ιA := by
  refine (UngradedAInfinityRightModule.isStrictlyUnital_iff _).2 fun n hn a i s hi => ?_
  refine LinearMap.ext fun ψ => ?_
  obtain ⟨K, hK⟩ := P.exists_forall_ge_typeABoxAct_apply Mm h n
  rw [typeABoxModule_act, hK K le_rfl, LinearMap.zero_apply]
  refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun x _ => ?_
  split_ifs with hx
  · -- Some step of the cut passes over the idempotent input `aᵢ`.
    obtain ⟨t, ht⟩ := Fin.exists_castSucc_le_and_lt_succ (fun t => (x t : ℕ)) (c := i)
      (by simp [hx.1]) (by simp [hx.2])
    refine (congrArg (· ψ) (P.matrix_act_blockMatrix_eq_zero_of_eq_idem Mm hMm hPu hi ht ?_)).trans
      (LinearMap.zero_apply ψ)
    -- A cut into a single block has a block of length `n ≥ 2`.
    by_contra! h
    obtain rfl : k = 1 := by have := t.isLt; omega
    obtain rfl : t = 0 := Subsingleton.elim _ _
    have h0 : ((x (0 : Fin 1).castSucc : Fin (n + 1)) : ℕ) = 0 := by simp [hx.1]
    have h1 : ((x (0 : Fin 1).succ : Fin (n + 1)) : ℕ) = n := by
      rw [show (0 : Fin 1).succ = Fin.last 1 from rfl, hx.2, Fin.val_last]
    omega
  · rfl

/-- **The operation `m₂(·, ιA s)` of `M ⊠ P`.** When `P` is left bounded or the operations of `M`
vanish from some arity on, `M` is strictly unital for the units `ιB` and `P` is strictly unital for
the idempotents `ιA`, the operation `m₂` of `M ⊠ P` with input `ιA s`
keeps the components `ψ y` at the generators `y` with right idempotent `s`, multiplied by the left
idempotent `ιB (idem y)` of `y`, and kills the others: only the cut of `ιA s` into a single block
contributes, through `δ¹₂(y, ιA s) = ιB (idem y) ⊗ y`. -/
theorem typeABoxAct_one_idem_apply (hMm : Mm.IsStrictlyUnital ιB)
    (hPu : P.IsStrictlyUnital ιA idemA)
    (h : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm.act k = 0) (s : T) (ψ : Y → M) (y' : Y) :
    P.typeABoxAct Mm 1 (fun _ => ιA s) ψ y' =
      if idemA y' = s then Mm.act 1 (fun _ => ιB (P.idem y')) (ψ y') else 0 := by
  obtain ⟨K, hK⟩ := P.exists_forall_ge_typeABoxAct_apply Mm h 1
  rw [hK (max K 2) (le_max_left _ _),
    Finset.sum_apply, Finset.sum_eq_single 1 (fun k _ hk => ?_)
      (fun h => absurd (Finset.mem_range.mpr (by omega)) h)]
  · -- The cut into the single block `ιA s` contributes `m₂(ψ, δ¹₂(·, ιA s))`.
    rw [Finset.sum_apply, Fintype.sum_eq_single (fun t => t) fun x hx => ?_, ite_eq_left ⟨rfl, rfl⟩]
    · have hF : (fun t : Fin 1 => P.blockMatrix (fun _ : Fin 1 => ιA s) t.castSucc t.succ) =
          fun _ => P.coeff 1 fun _ => ιA s := funext fun t => by
        rw [P.blockMatrix_apply_of_le _ (by simp)]
        exact P.coeff_congr (by simp) fun _ => rfl
      rw [hF, UngradedAInfinityRightModule.matrix_act,
        UngradedAInfinityRightModule.matrixAct_one_apply, Fintype.sum_eq_single y' fun y hy => by
          rw [hPu.coeff_one_apply, ite_eq_right fun h => hy h.1, (Mm.act 1).map_coord_zero 0 rfl,
            LinearMap.zero_apply], hPu.coeff_one_apply]
      by_cases hs : idemA y' = s
      · rw [ite_eq_left ⟨rfl, hs⟩, ite_eq_left hs]
      · rw [ite_eq_right fun h => hs h.2, ite_eq_right hs, (Mm.act 1).map_coord_zero 0 rfl,
          LinearMap.zero_apply]
    · -- The only path from `0` to `1` in one step is the identity.
      split_ifs with h
      · exact absurd (funext fun t => by
          fin_cases t
          · exact h.1
          · exact h.2) hx
      · rfl
  · -- Every other cut vanishes: there is none into no block, and a cut into `k ≥ 2` blocks
    -- passes the idempotent input on a step `t`.
    rw [Finset.sum_apply]
    refine Finset.sum_eq_zero fun x _ => ?_
    split_ifs with hx
    · obtain ⟨t, ht⟩ := Fin.exists_castSucc_le_and_lt_succ (fun t => (x t : ℕ)) (c := 0)
        (by simp [hx.1]) (by simp [hx.2])
      have hk2 : 2 ≤ k := by
        by_contra! h
        obtain rfl : k = 0 := by omega
        exact t.elim0
      rw [P.matrix_act_blockMatrix_eq_zero_of_eq_idem Mm hMm hPu (i := 0) rfl
        (by simpa using ht) (Or.inl hk2), LinearMap.zero_apply, Pi.zero_apply]
    · rfl

end StrictUnit

end TypeDAStructure

end TauCeti
