/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Multilinear.Curry
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.TensorAlgebra.Basic
public import TauCeti.Algebra.Homology.AInfinity.Module.Right.Ungraded
import TauCeti.Algebra.BigOperators.Fin
import TauCeti.Algebra.BigOperators.Fin.ProdPath
import TauCeti.Data.Fin.StrictMono
import TauCeti.Data.Fin.Tuple.Basic
import TauCeti.Data.Matrix.Update
import TauCeti.LinearAlgebra.Multilinear.Comp.Split
import TauCeti.LinearAlgebra.Pi.Prod
import TauCeti.LinearAlgebra.TensorAlgebra.MatrixPower

/-!
# The matrix module of an ungraded `A∞` right module

Let `M` be an ungraded `A∞` right module over an algebra `A` with differential `d`
(`TauCeti.UngradedAInfinityRightModule`). The row vectors `X → M`, for a finite type `X`, form an
`A∞` module over the matrix algebra `Matrix X X A` with the entrywise differential
(`TauCeti.UngradedAInfinityRightModule.matrix`): `m_{n+1}(φ, F₁, …, Fₙ)` has `z`-component the
sum, over the paths `x₀ → x₁ → ⋯ → xₙ = z` in `X`, of `m_{n+1}(φ x₀, F₁ x₀ x₁, …, Fₙ xₙ₋₁ xₙ)`
(`TauCeti.UngradedAInfinityRightModule.matrixAct`). The composite terms concatenate paths and the
product terms insert a vertex into a path. These path sums make sense for any family of
multilinear maps (`TauCeti.ungradedMatrixAct`), and the terms of the relations of the path sums
are the sums over paths of the terms of the relations of the family
(`TauCeti.ungradedStasheffComp_ungradedMatrixAct`,
`TauCeti.ungradedStasheffDiff_ungradedMatrixAct`,
`TauCeti.ungradedStasheffMul_ungradedMatrixAct`), which also gives the matrix bimodule of an
`A∞` bimodule. The first or the last step of the paths can be split off
(`TauCeti.ungradedMatrixAct_succ_apply_eq_sum_curryLeft`,
`TauCeti.ungradedMatrixAct_succ_apply_eq_sum_curryRight`), so path sums that vanish along a window
of consecutive matrices vanish along the whole tuple
(`TauCeti.ungradedMatrixAct_eq_zero_of_window`).

If no matrix has an entry into the range of an
embedding `Y → X` from outside it, the components of the operations on that range are those of
the matrix module of `Y` (`TauCeti.UngradedAInfinityRightModule.matrixAct_apply_of_injective`);
if no matrix has an entry out of the range, the same holds on row vectors supported on the range
(`TauCeti.UngradedAInfinityRightModule.matrixAct_apply_of_injective_of_forall_notMem_range`).
For block upper-triangular matrices on `X ⊕ Y`, paths never return from `Y` to `X`; this
restricts the operations to `X` and to `Y`
(`TauCeti.UngradedAInfinityRightModule.matrixAct_apply_inl`,
`TauCeti.UngradedAInfinityRightModule.matrixAct_sumElim_zero_apply_inr`). These restrictions hold
for the path sums `TauCeti.ungradedMatrixAct` of any multilinear family
(`TauCeti.ungradedMatrixAct_apply_of_injective`, `TauCeti.ungradedMatrixAct_apply_inl`,
`TauCeti.ungradedMatrixAct_eq_zero_and_eq_zero_of_fromBlocks_eq_zero`), such as the operations
of an `A∞` bimodule with fixed left inputs. A path from `X` to `Y` crosses the off-diagonal
block exactly once
(`TauCeti.UngradedAInfinityRightModule.sum_matrixAct_update_fromBlocks_apply_inr`). On a product
`Y × X`, a path is a path in `X` together with one in `Y`, so the matrix module of `Y × X` is
the matrix module over `X` of the matrix module of `Y`
(`TauCeti.UngradedAInfinityRightModule.matrixAct_prod_apply`).

The matrix module of a strictly unital module is strictly unital for the diagonal matrices of
units (`TauCeti.UngradedAInfinityRightModule.IsStrictlyUnital.matrix`); more generally its higher
operations vanish when one input matrix has only units and zeros as entries
(`TauCeti.UngradedAInfinityRightModule.IsStrictlyUnital.matrix_act_eq_zero`). In characteristic two,
along a matrix `β`, the `z`-component of the twisted differential is fixed by `m₂(·, ι s)` as soon
as `ι s` is a cycle, is a right unit for the column `z` of `β` and fixes the `z`-component of the
input; see
`TauCeti.UngradedAInfinityRightModule.IsStrictlyUnital.act_one_matrix_twistedDifferential_apply`.

Twisting the matrix module by the coefficient matrix of a type `D` structure gives the box tensor
product of bordered Heegaard Floer homology; see `TauCeti.LowDimTopology.Bordered.TypeA.Basic`.

## Main definitions

* `TauCeti.ungradedMatrixAct`: the sums of a multilinear map along the paths of matrices.
* `TauCeti.UngradedAInfinityRightModule.matrixAct` and
  `TauCeti.UngradedAInfinityRightModule.matrix`: the `A∞` module of row vectors over the matrix
  algebra.

## Main results

* `TauCeti.ungradedMatrixAct_apply_eq_sum_apply`: the components of a path sum, sorted by the
  starting points of the paths.
* `TauCeti.UngradedAInfinityRightModule.matrixAct_apply`: the components of the matrix operations
  are sums over paths.
* `TauCeti.UngradedAInfinityRightModule.matrixAct_eq_zero_of_act_eq_zero` and
  `TauCeti.UngradedAInfinityRightModule.matrixAct_eq_zero_of_lt`: the matrix operations vanish
  when those of `M` do, and along `n` matrices whose nonzero entries strictly increase a height, if
  `n` exceeds every height.
* `TauCeti.ungradedMatrixAct_eq_zero_of_window`: path sums that vanish along a window of the
  matrices vanish.
* `TauCeti.ungradedMatrixAct_prod_apply`: path sums over a product are iterated path sums.
* `TauCeti.map_ι_pow_eq_zero_of_ungradedMatrixAct_eq_zero` and
  `TauCeti.ungradedMatrixAct_eq_zero_of_map_ι_pow_eq_zero`: the path sums along `n` copies of a
  matrix vanish exactly when its `n`-th power over the tensor algebra does.
* `TauCeti.ungradedMatrixAct_update_eq_zero_of_map_ι_pow_eq_zero`: long path sums along a matrix
  nilpotent over the tensor algebra still vanish after replacing one of its copies.
* `TauCeti.UngradedAInfinityRightModule.matrixAct_apply_of_injective` and
  `TauCeti.UngradedAInfinityRightModule.matrixAct_apply_of_injective_of_forall_notMem_range`: the
  matrix operations restrict along an embedding whose range no path enters, respectively, on row
  vectors supported on the range, along one whose range no path leaves.
* `TauCeti.UngradedAInfinityRightModule.sum_matrixAct_update_fromBlocks_apply_inr`: along block
  upper-triangular matrices, paths from `X` to `Y` see the off-diagonal block exactly once.
* `TauCeti.UngradedAInfinityRightModule.matrixAct_prod_apply`: the matrix module of `Y × X` is
  the matrix module over `X` of the matrix module of `Y`.
* `TauCeti.UngradedAInfinityRightModule.twistedDifferential_prod_apply`,
  `TauCeti.UngradedAInfinityRightModule.twistedDifferential_matrix_matrix_apply` and
  `TauCeti.UngradedAInfinityRightModule.twistedDifferential_reindex_apply`: twisted differentials
  of matrix modules over a product, in both directions, and along a bijection of the indices.
* `TauCeti.UngradedAInfinityRightModule.IsStrictlyUnital.act_one_matrix_twistedDifferential_apply`:
  in characteristic two, a cycle `ι s` that fixes a column of `β` and the corresponding component of
  the input fixes that component of the twisted differential.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bordered Heegaard Floer homology*, Mem. Amer.
  Math. Soc. **254** (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687),
  Chapter 2 (`A∞` modules over `𝔽₂`, their strict unitality, and the box tensor product).
-/

public section

open Finset MulOpposite

namespace TauCeti

variable {R A M : Type*} [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M] [Module R M]

/-! ### Sums over paths of a matrix algebra -/

section MatrixPath

variable (X : Type*) [Fintype X] [DecidableEq X] {M' M'' : Type*} [AddCommGroup M'] [Module R M']
  [AddCommGroup M''] [Module R M'']

/-- **Summing along paths.** A multilinear map `f : A^{⊗ n} → Hom(M, M')` gives the multilinear
map `Matrix X X A^{⊗ n} → Hom(X → M, X → M')` sending `F₁, …, Fₙ` and a row vector `φ : X → M` to
the row vector whose `z`-component is the sum, over the paths `x₀ → x₁ → ⋯ → xₙ = z` in `X`, of
`f(F₁ x₀ x₁, …, Fₙ xₙ₋₁ xₙ)(φ x₀)` (`TauCeti.ungradedMatrixAct_apply`). It is linear in `f`.
Applied to the operations of an `A∞` module it gives the operations of its matrix module
(`TauCeti.UngradedAInfinityRightModule.matrixAct`), applied to those of an `A∞` bimodule, the
operations of its matrix bimodule, and applied to the components of a morphism of `A∞` bimodules,
those of the morphism of matrix bimodules. -/
noncomputable def ungradedMatrixAct (n : ℕ) :
    MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] M') →ₗ[R]
      MultilinearMap (RingHom.id R) (fun _ : Fin n => Matrix X X A) ((X → M) →ₗ[R] X → M') where
  toFun f := ∑ x : Fin (n + 1) → X,
    (LinearMap.llcomp R (X → M) M' (X → M') (LinearMap.single R (fun _ => M') (x (Fin.last n))) ∘ₗ
      LinearMap.lcomp R M' (LinearMap.proj (x 0))).compMultilinearMap
      (f.compLinearMap fun l => Matrix.entryLinearMap R A (x l.castSucc) (x l.succ))
  map_add' f g := by
    ext F φ : 2
    simp [sum_add_distrib]
  map_smul' c f := by
    ext F φ : 2
    simp [smul_sum]

/-- The `z`-component of the path sum of `f` at `F₁, …, Fₙ` and `φ` is the sum over the paths
`x₀ → ⋯ → xₙ = z` of `f(F₁ x₀ x₁, …, Fₙ xₙ₋₁ xₙ)(φ x₀)`. -/
theorem ungradedMatrixAct_apply (n : ℕ)
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] M'))
    (F : Fin n → Matrix X X A) (φ : X → M) (z : X) :
    ungradedMatrixAct X n f F φ z = ∑ x : Fin (n + 1) → X,
      if x (Fin.last n) = z then f (fun l => F l (x l.castSucc) (x l.succ)) (φ (x 0)) else 0 := by
  simp only [ungradedMatrixAct, LinearMap.coe_mk, AddHom.coe_mk, _root_.sum_apply,
    LinearMap.sum_apply, Finset.sum_apply, LinearMap.compMultilinearMap_apply,
    MultilinearMap.compLinearMap_apply, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.lcomp_apply, LinearMap.llcomp_apply, LinearMap.coe_single, LinearMap.coe_proj,
    Function.eval, Matrix.entryLinearMap_apply, Pi.single_apply, eq_comm]

/-- The `z`-component of the path sum of `f` at `F₁, …, Fₙ`, on the row vector with entry `φ` at
`x₀` and zeros elsewhere, is the sum over the paths `x₀ → ⋯ → xₙ = z` starting at `x₀` of
`f(F₁ x₀ x₁, …, Fₙ xₙ₋₁ xₙ)(φ)`. -/
theorem ungradedMatrixAct_single_apply (n : ℕ)
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] M'))
    (F : Fin n → Matrix X X A) (x₀ : X) (φ : M) (z : X) :
    ungradedMatrixAct X n f F (Pi.single x₀ φ) z = ∑ x : Fin (n + 1) → X,
      if x 0 = x₀ ∧ x (Fin.last n) = z then f (fun l => F l (x l.castSucc) (x l.succ)) φ
      else 0 := by
  rw [ungradedMatrixAct_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx0 : x 0 = x₀ <;> simp [hx0]

/-- The `z`-component of the path sum of `f` at `F₁, …, Fₙ` and `φ`, sorted by the starting points
`a` of the paths: the sum over `a` of the sum over the paths `a = x₀ → ⋯ → xₙ = z` of
`f(F₁ x₀ x₁, …, Fₙ xₙ₋₁ xₙ)`, applied to `φ a`. -/
theorem ungradedMatrixAct_apply_eq_sum_apply (n : ℕ)
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] M'))
    (F : Fin n → Matrix X X A) (φ : X → M) (z : X) :
    ungradedMatrixAct X n f F φ z = ∑ a, (∑ x : Fin (n + 1) → X,
      if x 0 = a ∧ x (Fin.last n) = z then f (fun l => F l (x l.castSucc) (x l.succ)) else 0)
        (φ a) := by
  rw [ungradedMatrixAct_apply]
  simp only [LinearMap.sum_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_eq_single (x 0) fun a ha => by
    rw [ite_eq_right fun h => ha h.1.symm, LinearMap.zero_apply]]
  simp only [true_and]
  split_ifs <;> rfl

/-- **Composing path sums.** The `z`-component of the path sum of `g` at `G₁, …, Gⱼ` applied to
the path sum of `f` at `F₁, …, Fᵢ` and `φ` is the sum over the paths `w₀ → ⋯ → wᵢ₊ⱼ = z` of
`g(G₁ wᵢ wᵢ₊₁, …)(f(F₁ w₀ w₁, …)(φ w₀))`. -/
theorem ungradedMatrixAct_ungradedMatrixAct_apply {i j n : ℕ} (h : i + j = n)
    (g : MultilinearMap (RingHom.id R) (fun _ : Fin j => A) (M' →ₗ[R] M''))
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin i => A) (M →ₗ[R] M'))
    (G : Fin j → Matrix X X A) (F : Fin i → Matrix X X A) (φ : X → M) (z : X) :
    ungradedMatrixAct X j g G (ungradedMatrixAct X i f F φ) z = ∑ w : Fin (n + 1) → X,
      if w (Fin.last n) = z then
        g (fun l => G l (w ⟨i + l, by have := l.isLt; omega⟩)
          (w ⟨i + l + 1, by have := l.isLt; omega⟩))
          (f (fun l => F l (w ⟨l, by have := l.isLt; omega⟩)
            (w ⟨l + 1, by have := l.isLt; omega⟩)) (φ (w 0)))
      else 0 := by
  simp only [ungradedMatrixAct_apply]
  exact MultilinearMap.sum_ite_apply_sum_ite_eq_sum h g f G F φ z

section Comp

variable (act : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] M))

/-- The composite terms of the path sums of a family are sums over paths of its composite
terms. -/
theorem ungradedStasheffComp_ungradedMatrixAct (n : ℕ) (F : Fin n → Matrix X X A) (φ : X → M)
    (z : X) :
    ungradedStasheffComp (fun k => ungradedMatrixAct X k (act k)) n F φ z =
      ∑ x : Fin (n + 1) → X, if x (Fin.last n) = z then
        ungradedStasheffComp act n (fun l => F l (x l.castSucc) (x l.succ)) (φ (x 0))
      else 0 := by
  simp only [ungradedStasheffComp_def, Finset.sum_apply]
  rw [sum_congr rfl fun k _ => ungradedMatrixAct_ungradedMatrixAct_apply X
    (Nat.add_sub_of_le (Nat.lt_succ_iff.mp k.isLt)) _ _ _ _ φ z, sum_comm]
  refine sum_congr rfl fun x _ => ?_
  split_ifs
  · rfl
  · simp

end Comp

variable (act : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] M'))

/-- The differential terms of the path sums of a family, for the entrywise differential, are sums
over paths of its differential terms. -/
theorem ungradedStasheffDiff_ungradedMatrixAct (d : A →ₗ[R] A) (n : ℕ) (F : Fin n → Matrix X X A)
    (φ : X → M) (z : X) :
    ungradedStasheffDiff (fun k => ungradedMatrixAct X k (act k))
        (d.mapMatrix : Matrix X X A →ₗ[R] Matrix X X A) n F φ z =
      ∑ x : Fin (n + 1) → X, if x (Fin.last n) = z then
        ungradedStasheffDiff act d n (fun l => F l (x l.castSucc) (x l.succ)) (φ (x 0))
      else 0 := by
  simp only [ungradedStasheffDiff_apply, Finset.sum_apply, ungradedMatrixAct_apply,
    Matrix.update_apply_path, LinearMap.mapMatrix_apply, Matrix.map_apply]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  split_ifs <;> simp

/-- The product terms of the path sums of a family are sums over paths of its product terms: a
product `Fₗ Fₗ₊₁` of matrices sums over the intermediate vertex of the path. -/
theorem ungradedStasheffMul_ungradedMatrixAct (n : ℕ) (F : Fin n → Matrix X X A) (φ : X → M)
    (z : X) :
    ungradedStasheffMul (fun k => ungradedMatrixAct X k (act k)) n F φ z =
      ∑ x : Fin (n + 1) → X, if x (Fin.last n) = z then
        ungradedStasheffMul act n (fun l => F l (x l.castSucc) (x l.succ)) (φ (x 0))
      else 0 := by
  cases n with
  | zero => simp
  | succ n =>
    simp only [ungradedStasheffMul_succ_apply, Finset.sum_apply, ungradedMatrixAct_apply]
    have hR (w : Fin (n + 2) → X) :
        (if w (Fin.last (n + 1)) = z then ∑ l : Fin n,
          act n (Fin.contractNth l.castSucc (· * ·) fun k => F k (w k.castSucc) (w k.succ))
            (φ (w 0)) else 0) =
        ∑ l : Fin n, if w (Fin.last (n + 1)) = z then
          act n (Fin.contractNth l.castSucc (· * ·) fun k => F k (w k.castSucc) (w k.succ))
            (φ (w 0)) else 0 := by
      split_ifs <;> simp
    rw [sum_congr rfl fun w _ => hR w]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun l _ => ?_
    refine Eq.trans ?_ (Fintype.sum_equiv (Fin.insertNthEquiv (fun _ => X) l.succ.castSucc) _ _
      fun _ => rfl)
    rw [Fintype.sum_prod_type, sum_comm]
    refine sum_congr rfl fun x _ => ?_
    have hp₀ : l.succ.castSucc ≠ 0 := by simp [Fin.ext_iff]
    have hpl : l.succ.castSucc ≠ Fin.last (n + 1) := (Fin.castSucc_lt_last _).ne
    simp only [Fin.insertNthEquiv_apply, Fin.contractNth_castSucc_insertNth_succ_castSucc (f := F),
      Fin.insertNth_apply_zero_of_ne_zero hp₀, Fin.insertNth_apply_last_of_ne_last hpl]
    split_ifs
    · have hx : (fun k => Fin.contractNth l.castSucc (· * ·) F k (x k.castSucc) (x k.succ)) =
          Function.update (fun k => F (l.succ.succAbove k) (x k.castSucc) (x k.succ)) l
            (∑ v, F l.castSucc (x l.castSucc) v * F l.succ v (x l.succ)) := by
        funext k
        rcases eq_or_ne k l with rfl | hk
        · rw [Function.update_self, Fin.contractNth_apply_of_eq _ _ _ _ rfl, Matrix.mul_apply]
        · rw [Function.update_of_ne hk]
          rcases hk.lt_or_gt with h | h
          · rw [Fin.contractNth_apply_of_lt _ _ _ _ h,
              Fin.succAbove_of_castSucc_lt _ _ (by simpa using h.le)]
          · rw [Fin.contractNth_apply_of_gt _ _ _ _ h,
              Fin.succAbove_of_le_castSucc _ _ (by simpa using h)]
      conv_lhs => rw [hx]
      rw [MultilinearMap.map_update_sum, LinearMap.sum_apply]
    · simp

/-- **Path sums along height-increasing matrices vanish.** If a height `h` on `X` strictly
increases along every nonzero entry of each of `F₁, …, Fₙ`, and `n` exceeds every height, then the
path sum of `f` at `F₁, …, Fₙ` is zero: every path `x₀ → ⋯ → xₙ` meets a zero entry. -/
theorem ungradedMatrixAct_eq_zero_of_lt (h : X → ℕ) {n : ℕ} (hn : univ.sup h < n)
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] M'))
    {F : Fin n → Matrix X X A} (hF : ∀ l x y, F l x y ≠ 0 → h x < h y) :
    ungradedMatrixAct X n f F = 0 := by
  refine LinearMap.ext fun φ => funext fun z => ?_
  simp only [ungradedMatrixAct_apply, LinearMap.zero_apply, Pi.zero_apply]
  refine sum_eq_zero fun x _ => ?_
  -- Some entry along the path `x` vanishes, since the height cannot increase `n` times.
  obtain ⟨l, hl⟩ : ∃ l : Fin n, F l (x l.castSucc) (x l.succ) = 0 := by
    by_contra hne
    push Not at hne
    have hx : StrictMono (h ∘ x) := Fin.strictMono_iff_lt_succ.mpr fun l => hF l _ _ (hne l)
    exact hn.not_ge hx.le_univ_sup_nat
  rw [f.map_coord_zero l hl, LinearMap.zero_apply, ite_self]

/-- **Path sums, splitting off the first step.** The path sum of `f` at `F₀, …, Fₙ` sums, over the
first step `y → y'`, the path sums at `F₁, …, Fₙ` of `f` with first input `F₀ y y'`, starting from
`φ y` placed at `y'`. -/
theorem ungradedMatrixAct_succ_apply_eq_sum_curryLeft (n : ℕ)
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) => A) (M →ₗ[R] M'))
    (F : Fin (n + 1) → Matrix X X A) (φ : X → M) (z : X) :
    ungradedMatrixAct X (n + 1) f F φ z = ∑ y, ∑ y',
      ungradedMatrixAct X n (f.curryLeft (F 0 y y')) (Fin.tail F) (Pi.single y' (φ y)) z := by
  simp only [ungradedMatrixAct_apply]
  rw [Fintype.sum_piFinSucc]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_eq_single (x 0) fun y' hy' => by simp [Pi.single_eq_of_ne hy'.symm]]
  simp only [← Fin.succ_last, Fin.cons_succ, Fin.cons_zero, Pi.single_eq_same,
    MultilinearMap.curryLeft_apply]
  congr 3
  funext l
  refine Fin.cases ?_ (fun l => ?_) l <;> simp [Fin.tail]

/-- **Path sums, splitting off the last step.** The `z`-component of the path sum of `f` at
`F₀, …, Fₙ` sums, over the last step `y → z`, the `y`-components of the path sums at
`F₀, …, Fₙ₋₁` of `f` with last input `Fₙ y z`. -/
theorem ungradedMatrixAct_succ_apply_eq_sum_curryRight (n : ℕ)
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) => A) (M →ₗ[R] M'))
    (F : Fin (n + 1) → Matrix X X A) (φ : X → M) (z : X) :
    ungradedMatrixAct X (n + 1) f F φ z = ∑ y,
      ungradedMatrixAct X n ((LinearMap.applyₗ (F (Fin.last n) y z)).compMultilinearMap
        f.curryRight) (Fin.init F) φ y := by
  simp only [ungradedMatrixAct_apply]
  rw [Fintype.sum_piFinSuccAbove (Fin.last _), sum_comm (s := univ (α := X))]
  refine sum_congr rfl fun x _ => ?_
  simp only [Fin.insertNth_last']
  rw [Fintype.sum_eq_single z fun y' hy' => by simp [hy']]
  rw [Fintype.sum_eq_single (x (Fin.last n)) fun y' hy' => by simp [hy'.symm]]
  have h0 : Fin.snoc (α := fun _ => X) x z 0 = x 0 := by
    rw [← Fin.castSucc_zero, Fin.snoc_castSucc]
  simp only [Fin.snoc_last, ite_true, h0, LinearMap.compMultilinearMap_apply,
    LinearMap.applyₗ_apply_apply, MultilinearMap.curryRight_apply]
  congr 2
  funext l
  refine Fin.lastCases ?_ (fun l => ?_) l
  · simp
  · simp [Fin.init, ← Fin.castSucc_succ]

variable {X} in
/-- **Path sums with a vanishing window vanish.** If the path sums of every multilinear map in `m`
variables vanish at the window `F_{s+1}, …, F_{s+m}` of `F₁, …, Fₙ`, then those of every
multilinear map in `n` variables vanish at `F₁, …, Fₙ`. -/
theorem ungradedMatrixAct_eq_zero_of_window {n s m : ℕ} (h : s + m ≤ n)
    {F : Fin n → Matrix X X A}
    (hF : ∀ g : MultilinearMap (RingHom.id R) (fun _ : Fin m => A) (M →ₗ[R] M'),
      ungradedMatrixAct X m g (fun l => F ⟨s + l, by omega⟩) = 0)
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] M')) :
    ungradedMatrixAct X n f F = 0 := by
  induction n generalizing s with
  | zero =>
    obtain rfl : m = 0 := by omega
    exact (congrArg _ (Subsingleton.elim _ _)).trans (hF f)
  | succ n ih =>
    refine LinearMap.ext fun φ => funext fun z => ?_
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · rcases Nat.lt_or_ge m (n + 1) with hm | hm
      · rw [ungradedMatrixAct_succ_apply_eq_sum_curryRight]
        refine sum_eq_zero fun y _ => ?_
        rw [ih (s := 0) (by omega) (F := Fin.init F) hF, LinearMap.zero_apply, Pi.zero_apply]
      · obtain rfl : m = n + 1 := by omega
        rw [show F = fun l : Fin (n + 1) => F ⟨0 + l, by omega⟩ from
          funext fun l => congrArg F (Fin.ext (Nat.zero_add _).symm), hF f]
    · rw [ungradedMatrixAct_succ_apply_eq_sum_curryLeft]
      refine sum_eq_zero fun y _ => sum_eq_zero fun y' _ => ?_
      rw [ih (s := s - 1) (by omega) (F := Fin.tail F) fun g => ?_, LinearMap.zero_apply,
        Pi.zero_apply]
      rw [← hF g]
      congr 1
      funext l
      exact congrArg F (Fin.ext (by simp; omega))

variable {X} in
/-- **Path sums over a product.** Path sums over `Y × X` are the path sums over `X` of the path sums
over `Y`: a path in `Y × X` is a path in `X` together with a path in `Y`. Matrices on `Y × X` are
read as matrices on `X` with entries matrices on `Y`. -/
theorem ungradedMatrixAct_prod_apply {Y : Type*} [Fintype Y] [DecidableEq Y] {n : ℕ}
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] M'))
    (F : Fin n → Matrix (Y × X) (Y × X) A) (φ : Y × X → M) (y : Y) (z : X) :
    ungradedMatrixAct (Y × X) n f F φ (y, z) =
      ungradedMatrixAct X n (ungradedMatrixAct Y n f)
        (fun l => Matrix.of fun x x' => (F l).submatrix (·, x) (·, x'))
        (fun x y => φ (y, x)) z y := by
  simp only [ungradedMatrixAct_apply, Finset.sum_apply, ite_apply, Pi.zero_apply,
    ← Finset.sum_filter]
  exact Fintype.sum_filter_arrow_prod (fun u v => Prod.mk_inj) _

variable {X} in
/-- **Long path sums along a nilpotent matrix vanish.** If the `n`-th power of `Γ` with its entries
read in the tensor algebra vanishes, so do the path sums along `n` copies of `Γ` of every
multilinear map. The converse is `TauCeti.map_ι_pow_eq_zero_of_ungradedMatrixAct_eq_zero`. -/
theorem ungradedMatrixAct_eq_zero_of_map_ι_pow_eq_zero {Γ : Matrix X X A} {n : ℕ}
    (h : Γ.map (TensorAlgebra.ι R) ^ n = 0)
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] M')) :
    (ungradedMatrixAct X n f fun _ => Γ) = 0 := by
  refine LinearMap.ext fun φ => funext fun z => ?_
  rw [ungradedMatrixAct_apply_eq_sum_apply]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [← Finset.sum_filter, Matrix.sum_path_multilinearMap_eq_zero_of_map_ι_pow_eq_zero h,
    LinearMap.zero_apply]

variable {X} in
/-- **Long path sums along a nilpotent matrix with one matrix replaced vanish.** If the `K`-th power
of `Γ` with its entries read in the tensor algebra vanishes, so do the path sums of every
multilinear map in `n ≥ 2 K` variables along `n` matrices all but one of which are `Γ`: one of the
two sides of the slot `l` of the remaining matrix `E` contains `K` consecutive copies of `Γ`. -/
theorem ungradedMatrixAct_update_eq_zero_of_map_ι_pow_eq_zero {Γ : Matrix X X A} {K : ℕ}
    (h : Γ.map (TensorAlgebra.ι R) ^ K = 0) {n : ℕ} (hn : 2 * K ≤ n)
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] M')) (l : Fin n)
    (E : Matrix X X A) : ungradedMatrixAct X n f (Function.update (fun _ => Γ) l E) = 0 := by
  rcases le_or_gt K l with hl | hl
  · -- The window of the first `K` matrices.
    refine ungradedMatrixAct_eq_zero_of_window (s := 0) (m := K) (by omega) (fun g => ?_) f
    rw [← ungradedMatrixAct_eq_zero_of_map_ι_pow_eq_zero h g]
    exact congrArg _ (funext fun t =>
      Function.update_of_ne (Fin.ne_of_val_ne (by have := t.isLt; simp only; omega)) _ _)
  · -- The window of the `K` matrices after the slot `l`.
    refine ungradedMatrixAct_eq_zero_of_window (s := l + 1) (m := K) (by omega) (fun g => ?_) f
    rw [← ungradedMatrixAct_eq_zero_of_map_ι_pow_eq_zero h g]
    exact congrArg _ (funext fun t =>
      Function.update_of_ne (Fin.ne_of_val_ne (by simp only; omega)) _ _)

variable {X} in
/-- **Path sums detect nilpotence over the tensor algebra.** If the path sums along `n` copies of
`Γ` of every multilinear map in `n` variables from `A` to `R →ₗ[R] TensorAlgebra R A` vanish, so
does the `n`-th power of `Γ` with its entries read in the tensor algebra. -/
theorem map_ι_pow_eq_zero_of_ungradedMatrixAct_eq_zero {Γ : Matrix X X A} {n : ℕ}
    (h : ∀ f : MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (R →ₗ[R] TensorAlgebra R A),
      (ungradedMatrixAct X n f fun _ => Γ) = 0) : Γ.map (TensorAlgebra.ι R) ^ n = 0 := by
  ext x z
  -- It is enough to test the product of `n` vectors in the tensor algebra.
  have h' := congrFun (LinearMap.congr_fun (h
    ((LinearMap.ringLmapEquivSelf R R _).symm.toLinearMap.compMultilinearMap
      (TensorAlgebra.tprod R A n))) (Pi.single x 1)) z
  rw [LinearMap.zero_apply, Pi.zero_apply, ungradedMatrixAct_apply] at h'
  rw [Matrix.map_ι_pow_apply, Finset.sum_filter, Matrix.zero_apply]
  refine (Finset.sum_congr rfl fun r _ => ?_).trans h'
  by_cases h₀ : r 0 = x <;> simp [h₀]

end MatrixPath

/-! ### Path sums along block upper-triangular matrices -/

section MatrixPathBlock

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- **Restricting path sums along an embedding.** Let `e : Y → X` be injective, and suppose that
no matrix `Fᵢ` on `X` has a nonzero entry into the range of `e` from outside it. Then no path
ending in the range of `e` leaves it, so the components at the points `e z` of the path sum of `f`
at `F₁, …, Fₙ` and `φ` are those of the path sum of `f` over `Y` at `φ ∘ e`, along the matrices
`Pᵢ` that the `Fᵢ` restrict to. -/
theorem ungradedMatrixAct_apply_of_injective {n : ℕ}
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] M)) {e : Y → X}
    (he : Function.Injective e)
    (F : Fin n → Matrix X X A) (P : Fin n → Matrix Y Y A)
    (hP : ∀ l a b, F l (e a) (e b) = P l a b)
    (hF : ∀ l a b, a ∉ Set.range e → F l a (e b) = 0) (φ : X → M) (z : Y) :
    ungradedMatrixAct X n f F φ (e z) = ungradedMatrixAct Y n f P (φ ∘ e) z := by
  rw [ungradedMatrixAct_apply, ungradedMatrixAct_apply]
  refine (Fintype.sum_of_injective (fun y => e ∘ y)
    (fun y y' h => funext fun k => he (congrFun h k)) _ _ (fun x hx => ?_)
    fun y => by simp [he.eq_iff, hP]).symm
  split_ifs with hz
  · -- A path ending in the range of `e` and leaving it steps into the range from outside.
    obtain ⟨l, hl⟩ : ∃ l : Fin n, F l (x l.castSucc) (x l.succ) = 0 := by
      by_contra! hne
      have hmem (k : Fin (n + 1)) : x k ∈ Set.range e := by
        induction k using Fin.reverseInduction with
        | last => exact ⟨z, hz.symm⟩
        | cast k ih =>
          by_contra hk
          obtain ⟨b, hb⟩ := ih
          exact hne k (by rw [← hb]; exact hF k _ b hk)
      exact hx ⟨fun k => (hmem k).choose, funext fun k => (hmem k).choose_spec⟩
    rw [f.map_coord_zero l hl, LinearMap.zero_apply]
  · rfl

/-- **Restricting path sums along an embedding, on supported row vectors.** Let `e : Y → X` be
injective, and suppose that no matrix `Fᵢ` on `X` has a nonzero entry from the range of `e` to
outside it. Then a path starting in the range of `e` stays there, so on a row vector `φ` vanishing
outside the range of `e`, the components at the points `e z` of the path sum of `f` at
`F₁, …, Fₙ` and `φ` are those of the path sum of `f` over `Y` at `φ ∘ e`, along the matrices `Pᵢ`
that the `Fᵢ` restrict to. -/
theorem ungradedMatrixAct_apply_of_injective_of_forall_notMem_range {n : ℕ}
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] M)) {e : Y → X}
    (he : Function.Injective e) (F : Fin n → Matrix X X A) (P : Fin n → Matrix Y Y A)
    (hP : ∀ l a b, F l (e a) (e b) = P l a b)
    (hF : ∀ l a b, b ∉ Set.range e → F l (e a) b = 0) {φ : X → M}
    (hφ : ∀ a, a ∉ Set.range e → φ a = 0) (z : Y) :
    ungradedMatrixAct X n f F φ (e z) = ungradedMatrixAct Y n f P (φ ∘ e) z := by
  rw [ungradedMatrixAct_apply, ungradedMatrixAct_apply]
  refine (Fintype.sum_of_injective (fun y => e ∘ y)
    (fun y y' h => funext fun k => he (congrFun h k)) _ _ (fun x hx => ?_)
    fun y => by simp [he.eq_iff, hP]).symm
  split_ifs with hz
  · by_cases hx0 : x 0 ∈ Set.range e
    swap
    · rw [hφ _ hx0, map_zero]
    -- A path starting in the range of `e` and leaving it steps out of the range.
    obtain ⟨l, hl⟩ : ∃ l : Fin n, F l (x l.castSucc) (x l.succ) = 0 := by
      by_contra! hne
      have hmem (k : Fin (n + 1)) : x k ∈ Set.range e := by
        induction k using Fin.induction with
        | zero => exact hx0
        | succ k ih =>
          by_contra hk
          obtain ⟨a, ha⟩ := ih
          exact hne k (by rw [← ha]; exact hF k a _ hk)
      exact hx ⟨fun k => (hmem k).choose, funext fun k => (hmem k).choose_spec⟩
    rw [f.map_coord_zero l hl, LinearMap.zero_apply]
  · rfl

/-- **Restricting path sums to the first summand.** If no matrix `Fᵢ` on `X ⊕ Y` has a
nonzero entry from `Y` to `X`, then no path ending in `X` passes through `Y`, so the
`X`-components of the path sum of `f` at `F₁, …, Fₙ` and `φ` are those of the path sum of `f`
over `X` at the `X`-components of `φ` and the `X × X` blocks of the `Fᵢ`. -/
theorem ungradedMatrixAct_apply_inl {n : ℕ}
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] M))
    (F : Fin n → Matrix (X ⊕ Y) (X ⊕ Y) A)
    (hF : ∀ l a b, F l (Sum.inr a) (Sum.inl b) = 0) (φ : X ⊕ Y → M) (z : X) :
    ungradedMatrixAct (X ⊕ Y) n f F φ (Sum.inl z) =
      ungradedMatrixAct X n f (fun l => (F l).toBlocks₁₁) (φ ∘ Sum.inl) z :=
  ungradedMatrixAct_apply_of_injective f Sum.inl_injective F _ (fun _ _ _ => rfl)
    (fun l a b ha => by
      rcases a with a | a
      · exact absurd ⟨a, rfl⟩ ha
      · exact hF l a b) φ z

/-- **Restricting path sums to the second summand.** If no matrix `Fᵢ` on `X ⊕ Y` has a
nonzero entry from `Y` to `X`, then a path starting in `Y` stays in `Y`, so on row vectors
supported on `Y` the `Y`-components of the path sum of `f` at `F₁, …, Fₙ` are those of the path
sum of `f` over `Y` along the `Y × Y` blocks of the `Fᵢ`. -/
theorem ungradedMatrixAct_sumElim_zero_apply_inr {n : ℕ}
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] M))
    (F : Fin n → Matrix (X ⊕ Y) (X ⊕ Y) A)
    (hF : ∀ l a b, F l (Sum.inr a) (Sum.inl b) = 0) (ψ : Y → M) (z : Y) :
    ungradedMatrixAct (X ⊕ Y) n f F (Sum.elim 0 ψ) (Sum.inr z) =
      ungradedMatrixAct Y n f (fun l => (F l).toBlocks₂₂) ψ z :=
  ungradedMatrixAct_apply_of_injective_of_forall_notMem_range f Sum.inr_injective F _
    (fun _ _ _ => rfl)
    (fun l a b hb => by
      rcases b with b | b
      · exact hF l a b
      · exact absurd ⟨b, rfl⟩ hb)
    (fun a ha => by
      rcases a with a | a
      · rfl
      · exact absurd ⟨a, rfl⟩ ha) z

/-- **Path sums along the diagonal blocks.** If the path sum of `f` along the block
upper-triangular matrix `fromBlocks δ G 0 δ'` on `X ⊕ Y` vanishes, so do its path sums along `δ`
over `X` and along `δ'` over `Y`: they are its components at `X` on row vectors supported on `X`,
and at `Y` on row vectors supported on `Y`. -/
theorem ungradedMatrixAct_eq_zero_and_eq_zero_of_fromBlocks_eq_zero {n : ℕ}
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] M)) {δ : Matrix X X A}
    {δ' : Matrix Y Y A} {G : Matrix X Y A}
    (h : ungradedMatrixAct (X ⊕ Y) n f (fun _ => Matrix.fromBlocks δ G 0 δ') = 0) :
    ungradedMatrixAct X n f (fun _ => δ) = 0 ∧ ungradedMatrixAct Y n f (fun _ => δ') = 0 := by
  refine ⟨LinearMap.ext fun φ => funext fun z => ?_, LinearMap.ext fun ψ => funext fun z => ?_⟩
  · have h' := ungradedMatrixAct_apply_inl f (fun _ => Matrix.fromBlocks δ G 0 δ')
      (fun _ _ _ => by simp) (Sum.elim φ 0) z
    simp only [h, Matrix.toBlocks_fromBlocks₁₁, Sum.elim_comp_inl] at h'
    simpa using h'.symm
  · have h' := ungradedMatrixAct_sumElim_zero_apply_inr f (fun _ => Matrix.fromBlocks δ G 0 δ')
      (fun _ _ _ => by simp) ψ z
    simp only [h, Matrix.toBlocks_fromBlocks₂₂] at h'
    simpa using h'.symm

/-- **Inserting an off-diagonal block.** Let `δ` and `δ'` be matrices on `X` and `Y`, and `F`
and `G` matrices from `X` to `Y`. On row vectors supported on `X`, the `Y`-components of the path
sum of `f` at `C_G, …, C_G` for the block upper-triangular matrix `C_G = fromBlocks δ G 0 δ'` are
the sum, over the slots `l`, of the path sums of `f` at `C_F, …, C_F, fromBlocks 0 G 0 0, C_F, …,
C_F` with `fromBlocks 0 G 0 0` in slot `l`: a path from `X` to `Y` steps from `X` to `Y` exactly
once, through an entry of `G`, while its other steps see only `δ` and `δ'`. -/
theorem sum_ungradedMatrixAct_update_fromBlocks_apply_inr {n : ℕ}
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] M)) (δ : Matrix X X A)
    (δ' : Matrix Y Y A) (F G : Matrix X Y A) (φ : X → M) (z : Y) :
    ∑ l : Fin n, ungradedMatrixAct (X ⊕ Y) n f
        (Function.update (fun _ => Matrix.fromBlocks δ F 0 δ') l (Matrix.fromBlocks 0 G 0 0))
        (Sum.elim φ 0) (Sum.inr z) =
      ungradedMatrixAct (X ⊕ Y) n f (fun _ => Matrix.fromBlocks δ G 0 δ') (Sum.elim φ 0)
        (Sum.inr z) := by
  set C : Matrix (X ⊕ Y) (X ⊕ Y) A := Matrix.fromBlocks δ F 0 δ'
  set E : Matrix (X ⊕ Y) (X ⊕ Y) A := Matrix.fromBlocks 0 G 0 0
  simp only [ungradedMatrixAct_apply, Matrix.update_apply_path]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  split_ifs with hz
  swap
  · simp
  rcases hx0 : x 0 with a | b
  swap
  · simp
  by_cases hback : ∃ l : Fin n, (x l.castSucc).isRight ∧ (x l.succ).isLeft
  · -- A step from `Y` back to `X` sees a zero entry of every matrix involved.
    obtain ⟨l, h₁, h₂⟩ := hback
    obtain ⟨b, hb⟩ := Sum.isRight_iff.mp h₁
    obtain ⟨a', ha'⟩ := Sum.isLeft_iff.mp h₂
    rw [f.map_coord_zero l (by simp [hb, ha']), LinearMap.zero_apply]
    refine sum_eq_zero fun l' _ => ?_
    rw [f.map_coord_zero l ?_, LinearMap.zero_apply]
    rcases eq_or_ne l l' with rfl | hne
    · simp [E, hb, ha']
    · simp [Function.update_of_ne hne, C, hb, ha']
  push Not at hback
  obtain ⟨l₀, ⟨h₁, h₂⟩, huniq⟩ := Fin.existsUnique_isLeft_castSucc_and_isRight_succ x
    (by simp [hx0]) (by simp [hz]) fun l h => by
      by_contra h'
      exact hback l h (by simpa using h')
  -- Away from the crossing `l₀` the entries of `C_F`, `C_G` and `E` are the diagonal blocks.
  have hoff (l : Fin n) (hl : l ≠ l₀) :
      E (x l.castSucc) (x l.succ) = 0 ∧
        C (x l.castSucc) (x l.succ) = Matrix.fromBlocks δ G 0 δ' (x l.castSucc) (x l.succ) := by
    rcases hxl : x l.castSucc with a | b <;> rcases hxs : x l.succ with a' | b'
    · simp [E, C]
    · exact absurd (huniq l ⟨by simp [hxl], by simp [hxs]⟩) hl
    · simp [E, C]
    · simp [E, C]
  rw [sum_eq_single l₀ (fun l _ hl => by
      rw [f.map_coord_zero l (by rw [Function.update_self]; exact (hoff l hl).1),
        LinearMap.zero_apply]) (by simp)]
  congr 2
  funext t
  rcases eq_or_ne t l₀ with rfl | ht
  · obtain ⟨a, ha⟩ := Sum.isLeft_iff.mp h₁
    obtain ⟨b, hb⟩ := Sum.isRight_iff.mp h₂
    simp [E, ha, hb]
  · rw [Function.update_of_ne ht, (hoff t ht).2]

end MatrixPathBlock

namespace UngradedAInfinityRightModule

variable {d : A →ₗ[R] A} (Mm : UngradedAInfinityRightModule d M)

/-! ### The module of row vectors over the matrix algebra -/

section Matrix

variable (X : Type*) [Fintype X] [DecidableEq X]

/-- The operations of the **matrix module**: `m_{n+1}(φ, F₁, …, Fₙ)` sends a row vector
`φ : X → M` to the row vector whose `z`-component is the sum, over the paths
`x₀ → x₁ → ⋯ → xₙ = z` in `X`, of `m_{n+1}(φ x₀, F₁ x₀ x₁, …, Fₙ xₙ₋₁ xₙ)`
(`TauCeti.UngradedAInfinityRightModule.matrixAct_apply`): the path sums
`TauCeti.ungradedMatrixAct` of the operations of `M`. -/
noncomputable def matrixAct (n : ℕ) :
    MultilinearMap (RingHom.id R) (fun _ : Fin n => Matrix X X A) ((X → M) →ₗ[R] X → M) :=
  ungradedMatrixAct X n (Mm.act n)

theorem matrixAct_def (n : ℕ) : Mm.matrixAct X n = ungradedMatrixAct X n (Mm.act n) :=
  (rfl)

/-- The `z`-component of `m_{n+1}(φ, F₁, …, Fₙ)` in the matrix module is the sum over the paths
`x₀ → ⋯ → xₙ = z` of `m_{n+1}(φ x₀, F₁ x₀ x₁, …, Fₙ xₙ₋₁ xₙ)`. -/
theorem matrixAct_apply (n : ℕ) (F : Fin n → Matrix X X A) (φ : X → M) (z : X) :
    Mm.matrixAct X n F φ z = ∑ x : Fin (n + 1) → X,
      if x (Fin.last n) = z then Mm.act n (fun l => F l (x l.castSucc) (x l.succ)) (φ (x 0))
      else 0 :=
  ungradedMatrixAct_apply X n (Mm.act n) F φ z

/-- The `z`-component of `m_{n+1}(φ, F₁, …, Fₙ)` in the matrix module, for a row vector `φ`
concentrated at `x₀`, is the sum over the paths `x₀ → ⋯ → xₙ = z` of
`m_{n+1}(φ x₀, F₁ x₀ x₁, …, Fₙ xₙ₋₁ xₙ)`. -/
theorem matrixAct_single_apply (n : ℕ) (F : Fin n → Matrix X X A) (x₀ : X) (φ : M) (z : X) :
    Mm.matrixAct X n F (Pi.single x₀ φ) z = ∑ x : Fin (n + 1) → X,
      if x 0 = x₀ ∧ x (Fin.last n) = z then Mm.act n (fun l => F l (x l.castSucc) (x l.succ)) φ
      else 0 :=
  ungradedMatrixAct_single_apply X n (Mm.act n) F x₀ φ z

/-- If the operation `m_{n+1}` of `M` vanishes, so does that of the matrix module. -/
theorem matrixAct_eq_zero_of_act_eq_zero {n : ℕ} (h : Mm.act n = 0) : Mm.matrixAct X n = 0 := by
  refine MultilinearMap.ext fun F => LinearMap.ext fun φ => funext fun z => ?_
  simp [Mm.matrixAct_apply, h]

/-- **Operations of the matrix module along height-increasing matrices vanish.** If a height
`h` on `X` strictly increases along every nonzero entry of each of `F₁, …, Fₙ`, and `n` exceeds
every height, then `m_{n+1}(·, F₁, …, Fₙ) = 0`. -/
theorem matrixAct_eq_zero_of_lt (h : X → ℕ) {n : ℕ} (hn : univ.sup h < n)
    {F : Fin n → Matrix X X A} (hF : ∀ l x y, F l x y ≠ 0 → h x < h y) :
    Mm.matrixAct X n F = 0 :=
  ungradedMatrixAct_eq_zero_of_lt X h hn (Mm.act n) hF

/-- **Composing operations of the matrix module.** The `z`-component of
`m_{j+1}(m_{i+1}(φ, F₁, …, Fᵢ), G₁, …, Gⱼ)` is the sum over the paths `w₀ → ⋯ → wᵢ₊ⱼ = z` of
`m_{j+1}(m_{i+1}(φ w₀, F₁ w₀ w₁, …), G₁ wᵢ wᵢ₊₁, …)`. -/
theorem matrixAct_matrixAct_apply {i j n : ℕ} (h : i + j = n) (G : Fin j → Matrix X X A)
    (F : Fin i → Matrix X X A) (φ : X → M) (z : X) :
    Mm.matrixAct X j G (Mm.matrixAct X i F φ) z = ∑ w : Fin (n + 1) → X,
      if w (Fin.last n) = z then
        Mm.act j (fun l => G l (w ⟨i + l, by have := l.isLt; omega⟩)
          (w ⟨i + l + 1, by have := l.isLt; omega⟩))
          (Mm.act i (fun l => F l (w ⟨l, by have := l.isLt; omega⟩)
            (w ⟨l + 1, by have := l.isLt; omega⟩)) (φ (w 0)))
      else 0 :=
  ungradedMatrixAct_ungradedMatrixAct_apply X h (Mm.act j) (Mm.act i) G F φ z

/-- The **matrix module**: the row vectors `X → M` form an ungraded `A∞` right module over the
matrix algebra `Matrix X X A`, with the entrywise differential and the operations
`TauCeti.UngradedAInfinityRightModule.matrixAct`. -/
noncomputable def matrix :
    UngradedAInfinityRightModule (d.mapMatrix : Matrix X X A →ₗ[R] Matrix X X A) (X → M) where
  act := Mm.matrixAct X
  stasheff n F φ := by
    funext z
    rw [Pi.add_apply, Pi.add_apply, Pi.zero_apply, funext (Mm.matrixAct_def X),
      ungradedStasheffComp_ungradedMatrixAct, ungradedStasheffDiff_ungradedMatrixAct,
      ungradedStasheffMul_ungradedMatrixAct, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_eq_zero fun x _ => ?_
    split_ifs
    · exact Mm.stasheff n _ _
    · simp

@[simp]
theorem matrix_act : (Mm.matrix X).act = Mm.matrixAct X :=
  (rfl)

/-- The operation `m₁` of the matrix module acts componentwise. -/
theorem matrixAct_zero_apply (F : Fin 0 → Matrix X X A) (φ : X → M) (z : X) :
    Mm.matrixAct X 0 F φ z = Mm.act 0 (fun l => l.elim0) (φ z) := by
  rw [matrixAct_apply, Fintype.sum_eq_single (fun _ => z) fun x hx => ite_eq_right fun h =>
    hx (funext fun t => by rw [Fin.fin_one_eq_zero t]; exact h), ite_eq_left rfl]
  exact congrArg (fun t => Mm.act 0 t (φ z)) (Subsingleton.elim _ _)

/-- The `z`-component of the operation `m₂(φ, F)` of the matrix module is
`∑ x, m₂(φ x, F x z)`. -/
theorem matrixAct_one_apply (F : Matrix X X A) (φ : X → M) (z : X) :
    Mm.matrixAct X 1 (fun _ => F) φ z = ∑ x, Mm.act 1 (fun _ => F x z) (φ x) := by
  rw [matrixAct_apply, Fintype.sum_finTwoArrow]
  simp only [Fin.last, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, Fin.castSucc_zero,
    Fin.succ_zero_eq_one, Fin.fin_one_eq_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The operation `m₂` of the matrix module along a diagonal matrix acts componentwise. -/
theorem matrixAct_one_diagonal_apply (v : X → A) (φ : X → M) (z : X) :
    Mm.matrixAct X 1 (fun _ => Matrix.diagonal v) φ z = Mm.act 1 (fun _ => v z) (φ z) := by
  rw [matrixAct_one_apply, Fintype.sum_eq_single z fun x hx => by
    rw [Matrix.diagonal_apply_ne _ hx, (Mm.act 1).map_coord_zero 0 rfl, LinearMap.zero_apply],
    Matrix.diagonal_apply_eq]

variable {S : Type*} {ι : S → A} {Mm}

/-- **Units and zeros kill the higher operations of the matrix module.** For a strictly unital
module `M`, the operation `m_{n+1}`, `n ≥ 2`, of its matrix module vanishes as soon as one input
matrix has only units `ι s` and zeros as entries: along every path, that entry kills the operation
of `M`, by strict unitality or by multilinearity. -/
theorem IsStrictlyUnital.matrix_act_eq_zero (hMm : Mm.IsStrictlyUnital ι) {n : ℕ} (hn : 2 ≤ n)
    {F : Fin n → Matrix X X A} {i : Fin n} (hFi : ∀ x x', F i x x' = 0 ∨ ∃ s, F i x x' = ι s) :
    (Mm.matrix X).act n F = 0 := by
  refine LinearMap.ext fun φ => funext fun z => ?_
  rw [matrix_act, matrixAct_apply, LinearMap.zero_apply, Pi.zero_apply]
  refine Finset.sum_eq_zero fun x _ => ?_
  split_ifs
  · rcases hFi (x i.castSucc) (x i.succ) with h | ⟨s, h⟩
    · rw [(Mm.act n).map_coord_zero i h, LinearMap.zero_apply]
    · rw [hMm.act_eq_zero hn h, LinearMap.zero_apply]
  · rfl

/-- **The matrix module of a strictly unital module is strictly unital** for the diagonal
matrices of units. -/
theorem IsStrictlyUnital.matrix (hMm : Mm.IsStrictlyUnital ι) :
    (Mm.matrix X).IsStrictlyUnital fun e : X → S => Matrix.diagonal fun x => ι (e x) :=
  (isStrictlyUnital_iff _).2 fun _ hn _ _ e hFi => hMm.matrix_act_eq_zero X hn fun x x' => by
    rw [hFi]
    by_cases hx : x = x'
    · exact Or.inr ⟨e x, by rw [hx, Matrix.diagonal_apply_eq]⟩
    · exact Or.inl (Matrix.diagonal_apply_ne _ hx)

/-- Suppose the operations of `M` with algebra inputs agree with those of a strictly unital
module for which `ι s` is a cycle. If `ι s` fixes the column `z` on the right and fixes the
length-zero contribution at `z`, it fixes the whole twisted differential there. -/
theorem IsStrictlyUnital.act_one_matrix_twistedDifferential_apply_of_act_succ_eq [CharP R 2]
    {d' : A →ₗ[R] A} {Mm' : UngradedAInfinityRightModule d' M} (hMm' : Mm'.IsStrictlyUnital ι)
    (hact : ∀ n, Mm.act (n + 1) = Mm'.act (n + 1)) {s : S} (hs : d' (ι s) = 0)
    {β : Matrix X X A} {z : X} (hβ : ∀ y, β y z * ι s = β y z) {φ : X → M}
    (hφ : ∀ a, Mm.act 1 (fun _ => ι s) (Mm.act 0 a (φ z)) = Mm.act 0 a (φ z)) :
    Mm.act 1 (fun _ => ι s) ((Mm.matrix X).twistedDifferential β φ z) =
      (Mm.matrix X).twistedDifferential β φ z := by
  rw [twistedDifferential_def]
  by_cases hfin : (Function.support fun n => (Mm.matrix X).act n fun _ => β).Finite
  · rw [finsum_eq_sum _ hfin, LinearMap.sum_apply, Finset.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [matrix_act, matrixAct_apply, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs with hx
    · cases n with
      | zero =>
        rw [Fin.last_zero] at hx
        subst hx
        exact hφ _
      | succ n =>
        have h := hβ (x (Fin.last n).castSucc)
        rw [← hx, ← Fin.succ_last] at h
        rw [hact 0, hact n, hMm'.act_one_act hs, h, Function.update_eq_self]
    · exact map_zero _
  · rw [finsum_of_infinite_support hfin, LinearMap.zero_apply, Pi.zero_apply, map_zero]

/-- For a strictly unital module in characteristic two, if a cycle `ι s` fixes the column
`z` of `β` on the right and fixes `φ z`, it also fixes the `z`-component of `∂^β φ`. -/
theorem IsStrictlyUnital.act_one_matrix_twistedDifferential_apply [CharP R 2]
    (hMm : Mm.IsStrictlyUnital ι) {s : S} (hs : d (ι s) = 0) {β : Matrix X X A} {z : X}
    (hβ : ∀ y, β y z * ι s = β y z) {φ : X → M} (hφ : Mm.act 1 (fun _ => ι s) (φ z) = φ z) :
    Mm.act 1 (fun _ => ι s) ((Mm.matrix X).twistedDifferential β φ z) =
      (Mm.matrix X).twistedDifferential β φ z :=
  hMm.act_one_matrix_twistedDifferential_apply_of_act_succ_eq X (fun _ => rfl) hs hβ
    fun a => by rw [Mm.act_one_act_zero hs, hφ]

end Matrix

/-! ### Block upper-triangular matrices -/

section Block

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- **Restricting the matrix module along an embedding.** Let `e : Y → X` be injective, and
suppose that no matrix `Fᵢ` on `X` has a nonzero entry into the range of `e` from outside it. Then
no path ending in the range of `e` leaves it, so the components of `m_{n+1}(φ, F₁, …, Fₙ)` at the
points `e z` are those of the operation of the matrix module of `Y` on `φ ∘ e`, along the matrices
`Pᵢ` that the `Fᵢ` restrict to. -/
theorem matrixAct_apply_of_injective {n : ℕ} {e : Y → X} (he : Function.Injective e)
    (F : Fin n → Matrix X X A) (P : Fin n → Matrix Y Y A)
    (hP : ∀ l a b, F l (e a) (e b) = P l a b)
    (hF : ∀ l a b, a ∉ Set.range e → F l a (e b) = 0) (φ : X → M) (z : Y) :
    Mm.matrixAct X n F φ (e z) = Mm.matrixAct Y n P (φ ∘ e) z :=
  ungradedMatrixAct_apply_of_injective (Mm.act n) he F P hP hF φ z

/-- **Restricting the matrix module along an embedding, on supported row vectors.** Let
`e : Y → X` be injective, and suppose that no matrix `Fᵢ` on `X` has a nonzero entry from the range
of `e` to outside it. Then a path starting in the range of `e` stays there, so on a row vector `φ`
vanishing outside the range of `e`, the components of `m_{n+1}(φ, F₁, …, Fₙ)` at the points `e z`
are those of the operation of the matrix module of `Y` on `φ ∘ e`, along the matrices `Pᵢ` that
the `Fᵢ` restrict to. -/
theorem matrixAct_apply_of_injective_of_forall_notMem_range {n : ℕ} {e : Y → X}
    (he : Function.Injective e) (F : Fin n → Matrix X X A) (P : Fin n → Matrix Y Y A)
    (hP : ∀ l a b, F l (e a) (e b) = P l a b)
    (hF : ∀ l a b, b ∉ Set.range e → F l (e a) b = 0) {φ : X → M}
    (hφ : ∀ a, a ∉ Set.range e → φ a = 0) (z : Y) :
    Mm.matrixAct X n F φ (e z) = Mm.matrixAct Y n P (φ ∘ e) z :=
  ungradedMatrixAct_apply_of_injective_of_forall_notMem_range (Mm.act n) he F P hP hF hφ z

/-- **Restricting the matrix module to the first summand.** If no matrix `Fᵢ` on `X ⊕ Y` has a
nonzero entry from `Y` to `X`, then no path ending in `X` passes through `Y`, so the
`X`-components of `m_{n+1}(φ, F₁, …, Fₙ)` are those of the operation of the matrix module of `X`
on the `X`-components of `φ` and the `X × X` blocks of the `Fᵢ`. -/
theorem matrixAct_apply_inl {n : ℕ} (F : Fin n → Matrix (X ⊕ Y) (X ⊕ Y) A)
    (hF : ∀ l a b, F l (Sum.inr a) (Sum.inl b) = 0) (φ : X ⊕ Y → M) (z : X) :
    Mm.matrixAct (X ⊕ Y) n F φ (Sum.inl z) =
      Mm.matrixAct X n (fun l => (F l).toBlocks₁₁) (φ ∘ Sum.inl) z :=
  ungradedMatrixAct_apply_inl (Mm.act n) F hF φ z

/-- **Restricting the matrix module to the second summand.** If no matrix `Fᵢ` on `X ⊕ Y` has a
nonzero entry from `Y` to `X`, then a path starting in `Y` stays in `Y`, so on row vectors
supported on `Y` the `Y`-components of `m_{n+1}(·, F₁, …, Fₙ)` are those of the operation of the
matrix module of `Y` along the `Y × Y` blocks of the `Fᵢ`. -/
theorem matrixAct_sumElim_zero_apply_inr {n : ℕ} (F : Fin n → Matrix (X ⊕ Y) (X ⊕ Y) A)
    (hF : ∀ l a b, F l (Sum.inr a) (Sum.inl b) = 0) (ψ : Y → M) (z : Y) :
    Mm.matrixAct (X ⊕ Y) n F (Sum.elim 0 ψ) (Sum.inr z) =
      Mm.matrixAct Y n (fun l => (F l).toBlocks₂₂) ψ z :=
  ungradedMatrixAct_sumElim_zero_apply_inr (Mm.act n) F hF ψ z

/-- **Inserting an off-diagonal block.** On row vectors supported on `X`, the `Y`-components of
`m_{n+1}(·, C_G, …, C_G)` for `C_G = fromBlocks δ G 0 δ'` are the sum, over the slots `l`, of
`m_{n+1}(·, C_F, …, C_F, fromBlocks 0 G 0 0, C_F, …, C_F)` with `fromBlocks 0 G 0 0` in slot `l`
(`TauCeti.sum_ungradedMatrixAct_update_fromBlocks_apply_inr`). -/
theorem sum_matrixAct_update_fromBlocks_apply_inr {n : ℕ} (δ : Matrix X X A) (δ' : Matrix Y Y A)
    (F G : Matrix X Y A) (φ : X → M) (z : Y) :
    ∑ l : Fin n, Mm.matrixAct (X ⊕ Y) n
        (Function.update (fun _ => Matrix.fromBlocks δ F 0 δ') l (Matrix.fromBlocks 0 G 0 0))
        (Sum.elim φ 0) (Sum.inr z) =
      Mm.matrixAct (X ⊕ Y) n (fun _ => Matrix.fromBlocks δ G 0 δ') (Sum.elim φ 0) (Sum.inr z) :=
  sum_ungradedMatrixAct_update_fromBlocks_apply_inr (Mm.act n) δ δ' F G φ z

/-- **The matrix module of a product.** Row vectors on `Y × X` are row vectors on `X` with entries
row vectors on `Y`, and matrices on `Y × X` are matrices on `X` with entries matrices on `Y`: a
path in `Y × X` is a path in `X` together with a path in `Y`. So the operations of the matrix
module of `Y × X` are those of the matrix module over `X` of the matrix module of `Y`. -/
theorem matrixAct_prod_apply {n : ℕ} (F : Fin n → Matrix (Y × X) (Y × X) A) (φ : Y × X → M)
    (y : Y) (z : X) :
    Mm.matrixAct (Y × X) n F φ (y, z) =
      (Mm.matrix Y).matrixAct X n (fun l => Matrix.of fun x x' => (F l).submatrix (·, x) (·, x'))
        (fun x y => φ (y, x)) z y := by
  rw [matrixAct_def, matrixAct_def, matrix_act, matrixAct_def]
  exact ungradedMatrixAct_prod_apply (Mm.act n) F φ y z

/-- **Twisted differentials of the matrix module of a product.** The differential of the matrix
module of `Y × X` twisted by a matrix `Γ` on `Y × X` is the differential of the matrix module over
`X` of the matrix module of `Y`, twisted by `Γ` read as a matrix on `X` with entries matrices on
`Y`. The operations of the two modules correspond (`matrixAct_prod_apply`), so their sums do too,
finite or not. -/
theorem twistedDifferential_prod_apply (Γ : Matrix (Y × X) (Y × X) A) (φ : Y × X → M) (y : Y)
    (z : X) :
    (Mm.matrix (Y × X)).twistedDifferential Γ φ (y, z) =
      ((Mm.matrix Y).matrix X).twistedDifferential
        (Matrix.of fun x x' => Γ.submatrix (·, x) (·, x')) (fun x y => φ (y, x)) z y := by
  -- The identification of the row vectors, `φ ↦ fun x y => φ (y, x)`.
  let e := LinearEquiv.curryProdComm R M X Y
  have he (ψ : Y × X → M) : e ψ = fun x y => ψ (y, x) := LinearEquiv.curryProdComm_apply ψ
  have he' (ψ : X → Y → M) : e.symm ψ = fun p => ψ p.2 p.1 :=
    LinearEquiv.curryProdComm_symm_apply ψ
  have hact (n : ℕ) : (((Mm.matrix Y).matrix X).act n fun _ =>
      Matrix.of fun x x' => Γ.submatrix (·, x) (·, x')) =
      LinearEquiv.arrowCongr e e ((Mm.matrix (Y × X)).act n fun _ => Γ) := by
    refine LinearMap.ext fun ψ => funext fun x => funext fun y => ?_
    rw [LinearEquiv.arrowCongr_apply, he, matrix_act, matrix_act]
    simp only [matrixAct_prod_apply, he']
  rw [(Mm.matrix (Y × X)).twistedDifferential_eq_arrowCongr _ e hact,
    LinearEquiv.arrowCongr_apply, ← he, LinearEquiv.symm_apply_apply, he]

/-- **Twisted differentials of iterated matrix modules.** The differential of the matrix module
over `X` of the matrix module of `Y`, twisted by a matrix `Γ` on `X` with entries matrices on `Y`,
is the differential of the matrix module of `Y × X` twisted by `Γ` read as a matrix on `Y × X`.
This is `twistedDifferential_prod_apply` read backwards. -/
theorem twistedDifferential_matrix_matrix_apply (Γ : Matrix X X (Matrix Y Y A)) (φ : X → Y → M)
    (z : X) (y : Y) :
    ((Mm.matrix Y).matrix X).twistedDifferential Γ φ z y =
      (Mm.matrix (Y × X)).twistedDifferential (Matrix.of fun p q => Γ p.2 q.2 p.1 q.1)
        (fun p => φ p.2 p.1) (y, z) := by
  -- Re-currying the uncurried matrix returns `Γ`; the row vector returns `φ` by eta.
  have hΓ : (Matrix.of fun x x' => (Matrix.of fun (p q : Y × X) => Γ p.2 q.2 p.1 q.1).submatrix
      (·, x) (·, x')) = Γ := by
    ext x x' a b
    simp
  rw [twistedDifferential_prod_apply, hΓ]

/-- **Twisted differentials of matrix modules along a bijection of the indices.** Relabelling the
indices of the matrix module by a bijection `e : X ≃ X'` carries the differential twisted by `Γ`
to the differential twisted by the relabelled matrix: a path in `X'` is the image of a path in
`X`. -/
theorem twistedDifferential_reindex_apply {X' : Type*} [Fintype X'] [DecidableEq X'] (e : X ≃ X')
    (Γ : Matrix X X A) (φ : X → M) (z : X) :
    (Mm.matrix X').twistedDifferential (Matrix.reindex e e Γ) (φ ∘ e.symm) (e z) =
      (Mm.matrix X).twistedDifferential Γ φ z := by
  -- The identification of the row vectors, `φ ↦ φ ∘ e.symm`.
  let f : (X → M) ≃ₗ[R] X' → M := LinearEquiv.funCongrLeft R M e.symm
  have hf (ψ : X → M) : f ψ = ψ ∘ e.symm := by
    ext
    simp [f]
  have hf' (ψ : X' → M) : f.symm ψ = ψ ∘ e := by
    ext
    simp [f]
  have hact (n : ℕ) : ((Mm.matrix X').act n fun _ => Matrix.reindex e e Γ) =
      LinearEquiv.arrowCongr f f ((Mm.matrix X).act n fun _ => Γ) := by
    refine LinearMap.ext fun ψ => funext fun z' => ?_
    obtain ⟨z, rfl⟩ := e.surjective z'
    rw [LinearEquiv.arrowCongr_apply, hf, Function.comp_apply, e.symm_apply_apply, matrix_act,
      matrix_act, Mm.matrixAct_apply_of_injective e.injective _ (fun _ => Γ) (fun _ a b => by
        simp) (fun _ a _ ha => absurd (e.surjective a) ha), hf']
  rw [(Mm.matrix X).twistedDifferential_eq_arrowCongr _ f hact, LinearEquiv.arrowCongr_apply,
    ← hf, LinearEquiv.symm_apply_apply, hf, Function.comp_apply, e.symm_apply_apply]

end Block

end UngradedAInfinityRightModule

end TauCeti
