/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.AInfinity.Bimodule.Twisted
public import TauCeti.LowDimTopology.Bordered.TypeA.Basic

/-!
# The box tensor product of a type `AA` bimodule with a type `D` structure

Gluing a bordered three-manifold `Y₁` with two boundary components, parametrized by `Z₁` and `Z₂`,
to a bordered three-manifold `Y₂` with boundary `-Z₂` gives a bordered three-manifold with boundary
`Z₁`. Its type `A` module is the box tensor product `M ⊠ N` of the type `AA` bimodule `M` of `Y₁`
with the type `D` structure `N` of `Y₂` over the algebra `A` of `Z₂`. A type `AA` bimodule is an
ungraded `A∞` bimodule `_B M_A` (`TauCeti.UngradedAInfinityBimodule`), here with a left action of an
algebra `B` which is the opposite of the algebra of `Z₁`, and `M ⊠ N` is an `A∞` module over `B`
with operations

`m_{i+1}(b₁, …, bᵢ, m ⊗ x) = ∑_k (m_{i,1,k} ⊗ 1)(b₁, …, bᵢ, m ⊗ δ^k (x))`,

where `δ^k : N → A^{⊗ k} ⊗ N` is the `k`-fold iterate of the structure map of `N`. In a basis of
generators `X` of `N` with coefficient matrix `δ`, the elements of `M ⊠ N` are the row vectors
`φ : X → M`, and `δ^k x` is the sum over the paths `x = x₀ → ⋯ → x_k` of
`δ x₀ x₁ ⊗ ⋯ ⊗ δ xₖ₋₁ xₖ ⊗ xₖ`. So the operations of `M ⊠ N` are those of the matrix bimodule of
`M` (`TauCeti.UngradedAInfinityBimodule.matrix`) twisted on the right by the Maurer–Cartan element
`δ` of the matrix algebra (`TauCeti.TypeDStructure.typeAABoxAct`), and they form an `A∞` module over
`B` by `TauCeti.UngradedAInfinityBimodule.twistedLeftAct_stasheff`. As a module over the algebra
`Bᵐᵒᵖ` of `Z₁`, acting on the right as for every type `A` module, this is
`TauCeti.TypeDStructure.typeAABoxModule`.

The sums over `k` are infinite in general, and the box tensor product needs a boundedness
hypothesis. Either of the two hypotheses of the box tensor product of a type `A` module with a
type `D` structure (`TauCeti.TypeDStructure.typeABoxDifferential`) suffices:

* the bimodule is bounded on the right: for each number `i` of left inputs, its operations
  `m_{i,1,k}` vanish for all large `k`;
* the type `D` structure is bounded (`TauCeti.TypeDStructure.IsBounded`): its iterates `δ^k`
  vanish for all large `k`.

With no left inputs, `m₁` of `M ⊠ N` is the box tensor differential of the underlying right module
of `M` with `N` (`TauCeti.TypeDStructure.typeAABoxAct_zero`): forgetting the left action of `M ⊠ N`
is forming the box tensor product of `M` with its left action forgotten.

**Strictly unital bimodules.** The operations above act on all row vectors `X → M`. The box
tensor product proper is the submodule `M ⊗_I N` over the idempotents: the row vectors `φ` with
`m_{0,1,1}(φ x, ι (idem x)) = φ x`, which is the box tensor product
`TauCeti.TypeDStructure.typeABoxTensor` of the underlying right module of `M` with `N`. When `M` is
strictly unital (`TauCeti.UngradedAInfinityBimodule.IsStrictlyUnital`) and the idempotents of `A`
are cycles, every operation of `M ⊠ N` preserves it
(`TauCeti.TypeDStructure.typeAABoxAct_mem_typeABoxTensor`), over a ring of characteristic two, so
`M ⊗_I N` is an `A∞` module over `Bᵐᵒᵖ` (`TauCeti.TypeDStructure.typeAABoxTensorModule`). Its
operation `m₁` is the box tensor differential `TauCeti.TypeDStructure.typeABoxTensorDifferential` of
the underlying right module of `M` with `N`, and it is strictly unital for the units of `B`
(`TauCeti.TypeDStructure.isStrictlyUnital_typeAABoxTensorModule`), as the type `A` module of the
glued bordered three-manifold must be. So is the module `M ⊠ N` on all row vectors, without any
condition on the idempotents of `A`
(`TauCeti.TypeDStructure.isStrictlyUnital_typeAABoxModule`).

**Morphisms and homotopies.** A morphism `f` of type `AA` bimodules from `M` to `M'`
(`TauCeti.UngradedAInfinityBimoduleHom`) induces a morphism of `A∞` modules over `Bᵐᵒᵖ` from
`M ⊠ N` to `M' ⊠ N` (`TauCeti.TypeDStructure.typeAABoxModuleHom`), with components

`f_{i+1}(b₁, …, bᵢ, m ⊗ x) = ∑_k (f_{i,1,k} ⊗ 1)(b₁, …, bᵢ, m ⊗ δ^k (x))`

(`TauCeti.TypeDStructure.typeAABoxMap`): the morphism of matrix bimodules of `f` twisted by `δ`
(`TauCeti.UngradedAInfinityBimoduleHom.twistedLeftModuleHom`). It needs, besides the hypotheses for
`M ⊠ N` and `M' ⊠ N`, that `N` is bounded or that the components of `f` vanish from some number of
right inputs on. The identity induces the identity, a composite `g ∘ f` induces the composite of
the induced morphisms (`TauCeti.TypeDStructure.typeAABoxModuleHom_comp`), and a homotopy `H`
between `f` and `g` induces a homotopy between the induced morphisms
(`TauCeti.TypeDStructure.typeAABoxModuleHomotopy`), with components
`h_{i+1}(b₁, …, bᵢ, m ⊗ x) = ∑_k (h_{i,1,k} ⊗ 1)(b₁, …, bᵢ, m ⊗ δ^k (x))`
(`TauCeti.TypeDStructure.typeAABoxHomotopyMap`).

## Main definitions

* `TauCeti.TypeDStructure.typeAABoxAct`: the operations of `M ⊠ N`, with left inputs in `B`.
* `TauCeti.TypeDStructure.typeAABoxModule`: `M ⊠ N` as an `A∞` right module over `Bᵐᵒᵖ`, when the
  bimodule or the type `D` structure is bounded.
* `TauCeti.TypeDStructure.typeAABoxTensorModule`: for a strictly unital bimodule, the box tensor
  product `M ⊗_I N` over the idempotents as an `A∞` right module over `Bᵐᵒᵖ`.
* `TauCeti.TypeDStructure.typeAABoxMap` and `TauCeti.TypeDStructure.typeAABoxModuleHom`: the
  components of the morphism `M ⊠ N → M' ⊠ N` induced by a morphism of type `AA` bimodules, and the
  morphism of `A∞` modules over `Bᵐᵒᵖ`.
* `TauCeti.TypeDStructure.typeAABoxHomotopyMap` and
  `TauCeti.TypeDStructure.typeAABoxModuleHomotopy`: the components of the homotopy induced by a
  homotopy of morphisms of type `AA` bimodules, and the homotopy over `Bᵐᵒᵖ`.

## Main results

* `TauCeti.TypeDStructure.typeAABoxAct_apply_eq_sum`,
  `TauCeti.TypeDStructure.typeAABoxAct_apply_eq_sum_of_act_eq_zero` and
  `TauCeti.TypeDStructure.typeAABoxAct_apply_eq_sum_of_iteratedCoeff_eq_zero`: the operations of
  `M ⊠ N` as finite sums over paths of generators, in general and under each boundedness
  hypothesis.
* `TauCeti.TypeDStructure.typeAABoxModule_act`: the operations of the module over `Bᵐᵒᵖ`.
* `TauCeti.TypeDStructure.typeAABoxAct_eq_zero` and
  `TauCeti.TypeDStructure.typeAABoxModule_act_eq_zero`: the operations of `M ⊠ N` with `i` left
  inputs vanish when the operations of `M` with `i` left inputs do, on the paths that contribute.
* `TauCeti.TypeDStructure.typeAABoxAct_zero` and `TauCeti.TypeDStructure.typeAABoxModule_act_zero`:
  the operation `m₁` of `M ⊠ N` is the box tensor differential of the underlying right module.
* `TauCeti.TypeDStructure.typeAABoxAct_mem_typeABoxTensor`: for a strictly unital bimodule, the
  operations of `M ⊠ N` preserve `M ⊗_I N`.
* `TauCeti.TypeDStructure.typeAABoxTensorModule_act_zero`: the operation `m₁` of `M ⊗_I N` is the
  box tensor differential `TauCeti.TypeDStructure.typeABoxTensorDifferential`.
* `TauCeti.TypeDStructure.isStrictlyUnital_typeAABoxModule` and
  `TauCeti.TypeDStructure.isStrictlyUnital_typeAABoxTensorModule`: `M ⊠ N` and `M ⊗_I N` are
  strictly unital for the units of `B`.
* `TauCeti.TypeDStructure.typeAABoxMap_comp` and
  `TauCeti.TypeDStructure.typeAABoxModuleHom_comp`: the morphism induced by a composite of type `AA`
  bimodule morphisms is the composite of the induced morphisms.
* `TauCeti.TypeDStructure.typeAABoxMap_apply_eq_sum`,
  `TauCeti.TypeDStructure.typeAABoxMap_apply_eq_sum_of_map_eq_zero` and
  `TauCeti.TypeDStructure.typeAABoxMap_apply_eq_sum_of_iteratedCoeff_eq_zero`: the components of the
  induced morphism as finite sums over paths of generators.
* `TauCeti.TypeDStructure.typeAABoxModuleHom_map` and
  `TauCeti.TypeDStructure.typeAABoxModuleHom_id`: the components of the induced morphism over
  `Bᵐᵒᵖ`, and the identity induces the identity.
* `TauCeti.TypeDStructure.typeAABoxHomotopyMap_apply_eq_sum`,
  `TauCeti.TypeDStructure.typeAABoxHomotopyMap_apply_eq_sum_of_map_eq_zero` and
  `TauCeti.TypeDStructure.typeAABoxHomotopyMap_apply_eq_sum_of_iteratedCoeff_eq_zero`: the
  components of the induced homotopy as finite sums over paths of generators.
* `TauCeti.TypeDStructure.typeAABoxModuleHomotopy_map`: the components of the induced homotopy over
  `Bᵐᵒᵖ`.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bimodules in bordered Heegaard Floer
  homology*, Geom. Topol. **19** (2015), 525–724,
  [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), §2.2 (morphisms and homotopies of type `AA`
  bimodules) and §2.3 (box tensor products of type `AA` bimodules with type `D` structures, and
  their boundedness hypotheses).
-/

public section

open Finset MulOpposite

namespace TauCeti

namespace TypeDStructure

variable {R A B M : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  [AddCommGroup M] [Module R M] {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {S : Type*} {ι : S → A}
  {X : Type*} [Fintype X] [DecidableEq X]

/-- The operations of the **box tensor product** `M ⊠ N` of a type `AA` bimodule `M` with a type
`D` structure `N`, on all row vectors `φ : X → M`:
`m_{i+1}(b₁, …, bᵢ, m ⊗ x) = ∑_k (m_{i,1,k} ⊗ 1)(b₁, …, bᵢ, m ⊗ δ^k (x))`. They are the operations
of the matrix bimodule of `M` twisted on the right by the coefficient matrix of `N`. The sums are
finite when `M` or `N` is bounded; otherwise this is `0` by the convention of
`TauCeti.UngradedAInfinityBimodule.twistedLeftAct`. -/
noncomputable def typeAABoxAct (N : TypeDStructure dA ι X) (Mm : UngradedAInfinityBimodule dB dA M)
    (i : ℕ) : MultilinearMap (RingHom.id R) (fun _ : Fin i => B) ((X → M) →ₗ[R] X → M) :=
  (Mm.matrix X).twistedLeftAct N.coeff i

theorem typeAABoxAct_def (N : TypeDStructure dA ι X) (Mm : UngradedAInfinityBimodule dB dA M)
    (i : ℕ) : N.typeAABoxAct Mm i = (Mm.matrix X).twistedLeftAct N.coeff i :=
  (rfl)

/-- The operations on all row vectors are unchanged by assigning unit idempotents. -/
@[simp]
theorem typeAABoxAct_withUnitIdem (N : TypeDStructure dA ι X)
    (Mm : UngradedAInfinityBimodule dB dA M) (i : ℕ) :
    N.withUnitIdem.typeAABoxAct Mm i = N.typeAABoxAct Mm i := by
  rw [typeAABoxAct_def, typeAABoxAct_def, withUnitIdem_coeff]

/-- **The operations of `M ⊠ N` as sums over paths.** When the operations
`m_{i,1,n}(b, ·, δ, …, δ)` of the matrix bimodule vanish for `n ≥ K`, the `z`-component of
`m_{i+1}(b, φ)` is the sum, over the paths `x₀ → ⋯ → xₙ = z` of length `n < K`, of
`m_{i,1,n}(b, φ x₀, δ x₀ x₁, …, δ xₙ₋₁ xₙ)`. -/
theorem typeAABoxAct_apply_eq_sum (N : TypeDStructure dA ι X)
    (Mm : UngradedAInfinityBimodule dB dA M) {i K : ℕ}
    (hK : ∀ n, K ≤ n → ∀ b : Fin i → B, (Mm.matrixAct X i n b fun _ => N.coeff) = 0)
    (b : Fin i → B) (φ : X → M) (z : X) :
    N.typeAABoxAct Mm i b φ z = ∑ n ∈ range K, ∑ x : Fin (n + 1) → X,
      if x (Fin.last n) = z then
        Mm.act i n b (fun l => N.coeff (x l.castSucc) (x l.succ)) (φ (x 0))
      else 0 := by
  rw [typeAABoxAct_def, UngradedAInfinityBimodule.twistedLeftAct_apply_eq_sum _ _
    (by simpa only [UngradedAInfinityBimodule.matrix_act] using hK)]
  simp only [Finset.sum_apply, UngradedAInfinityBimodule.matrix_act,
    UngradedAInfinityBimodule.matrixAct_apply]

/-- **The operations of `M ⊠ N` for a bimodule bounded on the right, as sums over paths.** If the
operations `m_{i,1,n}` of `M` vanish for `n ≥ K`, the `z`-component of `m_{i+1}(b, φ)` is the
sum, over the paths `x₀ → ⋯ → xₙ = z` of length `n < K`, of
`m_{i,1,n}(b, φ x₀, δ x₀ x₁, …, δ xₙ₋₁ xₙ)`. -/
theorem typeAABoxAct_apply_eq_sum_of_act_eq_zero (N : TypeDStructure dA ι X)
    (Mm : UngradedAInfinityBimodule dB dA M) {i K : ℕ} (hK : ∀ n, K ≤ n → Mm.act i n = 0)
    (b : Fin i → B) (φ : X → M) (z : X) :
    N.typeAABoxAct Mm i b φ z = ∑ n ∈ range K, ∑ x : Fin (n + 1) → X,
      if x (Fin.last n) = z then
        Mm.act i n b (fun l => N.coeff (x l.castSucc) (x l.succ)) (φ (x 0))
      else 0 :=
  N.typeAABoxAct_apply_eq_sum Mm (fun n hn b' => by
    rw [Mm.matrixAct_eq_zero_of_act_eq_zero X (hK n hn), zero_apply, zero_apply]) b φ z

/-- **The operations of `M ⊠ N` for a bounded type `D` structure, as sums over paths.** If the
iterates `δⁿ` of `N` vanish for `n ≥ K`, as they do from some `K` on when `N` is bounded
(`TauCeti.TypeDStructure.isBounded_iff`), the `z`-component of `m_{i+1}(b, φ)` is the sum, over
the paths `x₀ → ⋯ → xₙ = z` of length `n < K`, of `m_{i,1,n}(b, φ x₀, δ x₀ x₁, …, δ xₙ₋₁ xₙ)`. -/
theorem typeAABoxAct_apply_eq_sum_of_iteratedCoeff_eq_zero (N : TypeDStructure dA ι X)
    (Mm : UngradedAInfinityBimodule dB dA M) {i K : ℕ}
    (hK : ∀ n, K ≤ n → ∀ x z, N.iteratedCoeff n x z = 0) (b : Fin i → B) (φ : X → M) (z : X) :
    N.typeAABoxAct Mm i b φ z = ∑ n ∈ range K, ∑ x : Fin (n + 1) → X,
      if x (Fin.last n) = z then
        Mm.act i n b (fun l => N.coeff (x l.castSucc) (x l.succ)) (φ (x 0))
      else 0 :=
  N.typeAABoxAct_apply_eq_sum Mm (fun n hn b' => by
    rw [Mm.matrixAct_apply_eq]
    exact N.ungradedMatrixAct_eq_zero_of_iteratedCoeff_eq_zero _ (hK n hn) fun _ => Or.inl rfl)
    b φ z

/-- The operation `m_{i+1}` of `M ⊠ N` vanishes when the operations `m_{i,1,n}(b, ·, δ, …, δ)` of
the matrix bimodule vanish for `n ≥ K` and the operations `m_{i,1,n}` of `M` vanish for `n < K`. -/
theorem typeAABoxAct_eq_zero (N : TypeDStructure dA ι X) (Mm : UngradedAInfinityBimodule dB dA M)
    {i K : ℕ} (hK : ∀ n, K ≤ n → ∀ b : Fin i → B, (Mm.matrixAct X i n b fun _ => N.coeff) = 0)
    (hi : ∀ n < K, Mm.act i n = 0) : N.typeAABoxAct Mm i = 0 := by
  refine MultilinearMap.ext fun b => LinearMap.ext fun φ => funext fun z => ?_
  rw [N.typeAABoxAct_apply_eq_sum Mm hK]
  refine sum_eq_zero fun n hn => sum_eq_zero fun x _ => ?_
  simp [hi n (mem_range.1 hn)]

/-- Under either boundedness hypothesis, the path sums `Fm` of a family `F` of components vanish
for all large numbers of right inputs, on the tuples of copies of the coefficient matrix of `N` and
of its derivative. -/
private theorem exists_ungradedMatrixAct_eq_zero {M' : Type*} [AddCommGroup M'] [Module R M']
    (N : TypeDStructure dA ι X)
    (F : (i j : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin i => B)
      (MultilinearMap (RingHom.id R) (fun _ : Fin j => A) (M →ₗ[R] M')))
    (Fm : (i j : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin i => B)
      (MultilinearMap (RingHom.id R) (fun _ : Fin j => Matrix X X A) ((X → M) →ₗ[R] X → M')))
    (hFm : ∀ i j, Fm i j = (ungradedMatrixAct X j).compMultilinearMap (F i j))
    (h : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → F i n = 0) (i : ℕ) :
    ∃ K, ∀ n, K ≤ n → ∀ (b : Fin i → B) (G : Fin n → Matrix X X A),
      (∀ l, G l ∈ ({N.coeff, N.coeff.map dA} : Set (Matrix X X A))) → Fm i n b G = 0 := by
  rcases h with hN | hF
  · obtain ⟨K, hK⟩ := N.isBounded_iff.mp hN
    exact ⟨K, fun n hn b G hG => by
      rw [hFm, LinearMap.compMultilinearMap_apply]
      exact N.ungradedMatrixAct_eq_zero_of_iteratedCoeff_eq_zero _ (hK n hn) hG⟩
  · obtain ⟨K, hK⟩ := hF i
    exact ⟨K, fun n hn b G _ => by
      rw [hFm, hK n hn, LinearMap.compMultilinearMap_zero, zero_apply, zero_apply]⟩

/-- Under either boundedness hypothesis, the operations of the matrix bimodule vanish for all large
numbers of right inputs, on the tuples of copies of the coefficient matrix of `N` and of its
derivative. This is the finiteness hypothesis of
`TauCeti.UngradedAInfinityBimodule.twistedLeftModule` for the box tensor product `M ⊠ N`. -/
theorem exists_matrixAct_eq_zero (N : TypeDStructure dA ι X)
    (Mm : UngradedAInfinityBimodule dB dA M)
    (h : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0) (i : ℕ) :
    ∃ K, ∀ n, K ≤ n → ∀ (b : Fin i → B) (F : Fin n → Matrix X X A),
      (∀ l, F l ∈ ({N.coeff, N.coeff.map dA} : Set (Matrix X X A))) →
        (Mm.matrix X).act i n b F = 0 :=
  N.exists_ungradedMatrixAct_eq_zero Mm.act _
    (by simp only [UngradedAInfinityBimodule.matrix_act, UngradedAInfinityBimodule.matrixAct_def,
      implies_true]) h i

/-- **The box tensor product of a type `AA` bimodule with a type `D` structure.** Let `M` be a
type `AA` bimodule `_B M_A` and `N` a type `D` structure over `A`, and suppose that `N` is bounded
or that, for each number of left inputs, the operations of `M` vanish from some number of right
inputs on. Then the operations `TauCeti.TypeDStructure.typeAABoxAct` make the row vectors `X → M`
an `A∞` right module over `Bᵐᵒᵖ`, with `m_{n+1}(φ, c₁, …, cₙ) = m_{n+1}(unop cₙ, …, unop c₁, φ)`.
This is the box tensor product of a type `AA` bimodule with a type `D` structure of
Lipshitz–Ozsváth–Thurston, with `B` the opposite of the algebra over which the result is a type
`A` module. -/
noncomputable def typeAABoxModule (N : TypeDStructure dA ι X)
    (Mm : UngradedAInfinityBimodule dB dA M)
    (h : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0) :
    UngradedAInfinityRightModule ((opLinearEquiv R).conj dB) (X → M) :=
  (Mm.matrix X).twistedLeftModule N.coeff N.map_coeff_add_coeff_mul_coeff (Or.inl rfl)
    (Or.inr rfl) (N.exists_matrixAct_eq_zero Mm h)

/-- The operation `m_{n+1}(·, c₁, …, cₙ)` of `M ⊠ N` over `Bᵐᵒᵖ` is the operation
`m_{n+1}(unop cₙ, …, unop c₁, ·)` with left inputs in `B`. -/
@[simp]
theorem typeAABoxModule_act (N : TypeDStructure dA ι X) (Mm : UngradedAInfinityBimodule dB dA M)
    (h : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0) (n : ℕ) (c : Fin n → Bᵐᵒᵖ) :
    (N.typeAABoxModule Mm h).act n c = N.typeAABoxAct Mm n fun l => unop (c (Fin.rev l)) := by
  rw [typeAABoxAct_def]
  exact (Mm.matrix X).twistedLeftModule_act _ _ _ _ n c

/-- **Forgetting the left action.** The operation `m₁` of `M ⊠ N`, with no left input, is the box
tensor differential of the underlying right module of `M` with `N`. No boundedness is needed: the
two sides are the same sum, finite or not. -/
@[simp]
theorem typeAABoxAct_zero (N : TypeDStructure dA ι X) (Mm : UngradedAInfinityBimodule dB dA M)
    (b : Fin 0 → B) : N.typeAABoxAct Mm 0 b = N.typeABoxDifferential Mm.toRightModule := by
  rw [typeAABoxAct_def, UngradedAInfinityBimodule.twistedLeftAct_zero,
    UngradedAInfinityBimodule.toRightModule_matrix, typeABoxDifferential_def]

/-- The operation `m₁` of `M ⊠ N` over `Bᵐᵒᵖ` is the box tensor differential of the underlying
right module of `M` with `N`. -/
theorem typeAABoxModule_act_zero (N : TypeDStructure dA ι X)
    (Mm : UngradedAInfinityBimodule dB dA M)
    (h : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0) (c : Fin 0 → Bᵐᵒᵖ) :
    (N.typeAABoxModule Mm h).act 0 c = N.typeABoxDifferential Mm.toRightModule := by
  rw [typeAABoxModule_act, typeAABoxAct_zero]

/-- The box tensor product `M ⊠ N` has no operation with `k` left inputs when `M` has none with
`k` left inputs. -/
theorem typeAABoxModule_act_eq_zero (N : TypeDStructure dA ι X)
    (Mm : UngradedAInfinityBimodule dB dA M)
    (h : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0) {k : ℕ}
    (hk : ∀ n, Mm.act k n = 0) : (N.typeAABoxModule Mm h).act k = 0 := by
  refine MultilinearMap.ext fun c => ?_
  rw [typeAABoxModule_act, N.typeAABoxAct_eq_zero Mm (K := 0) (fun n _ b => by
    rw [Mm.matrixAct_eq_zero_of_act_eq_zero X (hk n), zero_apply, zero_apply]) fun n hn =>
    absurd hn n.not_lt_zero, zero_apply, zero_apply]

/-! ### Strictly unital bimodules -/

section StrictUnit

variable {S' : Type*} {ιB : S' → B}

/-- **The operations of `M ⊠ N` preserve `M ⊗_I N`.** Let `M` be a strictly unital type `AA`
bimodule over a ring of characteristic two, whose idempotents `ι s` of `A` are cycles. If a row
vector `φ` lies in the box tensor product `M ⊗_I N` over the idempotents of the underlying right
module of `M`, `m_{0,1,1}(φ x, ι (idem x)) = φ x` for every generator `x`, then so does every
operation `m_{i+1}(b₁, …, bᵢ, φ)` of `M ⊠ N`. -/
theorem typeAABoxAct_mem_typeABoxTensor [CharP R 2] (N : TypeDStructure dA ι X)
    {Mm : UngradedAInfinityBimodule dB dA M} (hMm : Mm.IsStrictlyUnital ιB ι)
    (hι : ∀ s, dA (ι s) = 0) {i : ℕ} (b : Fin i → B) {φ : X → M}
    (hφ : φ ∈ N.typeABoxTensor Mm.toRightModule) :
    N.typeAABoxAct Mm i b φ ∈ N.typeABoxTensor Mm.toRightModule :=
  mem_typeABoxTensor_iff.2 fun z => by
    rw [UngradedAInfinityBimodule.toRightModule_act, typeAABoxAct_def]
    exact hMm.act_zero_one_matrix_twistedLeftAct_apply X (hι _) (fun y => N.coeff_mul_idem y z) b
      (by rw [← UngradedAInfinityBimodule.toRightModule_act]; exact mem_typeABoxTensor_iff.1 hφ z)

/-- **The box tensor product over the idempotents of a strictly unital type `AA` bimodule with a
type `D` structure.** Let `M` be a strictly unital type `AA` bimodule `_B M_A` over a ring of
characteristic two, whose idempotents of `A` are cycles, and `N` a type `D` structure over `A`,
with `N` bounded or, for each number of left inputs, the operations of `M` vanishing from some
number of right inputs on. Then the box tensor product `M ⊗_I N` over the idempotents
(`TauCeti.TypeDStructure.typeABoxTensor` of the underlying right module of `M`) is an `A∞` right
module over `Bᵐᵒᵖ`, with the operations of `TauCeti.TypeDStructure.typeAABoxModule`. -/
noncomputable def typeAABoxTensorModule [CharP R 2] (N : TypeDStructure dA ι X)
    (Mm : UngradedAInfinityBimodule dB dA M)
    (h : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0) (hMm : Mm.IsStrictlyUnital ιB ι)
    (hι : ∀ s, dA (ι s) = 0) :
    UngradedAInfinityRightModule ((opLinearEquiv R).conj dB) (N.typeABoxTensor Mm.toRightModule) :=
  (N.typeAABoxModule Mm h).restrict _ fun n c φ hφ => by
    rw [typeAABoxModule_act]
    exact N.typeAABoxAct_mem_typeABoxTensor hMm hι _ hφ

/-- The operation `m_{n+1}(·, c₁, …, cₙ)` of `M ⊗_I N` over `Bᵐᵒᵖ` is the operation
`m_{n+1}(unop cₙ, …, unop c₁, ·)` of `M ⊠ N` with left inputs in `B`. -/
@[simp]
theorem coe_typeAABoxTensorModule_act_apply [CharP R 2] (N : TypeDStructure dA ι X)
    (Mm : UngradedAInfinityBimodule dB dA M)
    (h : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0) (hMm : Mm.IsStrictlyUnital ιB ι)
    (hι : ∀ s, dA (ι s) = 0) (n : ℕ) (c : Fin n → Bᵐᵒᵖ) (φ : N.typeABoxTensor Mm.toRightModule) :
    ((N.typeAABoxTensorModule Mm h hMm hι).act n c φ : X → M) =
      N.typeAABoxAct Mm n (fun l => unop (c (Fin.rev l))) φ := by
  rw [typeAABoxTensorModule, UngradedAInfinityRightModule.coe_restrict_act_apply,
    typeAABoxModule_act]

/-- **Forgetting the left action.** The operation `m₁` of `M ⊗_I N` is the box tensor differential
on the box tensor product over the idempotents of the underlying right module of `M` with `N`. -/
theorem typeAABoxTensorModule_act_zero [CharP R 2] (N : TypeDStructure dA ι X)
    (Mm : UngradedAInfinityBimodule dB dA M)
    (h : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0) (hMm : Mm.IsStrictlyUnital ιB ι)
    (hι : ∀ s, dA (ι s) = 0) (c : Fin 0 → Bᵐᵒᵖ) :
    (N.typeAABoxTensorModule Mm h hMm hι).act 0 c =
      N.typeABoxTensorDifferential hMm.toRightModule hι :=
  LinearMap.ext fun φ => Subtype.ext <| by
    rw [coe_typeAABoxTensorModule_act_apply, typeAABoxAct_zero,
      coe_typeABoxTensorDifferential_apply]

/-- **`M ⊠ N` is strictly unital** for the units `op (ιB s)` of `Bᵐᵒᵖ` when the bimodule is
strictly unital: an operation with at least two left inputs vanishes on a unit left input whatever
its right inputs, so no condition on the idempotents of `A` is needed. -/
theorem isStrictlyUnital_typeAABoxModule (N : TypeDStructure dA ι X)
    (Mm : UngradedAInfinityBimodule dB dA M)
    (h : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0) (hMm : Mm.IsStrictlyUnital ιB ι) :
    (N.typeAABoxModule Mm h).IsStrictlyUnital fun s => op (ιB s) := by
  refine (UngradedAInfinityRightModule.isStrictlyUnital_iff _).2 fun n hn c l s hl => ?_
  rw [typeAABoxModule_act, typeAABoxAct_def,
    (hMm.matrix X).twistedLeftAct_eq_zero _ hn (l := Fin.rev l) (s := s) (by simp [hl])]

/-- **`M ⊗_I N` is strictly unital** for the units `op (ιB s)` of `Bᵐᵒᵖ`: its operations with at
least two algebra inputs vanish whenever an input is some `op (ιB s)`. -/
theorem isStrictlyUnital_typeAABoxTensorModule [CharP R 2] (N : TypeDStructure dA ι X)
    (Mm : UngradedAInfinityBimodule dB dA M)
    (h : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0) (hMm : Mm.IsStrictlyUnital ιB ι)
    (hι : ∀ s, dA (ι s) = 0) :
    (N.typeAABoxTensorModule Mm h hMm hι).IsStrictlyUnital fun s => op (ιB s) :=
  (N.isStrictlyUnital_typeAABoxModule Mm h hMm).restrict _ _

end StrictUnit

/-! ### Morphisms and homotopies induced by those of type `AA` bimodules -/

section Hom

variable {M' : Type*} [AddCommGroup M'] [Module R M'] {Mm : UngradedAInfinityBimodule dB dA M}
  {Mm' : UngradedAInfinityBimodule dB dA M'}

/-- The components of the morphism `M ⊠ N → M' ⊠ N` induced by a morphism `f` of type `AA`
bimodules, on all row vectors `φ : X → M`:
`f_{i+1}(b₁, …, bᵢ, m ⊗ x) = ∑_k (f_{i,1,k} ⊗ 1)(b₁, …, bᵢ, m ⊗ δ^k (x))`. They are the components
of the morphism of matrix bimodules of `f` twisted on the right by the coefficient matrix of `N`.
The sums are finite when `f` or `N` is bounded (sufficient, not necessary, conditions); when the
family of summands, indexed by `k`, has infinite support this is `0` by the convention of
`TauCeti.UngradedAInfinityBimoduleHom.twistedLeftMap`. -/
noncomputable def typeAABoxMap (N : TypeDStructure dA ι X) (f : UngradedAInfinityBimoduleHom Mm Mm')
    (i : ℕ) : MultilinearMap (RingHom.id R) (fun _ : Fin i => B) ((X → M) →ₗ[R] X → M') :=
  (f.matrix X).twistedLeftMap N.coeff i

theorem typeAABoxMap_def (N : TypeDStructure dA ι X) (f : UngradedAInfinityBimoduleHom Mm Mm')
    (i : ℕ) : N.typeAABoxMap f i = (f.matrix X).twistedLeftMap N.coeff i :=
  (rfl)

/-- **The components of the induced morphism as sums over paths.** When the components
`f_{i,1,n}(b, ·, δ, …, δ)` of the morphism of matrix bimodules vanish for `n ≥ K`, the
`z`-component of `f_{i+1}(b, φ)` is the sum, over the paths `x₀ → ⋯ → xₙ = z` of length `n < K`, of
`f_{i,1,n}(b, φ x₀, δ x₀ x₁, …, δ xₙ₋₁ xₙ)`. -/
theorem typeAABoxMap_apply_eq_sum (N : TypeDStructure dA ι X)
    (f : UngradedAInfinityBimoduleHom Mm Mm') {i K : ℕ}
    (hK : ∀ n, K ≤ n → ∀ b : Fin i → B, ((f.matrix X).map i n b fun _ => N.coeff) = 0)
    (b : Fin i → B) (φ : X → M) (z : X) :
    N.typeAABoxMap f i b φ z = ∑ n ∈ range K, ∑ x : Fin (n + 1) → X,
      if x (Fin.last n) = z then
        f.map i n b (fun l => N.coeff (x l.castSucc) (x l.succ)) (φ (x 0))
      else 0 := by
  rw [typeAABoxMap_def, UngradedAInfinityBimoduleHom.twistedLeftMap_apply_eq_sum _ _ hK]
  simp only [Finset.sum_apply, UngradedAInfinityBimoduleHom.matrix_map_apply]

/-- **The components of the induced morphism for a morphism bounded on the right, as sums over
paths.** If the components `f_{i,1,n}` of `f` vanish for `n ≥ K`, the `z`-component of
`f_{i+1}(b, φ)` is the sum, over the paths `x₀ → ⋯ → xₙ = z` of length `n < K`, of
`f_{i,1,n}(b, φ x₀, δ x₀ x₁, …, δ xₙ₋₁ xₙ)`. -/
theorem typeAABoxMap_apply_eq_sum_of_map_eq_zero (N : TypeDStructure dA ι X)
    (f : UngradedAInfinityBimoduleHom Mm Mm') {i K : ℕ} (hK : ∀ n, K ≤ n → f.map i n = 0)
    (b : Fin i → B) (φ : X → M) (z : X) :
    N.typeAABoxMap f i b φ z = ∑ n ∈ range K, ∑ x : Fin (n + 1) → X,
      if x (Fin.last n) = z then
        f.map i n b (fun l => N.coeff (x l.castSucc) (x l.succ)) (φ (x 0))
      else 0 :=
  N.typeAABoxMap_apply_eq_sum f (fun n hn b' => by
    rw [UngradedAInfinityBimoduleHom.matrix_map_eq_zero_of_map_eq_zero X f (hK n hn), zero_apply,
      zero_apply]) b φ z

/-- The components of `f ⊠ N` are those of `f` applied to the components of a row vector, when the
components of `f` with a right input vanish: only the constant paths contribute. -/
theorem typeAABoxMap_apply_of_map_add_one_right (N : TypeDStructure dA ι X)
    {f : UngradedAInfinityBimoduleHom Mm Mm'} (hf : ∀ i j, f.map i (j + 1) = 0) (i : ℕ)
    (b : Fin i → B) (φ : X → M) (x : X) :
    N.typeAABoxMap f i b φ x = f.map i 0 b Fin.elim0 (φ x) := by
  rw [N.typeAABoxMap_apply_eq_sum_of_map_eq_zero f (K := 1) fun n hn => by
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
      exact hf i n,
    sum_range_one, ← (Equiv.funUnique (Fin 1) X).symm.sum_comp,
    Fintype.sum_eq_single x fun y hy => by simp [hy]]
  simp [Subsingleton.elim (fun _ : Fin 0 => N.coeff _ _) Fin.elim0]

/-- **The components of the induced morphism for a bounded type `D` structure, as sums over
paths.** If the iterates `δⁿ` of `N` vanish for `n ≥ K`, the `z`-component of `f_{i+1}(b, φ)` is
the sum, over the paths `x₀ → ⋯ → xₙ = z` of length `n < K`, of
`f_{i,1,n}(b, φ x₀, δ x₀ x₁, …, δ xₙ₋₁ xₙ)`. -/
theorem typeAABoxMap_apply_eq_sum_of_iteratedCoeff_eq_zero (N : TypeDStructure dA ι X)
    (f : UngradedAInfinityBimoduleHom Mm Mm') {i K : ℕ}
    (hK : ∀ n, K ≤ n → ∀ x z, N.iteratedCoeff n x z = 0) (b : Fin i → B) (φ : X → M) (z : X) :
    N.typeAABoxMap f i b φ z = ∑ n ∈ range K, ∑ x : Fin (n + 1) → X,
      if x (Fin.last n) = z then
        f.map i n b (fun l => N.coeff (x l.castSucc) (x l.succ)) (φ (x 0))
      else 0 :=
  N.typeAABoxMap_apply_eq_sum f (fun n hn b' => by
    rw [UngradedAInfinityBimoduleHom.matrix_map, LinearMap.compMultilinearMap_apply]
    exact N.ungradedMatrixAct_eq_zero_of_iteratedCoeff_eq_zero _ (hK n hn) fun _ => Or.inl rfl)
    b φ z

/-- **The morphism of box tensor products induced by a morphism of type `AA` bimodules.** Let `f`
be a morphism of type `AA` bimodules from `M` to `M'`, and suppose that `N` is bounded or that, for
each number of left inputs, the operations of `M` and of `M'` and the components of `f` vanish from
some number of right inputs on. Then the components `TauCeti.TypeDStructure.typeAABoxMap` form a
morphism of `A∞` right modules over `Bᵐᵒᵖ` from `M ⊠ N` to `M' ⊠ N`, with
`f_{n+1}(φ, c₁, …, cₙ) = f_{n+1}(unop cₙ, …, unop c₁, φ)`. -/
noncomputable def typeAABoxModuleHom (N : TypeDStructure dA ι X)
    (f : UngradedAInfinityBimoduleHom Mm Mm')
    (h : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    (h' : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm'.act i n = 0)
    (hf : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → f.map i n = 0) :
    UngradedAInfinityRightModuleHom (N.typeAABoxModule Mm h) (N.typeAABoxModule Mm' h') :=
  (f.matrix X).twistedLeftModuleHom N.coeff N.map_coeff_add_coeff_mul_coeff (Or.inl rfl)
    (Or.inr rfl) (N.exists_matrixAct_eq_zero Mm h) (N.exists_matrixAct_eq_zero Mm' h')
    (N.exists_ungradedMatrixAct_eq_zero f.map _ (f.matrix_map X) hf)

/-- The component `f_{n+1}(·, c₁, …, cₙ)` of the induced morphism over `Bᵐᵒᵖ` is the component
`f_{n+1}(unop cₙ, …, unop c₁, ·)` with left inputs in `B`. -/
@[simp]
theorem typeAABoxModuleHom_map (N : TypeDStructure dA ι X)
    (f : UngradedAInfinityBimoduleHom Mm Mm')
    (h : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    (h' : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm'.act i n = 0)
    (hf : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → f.map i n = 0) (n : ℕ) (c : Fin n → Bᵐᵒᵖ) :
    (N.typeAABoxModuleHom f h h' hf).map n c = N.typeAABoxMap f n fun l => unop (c (Fin.rev l)) :=
  (f.matrix X).twistedLeftModuleHom_map (β := N.coeff) _ _ _ _ _ _ n c

/-- **The identity morphism induces the identity** of `M ⊠ N`, over a ring of characteristic
two. -/
@[simp]
theorem typeAABoxModuleHom_id [CharP R 2] (N : TypeDStructure dA ι X)
    (h : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    (hid : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → (UngradedAInfinityBimoduleHom.id Mm).map i n = 0) :
    N.typeAABoxModuleHom (UngradedAInfinityBimoduleHom.id Mm) h h hid =
      UngradedAInfinityRightModuleHom.id (N.typeAABoxModule Mm h) := by
  refine UngradedAInfinityRightModuleHom.ext (funext fun n => MultilinearMap.ext fun c =>
    LinearMap.ext fun φ => ?_)
  rw [typeAABoxModuleHom_map, typeAABoxMap_def, UngradedAInfinityBimoduleHom.matrix_id]
  rcases n with _ | n
  · rw [UngradedAInfinityBimoduleHom.twistedLeftMap_id_zero,
      UngradedAInfinityRightModuleHom.id_map_zero]
  · simp only [UngradedAInfinityBimoduleHom.twistedLeftMap_id_add_one,
      UngradedAInfinityRightModuleHom.id_map_add_one, zero_apply, LinearMap.zero_apply]

section Comp

variable {M'' : Type*} [AddCommGroup M''] [Module R M'']
  {Mm'' : UngradedAInfinityBimodule dB dA M''}

/-- **The components induced by a composite.** Over a ring of characteristic two, let `f` and `g`
be morphisms of type `AA` bimodules from `M` to `M'` and from `M'` to `M''`, and suppose that `N`
is bounded or that, for each number of left inputs, the components of `f` and of `g` vanish from
some number of right inputs on. Then the components of the morphism `M ⊠ N → M'' ⊠ N` induced by
`g ∘ f` are the composites
`(g ∘ f)_{i+1}(b, φ) = ∑_p g_{p+1}(b₁, …, b_p, f_{i-p+1}(b_{p+1}, …, bᵢ, φ))` of the components
induced by `g` and by `f`. -/
theorem typeAABoxMap_comp [CharP R 2] (N : TypeDStructure dA ι X)
    (g : UngradedAInfinityBimoduleHom Mm' Mm'') (f : UngradedAInfinityBimoduleHom Mm Mm')
    (hf : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → f.map i n = 0)
    (hg : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → g.map i n = 0) (i : ℕ) (b : Fin i → B)
    (φ : X → M) :
    N.typeAABoxMap (g.comp f) i b φ =
      ∑ p : Fin (i + 1), N.typeAABoxMap g p (fun l => b ⟨l, by omega⟩)
        (N.typeAABoxMap f (i - p) (fun l => b ⟨p + l, by omega⟩) φ) := by
  rw [typeAABoxMap_def, UngradedAInfinityBimoduleHom.matrix_comp]
  exact UngradedAInfinityBimoduleHom.twistedLeftMap_comp (g.matrix X) (f.matrix X)
    (U := {N.coeff, N.coeff.map dA}) (Or.inl rfl)
    (N.exists_ungradedMatrixAct_eq_zero f.map _ (f.matrix_map X) hf)
    (N.exists_ungradedMatrixAct_eq_zero g.map _ (g.matrix_map X) hg) i b φ

/-- **The box tensor product with `N` preserves composition.** Over a ring of characteristic two,
under the hypotheses of `TauCeti.TypeDStructure.typeAABoxModuleHom` for morphisms `f` from `M` to
`M'` and `g` from `M'` to `M''` of type `AA` bimodules (those for their composite follow, by
`TauCeti.UngradedAInfinityBimoduleHom.exists_comp_map_eq_zero`), the morphism
`M ⊠ N → M'' ⊠ N` of `A∞` modules over `Bᵐᵒᵖ` induced by `g ∘ f` is the composite of those induced
by `g` and by `f`. With `TauCeti.TypeDStructure.typeAABoxModuleHom_id`, the box tensor product with
`N` is a functor in the type `AA` bimodule. -/
theorem typeAABoxModuleHom_comp [CharP R 2] (N : TypeDStructure dA ι X)
    (g : UngradedAInfinityBimoduleHom Mm' Mm'') (f : UngradedAInfinityBimoduleHom Mm Mm')
    (h : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    (h' : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm'.act i n = 0)
    (h'' : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm''.act i n = 0)
    (hf : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → f.map i n = 0)
    (hg : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → g.map i n = 0) :
    N.typeAABoxModuleHom (g.comp f) h h''
        (hf.elim Or.inl fun hf => hg.imp id (g.exists_comp_map_eq_zero f hf)) =
      (N.typeAABoxModuleHom g h' h'' hg).comp (N.typeAABoxModuleHom f h h' hf) := by
  refine UngradedAInfinityRightModuleHom.ext (funext fun n => MultilinearMap.ext fun c =>
    LinearMap.ext fun φ => ?_)
  rw [typeAABoxModuleHom_map, UngradedAInfinityRightModuleHom.comp_map_apply,
    sum_comp_op (N.typeAABoxMap g) _ (N.typeAABoxModuleHom_map g h' h'' hg) (N.typeAABoxMap f) _
      (N.typeAABoxModuleHom_map f h h' hf)]
  exact typeAABoxMap_comp N g f hf hg n _ φ

end Comp

/-- The components of the homotopy of box tensor products induced by a homotopy `H` of morphisms
of type `AA` bimodules, on all row vectors `φ : X → M`:
`h_{i+1}(b₁, …, bᵢ, m ⊗ x) = ∑_k (h_{i,1,k} ⊗ 1)(b₁, …, bᵢ, m ⊗ δ^k (x))`. They are the components
of the homotopy of matrix bimodules of `H` twisted on the right by the coefficient matrix of `N`.
The sums are finite when `H` or `N` is bounded (sufficient, not necessary, conditions); when the
family of summands, indexed by `k`, has infinite support this is `0` by the convention of
`TauCeti.UngradedAInfinityBimoduleHom.Homotopy.twistedLeftMap`. -/
noncomputable def typeAABoxHomotopyMap (N : TypeDStructure dA ι X)
    {f g : UngradedAInfinityBimoduleHom Mm Mm'} (H : UngradedAInfinityBimoduleHom.Homotopy f g)
    (i : ℕ) : MultilinearMap (RingHom.id R) (fun _ : Fin i => B) ((X → M) →ₗ[R] X → M') :=
  (H.matrix X).twistedLeftMap N.coeff i

theorem typeAABoxHomotopyMap_def (N : TypeDStructure dA ι X)
    {f g : UngradedAInfinityBimoduleHom Mm Mm'} (H : UngradedAInfinityBimoduleHom.Homotopy f g)
    (i : ℕ) : N.typeAABoxHomotopyMap H i = (H.matrix X).twistedLeftMap N.coeff i :=
  (rfl)

/-- **The components of the induced homotopy as sums over paths.** When the components
`h_{i,1,n}(b, ·, δ, …, δ)` of the homotopy of matrix bimodules vanish for `n ≥ K`, the
`z`-component of `h_{i+1}(b, φ)` is the sum, over the paths `x₀ → ⋯ → xₙ = z` of length `n < K`, of
`h_{i,1,n}(b, φ x₀, δ x₀ x₁, …, δ xₙ₋₁ xₙ)`. -/
theorem typeAABoxHomotopyMap_apply_eq_sum (N : TypeDStructure dA ι X)
    {f g : UngradedAInfinityBimoduleHom Mm Mm'} (H : UngradedAInfinityBimoduleHom.Homotopy f g)
    {i K : ℕ} (hK : ∀ n, K ≤ n → ∀ b : Fin i → B, ((H.matrix X).map i n b fun _ => N.coeff) = 0)
    (b : Fin i → B) (φ : X → M) (z : X) :
    N.typeAABoxHomotopyMap H i b φ z = ∑ n ∈ range K, ∑ x : Fin (n + 1) → X,
      if x (Fin.last n) = z then
        H.map i n b (fun l => N.coeff (x l.castSucc) (x l.succ)) (φ (x 0))
      else 0 := by
  rw [typeAABoxHomotopyMap_def,
    UngradedAInfinityBimoduleHom.Homotopy.twistedLeftMap_apply_eq_sum _ _ hK]
  simp only [Finset.sum_apply, UngradedAInfinityBimoduleHom.Homotopy.matrix_map_apply]

/-- **The components of the induced homotopy for a homotopy bounded on the right, as sums over
paths.** If the components `h_{i,1,n}` of `H` vanish for `n ≥ K`, the `z`-component of
`h_{i+1}(b, φ)` is the sum, over the paths `x₀ → ⋯ → xₙ = z` of length `n < K`, of
`h_{i,1,n}(b, φ x₀, δ x₀ x₁, …, δ xₙ₋₁ xₙ)`. -/
theorem typeAABoxHomotopyMap_apply_eq_sum_of_map_eq_zero (N : TypeDStructure dA ι X)
    {f g : UngradedAInfinityBimoduleHom Mm Mm'} (H : UngradedAInfinityBimoduleHom.Homotopy f g)
    {i K : ℕ} (hK : ∀ n, K ≤ n → H.map i n = 0) (b : Fin i → B) (φ : X → M) (z : X) :
    N.typeAABoxHomotopyMap H i b φ z = ∑ n ∈ range K, ∑ x : Fin (n + 1) → X,
      if x (Fin.last n) = z then
        H.map i n b (fun l => N.coeff (x l.castSucc) (x l.succ)) (φ (x 0))
      else 0 :=
  N.typeAABoxHomotopyMap_apply_eq_sum H (fun n hn b' => by
    rw [UngradedAInfinityBimoduleHom.Homotopy.matrix_map_eq_zero_of_map_eq_zero X H (hK n hn),
      zero_apply, zero_apply]) b φ z

/-- **The components of the induced homotopy for a bounded type `D` structure, as sums over
paths.** If the iterates `δⁿ` of `N` vanish for `n ≥ K`, the `z`-component of `h_{i+1}(b, φ)` is
the sum, over the paths `x₀ → ⋯ → xₙ = z` of length `n < K`, of
`h_{i,1,n}(b, φ x₀, δ x₀ x₁, …, δ xₙ₋₁ xₙ)`. -/
theorem typeAABoxHomotopyMap_apply_eq_sum_of_iteratedCoeff_eq_zero (N : TypeDStructure dA ι X)
    {f g : UngradedAInfinityBimoduleHom Mm Mm'} (H : UngradedAInfinityBimoduleHom.Homotopy f g)
    {i K : ℕ} (hK : ∀ n, K ≤ n → ∀ x z, N.iteratedCoeff n x z = 0) (b : Fin i → B) (φ : X → M)
    (z : X) :
    N.typeAABoxHomotopyMap H i b φ z = ∑ n ∈ range K, ∑ x : Fin (n + 1) → X,
      if x (Fin.last n) = z then
        H.map i n b (fun l => N.coeff (x l.castSucc) (x l.succ)) (φ (x 0))
      else 0 :=
  N.typeAABoxHomotopyMap_apply_eq_sum H (fun n hn b' => by
    rw [UngradedAInfinityBimoduleHom.Homotopy.matrix_map, LinearMap.compMultilinearMap_apply]
    exact N.ungradedMatrixAct_eq_zero_of_iteratedCoeff_eq_zero _ (hK n hn) fun _ => Or.inl rfl)
    b φ z

/-- **The homotopy of box tensor products induced by a homotopy of morphisms of type `AA`
bimodules.** Let `H` be a homotopy between morphisms `f` and `g` of type `AA` bimodules from `M` to
`M'`, and suppose that `N` is bounded or that, for each number of left inputs, the operations of
`M` and `M'` and the components of `f`, `g` and `H` vanish from some number of right inputs on.
Then `h_{i+1}(b₁, …, bᵢ, m ⊗ x) = ∑_k (h_{i,1,k} ⊗ 1)(b₁, …, bᵢ, m ⊗ δ^k (x))`, read over `Bᵐᵒᵖ`,
is a homotopy between the morphisms `M ⊠ N → M' ⊠ N` induced by `f` and `g`. -/
noncomputable def typeAABoxModuleHomotopy (N : TypeDStructure dA ι X)
    {f g : UngradedAInfinityBimoduleHom Mm Mm'} (H : UngradedAInfinityBimoduleHom.Homotopy f g)
    (h : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    (h' : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm'.act i n = 0)
    (hf : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → f.map i n = 0)
    (hg : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → g.map i n = 0)
    (hH : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → H.map i n = 0) :
    UngradedAInfinityRightModuleHom.Homotopy (N.typeAABoxModuleHom f h h' hf)
      (N.typeAABoxModuleHom g h h' hg) :=
  (H.matrix X).twistedLeftModuleHomotopy N.coeff N.map_coeff_add_coeff_mul_coeff (Or.inl rfl)
    (Or.inr rfl) (N.exists_matrixAct_eq_zero Mm h) (N.exists_matrixAct_eq_zero Mm' h')
    (N.exists_ungradedMatrixAct_eq_zero f.map _ (f.matrix_map X) hf)
    (N.exists_ungradedMatrixAct_eq_zero g.map _ (g.matrix_map X) hg)
    (N.exists_ungradedMatrixAct_eq_zero H.map _ (H.matrix_map X) hH)

/-- The component `h_{n+1}(·, c₁, …, cₙ)` of the induced homotopy over `Bᵐᵒᵖ` is the component
`h_{n+1}(unop cₙ, …, unop c₁, ·)` with left inputs in `B`. -/
@[simp]
theorem typeAABoxModuleHomotopy_map (N : TypeDStructure dA ι X)
    {f g : UngradedAInfinityBimoduleHom Mm Mm'} (H : UngradedAInfinityBimoduleHom.Homotopy f g)
    (h : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    (h' : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm'.act i n = 0)
    (hf : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → f.map i n = 0)
    (hg : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → g.map i n = 0)
    (hH : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → H.map i n = 0) (n : ℕ) (c : Fin n → Bᵐᵒᵖ) :
    (N.typeAABoxModuleHomotopy H h h' hf hg hH).map n c =
      N.typeAABoxHomotopyMap H n fun l => unop (c (Fin.rev l)) :=
  (H.matrix X).twistedLeftModuleHomotopy_map (β := N.coeff) _ _ _ _ _ _ _ _ n c

end Hom

end TypeDStructure

end TauCeti
