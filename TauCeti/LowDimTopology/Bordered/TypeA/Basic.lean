/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.AInfinity.Module.Right.Ungraded.Matrix
public import TauCeti.LowDimTopology.Bordered.TypeD

/-!
# The box tensor product of a type `A` module with a type `D` structure

In bordered Heegaard Floer homology, the Floer complex of a closed three-manifold cut along a
surface `F` into two pieces is homotopy equivalent to the box tensor product `M ⊠ N` of a type `A`
module `M` over the algebra `A` of `F` with a type `D` structure `N` over `A`. A type `A` module
is an `A∞` right module (`TauCeti.UngradedAInfinityRightModule`) and, unlike the differential
modules of `TauCeti.LowDimTopology.Bordered.TypeD`, may carry higher operations `m_{k+1}` for
`k ≥ 2`. The box tensor differential is then

`∂ (m ⊗ x) = ∑_k (m_{k+1} ⊗ 1) (m ⊗ δ^k (x))`,

where `δ^k : N → A^{⊗ k} ⊗ N` is the `k`-fold iterate of the structure map of `N`. In a basis of
generators `X` of `N` with coefficient matrix `δ`, `δ^k x` is the sum over the paths
`x = x₀ → x₁ → ⋯ → x_k` of `δ x₀ x₁ ⊗ ⋯ ⊗ δ xₖ₋₁ xₖ ⊗ xₖ`, so the box tensor differential is the
twist (`TauCeti.UngradedAInfinityRightModule.twistedDifferential`) of the module of row vectors
over the matrix algebra (`TauCeti.UngradedAInfinityRightModule.matrix`) by the Maurer–Cartan
element `δ` (`TauCeti.TypeDStructure.typeABoxDifferential`). This differential is defined on all
row vectors `X → M` and depends on `N` only through `δ`. In characteristic two it preserves the
submodule `M ⊗ N` over the idempotents when `M` is strictly unital and the idempotents are cycles.

The sum over `k` is infinite in general, and the box tensor product is only defined under a
boundedness hypothesis. Two are treated here, over a ring of characteristic two; under either one
the differential squares to zero.

* The module `M` is bounded: its operations `m_{k+1}` vanish for `k ≥ K`
  (`TauCeti.TypeDStructure.typeABoxDifferential_typeABoxDifferential_of_act_eq_zero`).
* The type `D` structure is bounded (`TauCeti.TypeDStructure.IsBounded`): its iterates `δ^k`
  (`TauCeti.TypeDStructure.iteratedCoeff`) vanish for `k ≥ K`
  (`TauCeti.TypeDStructure.typeABoxDifferential_typeABoxDifferential_of_isBounded`).
  The derivative of a coefficient is the product of two coefficients, so the terms of the `A∞`
  relations along the paths of `N` are images of the iterates and vanish with them. This holds in
  particular when the generators carry a height which strictly increases along every nonzero
  coefficient: the paths of nonzero coefficients then have bounded length
  (`TauCeti.TypeDStructure.isBounded_of_lt`,
  `TauCeti.TypeDStructure.typeABoxDifferential_typeABoxDifferential_of_lt`).

Both are cases of a weaker condition, which neither `M` nor `N` need satisfy alone: the operations
of the matrix module vanish from some arity on along `δ` and `d δ`
(`TauCeti.TypeDStructure.typeABoxDifferential_typeABoxDifferential_of_matrixAct_eq_zero`). This
happens when the higher operations of `M` vanish on the particular coefficients of `N`.

There is also an algebraic square-zero result when `d δ = 0`. In this case the structure
equation gives `δ * δ = 0`, so all differential and product insertions in the relations vanish.
The resulting identity for `typeABoxDifferential` includes the case of infinitely many nonzero
operations along `δ`, where the defining `finsum` returns zero by convention. It does not assert
that the path sum is finite or that an unbounded pairing computes a Floer invariant.

A finite set of generators alone does not bound the sum: a coefficient `δ x x ≠ 0` gives paths of
every length. For a differential module, viewed as an `A∞` module with `m_{k+1} = 0` for `k ≥ 2`,
the differential is the box tensor differential `∂ φ = dM φ + φ ⬝ δ` of
`TauCeti.TypeDStructure.boxDifferential`
(`TauCeti.TypeDStructure.typeABoxDifferential_toUngradedAInfinityRightModule`).

**Strictly unital modules.** The type `A` modules of bordered Floer theory are strictly unital
(`TauCeti.UngradedAInfinityRightModule.IsStrictlyUnital`): their operations `m_{k+1}`, `k ≥ 2`,
vanish when an input is an idempotent `ι s`. The box tensor product over the idempotents is then
the submodule `M ⊗ N` of row vectors with `m₂(φ x, ι (idem x)) = φ x`
(`TauCeti.TypeDStructure.typeABoxTensor`), the analogue of `TauCeti.TypeDStructure.boxTensor` for
differential modules. When the idempotents are cycles, the box tensor differential preserves it
(`TauCeti.TypeDStructure.typeABoxDifferential_mem_typeABoxTensor`), giving the restricted
differential `TauCeti.TypeDStructure.typeABoxTensorDifferential`.

For functoriality and homotopy invariance in the type `D` structure, see
`TauCeti.LowDimTopology.Bordered.TypeA.Morphism`; for the maps induced by morphisms of `A∞`
modules, see `TauCeti.LowDimTopology.Bordered.TypeA.Hom`.

## Main definitions

* `TauCeti.TypeDStructure.typeABoxDifferential`: the box tensor differential of an `A∞` module
  with a type `D` structure, on row vectors.
* `TauCeti.TypeDStructure.typeABoxTensor`: the box tensor product `M ⊗ N` over the idempotents.
* `TauCeti.TypeDStructure.typeABoxTensorDifferential`: the box tensor differential restricted to
  `M ⊗ N`.

## Main results

* `TauCeti.TypeDStructure.typeABoxDifferential_typeABoxDifferential_of_act_eq_zero` and
  `TauCeti.TypeDStructure.typeABoxDifferential_typeABoxDifferential_of_isBounded`:
  the differential squares to zero when the module, respectively the type `D` structure, is
  bounded; `TauCeti.TypeDStructure.typeABoxDifferential_typeABoxDifferential_of_lt` is the case
  of a height on the generators, and
  `TauCeti.TypeDStructure.typeABoxDifferential_typeABoxDifferential_of_matrixAct_eq_zero` the
  common generalization.
* `TauCeti.TypeDStructure.typeABoxDifferential_comp_self_eq_zero_of_map_coeff_eq_zero`:
  the differential squares to zero when the algebra differential kills all coefficients.
* `TauCeti.TypeDStructure.typeABoxDifferential_apply_eq_sum`: the differential as a finite sum
  over paths of generators; under either boundedness hypothesis, see
  `TauCeti.TypeDStructure.typeABoxDifferential_apply_eq_sum_of_act_eq_zero` and
  `TauCeti.TypeDStructure.typeABoxDifferential_apply_eq_sum_of_lt`.
* `TauCeti.TypeDStructure.typeABoxDifferential_eq_zero_of_forall_act_eq_zero`: the differential
  vanishes when the operations of `M` vanish along every path of coefficients of `N`.
* `TauCeti.TypeDStructure.typeABoxDifferential_apply_eq_sum_lift_iteratedCoeff`: the differential
  is `∂ (m ⊗ x) = ∑_k (m_{k+1} ⊗ 1) (m ⊗ δ^k (x))`, with the iterates of the structure map. Its
  variant `typeABoxDifferential_apply_eq_sum_lift_iteratedCoeff_of_iteratedCoeff_eq_zero` (in the
  same namespace) assumes the iterates `δ^k` vanish for `k ≥ K`.
* `TauCeti.TypeDStructure.typeABoxDifferential_toUngradedAInfinityRightModule`: for a differential
  module it is the box tensor differential `TauCeti.TypeDStructure.boxDifferential`.
* `TauCeti.TypeDStructure.typeABoxDifferential_mem_typeABoxTensor`: for a strictly unital module,
  the differential preserves `M ⊗ N`.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bordered Heegaard Floer homology*, Mem. Amer.
  Math. Soc. **254** (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687),
  Chapter 2 (strictly unital `A∞` modules, boundedness of `A∞` modules and type `D` structures,
  and the box tensor product, equation (2.29)).
-/

public section

open Finset MulOpposite

namespace TauCeti

namespace TypeDStructure

variable {R A M : Type*} [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M] [Module R M]
  {d : A →ₗ[R] A} {S : Type*} {ι : S → A} {X : Type*} [Fintype X] [DecidableEq X]

/-- The **box tensor differential** of an `A∞` right module `M` with a type `D` structure `N`, on
all row vectors `φ : X → M`: `∂ (m ⊗ x) = ∑_k (m_{k+1} ⊗ 1) (m ⊗ δ^k (x))`. It is the twist of the
matrix module of `M` by the coefficient matrix of `N`. Boundedness of either factor suffices
for the sum to be finite. If infinitely many arities contribute nonzero linear maps, the sum is
`0` by the convention of `TauCeti.UngradedAInfinityRightModule.twistedDifferential`. -/
noncomputable def typeABoxDifferential (N : TypeDStructure d ι X)
    (Mm : UngradedAInfinityRightModule d M) : (X → M) →ₗ[R] X → M :=
  (Mm.matrix X).twistedDifferential N.coeff

theorem typeABoxDifferential_def (N : TypeDStructure d ι X)
    (Mm : UngradedAInfinityRightModule d M) :
    N.typeABoxDifferential Mm = (Mm.matrix X).twistedDifferential N.coeff :=
  (rfl)

/-- The box differential on rows is unchanged by assigning unit idempotents. -/
@[simp]
theorem typeABoxDifferential_withUnitIdem (N : TypeDStructure d ι X)
    (Mm : UngradedAInfinityRightModule d M) :
    N.withUnitIdem.typeABoxDifferential Mm = N.typeABoxDifferential Mm := by
  rw [typeABoxDifferential_def, typeABoxDifferential_def, withUnitIdem_coeff]

/-- **The box tensor differential as a sum over paths.** When the operations
`m_{n+1}(·, δ, …, δ)` of the matrix module vanish for `n ≥ K`, the `z`-component of `∂ φ` is the
sum, over the paths `x₀ → ⋯ → xₙ = z` of length `n < K`, of
`m_{n+1}(φ x₀, δ x₀ x₁, …, δ xₙ₋₁ xₙ)`. -/
theorem typeABoxDifferential_apply_eq_sum (N : TypeDStructure d ι X)
    (Mm : UngradedAInfinityRightModule d M) {K : ℕ}
    (hK : ∀ n, K ≤ n → (Mm.matrixAct X n fun _ => N.coeff) = 0) (φ : X → M) (z : X) :
    N.typeABoxDifferential Mm φ z = ∑ n ∈ range K, ∑ x : Fin (n + 1) → X,
      if x (Fin.last n) = z then Mm.act n (fun l => N.coeff (x l.castSucc) (x l.succ)) (φ (x 0))
      else 0 := by
  rw [typeABoxDifferential_def, UngradedAInfinityRightModule.twistedDifferential_eq_sum _
    (by simpa only [UngradedAInfinityRightModule.matrix_act] using hK)]
  simp only [LinearMap.sum_apply, Finset.sum_apply, UngradedAInfinityRightModule.matrix_act,
    UngradedAInfinityRightModule.matrixAct_apply]

/-- **The box tensor differential of a bounded module as a sum over paths.** If the operations
`m_{n+1}` of `M` vanish for `n ≥ K`, the `z`-component of `∂ φ` is the sum, over the paths
`x₀ → ⋯ → xₙ = z` of length `n < K`, of `m_{n+1}(φ x₀, δ x₀ x₁, …, δ xₙ₋₁ xₙ)`. -/
theorem typeABoxDifferential_apply_eq_sum_of_act_eq_zero (N : TypeDStructure d ι X)
    (Mm : UngradedAInfinityRightModule d M) {K : ℕ} (hK : ∀ n, K ≤ n → Mm.act n = 0)
    (φ : X → M) (z : X) :
    N.typeABoxDifferential Mm φ z = ∑ n ∈ range K, ∑ x : Fin (n + 1) → X,
      if x (Fin.last n) = z then Mm.act n (fun l => N.coeff (x l.castSucc) (x l.succ)) (φ (x 0))
      else 0 :=
  N.typeABoxDifferential_apply_eq_sum Mm (fun n hn => by
    rw [Mm.matrixAct_eq_zero_of_act_eq_zero X (hK n hn), zero_apply]) φ z

/-- **The box tensor differential with a bounded type `D` structure as a sum over paths.** If a
height `h` on the generators strictly increases along every nonzero coefficient of `N`, the
`z`-component of `∂ φ` is the sum, over the paths `x₀ → ⋯ → xₙ = z` of length `n` at most the
largest height, of `m_{n+1}(φ x₀, δ x₀ x₁, …, δ xₙ₋₁ xₙ)`. -/
theorem typeABoxDifferential_apply_eq_sum_of_lt (N : TypeDStructure d ι X)
    (Mm : UngradedAInfinityRightModule d M) (h : X → ℕ)
    (hh : ∀ x y, N.coeff x y ≠ 0 → h x < h y) (φ : X → M) (z : X) :
    N.typeABoxDifferential Mm φ z = ∑ n ∈ range (univ.sup h + 1), ∑ x : Fin (n + 1) → X,
      if x (Fin.last n) = z then Mm.act n (fun l => N.coeff (x l.castSucc) (x l.succ)) (φ (x 0))
      else 0 :=
  N.typeABoxDifferential_apply_eq_sum Mm
    (fun _ hn => Mm.matrixAct_eq_zero_of_lt X h hn fun _ => hh) φ z

/-- **A box tensor differential vanishing along every path.** If the operations of `M` vanish on
the coefficients `δ x₀ x₁, …, δ xₙ₋₁ xₙ` along every path `x₀ → ⋯ → xₙ` of generators of `N`, the
box tensor differential vanishes, whether or not `M` or `N` is bounded. -/
theorem typeABoxDifferential_eq_zero_of_forall_act_eq_zero (N : TypeDStructure d ι X)
    (Mm : UngradedAInfinityRightModule d M)
    (h : ∀ n (x : Fin (n + 1) → X), Mm.act n (fun l => N.coeff (x l.castSucc) (x l.succ)) = 0) :
    N.typeABoxDifferential Mm = 0 := by
  refine LinearMap.ext fun φ => funext fun z => ?_
  rw [N.typeABoxDifferential_apply_eq_sum Mm (K := 0) fun n _ => LinearMap.ext fun ψ => funext
    fun y => by simp [UngradedAInfinityRightModule.matrixAct_apply, h]]
  simp

/-- The box differential squares to zero when the algebra differential kills every
coefficient of `N`. This concerns the raw `finsum`, which is zero for infinite support. -/
theorem typeABoxDifferential_comp_self_eq_zero_of_map_coeff_eq_zero (N : TypeDStructure d ι X)
    (Mm : UngradedAInfinityRightModule d M) (h : N.coeff.map d = 0) :
    N.typeABoxDifferential Mm ∘ₗ N.typeABoxDifferential Mm = 0 := by
  rw [typeABoxDifferential_def]
  refine LinearMap.ext fun φ => ?_
  rw [LinearMap.comp_apply, LinearMap.zero_apply]
  exact (Mm.matrix X).twistedDifferential_twistedDifferential_of_d_eq_zero_of_mul_self_eq_zero
    h (N.coeff_mul_coeff_eq_zero_of_map_coeff_eq_zero h) φ

/-- **The box tensor differential squares to zero when the sum is finite along `δ` and `d δ`.** If
the operations `m_{n+1}` of the matrix module vanish for `n ≥ K` on every tuple of copies of the
coefficient matrix `δ` of `N` and of its derivative `d δ`, then `∂ ∘ ∂ = 0` on the row vectors
`X → M`, over a ring of characteristic two. Neither `M` nor `N` need be bounded. -/
theorem typeABoxDifferential_typeABoxDifferential_of_matrixAct_eq_zero [CharP R 2]
    (N : TypeDStructure d ι X) (Mm : UngradedAInfinityRightModule d M) {K : ℕ}
    (hK : ∀ n, K ≤ n → ∀ F : Fin n → Matrix X X A,
      (∀ l, F l = N.coeff ∨ F l = N.coeff.map d) → Mm.matrixAct X n F = 0)
    (φ : X → M) : N.typeABoxDifferential Mm (N.typeABoxDifferential Mm φ) = 0 :=
  -- In characteristic two `δ * δ = d δ`, so the relations of the twist only see `δ` and `d δ`.
  (Mm.matrix X).twistedDifferential_twistedDifferential N.map_coeff_add_coeff_mul_coeff
    (U := {N.coeff, N.coeff.map d}) (Or.inl rfl) (Or.inr N.map_coeff_eq_coeff_mul_coeff.symm)
    (K := K) (fun n hn F hF => by
      rw [UngradedAInfinityRightModule.matrix_act]
      exact hK n hn F hF) φ

/-- **The box tensor differential of a bounded module squares to zero.** If the operations
`m_{k+1}` of `M` vanish for `k ≥ K`, then `∂ ∘ ∂ = 0` on the row vectors `X → M`, over a ring of
characteristic two. -/
theorem typeABoxDifferential_typeABoxDifferential_of_act_eq_zero [CharP R 2]
    (N : TypeDStructure d ι X) (Mm : UngradedAInfinityRightModule d M) {K : ℕ}
    (hK : ∀ n, K ≤ n → Mm.act n = 0) (φ : X → M) :
    N.typeABoxDifferential Mm (N.typeABoxDifferential Mm φ) = 0 :=
  N.typeABoxDifferential_typeABoxDifferential_of_matrixAct_eq_zero Mm (K := K)
    (fun n hn F _ => by rw [Mm.matrixAct_eq_zero_of_act_eq_zero X (hK n hn), zero_apply]) φ

/-! ### Bounded type `D` structures -/

/-- Path sums of `f` along the coefficients of `N`, with maps `L` applied, evaluate `f` on `δⁿ`. -/
theorem ungradedMatrixAct_map_coeff_apply {M' : Type*} [AddCommGroup M'] [Module R M']
    (N : TypeDStructure d ι X) {n : ℕ}
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] M')) (L : Fin n → A →ₗ[R] A)
    (φ : X → M) (z : X) : ungradedMatrixAct X n f (fun l => N.coeff.map (L l)) φ z =
      ∑ x, PiTensorProduct.lift (f.compLinearMap L) (N.iteratedCoeff n x z) (φ x) := by
  rw [ungradedMatrixAct_apply, ← Finset.sum_filter]
  convert (N.sum_lift_iteratedCoeff n (fun x => (LinearMap.applyₗ (φ x)).compMultilinearMap
    (f.compLinearMap L)) z).symm using 2 with x <;> simp

/-- If the iterate `δⁿ` of `N` vanishes, so do the path sums of every multilinear map `f` on every
tuple of copies of the coefficient matrix of `N` and of its derivative. -/
theorem ungradedMatrixAct_eq_zero_of_iteratedCoeff_eq_zero {M' : Type*} [AddCommGroup M']
    [Module R M'] (N : TypeDStructure d ι X) {n : ℕ}
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] M'))
    (hn : ∀ x z, N.iteratedCoeff n x z = 0) {F : Fin n → Matrix X X A}
    (hF : ∀ l, F l = N.coeff ∨ F l = N.coeff.map d) : ungradedMatrixAct X n f F = 0 := by
  classical
  have hL : F = fun l => N.coeff.map ⇑(if F l = N.coeff then LinearMap.id else d) :=
    funext fun l => by split_ifs with h; exacts [h.trans (by simp), (hF l).resolve_left h]
  refine LinearMap.ext fun φ => funext fun z => ?_
  rw [hL, ungradedMatrixAct_map_coeff_apply]
  simp [hn]

/-- If the iterate `δⁿ` of `N` vanishes, so does the operation `m_{n+1}` of the matrix module on
every tuple of copies of the coefficient matrix of `N` and of its derivative. -/
theorem matrixAct_eq_zero_of_iteratedCoeff_eq_zero (N : TypeDStructure d ι X)
    (Mm : UngradedAInfinityRightModule d M) {n : ℕ} (hn : ∀ x z, N.iteratedCoeff n x z = 0)
    {F : Fin n → Matrix X X A} (hF : ∀ l, F l = N.coeff ∨ F l = N.coeff.map d) :
    Mm.matrixAct X n F = 0 := by
  rw [Mm.matrixAct_def, N.ungradedMatrixAct_eq_zero_of_iteratedCoeff_eq_zero _ hn hF]

/-- **Path sums along a bounded type `D` structure vanish from some arity on**: there is a `K`
such that the path sums along `δ` of every `f` in `n ≥ K` variables vanish. -/
theorem IsBounded.exists_ungradedMatrixAct_eq_zero {N : TypeDStructure d ι X} (hN : N.IsBounded) :
    ∃ K, ∀ {M M' : Type*} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M'] {n : ℕ}
      (f : MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] M')), K ≤ n →
      (ungradedMatrixAct X n f fun _ => N.coeff) = 0 :=
  (N.isBounded_iff.mp hN).imp fun _ hK _ _ _ _ _ _ _ f hn =>
    N.ungradedMatrixAct_eq_zero_of_iteratedCoeff_eq_zero f (hK _ hn) fun _ => Or.inl rfl

/-- **The operations of a bounded type `D` structure vanish along `δ` from some arity on**: for
some `K`, `m_{n+1}(·, δ, …, δ)` of the matrix module of every module vanishes for `n ≥ K`. -/
theorem IsBounded.exists_matrixAct_eq_zero {N : TypeDStructure d ι X} (hN : N.IsBounded) :
    ∃ K, ∀ {M : Type*} [AddCommGroup M] [Module R M] (Mm : UngradedAInfinityRightModule d M)
      (n : ℕ), K ≤ n → (Mm.matrixAct X n fun _ => N.coeff) = 0 :=
  hN.exists_ungradedMatrixAct_eq_zero.imp fun _ hK _ _ _ Mm _ h => by rw [Mm.matrixAct_def, hK _ h]

/-- **The box tensor differential in terms of the iterates of `N`.** When the operations
`m_{n+1}(·, δ, …, δ)` of the matrix module vanish for `n ≥ K`, the box tensor differential is
`∂ (m ⊗ x) = ∑_{n < K} (m_{n+1} ⊗ 1) (m ⊗ δⁿ (x))`. -/
theorem typeABoxDifferential_apply_eq_sum_lift_iteratedCoeff (N : TypeDStructure d ι X)
    (Mm : UngradedAInfinityRightModule d M) {K : ℕ}
    (hK : ∀ n, K ≤ n → (Mm.matrixAct X n fun _ => N.coeff) = 0) (φ : X → M) (z : X) :
    N.typeABoxDifferential Mm φ z =
      ∑ n ∈ range K, ∑ x, PiTensorProduct.lift (Mm.act n) (N.iteratedCoeff n x z) (φ x) := by
  rw [typeABoxDifferential_def, UngradedAInfinityRightModule.twistedDifferential_eq_sum _
    (by simpa only [UngradedAInfinityRightModule.matrix_act] using hK)]
  simp only [LinearMap.sum_apply, Finset.sum_apply, UngradedAInfinityRightModule.matrix_act]
  refine Finset.sum_congr rfl fun n _ => ?_
  simpa [UngradedAInfinityRightModule.matrixAct_def, MultilinearMap.compLinearMap_id] using
    N.ungradedMatrixAct_map_coeff_apply (Mm.act n) (fun _ => LinearMap.id) φ z

/-- **The box tensor differential of a bounded type `D` structure in terms of its iterates.** If
the iterates `δⁿ` of `N` vanish for `n ≥ K`, the box tensor differential is
`∂ (m ⊗ x) = ∑_{n < K} (m_{n+1} ⊗ 1) (m ⊗ δⁿ (x))`. -/
theorem typeABoxDifferential_apply_eq_sum_lift_iteratedCoeff_of_iteratedCoeff_eq_zero
    (N : TypeDStructure d ι X) (Mm : UngradedAInfinityRightModule d M) {K : ℕ}
    (hK : ∀ n, K ≤ n → ∀ x z, N.iteratedCoeff n x z = 0) (φ : X → M) (z : X) :
    N.typeABoxDifferential Mm φ z =
      ∑ n ∈ range K, ∑ x, PiTensorProduct.lift (Mm.act n) (N.iteratedCoeff n x z) (φ x) :=
  N.typeABoxDifferential_apply_eq_sum_lift_iteratedCoeff Mm (fun n hn =>
    N.matrixAct_eq_zero_of_iteratedCoeff_eq_zero Mm (hK n hn) fun _ => Or.inl rfl) φ z

/-- **The box tensor differential with a bounded type `D` structure squares to zero.** If the
iterates `δⁿ` of `N` vanish for all large `n`, then `∂ ∘ ∂ = 0` on the row vectors `X → M`, over a
ring of characteristic two, whatever the operations of `M`. -/
theorem typeABoxDifferential_typeABoxDifferential_of_isBounded [CharP R 2]
    (N : TypeDStructure d ι X) (Mm : UngradedAInfinityRightModule d M) (hN : N.IsBounded)
    (φ : X → M) : N.typeABoxDifferential Mm (N.typeABoxDifferential Mm φ) = 0 := by
  obtain ⟨K, hK⟩ := N.isBounded_iff.mp hN
  exact N.typeABoxDifferential_typeABoxDifferential_of_matrixAct_eq_zero Mm (K := K)
    (fun n hn _ hF => N.matrixAct_eq_zero_of_iteratedCoeff_eq_zero Mm (hK n hn) hF) φ

/-- **The box tensor differential with a bounded type `D` structure squares to zero.** If a
height `h` on the generators strictly increases along every nonzero coefficient of `N`, then
`∂ ∘ ∂ = 0` on the row vectors `X → M`, over a ring of characteristic two, whatever the operations
of `M`. -/
theorem typeABoxDifferential_typeABoxDifferential_of_lt [CharP R 2] (N : TypeDStructure d ι X)
    (Mm : UngradedAInfinityRightModule d M) (h : X → ℕ)
    (hh : ∀ x y, N.coeff x y ≠ 0 → h x < h y) (φ : X → M) :
    N.typeABoxDifferential Mm (N.typeABoxDifferential Mm φ) = 0 :=
  N.typeABoxDifferential_typeABoxDifferential_of_isBounded Mm (N.isBounded_of_lt h hh) φ

/-- **The box tensor product with a differential module.** For a differential right module,
viewed as an `A∞` module, the box tensor differential is `∂ φ = dM φ + φ ⬝ δ`, the differential
`TauCeti.TypeDStructure.boxDifferential`. -/
theorem typeABoxDifferential_toUngradedAInfinityRightModule [CharP R 2] [Module Aᵐᵒᵖ M]
    [SMulCommClass R Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M] {dM : M →ₗ[R] M}
    (hM : IsUngradedDGRightModule d dM) (N : TypeDStructure d ι X) :
    N.typeABoxDifferential hM.toUngradedAInfinityRightModule = N.boxDifferential dM := by
  refine LinearMap.ext fun φ => funext fun z => ?_
  rw [typeABoxDifferential_apply_eq_sum_of_act_eq_zero (K := 2) _ _
    fun _ => hM.toUngradedAInfinityRightModule_act_eq_zero_of_two_le]
  simp only [sum_range_succ, range_zero, sum_empty, zero_add, boxDifferential_apply,
    Pi.add_apply, IsUngradedDGRightModule.toUngradedAInfinityRightModule_act_zero,
    IsUngradedDGRightModule.toUngradedAInfinityRightModule_act_one]
  rw [← (Equiv.funUnique (Fin 1) X).symm.sum_comp, ← (piFinTwoEquiv fun _ => X).symm.sum_comp,
    Fintype.sum_prod_type]
  simp [continuationMap_apply (R := R) (M := M) N.coeff]

/-! ### Strictly unital modules -/

section StrictUnit

omit [DecidableEq X] in
variable (N : TypeDStructure d ι X) (Mm : UngradedAInfinityRightModule d M) in
/-- The **box tensor product** `M ⊠ N = M ⊗ N` over the idempotents of a type `A` module `M` with
a type `D` structure `N`, as the submodule of row vectors `φ : X → M`, standing for
`∑ x, φ x ⊗ x`, with `m₂(φ x, ι (idem x)) = φ x`. For a strictly unital module this is preserved
by the box tensor differential (`TauCeti.TypeDStructure.typeABoxDifferential_mem_typeABoxTensor`)
and by the maps induced by morphisms
(`TauCeti.TypeDStructure.typeABoxMap_mem_typeABoxTensor`); for a differential module it is
`TauCeti.TypeDStructure.boxTensor`
(`TauCeti.TypeDStructure.typeABoxTensor_toUngradedAInfinityRightModule`). -/
def typeABoxTensor : Submodule R (X → M) where
  carrier := {φ | ∀ x, Mm.act 1 (fun _ => ι (N.idem x)) (φ x) = φ x}
  add_mem' {φ ψ} hφ hψ x := by simp [hφ x, hψ x]
  zero_mem' := by simp
  smul_mem' r φ hφ x := by simp [hφ x]

omit [DecidableEq X] in
@[simp]
theorem mem_typeABoxTensor_iff {N : TypeDStructure d ι X} {Mm : UngradedAInfinityRightModule d M}
    {φ : X → M} : φ ∈ N.typeABoxTensor Mm ↔ ∀ x, Mm.act 1 (fun _ => ι (N.idem x)) (φ x) = φ x :=
  Iff.rfl

omit [DecidableEq X] in
/-- For a differential module, viewed as an `A∞` module, the box tensor product over the
idempotents is `TauCeti.TypeDStructure.boxTensor`. -/
theorem typeABoxTensor_toUngradedAInfinityRightModule [CharP R 2] [Module Aᵐᵒᵖ M]
    [SMulCommClass R Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M] {dM : M →ₗ[R] M}
    (hM : IsUngradedDGRightModule d dM) (N : TypeDStructure d ι X) :
    N.typeABoxTensor hM.toUngradedAInfinityRightModule = N.boxTensor M := by
  ext φ
  simp

variable {N : TypeDStructure d ι X} {Mm : UngradedAInfinityRightModule d M}

/-- `M ⊗ N` is the submodule of row vectors fixed by the operation `m₂(·, I)` of the matrix
module along the identity morphism `I`. -/
theorem mem_typeABoxTensor_iff_matrixAct {φ : X → M} :
    φ ∈ N.typeABoxTensor Mm ↔ Mm.matrixAct X 1 (fun _ => N.idMorphism) φ = φ := by
  simp only [mem_typeABoxTensor_iff, funext_iff, idMorphism_def,
    UngradedAInfinityRightModule.matrixAct_one_diagonal_apply]

/-- **The box tensor differential preserves `M ⊗ N`** when `M` is strictly unital and the
idempotents are cycles, over a ring of characteristic two. -/
theorem typeABoxDifferential_mem_typeABoxTensor [CharP R 2] (hMm : Mm.IsStrictlyUnital ι)
    (hι : ∀ s, d (ι s) = 0) {φ : X → M} (hφ : φ ∈ N.typeABoxTensor Mm) :
    N.typeABoxDifferential Mm φ ∈ N.typeABoxTensor Mm := fun z => by
  rw [typeABoxDifferential_def]
  exact hMm.act_one_matrix_twistedDifferential_apply X (hι _) (fun y => N.coeff_mul_idem y z)
    (hφ z)

variable (N) in
/-- The box tensor differential restricted to `M ⊗ N`, for a strictly unital module `M` whose
idempotents are cycles, over a ring of characteristic two. -/
noncomputable def typeABoxTensorDifferential [CharP R 2] (hMm : Mm.IsStrictlyUnital ι)
    (hι : ∀ s, d (ι s) = 0) : N.typeABoxTensor Mm →ₗ[R] N.typeABoxTensor Mm :=
  (N.typeABoxDifferential Mm).restrict fun _ hφ =>
    typeABoxDifferential_mem_typeABoxTensor hMm hι hφ

@[simp]
theorem coe_typeABoxTensorDifferential_apply [CharP R 2] (hMm : Mm.IsStrictlyUnital ι)
    (hι : ∀ s, d (ι s) = 0) (φ : N.typeABoxTensor Mm) :
    (N.typeABoxTensorDifferential hMm hι φ : X → M) = N.typeABoxDifferential Mm φ :=
  (rfl)

/-- The box tensor differential vanishes on `M ⊗ N` when it vanishes on all row vectors. -/
theorem typeABoxTensorDifferential_eq_zero_of_typeABoxDifferential_eq_zero [CharP R 2]
    (hMm : Mm.IsStrictlyUnital ι) (hι : ∀ s, d (ι s) = 0) (h : N.typeABoxDifferential Mm = 0) :
    N.typeABoxTensorDifferential hMm hι = 0 :=
  LinearMap.ext fun φ => Subtype.ext (by simp [h])

/-- The box tensor differential squares to zero on `M ⊗ N` when it vanishes on all row vectors. -/
theorem typeABoxTensorDifferential_comp_self_eq_zero_of_typeABoxDifferential_eq_zero [CharP R 2]
    (hMm : Mm.IsStrictlyUnital ι) (hι : ∀ s, d (ι s) = 0) (h : N.typeABoxDifferential Mm = 0) :
    N.typeABoxTensorDifferential hMm hι ∘ₗ N.typeABoxTensorDifferential hMm hι = 0 := by
  rw [typeABoxTensorDifferential_eq_zero_of_typeABoxDifferential_eq_zero hMm hι h,
    LinearMap.zero_comp]

/-- The box tensor differential of a bounded module squares to zero on `M ⊗ N`. -/
theorem typeABoxTensorDifferential_typeABoxTensorDifferential_of_act_eq_zero [CharP R 2]
    (hMm : Mm.IsStrictlyUnital ι) (hι : ∀ s, d (ι s) = 0) {K : ℕ}
    (hK : ∀ n, K ≤ n → Mm.act n = 0) (φ : N.typeABoxTensor Mm) :
    N.typeABoxTensorDifferential hMm hι (N.typeABoxTensorDifferential hMm hι φ) = 0 :=
  Subtype.ext (N.typeABoxDifferential_typeABoxDifferential_of_act_eq_zero Mm hK φ)

/-- The box tensor differential with a bounded type `D` structure squares to zero on `M ⊗ N`. -/
theorem typeABoxTensorDifferential_typeABoxTensorDifferential_of_isBounded [CharP R 2]
    (hMm : Mm.IsStrictlyUnital ι) (hι : ∀ s, d (ι s) = 0) (hN : N.IsBounded)
    (φ : N.typeABoxTensor Mm) :
    N.typeABoxTensorDifferential hMm hι (N.typeABoxTensorDifferential hMm hι φ) = 0 :=
  Subtype.ext (N.typeABoxDifferential_typeABoxDifferential_of_isBounded Mm hN φ)

end StrictUnit

end TypeDStructure

end TauCeti
