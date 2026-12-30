/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.TypeA.Basic
import TauCeti.Algebra.Homology.AInfinity.Module.Right.MatrixPath
import TauCeti.LinearAlgebra.Pi.Sum

/-!
# Functoriality of the box tensor product in morphisms of type `D` structures

This file constructs the maps induced on the type `A` box tensor products of
`TauCeti.LowDimTopology.Bordered.TypeA.Basic` by morphisms of type `D` structures, proves that they
preserve composition up to homotopy, and establishes homotopy invariance of `M ⊗ N` in the type `D`
structure for strictly unital modules. The chain map and homotopy identities below assume
characteristic two.

* **Functoriality in the type `D` structure.** A morphism `F` from `N` to `N'`, a matrix of
  coefficients, induces the map `T_F = id_M ⊠ F` from `M ⊠ N` to `M ⊠ N'`
  (`TauCeti.TypeDStructure.typeABoxMap`): the `y`-component of `T_F φ` is the sum, over the paths
  `x₀ → ⋯ → xᵢ` in `X` and `y₀ → ⋯ → yⱼ = y` in `X'`, of

  `m_{i+j+2}(φ x₀, δ x₀ x₁, …, δ xᵢ₋₁ xᵢ, F xᵢ y₀, δ' y₀ y₁, …, δ' yⱼ₋₁ yⱼ)`.

  It is the off-diagonal component of the box tensor differential of the block upper-triangular
  matrix `C = fromBlocks δ F 0 δ'` on `X ⊕ X'`, whose curvature is `fromBlocks 0 (∂F) 0 0`. Under
  either boundedness hypothesis (bounded module `M`, or bounded type `D` structures `N` and `N'`),
  `∂' ∘ T_F + T_F ∘ ∂ = T_{∂F}`, so homomorphisms (`∂F = 0`) induce chain maps and homotopic
  homomorphisms induce chain homotopic maps. For bounded type `D` structures `C` is nilpotent over
  the tensor algebra (`TauCeti.TypeDStructure.IsBounded.exists_fromBlocks_map_ι_pow_eq_zero`), so
  long path sums along `C`, with at most one matrix replaced, vanish. For a differential module
  `T_F` is the action `φ ↦ φ ⬝ F` of `TauCeti.LowDimTopology.Bordered.TypeD`.
* **Composites.** Assume the module is bounded or all three type `D` structures are bounded. For
  cycles `F : N → N'` and `G : N' → N''`, `T_G ∘ T_F + T_{F G} = ∂'' ∘ K + K ∘ ∂`, where
  `K = TauCeti.TypeDStructure.typeABoxCompHomotopy` sums `m_{i+j+k+3}(φ, δ…, F, δ'…, G, δ''…)` along
  paths stepping through `F` then `G`. Assigning unit idempotents leaves the coefficient matrices
  unchanged, hence also the row differentials, induced maps and homotopies. This lets us apply the
  chain map identity for `fromCols F 0` into `TauCeti.TypeDStructure.cone` of `G` without any
  support assumption.
* **Strictly unital modules and homotopy invariance.** In characteristic two, let `M` be strictly
  unital and the idempotents be cycles. Then `T_F` lands in `M ⊗ N'` if the idempotents of `N'`
  fix the columns of `F`, and `K` lands in `M ⊗ N''` if those of `N''` fix the columns of `G`.
  Under the bounds above, the identity morphism induces the identity on `M ⊗ N`. Combining this
  with the composite homotopy gives homotopy invariance of `M ⊗ N` in the type `D` structure.

## Main definitions

* `TauCeti.TypeDStructure.typeABoxMap`: the map of box tensor products induced by a morphism of
  type `D` structures.
* `TauCeti.TypeDStructure.typeABoxCompHomotopy`: the homotopy between the composite of two induced
  maps and the map induced by the composite morphism.

## Main results

* `TauCeti.TypeDStructure.typeABoxDifferential_typeABoxMap_of_act_eq_zero` and
  `TauCeti.TypeDStructure.typeABoxDifferential_typeABoxMap_of_isBounded`:
  `∂' ∘ T_F + T_F ∘ ∂ = T_{∂F}` when the module, respectively the type `D` structures, are bounded.
* `TauCeti.TypeDStructure.typeABoxMap_typeABoxMap_add_typeABoxMap_mul_of_act_eq_zero` and
  `TauCeti.TypeDStructure.typeABoxMap_typeABoxMap_add_typeABoxMap_mul_of_isBounded`: composites of
  cycles induce composites of chain maps up to homotopy.
* `TauCeti.TypeDStructure.typeABoxMap_mem_typeABoxTensor` and
  `TauCeti.TypeDStructure.typeABoxCompHomotopy_mem_typeABoxTensor`: for a strictly unital module
  with cycle idempotents, induced maps and composite homotopies land in the box product if
  the final matrix has columns fixed by the target idempotents.
* `TauCeti.TypeDStructure.typeABoxMap_idMorphism_of_act_eq_zero` and
  `TauCeti.TypeDStructure.typeABoxMap_idMorphism_of_isBounded`: the identity morphism induces the
  identity of `M ⊗ N`.
* `TauCeti.TypeDStructure.typeABoxMap_typeABoxMap_add_of_act_eq_zero` and
  `TauCeti.TypeDStructure.typeABoxMap_typeABoxMap_add_of_isBounded`: homotopy invariance of `M ⊗ N`
  in the type `D` structure.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bordered Heegaard Floer homology*, Mem. Amer.
  Math. Soc. **254** (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687),
  Chapter 2 (functoriality and homotopy invariance of the box tensor product).
-/

public section

open Finset MulOpposite

namespace TauCeti

namespace TypeDStructure

variable {R A M : Type*} [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M] [Module R M]
  {d : A →ₗ[R] A} {S : Type*} {ι : S → A} {X X' : Type*} [Fintype X] [DecidableEq X] [Fintype X']
  [DecidableEq X']

/-- The **map induced on box tensor products** by a morphism `F` from `N` to `N'`: on row vectors,
`φ ↦ ∑_{i, j} m_{i+j+2}(φ, δ, …, δ, F, δ', …, δ')`, with `i` copies of the coefficient matrix `δ`
of `N` and `j` copies of the coefficient matrix `δ'` of `N'`, evaluated along the paths of
generators.
It is the `X'`-component of the box tensor differential, restricted to row vectors supported on
`X`, of the block upper-triangular matrix `fromBlocks δ F 0 δ'` on `X ⊕ X'`; when `F` is a cycle,
`∂F = 0`, this is the coefficient matrix of the mapping cone of `F`. As for
`TauCeti.TypeDStructure.typeABoxDifferential`, the sum is finite when `M`, or `N` and `N'`, are
bounded; the construction is `0` by convention whenever the operations along
`fromBlocks δ F 0 δ'` do not vanish from some arity on. -/
noncomputable def typeABoxMap (N : TypeDStructure d ι X) (N' : TypeDStructure d ι X')
    (Mm : UngradedAInfinityRightModule d M) (F : Matrix X X' A) : (X → M) →ₗ[R] X' → M :=
  LinearMap.funLeft R M Sum.inr ∘ₗ
    (Mm.matrix (X ⊕ X')).twistedDifferential (Matrix.fromBlocks N.coeff F 0 N'.coeff) ∘ₗ
    (LinearEquiv.sumArrowLequivProdArrow X X' R M).symm.toLinearMap ∘ₗ
    LinearMap.inl R (X → M) (X' → M)

theorem typeABoxMap_apply (N : TypeDStructure d ι X) (N' : TypeDStructure d ι X')
    (Mm : UngradedAInfinityRightModule d M) (F : Matrix X X' A) (φ : X → M) (z : X') :
    typeABoxMap N N' Mm F φ z =
      (Mm.matrix (X ⊕ X')).twistedDifferential (Matrix.fromBlocks N.coeff F 0 N'.coeff)
        (Sum.elim φ 0) (Sum.inr z) := by
  simp [typeABoxMap, LinearMap.funLeft_apply]

/-- The induced map on rows is unchanged by assigning unit idempotents. -/
@[simp]
theorem typeABoxMap_withUnitIdem (N : TypeDStructure d ι X) (N' : TypeDStructure d ι X')
    (Mm : UngradedAInfinityRightModule d M) (F : Matrix X X' A) :
    typeABoxMap N.withUnitIdem N'.withUnitIdem Mm F = typeABoxMap N N' Mm F := by
  refine LinearMap.ext fun φ => funext fun z => ?_
  simp only [typeABoxMap_apply, withUnitIdem_coeff]

/-- **The zero morphism induces the zero map.** -/
@[simp]
theorem typeABoxMap_zero (N : TypeDStructure d ι X) (N' : TypeDStructure d ι X')
    (Mm : UngradedAInfinityRightModule d M) : typeABoxMap N N' Mm 0 = 0 := by
  refine LinearMap.ext fun φ => funext fun z => ?_
  rw [typeABoxMap_apply, UngradedAInfinityRightModule.twistedDifferential_def]
  set g : ℕ → (X ⊕ X' → M) →ₗ[R] X ⊕ X' → M :=
    fun n => (Mm.matrix (X ⊕ X')).act n fun _ => Matrix.fromBlocks N.coeff 0 0 N'.coeff
  -- Every operation along the block-diagonal matrix keeps `X` and `X'` apart.
  have hg (n : ℕ) : g n (Sum.elim φ 0) (Sum.inr z) = 0 := by
    have h := Mm.sum_matrixAct_update_fromBlocks_apply_inr (n := n) N.coeff N'.coeff 0 0 φ z
    simp only [Matrix.fromBlocks_zero, MultilinearMap.map_update_zero, LinearMap.zero_apply,
      Pi.zero_apply, sum_const_zero] at h
    simp [g, ← h]
  let ev : ((X ⊕ X' → M) →ₗ[R] X ⊕ X' → M) →+ M :=
    { toFun := fun T => T (Sum.elim φ 0) (Sum.inr z)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  -- The goal is the evaluation `ev` of the `finsum`; `ev` commutes with it when it is finite.
  have hev (T : (X ⊕ X' → M) →ₗ[R] X ⊕ X' → M) : T (Sum.elim φ 0) (Sum.inr z) = ev T := rfl
  rw [hev, LinearMap.zero_apply, Pi.zero_apply]
  by_cases hfin : (Function.support g).Finite
  · rw [map_finsum ev hfin]
    exact finsum_eq_zero_of_forall_eq_zero hg
  · rw [finsum_of_infinite_support hfin, map_zero]

/-- **The induced map as a sum over paths.** When the operations of the matrix module of
`X ⊕ X'` along `fromBlocks δ F 0 δ'` vanish from arity `K` on, the `z`-component of `T_F φ` is the
sum, over the paths `x₀ → ⋯ → xₙ = z` in `X ⊕ X'` of length `n < K` and the slots `l < n`, of
`m_{n+1}(φ x₀, …)` with the entry of `F` at step `l` and the entries of `δ` or `δ'` at the other
steps. Such a term vanishes unless the path stays in `X` up to step `l`, crosses to `X'` there and
stays in `X'` afterwards: the terms are the `m_{i+j+2}(φ x₀, δ…, F xᵢ y₀, δ'…)` with `i = l`. -/
theorem typeABoxMap_apply_eq_sum (N : TypeDStructure d ι X) (N' : TypeDStructure d ι X')
    (Mm : UngradedAInfinityRightModule d M) (F : Matrix X X' A) {K : ℕ}
    (hK : ∀ n, K ≤ n →
      (Mm.matrixAct (X ⊕ X') n fun _ => Matrix.fromBlocks N.coeff F 0 N'.coeff) = 0)
    (φ : X → M) (z : X') :
    typeABoxMap N N' Mm F φ z = ∑ n ∈ range K, ∑ l : Fin n, ∑ x : Fin (n + 1) → X ⊕ X',
      if x (Fin.last n) = Sum.inr z then
        Mm.act n (fun t => Function.update (fun _ => Matrix.fromBlocks N.coeff 0 0 N'.coeff) l
          (Matrix.fromBlocks 0 F 0 0) t (x t.castSucc) (x t.succ)) (Sum.elim φ 0 (x 0))
      else 0 := by
  rw [typeABoxMap_apply, UngradedAInfinityRightModule.twistedDifferential_eq_sum _
    (by simpa only [UngradedAInfinityRightModule.matrix_act] using hK)]
  simp only [LinearMap.sum_apply, Finset.sum_apply, UngradedAInfinityRightModule.matrix_act,
    ← Mm.sum_matrixAct_update_fromBlocks_apply_inr N.coeff N'.coeff 0 F,
    UngradedAInfinityRightModule.matrixAct_apply]

/-- **The induced map of a bounded module as a sum over paths.** If the operations `m_{n+1}` of
`M` vanish for `n ≥ K`, `T_F φ` is the sum of `TauCeti.TypeDStructure.typeABoxMap_apply_eq_sum`
over the paths of length `n < K`. -/
theorem typeABoxMap_apply_eq_sum_of_act_eq_zero (N : TypeDStructure d ι X)
    (N' : TypeDStructure d ι X') (Mm : UngradedAInfinityRightModule d M) (F : Matrix X X' A)
    {K : ℕ} (hK : ∀ n, K ≤ n → Mm.act n = 0) (φ : X → M) (z : X') :
    typeABoxMap N N' Mm F φ z = ∑ n ∈ range K, ∑ l : Fin n, ∑ x : Fin (n + 1) → X ⊕ X',
      if x (Fin.last n) = Sum.inr z then
        Mm.act n (fun t => Function.update (fun _ => Matrix.fromBlocks N.coeff 0 0 N'.coeff) l
          (Matrix.fromBlocks 0 F 0 0) t (x t.castSucc) (x t.succ)) (Sum.elim φ 0 (x 0))
      else 0 :=
  typeABoxMap_apply_eq_sum N N' Mm F (fun n hn => by
    rw [Mm.matrixAct_eq_zero_of_act_eq_zero _ (hK n hn), zero_apply]) φ z

/-- **The operations vanish along `fromBlocks δ F 0 δ'` from some arity on for bounded type `D`
structures**: for each module, `m_{n+1}(·, C, …, C)` vanishes for large `n`, where
`C = fromBlocks δ F 0 δ'`, uniformly in the matrix `F`. When `F` is a homomorphism, `C` is the
coefficient matrix of its mapping cone. -/
theorem IsBounded.exists_matrixAct_fromBlocks_eq_zero {N : TypeDStructure d ι X}
    {N' : TypeDStructure d ι X'} (hN : N.IsBounded) (hN' : N'.IsBounded)
    (Mm : UngradedAInfinityRightModule d M) :
    ∃ K, ∀ (F : Matrix X X' A) (n : ℕ), K ≤ n →
      (Mm.matrixAct (X ⊕ X') n fun _ => Matrix.fromBlocks N.coeff F 0 N'.coeff) = 0 := by
  obtain ⟨K, hK⟩ := hN.exists_fromBlocks_map_ι_pow_eq_zero hN'
  refine ⟨K, fun F n hn => ?_⟩
  rw [Mm.matrixAct_def]
  exact ungradedMatrixAct_eq_zero_of_map_ι_pow_eq_zero (pow_eq_zero_of_le hn (hK F)) _

section FromBlocks

variable {N : TypeDStructure d ι X} {N' : TypeDStructure d ι X'}
  {Mm : UngradedAInfinityRightModule d M} {G : Matrix X X' A} {K : ℕ}

/-- The operations of the matrix module of `X` along `δ` vanish from arity `K` on when those of the
matrix module of `X ⊕ X'` along `fromBlocks δ G 0 δ'` do: they are its components on `X`. -/
private theorem matrix_act_coeff_eq_zero
    (hK : ∀ n, K ≤ n →
      ((Mm.matrix (X ⊕ X')).act n fun _ => Matrix.fromBlocks N.coeff G 0 N'.coeff) = 0) :
    ∀ n, K ≤ n → ((Mm.matrix X).act n fun _ => N.coeff) = 0 := fun n hn => by
  have h := hK n hn
  simp only [UngradedAInfinityRightModule.matrix_act, UngradedAInfinityRightModule.matrixAct_def]
    at h ⊢
  exact (ungradedMatrixAct_eq_zero_and_eq_zero_of_fromBlocks_eq_zero _ h).1

/-- The operations of the matrix module of `X'` along `δ'` vanish from arity `K` on when those of
the matrix module of `X ⊕ X'` along `fromBlocks δ G 0 δ'` do: they are its components on `X'`, on
row vectors supported on `X'`. -/
private theorem matrix_act_coeff_eq_zero'
    (hK : ∀ n, K ≤ n →
      ((Mm.matrix (X ⊕ X')).act n fun _ => Matrix.fromBlocks N.coeff G 0 N'.coeff) = 0) :
    ∀ n, K ≤ n → ((Mm.matrix X').act n fun _ => N'.coeff) = 0 := fun n hn => by
  have h := hK n hn
  simp only [UngradedAInfinityRightModule.matrix_act, UngradedAInfinityRightModule.matrixAct_def]
    at h ⊢
  exact (ungradedMatrixAct_eq_zero_and_eq_zero_of_fromBlocks_eq_zero _ h).2

/-- The `X`-components of the box tensor differential of `fromBlocks δ G 0 δ'` are the box tensor
differential of `N` on the `X`-components, when the operations of the matrix module of `X ⊕ X'`
along `fromBlocks δ G 0 δ'` vanish from some arity on. -/
theorem twistedDifferential_fromBlocks_apply_inl
    (hK : ∀ n, K ≤ n →
      ((Mm.matrix (X ⊕ X')).act n fun _ => Matrix.fromBlocks N.coeff G 0 N'.coeff) = 0)
    (ψ : X ⊕ X' → M) (z : X) :
    (Mm.matrix (X ⊕ X')).twistedDifferential (Matrix.fromBlocks N.coeff G 0 N'.coeff) ψ
      (Sum.inl z) = N.typeABoxDifferential Mm (ψ ∘ Sum.inl) z := by
  rw [typeABoxDifferential_def, UngradedAInfinityRightModule.twistedDifferential_eq_sum _ hK,
    UngradedAInfinityRightModule.twistedDifferential_eq_sum _ (matrix_act_coeff_eq_zero hK)]
  simp only [LinearMap.sum_apply, Finset.sum_apply, UngradedAInfinityRightModule.matrix_act]
  refine sum_congr rfl fun n _ => ?_
  rw [Mm.matrixAct_apply_inl _ (fun _ _ _ => by simp)]
  simp only [Matrix.toBlocks_fromBlocks₁₁]

/-- The `X'`-components of the box tensor differential of `fromBlocks δ G 0 δ'` are the induced map
of `G` on the `X`-components plus the box tensor differential of `N'` on the `X'`-components, when
the operations of the matrix module of `X ⊕ X'` along `fromBlocks δ G 0 δ'` vanish from some arity
on. -/
theorem twistedDifferential_fromBlocks_apply_inr
    (hK : ∀ n, K ≤ n →
      ((Mm.matrix (X ⊕ X')).act n fun _ => Matrix.fromBlocks N.coeff G 0 N'.coeff) = 0)
    (a : X → M) (b : X' → M) (z : X') :
    (Mm.matrix (X ⊕ X')).twistedDifferential (Matrix.fromBlocks N.coeff G 0 N'.coeff)
      (Sum.elim a b) (Sum.inr z) =
      typeABoxMap N N' Mm G a z + N'.typeABoxDifferential Mm b z := by
  have hab : Sum.elim a b = Sum.elim a (0 : X' → M) + Sum.elim (0 : X → M) b := by
    funext w
    cases w <;> simp
  rw [hab, map_add, Pi.add_apply, ← typeABoxMap_apply, typeABoxDifferential_def,
    UngradedAInfinityRightModule.twistedDifferential_eq_sum _ hK,
    UngradedAInfinityRightModule.twistedDifferential_eq_sum _ (matrix_act_coeff_eq_zero' hK)]
  simp only [LinearMap.sum_apply, Finset.sum_apply, UngradedAInfinityRightModule.matrix_act]
  refine congrArg _ (sum_congr rfl fun n _ => ?_)
  rw [Mm.matrixAct_sumElim_zero_apply_inr _ (fun _ _ _ => by simp)]
  simp only [Matrix.toBlocks_fromBlocks₂₂]

end FromBlocks

section Core

variable {K : ℕ}

/-- The consequences shared by the two boundedness conditions: from arity `K` on, the operations of
the matrix module of `X ⊕ X'` vanish along every block upper-triangular matrix
`fromBlocks δ G 0 δ'`, also after replacing one of its copies by an arbitrary matrix. -/
private structure Bound (N : TypeDStructure d ι X) (N' : TypeDStructure d ι X')
    (Mm : UngradedAInfinityRightModule d M) (K : ℕ) : Prop where
  act_fromBlocks : ∀ (G : Matrix X X' A) (n : ℕ), K ≤ n →
    ((Mm.matrix (X ⊕ X')).act n fun _ => Matrix.fromBlocks N.coeff G 0 N'.coeff) = 0
  act_update : ∀ (G : Matrix X X' A) (E : Matrix (X ⊕ X') (X ⊕ X') A) (n : ℕ), K ≤ n →
    ∀ l : Fin n, (Mm.matrix (X ⊕ X')).act n
      (Function.update (fun _ => Matrix.fromBlocks N.coeff G 0 N'.coeff) l E) = 0

variable {N : TypeDStructure d ι X} {N' : TypeDStructure d ι X'}
  {Mm : UngradedAInfinityRightModule d M}

/-- The induced map of `G` as a sum of insertions of the off-diagonal block `fromBlocks 0 G 0 0`
into the block upper-triangular matrix `fromBlocks δ F 0 δ'`, for any `F`. -/
private theorem Bound.typeABoxMap_apply_eq_sum (hB : Bound N N' Mm K) (F G : Matrix X X' A)
    (φ : X → M) (z : X') :
    typeABoxMap N N' Mm G φ z = ∑ n ∈ range K, ∑ l : Fin n, Mm.matrixAct (X ⊕ X') n
      (Function.update (fun _ => Matrix.fromBlocks N.coeff F 0 N'.coeff) l
        (Matrix.fromBlocks 0 G 0 0)) (Sum.elim φ 0) (Sum.inr z) := by
  rw [typeABoxMap_apply, UngradedAInfinityRightModule.twistedDifferential_eq_sum _
    (hB.act_fromBlocks G)]
  simp only [LinearMap.sum_apply, Finset.sum_apply, UngradedAInfinityRightModule.matrix_act,
    Mm.sum_matrixAct_update_fromBlocks_apply_inr]

private theorem Bound.typeABoxMap_add (hB : Bound N N' Mm K) (F G : Matrix X X' A) :
    typeABoxMap N N' Mm (F + G) = typeABoxMap N N' Mm F + typeABoxMap N N' Mm G := by
  refine LinearMap.ext fun φ => funext fun z => ?_
  have hE : Matrix.fromBlocks (0 : Matrix X X A) (F + G) (0 : Matrix X' X A) (0 : Matrix X' X' A) =
      Matrix.fromBlocks 0 F 0 0 + Matrix.fromBlocks 0 G 0 0 := by
    simp [Matrix.fromBlocks_add]
  simp only [LinearMap.add_apply, Pi.add_apply, hB.typeABoxMap_apply_eq_sum 0, hE,
    MultilinearMap.map_update_add, LinearMap.add_apply, Pi.add_apply, sum_add_distrib]

/-- The core of `TauCeti.TypeDStructure.typeABoxDifferential_typeABoxMap_of_act_eq_zero` and
`TauCeti.TypeDStructure.typeABoxDifferential_typeABoxMap_of_isBounded`. -/
private theorem Bound.typeABoxDifferential_typeABoxMap [CharP R 2] (hB : Bound N N' Mm K)
    (F : Matrix X X' A) (φ : X → M) :
    N'.typeABoxDifferential Mm (typeABoxMap N N' Mm F φ) +
        typeABoxMap N N' Mm F (N.typeABoxDifferential Mm φ) =
      typeABoxMap N N' Mm (morphismDifferential N N' F) φ := by
  funext z
  set C := Matrix.fromBlocks N.coeff F 0 N'.coeff
  have hcurv := map_fromBlocks_add_fromBlocks_mul_fromBlocks N N' F
  -- The square of the box tensor differential of `C` inserts its curvature `fromBlocks 0 ∂F 0 0`.
  have hsq := (Mm.matrix (X ⊕ X')).twistedDifferential_twistedDifferential_eq_sum
    (β := C) (hB.act_fromBlocks F) (hB.act_update F _) (hB.act_update F _)
    (Sum.elim φ 0)
  rw [LinearMap.mapMatrix_apply, hcurv] at hsq
  -- On row vectors supported on `X`, the box tensor differential of `C` is `(∂ φ, T_F φ)`.
  have h₁ : (Mm.matrix (X ⊕ X')).twistedDifferential C (Sum.elim φ 0) =
      Sum.elim (N.typeABoxDifferential Mm φ) (typeABoxMap N N' Mm F φ) := by
    funext w
    rcases w with a | b
    · rw [twistedDifferential_fromBlocks_apply_inl (hB.act_fromBlocks F), Sum.elim_comp_inl,
        Sum.elim_inl]
    · rw [twistedDifferential_fromBlocks_apply_inr (hB.act_fromBlocks F), map_zero,
        Pi.zero_apply, add_zero, Sum.elim_inr]
  have h := congrFun hsq (Sum.inr z)
  rw [h₁, twistedDifferential_fromBlocks_apply_inr (hB.act_fromBlocks F)] at h
  simp only [Finset.sum_apply, UngradedAInfinityRightModule.matrix_act] at h
  rw [Pi.add_apply, add_comm, h, hB.typeABoxMap_apply_eq_sum F]

/-- The operations of a bounded module vanish from arity `K` on along all matrices. -/
private theorem bound_of_act_eq_zero (hK : ∀ n, K ≤ n → Mm.act n = 0) : Bound N N' Mm K where
  act_fromBlocks _ n hn := by
    rw [Mm.matrix_act, Mm.matrixAct_eq_zero_of_act_eq_zero _ (hK n hn), zero_apply]
  act_update _ _ n hn _ := by
    rw [Mm.matrix_act, Mm.matrixAct_eq_zero_of_act_eq_zero _ (hK n hn), zero_apply]

/-- For bounded type `D` structures `N` and `N'`, the matrices `fromBlocks δ G 0 δ'` are nilpotent
over the tensor algebra, uniformly in `G`, and long path sums along them vanish. -/
private theorem exists_bound_of_isBounded (Mm : UngradedAInfinityRightModule d M)
    (hN : N.IsBounded) (hN' : N'.IsBounded) : ∃ K, Bound N N' Mm K := by
  obtain ⟨K, hK⟩ := hN.exists_fromBlocks_map_ι_pow_eq_zero hN'
  obtain ⟨K', hK'⟩ := hN.exists_matrixAct_fromBlocks_eq_zero hN' Mm
  refine ⟨2 * K + K', fun G n hn => ?_, fun G E n hn l => ?_⟩
  · rw [Mm.matrix_act, hK' G n (by omega)]
  · rw [Mm.matrix_act, Mm.matrixAct_def]
    exact ungradedMatrixAct_update_eq_zero_of_map_ι_pow_eq_zero (hK G) (by omega) _ l E

end Core

/-- **The induced maps of a bounded module.** Over a ring of characteristic two, if the operations
`m_{k+1}` of `M` vanish for `k ≥ K`, the map `T_F` induced by any matrix `F` from `N` to `N'`
satisfies `∂' ∘ T_F + T_F ∘ ∂ = T_{∂F}`, where `∂` and `∂'` are the box tensor differentials and
`∂F` is the differential of morphisms. So a homomorphism of type `D` structures induces a chain map
(`typeABoxDifferential_typeABoxMap_of_morphismDifferential_eq_zero_of_act_eq_zero`), and
homotopic homomorphisms induce homotopic chain maps
(`TauCeti.TypeDStructure.typeABoxMap_add_typeABoxMap_of_act_eq_zero`). -/
theorem typeABoxDifferential_typeABoxMap_of_act_eq_zero [CharP R 2] (N : TypeDStructure d ι X)
    (N' : TypeDStructure d ι X') (Mm : UngradedAInfinityRightModule d M) {K : ℕ}
    (hK : ∀ n, K ≤ n → Mm.act n = 0) (F : Matrix X X' A) (φ : X → M) :
    N'.typeABoxDifferential Mm (typeABoxMap N N' Mm F φ) +
        typeABoxMap N N' Mm F (N.typeABoxDifferential Mm φ) =
      typeABoxMap N N' Mm (morphismDifferential N N' F) φ :=
  (bound_of_act_eq_zero hK).typeABoxDifferential_typeABoxMap F φ

/-- **Additivity of the induced maps of a bounded module.** -/
theorem typeABoxMap_add_of_act_eq_zero (N : TypeDStructure d ι X) (N' : TypeDStructure d ι X')
    (Mm : UngradedAInfinityRightModule d M) {K : ℕ} (hK : ∀ n, K ≤ n → Mm.act n = 0)
    (F G : Matrix X X' A) :
    typeABoxMap N N' Mm (F + G) = typeABoxMap N N' Mm F + typeABoxMap N N' Mm G :=
  (bound_of_act_eq_zero hK).typeABoxMap_add F G

/-- **A homomorphism of type `D` structures induces a chain map of box tensor products with a
bounded module.** If `∂F = 0`, then `∂' ∘ T_F = T_F ∘ ∂`. -/
theorem typeABoxDifferential_typeABoxMap_of_morphismDifferential_eq_zero_of_act_eq_zero [CharP R 2]
    (N : TypeDStructure d ι X) (N' : TypeDStructure d ι X') (Mm : UngradedAInfinityRightModule d M)
    {K : ℕ} (hK : ∀ n, K ≤ n → Mm.act n = 0) {F : Matrix X X' A}
    (hF : morphismDifferential N N' F = 0) (φ : X → M) :
    N'.typeABoxDifferential Mm (typeABoxMap N N' Mm F φ) =
      typeABoxMap N N' Mm F (N.typeABoxDifferential Mm φ) :=
  (add_eq_zero_iff_eq_of_charTwo R).mp <| by
    rw [typeABoxDifferential_typeABoxMap_of_act_eq_zero N N' Mm hK, hF, typeABoxMap_zero,
      LinearMap.zero_apply]

/-- **Homotopic homomorphisms induce homotopic chain maps of box tensor products with a bounded
module.** If `∂H = F + G`, then `T_F + T_G = ∂' ∘ T_H + T_H ∘ ∂`. -/
theorem typeABoxMap_add_typeABoxMap_of_act_eq_zero [CharP R 2] (N : TypeDStructure d ι X)
    (N' : TypeDStructure d ι X') (Mm : UngradedAInfinityRightModule d M) {K : ℕ}
    (hK : ∀ n, K ≤ n → Mm.act n = 0) {F G H : Matrix X X' A}
    (hH : morphismDifferential N N' H = F + G) (φ : X → M) :
    typeABoxMap N N' Mm F φ + typeABoxMap N N' Mm G φ =
      N'.typeABoxDifferential Mm (typeABoxMap N N' Mm H φ) +
        typeABoxMap N N' Mm H (N.typeABoxDifferential Mm φ) := by
  rw [typeABoxDifferential_typeABoxMap_of_act_eq_zero N N' Mm hK, hH,
    typeABoxMap_add_of_act_eq_zero N N' Mm hK, LinearMap.add_apply]

/-- **The induced maps of bounded type `D` structures.** Over a ring of characteristic two, if `N`
and `N'` are bounded, the map `T_F` induced by any matrix `F` from `N` to `N'` satisfies
`∂' ∘ T_F + T_F ∘ ∂ = T_{∂F}`, whatever the operations of `M`. -/
theorem typeABoxDifferential_typeABoxMap_of_isBounded [CharP R 2] {N : TypeDStructure d ι X}
    {N' : TypeDStructure d ι X'} (Mm : UngradedAInfinityRightModule d M) (hN : N.IsBounded)
    (hN' : N'.IsBounded) (F : Matrix X X' A) (φ : X → M) :
    N'.typeABoxDifferential Mm (typeABoxMap N N' Mm F φ) +
        typeABoxMap N N' Mm F (N.typeABoxDifferential Mm φ) =
      typeABoxMap N N' Mm (morphismDifferential N N' F) φ :=
  (exists_bound_of_isBounded Mm hN hN').choose_spec.typeABoxDifferential_typeABoxMap F φ

/-- **Additivity of the induced maps of bounded type `D` structures.** -/
theorem typeABoxMap_add_of_isBounded {N : TypeDStructure d ι X} {N' : TypeDStructure d ι X'}
    (Mm : UngradedAInfinityRightModule d M) (hN : N.IsBounded) (hN' : N'.IsBounded)
    (F G : Matrix X X' A) :
    typeABoxMap N N' Mm (F + G) = typeABoxMap N N' Mm F + typeABoxMap N N' Mm G :=
  (exists_bound_of_isBounded Mm hN hN').choose_spec.typeABoxMap_add F G

/-- **A homomorphism of bounded type `D` structures induces a chain map of box tensor products.**
If `∂F = 0`, then `∂' ∘ T_F = T_F ∘ ∂`, whatever the operations of `M`. -/
theorem typeABoxDifferential_typeABoxMap_of_morphismDifferential_eq_zero_of_isBounded [CharP R 2]
    {N : TypeDStructure d ι X} {N' : TypeDStructure d ι X'} (Mm : UngradedAInfinityRightModule d M)
    (hN : N.IsBounded) (hN' : N'.IsBounded) {F : Matrix X X' A}
    (hF : morphismDifferential N N' F = 0) (φ : X → M) :
    N'.typeABoxDifferential Mm (typeABoxMap N N' Mm F φ) =
      typeABoxMap N N' Mm F (N.typeABoxDifferential Mm φ) :=
  (add_eq_zero_iff_eq_of_charTwo R).mp <| by
    rw [typeABoxDifferential_typeABoxMap_of_isBounded Mm hN hN', hF, typeABoxMap_zero,
      LinearMap.zero_apply]

/-- **Homotopic homomorphisms of bounded type `D` structures induce homotopic chain maps of box
tensor products.** If `∂H = F + G`, then `T_F + T_G = ∂' ∘ T_H + T_H ∘ ∂`. -/
theorem typeABoxMap_add_typeABoxMap_of_isBounded [CharP R 2] {N : TypeDStructure d ι X}
    {N' : TypeDStructure d ι X'} (Mm : UngradedAInfinityRightModule d M) (hN : N.IsBounded)
    (hN' : N'.IsBounded) {F G H : Matrix X X' A} (hH : morphismDifferential N N' H = F + G)
    (φ : X → M) :
    typeABoxMap N N' Mm F φ + typeABoxMap N N' Mm G φ =
      N'.typeABoxDifferential Mm (typeABoxMap N N' Mm H φ) +
        typeABoxMap N N' Mm H (N.typeABoxDifferential Mm φ) := by
  rw [typeABoxDifferential_typeABoxMap_of_isBounded Mm hN hN', hH,
    typeABoxMap_add_of_isBounded Mm hN hN', LinearMap.add_apply]

/-- **The induced map of a differential module.** For a differential right module, viewed as an
`A∞` module, the map induced by `F` is `φ ↦ φ ⬝ F`, the action `TauCeti.continuationMap` of `F` on
the box tensor products of `TauCeti.TypeDStructure.boxDifferential`. -/
theorem typeABoxMap_toUngradedAInfinityRightModule [CharP R 2] [Module Aᵐᵒᵖ M]
    [SMulCommClass R Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M] {dM : M →ₗ[R] M}
    (hM : IsUngradedDGRightModule d dM) (N : TypeDStructure d ι X) (N' : TypeDStructure d ι X')
    (F : Matrix X X' A) :
    typeABoxMap N N' hM.toUngradedAInfinityRightModule F = continuationMap R M F := by
  refine LinearMap.ext fun φ => funext fun z => ?_
  have hB : Bound N N' hM.toUngradedAInfinityRightModule 2 :=
    bound_of_act_eq_zero fun _ => hM.toUngradedAInfinityRightModule_act_eq_zero_of_two_le
  rw [hB.typeABoxMap_apply_eq_sum 0]
  simp only [sum_range_succ, range_zero, sum_empty, zero_add, Finset.univ_eq_empty,
    Fin.sum_univ_one, Function.update_eq_const_of_subsingleton]
  rw [UngradedAInfinityRightModule.matrixAct_apply, ← (piFinTwoEquiv fun _ => X ⊕ X').symm.sum_comp,
    Fintype.sum_prod_type, Fintype.sum_sum_type]
  simp [continuationMap_apply (R := R) (M := M) F,
    IsUngradedDGRightModule.toUngradedAInfinityRightModule_act_one]

/-! ### Composites of induced maps -/

section Composition

variable {X'' : Type*} [Fintype X''] [DecidableEq X'']

/-- The **homotopy between a composite of induced maps and the map of the composite**. For
matrices `F` from `N` to `N'` and `G` from `N'` to `N''`, it sends a row vector `φ` on `X` to the
sum of `m_{i+j+k+3}(φ, δ, …, δ, F, δ', …, δ', G, δ'', …, δ'')` along the paths of generators that
step through an entry of `F` once and then through an entry of `G` once. It is the `X''`-component
of the box tensor differential of the block upper-triangular matrix on `X ⊕ (X' ⊕ X'')` with
diagonal blocks `δ`, `δ'`, `δ''` and off-diagonal blocks `F` and `G`, restricted to row vectors
supported on `X`; when `G` is a homomorphism, it is the `X''`-component of the map induced by `F`
into the mapping cone of `G`
(`TauCeti.TypeDStructure.typeABoxCompHomotopy_apply_eq_typeABoxMap`). As for
`TauCeti.TypeDStructure.typeABoxMap`, the sum is finite when `M`, or `N`, `N'` and `N''`, are
bounded, and the construction is `0` by convention otherwise. -/
noncomputable def typeABoxCompHomotopy (N : TypeDStructure d ι X) (N' : TypeDStructure d ι X')
    (N'' : TypeDStructure d ι X'') (Mm : UngradedAInfinityRightModule d M) (F : Matrix X X' A)
    (G : Matrix X' X'' A) : (X → M) →ₗ[R] X'' → M :=
  LinearMap.funLeft R M (Sum.inr ∘ Sum.inr) ∘ₗ
    (Mm.matrix (X ⊕ (X' ⊕ X''))).twistedDifferential
      (Matrix.fromBlocks N.coeff (Matrix.fromCols F 0) 0
        (Matrix.fromBlocks N'.coeff G 0 N''.coeff)) ∘ₗ
    (LinearEquiv.sumArrowLequivProdArrow X (X' ⊕ X'') R M).symm.toLinearMap ∘ₗ
    LinearMap.inl R (X → M) (X' ⊕ X'' → M)

theorem typeABoxCompHomotopy_apply (N : TypeDStructure d ι X) (N' : TypeDStructure d ι X')
    (N'' : TypeDStructure d ι X'') (Mm : UngradedAInfinityRightModule d M) (F : Matrix X X' A)
    (G : Matrix X' X'' A) (φ : X → M) (z : X'') :
    typeABoxCompHomotopy N N' N'' Mm F G φ z =
      (Mm.matrix (X ⊕ (X' ⊕ X''))).twistedDifferential
        (Matrix.fromBlocks N.coeff (Matrix.fromCols F 0) 0
          (Matrix.fromBlocks N'.coeff G 0 N''.coeff)) (Sum.elim φ 0) (Sum.inr (Sum.inr z)) := by
  simp [typeABoxCompHomotopy, LinearMap.funLeft_apply]

/-- The composite homotopy on rows is unchanged by assigning unit idempotents. -/
@[simp]
theorem typeABoxCompHomotopy_withUnitIdem (N : TypeDStructure d ι X) (N' : TypeDStructure d ι X')
    (N'' : TypeDStructure d ι X'') (Mm : UngradedAInfinityRightModule d M) (F : Matrix X X' A)
    (G : Matrix X' X'' A) :
    typeABoxCompHomotopy N.withUnitIdem N'.withUnitIdem N''.withUnitIdem Mm F G =
      typeABoxCompHomotopy N N' N'' Mm F G := by
  refine LinearMap.ext fun φ => funext fun z => ?_
  simp only [typeABoxCompHomotopy_apply, withUnitIdem_coeff]

/-- When `G` is a homomorphism, the homotopy `typeABoxCompHomotopy N N' N'' Mm F G` is the
`X''`-component of the map induced by the morphism `fromCols F 0` from `N` into the mapping cone of
`G`. -/
theorem typeABoxCompHomotopy_apply_eq_typeABoxMap (N : TypeDStructure d ι X)
    {N' : TypeDStructure d ι X'} {N'' : TypeDStructure d ι X''}
    (Mm : UngradedAInfinityRightModule d M) (F : Matrix X X' A) {G : Matrix X' X'' A}
    (hG : G ∈ morphisms N' N'') (hG' : morphismDifferential N' N'' G = 0) (φ : X → M) (z : X'') :
    typeABoxCompHomotopy N N' N'' Mm F G φ z =
      typeABoxMap N (cone N' N'' G hG hG') Mm (Matrix.fromCols F 0) φ (Sum.inr z) := by
  rw [typeABoxCompHomotopy_apply, typeABoxMap_apply, cone_coeff]

section Core

variable {N : TypeDStructure d ι X} {N' : TypeDStructure d ι X'} {N'' : TypeDStructure d ι X''}
  {Mm : UngradedAInfinityRightModule d M} {G : Matrix X' X'' A} {hG : G ∈ morphisms N' N''}
  {hG' : morphismDifferential N' N'' G = 0} {K : ℕ}

private theorem Bound.mono {K' : ℕ} (hB : Bound N N' Mm K) (hK : K ≤ K') : Bound N N' Mm K' where
  act_fromBlocks G n hn := hB.act_fromBlocks G n (hK.trans hn)
  act_update G E n hn := hB.act_update G E n (hK.trans hn)

/-- The `N'`-components of the map induced by `fromCols F H` into the mapping cone of `G` are the
map induced by `F`: a path ending in `X'` never visits `X''`. -/
private theorem typeABoxMap_cone_fromCols_apply_inl
    (hB : Bound N (cone N' N'' G hG hG') Mm K) (hB₁ : Bound N N' Mm K) (F : Matrix X X' A)
    (H : Matrix X X'' A) (φ : X → M) (y : X') :
    typeABoxMap N (cone N' N'' G hG hG') Mm (Matrix.fromCols F H) φ (Sum.inl y) =
      typeABoxMap N N' Mm F φ y := by
  rw [typeABoxMap_apply, typeABoxMap_apply,
    UngradedAInfinityRightModule.twistedDifferential_eq_sum _
      (hB.act_fromBlocks (Matrix.fromCols F H)),
    UngradedAInfinityRightModule.twistedDifferential_eq_sum _ (hB₁.act_fromBlocks F)]
  simp only [LinearMap.sum_apply, Finset.sum_apply, UngradedAInfinityRightModule.matrix_act,
    UngradedAInfinityRightModule.matrixAct_def, cone_coeff]
  exact sum_congr rfl fun n _ => ungradedMatrixAct_fromCols_apply_inr_inl _ _ _ _ F H G φ y

/-- The `N''`-components of the map induced by `fromCols 0 H` into the mapping cone of `G` are the
map induced by `H`: a path starting in `X` never visits `X'`. -/
private theorem typeABoxMap_cone_fromCols_zero_apply_inr
    (hB : Bound N (cone N' N'' G hG hG') Mm K) (hB₂ : Bound N N'' Mm K) (H : Matrix X X'' A)
    (φ : X → M) (z : X'') :
    typeABoxMap N (cone N' N'' G hG hG') Mm (Matrix.fromCols 0 H) φ (Sum.inr z) =
      typeABoxMap N N'' Mm H φ z := by
  rw [typeABoxMap_apply, typeABoxMap_apply,
    UngradedAInfinityRightModule.twistedDifferential_eq_sum _
      (hB.act_fromBlocks (Matrix.fromCols 0 H)),
    UngradedAInfinityRightModule.twistedDifferential_eq_sum _ (hB₂.act_fromBlocks H)]
  simp only [LinearMap.sum_apply, Finset.sum_apply, UngradedAInfinityRightModule.matrix_act,
    UngradedAInfinityRightModule.matrixAct_def, cone_coeff]
  exact sum_congr rfl fun n _ => ungradedMatrixAct_fromCols_zero_apply_inr_inr _ _ _ _ H G φ z

/-- The core of `TauCeti.TypeDStructure.typeABoxMap_typeABoxMap_add_typeABoxMap_mul_of_act_eq_zero`
and `TauCeti.TypeDStructure.typeABoxMap_typeABoxMap_add_typeABoxMap_mul_of_isBounded`: the
`X''`-components of the chain map identity for the map induced by `fromCols F 0` into the mapping
cone of `G`. -/
private theorem typeABoxMap_typeABoxMap_add_typeABoxMap_mul [CharP R 2]
    (hB : Bound N (cone N' N'' G hG hG') Mm K) (hB₁ : Bound N N' Mm K) (hB₂ : Bound N N'' Mm K)
    (hB₃ : Bound N' N'' Mm K)
    {F : Matrix X X' A} (hF : morphismDifferential N N' F = 0) (φ : X → M) :
    typeABoxMap N' N'' Mm G (typeABoxMap N N' Mm F φ) + typeABoxMap N N'' Mm (F * G) φ =
      N''.typeABoxDifferential Mm (typeABoxCompHomotopy N N' N'' Mm F G φ) +
        typeABoxCompHomotopy N N' N'' Mm F G (N.typeABoxDifferential Mm φ) := by
  funext z
  set T := typeABoxMap N (cone N' N'' G hG hG') Mm (Matrix.fromCols F 0)
  -- The chain map identity for `T`, whose source is a cycle up to the composite `F * G`.
  have key := congrFun (hB.typeABoxDifferential_typeABoxMap (Matrix.fromCols F 0) φ) (Sum.inr z)
  rw [morphismDifferential_cone_fromCols, hF, map_zero, add_zero,
    typeABoxMap_cone_fromCols_zero_apply_inr hB hB₂] at key
  -- On the mapping cone, the `N''`-components of the differential see the `N'`-components of `T φ`
  -- through `G`, and these are the map induced by `F`.
  have hT : T φ = Sum.elim (typeABoxMap N N' Mm F φ) (typeABoxCompHomotopy N N' N'' Mm F G φ) := by
    funext w
    rcases w with y | y
    · exact typeABoxMap_cone_fromCols_apply_inl hB hB₁ F 0 φ y
    · exact (typeABoxCompHomotopy_apply_eq_typeABoxMap N Mm F hG hG' φ y).symm
  rw [Pi.add_apply, hT, typeABoxDifferential_def, cone_coeff,
    twistedDifferential_fromBlocks_apply_inr (hB₃.act_fromBlocks G),
    ← typeABoxCompHomotopy_apply_eq_typeABoxMap N Mm F hG hG'] at key
  rw [Pi.add_apply, Pi.add_apply, ← key]
  calc _ = (typeABoxMap N' N'' Mm G (typeABoxMap N N' Mm F φ) z +
        typeABoxMap N' N'' Mm G (typeABoxMap N N' Mm F φ) z) +
        (N''.typeABoxDifferential Mm (typeABoxCompHomotopy N N' N'' Mm F G φ) z +
          typeABoxCompHomotopy N N' N'' Mm F G (N.typeABoxDifferential Mm φ) z) := by abel
    _ = _ := by rw [add_self_eq_zero_of_charTwo R, zero_add]

end Core

/-- **Composites of homomorphisms induce composites of chain maps up to homotopy, for a bounded
module.** Over a ring of characteristic two, let the operations `m_{k+1}` of `M` vanish for
`k ≥ K`, and let `F` from `N` to `N'` and `G` from `N'` to `N''` be cycles of the morphism
differential with no support restrictions. Then the map `T_{F G}` induced by the product
`F * G` and the composite `T_G ∘ T_F` of the induced maps are chain homotopic, with homotopy
`TauCeti.TypeDStructure.typeABoxCompHomotopy`:
`T_G ∘ T_F + T_{F G} = ∂'' ∘ K + K ∘ ∂`. -/
theorem typeABoxMap_typeABoxMap_add_typeABoxMap_mul_of_act_eq_zero [CharP R 2]
    (N : TypeDStructure d ι X) (N' : TypeDStructure d ι X') (N'' : TypeDStructure d ι X'')
    (Mm : UngradedAInfinityRightModule d M) {K : ℕ} (hK : ∀ n, K ≤ n → Mm.act n = 0)
    {F : Matrix X X' A} {G : Matrix X' X'' A} (hF : morphismDifferential N N' F = 0)
    (hG : morphismDifferential N' N'' G = 0) (φ : X → M) :
    typeABoxMap N' N'' Mm G (typeABoxMap N N' Mm F φ) + typeABoxMap N N'' Mm (F * G) φ =
      N''.typeABoxDifferential Mm (typeABoxCompHomotopy N N' N'' Mm F G φ) +
        typeABoxCompHomotopy N N' N'' Mm F G (N.typeABoxDifferential Mm φ) := by
  rw [← morphismDifferential_withUnitIdem] at hF hG
  simpa only [typeABoxDifferential_withUnitIdem, typeABoxMap_withUnitIdem,
    typeABoxCompHomotopy_withUnitIdem] using
    typeABoxMap_typeABoxMap_add_typeABoxMap_mul
      (hG := mem_morphisms_withUnitIdem N' N'' G) (hG' := hG)
      (bound_of_act_eq_zero hK) (bound_of_act_eq_zero hK) (bound_of_act_eq_zero hK)
      (bound_of_act_eq_zero hK) hF φ

/-- **Composites of homomorphisms of bounded type `D` structures induce composites of chain maps
up to homotopy.** Over a ring of characteristic two, let `N`, `N'` and `N''` be bounded, and let `F`
from `N` to `N'` and `G` from `N'` to `N''` be cycles of the morphism differential. Then, whatever
the operations of `M`, `T_G ∘ T_F + T_{F G} = ∂'' ∘ K + K ∘ ∂` with the homotopy
`K = TauCeti.TypeDStructure.typeABoxCompHomotopy`. -/
theorem typeABoxMap_typeABoxMap_add_typeABoxMap_mul_of_isBounded [CharP R 2]
    {N : TypeDStructure d ι X} {N' : TypeDStructure d ι X'} {N'' : TypeDStructure d ι X''}
    (Mm : UngradedAInfinityRightModule d M) (hN : N.IsBounded) (hN' : N'.IsBounded)
    (hN'' : N''.IsBounded) {F : Matrix X X' A} {G : Matrix X' X'' A}
    (hF : morphismDifferential N N' F = 0) (hG : morphismDifferential N' N'' G = 0) (φ : X → M) :
    typeABoxMap N' N'' Mm G (typeABoxMap N N' Mm F φ) + typeABoxMap N N'' Mm (F * G) φ =
      N''.typeABoxDifferential Mm (typeABoxCompHomotopy N N' N'' Mm F G φ) +
        typeABoxCompHomotopy N N' N'' Mm F G (N.typeABoxDifferential Mm φ) := by
  rw [← morphismDifferential_withUnitIdem] at hF hG
  have hC := isBounded_cone_withUnitIdem hN' hN'' hG
  rw [← isBounded_withUnitIdem_iff] at hN hN' hN''
  obtain ⟨K₀, hB⟩ := exists_bound_of_isBounded Mm hN hC
  obtain ⟨K₁, hB₁⟩ := exists_bound_of_isBounded Mm hN hN'
  obtain ⟨K₂, hB₂⟩ := exists_bound_of_isBounded Mm hN hN''
  obtain ⟨K₃, hB₃⟩ := exists_bound_of_isBounded Mm hN' hN''
  -- Bring the four bounds to a common arity.
  set K := K₀ + K₁ + K₂ + K₃
  simpa only [typeABoxDifferential_withUnitIdem, typeABoxMap_withUnitIdem,
    typeABoxCompHomotopy_withUnitIdem] using
    typeABoxMap_typeABoxMap_add_typeABoxMap_mul (hB.mono (K' := K) (by omega))
      (hB₁.mono (K' := K) (by omega)) (hB₂.mono (K' := K) (by omega))
      (hB₃.mono (K' := K) (by omega)) hF φ

end Composition

/-! ### Strictly unital modules -/

section StrictUnit

variable {X'' : Type*} [Fintype X''] [DecidableEq X'']
  {N : TypeDStructure d ι X} {N' : TypeDStructure d ι X'} {N'' : TypeDStructure d ι X''}
  {Mm : UngradedAInfinityRightModule d M}

section Support

variable [CharP R 2] {d' : A →ₗ[R] A} {Mm' : UngradedAInfinityRightModule d' M}

/-- The induced map lands in the box product if the target idempotents fix the columns of
`F` and the positive-length operations agree with those of a strictly unital module for which
the idempotents are cycles. -/
theorem typeABoxMap_mem_typeABoxTensor_of_act_succ_eq (hMm' : Mm'.IsStrictlyUnital ι)
    (hact : ∀ n, Mm.act (n + 1) = Mm'.act (n + 1)) (hι : ∀ s, d' (ι s) = 0)
    {F : Matrix X X' A} (hF : F * N'.idMorphism = F) (φ : X → M) :
    typeABoxMap N N' Mm F φ ∈ N'.typeABoxTensor Mm := mem_typeABoxTensor_iff.mpr fun z => by
  rw [typeABoxMap_apply]
  refine hMm'.act_one_matrix_twistedDifferential_apply_of_act_succ_eq (X ⊕ X') hact (hι _) ?_
    (fun _ => by simp)
  rintro (x | x)
  exacts [mul_idMorphism_eq_self_iff.mp hF x z, N'.coeff_mul_idem x z]

/-- For a strictly unital module with cycle idempotents, `T_F` lands in the box product whenever
the target idempotents fix the columns of `F`. -/
theorem typeABoxMap_mem_typeABoxTensor (hMm : Mm.IsStrictlyUnital ι)
    (hι : ∀ s, d (ι s) = 0) {F : Matrix X X' A} (hF : F * N'.idMorphism = F) (φ : X → M) :
    typeABoxMap N N' Mm F φ ∈ N'.typeABoxTensor Mm :=
  typeABoxMap_mem_typeABoxTensor_of_act_succ_eq hMm (fun _ => rfl) hι hF φ

/-- The composite homotopy lands in the box product if the final idempotents fix the columns
of `G` and the positive-length operations agree with those of a strictly unital module for
which the idempotents are cycles. -/
theorem typeABoxCompHomotopy_mem_typeABoxTensor_of_act_succ_eq (hMm' : Mm'.IsStrictlyUnital ι)
    (hact : ∀ n, Mm.act (n + 1) = Mm'.act (n + 1)) (hι : ∀ s, d' (ι s) = 0)
    (F : Matrix X X' A) {G : Matrix X' X'' A} (hG : G * N''.idMorphism = G) (φ : X → M) :
    typeABoxCompHomotopy N N' N'' Mm F G φ ∈ N''.typeABoxTensor Mm :=
  mem_typeABoxTensor_iff.mpr fun z => by
    rw [typeABoxCompHomotopy_apply]
    refine hMm'.act_one_matrix_twistedDifferential_apply_of_act_succ_eq (X ⊕ (X' ⊕ X'')) hact
      (hι _) ?_ (fun _ => by simp)
    rintro (_ | x | x)
    exacts [zero_mul _, mul_idMorphism_eq_self_iff.mp hG x z, N''.coeff_mul_idem x z]

/-- For a strictly unital module with cycle idempotents, the composite homotopy for `F` and `G`
lands in the box product whenever the final idempotents fix the columns of `G`. -/
theorem typeABoxCompHomotopy_mem_typeABoxTensor (hMm : Mm.IsStrictlyUnital ι)
    (hι : ∀ s, d (ι s) = 0) (F : Matrix X X' A) {G : Matrix X' X'' A}
    (hG : G * N''.idMorphism = G) (φ : X → M) :
    typeABoxCompHomotopy N N' N'' Mm F G φ ∈ N''.typeABoxTensor Mm :=
  typeABoxCompHomotopy_mem_typeABoxTensor_of_act_succ_eq hMm (fun _ => rfl) hι F hG φ

end Support

/-- The operations of arity at least three of the matrix module of `X ⊕ X` vanish when one input
is the off-diagonal block `fromBlocks 0 I 0 0`, for a strictly unital module: along every path its
entry is zero or an idempotent. -/
private theorem matrixAct_update_fromBlocks_zero_idMorphism (hMm : Mm.IsStrictlyUnital ι)
    {n : ℕ} (hn : 2 ≤ n) (l : Fin n) :
    Mm.matrixAct (X ⊕ X) n (Function.update (fun _ => Matrix.fromBlocks N.coeff 0 0 N.coeff) l
      (Matrix.fromBlocks 0 N.idMorphism 0 0)) = 0 := by
  rw [← UngradedAInfinityRightModule.matrix_act]
  refine hMm.matrix_act_eq_zero (X ⊕ X) hn (i := l) fun a b => ?_
  rw [Function.update_self]
  rcases a with a | a <;> rcases b with b | b <;> simp only [Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Matrix.zero_apply, TypeDStructure.idMorphism_apply, true_or]
  split_ifs
  exacts [Or.inr ⟨_, rfl⟩, Or.inl rfl]

/-- The operations of arity at least three of the matrix module of `X ⊕ X` along
`fromBlocks δ I 0 δ` vanish when those of the matrix module of `X` along `δ` do, for a strictly
unital module: the paths that stay on one side are paths along `δ`, and the others step through
the identity morphism. -/
private theorem matrixAct_fromBlocks_idMorphism_eq_zero (hMm : Mm.IsStrictlyUnital ι) {n : ℕ}
    (hn : 2 ≤ n) (hδ : (Mm.matrixAct X n fun _ => N.coeff) = 0) :
    (Mm.matrixAct (X ⊕ X) n fun _ => Matrix.fromBlocks N.coeff N.idMorphism 0 N.coeff) = 0 := by
  refine LinearMap.ext fun ψ => funext fun w => ?_
  obtain ⟨a, b, rfl⟩ : ∃ a b, ψ = Sum.elim a b :=
    ⟨ψ ∘ Sum.inl, ψ ∘ Sum.inr, (Sum.elim_comp_inl_inr ψ).symm⟩
  rcases w with z | z
  · rw [Mm.matrixAct_apply_inl _ (fun _ _ _ => by simp)]
    simp only [Matrix.toBlocks_fromBlocks₁₁, hδ, LinearMap.zero_apply, Pi.zero_apply]
  · have hab : Sum.elim a b = Sum.elim a (0 : X → M) + Sum.elim (0 : X → M) b := by
      funext w
      cases w <;> simp
    rw [hab, map_add, Pi.add_apply, Mm.matrixAct_sumElim_zero_apply_inr _ (fun _ _ _ => by simp),
      ← Mm.sum_matrixAct_update_fromBlocks_apply_inr N.coeff N.coeff 0 N.idMorphism]
    simp only [Matrix.toBlocks_fromBlocks₂₂, hδ, matrixAct_update_fromBlocks_zero_idMorphism hMm hn,
      LinearMap.zero_apply, Pi.zero_apply, Finset.sum_const_zero, add_zero]

/-- **The identity morphism induces the action of the idempotents**, for a strictly unital module
whose matrix module operations along `δ` vanish from some arity on: `T_{id} φ` has `z`-component
`m₂(φ z, ι (idem z))`. Every path of length at least two steps through an idempotent or a zero
entry of the identity morphism, and the paths of length one are the single steps `z → z`. -/
theorem typeABoxMap_idMorphism_apply (hMm : Mm.IsStrictlyUnital ι) {K : ℕ}
    (hK : ∀ n, K ≤ n → (Mm.matrixAct X n fun _ => N.coeff) = 0) (φ : X → M) (z : X) :
    typeABoxMap N N Mm N.idMorphism φ z = Mm.act 1 (fun _ => ι (N.idem z)) (φ z) := by
  have hupd : Function.update (fun _ : Fin 1 => Matrix.fromBlocks N.coeff 0 0 N.coeff) 0
      (Matrix.fromBlocks 0 N.idMorphism 0 0) = fun _ => Matrix.fromBlocks 0 N.idMorphism 0 0 :=
    funext fun l => by rw [Fin.fin_one_eq_zero l, Function.update_self]
  rw [typeABoxMap_apply, UngradedAInfinityRightModule.twistedDifferential_eq_sum (K := K + 2) _
    fun n hn => by
      rw [UngradedAInfinityRightModule.matrix_act]
      exact matrixAct_fromBlocks_idMorphism_eq_zero hMm (by omega) (hK n (by omega))]
  simp only [LinearMap.sum_apply, Finset.sum_apply, UngradedAInfinityRightModule.matrix_act,
    ← Mm.sum_matrixAct_update_fromBlocks_apply_inr N.coeff N.coeff 0 N.idMorphism]
  rw [← Finset.sum_range_add_sum_Ico _ (show 2 ≤ K + 2 by omega),
    Finset.sum_eq_zero (s := Finset.Ico 2 (K + 2)) fun n hn => Finset.sum_eq_zero fun l _ => by
      rw [matrixAct_update_fromBlocks_zero_idMorphism hMm (Finset.mem_Ico.mp hn).1,
        LinearMap.zero_apply, Pi.zero_apply], add_zero]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Finset.univ_eq_empty,
    zero_add, Fin.sum_univ_one, hupd, UngradedAInfinityRightModule.matrixAct_one_apply,
    Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₂, Pi.zero_apply, map_zero, Finset.sum_const_zero, add_zero]
  rw [← UngradedAInfinityRightModule.matrixAct_one_apply, idMorphism_def,
    UngradedAInfinityRightModule.matrixAct_one_diagonal_apply]

/-- **The identity morphism induces the action of the idempotents**, for a strictly unital
bounded module: `T_{id} φ` has `z`-component `m₂(φ z, ι (idem z))`. -/
theorem typeABoxMap_idMorphism_apply_of_act_eq_zero (hMm : Mm.IsStrictlyUnital ι) {K : ℕ}
    (hK : ∀ n, K ≤ n → Mm.act n = 0) (φ : X → M) (z : X) :
    typeABoxMap N N Mm N.idMorphism φ z = Mm.act 1 (fun _ => ι (N.idem z)) (φ z) :=
  typeABoxMap_idMorphism_apply hMm (fun n hn => by
    rw [Mm.matrixAct_eq_zero_of_act_eq_zero _ (hK n hn), zero_apply]) φ z

/-- **The identity morphism of a bounded type `D` structure induces the action of the
idempotents**, for a strictly unital module: `T_{id} φ` has `z`-component
`m₂(φ z, ι (idem z))`. -/
theorem typeABoxMap_idMorphism_apply_of_isBounded (hMm : Mm.IsStrictlyUnital ι)
    (hN : N.IsBounded) (φ : X → M) (z : X) :
    typeABoxMap N N Mm N.idMorphism φ z = Mm.act 1 (fun _ => ι (N.idem z)) (φ z) := by
  obtain ⟨K, hK⟩ := hN.exists_matrixAct_eq_zero
  exact typeABoxMap_idMorphism_apply hMm (K := K) (hK Mm) φ z

/-- **The identity morphism induces the identity of `M ⊗ N`**, for a strictly unital module whose
matrix module operations along `δ` vanish from some arity on. -/
theorem typeABoxMap_idMorphism (hMm : Mm.IsStrictlyUnital ι) {K : ℕ}
    (hK : ∀ n, K ≤ n → (Mm.matrixAct X n fun _ => N.coeff) = 0) {φ : X → M}
    (hφ : φ ∈ N.typeABoxTensor Mm) : typeABoxMap N N Mm N.idMorphism φ = φ :=
  funext fun z =>
    (typeABoxMap_idMorphism_apply hMm hK φ z).trans (mem_typeABoxTensor_iff.mp hφ z)

/-- **The identity morphism induces the identity of `M ⊗ N`**, for a strictly unital bounded
module. -/
theorem typeABoxMap_idMorphism_of_act_eq_zero (hMm : Mm.IsStrictlyUnital ι) {K : ℕ}
    (hK : ∀ n, K ≤ n → Mm.act n = 0) {φ : X → M} (hφ : φ ∈ N.typeABoxTensor Mm) :
    typeABoxMap N N Mm N.idMorphism φ = φ :=
  funext fun z => (typeABoxMap_idMorphism_apply_of_act_eq_zero hMm hK φ z).trans
    (mem_typeABoxTensor_iff.mp hφ z)

/-- **The identity morphism of a bounded type `D` structure induces the identity of `M ⊗ N`**, for
a strictly unital module. -/
theorem typeABoxMap_idMorphism_of_isBounded (hMm : Mm.IsStrictlyUnital ι) (hN : N.IsBounded)
    {φ : X → M} (hφ : φ ∈ N.typeABoxTensor Mm) : typeABoxMap N N Mm N.idMorphism φ = φ :=
  funext fun z => (typeABoxMap_idMorphism_apply_of_isBounded hMm hN φ z).trans
    (mem_typeABoxTensor_iff.mp hφ z)

/-- **Homotopy invariance of the box tensor product with a bounded module.** Over a ring of
characteristic two, let `M` be strictly unital with operations `m_{k+1}` vanishing for `k ≥ K`.
Let `F` from `N` to `N'` and `G` from `N'` to `N` be cycles of the morphism differential whose
composite `F * G` is homotopic to the identity, `∂H = F * G + id`. Then on `M ⊗ N`,
`T_G ∘ T_F + id = ∂ L + L ∂` with `L = K + T_H`, where `K` is
`TauCeti.TypeDStructure.typeABoxCompHomotopy`. When the idempotents are cycles and fix the
columns of `G` and `H`, `L` takes values in `M ⊗ N`
(`TauCeti.TypeDStructure.typeABoxCompHomotopy_mem_typeABoxTensor` and
`TauCeti.TypeDStructure.typeABoxMap_mem_typeABoxTensor`), so with the symmetric statement for
`G * F` a homotopy equivalence of type `D` structures induces a homotopy equivalence of box tensor
products over the idempotents. -/
theorem typeABoxMap_typeABoxMap_add_of_act_eq_zero [CharP R 2] (hMm : Mm.IsStrictlyUnital ι)
    {K : ℕ} (hK : ∀ n, K ≤ n → Mm.act n = 0) {F : Matrix X X' A} {G : Matrix X' X A}
    {H : Matrix X X A} (hF : morphismDifferential N N' F = 0)
    (hG : morphismDifferential N' N G = 0)
    (hH : morphismDifferential N N H = F * G + N.idMorphism) {φ : X → M}
    (hφ : φ ∈ N.typeABoxTensor Mm) :
    typeABoxMap N' N Mm G (typeABoxMap N N' Mm F φ) + φ =
      N.typeABoxDifferential Mm (typeABoxCompHomotopy N N' N Mm F G φ + typeABoxMap N N Mm H φ) +
        (typeABoxCompHomotopy N N' N Mm F G (N.typeABoxDifferential Mm φ) +
          typeABoxMap N N Mm H (N.typeABoxDifferential Mm φ)) := by
  have h₂ := typeABoxMap_add_typeABoxMap_of_act_eq_zero N N Mm hK hH φ
  rw [typeABoxMap_idMorphism_of_act_eq_zero hMm hK hφ] at h₂
  -- Add `T_G ∘ T_F + T_{F G} = ∂ K + K ∂` and `T_{F G} + id = ∂ T_H + T_H ∂`.
  exact add_eq_map_add_add_of_charTwo R _
    (typeABoxMap_typeABoxMap_add_typeABoxMap_mul_of_act_eq_zero N N' N Mm hK hF hG φ) h₂

/-- **Homotopy invariance of the box tensor product of bounded type `D` structures.** Over a ring
of characteristic two, let `M` be strictly unital and `N` and `N'` bounded. Let `F` from `N` to `N'`
and `G` from `N'` to `N` be cycles of the morphism differential with `∂H = F * G + id`. Then on
`M ⊗ N`, `T_G ∘ T_F + id = ∂ L + L ∂` with `L = K + T_H`, where `K` is
`TauCeti.TypeDStructure.typeABoxCompHomotopy`; see
`TauCeti.TypeDStructure.typeABoxMap_typeABoxMap_add_of_act_eq_zero`. -/
theorem typeABoxMap_typeABoxMap_add_of_isBounded [CharP R 2] (hMm : Mm.IsStrictlyUnital ι)
    (hN : N.IsBounded) (hN' : N'.IsBounded) {F : Matrix X X' A} {G : Matrix X' X A}
    {H : Matrix X X A} (hF : morphismDifferential N N' F = 0)
    (hG : morphismDifferential N' N G = 0)
    (hH : morphismDifferential N N H = F * G + N.idMorphism) {φ : X → M}
    (hφ : φ ∈ N.typeABoxTensor Mm) :
    typeABoxMap N' N Mm G (typeABoxMap N N' Mm F φ) + φ =
      N.typeABoxDifferential Mm (typeABoxCompHomotopy N N' N Mm F G φ + typeABoxMap N N Mm H φ) +
        (typeABoxCompHomotopy N N' N Mm F G (N.typeABoxDifferential Mm φ) +
          typeABoxMap N N Mm H (N.typeABoxDifferential Mm φ)) := by
  have h₂ := typeABoxMap_add_typeABoxMap_of_isBounded Mm hN hN hH φ
  rw [typeABoxMap_idMorphism_of_isBounded hMm hN hφ] at h₂
  -- Add `T_G ∘ T_F + T_{F G} = ∂ K + K ∂` and `T_{F G} + id = ∂ T_H + T_H ∂`.
  exact add_eq_map_add_add_of_charTwo R _
    (typeABoxMap_typeABoxMap_add_typeABoxMap_mul_of_isBounded Mm hN hN' hN hF hG φ) h₂

end StrictUnit

end TypeDStructure

end TauCeti
