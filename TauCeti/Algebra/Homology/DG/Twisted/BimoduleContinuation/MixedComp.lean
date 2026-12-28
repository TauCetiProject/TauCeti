/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.BimoduleContinuation.Comp

import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.BigOperators.Finset.Transpose

/-!
# Composing continuation cocycles with continuation cocycles through a bimodule

Let `N` be a DG `(𝒜, ℬ)`-bimodule. A continuation cocycle `ν` through `N` from a twisting cocycle
over `𝒜` to one over `ℬ` (`TauCeti.BimoduleContinuationCocycle`) composes on the left with
continuation cocycles `μ` between twisting cocycles over `𝒜` (`TauCeti.ContinuationCocycle`), and
on the right with those between twisting cocycles over `ℬ`, through the two actions on `N`: the
composites have the entries

`Σ_z μ x z • ν z y`   and   `Σ_z ν x z • μ z y`.

No tensor product of bimodules is involved, in contrast with
`TauCeti.BimoduleContinuationCocycle.comp`, and the composites are again cocycles through `N`. For
a DG right module `ℳ` over `𝒜`, their continuation maps are the composites of the continuation maps
of the factors, with coefficients in `ℳ` for a factor over `𝒜` and in `ℳ ⊗_𝒜 N` for a factor over
`ℬ`.

## Main definitions

* `TauCeti.ContinuationCocycle.compBimodule`: the composite `Σ_z μ x z • ν z y`.
* `TauCeti.BimoduleContinuationCocycle.compContinuation`: the composite `Σ_z ν x z • μ z y`.

## Main results

* `TauCeti.ContinuationCocycle.continuationHom_compBimodule`,
  `TauCeti.BimoduleContinuationCocycle.continuationHom_compContinuation`: the continuation map of a
  composite is the composite of the continuation maps.
* `TauCeti.ContinuationCocycle.refl_compBimodule`, `TauCeti.ContinuationCocycle.comp_compBimodule`,
  `TauCeti.BimoduleContinuationCocycle.compContinuation_refl`,
  `TauCeti.BimoduleContinuationCocycle.compContinuation_comp`,
  `TauCeti.ContinuationCocycle.compBimodule_compContinuation`: the composites are unital and
  associative, so continuation cocycles act on both sides of those through `N`.
* `TauCeti.ContinuationCocycle.map_compBimodule`,
  `TauCeti.BimoduleContinuationCocycle.map_compContinuation`: the composites are natural in `N`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 3 and 6.
-/

public section

open CategoryTheory MulOpposite

namespace TauCeti

open BalancedTensorProduct DGRightModuleCat

universe uR uA uB uM uN uP

variable {R : Type uR} {A : Type uA} {B : Type uB}
  [CommRing R] [Ring A] [Ring B] [Algebra R A] [Algebra R B]
  {𝒜 : ℤ → Submodule R A} {ℬ : ℤ → Submodule R B} [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
  {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {hA : IsDGAlgebra 𝒜 dA} {hB : IsDGAlgebra ℬ dB}
  {P Q S : Type uP} {ind : P → ℤ} {indQ : Q → ℤ} {indS : S → ℤ}
  [Fintype P] [Fintype Q] [Fintype S] {N : DGBimoduleCat.{uR, uA, uB, uN} hA hB}

/-! ### Composing on the left -/

namespace ContinuationCocycle

variable {mP : TwistingCocycle 𝒜 dA P ind} {mQ : TwistingCocycle 𝒜 dA Q indQ}
  {mS : TwistingCocycle ℬ dB S indS}

/-- The continuation equation of the matrix `Σ_z μ x z • ν z y`. The two sums in which `mQ` acts,
on the right of `μ` and on the left of `ν`, cancel. -/
private theorem continuation_compBimodule (μ : ContinuationCocycle mP mQ)
    (ν : BimoduleContinuationCocycle mQ mS N) (x : P) (y : S) :
    N.differential (∑ z, μ.ν x z • ν.ν z y) =
      ∑ w, mP.m x w • ∑ z, μ.ν w z • ν.ν z y +
        ∑ w, (ind x - indS w - 1).negOnePow • (op (mS.m w y) • ∑ z, μ.ν x z • ν.ν z w) := by
  have hd (z : Q) : N.differential (μ.ν x z • ν.ν z y) =
      (∑ w, mP.m x w • μ.ν w z • ν.ν z y +
          ∑ w, (ind x - indQ w - 1).negOnePow • ((μ.ν x w * mQ.m w z) • ν.ν z y)) +
        (∑ w, (indQ z - ind x).negOnePow • ((μ.ν x z * mQ.m z w) • ν.ν w y) +
          ∑ w, (ind x - indS w - 1).negOnePow • (op (mS.m w y) • μ.ν x z • ν.ν z w)) := by
    rw [N.isDGBimodule.leibniz (μ.mem_graded x z), μ.continuation, ν.continuation,
      add_smul, Finset.sum_smul, Finset.sum_smul, smul_add, smul_add, Finset.smul_sum,
      Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
    congr 1
    · congr 1
      · exact Finset.sum_congr rfl fun w _ ↦ mul_smul _ _ _
      · exact Finset.sum_congr rfl fun w _ ↦ smul_assoc _ _ _
    · congr 1
      · exact Finset.sum_congr rfl fun w _ ↦ by rw [mul_smul]
      · refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [smul_comm (μ.ν x z), smul_smul,
          (Int.negOnePow_mul_negOnePow_eq_iff _ _ (ind x - indS w - 1)).2
            ⟨indQ z - ind x, by ring⟩, smul_comm (μ.ν x z)]
  rw [map_sum, Finset.sum_congr rfl fun z _ ↦ hd z]
  simp only [Finset.sum_add_distrib, Finset.smul_sum]
  rw [Finset.sum_comm (f := fun z w ↦ mP.m x w • _),
    Finset.sum_comm (f := fun z w ↦ (ind x - indS w - 1).negOnePow • _)]
  -- The two sums in which `mQ` acts cancel, since `(-1) ^ (ind x - indQ w - 1)` and
  -- `(-1) ^ (indQ w - ind x)` are opposite.
  linear_combination (norm := abel)
    Finset.sum_sum_add_sum_sum_eq_zero Finset.univ Finset.univ
      (fun w z ↦ (ind x - indQ w - 1).negOnePow • ((μ.ν x w * mQ.m w z) • ν.ν z y))
      (fun w z ↦ (indQ w - ind x).negOnePow • ((μ.ν x w * mQ.m w z) • ν.ν z y))
      fun w _ _ _ ↦ by
        rw [(Int.negOnePow_eq_neg_iff _ (indQ w - ind x)).2 ⟨ind x - indQ w - 1, by ring⟩,
          Units.neg_smul, neg_add_cancel]

/-- **A continuation cocycle followed by a continuation cocycle through `N`**: for `μ` from `mP` to
`mQ`, both over `𝒜`, and `ν` from `mQ` to `mS` through the DG `(𝒜, ℬ)`-bimodule `N`, the
continuation cocycle through `N` from `mP` to `mS` with entries `Σ_z μ x z • ν z y`. -/
def compBimodule (μ : ContinuationCocycle mP mQ) (ν : BimoduleContinuationCocycle mQ mS N) :
    BimoduleContinuationCocycle mP mS N where
  ν x y := ∑ z, μ.ν x z • ν.ν z y
  mem_graded x y := Submodule.sum_mem _ fun z _ ↦ by
    convert SetLike.GradedSMul.smul_mem (μ.mem_graded x z) (ν.mem_graded z y) using 2
    rw [vadd_eq_add]
    ring
  continuation := continuation_compBimodule μ ν

@[simp]
theorem compBimodule_ν (μ : ContinuationCocycle mP mQ) (ν : BimoduleContinuationCocycle mQ mS N)
    (x : P) (y : S) : (μ.compBimodule ν).ν x y = ∑ z, μ.ν x z • ν.ν z y :=
  (rfl)

/-- Composing with the identity cocycle on the left changes nothing. -/
@[simp]
theorem refl_compBimodule [DecidableEq P] (hd : dA 1 = 0)
    (ν : BimoduleContinuationCocycle mP mS N) : (refl hd mP).compBimodule ν = ν := by
  ext x y
  simp [Matrix.one_apply, ite_smul]

/-- Composing with a composite on the left is composing twice. -/
theorem comp_compBimodule {T : Type uP} {indT : T → ℤ} [Fintype T]
    {mT : TwistingCocycle 𝒜 dA T indT} (μ₁ : ContinuationCocycle mP mQ)
    (μ₂ : ContinuationCocycle mQ mT) (ν : BimoduleContinuationCocycle mT mS N) :
    (μ₁.comp hA μ₂).compBimodule ν = μ₁.compBimodule (μ₂.compBimodule ν) := by
  ext x y
  simp only [compBimodule_ν, comp_ν_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm

/-- Composing on the left is natural in the bimodule. -/
theorem map_compBimodule {N' : DGBimoduleCat.{uR, uA, uB, uN} hA hB}
    (μ : ContinuationCocycle mP mQ) (ν : BimoduleContinuationCocycle mQ mS N) (g : N ⟶ N') :
    (μ.compBimodule ν).map g = μ.compBimodule (ν.map g) := by
  ext x y
  simp only [BimoduleContinuationCocycle.map_ν, compBimodule_ν, map_sum,
    DGBimoduleCat.map_smul_left]

/-- **The continuation map of a composite on the left** is the continuation map of `μ`, with
coefficients in `ℳ`, followed by the continuation map of `ν`. -/
@[simp]
theorem continuationHom_compBimodule (μ : ContinuationCocycle mP mQ)
    (ν : BimoduleContinuationCocycle mQ mS N) (M : DGRightModuleCat.{uR, uA, max uM uN} hA) :
    (μ.compBimodule ν).continuationHom M =
      μ.continuationHom M.isDGRightModule ≫ ν.continuationHom M := by
  refine mS.twistedCochainComplex_hom_ext _ fun n f ↦ ?_
  rw [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
    BimoduleContinuationCocycle.continuationHom_f_apply,
    BimoduleContinuationCocycle.continuationHom_f_apply, continuationHom_f_apply]
  funext y
  simp only [bimoduleContinuationMap_apply, continuationMap_apply, compBimodule_ν, tmul_sum,
    sum_tmul, balance]
  exact Finset.sum_comm

end ContinuationCocycle

/-! ### Composing on the right -/

namespace BimoduleContinuationCocycle

variable {mP : TwistingCocycle 𝒜 dA P ind} {mQ : TwistingCocycle ℬ dB Q indQ}
  {mS : TwistingCocycle ℬ dB S indS}

/-- The continuation equation of the matrix `Σ_z ν x z • μ z y`. The two sums in which `mQ` acts,
on the right of `ν` and on the left of `μ`, cancel. -/
private theorem continuation_compContinuation (ν : BimoduleContinuationCocycle mP mQ N)
    (μ : ContinuationCocycle mQ mS) (x : P) (y : S) :
    N.differential (∑ z, op (μ.ν z y) • ν.ν x z) =
      ∑ w, mP.m x w • ∑ z, op (μ.ν z y) • ν.ν w z +
        ∑ w, (ind x - indS w - 1).negOnePow • (op (mS.m w y) • ∑ z, op (μ.ν z w) • ν.ν x z) := by
  have hd (z : Q) : N.differential (op (μ.ν z y) • ν.ν x z) =
      (∑ w, mP.m x w • op (μ.ν z y) • ν.ν w z +
          ∑ w, (ind x - indQ w - 1).negOnePow • (op (mQ.m w z * μ.ν z y) • ν.ν x w)) +
        (∑ w, (indQ z - ind x).negOnePow • (op (mQ.m z w * μ.ν w y) • ν.ν x z) +
          ∑ w, (ind x - indS w - 1).negOnePow • (op (mS.m w y) • op (μ.ν z w) • ν.ν x z)) := by
    rw [N.isDGBimodule.leibniz_right (ν.mem_graded x z), ν.continuation, μ.continuation,
      MulOpposite.op_add, Finset.op_sum, Finset.op_sum, add_smul, Finset.sum_smul,
      Finset.sum_smul, smul_add, smul_add, Finset.smul_sum, Finset.smul_sum,
      Finset.smul_sum, Finset.smul_sum]
    congr 1
    · congr 1
      · exact Finset.sum_congr rfl fun w _ ↦ (smul_comm _ _ _).symm
      · refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [smul_comm (op (μ.ν z y)), op_mul, mul_smul]
    · congr 1
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [op_smul, smul_assoc, smul_smul,
        (Int.negOnePow_mul_negOnePow_eq_iff _ _ (ind x - indS w - 1)).2
          ⟨indQ z - ind x, by ring⟩, op_mul, mul_smul]
  rw [map_sum, Finset.sum_congr rfl fun z _ ↦ hd z]
  simp only [Finset.sum_add_distrib, Finset.smul_sum]
  rw [Finset.sum_comm (f := fun z w ↦ mP.m x w • _),
    Finset.sum_comm (f := fun z w ↦ (ind x - indS w - 1).negOnePow • _)]
  -- The two sums in which `mQ` acts cancel, since `(-1) ^ (ind x - indQ w - 1)` and
  -- `(-1) ^ (indQ w - ind x)` are opposite.
  linear_combination (norm := abel)
    Finset.sum_sum_add_sum_sum_eq_zero Finset.univ Finset.univ
      (fun w z ↦ (ind x - indQ w - 1).negOnePow • (op (mQ.m w z * μ.ν z y) • ν.ν x w))
      (fun w z ↦ (indQ w - ind x).negOnePow • (op (mQ.m w z * μ.ν z y) • ν.ν x w))
      fun w _ _ _ ↦ by
        rw [(Int.negOnePow_eq_neg_iff _ (indQ w - ind x)).2 ⟨ind x - indQ w - 1, by ring⟩,
          Units.neg_smul, neg_add_cancel]

/-- **A continuation cocycle through `N` followed by a continuation cocycle**: for `ν` from `mP` to
`mQ` through the DG `(𝒜, ℬ)`-bimodule `N`, and `μ` from `mQ` to `mS`, both over `ℬ`, the
continuation cocycle through `N` from `mP` to `mS` with entries `Σ_z ν x z • μ z y`. -/
def compContinuation (ν : BimoduleContinuationCocycle mP mQ N) (μ : ContinuationCocycle mQ mS) :
    BimoduleContinuationCocycle mP mS N where
  ν x y := ∑ z, op (μ.ν z y) • ν.ν x z
  mem_graded x y := Submodule.sum_mem _ fun z _ ↦ by
    convert op_smul_mem_of_mem_graded (μ.mem_graded z y) (ν.mem_graded x z) using 2
    ring
  continuation := continuation_compContinuation ν μ

@[simp]
theorem compContinuation_ν (ν : BimoduleContinuationCocycle mP mQ N)
    (μ : ContinuationCocycle mQ mS) (x : P) (y : S) :
    (ν.compContinuation μ).ν x y = ∑ z, op (μ.ν z y) • ν.ν x z :=
  (rfl)

/-- Composing with the identity cocycle on the right changes nothing. -/
@[simp]
theorem compContinuation_refl [DecidableEq Q] (hd : dB 1 = 0)
    (ν : BimoduleContinuationCocycle mP mQ N) : ν.compContinuation (.refl hd mQ) = ν := by
  ext x y
  simp [Matrix.one_apply, apply_ite op, ite_smul]

/-- Composing with a composite on the right is composing twice. -/
theorem compContinuation_comp {T : Type uP} {indT : T → ℤ} [Fintype T]
    {mT : TwistingCocycle ℬ dB T indT} (ν : BimoduleContinuationCocycle mP mQ N)
    (μ₁ : ContinuationCocycle mQ mS) (μ₂ : ContinuationCocycle mS mT) :
    ν.compContinuation (μ₁.comp hB μ₂) = (ν.compContinuation μ₁).compContinuation μ₂ := by
  ext x y
  simp only [compContinuation_ν, ContinuationCocycle.comp_ν_apply, Finset.op_sum, op_mul,
    Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm

/-- The composites on the two sides commute. -/
theorem _root_.TauCeti.ContinuationCocycle.compBimodule_compContinuation {T : Type uP}
    {indT : T → ℤ} [Fintype T] {mT : TwistingCocycle 𝒜 dA T indT}
    (μ : ContinuationCocycle mT mP) (ν : BimoduleContinuationCocycle mP mQ N)
    (μ' : ContinuationCocycle mQ mS) :
    (μ.compBimodule ν).compContinuation μ' = μ.compBimodule (ν.compContinuation μ') := by
  ext x y
  simp only [compContinuation_ν, ContinuationCocycle.compBimodule_ν, Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ (smul_comm _ _ _).symm

/-- Composing on the right is natural in the bimodule. -/
theorem map_compContinuation {N' : DGBimoduleCat.{uR, uA, uB, uN} hA hB}
    (ν : BimoduleContinuationCocycle mP mQ N) (μ : ContinuationCocycle mQ mS) (g : N ⟶ N') :
    (ν.compContinuation μ).map g = (ν.map g).compContinuation μ := by
  ext x y
  simp only [map_ν, compContinuation_ν, map_sum, map_smul]

/-- **The continuation map of a composite on the right** is the continuation map of `ν`, followed
by the continuation map of `μ` with coefficients in `ℳ ⊗_𝒜 N`. -/
@[simp]
theorem continuationHom_compContinuation (ν : BimoduleContinuationCocycle mP mQ N)
    (μ : ContinuationCocycle mQ mS) (M : DGRightModuleCat.{uR, uA, max uM uN} hA) :
    (ν.compContinuation μ).continuationHom M =
      ν.continuationHom M ≫ μ.continuationHom (tensorBimoduleObj M N).isDGRightModule := by
  refine mS.twistedCochainComplex_hom_ext _ fun n f ↦ ?_
  rw [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
    continuationHom_f_apply, ContinuationCocycle.continuationHom_f_apply, continuationHom_f_apply]
  funext y
  simp only [bimoduleContinuationMap_apply, continuationMap_apply, compContinuation_ν, tmul_sum,
    Finset.smul_sum, smul_tmul_right]
  exact Finset.sum_comm

end BimoduleContinuationCocycle

end TauCeti
