/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Bimodule.TensorProduct.Associator
public import TauCeti.Algebra.Homology.DG.Twisted.BimoduleContinuation.Basic
public import TauCeti.Algebra.Homology.DG.Twisted.Functor

import Mathlib.Tactic.LinearCombination

/-!
# Composing continuation cocycles through bimodules

Let `mP`, `mQ` and `mS` be twisting cocycles over DG algebras `𝒜`, `ℬ` and `𝒞`. A continuation
cocycle `ν₁` from `mP` to `mQ` through a DG `(𝒜, ℬ)`-bimodule `N₁` and a continuation cocycle
`ν₂` from `mQ` to `mS` through a DG `(ℬ, 𝒞)`-bimodule `N₂`
(`TauCeti.BimoduleContinuationCocycle`) compose to the continuation cocycle from `mP` to `mS`
through the DG `(𝒜, 𝒞)`-bimodule `N₁ ⊗_ℬ N₂` with entries

`(ν₁.comp ν₂) x y = Σ_z ν₁ x z ⊗ ν₂ z y`

(`TauCeti.BimoduleContinuationCocycle.comp`), the matrix product of `ν₁` and `ν₂` with the
products replaced by the tensor product over `ℬ`. Its continuation map is the composite of the two
continuation maps, followed by the reassociation `(ℳ ⊗ N₁) ⊗ N₂ ≅ ℳ ⊗ (N₁ ⊗ N₂)` of the
coefficients (`TauCeti.BimoduleContinuationCocycle.continuationHom_comp`). The entries of a
continuation cocycle can also be pushed along a morphism of DG bimodules `g : N ⟶ N'`
(`TauCeti.BimoduleContinuationCocycle.map`), and its continuation map is then followed by `ℳ ⊗ g`
(`TauCeti.BimoduleContinuationCocycle.continuationHom_map`). For a pairing `μ : N₁ ⊗ N₂ ⟶ N₃`,
the continuation map of `(ν₁.comp ν₂).map μ` is the composite of the two continuation maps followed
by `(m ⊗ n₁) ⊗ n₂ ↦ m ⊗ μ (n₁ ⊗ n₂)`
(`TauCeti.BimoduleContinuationCocycle.continuationHom_map_comp`). The composition is natural in the
bimodules (`TauCeti.BimoduleContinuationCocycle.map_comp_map`) and associative up to the
reassociation of the bimodules (`TauCeti.BimoduleContinuationCocycle.comp_assoc`).

For the chains `C_*(Ω_{x₀} X)`, `C_*(Ω_{x₁} X)` and `C_*(Ω_{x₂} X)` on the Moore loops at three
points of a space, with the chain bimodules of the Moore paths between them, this is how two
successive changes of basepoint of a twisted complex compose: the composite cocycle, pushed along
the concatenation of Moore paths `C_*(P_{x₀→x₁} X) ⊗ C_*(P_{x₁→x₂} X) → C_*(P_{x₀→x₂} X)`, is a
continuation cocycle through the paths from `x₀` to `x₂`, whose continuation map is the composite of
the two changes of basepoint followed by the concatenation of path chains in the coefficients
(`TauCeti.BimoduleContinuationCocycle.continuationHom_map_pathChainConcat_comp`, in
`TauCeti/AlgebraicTopology/DGLocalSystem/Path/CompositeChange.lean`).

## Main definitions

* `TauCeti.BimoduleContinuationCocycle.map`: the continuation cocycle with entries pushed along a
  morphism of DG bimodules.
* `TauCeti.BimoduleContinuationCocycle.comp`: the composite of two continuation cocycles through
  bimodules, through their tensor product.

## Main results

* `TauCeti.BimoduleContinuationCocycle.continuationHom_map`: the continuation map of `ν.map g` is
  that of `ν` followed by `ℳ ⊗ g`.
* `TauCeti.BimoduleContinuationCocycle.continuationHom_map_comp`: the continuation map of a
  composite pushed along a pairing `μ : N₁ ⊗ N₂ ⟶ N₃` is the composite of the two continuation
  maps followed by `(m ⊗ n₁) ⊗ n₂ ↦ m ⊗ μ (n₁ ⊗ n₂)` on the coefficients.
* `TauCeti.BimoduleContinuationCocycle.continuationHom_comp`: the continuation map of a composite
  is the composite of the two continuation maps followed by the reassociation
  `(ℳ ⊗ N₁) ⊗ N₂ ≅ ℳ ⊗ (N₁ ⊗ N₂)` of the coefficients.
* `TauCeti.BimoduleContinuationCocycle.map_comp_map`: the composition is natural in the bimodules.
* `TauCeti.BimoduleContinuationCocycle.comp_assoc`: the composition is associative up to the
  reassociation of the bimodules.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 3 and 6.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §1.4, Definition 1.10.
-/

public section

open CategoryTheory MulOpposite

namespace TauCeti

open BalancedTensorProduct DGRightModuleCat

universe uR uA uB uC uD uK uM uN uP

variable {R : Type uR} {A : Type uA} {B : Type uB} {C : Type uC}
  [CommRing R] [Ring A] [Ring B] [Ring C] [Algebra R A] [Algebra R B] [Algebra R C]
  {𝒜 : ℤ → Submodule R A} {ℬ : ℤ → Submodule R B} {𝒞 : ℤ → Submodule R C}
  [GradedAlgebra 𝒜] [GradedAlgebra ℬ] [GradedAlgebra 𝒞]
  {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {dC : C →ₗ[R] C}
  {hA : IsDGAlgebra 𝒜 dA} {hB : IsDGAlgebra ℬ dB} {hC : IsDGAlgebra 𝒞 dC}
  {P Q S : Type uP} {ind : P → ℤ} {indQ : Q → ℤ} {indS : S → ℤ}
  [Fintype P] [Fintype Q] [Fintype S]

namespace BimoduleContinuationCocycle

/-- Morphisms into the twisted complex of a DG right module `K` agree as soon as their components
agree as functions on the generators. Unlike
`TauCeti.TwistingCocycle.twistedCochainComplex_hom_ext`, the components are read through the
instances of the bundled module `K`, as in
`TauCeti.TwistingCocycle.twistedCochainComplexFunctor`. -/
private theorem twistedCochainComplex_hom_ext_apply {T : Type uP} [Fintype T] {indT : T → ℤ}
    {m : TwistingCocycle 𝒞 dC T indT} {K : DGRightModuleCat.{uR, uC, uK} hC}
    {X : CochainComplex (ModuleCat.{max uP uK} R) ℤ}
    {φ ψ : X ⟶ m.twistedCochainComplex K.differential K.isDGRightModule}
    (h : ∀ n x y, (twistedCochainComplexXEquiv m.mem_graded m.twisting K.isDGRightModule n
        ((φ.f n).hom x) : T → K) y =
      (twistedCochainComplexXEquiv m.mem_graded m.twisting K.isDGRightModule n
        ((ψ.f n).hom x) : T → K) y) :
    φ = ψ :=
  m.twistedCochainComplex_hom_ext _ fun n x ↦ funext (h n x)

/-! ### Pushing the entries along a morphism of bimodules -/

section Map

variable {mP : TwistingCocycle 𝒜 dA P ind} {mQ : TwistingCocycle ℬ dB Q indQ}
  {N N' N'' : DGBimoduleCat.{uR, uA, uB, uN} hA hB}

/-- The continuation cocycle through `N'` obtained from a continuation cocycle through `N` by
applying a morphism of DG bimodules `g : N ⟶ N'` to its entries. -/
def map (ν : BimoduleContinuationCocycle mP mQ N) (g : N ⟶ N') :
    BimoduleContinuationCocycle mP mQ N' where
  ν x y := g (ν.ν x y)
  mem_graded x y := GradedFunLike.map_mem g (ν.mem_graded x y)
  continuation x y := by
    rw [DGBimoduleCat.map_d, ν.continuation, map_add, map_sum, map_sum]
    simp only [DGBimoduleCat.map_smul_left, map_zsmul_unit, map_smul]

@[simp]
theorem map_ν (ν : BimoduleContinuationCocycle mP mQ N) (g : N ⟶ N') (x : P) (y : Q) :
    (ν.map g).ν x y = g (ν.ν x y) :=
  (rfl)

@[simp]
theorem map_id (ν : BimoduleContinuationCocycle mP mQ N) : ν.map (𝟙 N) = ν :=
  ext fun _ _ ↦ DGBimoduleCat.id_apply _ _

@[simp]
theorem map_map (ν : BimoduleContinuationCocycle mP mQ N) (g : N ⟶ N') (g' : N' ⟶ N'') :
    (ν.map g).map g' = ν.map (g ≫ g') :=
  ext fun _ _ ↦ (DGBimoduleCat.comp_apply _ _ _).symm

/-- **The continuation map of a pushed continuation cocycle**: the continuation map of `ν.map g`
is the continuation map of `ν` followed by the morphism of twisted complexes induced by the
morphism `ℳ ⊗ g : ℳ ⊗ N ⟶ ℳ ⊗ N'` of coefficients. -/
theorem continuationHom_map (ν : BimoduleContinuationCocycle mP mQ N) (g : N ⟶ N')
    (M : DGRightModuleCat.{uR, uA, max uM uN} hA) :
    (ν.map g).continuationHom M =
      ν.continuationHom M ≫ mQ.twistedCochainComplexMap _ _ (tensorBimoduleMap (𝟙 M) g) := by
  refine mQ.twistedCochainComplex_hom_ext _ fun n f ↦ ?_
  rw [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
    continuationHom_f_apply,
    TwistingCocycle.twistedCochainComplexXEquiv_twistedCochainComplexMap_f_apply,
    continuationHom_f_apply]
  funext y
  simp only [Function.comp_apply, bimoduleContinuationMap_apply, map_ν, map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [tensorBimoduleMap_tmul, DGRightModuleCat.id_apply]

end Map

/-! ### The composite of two continuation cocycles -/

section Comp

variable {mP : TwistingCocycle 𝒜 dA P ind} {mQ : TwistingCocycle ℬ dB Q indQ}
  {mS : TwistingCocycle 𝒞 dC S indS}
  {N₁ : DGBimoduleCat.{uR, uA, uB, uN} hA hB} {N₂ : DGBimoduleCat.{uR, uB, uC, uN} hB hC}

section Def

-- The outer actions on the balanced tensor product, as in `TauCeti.DGBimoduleCat.tensorObj`.
attribute [local instance 100] leftModule rightModule leftIsScalarTower rightIsScalarTower
  outerSMulCommClass

/-- Two double sums of terms `a w ⊗ m w z • b z` in `N₁ ⊗_ℬ N₂`, one indexed with `w` and `z`
swapped, cancel when their signs are opposite. This is how the actions of a twisting cocycle `mQ`
on the right of `N₁` and on the left of `N₂` cancel when continuation and parametrized cocycles
through `N₁` and `N₂` compose. -/
theorem _root_.TauCeti.DGBimoduleCat.sum_sum_tmul_smul_add_sum_sum_tmul_smul_eq_zero
    (a : Q → N₁) (b : Q → N₂) (m : Q → Q → B) (ε ε' : Q → Q → ℤˣ)
    (hε : ∀ w z, ε w z = -ε' w z) :
    ∑ z, ∑ w, ε w z • (tmul R B (a w) (m w z • b z) : DGBimoduleCat.tensorObj N₁ N₂) +
      ∑ z, ∑ w, ε' z w • (tmul R B (a z) (m z w • b w) : DGBimoduleCat.tensorObj N₁ N₂) = 0 := by
  rw [Finset.sum_comm (f := fun z w ↦ ε' z w • _), ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun z _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun w _ ↦ by rw [hε, Units.neg_smul, neg_add_cancel]

/-- The continuation equation of the matrix `Σ_z ν₁ x z ⊗ ν₂ z y`. The two sums in which `mQ`
acts, on the right of `ν₁` and on the left of `ν₂`, cancel across the balanced tensor product. -/
private theorem continuation_comp (ν₁ : BimoduleContinuationCocycle mP mQ N₁)
    (ν₂ : BimoduleContinuationCocycle mQ mS N₂) (x : P) (y : S) :
    (DGBimoduleCat.tensorObj N₁ N₂).differential
        (∑ z, tmul R B (ν₁.ν x z) (ν₂.ν z y) : DGBimoduleCat.tensorObj N₁ N₂) =
      ∑ w, mP.m x w •
          (∑ z, tmul R B (ν₁.ν w z) (ν₂.ν z y) : DGBimoduleCat.tensorObj N₁ N₂) +
        ∑ w, (ind x - indS w - 1).negOnePow • (op (mS.m w y) •
          (∑ z, tmul R B (ν₁.ν x z) (ν₂.ν z w) : DGBimoduleCat.tensorObj N₁ N₂)) := by
  -- The Leibniz rule on each term, with the continuation equations of `ν₁` and `ν₂` substituted.
  have hd (z : Q) : (DGBimoduleCat.tensorObj N₁ N₂).differential
      (tmul R B (ν₁.ν x z) (ν₂.ν z y) : DGBimoduleCat.tensorObj N₁ N₂) =
        (∑ w, mP.m x w • (tmul R B (ν₁.ν w z) (ν₂.ν z y) : DGBimoduleCat.tensorObj N₁ N₂) +
          ∑ w, (ind x - indQ w - 1).negOnePow •
            (tmul R B (ν₁.ν x w) (mQ.m w z • ν₂.ν z y) : DGBimoduleCat.tensorObj N₁ N₂)) +
        (∑ w, (indQ z - ind x).negOnePow •
            (tmul R B (ν₁.ν x z) (mQ.m z w • ν₂.ν w y) : DGBimoduleCat.tensorObj N₁ N₂) +
          ∑ w, (ind x - indS w - 1).negOnePow • (op (mS.m w y) •
            (tmul R B (ν₁.ν x z) (ν₂.ν z w) : DGBimoduleCat.tensorObj N₁ N₂))) := by
    rw [DGBimoduleCat.tensorObj_differential_tmul (ν₁.mem_graded x z), ν₁.continuation,
      ν₂.continuation, add_tmul, tmul_add, smul_add, sum_tmul, sum_tmul, tmul_sum, tmul_sum,
      Finset.smul_sum, Finset.smul_sum]
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [smul_tmul_left]
      · refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [units_smul_tmul, balance]
    · congr 1
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [tmul_units_smul, smul_smul, negOnePow_mul_negOnePow_of_even (c := ind x - indS w - 1)
        ⟨indQ z - ind x, by ring⟩, ← smul_tmul_right]
  rw [map_sum, Finset.sum_congr rfl fun z _ ↦ hd z]
  simp only [Finset.sum_add_distrib, Finset.smul_sum]
  rw [Finset.sum_comm (f := fun z w ↦ mP.m x w • _),
    Finset.sum_comm (f := fun z w ↦ (ind x - indS w - 1).negOnePow • _)]
  -- The two sums in which `mQ` acts cancel, since `(-1) ^ (ind x - indQ w - 1)` and
  -- `(-1) ^ (indQ w - ind x)` are opposite.
  linear_combination (norm := abel)
    DGBimoduleCat.sum_sum_tmul_smul_add_sum_sum_tmul_smul_eq_zero (ν₁.ν x) (ν₂.ν · y) mQ.m
      (fun w _ ↦ (ind x - indQ w - 1).negOnePow) (fun z _ ↦ (indQ z - ind x).negOnePow)
      fun w _ ↦ Int.negOnePow_eq_neg_of_odd_sub ⟨ind x - indQ w - 1, by ring⟩

/-- **The composite of two continuation cocycles through bimodules**: from continuation cocycles
`ν₁` from `mP` to `mQ` through `N₁` and `ν₂` from `mQ` to `mS` through `N₂`, the continuation
cocycle from `mP` to `mS` through `N₁ ⊗_ℬ N₂` with entries `Σ_z ν₁ x z ⊗ ν₂ z y`. -/
def comp (ν₁ : BimoduleContinuationCocycle mP mQ N₁) (ν₂ : BimoduleContinuationCocycle mQ mS N₂) :
    BimoduleContinuationCocycle mP mS (DGBimoduleCat.tensorObj N₁ N₂) where
  ν x y := ∑ z, tmul R B (ν₁.ν x z) (ν₂.ν z y)
  mem_graded x y := Submodule.sum_mem _ fun z _ ↦ by
    convert DGBimoduleCat.tmul_mem_tensorObj_grading (ν₁.mem_graded x z) (ν₂.mem_graded z y)
      using 2
    ring
  continuation := continuation_comp ν₁ ν₂

/-- A morphism out of a tensor product of DG bimodules is additive on finite sums of pure tensors.
This is `map_sum`, read through the underlying modules: on a concrete tensor product, the
instances found for its carrier differ from the bundled ones up to unfolding. -/
private theorem map_sum_tmul {X : DGBimoduleCat.{uR, uA, uB, uN} hA hB}
    {Y : DGBimoduleCat.{uR, uB, uC, uN} hB hC} {Z : DGBimoduleCat.{uR, uA, uC, uN} hA hC}
    (φ : DGBimoduleCat.tensorObj X Y ⟶ Z) {ι : Type*} [Fintype ι] (a : ι → X) (b : ι → Y) :
    φ (∑ i, tmul R B (a i) (b i) : DGBimoduleCat.tensorObj X Y) =
      ∑ i, φ (tmul R B (a i) (b i)) :=
  map_sum (forgetToModuleCat.map (DGBimoduleCat.forgetToRightModuleCat.map φ)).hom _ _

end Def

-- The right action on `ℳ ⊗ N₁` as `TauCeti.tensorBimoduleObj` builds it, so that tensors over `ℬ`
-- with a factor in `ℳ ⊗ N₁` are elements of `(ℳ ⊗ N₁) ⊗ N₂`.
attribute [local instance 100] rightModule rightIsScalarTower

@[simp]
theorem comp_ν (ν₁ : BimoduleContinuationCocycle mP mQ N₁)
    (ν₂ : BimoduleContinuationCocycle mQ mS N₂) (x : P) (y : S) :
    (ν₁.comp ν₂).ν x y = ∑ z, tmul R B (ν₁.ν x z) (ν₂.ν z y) :=
  (rfl)

/-- **Composition is natural in the bimodules**: pushing the entries of `ν₁` and `ν₂` along
morphisms `g₁` and `g₂` before composing is pushing the entries of the composite along
`g₁ ⊗ g₂`. -/
theorem map_comp_map {N₁' : DGBimoduleCat.{uR, uA, uB, uN} hA hB}
    {N₂' : DGBimoduleCat.{uR, uB, uC, uN} hB hC} (ν₁ : BimoduleContinuationCocycle mP mQ N₁)
    (ν₂ : BimoduleContinuationCocycle mQ mS N₂) (g₁ : N₁ ⟶ N₁') (g₂ : N₂ ⟶ N₂') :
    (ν₁.map g₁).comp (ν₂.map g₂) = (ν₁.comp ν₂).map (DGBimoduleCat.tensorMap g₁ g₂) := by
  ext x y
  rw [comp_ν, map_ν, comp_ν]
  refine Eq.symm ((map_sum_tmul _ _ _).trans (Finset.sum_congr rfl fun z _ ↦ ?_))
  rw [DGBimoduleCat.tensorMap_tmul, map_ν, map_ν]

section Assoc

-- The left action on `N₂ ⊗ N₃`, so that tensors over `ℬ` with a factor in `N₂ ⊗ N₃` are elements
-- of `N₁ ⊗ (N₂ ⊗ N₃)`.
attribute [local instance 100] leftModule leftIsScalarTower

/-- **Composition is associative**, up to the reassociation
`(N₁ ⊗ N₂) ⊗ N₃ ≅ N₁ ⊗ (N₂ ⊗ N₃)` of the bimodules. -/
theorem comp_assoc {D : Type uD} [Ring D] [Algebra R D] {𝒟 : ℤ → Submodule R D}
    [GradedAlgebra 𝒟] {dD : D →ₗ[R] D} {hD : IsDGAlgebra 𝒟 dD} {T : Type uP} [Fintype T]
    {indT : T → ℤ} {mT : TwistingCocycle 𝒟 dD T indT} {N₃ : DGBimoduleCat.{uR, uC, uD, uN} hC hD}
    (ν₁ : BimoduleContinuationCocycle mP mQ N₁) (ν₂ : BimoduleContinuationCocycle mQ mS N₂)
    (ν₃ : BimoduleContinuationCocycle mS mT N₃) :
    ((ν₁.comp ν₂).comp ν₃).map (DGBimoduleCat.tensorAssoc N₁ N₂ N₃).hom =
      ν₁.comp (ν₂.comp ν₃) := by
  ext x y
  have h (w : S) : (DGBimoduleCat.tensorAssoc N₁ N₂ N₃).hom
      (tmul R C ((ν₁.comp ν₂).ν x w) (ν₃.ν w y)) =
        ∑ z, tmul R B (ν₁.ν x z)
          (tmul R C (ν₂.ν z w) (ν₃.ν w y) : DGBimoduleCat.tensorObj N₂ N₃) := by
    rw [comp_ν, sum_tmul]
    refine (map_sum_tmul _ _ _).trans (Finset.sum_congr rfl fun z _ ↦ ?_)
    rw [DGBimoduleCat.tensorAssoc_hom_tmul]
  rw [map_ν, comp_ν]
  refine (map_sum_tmul _ _ _).trans ?_
  rw [Finset.sum_congr rfl fun w _ ↦ h w, Finset.sum_comm]
  simp only [comp_ν, tmul_sum]

end Assoc

/-- **The continuation map of a composite, pushed along a pairing**: for a morphism of DG
bimodules `μ : N₁ ⊗ N₂ ⟶ N₃`, the continuation map of `(ν₁.comp ν₂).map μ` with coefficients in
`ℳ` is the continuation map of `ν₁`, followed by the continuation map of `ν₂` with coefficients in
`ℳ ⊗ N₁`, followed by the morphism `(m ⊗ n₁) ⊗ n₂ ↦ m ⊗ μ (n₁ ⊗ n₂)` of coefficients. -/
theorem continuationHom_map_comp (ν₁ : BimoduleContinuationCocycle mP mQ N₁)
    (ν₂ : BimoduleContinuationCocycle mQ mS N₂)
    {N₃ : DGBimoduleCat.{uR, uA, uC, uN} hA hC} (μ : DGBimoduleCat.tensorObj N₁ N₂ ⟶ N₃)
    (M : DGRightModuleCat.{uR, uA, max uM uN} hA) :
    ((ν₁.comp ν₂).map μ).continuationHom M =
      ν₁.continuationHom M ≫ ν₂.continuationHom (tensorBimoduleObj M N₁) ≫
        -- The coefficient modules are given by unification: instance search cannot find the
        -- right action of `𝒞` on the carriers of these nested tensor products.
        @TwistingCocycle.twistedCochainComplexMap (m := mS)
          (hM := (tensorBimoduleObj (tensorBimoduleObj M N₁) N₂).isDGRightModule)
          (hN := (tensorBimoduleObj M N₃).isDGRightModule)
          (f := DGBimoduleCat.forgetToRightModuleCat.map
            ((DGBimoduleCat.tensorAssoc M.toScalarBimodule N₁ N₂).hom ≫
              DGBimoduleCat.tensorMap (𝟙 M.toScalarBimodule) μ)) .. := by
  refine twistedCochainComplex_hom_ext_apply fun n f y ↦ ?_
  -- `continuationHom_f_apply` reads the coefficients `ℳ ⊗ N₃` through the instances found for
  -- `TauCeti.tensorBimoduleObj`, which agree with the bundled ones only up to unfolding.
  erw [continuationHom_f_apply]
  refine Eq.trans ?_
    (TwistingCocycle.twistedCochainComplexXEquiv_twistedCochainComplexMap_f_apply_apply mS _ n
      (((ν₁.continuationHom M ≫ ν₂.continuationHom (tensorBimoduleObj M N₁)).f n).hom f) y).symm
  refine Eq.trans ?_ (congrArg (DGBimoduleCat.forgetToRightModuleCat.map
    ((DGBimoduleCat.tensorAssoc M.toScalarBimodule N₁ N₂).hom ≫
      DGBimoduleCat.tensorMap (𝟙 M.toScalarBimodule) μ))
    (congrFun (continuationHom_f_apply (tensorBimoduleObj M N₁) ν₂ n
      ((ν₁.continuationHom M).f n |>.hom f)) y)).symm
  rw [continuationHom_f_apply]
  set g := (twistedCochainComplexXEquiv mP.mem_graded mP.twisting M.isDGRightModule n f : P → M)
  -- The coefficient map reassociates and applies `μ`: `(m ⊗ n₁) ⊗ n₂ ↦ m ⊗ μ (n₁ ⊗ n₂)`.
  have hF (m : M) (n₁ : N₁) (n₂ : N₂) :
      (DGBimoduleCat.forgetToRightModuleCat.map
          ((DGBimoduleCat.tensorAssoc M.toScalarBimodule N₁ N₂).hom ≫
            DGBimoduleCat.tensorMap (𝟙 M.toScalarBimodule) μ) :
          tensorBimoduleObj (tensorBimoduleObj M N₁) N₂ ⟶ tensorBimoduleObj M N₃)
        (tmul R B (tmul R A m n₁ : tensorBimoduleObj M N₁) n₂) =
        tmul R A m (μ (tmul R B n₁ n₂)) := by
    rw [DGBimoduleCat.forgetToRightModuleCat_map]
    refine (DGBimoduleCat.comp_apply _ _ _).trans ?_
    rw [DGBimoduleCat.tensorAssoc_hom_tmul, DGBimoduleCat.tensorMap_tmul, DGBimoduleCat.id_apply]
  set F : tensorBimoduleObj (tensorBimoduleObj M N₁) N₂ ⟶ tensorBimoduleObj M N₃ :=
    DGBimoduleCat.forgetToRightModuleCat.map
      ((DGBimoduleCat.tensorAssoc M.toScalarBimodule N₁ N₂).hom ≫
        DGBimoduleCat.tensorMap (𝟙 M.toScalarBimodule) μ)
  -- The rewrites under `F` are done in term mode: the coefficients `(ℳ ⊗ N₁) ⊗ N₂` carry
  -- instances found along two paths, which agree only up to unfolding.
  refine Eq.trans ?_ (congrArg F (bimoduleContinuationMap_apply ν₂.ν _ y)).symm
  refine Eq.trans ?_ (map_sum (forgetToModuleCat.map F).hom _ _).symm
  refine Eq.trans ?_ (Finset.sum_congr rfl fun z _ ↦ congrArg (forgetToModuleCat.map F).hom
    ((congrArg (tmul R B · (ν₂.ν z y)) (bimoduleContinuationMap_apply ν₁.ν g z)).trans
      (sum_tmul _ _ _ _ _))).symm
  refine Eq.trans ?_
    (Finset.sum_congr rfl fun z _ ↦ (map_sum (forgetToModuleCat.map F).hom _ _).symm)
  refine Eq.trans ?_ (Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun x _ ↦ (hF _ _ _).symm)
  refine Eq.trans ?_ Finset.sum_comm
  have h : bimoduleContinuationMap M N₃ ((ν₁.comp ν₂).map μ).ν g y =
      ∑ x, ∑ z, tmul R A (g x) (μ (tmul R B (ν₁.ν x z) (ν₂.ν z y))) := by
    simp only [bimoduleContinuationMap_apply, map_ν, comp_ν]
    exact Finset.sum_congr rfl fun x _ ↦
      (congrArg (tmul R A (g x)) (map_sum_tmul μ _ _)).trans (tmul_sum _ _ _ _ _)
  exact h

/-- **The continuation map of a composite**: the continuation map of `ν₁.comp ν₂` with
coefficients in `ℳ` is the continuation map of `ν₁`, followed by the continuation map of `ν₂` with
coefficients in `ℳ ⊗ N₁`, followed by the reassociation `(ℳ ⊗ N₁) ⊗ N₂ ≅ ℳ ⊗ (N₁ ⊗ N₂)` of the
coefficients. -/
theorem continuationHom_comp (ν₁ : BimoduleContinuationCocycle mP mQ N₁)
    (ν₂ : BimoduleContinuationCocycle mQ mS N₂) (M : DGRightModuleCat.{uR, uA, max uM uN} hA) :
    (ν₁.comp ν₂).continuationHom M =
      ν₁.continuationHom M ≫ ν₂.continuationHom (tensorBimoduleObj M N₁) ≫
        -- The coefficient modules are given by unification, as in `continuationHom_map_comp`.
        @TwistingCocycle.twistedCochainComplexMap (m := mS)
          (hM := (tensorBimoduleObj (tensorBimoduleObj M N₁) N₂).isDGRightModule)
          (hN := (tensorBimoduleObj M (DGBimoduleCat.tensorObj N₁ N₂)).isDGRightModule)
          (f := DGBimoduleCat.forgetToRightModuleCat.map
            (DGBimoduleCat.tensorAssoc M.toScalarBimodule N₁ N₂).hom) .. := by
  simpa using continuationHom_map_comp ν₁ ν₂ (𝟙 _) M

end Comp

end BimoduleContinuationCocycle

end TauCeti
