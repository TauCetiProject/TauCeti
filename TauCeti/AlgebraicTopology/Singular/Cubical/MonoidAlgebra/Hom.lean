/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.DGAlgebra
public import TauCeti.Algebra.Homology.DG.Algebra.Augmentation
public import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-!
# Functoriality and augmentation of the DG algebra of cubical chains of a monoid

For a continuous monoid homomorphism `φ : G →ₜ* G'` between topological monoids, pushing chains
forward along `φ` is multiplicative for the Pontryagin product and sends the unit to the unit, so
it induces a morphism of differential graded algebras
`cubicalChainDGAlgHom R φ : C^□_*(G; R) → C^□_*(G'; R)`, functorially in `φ`.

The augmentation of `0`-chains, extended by zero to the chains of positive dimension, is an
augmentation of the DG algebra `C^□_*(G; R)` in the sense of
`TauCeti.Algebra.Homology.DG.Algebra.Augmentation`: a DG algebra morphism to `R`, placed in
degree zero with zero differential.  The morphisms induced by continuous monoid homomorphisms are
compatible with these augmentations.

For a continuous monoid homomorphism, the underlying linear map of `cubicalChainAlgHom R φ` is
the push-forward `TauCeti.cubicalChainSumMap` of the direct sums of chains.

## Main definitions

* `TauCeti.cubicalChainAlgHom R φ`: the algebra homomorphism induced by `φ : G →ₜ* G'`.
* `TauCeti.cubicalChainDGAlgHom R φ`: the same as a morphism of DG algebras.
* `TauCeti.cubicalChainAugmentation G R`: the augmentation of `C^□_*(G; R)`.

## Main results

* `TauCeti.cubicalChainDGAlgHom_apply`: the induced morphism is the push-forward of chains.
* `TauCeti.cubicalChainDGAlgHom_id`, `TauCeti.cubicalChainDGAlgHom_comp`: functoriality.
* `TauCeti.cubicalChainAugmentation_comp_dgAlgHom`: compatibility with the augmentations.
* `TauCeti.cubicalChainAugmentation_cubicalChainSumMap`: pushing chains of a space forward into `G`
  preserves the augmentation.
* `TauCeti.cubicalChainDGAlgHom_one`: the trivial homomorphism induces the augmentation followed by
  the unit.
* `TauCeti.cubicalChainDGAlgHom_cubicalChainPoint`,
  `TauCeti.cubicalChainAugmentation_cubicalChainPoint`: the induced morphism sends `[g]` to
  `[φ g]`, and `[g]` has augmentation one.

## References

* W. S. Massey, *Singular Homology Theory*, GTM 70, Springer, 1980, Chapter VII.
-/

public section

noncomputable section

open DirectSum

namespace TauCeti

variable {G G' G'' : Type*} [Monoid G] [TopologicalSpace G] [ContinuousMul G]
  [Monoid G'] [TopologicalSpace G'] [ContinuousMul G']
  [Monoid G''] [TopologicalSpace G''] [ContinuousMul G''] {R : Type*} [CommRing R]

open NormalizedCubicalChain

section Hom

variable (R) in
/-- The algebra homomorphism `C^□_*(G; R) → C^□_*(G'; R)` induced by a continuous monoid
homomorphism `φ : G →ₜ* G'`: the push-forward of chains, dimension by dimension. -/
def cubicalChainAlgHom (φ : G →ₜ* G') :
    normalizedCubicalChainAlgebra G R →ₐ[R] normalizedCubicalChainAlgebra G' R :=
  DirectSum.toAlgebra R _
    (fun n ↦ cubicalChainLof G' R n ∘ₗ map R φ.toContinuousMap n)
    (by
      rw [gOne_one, LinearMap.comp_apply, NormalizedCubicalChain.map_one, DirectSum.lof_eq_of]
      rfl)
    (fun {i j} a b ↦ by
      rw [gMul_mul, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
        NormalizedCubicalChain.map_mul, cubicalChainLof_mul])

/-- The induced algebra homomorphism on a chain of dimension `n`. -/
@[simp]
theorem cubicalChainAlgHom_lof (φ : G →ₜ* G') (n : ℕ) (y : NormalizedCubicalChain G R n) :
    cubicalChainAlgHom R φ (cubicalChainLof G R n y) =
      cubicalChainLof G' R n (map R φ.toContinuousMap n y) := by
  rw [DirectSum.lof_eq_of]
  exact DirectSum.toAddMonoid_of _ _ _

/-- The underlying linear map of the induced algebra homomorphism is the push-forward along `φ`.
-/
theorem cubicalChainAlgHom_toLinearMap (φ : G →ₜ* G') :
    (cubicalChainAlgHom R φ).toLinearMap = cubicalChainSumMap R φ.toContinuousMap :=
  DirectSum.linearMap_ext R fun n ↦ LinearMap.ext fun y ↦ by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      cubicalChainAlgHom_lof, cubicalChainSumMap_lof]

/-- The induced algebra homomorphism preserves the cohomological degree. -/
theorem cubicalChainAlgHom_mem (φ : G →ₜ* G') {i : ℤ} {a : normalizedCubicalChainAlgebra G R}
    (ha : a ∈ cubicalChainGrading G R i) :
    cubicalChainAlgHom R φ a ∈ cubicalChainGrading G' R i := by
  rw [← AlgHom.toLinearMap_apply, cubicalChainAlgHom_toLinearMap]
  exact cubicalChainSumMap_mem _ ha

/-- The induced algebra homomorphism commutes with the differentials. -/
theorem cubicalChainDifferential_cubicalChainAlgHom (φ : G →ₜ* G')
    (a : normalizedCubicalChainAlgebra G R) :
    cubicalChainDifferential G' R (cubicalChainAlgHom R φ a) =
      cubicalChainAlgHom R φ (cubicalChainDifferential G R a) := by
  rw [← AlgHom.toLinearMap_apply, ← AlgHom.toLinearMap_apply, cubicalChainAlgHom_toLinearMap]
  exact cubicalChainDifferential_cubicalChainSumMap _ a

variable (R) in
/-- The **morphism of DG algebras** `C^□_*(G; R) → C^□_*(G'; R)` induced by a continuous monoid
homomorphism. -/
def cubicalChainDGAlgHom (φ : G →ₜ* G') :
    DGAlgHom (cubicalChain_isDGAlgebra G R) (cubicalChain_isDGAlgebra G' R) where
  toAlgHom := cubicalChainAlgHom R φ
  map_mem := cubicalChainAlgHom_mem φ
  map_d' := cubicalChainDifferential_cubicalChainAlgHom φ

/-- The induced DG algebra morphism on a chain of dimension `n`. -/
@[simp]
theorem cubicalChainDGAlgHom_lof (φ : G →ₜ* G') (n : ℕ) (y : NormalizedCubicalChain G R n) :
    cubicalChainDGAlgHom R φ (cubicalChainLof G R n y) =
      cubicalChainLof G' R n (map R φ.toContinuousMap n y) :=
  cubicalChainAlgHom_lof φ n y

/-- The induced DG algebra morphism is the push-forward of chains along `φ`. -/
theorem cubicalChainDGAlgHom_apply (φ : G →ₜ* G') (a : normalizedCubicalChainAlgebra G R) :
    cubicalChainDGAlgHom R φ a = cubicalChainSumMap R φ.toContinuousMap a :=
  LinearMap.congr_fun (cubicalChainAlgHom_toLinearMap φ) a

/-- The induced DG algebra morphism sends the point chain `[g]` to `[φ g]`. -/
@[simp]
theorem cubicalChainDGAlgHom_cubicalChainPoint (φ : G →ₜ* G') (g : G) :
    cubicalChainDGAlgHom R φ (cubicalChainPoint G R g) = cubicalChainPoint G' R (φ g) := by
  rw [cubicalChainDGAlgHom_apply, cubicalChainSumMap_cubicalChainPoint,
    ContinuousMonoidHom.coe_toContinuousMap]

/-- Two DG algebra morphisms out of `C^□_*(G; R)` agree if they agree on chains of each
dimension. -/
theorem cubicalChain_dgAlgHom_ext {B : Type*} [Ring B] [Algebra R B] {ℬ : ℤ → Submodule R B}
    [GradedAlgebra ℬ] {dB : B →ₗ[R] B} {hB : IsDGAlgebra ℬ dB}
    {f g : DGAlgHom (cubicalChain_isDGAlgebra G R) hB}
    (h : ∀ n y, f (cubicalChainLof G R n y) = g (cubicalChainLof G R n y)) : f = g :=
  DGAlgHom.ext fun a ↦ by
    induction a using DirectSum.induction_on with
    | zero => simp
    | of n y =>
      rw [← DirectSum.lof_eq_of R]
      exact h n y
    | add a b ha hb => rw [map_add, map_add, ha, hb]

/-- The identity homomorphism induces the identity. -/
@[simp]
theorem cubicalChainDGAlgHom_id :
    cubicalChainDGAlgHom R (ContinuousMonoidHom.id G) =
      DGAlgHom.id (cubicalChain_isDGAlgebra G R) :=
  cubicalChain_dgAlgHom_ext fun n y ↦ by
    rw [cubicalChainDGAlgHom_lof, DGAlgHom.id_apply]
    congr 1
    exact LinearMap.congr_fun (map_id R n) y

/-- The induced morphism of a composite is the composite of the induced morphisms. -/
theorem cubicalChainDGAlgHom_comp (ψ : G' →ₜ* G'') (φ : G →ₜ* G') :
    cubicalChainDGAlgHom R (ψ.comp φ) =
      (cubicalChainDGAlgHom R ψ).comp (cubicalChainDGAlgHom R φ) :=
  cubicalChain_dgAlgHom_ext fun n y ↦ by
    rw [DGAlgHom.comp_apply, cubicalChainDGAlgHom_lof, cubicalChainDGAlgHom_lof,
      cubicalChainDGAlgHom_lof, ← LinearMap.comp_apply (NormalizedCubicalChain.map R _ n),
      ← NormalizedCubicalChain.map_comp]
    rfl

end Hom

section Augmentation

variable (G R) in
/-- The augmentation on the chains of dimension `n`: the augmentation of `0`-chains, and zero in
positive dimension. -/
def cubicalChainAugmentLof (n : ℕ) : NormalizedCubicalChain G R n →ₗ[R] R :=
  if h : n = 0 then augment G R ∘ₗ cast R h else 0

omit [Monoid G] [ContinuousMul G] in
/-- The augmentation on `0`-chains. -/
@[simp]
theorem cubicalChainAugmentLof_zero (y : NormalizedCubicalChain G R 0) :
    cubicalChainAugmentLof G R 0 y = augment G R y := by
  simp [cubicalChainAugmentLof, cast_rfl]

omit [Monoid G] [ContinuousMul G] in
/-- The augmentation vanishes on chains of positive dimension. -/
theorem cubicalChainAugmentLof_of_ne_zero {n : ℕ} (hn : n ≠ 0)
    (y : NormalizedCubicalChain G R n) : cubicalChainAugmentLof G R n y = 0 := by
  simp [cubicalChainAugmentLof, hn]

variable (G R) in
/-- The augmentation `C^□_*(G; R) → R` as an algebra homomorphism. -/
def cubicalChainAugmentAlgHom : normalizedCubicalChainAlgebra G R →ₐ[R] R :=
  DirectSum.toAlgebra R _ (cubicalChainAugmentLof G R)
    (by rw [gOne_one, cubicalChainAugmentLof_zero, augment_one])
    (fun {i j} a b ↦ by
      rw [gMul_mul]
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · rcases Nat.eq_zero_or_pos j with rfl | hj
        · rw [cubicalChainAugmentLof_zero a, cubicalChainAugmentLof_zero b, ← augment_mul]
          exact cubicalChainAugmentLof_zero _
        · rw [cubicalChainAugmentLof_of_ne_zero (show 0 + j ≠ 0 by omega),
            cubicalChainAugmentLof_of_ne_zero (show j ≠ 0 by omega) b, mul_zero]
      · rw [cubicalChainAugmentLof_of_ne_zero (show i + j ≠ 0 by omega),
          cubicalChainAugmentLof_of_ne_zero (show i ≠ 0 by omega) a, zero_mul])

/-- The augmentation on a chain of dimension `n`. -/
@[simp]
theorem cubicalChainAugmentAlgHom_lof (n : ℕ) (y : NormalizedCubicalChain G R n) :
    cubicalChainAugmentAlgHom G R (cubicalChainLof G R n y) = cubicalChainAugmentLof G R n y := by
  rw [DirectSum.lof_eq_of]
  exact DirectSum.toAddMonoid_of (fun n ↦ (cubicalChainAugmentLof G R n).toAddMonoidHom) n y

/-- The augmentation is concentrated in degree `0`. -/
theorem cubicalChainAugmentAlgHom_mem {i : ℤ} {a : normalizedCubicalChainAlgebra G R}
    (ha : a ∈ cubicalChainGrading G R i) :
    cubicalChainAugmentAlgHom G R a ∈ trivialGrading R R i := by
  rcases (mem_cubicalChainGrading_iff G R).1 ha with rfl | ⟨n, y, hn, rfl⟩
  · rw [map_zero]
    exact zero_mem _
  · rw [cubicalChainAugmentAlgHom_lof, mem_trivialGrading_iff]
    rcases Nat.eq_zero_or_pos n with rfl | hn'
    · left
      omega
    · right
      exact cubicalChainAugmentLof_of_ne_zero (by omega) y

/-- The augmentation vanishes on boundaries. -/
theorem cubicalChainAugmentAlgHom_differential (a : normalizedCubicalChainAlgebra G R) :
    cubicalChainAugmentAlgHom G R (cubicalChainDifferential G R a) = 0 := by
  induction a using DirectSum.induction_on with
  | zero => simp
  | of n y =>
    rw [← DirectSum.lof_eq_of R]
    rcases n with _ | k
    · rw [cubicalChainDifferential_lof_zero, map_zero]
    · rw [cubicalChainDifferential_lof_succ, cubicalChainAugmentAlgHom_lof]
      rcases k with _ | j
      · rw [cubicalChainAugmentLof_zero, ← LinearMap.comp_apply, augment_boundary,
          LinearMap.zero_apply]
      · rw [cubicalChainAugmentLof_of_ne_zero (by omega)]
  | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]

variable (G R) in
/-- The **augmentation of the DG algebra of cubical chains**: the augmentation of `0`-chains,
extended by zero, as a DG algebra morphism to the ground ring. -/
def cubicalChainAugmentation : DGAlgAugmentation (cubicalChain_isDGAlgebra G R) where
  toAlgHom := cubicalChainAugmentAlgHom G R
  map_mem := cubicalChainAugmentAlgHom_mem
  map_d' a := (LinearMap.zero_apply _).trans (cubicalChainAugmentAlgHom_differential a).symm

/-- The augmentation on a chain of dimension `n`. -/
@[simp]
theorem cubicalChainAugmentation_lof (n : ℕ) (y : NormalizedCubicalChain G R n) :
    cubicalChainAugmentation G R (cubicalChainLof G R n y) = cubicalChainAugmentLof G R n y :=
  cubicalChainAugmentAlgHom_lof n y

/-- The augmentation of the algebra of cubical chains is the augmentation of the component of
dimension zero. -/
theorem cubicalChainAugmentation_eq_augment (z : normalizedCubicalChainAlgebra G R) :
    cubicalChainAugmentation G R z = augment G R (z 0) := by
  induction z using DirectSum.induction_on with
  | zero => simp
  | of n y =>
    have h := cubicalChainAugmentation_lof (G := G) (R := R) n y
    rw [DirectSum.lof_eq_of] at h
    rw [h]
    rcases n with _ | i
    · rw [cubicalChainAugmentLof_zero, DirectSum.of_eq_same]
    · rw [cubicalChainAugmentLof_of_ne_zero (Nat.succ_ne_zero i),
        DirectSum.of_eq_of_ne _ _ _ (Nat.succ_ne_zero i).symm, map_zero]
  | add z z' hz hz' => simp [hz, hz']

/-- **Pushing chains forward into `G` preserves the augmentation**: the augmentation of the
push-forward `f_* a` of chains of a space `X` is the augmentation of the `0`-dimensional part of
`a`. -/
@[simp]
theorem cubicalChainAugmentation_cubicalChainSumMap {X : Type*} [TopologicalSpace X] (f : C(X, G))
    (a : normalizedCubicalChainAlgebra X R) :
    cubicalChainAugmentation G R (cubicalChainSumMap R f a) = augment X R (a 0) := by
  rw [cubicalChainAugmentation_eq_augment, cubicalChainSumMap_apply, ← LinearMap.comp_apply,
    augment_map]

/-- The point chain `[g]` has augmentation one. -/
@[simp]
theorem cubicalChainAugmentation_cubicalChainPoint (g : G) :
    cubicalChainAugmentation G R (cubicalChainPoint G R g) = 1 := by
  rw [cubicalChainPoint_def, cubicalChainAugmentation_lof, cubicalChainAugmentLof_zero,
    augment_ofCube]

/-- The morphisms induced by continuous monoid homomorphisms are compatible with the
augmentations. -/
theorem cubicalChainAugmentation_comp_dgAlgHom (φ : G →ₜ* G') :
    (cubicalChainAugmentation G' R).comp (cubicalChainDGAlgHom R φ) =
      cubicalChainAugmentation G R :=
  cubicalChain_dgAlgHom_ext fun n y ↦ by
    rw [DGAlgHom.comp_apply, cubicalChainDGAlgHom_lof, cubicalChainAugmentation_lof,
      cubicalChainAugmentation_lof]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [cubicalChainAugmentLof_zero, cubicalChainAugmentLof_zero, ← LinearMap.comp_apply,
        augment_map]
    · rw [cubicalChainAugmentLof_of_ne_zero (by omega), cubicalChainAugmentLof_of_ne_zero
        (by omega)]

variable (R) in
/-- **The trivial homomorphism induces the augmentation followed by the unit**: pushing chains
forward along the trivial homomorphism `G → G'` sends a `0`-chain to its augmentation times the
unit and kills the chains of positive dimension. -/
@[simp]
theorem cubicalChainDGAlgHom_one :
    cubicalChainDGAlgHom R (1 : G →ₜ* G') =
      (cubicalChain_isDGAlgebra G' R).unitHom.comp (cubicalChainAugmentation G R) :=
  cubicalChain_dgAlgHom_ext fun n y ↦ by
    have hc : (1 : G →ₜ* G').toContinuousMap = ContinuousMap.const G 1 :=
      ContinuousMap.ext fun _ ↦ by simp
    rw [cubicalChainDGAlgHom_lof, DGAlgHom.comp_apply, cubicalChainAugmentation_lof,
      IsDGAlgebra.unitHom_apply, hc]
    rcases n with _ | n
    · simp [cubicalChainAugmentLof_zero, NormalizedCubicalChain.map_const_zero,
        ← cubicalChainPoint_def, Algebra.algebraMap_eq_smul_one]
    · simp [cubicalChainAugmentLof_of_ne_zero n.succ_ne_zero,
        NormalizedCubicalChain.map_const_succ]

end Augmentation

end TauCeti

end
