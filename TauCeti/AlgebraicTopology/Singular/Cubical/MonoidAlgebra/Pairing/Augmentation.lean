/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Module.Right.Restriction.Functor
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.Augmentation
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.CoefficientPairing

import TauCeti.Algebra.Homology.DG.Module.Augmentation

/-!
# The augmentation of a pairing of cubical chains

A map `f : X × Y → Z` pairs the cubical chains of `X` and `Y` into those of `Z`, by the
push-forward of the cross product (`TauCeti.cubicalChainPairing`). The augmentation
`TauCeti.cubicalChainModuleAugmentation`, which counts the points of a `0`-chain with their
coefficients and vanishes in positive dimensions, is multiplicative for these pairings. For the
concatenation of paths this says that the augmentation of a product of path chains is the product of
the augmentations.

For a right action of a topological monoid `G` on `X`, this makes the augmentation of the chains of
`X` a morphism of differential graded modules over the chains of `G`, to the ground ring on which
these act through their own augmentation (`TauCeti.cubicalChainModuleAugmentationHom`). It is a
quasi-isomorphism when `X` is contractible.

## Main definitions

* `TauCeti.cubicalChainModuleAugmentationHom`: the augmentation of the chains of a space with a
  right action of `G`, as a morphism of differential graded modules to the ground ring.

## Main results

* `TauCeti.cubicalChainModuleAugmentation_cubicalChainPairing`: `ε(f_*(a × b)) = ε(a) ε(b)`.
* `TauCeti.augment_cubicalChainSumPairing_apply_zero`: the same on the direct sums of the chains of
  all dimensions, for the augmentations of the components of dimension zero.
* `TauCeti.cubicalChainModuleAugmentation_op_smul`: `ε(m · a) = ε(m) ε(a)` for a right action.
* `TauCeti.cubicalChainModuleAugmentation_sum_op_smul_of_augmentation_eq_one_apply`: the
  augmentation of a combination, for a right action, of chains whose augmentations form a row of
  the identity matrix.
* `TauCeti.cubicalChainModuleAugmentation_coefficientPairing`: the augmentation of the pairing of a
  finitely supported coefficient vector with a family of chains.
* `TauCeti.cubicalChainPairing_comp_snd`, `TauCeti.coefficientPairing_comp_snd`: the pairings along
  a map `(x, y) ↦ q y` only see the augmentations of the chains of `X`.
* `TauCeti.isQuasiIso_cubicalChainModuleAugmentationHom`: the augmentation is a quasi-isomorphism
  for a contractible space.

## References

* W. S. Massey, *Singular Homology Theory*, GTM 70, Springer, 1980, Chapter VII.
-/

public section

namespace TauCeti

open MulOpposite NormalizedCubicalChain

variable {X Y Z H K : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {R : Type*} [CommRing R]

/-- **The augmentation is multiplicative for the pairings of cubical chains**: for a map
`f : X × Y → Z`, the augmentation of the push-forward of the cross product of two chains is the
product of their augmentations. -/
@[simp]
theorem cubicalChainModuleAugmentation_cubicalChainPairing (f : C(X × Y, Z))
    (a : cubicalChainModule X H R) (b : cubicalChainModule Y K R) :
    cubicalChainModuleAugmentation Z K R (cubicalChainPairing H K R f a b) =
      cubicalChainModuleAugmentation X H R a * cubicalChainModuleAugmentation Y K R b := by
  induction a using cubicalChainModule.induction_on with
  | add a a' ha ha' => simp only [map_add, LinearMap.add_apply, ha, ha', add_mul]
  | lof p c =>
    induction b using cubicalChainModule.induction_on with
    | add b b' hb hb' => simp only [map_add, hb, hb', mul_add]
    | lof q c' =>
      rw [cubicalChainPairing_lof_lof, cubicalChainModuleAugmentation_lof,
        cubicalChainModuleAugmentation_lof, cubicalChainModuleAugmentation_lof]
      rcases p with _ | p
      · rcases q with _ | q
        · rw [cubicalChainAugmentLof_zero, cubicalChainAugmentLof_zero, cubicalChainAugmentLof_zero,
            ← augment_crossProduct]
          exact LinearMap.congr_fun (augment_map R f) _
        · rw [cubicalChainAugmentLof_of_ne_zero (Nat.succ_ne_zero q),
            cubicalChainAugmentLof_of_ne_zero (by omega), mul_zero]
      · rw [cubicalChainAugmentLof_of_ne_zero (Nat.succ_ne_zero p),
          cubicalChainAugmentLof_of_ne_zero (by omega), zero_mul]

/-- **The augmentation of a pairing is the product of the augmentations**, read on the components of
dimension zero of the direct sums of chains. -/
@[simp]
theorem augment_cubicalChainSumPairing_apply_zero (f : C(X × Y, Z))
    (a : normalizedCubicalChainAlgebra X R) (b : normalizedCubicalChainAlgebra Y R) :
    augment Z R (cubicalChainSumPairing R f a b 0) = augment X R (a 0) * augment Y R (b 0) := by
  have h := cubicalChainModuleAugmentation_cubicalChainPairing (H := Unit) (K := Unit) f
    ((cubicalChainModuleEquiv X Unit R).symm a) ((cubicalChainModuleEquiv Y Unit R).symm b)
  rwa [cubicalChainModuleAugmentation_symm_cubicalChainModuleEquiv_eq_augment,
    cubicalChainModuleAugmentation_symm_cubicalChainModuleEquiv_eq_augment,
    ← (cubicalChainModuleEquiv Z Unit R).symm_apply_apply (cubicalChainPairing _ _ _ _ _ _),
    cubicalChainModuleAugmentation_symm_cubicalChainModuleEquiv_eq_augment,
    ← cubicalChainSumPairing_apply] at h

/-- **The augmentation is linear over the augmentation of the chain algebra**, for the right action
of the chains of `G`: `ε (m · a) = ε(m) ε(a)`. The left action is
`TauCeti.cubicalChainModuleAugmentation_smul`. -/
theorem cubicalChainModuleAugmentation_op_smul {G : Type*} [Monoid G] [TopologicalSpace G]
    [ContinuousMul G] [MulAction Gᵐᵒᵖ Y] [ContinuousSMul Gᵐᵒᵖ Y]
    (a : normalizedCubicalChainAlgebra G R) (m : cubicalChainModule Y G R) :
    cubicalChainModuleAugmentation Y G R (op a • m) =
      cubicalChainModuleAugmentation Y G R m * cubicalChainAugmentation G R a := by
  have h := op_cubicalChainModuleEquiv_smul_eq_cubicalChainPairing
    ((cubicalChainModuleEquiv G G R).symm a) m
  rw [LinearEquiv.apply_symm_apply] at h
  rw [h, cubicalChainModuleAugmentation_cubicalChainPairing,
    cubicalChainModuleAugmentation_symm_cubicalChainModuleEquiv]

/-- If the augmentations of the chains `σ z` form the row `x` of the identity matrix, the
augmentation of `Σ_z σ z • u z`, for the right action of the chains of `G`, is that of `u x`. The
left action is `TauCeti.cubicalChainModuleAugmentation_sum_smul_of_augmentation_eq_one_apply`. -/
theorem cubicalChainModuleAugmentation_sum_op_smul_of_augmentation_eq_one_apply {G : Type*}
    [Monoid G] [TopologicalSpace G] [ContinuousMul G] [MulAction Gᵐᵒᵖ Y] [ContinuousSMul Gᵐᵒᵖ Y]
    {Q : Type*} [Fintype Q] [DecidableEq Q] (u : Q → normalizedCubicalChainAlgebra G R)
    (σ : Q → cubicalChainModule Y G R) (x : Q)
    (hσ : ∀ z, cubicalChainModuleAugmentation Y G R (σ z) = (1 : Matrix Q Q R) x z) :
    cubicalChainModuleAugmentation Y G R (∑ z, op (u z) • σ z) =
      cubicalChainAugmentation G R (u x) := by
  simp [cubicalChainModuleAugmentation_op_smul, hσ, Matrix.one_apply]

/-- **The augmentation of the pairing of a coefficient vector** `u` with a family of chains `c` is
the sum of the products of the augmentations. -/
theorem cubicalChainModuleAugmentation_coefficientPairing {P : Type*}
    (c : P → cubicalChainModule Y K R) (f : C(X × Y, Z)) (u : P →₀ cubicalChainModule X H R) :
    cubicalChainModuleAugmentation Z K R (coefficientPairing c f u) =
      u.sum fun x σ ↦ cubicalChainModuleAugmentation X H R σ *
        cubicalChainModuleAugmentation Y K R (c x) := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u u' hu hu' =>
    rw [map_add, map_add, hu, hu', Finsupp.sum_add_index' (by simp) (by simp [add_mul])]
  | single x σ => simp

/-! ### Pairings along a map forgetting the first factor -/

/-- **The pairing along a map forgetting the first factor** only sees the augmentation of the first
chain: `(q ∘ pr₂)_*(σ × c) = ε(σ) q_* c`. The part of `σ` of positive dimension contributes
degenerate cubes. -/
@[simp]
theorem cubicalChainPairing_comp_snd (q : C(Y, Z)) (σ : cubicalChainModule X H R)
    (c : cubicalChainModule Y K R) :
    cubicalChainPairing H K R (q.comp ContinuousMap.snd) σ c =
      cubicalChainModuleAugmentation X H R σ • cubicalChainModuleLinearMap R q c := by
  have h := cubicalChainPairing_cubicalChainModuleLinearMap_left (H := Unit) (H' := H)
    (q.comp (ContinuousMap.snd : C(Unit × Y, Y))) (ContinuousMap.const X ()) σ c
  rw [cubicalChainModuleLinearMap_const, map_smul, LinearMap.smul_apply,
    cubicalChainModulePoint_def, cubicalChainPairing_lof_point_left] at h
  -- Both the constant map on the first factor and the inclusion at its point are forgotten.
  have h₁ : (q.comp ContinuousMap.snd).comp ((ContinuousMap.const X ()).prodMap (.id Y)) =
      q.comp ContinuousMap.snd := by ext; simp
  have h₂ : (q.comp ContinuousMap.snd).comp ((ContinuousMap.const Y ()).prodMk (.id Y)) = q := by
    ext; simp
  rw [h₁, h₂] at h
  exact h.symm

/-- **The pairing along the second projection** only sees the augmentation of the first chain:
`(pr₂)_*(σ × c) = ε(σ) c`. This is `TauCeti.cubicalChainPairing_comp_snd` for the identity, stated
separately because `simp` rewrites `(ContinuousMap.id _).comp ContinuousMap.snd` to
`ContinuousMap.snd`. -/
@[simp]
theorem cubicalChainPairing_snd (σ : cubicalChainModule X H R) (c : cubicalChainModule Y K R) :
    cubicalChainPairing H K R ContinuousMap.snd σ c =
      cubicalChainModuleAugmentation X H R σ • c := by
  rw [← ContinuousMap.id_comp ContinuousMap.snd, cubicalChainPairing_comp_snd,
    cubicalChainModuleLinearMap_id, LinearMap.id_apply]

/-- The pairing of a coefficient vector `u` with a family of chains `c`, along a map forgetting the
space of coefficients, is the combination of the push-forwards of the chains with the augmentations
of the coefficients. -/
theorem coefficientPairing_comp_snd {P : Type*} (c : P → cubicalChainModule Y K R) (q : C(Y, Z))
    (u : P →₀ cubicalChainModule X H R) :
    coefficientPairing c (q.comp ContinuousMap.snd) u =
      u.sum fun x σ ↦ cubicalChainModuleAugmentation X H R σ •
        cubicalChainModuleLinearMap R q (c x) := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u u' hu hu' =>
    rw [map_add, hu, hu', Finsupp.sum_add_index' (by simp) (by simp [add_smul])]
  | single x σ => simp

/-! ### The augmentation of the chains as a morphism of coefficients -/

section AugmentationHom

universe u

variable (X : Type u) [TopologicalSpace X] (G : Type*) [Monoid G] [TopologicalSpace G]
  [ContinuousMul G] [MulAction Gᵐᵒᵖ X] [ContinuousSMul Gᵐᵒᵖ X] (R : Type u) [CommRing R]

/-- **The augmentation of the chains of a space with a right action of `G`**, as a morphism of
differential graded right modules over the chains of `G`, to the ground ring on which these act
through their own augmentation. -/
noncomputable def cubicalChainModuleAugmentationHom :
    cubicalChainModuleDG X G R ⟶
      (DGRightModuleCat.restrictScalars (cubicalChainAugmentation G R)).obj
        (.of (isDGAlgebra_trivialGrading R).isDGRightModule) :=
  DGRightModuleCat.restrictScalarsHomMk _ (cubicalChainModuleAugmentation X G R)
    cubicalChainModuleAugmentation_op_smul
    (fun _ _ ↦ cubicalChainModuleAugmentation_mem)
    cubicalChainModuleAugmentation_differential

variable {X G R}

/-- The morphism `cubicalChainModuleAugmentationHom` is the augmentation on underlying elements. -/
@[simp]
theorem restrictScalarsEquiv_cubicalChainModuleAugmentationHom_apply
    (σ : cubicalChainModule X G R) :
    DGRightModuleCat.restrictScalarsEquiv (cubicalChainAugmentation G R)
        (.of (isDGAlgebra_trivialGrading R).isDGRightModule)
        (cubicalChainModuleAugmentationHom X G R σ) = cubicalChainModuleAugmentation X G R σ :=
  DGRightModuleCat.restrictScalarsEquiv_restrictScalarsHomMk_apply ..

variable (X G R) in
/-- **The chains of a contractible space are quasi-isomorphic to the ground ring**, as modules over
the chains of a topological monoid acting on it. -/
theorem isQuasiIso_cubicalChainModuleAugmentationHom [ContractibleSpace X] :
    DGRightModuleCat.IsQuasiIso (cubicalChainModuleAugmentationHom X G R) := by
  refine (DGRightModuleCat.isQuasiIso_restrictScalarsHomMk_iff _ _ _ _ _).2 fun σ r hσ hr ↦ ?_
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  -- The augmentation is a comparison of acyclic augmented complexes, from the chains of `X` to the
  -- ground ring with zero differential, and a point chain is a cycle of augmentation `1`.
  exact exists_differential_eq_and_add_eq_of_augmentation (dN := 0) (εN := .id)
    cubicalChainModuleAugmentation_differential (fun _ ↦ rfl) (fun _ ↦ rfl)
    (cubicalChainModuleDifferential_cubicalChainModulePoint x₀)
    (cubicalChainModuleAugmentation_cubicalChainModulePoint x₀)
    exists_cubicalChainModuleDifferential_eq_of_augmentation_eq_zero
    (fun _ h ↦ ⟨0, h.symm⟩) hσ hr

end AugmentationHom

end TauCeti
