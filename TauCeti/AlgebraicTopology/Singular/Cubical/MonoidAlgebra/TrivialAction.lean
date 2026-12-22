/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.Action
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.Hom
import TauCeti.AlgebraicTopology.Singular.Cubical.CrossProduct.Assoc
import TauCeti.AlgebraicTopology.Singular.Cubical.TotallyDisconnected

/-!
# Cubical chains on a space acted on trivially

Let a topological monoid `G` act on a space `Y` from the right, and suppose that the action is
trivial: `y · g = y` for all `g` and `y`. The chains `C^□_*(G; R)` then act on the chains
`C^□_*(Y; R)` through the augmentation `ε : C^□_*(G; R) → R`:

`c · a = ε(a) c`

(`TauCeti.op_smul_cubicalChainModule_of_forall_op_smul_eq`). A chain `a` of positive dimension
acts by zero (`TauCeti.NormalizedCubicalChain.act_eq_zero_of_forall_op_smul_eq`): the action map
`Y × G → Y` is the first projection, which factors through `Y × pt`, and a point has no
nondegenerate cubes of positive dimension. A `0`-chain acts by multiplication by its
augmentation (`TauCeti.NormalizedCubicalChain.act_eq_augment_smul_of_forall_op_smul_eq`), since each
point of `G` acts as the identity.

So the DG right module `C^□_*(Y; R)` over `C^□_*(G; R)` is the restriction of the chains of `Y`
along the trivial action `C^□_*(G; R) → R → C^□_*(G; R)` of the augmentation. For the Moore loops
of a space `B` acting on the fibre of a product projection `B × F → B`, this is the DG local
system of the trivial fibration, the chains on `F` acted on trivially.

## Main results

* `TauCeti.NormalizedCubicalChain.act_eq_zero_of_forall_op_smul_eq`: chains of positive dimension
  act by zero.
* `TauCeti.NormalizedCubicalChain.act_eq_augment_smul_of_forall_op_smul_eq`: a `0`-chain acts by its
  augmentation.
* `TauCeti.op_smul_cubicalChainModule_of_forall_op_smul_eq`: every chain acts by its augmentation.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, §7.1.
-/

public section

noncomputable section

open MulOpposite DirectSum

namespace TauCeti

namespace NormalizedCubicalChain

variable {Y G : Type*} [TopologicalSpace Y] [TopologicalSpace G] [SMul Gᵐᵒᵖ Y]
  [ContinuousSMul Gᵐᵒᵖ Y] {R : Type*} [CommRing R]

/-- For a trivial action, the action map `Y × G → Y` is the first projection. -/
theorem actMap_eq_fst_of_forall_op_smul_eq (h : ∀ (g : G) (y : Y), op g • y = y) :
    actMap Y G = ContinuousMap.fst :=
  ContinuousMap.ext fun x ↦ by rw [actMap_apply, h, ContinuousMap.fst_apply]

/-- **Chains of positive dimension act by zero on the chains of a space acted on trivially.** -/
theorem act_eq_zero_of_forall_op_smul_eq (h : ∀ (g : G) (y : Y), op g • y = y) {p q : ℕ}
    (c : NormalizedCubicalChain Y R p) (a : NormalizedCubicalChain G R (q + 1)) :
    act Y G R p (q + 1) c a = 0 := by
  -- the first projection `Y × G → Y` factors through `Y × pt`
  have hfst : actMap Y G = (ContinuousMap.fst : C(Y × Unit, Y)).comp
      ((ContinuousMap.id Y).prodMap (ContinuousMap.const G ())) := by
    rw [actMap_eq_fst_of_forall_op_smul_eq h]
    exact ContinuousMap.ext fun _ ↦ rfl
  rw [act_def, hfst, map_comp, LinearMap.comp_apply, map_crossProduct,
    Subsingleton.elim (map R (ContinuousMap.const G ()) (q + 1) a) 0, map_zero, map_zero]

/-- **A `0`-chain acts by its augmentation on the chains of a space acted on trivially.** -/
theorem act_eq_augment_smul_of_forall_op_smul_eq (h : ∀ (g : G) (y : Y), op g • y = y) {p : ℕ}
    (c : NormalizedCubicalChain Y R p) (a : NormalizedCubicalChain G R 0) :
    act Y G R p 0 c a = augment G R a • c := by
  induction a using induction_on with
  | zero => rw [map_zero, map_zero, zero_smul]
  | add a b ha hb => rw [map_add, map_add, ha, hb, add_smul]
  | smul r a ha => rw [map_smul, map_smul, ha, smul_smul, smul_eq_mul]
  | ofCube τ =>
    rw [augment_ofCube, one_smul, SingularCube.eq_point τ]
    have hid : (actMap Y G).comp ((ContinuousMap.id Y).prodMk
        (ContinuousMap.const Y (τ fun i ↦ i.elim0))) = ContinuousMap.id Y := by
      rw [actMap_eq_fst_of_forall_op_smul_eq h]
      exact ContinuousMap.ext fun _ ↦ rfl
    have hc := crossProduct_point_right (Y := G) R c (τ fun i ↦ i.elim0)
    rw [cast_rfl] at hc
    have hmap := LinearMap.congr_fun (map_comp R (actMap Y G)
      ((ContinuousMap.id Y).prodMk (ContinuousMap.const Y (τ fun i ↦ i.elim0))) p) c
    rw [hid, map_id, LinearMap.id_apply] at hmap
    rw [act_def, hc]
    -- `p + 0` and `p` are the same dimension, so `hmap` applies as stated
    exact hmap.symm

end NormalizedCubicalChain

open NormalizedCubicalChain

variable {Y G : Type*} [TopologicalSpace Y] [Monoid G] [TopologicalSpace G] [ContinuousMul G]
  [MulAction Gᵐᵒᵖ Y] [ContinuousSMul Gᵐᵒᵖ Y] {R : Type*} [CommRing R]

/-- **The chains of a space acted on trivially are acted on through the augmentation**: if
`y · g = y` for all `g` and `y`, a chain `a` of `G` acts on the chains of `Y` as multiplication by
its augmentation `ε(a)`. -/
theorem op_smul_cubicalChainModule_of_forall_op_smul_eq (h : ∀ (g : G) (y : Y), op g • y = y)
    (a : normalizedCubicalChainAlgebra G R) (m : cubicalChainModule Y G R) :
    op a • m = cubicalChainAugmentation G R a • m := by
  induction m using cubicalChainModule.induction_on with
  | add m m' hm hm' => rw [smul_add, smul_add, hm, hm']
  | lof p c =>
    induction a using DirectSum.induction_on with
    | zero => rw [op_zero, zero_smul, map_zero, zero_smul]
    | add a a' ha ha' => rw [op_add, add_smul, ha, ha', map_add, add_smul]
    | of q x =>
      rw [← DirectSum.lof_eq_of R, op_lof_smul_cubicalChainModuleLof,
        cubicalChainAugmentation_lof]
      rcases q with _ | q
      · -- `p + 0` and `p` are the same dimension, so the two module elements agree
        rw [act_eq_augment_smul_of_forall_op_smul_eq h, cubicalChainAugmentLof_zero, map_smul]
        rfl
      · rw [act_eq_zero_of_forall_op_smul_eq h, cubicalChainAugmentLof_of_ne_zero q.succ_ne_zero,
          map_zero, zero_smul]

end TauCeti
