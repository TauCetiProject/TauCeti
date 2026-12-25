/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.BimoduleContinuation.Transpose
public import TauCeti.AlgebraicTopology.DGLocalSystem.LoopAlgebra.Reversal
public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.Bimodule
import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.Augmentation

/-!
# The reversal of the chains of Moore paths

Reversing a Moore path from `a` to `b` gives a Moore path from `b` to `a`, and exchanges
concatenation with loops in front and behind. On cubical chains, together with the signed reversal
of the coordinates, it induces a linear map

`C_*(P_{a→b} B) → C_*(P_{b→a} B)`

(`TauCeti.pathChainReversal`), sending a cube `σ` of dimension `n` to
`(-1) ^ (n choose 2) • (γ ↦ γ.symm) ∘ σ ∘ rev`. It is an involution, it preserves augmentations, and
it is a reversal of DG bimodules over the reversal of loops (`TauCeti.loopChainReversalLinearMap`)
at the two ends: it exchanges the actions of the chains of loops at `a` and at `b`, with the Koszul
sign. So it transposes continuation cocycles through the chains of paths from `a` to `b` to
continuation cocycles through the chains of paths from `b` to `a`
(`TauCeti.BimoduleContinuationCocycle.transpose`).

## Main definitions

* `TauCeti.loopChainReversalLinearMap`: the reversal of loops as a linear endomorphism of
  `C_*(Ω_b B)`.
* `TauCeti.pathChainReversal`: the reversal of paths on cubical chains.

## Main results

* `TauCeti.isReversal_pathChainReversal`: the reversal of paths is a reversal of DG bimodules.
* `TauCeti.pathChainReversal_pathChainReversal`: it is an involution.
* `TauCeti.cubicalChainModuleAugmentation_pathChainReversal`: it preserves augmentations.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 9.
-/

public section

noncomputable section

namespace TauCeti

open MulOpposite NormalizedCubicalChain

namespace NormalizedCubicalChain

variable {G G' Y Y' : Type*} [Monoid G] [TopologicalSpace G] [Monoid G']
  [TopologicalSpace G'] [TopologicalSpace Y] [TopologicalSpace Y']
  {R : Type*} [CommRing R]

/-- **Reversal exchanges a left action with a right action.** Let `f : Y → Y'` and `φ : G → G'` turn
the left action of `G` on `Y` into the right action of `G'` on `Y'`. Then pushing forward along `f`
the signed reversal of `a · c`, for a `p`-chain `a` of `G` and a `q`-chain `c` of `Y`, gives
`(-1) ^ (p * q)` times the product of the reversed push-forwards in the other order. -/
theorem map_reverse_leftAct [MulAction G Y] [ContinuousSMul G Y] [MulAction G'ᵐᵒᵖ Y']
    [ContinuousSMul G'ᵐᵒᵖ Y'] (f : C(Y, Y')) (φ : C(G, G'))
    (hf : ∀ (g : G) (y : Y), f (g • y) = op (φ g) • f y) {p q : ℕ}
    (a : NormalizedCubicalChain G R p) (c : NormalizedCubicalChain Y R q) :
    map R f (p + q) (reverse Y R (p + q) (leftAct G Y R p q a c)) =
      (-1 : R) ^ (p * q) • cast R (Nat.add_comm q p)
        (act Y' G' R q p (map R f q (reverse Y R q c)) (map R φ p (reverse G R p a))) := by
  have key : (f.comp (leftActMap G Y)).comp (Homeomorph.prodComm Y G).toContinuousMap =
      (actMap Y' G').comp (f.prodMap φ) := by
    ext x
    simp [hf]
  rw [leftAct_def, ← map_reverse, map_map, reverse_crossProduct, map_smul, map_map, key, map_comp,
    LinearMap.comp_apply, map_cast, map_crossProduct, act_def, map_cast]

end NormalizedCubicalChain

variable (B : Type*) [TopologicalSpace B] (a b : B) (R : Type*) [CommRing R]

/-- **The reversal of loops as a linear endomorphism** of `C_*(Ω_b B; R)`: the morphism
`TauCeti.loopChainReversal` read out of the graded opposite. -/
def loopChainReversalLinearMap : loopChainAlgebra B b R →ₗ[R] loopChainAlgebra B b R :=
  cubicalChainSumMap R MooreLoopSpace.symmHom.unopContinuousMap ∘ₗ
    cubicalChainSumReverse (MooreLoopSpace B b) R

variable {B a b R}

/-- The linear reversal of loops is `TauCeti.loopChainReversal`, read out of the graded opposite. -/
theorem loopChainReversalLinearMap_apply (x : loopChainAlgebra B b R) :
    loopChainReversalLinearMap B b R x =
      GradedOpposite.unop (cubicalChainInternalGrading (MooreLoopSpace B b) R)
        (loopChainReversal B b R x) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of n c =>
    rw [← DirectSum.lof_eq_of R, loopChainReversal_lof, GradedOpposite.unop_op,
      loopChainReversalLinearMap, LinearMap.comp_apply, cubicalChainSumReverse_lof,
      cubicalChainSumMap_lof]
  | add x y hx hy => rw [map_add, map_add, hx, hy, GradedOpposite.unop_add]

/-- The linear reversal of loops is an involution. -/
@[simp]
theorem loopChainReversalLinearMap_loopChainReversalLinearMap (x : loopChainAlgebra B b R) :
    loopChainReversalLinearMap B b R (loopChainReversalLinearMap B b R x) = x := by
  rw [loopChainReversalLinearMap_apply, loopChainReversalLinearMap_apply,
    unop_loopChainReversal_unop_loopChainReversal]

variable (B a b R) in
/-- **The reversal of paths on cubical chains**: the linear map
`C_*(P_{a→b} B; R) → C_*(P_{b→a} B; R)` sending a cube `σ` of dimension `n` to
`(-1) ^ (n choose 2) • (γ ↦ γ.symm) ∘ σ ∘ rev`, where `rev` reverses the coordinates. -/
def pathChainReversal :
    cubicalChainModule (MoorePathBetween B a b) (MooreLoopSpace B b) R →ₗ[R]
      cubicalChainModule (MoorePathBetween B b a) (MooreLoopSpace B a) R :=
  cubicalChainModuleLinearMap R ⟨MoorePathBetween.symm, MoorePathBetween.continuous_symm⟩ ∘ₗ
    (cubicalChainModuleEquiv (MoorePathBetween B a b) (MooreLoopSpace B b) R).symm.toLinearMap ∘ₗ
      cubicalChainSumReverse (MoorePathBetween B a b) R ∘ₗ
        (cubicalChainModuleEquiv (MoorePathBetween B a b) (MooreLoopSpace B b) R).toLinearMap

/-- The reversal of paths on a chain of dimension `n`: the signed reversal of the coordinates,
followed by the push-forward along the reversal of paths. -/
@[simp]
theorem pathChainReversal_lof (n : ℕ)
    (c : NormalizedCubicalChain (MoorePathBetween B a b) R n) :
    pathChainReversal B a b R (cubicalChainModuleLof _ _ R n c) =
      cubicalChainModuleLof _ _ R n
        (map R ⟨MoorePathBetween.symm, MoorePathBetween.continuous_symm⟩ n
          (reverse (MoorePathBetween B a b) R n c)) := by
  simp [pathChainReversal]

/-- **The reversal of paths is an involution** on cubical chains. -/
@[simp]
theorem pathChainReversal_pathChainReversal
    (x : cubicalChainModule (MoorePathBetween B a b) (MooreLoopSpace B b) R) :
    pathChainReversal B b a R (pathChainReversal B a b R x) = x := by
  have h : (⟨MoorePathBetween.symm, MoorePathBetween.continuous_symm⟩ :
      C(MoorePathBetween B b a, MoorePathBetween B a b)).comp
        ⟨MoorePathBetween.symm, MoorePathBetween.continuous_symm⟩ = ContinuousMap.id _ :=
    ContinuousMap.ext fun γ ↦ γ.symm_symm
  induction x using cubicalChainModule.induction_on with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | lof n c =>
    rw [pathChainReversal_lof, pathChainReversal_lof, ← map_reverse, map_map, h,
      NormalizedCubicalChain.map_id, LinearMap.id_apply, reverse_reverse]

/-- **The reversal of paths preserves the augmentation.** -/
@[simp]
theorem cubicalChainModuleAugmentation_pathChainReversal
    (x : cubicalChainModule (MoorePathBetween B a b) (MooreLoopSpace B b) R) :
    cubicalChainModuleAugmentation _ _ R (pathChainReversal B a b R x) =
      cubicalChainModuleAugmentation _ _ R x := by
  induction x using cubicalChainModule.induction_on with
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | lof n c =>
    rw [pathChainReversal_lof, ← cubicalChainModuleLinearMap_lof (G := MooreLoopSpace B b),
      cubicalChainModuleAugmentation_linearMap]
    cases n with
    | zero => rw [reverse_zero, LinearMap.id_apply]
    | succ k => simp

/-- The linear reversal of loops preserves degrees. -/
theorem loopChainReversalLinearMap_mem {p : ℤ} {x : loopChainAlgebra B b R}
    (hx : x ∈ cubicalChainGrading (MooreLoopSpace B b) R p) :
    loopChainReversalLinearMap B b R x ∈ cubicalChainGrading (MooreLoopSpace B b) R p :=
  cubicalChainSumMap_mem _ (cubicalChainSumReverse_mem hx)

/-- The reversal of paths preserves degrees. -/
theorem pathChainReversal_mem {q : ℤ}
    {x : cubicalChainModule (MoorePathBetween B a b) (MooreLoopSpace B b) R}
    (hx : x ∈ cubicalChainModuleGrading (MoorePathBetween B a b) (MooreLoopSpace B b) R q) :
    pathChainReversal B a b R x ∈
      cubicalChainModuleGrading (MoorePathBetween B b a) (MooreLoopSpace B a) R q := by
  rcases mem_cubicalChainModuleGrading_iff.1 hx with rfl | ⟨n, c, hc, rfl⟩
  · rw [map_zero]
    exact zero_mem _
  · rw [pathChainReversal_lof]
    exact mem_cubicalChainModuleGrading_iff.2 (Or.inr ⟨n, _, hc, rfl⟩)

/-- **The reversal of paths turns loops acting in front into loops acting behind**, with the Koszul
sign. -/
theorem pathChainReversal_smul_of_mem {p q : ℤ} {x : loopChainAlgebra B a R}
    {n : cubicalChainModule (MoorePathBetween B a b) (MooreLoopSpace B b) R}
    (hx : x ∈ cubicalChainGrading (MooreLoopSpace B a) R p)
    (hn : n ∈ cubicalChainModuleGrading (MoorePathBetween B a b) (MooreLoopSpace B b) R q) :
    pathChainReversal B a b R (x • n) =
      (p * q).negOnePow •
        (op (loopChainReversalLinearMap B a R x) • pathChainReversal B a b R n) := by
  rcases (mem_cubicalChainGrading_iff _ R).1 hx with rfl | ⟨k, x, hk, rfl⟩
  · simp
  rcases mem_cubicalChainModuleGrading_iff.1 hn with rfl | ⟨l, c, hl, rfl⟩
  · simp
  obtain rfl : p = -k := by omega
  obtain rfl : q = -l := by omega
  rw [lof_smul_cubicalChainModuleLof, pathChainReversal_lof, pathChainReversal_lof,
    map_reverse_leftAct _ MooreLoopSpace.symmHom.unopContinuousMap
      (fun g y ↦ MoorePathBetween.ext (by simp [MoorePath.symm_trans])), map_smul,
    cubicalChainModuleLof_cast, loopChainReversalLinearMap, LinearMap.comp_apply,
    cubicalChainSumReverse_lof, cubicalChainSumMap_lof, op_lof_smul_cubicalChainModuleLof,
    neg_mul_neg, ← Nat.cast_mul, Units.smul_def, ← Int.cast_smul_eq_zsmul R,
    Int.cast_negOnePow_natCast]

/-- **The reversal of paths turns loops acting behind into loops acting in front**, with the Koszul
sign. -/
theorem pathChainReversal_op_smul_of_mem {p q : ℤ} {x : loopChainAlgebra B b R}
    {n : cubicalChainModule (MoorePathBetween B a b) (MooreLoopSpace B b) R}
    (hx : x ∈ cubicalChainGrading (MooreLoopSpace B b) R p)
    (hn : n ∈ cubicalChainModuleGrading (MoorePathBetween B a b) (MooreLoopSpace B b) R q) :
    pathChainReversal B a b R (op x • n) =
      (p * q).negOnePow • (loopChainReversalLinearMap B b R x • pathChainReversal B a b R n) := by
  -- Reversing the statement for the action in front, at the reversed chains.
  have h := congrArg (pathChainReversal B a b R)
    (pathChainReversal_smul_of_mem (loopChainReversalLinearMap_mem hx) (pathChainReversal_mem hn))
  rw [pathChainReversal_pathChainReversal, loopChainReversalLinearMap_loopChainReversalLinearMap,
    pathChainReversal_pathChainReversal, map_zsmul_unit] at h
  rw [h, smul_smul, Int.units_mul_self, one_smul]

/-- **The reversal of paths is a reversal of DG bimodules** from the chains of the Moore paths from
`a` to `b` to those of the paths from `b` to `a`, over the reversals of the loops at `a` and at `b`:
it is a chain map which exchanges the two actions, with the Koszul sign. -/
theorem isReversal_pathChainReversal :
    DGBimoduleCat.IsReversal (N := pathChainBimodule B a b R) (N' := pathChainBimodule B b a R)
      (loopChainReversalLinearMap B a R) (loopChainReversalLinearMap B b R)
      (pathChainReversal B a b R) where
  map_mem := pathChainReversal_mem
  map_differential x := by
    rw [pathChainBimodule_differential, pathChainBimodule_differential]
    induction x using cubicalChainModule.induction_on with
    | add x y hx hy => simp only [map_add, hx, hy]
    | lof n c =>
      cases n with
      | zero => simp
      | succ k =>
        rw [cubicalChainModuleDifferential_lof_succ, pathChainReversal_lof, pathChainReversal_lof,
          cubicalChainModuleDifferential_lof_succ, ← boundary_reverse, map_boundary_apply]
  map_smul_of_mem := pathChainReversal_smul_of_mem
  map_op_smul_of_mem := pathChainReversal_op_smul_of_mem

end TauCeti

end
