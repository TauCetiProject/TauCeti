/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.Basic
public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.BasepointChange
public import TauCeti.Algebra.Homology.DG.Bimodule.TensorProduct.RestrictScalars

/-!
# Pullback of DG local systems along maps that move the basepoints

A DG local system at a point `a` of a space `B` is a right DG module over `C_*(Ω_a B)`. Tensoring
with the chain bimodule `C_*(P_{a→b} B)` of Moore paths from `a` to `b` moves it to a DG local
system at `b` (`TauCeti.DGLocalSystem.basepointChange`). Together with restriction of scalars
along `C_*(Ωf)`, this gives the pullback of families of DG local systems along maps that do not
preserve the chosen basepoints (`TauCeti.DGLocalSystemFamily.pullbackBasepointChange`).

Changing the basepoint commutes with pullback, up to a natural quasi-isomorphism. For points
`a, b` of `B'` and a DG local system `M` at `f a`, pushing paths forward along `f` gives the map

`f^*M ⊗ C_*(P_{a→b} B') → f^*(M ⊗ C_*(P_{f a→f b} B))`,  `m ⊗ c ↦ m ⊗ f_* c`

of DG local systems at `b` (`TauCeti.DGLocalSystem.changeBasepointPullbackHom`), natural in `M`
(`TauCeti.DGLocalSystem.changeBasepointPullback`). When `a` and `b` are joined by a Moore path, it
is a quasi-isomorphism (`TauCeti.DGLocalSystem.isQuasiIso_changeBasepointPullbackHom`): for a Moore
path `δ` from `a` to `b`, both sides are homotopy retracts of `M` over the ground ring, through `δ`
and its image `f ∘ δ` (`TauCeti.tensorPathChainAct`), compatibly with the map. Without such a path
the source vanishes while the target need not, since `f a` and `f b` may still be joined in `B`.

The chain-level ingredient is the push-forward of path chains along `f`, the map
`TauCeti.cubicalChainModuleLinearMap` induced by `TauCeti.MoorePathBetween.map f`. It is
semilinear for the loops acting in front and behind, through `C_*(Ωf)`
(`TauCeti.cubicalChainModuleLinearMap_moorePathBetweenMap_smul`,
`TauCeti.cubicalChainModuleLinearMap_moorePathBetweenMap_op_smul`), and commutes with appending
the reversal of a path (`TauCeti.pathChainToLoopChain_cubicalChainModuleLinearMap`).

## Main definitions

* `TauCeti.DGLocalSystem.changeBasepointPullback R f a b`: the natural transformation
  `f^*M ⊗ C_*(P_{a→b} B') → f^*(M ⊗ C_*(P_{f a→f b} B))`.

## Main results

* `TauCeti.DGLocalSystem.isQuasiIso_changeBasepointPullbackHom`: changing the basepoint commutes
  with pullback up to quasi-isomorphism.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §1.4.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 2 and 7.
-/

public section

noncomputable section

open CategoryTheory MulOpposite

namespace TauCeti

universe u u' w v

/-! ### Changing the basepoint commutes with pullback -/

namespace DGLocalSystem

open BalancedTensorProduct DGRightModuleCat

variable {B B' : Type u} [TopologicalSpace B] [TopologicalSpace B'] {R : Type w} [CommRing R]
  (f : C(B', B)) {a b : B'} (M : DGLocalSystem.{v} B (f a) R)

/-- **Changing the basepoint commutes with pullback**: for a map `f : B' → B`, points `a, b` of
`B'` and a DG local system `M` at `f a`, the morphism of DG local systems at `b`

`f^*M ⊗ C_*(P_{a→b} B') → f^*(M ⊗ C_*(P_{f a→f b} B))`,  `m ⊗ c ↦ m ⊗ f_* c`,

pushing paths forward along `f`. It is `TauCeti.DGRightModuleCat.tensorRestrictScalarsHom` for the
push-forward of path chains, which is semilinear along `C_*(Ωf)` at both ends. -/
def changeBasepointPullbackHom :
    tensorBimoduleObj ((pullback R f rfl).obj M) (pathChainBimodule B' a b R) ⟶
      (pullback R f (rfl : f b = f b)).obj
        (tensorBimoduleObj M (pathChainBimodule B (f a) (f b) R)) :=
  tensorRestrictScalarsHom (N' := pathChainBimodule B' a b R)
    (N := pathChainBimodule B (f a) (f b) R) (loopChainMap R f rfl) (loopChainMap R f rfl) M
    (cubicalChainModuleLinearMap R (MoorePathBetween.map f))
    (cubicalChainModuleLinearMap_moorePathBetweenMap_smul f)
    (cubicalChainModuleLinearMap_moorePathBetweenMap_op_smul f)
    (fun hc ↦ cubicalChainModuleLinearMap_mem _ hc)
    (cubicalChainModuleDifferential_linearMap _)

variable {f M}

/-- On a pure tensor, `changeBasepointPullbackHom` pushes the path factor forward along `f`:
`m ⊗ c ↦ m ⊗ f_* c`. -/
@[simp]
theorem restrictScalarsEquiv_changeBasepointPullbackHom_tmul (m : (pullback R f rfl).obj M)
    (c : cubicalChainModule (MoorePathBetween B' a b) (MooreLoopSpace B' b) R) :
    restrictScalarsEquiv (loopChainMap R f (rfl : f b = f b))
        (tensorBimoduleObj M (pathChainBimodule B (f a) (f b) R))
        (changeBasepointPullbackHom f M (tmul R (loopChainAlgebra B' a R) m c)) =
      tmul R (loopChainAlgebra B (f a) R) (restrictScalarsEquiv (loopChainMap R f rfl) M m)
        (cubicalChainModuleLinearMap (G' := MooreLoopSpace B (f b)) R
          (MoorePathBetween.map f) c) := by
  rw [changeBasepointPullbackHom]
  exact restrictScalarsEquiv_tensorRestrictScalarsHom_tmul (N' := pathChainBimodule B' a b R)
    (N := pathChainBimodule B (f a) (f b) R) _ _ _ _ _ _
    (fun hc ↦ cubicalChainModuleLinearMap_mem _ hc) _ m c

/-- On a finite sum of pure tensors, `changeBasepointPullbackHom` pushes each path factor forward
along `f`: `Σ_x m x ⊗ c x ↦ Σ_x m x ⊗ f_* (c x)`. -/
theorem restrictScalarsEquiv_changeBasepointPullbackHom_sum {Q : Type*} [Fintype Q]
    (m : Q → (pullback R f rfl).obj M)
    (c : Q → cubicalChainModule (MoorePathBetween B' a b) (MooreLoopSpace B' b) R) :
    restrictScalarsEquiv (loopChainMap R f (rfl : f b = f b))
        (tensorBimoduleObj M (pathChainBimodule B (f a) (f b) R))
        (changeBasepointPullbackHom f M
          (∑ x, tmul R (loopChainAlgebra B' a R) (m x) (c x) :
            tensorBimoduleObj ((pullback R f rfl).obj M) (pathChainBimodule B' a b R))) =
      ∑ x, tmul R (loopChainAlgebra B (f a) R)
        (restrictScalarsEquiv (loopChainMap R f rfl) M (m x))
        (cubicalChainModuleLinearMap (G' := MooreLoopSpace B (f b)) R (MoorePathBetween.map f)
          (c x)) := by
  -- Additivity of the morphism is read through the underlying modules, whose instances are found.
  refine (congrArg _ (map_sum
    (forgetToModuleCat.map (changeBasepointPullbackHom f M)).hom _ _)).trans ?_
  exact (map_sum _ _ _).trans (Finset.sum_congr rfl fun x _ ↦
    restrictScalarsEquiv_changeBasepointPullbackHom_tmul _ _)

variable (f M) in
/-- `changeBasepointPullbackHom` is natural in the DG local system. -/
theorem changeBasepointPullbackHom_naturality {N : DGLocalSystem.{v} B (f a) R} (g : M ⟶ N) :
    tensorBimoduleMap ((pullback R f rfl).map g) (𝟙 (pathChainBimodule B' a b R)) ≫
        changeBasepointPullbackHom f N =
      changeBasepointPullbackHom f M ≫
        (pullback R f (rfl : f b = f b)).map
          (tensorBimoduleMap g (𝟙 (pathChainBimodule B (f a) (f b) R))) := by
  rw [changeBasepointPullbackHom, changeBasepointPullbackHom]
  exact tensorRestrictScalarsHom_naturality (N' := pathChainBimodule B' a b R)
    (N := pathChainBimodule B (f a) (f b) R) _ _ _ _ _
    (fun hc ↦ cubicalChainModuleLinearMap_mem _ hc) _ g

variable (R f a b) in
/-- **Changing the basepoint commutes with pullback**, as a natural transformation
`f^*(-) ⊗ C_*(P_{a→b} B') ⟶ f^*((-) ⊗ C_*(P_{f a→f b} B))` with components
`TauCeti.DGLocalSystem.changeBasepointPullbackHom`. -/
def changeBasepointPullback :
    pullback.{v} R f (rfl : f a = f a) ⋙ basepointChange R a b ⟶
      basepointChange R (f a) (f b) ⋙ pullback R f (rfl : f b = f b) where
  app M := changeBasepointPullbackHom f M
  naturality _ _ g := changeBasepointPullbackHom_naturality f _ g

@[simp]
theorem changeBasepointPullback_app :
    (changeBasepointPullback R f a b).app M = changeBasepointPullbackHom f M :=
  (rfl)

/-- `changeBasepointPullbackHom` is compatible with the retractions `m ⊗ c ↦ m · ρ(c)` of both
sides onto `M`, through a path `δ` and its image. -/
private theorem tensorPathChainAct_changeBasepointPullbackHom (δ : MoorePathBetween B' a b)
    (x : tensorBimoduleObj ((pullback R f rfl).obj M) (pathChainBimodule B' a b R)) :
    tensorPathChainAct M (MoorePathBetween.map f δ)
        (restrictScalarsEquiv (loopChainMap R f (rfl : f b = f b))
          (tensorBimoduleObj M (pathChainBimodule B (f a) (f b) R))
          (changeBasepointPullbackHom f M x)) =
      restrictScalarsEquiv (loopChainMap R f rfl) M
        (tensorPathChainAct ((pullback R f rfl).obj M) δ x) := by
  induction x using BalancedTensorProduct.induction_on with
  | ha x x' hx hx' => simp only [map_add, hx, hx']
  | ht m c =>
    -- Both sides are `m · ρ(f_* c)`, where `ρ` appends the reversal of `f ∘ δ`: on the left after
    -- computing `e (φ (m ⊗ c)) = m ⊗ f_* c`, on the right by `ρ_{f ∘ δ} ∘ f_* = C_*(Ωf) ∘ ρ_δ`
    -- (`pathChainToLoopChain_cubicalChainModuleLinearMap`) and the restricted action.
    rw [restrictScalarsEquiv_changeBasepointPullbackHom_tmul, tensorPathChainAct_tmul,
      pathChainToLoopChain_cubicalChainModuleLinearMap, tensorPathChainAct_tmul,
      restrictScalarsEquiv_smul, unop_op]

/-- `changeBasepointPullbackHom` is compatible with the sections `m ↦ m ⊗ [δ]` of both sides,
through a path `δ` and its image. -/
private theorem changeBasepointPullbackHom_tensorPathChainPoint (δ : MoorePathBetween B' a b)
    (m : M) :
    changeBasepointPullbackHom f M (tensorPathChainPoint ((pullback R f rfl).obj M) δ
        ((restrictScalarsEquiv (loopChainMap R f rfl) M).symm m)) =
      (restrictScalarsEquiv (loopChainMap R f (rfl : f b = f b))
          (tensorBimoduleObj M (pathChainBimodule B (f a) (f b) R))).symm
        (tensorPathChainPoint M (MoorePathBetween.map f δ) m) :=
  -- Both sides are `m ⊗ [f ∘ δ]` after restriction: on the left `e (φ (e⁻¹ m ⊗ [δ])) = m ⊗ f_* [δ]`
  -- and `f_* [δ] = [f ∘ δ]` (`cubicalChainModuleLinearMap_pathChainPoint`). The first two steps
  -- are terms: rewriting with them is close to the heartbeat limit.
  (LinearEquiv.eq_symm_apply _).mpr <|
    (congrArg (fun x ↦ restrictScalarsEquiv (loopChainMap R f (rfl : f b = f b))
      (tensorBimoduleObj M (pathChainBimodule B (f a) (f b) R)) (changeBasepointPullbackHom f M x))
      (tensorPathChainPoint_apply _ δ _)).trans <|
    (restrictScalarsEquiv_changeBasepointPullbackHom_tmul _ _).trans <| by
      rw [LinearEquiv.apply_symm_apply, cubicalChainModuleLinearMap_pathChainPoint,
        tensorPathChainPoint_apply]

variable (f M) in
/-- **Changing the basepoint commutes with pullback up to quasi-isomorphism**: if `a` and `b` are
joined by a Moore path, the morphism `f^*M ⊗ C_*(P_{a→b} B') → f^*(M ⊗ C_*(P_{f a→f b} B))` is a
quasi-isomorphism. Both sides are homotopy retracts of `M` over the ground ring, through a Moore
path `δ` from `a` to `b` and its image `f ∘ δ`, compatibly with the morphism. The hypothesis
cannot be dropped: without a path from `a` to `b` the source vanishes, while the target need
not. -/
theorem isQuasiIso_changeBasepointPullbackHom (h : Nonempty (MoorePathBetween B' a b)) :
    IsQuasiIso (changeBasepointPullbackHom (b := b) f M) := by
  obtain ⟨δ⟩ := h
  let e := restrictScalarsEquiv (loopChainMap R f (rfl : f a = f a)) M
  let e' := restrictScalarsEquiv (loopChainMap R f (rfl : f b = f b))
    (tensorBimoduleObj M (pathChainBimodule B (f a) (f b) R))
  let N := (pullback R f (rfl : f a = f a)).obj M
  let δ' := MoorePathBetween.map f δ
  -- Instance search does not see the structures of a tensor product through its carrier.
  let := (tensorBimoduleObj N (pathChainBimodule B' a b R)).moduleOp
  let := (tensorBimoduleObj N (pathChainBimodule B' a b R)).scalarTower
  let := (tensorBimoduleObj N (pathChainBimodule B' a b R)).gradedSMul
  let := ((pullback R f (rfl : f b = f b)).obj
    (tensorBimoduleObj M (pathChainBimodule B (f a) (f b) R))).gradedSMul
  -- The target is the restriction of `M ⊗ C_*(P_{f a→f b} B)`, a homotopy retract of `M`
  -- through `f ∘ δ`; restriction carries this retract data along `e'`.
  obtain ⟨hiN, hrN, hKN⟩ := restrictScalars_homotopyRetract (loopChainMap R f (rfl : f b = f b))
    (tensorBimoduleObj M (pathChainBimodule B (f a) (f b) R)) (differential_tensorPathChainAct δ')
    (differential_tensorPathChainPoint δ') (tensorPathChainPoint_tensorPathChainAct δ')
  -- The source `N ⊗ C_*(P_{a→b} B')` is a homotopy retract of `N`, hence of `M` through `e`.
  refine DGRightModuleHom.isQuasiIso_of_homotopyRetract (changeBasepointPullbackHom f M)
    (dM₀ := M.differential) (dN₀ := M.differential) LinearMap.id
    (fun x y _ hxy ↦ ⟨y, 0, hxy.symm, by rw [map_zero, add_zero, LinearMap.id_apply]⟩)
    (e.toLinearMap ∘ₗ tensorPathChainAct N δ) (tensorPathChainPoint N δ ∘ₗ e.symm.toLinearMap)
    (tensorPathChainHomotopy N δ)
    (tensorPathChainAct M δ' ∘ₗ e'.toLinearMap) (e'.symm.toLinearMap ∘ₗ tensorPathChainPoint M δ')
    (e'.symm.toLinearMap ∘ₗ tensorPathChainHomotopy M δ' ∘ₗ e'.toLinearMap)
    (fun x ↦ ?_) (fun x ↦ ?_) hiN hrN (fun x ↦ ?_) hKN
    (tensorPathChainAct_changeBasepointPullbackHom δ)
    (changeBasepointPullbackHom_tensorPathChainPoint δ)
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      ← differential_tensorPathChainAct, restrictScalarsEquiv_differential]
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      differential_tensorPathChainPoint, restrictScalarsEquiv_symm_differential]
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
    exact tensorPathChainPoint_tensorPathChainAct δ x

end DGLocalSystem

end TauCeti

end
