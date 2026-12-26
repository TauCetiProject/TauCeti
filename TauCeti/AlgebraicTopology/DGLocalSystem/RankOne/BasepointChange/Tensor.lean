/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.Family.Pullback
public import TauCeti.AlgebraicTopology.DGLocalSystem.RankOne.BasepointChange
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.Twist.Module

/-!
# Changing the basepoint commutes with tensoring by a rank-one local system

Let `a` and `b` be points of a space `B`. A DG local system `𝓕` at `a` is moved to `b` by tensoring
with the chain bimodule `C_*(P_{a→b} B)` of Moore paths from `a` to `b`
(`TauCeti.DGLocalSystem.basepointChange`), and a rank-one local system `L` at `a` is moved to a
rank-one local system `L'` at `b` along a Moore path `δ` from `a` to `b`
(`TauCeti.RankOneLocalSystem.changeBasepoint`). This file compares the two through the tensor
product `𝓕 ⊗ L` (`TauCeti.RankOneLocalSystem.tensor`): it gives an isomorphism

`(𝓕 ⊗ L) ⊗ C_*(P_{a→b} B) ≅ (𝓕 ⊗ C_*(P_{a→b} B)) ⊗ L'`,  `m ⊗ c ↦ m ⊗ φ c`,

natural in `𝓕` (`TauCeti.RankOneLocalSystem.tensorBasepointChangeIso`).

Here `φ` scales a cube `σ` of paths by the holonomy of `L` along its origin `σ 0`, relative to `δ`
(`TauCeti.RankOneLocalSystem.pathTwist`). Since the holonomy is multiplicative for the loops acting
in front and behind, `φ` is semilinear for both actions, through the twists `Φ^L` and `Φ^{L'}` of
the loop algebras: the first makes the map well defined on the tensor product over `C_*(Ω_a B)`, and
the second makes it linear over `C_*(Ω_b B)`. Its inverse is given by the holonomy of `L⁻¹`.

The isomorphism is compatible with pullbacks. Let `g : B' → B` be a map, `δ` a path from `x₀` to
`x₁` in `B'`, and `N ⊗ L₀ = g^* L₁` for rank-one local systems `L₀` and `N` at `x₀` and `L₁` at
`g x₀`. The holonomies along a path `p` satisfy the same relation,
`h_N(p) h_{L₀}(p) = h_{L₁}(g ∘ p)`, so the comparison

`g^* 𝓕 ⊗ C_*(P_{x₀→x₁} B') → g^* (𝓕 ⊗ C_*(P_{g x₀→g x₁} B))`

which pushes paths forward (`TauCeti.DGLocalSystem.changeBasepointPullbackHom`) intertwines the
isomorphisms for `L₁` and for `L₀` and `N`
(`TauCeti.RankOneLocalSystem.changeBasepointPullbackHom_comp_tensorBasepointChangeIso`).

## Main definitions

* `TauCeti.RankOneLocalSystem.pathTwist L δ`: the twist of path chains by the holonomy of `L`.
* `TauCeti.RankOneLocalSystem.tensorBasepointChangeIso δ L hL`: the isomorphism
  `(𝓕 ⊗ L) ⊗ C_*(P_{a→b} B) ≅ (𝓕 ⊗ C_*(P_{a→b} B)) ⊗ L'`.

## Main results

* `TauCeti.RankOneLocalSystem.pathTwist_smul`, `TauCeti.RankOneLocalSystem.pathTwist_op_smul`: the
  twist of path chains is semilinear for the loops acting in front and behind.
* `TauCeti.RankOneLocalSystem.changeBasepointPullbackHom_comp_tensorBasepointChangeIso`: the
  isomorphism is compatible with pullbacks.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §§1.4 and 2.3.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, §7.1 and Chapter 12.
-/

public section

noncomputable section

open CategoryTheory MulOpposite

namespace TauCeti

universe u w v

namespace RankOneLocalSystem

variable {B : Type u} [TopologicalSpace B] {a b : B} {R : Type w} [CommRing R]

/-! ### Twisting path chains by the holonomy -/

section PathTwist

variable (L L' : RankOneLocalSystem B a R) (δ : MoorePathBetween B a b)

/-- The **twist of the chains of paths from `a` to `b` by the holonomy** of a rank-one local system
`L` at `a`, relative to a path `δ`: a cube `σ` of paths is scaled by the holonomy of `L` along its
origin `σ 0`. -/
def pathTwist :
    cubicalChainModule (MoorePathBetween B a b) (MooreLoopSpace B b) R →ₗ[R]
      cubicalChainModule (MoorePathBetween B a b) (MooreLoopSpace B b) R :=
  cubicalChainModuleTwist fun p ↦ (L.pathHolonomy δ p : R)

/-- The twist of path chains is the twist of the chain module by the holonomy. -/
theorem pathTwist_apply
    (x : cubicalChainModule (MoorePathBetween B a b) (MooreLoopSpace B b) R) :
    L.pathTwist δ x = cubicalChainModuleTwist (fun p ↦ (L.pathHolonomy δ p : R)) x :=
  (rfl)

/-- The twist of path chains is semilinear for the loops acting in front, through `Φ^L`. -/
theorem pathTwist_smul (α : loopChainAlgebra B a R)
    (x : cubicalChainModule (MoorePathBetween B a b) (MooreLoopSpace B b) R) :
    L.pathTwist δ (α • x) = L.twist α • L.pathTwist δ x := by
  rw [twist_def, cubicalChainTwist_eq_cubicalChainSumTwist]
  exact cubicalChainModuleTwist_smul (fun ω p ↦ by
    rw [pathHolonomy_smul, Units.val_mul, character_apply]) α x

/-- The twist of path chains is semilinear for the loops acting behind, through the twist of the
moved local system. -/
theorem pathTwist_op_smul (β : loopChainAlgebra B b R)
    (x : cubicalChainModule (MoorePathBetween B a b) (MooreLoopSpace B b) R) :
    L.pathTwist δ (op β • x) = op ((changeBasepoint R δ L).twist β) • L.pathTwist δ x := by
  rw [twist_def, cubicalChainTwist_eq_cubicalChainSumTwist]
  exact cubicalChainModuleTwist_op_smul (fun ω p ↦ by
    rw [pathHolonomy_op_smul, Units.val_mul, character_apply]) β x

/-- The twist of path chains preserves the degrees. -/
theorem pathTwist_mem {i : ℤ}
    {x : cubicalChainModule (MoorePathBetween B a b) (MooreLoopSpace B b) R}
    (hx : x ∈ cubicalChainModuleGrading (MoorePathBetween B a b) (MooreLoopSpace B b) R i) :
    L.pathTwist δ x ∈
      cubicalChainModuleGrading (MoorePathBetween B a b) (MooreLoopSpace B b) R i :=
  cubicalChainModuleTwist_mem _ hx

/-- The twist of path chains commutes with the differential. -/
theorem cubicalChainModuleDifferential_pathTwist
    (x : cubicalChainModule (MoorePathBetween B a b) (MooreLoopSpace B b) R) :
    cubicalChainModuleDifferential _ _ R (L.pathTwist δ x) =
      L.pathTwist δ (cubicalChainModuleDifferential _ _ R x) :=
  cubicalChainModuleDifferential_twist
    (fun _ _ h ↦ congrArg _ (L.pathHolonomy_eq_of_joined δ h)) x

/-- Twisting path chains is multiplicative in the local system. -/
theorem pathTwist_mul (x : cubicalChainModule (MoorePathBetween B a b) (MooreLoopSpace B b) R) :
    (L * L').pathTwist δ x = L.pathTwist δ (L'.pathTwist δ x) := by
  rw [pathTwist_apply, pathTwist_apply, pathTwist_apply, cubicalChainModuleTwist_twist]
  congr 2
  ext p
  rw [pathHolonomy_mul, Units.val_mul, Pi.mul_apply]

/-- The twist of path chains by the trivial local system is the identity. -/
@[simp]
theorem pathTwist_one (x : cubicalChainModule (MoorePathBetween B a b) (MooreLoopSpace B b) R) :
    (1 : RankOneLocalSystem B a R).pathTwist δ x = x := by
  have h : (fun p ↦ (((1 : RankOneLocalSystem B a R).pathHolonomy δ p : Rˣ) : R)) = 1 := by
    ext p
    rw [pathHolonomy_one, Units.val_one, Pi.one_apply]
  rw [pathTwist_apply, h, cubicalChainModuleTwist_one, LinearMap.id_apply]

/-- The twists of path chains by `L` and by its inverse are inverse to each other. -/
@[simp]
theorem pathTwist_inv_pathTwist
    (x : cubicalChainModule (MoorePathBetween B a b) (MooreLoopSpace B b) R) :
    L⁻¹.pathTwist δ (L.pathTwist δ x) = x := by
  rw [← pathTwist_mul, inv_mul_cancel, pathTwist_one]

/-- The twists of path chains by `L` and by its inverse are inverse to each other. -/
@[simp]
theorem pathTwist_pathTwist_inv
    (x : cubicalChainModule (MoorePathBetween B a b) (MooreLoopSpace B b) R) :
    L.pathTwist δ (L⁻¹.pathTwist δ x) = x := by
  rw [← pathTwist_mul, mul_inv_cancel, pathTwist_one]

/-- **The twist of path chains is natural in the space**: pushing path chains forward along `f`
turns the twist by `f^* N` into the twist by `N`. -/
theorem cubicalChainModuleLinearMap_pathTwist_pullback {B' : Type u} [TopologicalSpace B']
    (f : C(B', B)) {a' b' : B'} (δ' : MoorePathBetween B' a' b')
    (N : RankOneLocalSystem B (f a') R)
    (x : cubicalChainModule (MoorePathBetween B' a' b') (MooreLoopSpace B' b') R) :
    cubicalChainModuleLinearMap (G' := MooreLoopSpace B (f b')) R (MoorePathBetween.map f)
        ((pullback f rfl N).pathTwist δ' x) =
      N.pathTwist (MoorePathBetween.map f δ')
        (cubicalChainModuleLinearMap R (MoorePathBetween.map f) x) := by
  rw [pathTwist_apply, pathTwist_apply, ← cubicalChainModuleLinearMap_twist]
  simp only [pathHolonomy_pullback, Function.comp_def]

end PathTwist

/-! ### The comparison of the coefficients -/

section Comparison

open BalancedTensorProduct DGRightModuleCat DGLocalSystem

variable (δ : MoorePathBetween B a b) (L : RankOneLocalSystem B a R)
  {L' : RankOneLocalSystem B b R} (hL : changeBasepoint R δ L = L') (𝓕 : DGLocalSystem.{v} B a R)

/-- The bilinear map `(m, c) ↦ m ⊗ φ c` underlying the comparison, before restriction. -/
private def tensorBasepointChangeBilin₀ :
    L.tensor.obj 𝓕 →ₗ[R] cubicalChainModule (MoorePathBetween B a b) (MooreLoopSpace B b) R →ₗ[R]
      tensorBimoduleObj 𝓕 (pathChainBimodule B a b R) :=
  LinearMap.mk₂ R (fun m c ↦ tmul R (loopChainAlgebra B a R) (restrictScalarsEquiv L.twist 𝓕 m)
      (L.pathTwist δ c))
    (fun m m' c ↦ by rw [map_add, add_tmul]) (fun r m c ↦ by rw [map_smul, smul_tmul])
    (fun m c c' ↦ by rw [map_add, tmul_add]) (fun r m c ↦ by rw [map_smul, tmul_smul])

/-- The bilinear map `(m, c) ↦ m ⊗ φ c` underlying the comparison. -/
private def tensorBasepointChangeBilin (L' : RankOneLocalSystem B b R) :
    L.tensor.obj 𝓕 →ₗ[R] cubicalChainModule (MoorePathBetween B a b) (MooreLoopSpace B b) R →ₗ[R]
      L'.tensor.obj (tensorBimoduleObj 𝓕 (pathChainBimodule B a b R)) :=
  (tensorBasepointChangeBilin₀ δ L 𝓕).compr₂ (restrictScalarsEquiv L'.twist _).symm.toLinearMap

private theorem restrictScalarsEquiv_tensorBasepointChangeBilin (m : L.tensor.obj 𝓕)
    (c : cubicalChainModule (MoorePathBetween B a b) (MooreLoopSpace B b) R) :
    restrictScalarsEquiv L'.twist _ (tensorBasepointChangeBilin δ L 𝓕 L' m c) =
      tmul R (loopChainAlgebra B a R) (restrictScalarsEquiv L.twist 𝓕 m) (L.pathTwist δ c) :=
  LinearEquiv.apply_symm_apply _ _

private theorem tensorBasepointChangeBilin_balanced (α : loopChainAlgebra B a R)
    (m : L.tensor.obj 𝓕)
    (c : cubicalChainModule (MoorePathBetween B a b) (MooreLoopSpace B b) R) :
    tensorBasepointChangeBilin δ L 𝓕 L' (op α • m) c =
      tensorBasepointChangeBilin δ L 𝓕 L' m (α • c) := by
  apply (restrictScalarsEquiv L'.twist _).injective
  rw [restrictScalarsEquiv_tensorBasepointChangeBilin,
    restrictScalarsEquiv_tensorBasepointChangeBilin, restrictScalarsEquiv_smul, unop_op,
    pathTwist_smul]
  exact balance R (loopChainAlgebra B a R) _ _ _

include hL in
private theorem tensorBasepointChangeBilin_op_smul (β : loopChainAlgebra B b R)
    (m : L.tensor.obj 𝓕)
    (c : cubicalChainModule (MoorePathBetween B a b) (MooreLoopSpace B b) R) :
    tensorBasepointChangeBilin δ L 𝓕 L' m (op β • c) =
      op β • tensorBasepointChangeBilin δ L 𝓕 L' m c := by
  apply (restrictScalarsEquiv L'.twist _).injective
  rw [restrictScalarsEquiv_tensorBasepointChangeBilin, restrictScalarsEquiv_smul, unop_op,
    restrictScalarsEquiv_tensorBasepointChangeBilin, pathTwist_op_smul, hL]
  exact (smul_tmul_right _ _ _ _).symm

private theorem tensorBasepointChangeBilin_mem {p q : ℤ} {m : L.tensor.obj 𝓕}
    {c : cubicalChainModule (MoorePathBetween B a b) (MooreLoopSpace B b) R}
    (hm : m ∈ (L.tensor.obj 𝓕).grading p)
    (hc : c ∈ cubicalChainModuleGrading (MoorePathBetween B a b) (MooreLoopSpace B b) R q) :
    tensorBasepointChangeBilin δ L 𝓕 L' m c ∈
      (L'.tensor.obj (tensorBimoduleObj 𝓕 (pathChainBimodule B a b R))).grading (p + q) := by
  rw [mem_restrictScalars_obj_grading, restrictScalarsEquiv_tensorBasepointChangeBilin]
  exact tmul_mem_tensorBimoduleObj_grading
    ((mem_restrictScalars_obj_grading L.twist 𝓕 p m).1 hm) (L.pathTwist_mem δ hc)

private theorem differential_tensorBasepointChangeBilin {p : ℤ} {m : L.tensor.obj 𝓕}
    (hm : m ∈ (L.tensor.obj 𝓕).grading p)
    (c : cubicalChainModule (MoorePathBetween B a b) (MooreLoopSpace B b) R) :
    (L'.tensor.obj (tensorBimoduleObj 𝓕 (pathChainBimodule B a b R))).differential
        (tensorBasepointChangeBilin δ L 𝓕 L' m c) =
      tensorBasepointChangeBilin δ L 𝓕 L' ((L.tensor.obj 𝓕).differential m) c +
        p.negOnePow • tensorBasepointChangeBilin δ L 𝓕 L' m
          (cubicalChainModuleDifferential _ _ R c) := by
  apply (restrictScalarsEquiv L'.twist
    (tensorBimoduleObj 𝓕 (pathChainBimodule B a b R))).injective
  -- Writing `e` for the restriction equivalences and `φ` for the twist of path chains, both sides
  -- are `d (e m) ⊗ φ c + (-1)^p e m ⊗ φ (d c)`. The values are assembled as terms, since rewriting
  -- here has to unify the carriers of the tensor product and of its restriction.
  have e1 := restrictScalarsEquiv_tensorBasepointChangeBilin (L' := L') δ L 𝓕 m c
  have e2 := (restrictScalarsEquiv_tensorBasepointChangeBilin (L' := L') δ L 𝓕
    ((L.tensor.obj 𝓕).differential m) c).trans
      (congrArg (fun x ↦ tmul R (loopChainAlgebra B a R) x (L.pathTwist δ c))
        (restrictScalarsEquiv_differential _ _ m))
  have e3 := (restrictScalarsEquiv_tensorBasepointChangeBilin (L' := L') δ L 𝓕 m
    (cubicalChainModuleDifferential _ _ R c)).trans
      (congrArg (tmul R (loopChainAlgebra B a R) (restrictScalarsEquiv L.twist 𝓕 m))
        (L.cubicalChainModuleDifferential_pathTwist δ c).symm)
  refine (restrictScalarsEquiv_differential _ _ _).trans <| (congrArg _ e1).trans <|
    (tensorBimoduleObj_differential_tmul
      ((mem_restrictScalars_obj_grading L.twist 𝓕 p m).1 hm) _).trans ?_
  refine (congrArg₂ (· + ·) e2.symm (congrArg (p.negOnePow • ·) e3.symm)).trans ?_
  refine Eq.trans ?_ (map_add _ _ _).symm
  refine congrArg _ ?_
  rw [Units.smul_def, Units.smul_def]
  exact (map_zsmul _ _ _).symm

/-- The morphism of DG local systems `(𝓕 ⊗ L) ⊗ C_*(P_{a→b} B) → (𝓕 ⊗ C_*(P_{a→b} B)) ⊗ L'`,
`m ⊗ c ↦ m ⊗ φ c`, for the twist `φ` of path chains by the holonomy of `L`. -/
private def tensorBasepointChangeHom :
    tensorBimoduleObj (L.tensor.obj 𝓕) (pathChainBimodule B a b R) ⟶
      L'.tensor.obj (tensorBimoduleObj 𝓕 (pathChainBimodule B a b R)) :=
  (DGBimoduleCat.tensorLift
    (P := (L'.tensor.obj (tensorBimoduleObj 𝓕 (pathChainBimodule B a b R))).toScalarBimodule)
    (tensorBasepointChangeBilin δ L 𝓕 L')
    (fun α m c ↦ tensorBasepointChangeBilin_balanced δ L 𝓕 α m c)
    (fun r m c ↦ LinearMap.map_smul₂ _ r m c)
    (fun β m c ↦ tensorBasepointChangeBilin_op_smul δ L hL 𝓕 β m c)
    (fun hm hc ↦ tensorBasepointChangeBilin_mem δ L 𝓕 hm hc)
    (fun hm c ↦ differential_tensorBasepointChangeBilin δ L 𝓕 hm c)).val

private theorem restrictScalarsEquiv_tensorBasepointChangeHom_tmul (m : L.tensor.obj 𝓕)
    (c : cubicalChainModule (MoorePathBetween B a b) (MooreLoopSpace B b) R) :
    restrictScalarsEquiv L'.twist (tensorBimoduleObj 𝓕 (pathChainBimodule B a b R))
        (tensorBasepointChangeHom δ L hL 𝓕 (tmul R (loopChainAlgebra B a R) m c)) =
      tmul R (loopChainAlgebra B a R) (restrictScalarsEquiv L.twist 𝓕 m) (L.pathTwist δ c) := by
  refine (congrArg _ ?_).trans (restrictScalarsEquiv_tensorBasepointChangeBilin δ L 𝓕 m c)
  rw [tensorBasepointChangeHom]
  exact DGBimoduleCat.tensorLift_tmul (M := (L.tensor.obj 𝓕).toScalarBimodule)
    (N := pathChainBimodule B a b R) _ _ _ _ _ _ m c

/-- The inverse of the comparison on underlying modules, `m ⊗ c ↦ m ⊗ φ⁻¹ c`. -/
private def tensorBasepointChangeInv :
    tensorBimoduleObj 𝓕 (pathChainBimodule B a b R) →ₗ[R]
      tensorBimoduleObj (L.tensor.obj 𝓕) (pathChainBimodule B a b R) :=
  BalancedTensorProduct.lift
    (LinearMap.mk₂ R (fun (m : 𝓕)
        (c : cubicalChainModule (MoorePathBetween B a b) (MooreLoopSpace B b) R) ↦
        tmul R (loopChainAlgebra B a R) ((restrictScalarsEquiv L.twist 𝓕).symm m)
          (L⁻¹.pathTwist δ c))
      (fun m m' c ↦ by rw [map_add, add_tmul]) (fun r m c ↦ by rw [map_smul, smul_tmul])
      (fun m c c' ↦ by rw [map_add, tmul_add]) (fun r m c ↦ by rw [map_smul, tmul_smul]))
    (fun α m c ↦ by
      have h : (restrictScalarsEquiv L.twist 𝓕).symm (op α • m) =
          op (L⁻¹.twist α) • (restrictScalarsEquiv L.twist 𝓕).symm m := by
        apply (restrictScalarsEquiv L.twist 𝓕).injective
        rw [LinearEquiv.apply_symm_apply, restrictScalarsEquiv_smul, unop_op,
          LinearEquiv.apply_symm_apply, ← DGAlgHom.comp_apply, twist_comp_twist_inv,
          DGAlgHom.id_apply]
      rw [LinearMap.mk₂_apply, LinearMap.mk₂_apply, h, pathTwist_smul]
      exact balance R (loopChainAlgebra B a R) _ _ _)

private theorem tensorBasepointChangeInv_tmul (m : 𝓕)
    (c : cubicalChainModule (MoorePathBetween B a b) (MooreLoopSpace B b) R) :
    tensorBasepointChangeInv δ L 𝓕 (tmul R (loopChainAlgebra B a R) m c) =
      tmul R (loopChainAlgebra B a R) ((restrictScalarsEquiv L.twist 𝓕).symm m)
        (L⁻¹.pathTwist δ c) :=
  BalancedTensorProduct.lift_tmul _ _ m c

private theorem bijective_tensorBasepointChangeHom :
    Function.Bijective (tensorBasepointChangeHom δ L hL 𝓕) := by
  constructor
  · refine Function.LeftInverse.injective (g := fun y ↦ tensorBasepointChangeInv δ L 𝓕
      (restrictScalarsEquiv L'.twist _ y)) fun x ↦ ?_
    induction x using BalancedTensorProduct.induction_on with
    | ha x y hx hy => simp only [map_add] at hx hy ⊢; rw [hx, hy]
    | ht m c =>
      refine (congrArg _ (restrictScalarsEquiv_tensorBasepointChangeHom_tmul δ L hL 𝓕 m c)).trans ?_
      rw [tensorBasepointChangeInv_tmul, LinearEquiv.symm_apply_apply, pathTwist_inv_pathTwist]
  · intro y
    refine ⟨tensorBasepointChangeInv δ L 𝓕 (restrictScalarsEquiv L'.twist _ y),
      (restrictScalarsEquiv L'.twist _).injective ?_⟩
    generalize restrictScalarsEquiv L'.twist _ y = z
    induction z using BalancedTensorProduct.induction_on with
    | ha x y hx hy => simp only [map_add, hx, hy]
    | ht m c =>
      rw [tensorBasepointChangeInv_tmul]
      refine (restrictScalarsEquiv_tensorBasepointChangeHom_tmul δ L hL 𝓕 _ _).trans ?_
      rw [LinearEquiv.apply_symm_apply, pathTwist_pathTwist_inv]

private theorem tensorBasepointChangeHom_naturality {𝓕 𝓖 : DGLocalSystem.{v} B a R} (ψ : 𝓕 ⟶ 𝓖) :
    tensorBimoduleMap (L.tensor.map ψ) (𝟙 (pathChainBimodule B a b R)) ≫
        tensorBasepointChangeHom δ L hL 𝓖 =
      tensorBasepointChangeHom δ L hL 𝓕 ≫
        L'.tensor.map (tensorBimoduleMap ψ (𝟙 (pathChainBimodule B a b R))) := by
  refine hom_ext fun z ↦ ?_
  induction z using BalancedTensorProduct.induction_on with
  | ha z z' hz hz' => rw [map_add, map_add, hz, hz']
  | ht m c =>
    -- Both sides are `ψ (e m) ⊗ φ c`, for the restriction equivalence `e`.
    apply (restrictScalarsEquiv L'.twist _).injective
    rw [DGRightModuleCat.comp_apply, DGRightModuleCat.comp_apply, tensorBimoduleMap_tmul,
      DGBimoduleCat.id_apply, restrictScalarsEquiv_tensorBasepointChangeHom_tmul,
      restrictScalars_map_apply, restrictScalars_map_apply,
      restrictScalarsEquiv_tensorBasepointChangeHom_tmul, tensorBimoduleMap_tmul,
      DGBimoduleCat.id_apply]

/-- **Changing the basepoint commutes with tensoring by a rank-one local system**: for a Moore path
`δ` from `a` to `b` and a rank-one local system `L` at `a`, moved along `δ` to `L'` at `b`, the
isomorphism

`(𝓕 ⊗ L) ⊗ C_*(P_{a→b} B) ≅ (𝓕 ⊗ C_*(P_{a→b} B)) ⊗ L'`,  `m ⊗ c ↦ m ⊗ φ c`,

for the twist `φ` of path chains by the holonomy of `L` relative to `δ`
(`TauCeti.RankOneLocalSystem.pathTwist`), natural in the DG local system `𝓕` at `a`. -/
def tensorBasepointChangeIso :
    L.tensor ⋙ basepointChange.{u, w, v} R a b ≅ basepointChange R a b ⋙ L'.tensor :=
  NatIso.ofComponents
    (fun 𝓕 ↦ @asIso _ _ _ _ (tensorBasepointChangeHom δ L hL 𝓕)
      (isIso_of_bijective _ (bijective_tensorBasepointChangeHom δ L hL 𝓕)))
    (fun ψ ↦ tensorBasepointChangeHom_naturality δ L hL ψ)

/-- On a pure tensor, `tensorBasepointChangeIso` twists the path factor by the holonomy:
`m ⊗ c ↦ m ⊗ φ c`. -/
theorem restrictScalarsEquiv_tensorBasepointChangeIso_hom_app_tmul (m : L.tensor.obj 𝓕)
    (c : cubicalChainModule (MoorePathBetween B a b) (MooreLoopSpace B b) R) :
    restrictScalarsEquiv L'.twist (tensorBimoduleObj 𝓕 (pathChainBimodule B a b R))
        ((tensorBasepointChangeIso δ L hL).hom.app 𝓕 (tmul R (loopChainAlgebra B a R) m c)) =
      tmul R (loopChainAlgebra B a R) (restrictScalarsEquiv L.twist 𝓕 m) (L.pathTwist δ c) :=
  restrictScalarsEquiv_tensorBasepointChangeHom_tmul δ L hL 𝓕 m c

/-- On a pure tensor, the inverse of `tensorBasepointChangeIso` twists the path factor by the
inverse holonomy: `m ⊗ c ↦ m ⊗ φ⁻¹ c`. -/
theorem tensorBasepointChangeIso_inv_app_tmul (m : 𝓕)
    (c : cubicalChainModule (MoorePathBetween B a b) (MooreLoopSpace B b) R) :
    (tensorBasepointChangeIso δ L hL).inv.app 𝓕
        ((restrictScalarsEquiv L'.twist (tensorBimoduleObj 𝓕 (pathChainBimodule B a b R))).symm
          (tmul R (loopChainAlgebra B a R) m c)) =
      tmul R (loopChainAlgebra B a R) ((restrictScalarsEquiv L.twist 𝓕).symm m)
        (L⁻¹.pathTwist δ c) := by
  refine (congrArg _ ((restrictScalarsEquiv L'.twist _).symm_apply_eq.2 ?_)).trans
    ((DGRightModuleCat.comp_apply _ _ _).symm.trans
      ((congrArg (fun φ ↦ φ (tmul R (loopChainAlgebra B a R)
        ((restrictScalarsEquiv L.twist 𝓕).symm m) (L⁻¹.pathTwist δ c)))
          ((tensorBasepointChangeIso δ L hL).hom_inv_id_app 𝓕)).trans
            (DGRightModuleCat.id_apply _ _)))
  refine Eq.trans ?_ (restrictScalarsEquiv_tensorBasepointChangeIso_hom_app_tmul δ L hL 𝓕 _ _).symm
  rw [LinearEquiv.apply_symm_apply, pathTwist_pathTwist_inv]

end Comparison

/-! ### Compatibility with pullbacks -/

section Pullback

open BalancedTensorProduct DGRightModuleCat DGLocalSystem

variable {B' : Type u} [TopologicalSpace B'] (g : C(B', B)) {x₀ x₁ : B'}
  (δ : MoorePathBetween B' x₀ x₁) {L₀ N : RankOneLocalSystem B' x₀ R}
  {L₁ : RankOneLocalSystem B (g x₀) R} {L₀' N' : RankOneLocalSystem B' x₁ R}
  {L₁' : RankOneLocalSystem B (g x₁) R}

/-- The relation `N ⊗ L₀ = g^* L₁` between rank-one local systems is kept when they are moved along
a path `δ` and its image `g ∘ δ`. -/
theorem mul_eq_pullback_of_changeBasepoint (hL₀ : changeBasepoint R δ L₀ = L₀')
    (hN₀ : changeBasepoint R δ N = N')
    (hL₁ : changeBasepoint R (MoorePathBetween.map g δ) L₁ = L₁')
    (hN : N * L₀ = pullback g rfl L₁) : N' * L₀' = pullback g rfl L₁' := by
  rw [← hL₀, ← hN₀, ← hL₁, ← map_mul, hN, changeBasepoint_pullback]

variable (hL₀ : changeBasepoint R δ L₀ = L₀') (hN₀ : changeBasepoint R δ N = N')
  (hL₁ : changeBasepoint R (MoorePathBetween.map g δ) L₁ = L₁')
  (hN : N * L₀ = pullback g rfl L₁) (hN' : N' * L₀' = pullback g rfl L₁')
  (𝓕 : DGLocalSystem.{v} B (g x₀) R)

include hN in
/-- The twists of path chains by the holonomies of `L₀` and of `N`, followed by the push-forward
along `g`, are the push-forward followed by the twist by the holonomy of `L₁`. -/
private theorem cubicalChainModuleLinearMap_pathTwist_pathTwist
    (c : cubicalChainModule (MoorePathBetween B' x₀ x₁) (MooreLoopSpace B' x₁) R) :
    cubicalChainModuleLinearMap (G' := MooreLoopSpace B (g x₁)) R (MoorePathBetween.map g)
        (N.pathTwist δ (L₀.pathTwist δ c)) =
      L₁.pathTwist (MoorePathBetween.map g δ)
        (cubicalChainModuleLinearMap R (MoorePathBetween.map g) c) := by
  rw [← pathTwist_mul, hN, cubicalChainModuleLinearMap_pathTwist_pullback]

/-- The left side of `changeBasepointPullbackHom_comp_tensorBasepointChangeIso` on a pure tensor
`m ⊗ c`, on underlying elements: `m ⊗ φ₁ (g_* c)`, for the twist `φ₁` by the holonomy of `L₁`. -/
private theorem restrictScalarsEquiv_changeBasepointPullbackHom_comp_tmul
    (m : (DGLocalSystem.pullback R g rfl).obj (L₁.tensor.obj 𝓕))
    (c : cubicalChainModule (MoorePathBetween B' x₀ x₁) (MooreLoopSpace B' x₁) R) :
    restrictScalarsEquiv (loopChainMap R g rfl) (tensorBimoduleObj 𝓕 (pathChainBimodule B _ _ R))
      (restrictScalarsEquiv N'.twist _ (restrictScalarsEquiv L₀'.twist _
        ((changeBasepointPullbackHom g (L₁.tensor.obj 𝓕) ≫
          (DGLocalSystem.pullback R g rfl).map
            ((tensorBasepointChangeIso (MoorePathBetween.map g δ) L₁ hL₁).hom.app 𝓕) ≫
          (tensorPullbackMulIso g rfl hN').hom.app ((basepointChange R (g x₀) (g x₁)).obj 𝓕))
            (tmul R (loopChainAlgebra B' x₀ R) m c)))) =
      tmul R (loopChainAlgebra B (g x₀) R)
        (restrictScalarsEquiv L₁.twist 𝓕 (restrictScalarsEquiv (loopChainMap R g rfl) _ m))
        (L₁.pathTwist (MoorePathBetween.map g δ)
          (cubicalChainModuleLinearMap R (MoorePathBetween.map g) c)) := by
  -- The coefficients are written through `basepointChange` in some places and through the tensor
  -- product it unfolds to in others, so the steps are given as terms.
  refine (congrArg _ (congrArg _ (congrArg _ ((DGRightModuleCat.comp_apply _ _ _).trans
    (DGRightModuleCat.comp_apply _ _ _))))).trans ?_
  refine (restrictScalarsEquiv_tensorPullbackMulIso_hom_app_apply g rfl hN' _ _).trans ?_
  refine (congrArg _ (restrictScalars_map_apply (loopChainMap R g rfl) _ _)).trans ?_
  refine (congrArg _ (congrArg _
    (restrictScalarsEquiv_changeBasepointPullbackHom_tmul m c))).trans ?_
  exact restrictScalarsEquiv_tensorBasepointChangeIso_hom_app_tmul _ L₁ hL₁ 𝓕 _ _

/-- The right side of `changeBasepointPullbackHom_comp_tensorBasepointChangeIso` on a pure tensor
`m ⊗ c`, on underlying elements: `m ⊗ g_* (φ_N (φ₀ c))`, for the twists `φ₀` and `φ_N` by the
holonomies of `L₀` and `N`. -/
private theorem restrictScalarsEquiv_basepointChange_map_comp_tmul
    (m : (DGLocalSystem.pullback R g rfl).obj (L₁.tensor.obj 𝓕))
    (c : cubicalChainModule (MoorePathBetween B' x₀ x₁) (MooreLoopSpace B' x₁) R) :
    restrictScalarsEquiv (loopChainMap R g rfl) (tensorBimoduleObj 𝓕 (pathChainBimodule B _ _ R))
      (restrictScalarsEquiv N'.twist _ (restrictScalarsEquiv L₀'.twist _
        (((basepointChange R x₀ x₁).map ((tensorPullbackMulIso g rfl hN).hom.app 𝓕) ≫
          (tensorBasepointChangeIso δ L₀ hL₀).hom.app
            (N.tensor.obj ((DGLocalSystem.pullback R g rfl).obj 𝓕)) ≫
          L₀'.tensor.map ((tensorBasepointChangeIso δ N hN₀).hom.app
              ((DGLocalSystem.pullback R g rfl).obj 𝓕) ≫
            N'.tensor.map (changeBasepointPullbackHom g 𝓕)))
              (tmul R (loopChainAlgebra B' x₀ R) m c)))) =
      tmul R (loopChainAlgebra B (g x₀) R)
        (restrictScalarsEquiv L₁.twist 𝓕 (restrictScalarsEquiv (loopChainMap R g rfl) _ m))
        (cubicalChainModuleLinearMap R (MoorePathBetween.map g)
          (N.pathTwist δ (L₀.pathTwist δ c))) := by
  -- The steps are given as terms, as in the previous lemma.
  refine (congrArg _ (congrArg _ (congrArg _ ((DGRightModuleCat.comp_apply _ _ _).trans
    (DGRightModuleCat.comp_apply _ _ _))))).trans ?_
  refine (congrArg _ (congrArg _ ((restrictScalars_map_apply L₀'.twist _ _).trans
    (DGRightModuleCat.comp_apply _ _ _)))).trans ?_
  refine (congrArg _ (restrictScalars_map_apply N'.twist _ _)).trans ?_
  have h := (congrArg (fun x ↦ restrictScalarsEquiv L₀'.twist _
    ((tensorBasepointChangeIso δ L₀ hL₀).hom.app
      (N.tensor.obj ((DGLocalSystem.pullback R g rfl).obj 𝓕)) x))
    (tensorBimoduleMap_tmul ((tensorPullbackMulIso g rfl hN).hom.app 𝓕)
      (𝟙 (pathChainBimodule B' x₀ x₁ R)) m c)).trans
        (restrictScalarsEquiv_tensorBasepointChangeIso_hom_app_tmul δ L₀ hL₀ _ _ _)
  refine (congrArg _ (congrArg _ (congrArg _ (congrArg _ h)))).trans ?_
  refine (congrArg _ (congrArg _
    (restrictScalarsEquiv_tensorBasepointChangeIso_hom_app_tmul δ N hN₀ _ _ _))).trans ?_
  refine (restrictScalarsEquiv_changeBasepointPullbackHom_tmul _ _).trans ?_
  rw [DGBimoduleCat.id_apply]
  exact congrArg (fun x ↦ tmul R (loopChainAlgebra B (g x₀) R) x _)
    (restrictScalarsEquiv_tensorPullbackMulIso_hom_app_apply g rfl hN 𝓕 m)

/-- **The comparison of basepoint change with rank-one twists is compatible with pullbacks.** Let
`N ⊗ L₀ = g^* L₁` for rank-one local systems `L₀` and `N` at `x₀` and `L₁` at `g x₀`, moved along a
path `δ` and its image `g ∘ δ` to `L₀'` and `N'` at `x₁` and `L₁'` at `g x₁`. The two ways from
`g^*(𝓕 ⊗ L₁) ⊗ C_*(P_{x₀→x₁} B')` to `(g^*(𝓕 ⊗ C_*(P_{g x₀→g x₁} B)) ⊗ N') ⊗ L₀'` agree: pushing
paths forward along `g` first and moving the twist by `L₁` out, or splitting the twist by `L₁` as
the twists by `N` and by `L₀`, moving these out one after the other, and pushing paths forward. -/
theorem changeBasepointPullbackHom_comp_tensorBasepointChangeIso :
    changeBasepointPullbackHom g (L₁.tensor.obj 𝓕) ≫
        (DGLocalSystem.pullback R g rfl).map
          ((tensorBasepointChangeIso (MoorePathBetween.map g δ) L₁ hL₁).hom.app 𝓕) ≫
        (tensorPullbackMulIso g rfl hN').hom.app ((basepointChange R (g x₀) (g x₁)).obj 𝓕) =
      (basepointChange R x₀ x₁).map ((tensorPullbackMulIso g rfl hN).hom.app 𝓕) ≫
        (tensorBasepointChangeIso δ L₀ hL₀).hom.app
          (N.tensor.obj ((DGLocalSystem.pullback R g rfl).obj 𝓕)) ≫
        L₀'.tensor.map ((tensorBasepointChangeIso δ N hN₀).hom.app
            ((DGLocalSystem.pullback R g rfl).obj 𝓕) ≫
          N'.tensor.map (changeBasepointPullbackHom g 𝓕)) := by
  refine hom_ext fun z ↦ ?_
  induction z using BalancedTensorProduct.induction_on with
  | ha z z' hz hz' => exact (map_add _ _ _).trans ((congrArg₂ (· + ·) hz hz').trans
      (map_add _ _ _).symm)
  | ht m c =>
    exact (restrictScalarsEquiv L₀'.twist _).injective <|
      (restrictScalarsEquiv N'.twist _).injective <|
        (restrictScalarsEquiv (loopChainMap R g rfl) _).injective <|
          (restrictScalarsEquiv_changeBasepointPullbackHom_comp_tmul g δ hL₁ hN' 𝓕 m c).trans <|
            (congrArg _ (cubicalChainModuleLinearMap_pathTwist_pathTwist g δ hN c).symm).trans
              (restrictScalarsEquiv_basepointChange_map_comp_tmul g δ hL₀ hN₀ hN 𝓕 m c).symm

end Pullback

end RankOneLocalSystem

end TauCeti

end
