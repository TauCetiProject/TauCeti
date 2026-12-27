/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.Twist.Pairing

/-!
# Twisting the chain module of a space with monoid actions by a weight

Let `Y` be a space and `w : Y → R` a weight with values in a commutative ring. Scaling each singular
cube `σ` of `Y` by the weight `w (σ 0)` of its origin is a linear endomorphism of the module of
normalized cubical chains of `Y` (`TauCeti.cubicalChainModuleTwist`), the version for modules of the
twist `TauCeti.cubicalChainSumTwist` of the chain algebra of a monoid. It preserves the degrees, and
it commutes with the boundary when `w` is constant along paths.

Suppose that a topological monoid `G` acts on `Y` from the left. If `w (g • y) = u g * w y` for a
weight `u` on `G`, then the twist by `w` is semilinear for the action of the Pontryagin algebra of
`G`, through the twist of that algebra by `u` (`TauCeti.cubicalChainModuleTwist_smul`), and likewise
for right actions (`TauCeti.cubicalChainModuleTwist_op_smul`). For the paths between two points of a
space, with the loops at the end points acting by concatenation, such weights are given by the
holonomy of local systems of rank one.

## Main definitions

* `TauCeti.cubicalChainModuleTwist w`: the twist of the chain module of a space by a weight.

## Main results

* `TauCeti.cubicalChainModuleDifferential_twist`: the twist by a path-constant weight is a chain
  map.
* `TauCeti.cubicalChainModuleTwist_smul`, `TauCeti.cubicalChainModuleTwist_op_smul`: the twist is
  semilinear for the left and right actions of chain algebras.
* `TauCeti.cubicalChainModuleLinearMap_twist`: the twist is natural in the space.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §2.3.
-/

public section

noncomputable section

open MulOpposite

namespace TauCeti

open NormalizedCubicalChain

variable {Y Y' G G' : Type*} [TopologicalSpace Y] [TopologicalSpace Y'] {R : Type*} [CommRing R]

/-- The **twist** of the module of cubical chains of `Y` by a weight `w : Y → R`: a cube `σ` is
scaled by the weight `w (σ 0)` of its origin. -/
def cubicalChainModuleTwist (w : Y → R) :
    cubicalChainModule Y G R →ₗ[R] cubicalChainModule Y G R :=
  (cubicalChainModuleEquiv Y G R).symm.toLinearMap ∘ₗ cubicalChainSumTwist w ∘ₗ
    (cubicalChainModuleEquiv Y G R).toLinearMap

/-- The twist of the chain module is the twist of the direct sum of the chains, read through the
equivalence between them. -/
@[simp]
theorem cubicalChainModuleEquiv_twist (w : Y → R) (x : cubicalChainModule Y G R) :
    cubicalChainModuleEquiv Y G R (cubicalChainModuleTwist w x) =
      cubicalChainSumTwist w (cubicalChainModuleEquiv Y G R x) :=
  (cubicalChainModuleEquiv Y G R).apply_symm_apply _

/-- The twist on a chain of dimension `n`. -/
@[simp]
theorem cubicalChainModuleTwist_lof (w : Y → R) {n : ℕ} (c : NormalizedCubicalChain Y R n) :
    cubicalChainModuleTwist w (cubicalChainModuleLof Y G R n c) =
      cubicalChainModuleLof Y G R n (twist w n c) :=
  (cubicalChainModuleEquiv Y G R).injective <| by
    rw [cubicalChainModuleEquiv_twist, cubicalChainModuleEquiv_lof, cubicalChainSumTwist_lof,
      cubicalChainModuleEquiv_lof]

/-- The twist by the constant weight `1` is the identity. -/
@[simp]
theorem cubicalChainModuleTwist_one :
    cubicalChainModuleTwist (G := G) (1 : Y → R) = LinearMap.id :=
  LinearMap.ext fun x ↦ (cubicalChainModuleEquiv Y G R).injective <| by
    rw [cubicalChainModuleEquiv_twist, cubicalChainSumTwist_one, LinearMap.id_apply,
      LinearMap.id_apply]

/-- Twisting is multiplicative in the weight. -/
theorem cubicalChainModuleTwist_comp (w w' : Y → R) :
    cubicalChainModuleTwist (G := G) w ∘ₗ cubicalChainModuleTwist w' =
      cubicalChainModuleTwist (w * w') :=
  LinearMap.ext fun x ↦ (cubicalChainModuleEquiv Y G R).injective <| by
    rw [LinearMap.comp_apply, cubicalChainModuleEquiv_twist, cubicalChainModuleEquiv_twist,
      cubicalChainModuleEquiv_twist, ← cubicalChainSumTwist_comp, LinearMap.comp_apply]

/-- The composite of two twists, on elements. -/
theorem cubicalChainModuleTwist_twist (w w' : Y → R) (x : cubicalChainModule Y G R) :
    cubicalChainModuleTwist w (cubicalChainModuleTwist w' x) =
      cubicalChainModuleTwist (w * w') x :=
  LinearMap.congr_fun (cubicalChainModuleTwist_comp w w') x

/-- The twist preserves the degrees. -/
theorem cubicalChainModuleTwist_mem (w : Y → R) {i : ℤ} {x : cubicalChainModule Y G R}
    (hx : x ∈ cubicalChainModuleGrading Y G R i) :
    cubicalChainModuleTwist w x ∈ cubicalChainModuleGrading Y G R i :=
  mem_cubicalChainModuleGrading.2 <| by
    rw [cubicalChainModuleEquiv_twist]
    exact cubicalChainSumTwist_mem w (mem_cubicalChainModuleGrading.1 hx)

/-- For a weight constant along paths, the twist commutes with the differential. -/
theorem cubicalChainModuleDifferential_twist {w : Y → R}
    (hw : ∀ ⦃x y : Y⦄, Joined x y → w x = w y) (x : cubicalChainModule Y G R) :
    cubicalChainModuleDifferential Y G R (cubicalChainModuleTwist w x) =
      cubicalChainModuleTwist w (cubicalChainModuleDifferential Y G R x) :=
  (cubicalChainModuleEquiv Y G R).injective <| by
    rw [cubicalChainModuleEquiv_differential, cubicalChainModuleEquiv_twist,
      cubicalChainModuleEquiv_twist, cubicalChainModuleEquiv_differential,
      cubicalChainDifferential_cubicalChainSumTwist hw]

/-- **The twist is natural in the space**: pushing chains forward along `f` turns the twist by
`w ∘ f` into the twist by `w`. -/
theorem cubicalChainModuleLinearMap_twist (f : C(Y, Y')) (w : Y' → R)
    (x : cubicalChainModule Y G R) :
    cubicalChainModuleLinearMap (G' := G') R f (cubicalChainModuleTwist (w ∘ f) x) =
      cubicalChainModuleTwist w (cubicalChainModuleLinearMap R f x) :=
  (cubicalChainModuleEquiv Y' G' R).injective <| by
    rw [cubicalChainModuleEquiv_linearMap, cubicalChainModuleEquiv_twist,
      cubicalChainModuleEquiv_twist, cubicalChainModuleEquiv_linearMap,
      cubicalChainSumMap_cubicalChainSumTwist]

/-- **The twist is semilinear for a left action**: if `w (g • y) = u g * w y`, the twist by `w`
intertwines the action of a chain `a` on `G` with that of the twist of `a` by `u`. -/
theorem cubicalChainModuleTwist_smul [Monoid G] [TopologicalSpace G] [ContinuousMul G]
    [MulAction G Y] [ContinuousSMul G Y] {w : Y → R} {u : G → R}
    (h : ∀ (g : G) (y : Y), w (g • y) = u g * w y) (a : normalizedCubicalChainAlgebra G R)
    (x : cubicalChainModule Y G' R) :
    cubicalChainModuleTwist w (a • x) =
      cubicalChainSumTwist u a • cubicalChainModuleTwist w x := by
  apply (cubicalChainModuleEquiv Y G' R).injective
  rw [cubicalChainModuleEquiv_twist, cubicalChainModuleEquiv_smul, cubicalChainModuleEquiv_smul,
    cubicalChainModuleEquiv_twist]
  exact cubicalChainSumTwist_cubicalChainSumPairing (leftActMap G Y) (by simpa using h) a _

/-- **The twist is semilinear for a right action**: if `w (op g • y) = w y * u g`, the twist by `w`
intertwines the action of a chain `a` on `G` with that of the twist of `a` by `u`. -/
theorem cubicalChainModuleTwist_op_smul [Monoid G] [TopologicalSpace G] [ContinuousMul G]
    [MulAction Gᵐᵒᵖ Y] [ContinuousSMul Gᵐᵒᵖ Y] {w : Y → R} {u : G → R}
    (h : ∀ (g : G) (y : Y), w (op g • y) = w y * u g) (a : normalizedCubicalChainAlgebra G R)
    (x : cubicalChainModule Y G R) :
    cubicalChainModuleTwist w (op a • x) =
      op (cubicalChainSumTwist u a) • cubicalChainModuleTwist w x := by
  apply (cubicalChainModuleEquiv Y G R).injective
  rw [cubicalChainModuleEquiv_twist, cubicalChainModuleEquiv_op_smul,
    cubicalChainModuleEquiv_op_smul, cubicalChainModuleEquiv_twist]
  exact cubicalChainSumTwist_cubicalChainSumPairing (actMap Y G)
    (fun y g ↦ by rw [actMap_apply, h]) _ a

end TauCeti

end
