/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
public import TauCeti.Geometry.Lie.Adjoint.Smooth
public import TauCeti.Geometry.Lie.Tangent.Differential
import TauCeti.Geometry.Lie.Adjoint.Exponential.Formula
import TauCeti.Geometry.Lie.Adjoint.Infinitesimal
import TauCeti.Geometry.Lie.Adjoint.Units.Basic
import TauCeti.Geometry.Lie.Exponential.Derivative.Basic
import TauCeti.Geometry.Lie.Functor

/-!
# Intertwiners of adjoint actions along a homomorphism

Let `φ : G →* H` be a smooth homomorphism of finite-dimensional real Lie groups, with differential
`dφ : 𝔤 → 𝔥`. The group `G` acts on `𝔥` by `Ad ∘ φ`. This file differentiates `G`-equivariance of
linear maps between `𝔤` and `𝔥`, which need not be homomorphisms of Lie algebras:

* a linear map `L : 𝔤 → 𝔥` with `L (Ad(g) Y) = Ad(φ g) (L Y)` satisfies `L [X, Y] = [dφ X, L Y]`;
* a linear map `L : 𝔥 → 𝔤` with `L (Ad(φ g) Z) = Ad(g) (L Z)` satisfies `L [dφ X, Z] = [X, L Z]`.

**The adjoint representation inside a linear group.** Let `V = 𝔤 × ℝ` and let
`φ = Ad ⊕ 1 : G → GL(V)`. The Lie algebra of `GL(V)` is `End V`, on which `GL(V)` acts by
conjugation. The linear map `N : 𝔤 → End V`, `N(v)(w, s) = (s v, 0)`, is `G`-equivariant, and
`r : End V → 𝔤`, `r(T) = pr₁ (T (0, 1))`, is a `G`-equivariant retraction of it. The kernel of `φ`
is that of `Ad`, so `dφ` vanishes on the centre of `𝔤`. Replacing `G` by `GL(V)` along `φ` therefore
keeps the representation `𝔤`, as a direct summand of `End V`, and forgets the centre.

## Main results

* `MonoidHom.apply_lie_eq_lie_groupLieAlgebraMap_of_adjointContinuousLinearMap`,
  `MonoidHom.apply_lie_groupLieAlgebraMap_eq_lie_of_adjointContinuousLinearMap`: the two
  infinitesimal equivariance identities.
* `MonoidHom.groupLieAlgebraMap_eq_zero_of_forall_lie_eq_zero`: if `φ` is trivial on the kernel of
  `Ad`, then `dφ` vanishes on the centre of `𝔤`.
* `TauCeti.Lie.exists_monoidHom_units_retract`: the homomorphism `Ad ⊕ 1`, with the equivariant
  embedding `N` and its equivariant retraction `r`.

## References

* J. J. Duistermaat and J. A. C. Kolk, *Lie Groups*, Springer, 2000, §1.1 (the adjoint
  representation and its derivative).
-/

public section

noncomputable section

open Manifold
open scoped ContDiff Manifold

namespace MonoidHom

open TauCeti TauCeti.Lie

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M' : Type*} [TopologicalSpace M'] {J : ModelWithCorners ℝ E' M'}
  {H : Type*} [TopologicalSpace H] [ChartedSpace M' H] [Group H] [LieGroup J ∞ H]
  {φ : G →* H}

/-- A smooth homomorphism carries the one-parameter subgroup of `X` to that of `dφ X`. -/
private theorem apply_mulInvariantExp_smul (hφ : ContMDiff I J ∞ φ) (X : GroupLieAlgebra I G)
    (t : ℝ) :
    letI : T2Space G := I.t2Space_of_lieGroup ∞
    letI : T2Space H := J.t2Space_of_lieGroup ∞
    φ (mulInvariantExp (I := I) (t • X)) =
      mulInvariantExp (I := J) (t • φ.groupLieAlgebraMap I J X) := by
  have h := ContMDiffMonoidMorphism.map_mulInvariantExp ⟨φ, hφ⟩ (t • X)
  rw [map_smul] at h
  exact h

/-- **Differentiating an intertwiner of two one-parameter adjoint actions.** If a linear map
`L : 𝔤 → 𝔥` satisfies `L (Ad(exp (t X)) Y) = Ad(exp (t X')) (L Y)` for all `t`, then
`L [X, Y] = [X', L Y]`. -/
private theorem apply_lie_eq_lie_of_apply_adjoint_mulInvariantExp (L : E →L[ℝ] E')
    (X Y : GroupLieAlgebra I G) (X' : GroupLieAlgebra J H)
    (hL : letI : T2Space G := I.t2Space_of_lieGroup ∞
      letI : T2Space H := J.t2Space_of_lieGroup ∞
      ∀ t : ℝ, L (adjointContinuousLinearMap (I := I) (mulInvariantExp (I := I) (t • X)) Y) =
        adjointContinuousLinearMap (I := J) (mulInvariantExp (I := J) (t • X')) (L Y)) :
    L (⁅X, Y⁆ : GroupLieAlgebra I G) =
      (⁅X', (L Y : GroupLieAlgebra J H)⁆ : GroupLieAlgebra J H) := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : T2Space H := J.t2Space_of_lieGroup ∞
  have h₁ := L.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (hasDerivAt_tangentAd_mulInvariantExp_smul_apply_zero (I := I) X Y)
  have h₂ := hasDerivAt_tangentAd_mulInvariantExp_smul_apply_zero (I := J) X' (L Y)
  refine h₁.unique (h₂.congr_of_eventuallyEq (.of_forall fun t ↦ ?_))
  exact (congrArg L (tangentAd_apply _ _)).trans ((hL t).trans (tangentAd_apply _ _).symm)

/-- **Infinitesimal equivariance, from `𝔤` to `𝔥`.** If a linear map `L : 𝔤 → 𝔥` intertwines the
adjoint actions along a smooth homomorphism `φ : G → H`, `L (Ad(g) Y) = Ad(φ g) (L Y)`, then
`L [X, Y] = [dφ X, L Y]`. -/
theorem apply_lie_eq_lie_groupLieAlgebraMap_of_adjointContinuousLinearMap (hφ : ContMDiff I J ∞ φ)
    (L : E →L[ℝ] E')
    (hL : ∀ (g : G) (Y : E), L (adjointContinuousLinearMap (I := I) g Y) =
      adjointContinuousLinearMap (I := J) (φ g) (L Y)) (X Y : GroupLieAlgebra I G) :
    L (⁅X, Y⁆ : GroupLieAlgebra I G) =
      (⁅φ.groupLieAlgebraMap I J X, (L Y : GroupLieAlgebra J H)⁆ : GroupLieAlgebra J H) :=
  apply_lie_eq_lie_of_apply_adjoint_mulInvariantExp L X Y _ fun t ↦ (hL _ Y).trans
    (congrArg (fun a ↦ adjointContinuousLinearMap (I := J) a (L Y))
      (apply_mulInvariantExp_smul hφ X t))

/-- **Infinitesimal equivariance, from `𝔥` to `𝔤`.** If a linear map `L : 𝔥 → 𝔤` intertwines the
adjoint actions along a smooth homomorphism `φ : G → H`, `L (Ad(φ g) Z) = Ad(g) (L Z)`, then
`L [dφ X, Z] = [X, L Z]`. -/
theorem apply_lie_groupLieAlgebraMap_eq_lie_of_adjointContinuousLinearMap (hφ : ContMDiff I J ∞ φ)
    (L : E' →L[ℝ] E)
    (hL : ∀ (g : G) (Z : E'), L (adjointContinuousLinearMap (I := J) (φ g) Z) =
      adjointContinuousLinearMap (I := I) g (L Z)) (X : GroupLieAlgebra I G)
    (Z : GroupLieAlgebra J H) :
    L (⁅φ.groupLieAlgebraMap I J X, Z⁆ : GroupLieAlgebra J H) =
      (⁅X, (L Z : GroupLieAlgebra I G)⁆ : GroupLieAlgebra I G) :=
  apply_lie_eq_lie_of_apply_adjoint_mulInvariantExp L _ Z X fun t ↦
    (congrArg (fun a ↦ L (adjointContinuousLinearMap (I := J) a Z))
      (apply_mulInvariantExp_smul hφ X t).symm).trans (hL _ Z)

/-- **The differential of a homomorphism trivial on `ker Ad` vanishes on the centre.** Let
`φ : G → H` be a smooth homomorphism with `φ g = 1` whenever `Ad(g) = 1`. If `[X, Y] = 0` for all
`Y`, then `Ad(exp (t X)) = 1` for all `t`, so `φ` is trivial on the one-parameter subgroup of `X`
and `dφ X = 0`. -/
theorem groupLieAlgebraMap_eq_zero_of_forall_lie_eq_zero (hφ : ContMDiff I J ∞ φ)
    (hker : ∀ g, adjointContinuousLinearMap (I := I) g = ContinuousLinearMap.id ℝ _ → φ g = 1)
    {X : GroupLieAlgebra I G} (hX : ∀ Y : GroupLieAlgebra I G, ⁅X, Y⁆ = 0) :
    φ.groupLieAlgebraMap I J X = 0 := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : T2Space H := J.t2Space_of_lieGroup ∞
  refine (forall_mulInvariantExp_smul_eq_one_iff (I := J) (G := H)).1 fun t ↦ ?_
  refine (apply_mulInvariantExp_smul hφ X t).symm.trans
    (hker _ (ContinuousLinearMap.ext fun Y ↦ ?_))
  exact (tangentAd_apply _ _).symm.trans <|
    tangentAd_mulInvariantExp_smul_apply_eq_self_of_lie_eq_zero (hX Y) t

end MonoidHom

namespace TauCeti.Lie

open ContinuousLinearMap (inl fst snd apply prodMapL)

attribute [local instance] ContMDiffMul.boundarylessManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G]

/-- The representation `Ad ⊕ 1` of `G` on `𝔤 × ℝ`, as a homomorphism to the invertible operators. -/
private def adProdUnits (I : ModelWithCorners ℝ E M) (G : Type*) [TopologicalSpace G]
    [ChartedSpace M G] [Group G] [LieGroup I ∞ G] :
    G →* ((E × ℝ) →L[ℝ] (E × ℝ))ˣ :=
  MonoidHom.toHomUnits
    { toFun g := (show E →L[ℝ] E from adjointContinuousLinearMap (I := I) g).prodMap
        (ContinuousLinearMap.id ℝ ℝ)
      map_one' := ContinuousLinearMap.ext fun x ↦ Prod.ext
        (DFunLike.congr_fun (adjointContinuousLinearMap_one (I := I) (G := G)) x.1)
        (ContinuousLinearMap.id_apply (R₁ := ℝ) x.2)
      map_mul' g h := ContinuousLinearMap.ext fun x ↦ Prod.ext
        (DFunLike.congr_fun (adjointContinuousLinearMap_mul (I := I) g h) x.1)
        (ContinuousLinearMap.id_apply (R₁ := ℝ) x.2) }

private theorem adProdUnits_apply (g : G) (x : E × ℝ) :
    (adProdUnits I G g : (E × ℝ) →L[ℝ] (E × ℝ)) x =
      ((adjointContinuousLinearMap (I := I) g x.1 : E), x.2) :=
  rfl

variable [CompleteSpace E]

private theorem contMDiff_adProdUnits :
    ContMDiff I 𝓘(ℝ, (E × ℝ) →L[ℝ] (E × ℝ)) ∞ (adProdUnits I G) := by
  apply ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val
  exact ((ContinuousLinearMap.prodMapL ℝ E E ℝ ℝ).contDiff.contMDiff).comp
    ((contMDiff_adjointContinuousLinearMap (I := I) (G := G)).prodMk_space contMDiff_const)

/-- **The adjoint representation as an equivariant retract of the Lie algebra of a linear group.**
For `V = 𝔤 × ℝ` there are a smooth homomorphism `φ : G → GL(V)` which is trivial on the kernel of
`Ad`, and linear maps `N : 𝔤 → End V` and `r : End V → 𝔤` with `r ∘ N = 1` which intertwine the
adjoint action of `G` on `𝔤` with the action of `G` on `End V = Lie GL(V)` by `Ad ∘ φ`. -/
theorem exists_monoidHom_units_retract :
    ∃ (φ : G →* ((E × ℝ) →L[ℝ] (E × ℝ))ˣ) (N : E →L[ℝ] (E × ℝ) →L[ℝ] (E × ℝ))
      (r : ((E × ℝ) →L[ℝ] (E × ℝ)) →L[ℝ] E),
      ContMDiff I 𝓘(ℝ, (E × ℝ) →L[ℝ] (E × ℝ)) ∞ φ ∧
      (∀ g, adjointContinuousLinearMap (I := I) g = ContinuousLinearMap.id ℝ _ → φ g = 1) ∧
      (∀ v, r (N v) = v) ∧
      (∀ g (v : E), N (adjointContinuousLinearMap (I := I) g v) =
        adjointContinuousLinearMap (I := 𝓘(ℝ, (E × ℝ) →L[ℝ] (E × ℝ))) (φ g) (N v)) ∧
      ∀ g (T : (E × ℝ) →L[ℝ] (E × ℝ)),
        r (adjointContinuousLinearMap (I := 𝓘(ℝ, (E × ℝ) →L[ℝ] (E × ℝ))) (φ g) T) =
          adjointContinuousLinearMap (I := I) g (r T) := by
  have hAd (g : G) (T : (E × ℝ) →L[ℝ] (E × ℝ)) (x : E × ℝ) :
      (show (E × ℝ) →L[ℝ] (E × ℝ) from
        adjointContinuousLinearMap (I := 𝓘(ℝ, (E × ℝ) →L[ℝ] (E × ℝ))) (adProdUnits I G g) T) x =
          (adProdUnits I G g : (E × ℝ) →L[ℝ] (E × ℝ))
            (T ((adProdUnits I G g⁻¹ : (E × ℝ) →L[ℝ] (E × ℝ)) x)) := by
    rw [map_inv]
    exact DFunLike.congr_fun (F := (E × ℝ) →L[ℝ] (E × ℝ))
      ((tangentAd_apply _ _).symm.trans (tangentAd_units _ _)) x
  let N : E →L[ℝ] (E × ℝ) →L[ℝ] (E × ℝ) :=
    (StrongDual.smulRightL ℝ (E × ℝ) (E × ℝ) (snd ℝ E ℝ)).comp (inl ℝ E ℝ)
  have hN (v : E) (x : E × ℝ) : N v x = (x.2 • v, 0) := by simp [N]
  refine ⟨adProdUnits I G, N, (fst ℝ E ℝ).comp (apply ℝ (E × ℝ) (0, 1)), contMDiff_adProdUnits,
    fun g hg ↦ ?_, fun v ↦ ?_, fun g v ↦ ?_, fun g T ↦ ?_⟩
  · refine Units.ext (ContinuousLinearMap.ext fun x ↦ ?_)
    rw [adProdUnits_apply, hg, Units.val_one, ContinuousLinearMap.one_def,
      ContinuousLinearMap.id_apply]
    -- The remaining identity acts on `𝔤 = GroupLieAlgebra I G`, whose points `x.1 : E` are not
    -- reducibly of that type, so `rw`/`simp` cannot see it; name the identity's type instead.
    exact Prod.ext (ContinuousLinearMap.id_apply (R₁ := ℝ) (M₁ := GroupLieAlgebra I G) x.1) rfl
  · rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, hN, one_smul,
      ContinuousLinearMap.coe_fst']
  · refine ContinuousLinearMap.ext fun x ↦ ?_
    refine (hN _ x).trans (.trans ?_ ((hAd g (N v) x).trans (congrArg _ (hN v _))).symm)
    -- Both sides are computed by `adProdUnits_apply`; `Ad g` is linear.
    simp only [adProdUnits_apply]
    exact Prod.ext (map_smul (adjointContinuousLinearMap (I := I) g) x.2 v).symm rfl
  · have h : (adProdUnits I G g⁻¹ : (E × ℝ) →L[ℝ] (E × ℝ)) (0, 1) = (0, 1) := by
      rw [adProdUnits_apply]
      exact Prod.ext (map_zero (adjointContinuousLinearMap (I := I) g⁻¹)) rfl
    refine (congrArg Prod.fst (hAd g T (0, 1))).trans ?_
    rw [h, adProdUnits_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      ContinuousLinearMap.coe_fst']

end TauCeti.Lie
