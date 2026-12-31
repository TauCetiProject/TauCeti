/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RepresentationTheory.Semisimple
public import TauCeti.Geometry.Lie.Adjoint.Basic

import TauCeti.Geometry.Lie.Adjoint.Infinitesimal
import TauCeti.Geometry.Lie.Adjoint.Smooth
import TauCeti.Geometry.Lie.InvariantVectorField.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.RepresentationTheory.Compact.Semisimple

/-!
# The adjoint and coadjoint representations on the tangent Lie algebra

The tangent-space adjoint maps `Ad_g = d(conj_g)_1` of a Lie group `G` form a representation of
`G` on its tangent Lie algebra `𝔤 = GroupLieAlgebra I G`
(`TauCeti.Lie.adjointRepresentation`). Its dual is the **coadjoint representation** of `G` on
`𝔤* = Module.Dual 𝕜 𝔤` (`TauCeti.Lie.coadjointRepresentation`),

`Ad*_g ν = ν ∘ Ad_{g⁻¹}`,

built with Mathlib's `Representation.dual`. The coadjoint action is the action against which
moment maps of Hamiltonian group actions are equivariant.

## Main definitions

* `TauCeti.Lie.adjointRepresentation`: the representation `g ↦ Ad_g` of `G` on `𝔤`.
* `TauCeti.Lie.coadjointRepresentation`: the representation `g ↦ Ad*_g` of `G` on `𝔤*`.

## Main results

* `TauCeti.Lie.isTrivial_adjointRepresentation`, `TauCeti.Lie.coadjointRepresentation_eq_one`,
  `TauCeti.Lie.isTrivial_coadjointRepresentation`: the adjoint and coadjoint actions of a
  commutative Lie group are trivial.
* `TauCeti.Lie.coadjointRepresentation_apply_comp_tangentAd`: the translate `Ad*_g ν` pulls back
  along the adjoint automorphism `Ad_g` to `ν`.
* `TauCeti.Lie.continuous_adjointRepresentation_apply`: for a `C¹` Lie group, the adjoint
  action `(g, X) ↦ Ad_g X` on `𝔤` is jointly continuous.
* `TauCeti.Lie.contMDiff_coadjointRepresentation_apply`: for a smooth real Lie group with
  finite-dimensional model, each component `g ↦ (Ad*_g ν) ξ` of the coadjoint action is smooth.
* `TauCeti.Lie.continuous_toContinuousLinearMap_coadjointRepresentation_apply`: for a bilinear
  form `B`, the covector `Ad*_g (B q)` is jointly continuous in `(q, g)`.
* `TauCeti.Lie.eventually_forall_toContinuousLinearMap_coadjointRepresentation_mem`: for a compact
  group, `Ad*_g (B q)` is small for all `g` at once when `q` is near `0`.
* `TauCeti.Lie.mvfderiv_coadjointRepresentation_apply_one`: the derivative at the identity of
  `g ↦ (Ad*_g ν) ξ` in the direction `η` is `ν ⁅ξ, η⁆`.
* `TauCeti.Lie.isSemisimpleRepresentation_adjointRepresentation_comp_subtype`: the adjoint
  representation of a compact subgroup is semisimple.
* `TauCeti.Lie.coadjointRepresentation_apply_mem_dualAnnihilator`,
  `TauCeti.Lie.eq_zero_of_forall_coadjointRepresentation_apply_lie_eq_zero`: if `Ad_g` and
  `Ad_{g⁻¹}` preserve a subspace `S`, then `Ad*_g` preserves the annihilator `S°` and the
  nondegeneracy on `S` of Kirillov forms.

## References

* Jerrold Marsden and Tudor Ratiu, *Introduction to Mechanics and Symmetry*, second edition,
  §9.3 (the adjoint and coadjoint actions).
-/

public section

noncomputable section

namespace TauCeti.Lie

open scoped Manifold ContDiff Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I 1 G]

variable (𝕜 I G) in
/-- The **adjoint representation** of a Lie group `G` on its tangent Lie algebra: `g` acts by the
differential `Ad_g` of conjugation by `g` at the identity. -/
def adjointRepresentation : Representation 𝕜 G (GroupLieAlgebra I G) where
  toFun g := adjointContinuousLinearMap (I := I) g
  map_one' := by
    ext X
    simp
  map_mul' g h := by
    ext X
    simp

@[simp]
theorem adjointRepresentation_apply (g : G) (X : GroupLieAlgebra I G) :
    adjointRepresentation 𝕜 I G g X = adjointContinuousLinearMap (I := I) g X :=
  (rfl)

/-- The adjoint representation of a commutative Lie group is trivial. -/
instance isTrivial_adjointRepresentation [IsMulCommutative G] :
    (adjointRepresentation 𝕜 I G).IsTrivial where
  out g := LinearMap.ext fun X ↦ by simp

/-- The adjoint representation of a `C¹` Lie group acts continuously on its tangent Lie algebra. -/
theorem continuous_adjointRepresentation_apply :
    Continuous fun p : G × GroupLieAlgebra I G ↦ adjointRepresentation 𝕜 I G p.1 p.2 := by
  simpa only [adjointRepresentation_apply] using
    continuous_uncurry_adjointContinuousLinearMap (I := I) (G := G)

variable (𝕜 I G) in
/-- The **coadjoint representation** of a Lie group `G` on the dual `𝔤*` of its tangent Lie
algebra: `Ad*_g ν = ν ∘ Ad_{g⁻¹}`. -/
def coadjointRepresentation : Representation 𝕜 G (Module.Dual 𝕜 (GroupLieAlgebra I G)) :=
  (adjointRepresentation 𝕜 I G).dual

/-- The coadjoint representation is the dual of the adjoint representation. -/
theorem coadjointRepresentation_def :
    coadjointRepresentation 𝕜 I G = (adjointRepresentation 𝕜 I G).dual :=
  (rfl)

@[simp]
theorem coadjointRepresentation_apply (g : G) (ν : Module.Dual 𝕜 (GroupLieAlgebra I G))
    (X : GroupLieAlgebra I G) :
    coadjointRepresentation 𝕜 I G g ν X = ν (adjointContinuousLinearMap (I := I) g⁻¹ X) :=
  (rfl)

/-- **The coadjoint action of a commutative Lie group is trivial**, since its adjoint action is
(`TauCeti.Lie.adjointContinuousLinearMap_eq_id`). -/
@[simp]
theorem coadjointRepresentation_eq_one [IsMulCommutative G] (g : G) :
    coadjointRepresentation 𝕜 I G g = 1 := by
  ext ν X
  simp

/-- The coadjoint representation of a commutative Lie group is trivial: every coadjoint orbit is
a point. -/
instance isTrivial_coadjointRepresentation [IsMulCommutative G] :
    (coadjointRepresentation 𝕜 I G).IsTrivial where
  out g := coadjointRepresentation_eq_one g

omit [LieGroup I 1 G] in
/-- A linear form on the Lie algebra `𝔤`, read as a continuous linear form on the model space `E`,
takes the same values. `LinearMap.coe_toContinuousLinearMap'` does not fire on this form, since
`Module.Dual 𝕜 (GroupLieAlgebra I G)` is not syntactically `E →ₗ[𝕜] 𝕜`. -/
@[simp]
theorem toContinuousLinearMap_dual_apply [CompleteSpace 𝕜] [FiniteDimensional 𝕜 E]
    (φ : Module.Dual 𝕜 (GroupLieAlgebra I G)) (Z : GroupLieAlgebra I G) :
    (LinearMap.toContinuousLinearMap φ : E →L[𝕜] 𝕜) Z = φ Z :=
  rfl

section TangentAd

variable [CompleteSpace E] [LieGroup I (minSmoothness 𝕜 3) G]

/-- The translate `Ad*_g ν = ν ∘ Ad_{g⁻¹}` pulls back along the adjoint automorphism `Ad_g` to
`ν`. -/
@[simp]
theorem coadjointRepresentation_apply_comp_tangentAd (g : G)
    (ν : Module.Dual 𝕜 (GroupLieAlgebra I G)) :
    (coadjointRepresentation 𝕜 I G g ν).comp
        ((tangentAd (I := I) g : GroupLieAlgebra I G →ₗ⁅𝕜⁆ GroupLieAlgebra I G) :
          GroupLieAlgebra I G →ₗ[𝕜] GroupLieAlgebra I G) = ν := by
  ext X
  simp only [LinearMap.comp_apply, LieHom.coe_toLinearMap, LieEquiv.coe_toLieHom, tangentAd_apply,
    coadjointRepresentation_apply]
  rw [adjointContinuousLinearMap_inv_adjointContinuousLinearMap]

end TangentAd

section Smooth

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

/-- Each component `g ↦ (Ad*_g ν) ξ = ν (Ad_{g⁻¹} ξ)` of the coadjoint action of a smooth real Lie
group with finite-dimensional model is smooth. -/
theorem contMDiff_coadjointRepresentation_apply (ν : Module.Dual ℝ (GroupLieAlgebra I G))
    (ξ : GroupLieAlgebra I G) :
    ContMDiff I 𝓘(ℝ) ∞ fun g : G ↦ coadjointRepresentation ℝ I G g ν ξ := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  -- `GroupLieAlgebra I G` is the model space `E`, on which the functional `ν` is continuous.
  refine ((LinearMap.toContinuousLinearMap (show E →ₗ[ℝ] ℝ from ν)).contDiff.comp_contMDiff
    ((contMDiff_tangentAd_apply_const (I := I) (G := G) (show E from ξ)).comp
      (contMDiff_inv I ∞))).congr fun g ↦ ?_
  rw [coadjointRepresentation_apply, Function.comp_apply, Function.comp_apply, tangentAd_apply,
    LinearMap.coe_toContinuousLinearMap']
  -- The two sides differ only by the `show E from` ascriptions: `ν` is applied once through the
  -- module structure of `GroupLieAlgebra I G` and once through that of `E`, which are the same.
  rfl

/-- **The coadjoint action on the covectors of a bilinear form is jointly continuous.** For a
smooth real Lie group with finite-dimensional model and a bilinear form `B` on `𝔤`, the covector
`Ad*_g (B q)`, as a continuous functional, is continuous in `(q, g)`. -/
theorem continuous_toContinuousLinearMap_coadjointRepresentation_apply
    (B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)) :
    Continuous fun z : GroupLieAlgebra I G × G ↦ (LinearMap.toContinuousLinearMap
      (coadjointRepresentation ℝ I G z.2 (B z.1)) : StrongDual ℝ E) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let L : GroupLieAlgebra I G →ₗ[ℝ] StrongDual ℝ E :=
    (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).toLinearMap ∘ₗ B
  have hL : Continuous L := LinearMap.continuous_of_finiteDimensional L
  have hA := (contMDiff_adjointContinuousLinearMap (I := I) (G := G)).continuous
  have hc : Continuous fun z : GroupLieAlgebra I G × G ↦ (L z.1).comp
      (show E →L[ℝ] E from adjointContinuousLinearMap (I := I) z.2⁻¹) :=
    (hL.comp continuous_fst).clm_comp (hA.comp continuous_snd.inv)
  -- The curried map is `(q, g) ↦ L q ∘ Ad_{g⁻¹}`, by definition of the coadjoint action.
  exact hc.congr fun z ↦ ContinuousLinearMap.ext fun ξ ↦
    (coadjointRepresentation_apply z.2 _ ξ).symm

/-- **The coadjoint action of a compact group is uniformly small near zero.** For a compact smooth
real Lie group and a bilinear form `B` on `𝔤`, if `q` is near `0`, then all the covectors
`Ad*_g (B q)`, with `g` in the group, lie in a given neighbourhood of zero. -/
theorem eventually_forall_toContinuousLinearMap_coadjointRepresentation_mem [CompactSpace G]
    (B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)) {W : Set (StrongDual ℝ E)} (hW : W ∈ 𝓝 0) :
    ∀ᶠ q in 𝓝 (0 : GroupLieAlgebra I G), ∀ g : G, (LinearMap.toContinuousLinearMap
      (coadjointRepresentation ℝ I G g (B q)) : StrongDual ℝ E) ∈ W := by
  refine (isCompact_univ.eventually_forall_of_forall_eventually
    (x₀ := (0 : GroupLieAlgebra I G)) (P := fun q g ↦ (LinearMap.toContinuousLinearMap
      (coadjointRepresentation ℝ I G g (B q)) : StrongDual ℝ E) ∈ W) fun g _ ↦ ?_).mono
    fun q hq g ↦ hq g (Set.mem_univ g)
  refine ((continuous_toContinuousLinearMap_coadjointRepresentation_apply B).tendsto' (0, g) 0
    ?_).eventually_mem hW
  have h0 : coadjointRepresentation ℝ I G g (B 0) = 0 := by rw [map_zero, map_zero]
  exact (congrArg (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)) h0).trans
    (map_zero _)

/-- The derivative at the identity of the component `g ↦ (Ad*_g ν) ξ = ν (Ad_{g⁻¹} ξ)` of the
coadjoint action, in the direction `η`, is `ν ⁅ξ, η⁆`. -/
theorem mvfderiv_coadjointRepresentation_apply_one (ν : Module.Dual ℝ (GroupLieAlgebra I G))
    (ξ η : GroupLieAlgebra I G) :
    mvfderiv I (fun g : G ↦ coadjointRepresentation ℝ I G g ν ξ) 1 η = ν ⁅ξ, η⁆ := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  simp only [coadjointRepresentation_apply, ← tangentAd_apply]
  -- `GroupLieAlgebra I G` reduces definitionally to the model `E`; the `show E from` ascriptions
  -- below expose that model to the manifold derivative API and view `ν` as a linear functional
  -- on `E`.
  -- `g ↦ Ad_g ξ`, viewed as a map into the model `E`, and inversion are differentiable at `1`.
  have hT : MDifferentiableAt I 𝓘(ℝ, E) (fun g : G ↦ show E from tangentAd (I := I) g ξ) 1 :=
    (contMDiff_tangentAd_apply_const (I := I) (G := G) (show E from ξ)).mdifferentiableAt
      (by simp)
  have hinv : MDifferentiableAt I I (fun g : G ↦ g⁻¹) 1 :=
    (contMDiff_inv I 1).mdifferentiableAt one_ne_zero
  have hAd := mvfderiv_tangentAd_apply_one (I := I) (G := G) (-η) ξ
  dsimp only at hAd
  -- Chain rule through the continuous functional `ν` and inversion: the derivative is
  -- `ν (ad (-η) ξ) = ν ⁅ξ, η⁆`.
  let φ := LinearMap.toContinuousLinearMap (show E →ₗ[ℝ] ℝ from ν)
  have hcomp := mvfderiv_comp_apply_of_differentiableAt (I := I) (φ := φ)
    (g := (fun g : G ↦ show E from tangentAd (I := I) g ξ) ∘ fun g : G ↦ g⁻¹)
    φ.differentiableAt (hT.comp_of_eq (1 : G) hinv inv_one) η
  rw [φ.fderiv, mvfderiv_comp_apply_of_eq (1 : G) hT hinv inv_one,
    GroupLieAlgebra.mfderiv_inv_one_apply, hAd] at hcomp
  rw [← lie_skew, ← neg_lie]
  exact hcomp

/-- **The adjoint representation of a compact subgroup is semisimple.** The adjoint action of a
compact subgroup `K` of a smooth real Lie group with finite-dimensional model is continuous, hence
completely reducible (`Representation.isSemisimpleRepresentation_of_continuous`). -/
theorem isSemisimpleRepresentation_adjointRepresentation_comp_subtype {K : Subgroup G}
    (hK : IsCompact (K : Set G)) :
    Representation.IsSemisimpleRepresentation ((adjointRepresentation ℝ I G).comp K.subtype) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  refine Representation.isSemisimpleRepresentation_of_continuous _ fun f ξ ↦ ?_
  simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, adjointRepresentation_apply]
  exact (LinearMap.continuous_of_finiteDimensional f).comp
    (((contMDiff_adjointContinuousLinearMap (I := I) (G := G)).continuous.comp
      continuous_subtypeVal).clm_apply continuous_const)

/-! ### Subspaces preserved by the adjoint action -/

omit [FiniteDimensional ℝ E] in
/-- If `Ad_{g⁻¹}` maps `S` into itself, then the coadjoint action `Ad*_g ν = ν ∘ Ad_{g⁻¹}` maps the
annihilator `S°` into itself. -/
theorem coadjointRepresentation_apply_mem_dualAnnihilator {S : Submodule ℝ (GroupLieAlgebra I G)}
    {g : G} (hg : ∀ Z ∈ S, adjointContinuousLinearMap (I := I) g⁻¹ Z ∈ S)
    {ν : Module.Dual ℝ (GroupLieAlgebra I G)} (hν : ν ∈ S.dualAnnihilator) :
    coadjointRepresentation ℝ I G g ν ∈ S.dualAnnihilator := by
  rw [Submodule.mem_dualAnnihilator] at hν ⊢
  intro Z hZ
  rw [coadjointRepresentation_apply]
  exact hν _ (hg Z hZ)

/-- **The coadjoint action preserves nondegenerate Kirillov forms.** If `Ad_g` and `Ad_{g⁻¹}` map
`S` into itself and the Kirillov form `(Z, Z') ↦ ν ⁅Z, Z'⁆` is nondegenerate on `S`, then so is
the Kirillov form of `Ad*_g ν`: `Ad_{g⁻¹}` is a Lie algebra automorphism mapping `S` onto `S`. -/
theorem eq_zero_of_forall_coadjointRepresentation_apply_lie_eq_zero
    {S : Submodule ℝ (GroupLieAlgebra I G)} {g : G}
    (hg : ∀ Z ∈ S, adjointContinuousLinearMap (I := I) g Z ∈ S)
    (hg' : ∀ Z ∈ S, adjointContinuousLinearMap (I := I) g⁻¹ Z ∈ S)
    {ν : Module.Dual ℝ (GroupLieAlgebra I G)} (hν : ∀ Z ∈ S, (∀ Z' ∈ S, ν ⁅Z, Z'⁆ = 0) → Z = 0)
    {Z : GroupLieAlgebra I G} (hZ : Z ∈ S)
    (h0 : ∀ Z' ∈ S, coadjointRepresentation ℝ I G g ν ⁅Z, Z'⁆ = 0) : Z = 0 := by
  have h : adjointContinuousLinearMap (I := I) g⁻¹ Z = 0 := by
    refine hν _ (hg' Z hZ) fun W hW ↦ ?_
    have hW' := h0 _ (hg W hW)
    rwa [coadjointRepresentation_apply, adjointContinuousLinearMap_lie,
      adjointContinuousLinearMap_inv_adjointContinuousLinearMap] at hW'
  rw [← adjointContinuousLinearMap_adjointContinuousLinearMap_inv g Z, h, map_zero]

end Smooth

end TauCeti.Lie
