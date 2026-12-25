/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiff.Sigma
public import TauCeti.Geometry.Manifold.Gluing.Basic
public import TauCeti.Geometry.Manifold.PullbackGroupoid
public import TauCeti.NumberTheory.ModularForms.AdelicComponentGroup.Holomorphic
public import TauCeti.NumberTheory.ModularForms.AdelicComponentGroup.Level.Map
public import TauCeti.Topology.Algebra.Group.Subgroup
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Sigma
import TauCeti.Topology.Constructions.SumProd

/-!
# The Riemann surface structure on the adelic quotients for `GL₂` over `ℚ`

Let `U` be a compact open subgroup of `GL₂(𝔸_f)` and let
`X_U = GL₂(ℚ)^+\(ℍ × GL₂(𝔸_f)/U)` be its level space (`TauCeti.AdelicExamples.GL2.LevelSpace`).
For every `g ∈ GL₂(𝔸_f)` the map `[z] ↦ [(z, g)]` is an open embedding `Γ_{g,U}\ℍ → X_U`, and
`Γ_{g,U}\ℍ` is a Riemann surface, the coarse quotient of `ℍ` by the image of `Γ_{g,U}` in
`PSL₂(ℝ)`. This file glues these Riemann surfaces to a complex structure on `X_U`.

All `g` are used at once, so the definition involves no choice of representatives of the double
cosets `c ∈ GL₂(ℚ)^+\GL₂(𝔸_f)/U`. The images of the pieces of `g` and `h` meet only if `h = q g u`
with `q ∈ GL₂(ℚ)^+` and `u ∈ U`, and then the pieces are glued along the biholomorphism
`Γ_{g,U}\ℍ ≃ Γ_{h,U}\ℍ`, `[z] ↦ [q z]`. For any representatives `g_c`, the homeomorphism
`⊔_c Γ_{g_c,U}\ℍ ≃ X_U` is a biholomorphism, so transporting the complex structure along it gives
the structure defined here, whatever the `g_c` are.

A map out of `X_U` is holomorphic exactly when its pullbacks along `z ↦ [(z, a)]` are holomorphic
on `ℍ`, for all `a ∈ GL₂(𝔸_f)`. So the change-of-level maps `X_{U'} → X_U` are holomorphic, and
right translation `[z, a] ↦ [z, ah]` is a biholomorphism `X_U ≃ X_{h⁻¹Uh}`.

## Main definitions

* `TauCeti.AdelicExamples.GL2.componentMapPSL U g`: the map `Γ_{g,U}\ℍ → X_U`, `[z] ↦ [(z, g)]`, on
  the quotient by the image of `Γ_{g,U}` in `PSL₂(ℝ)`.
* `TauCeti.AdelicExamples.GL2.levelSpaceChartedSpace`: the charts on `X_U`.
* `TauCeti.AdelicExamples.GL2.componentBiholomorph`: the biholomorphism `⊔_c Γ_{g_c,U}\ℍ ≃ X_U`.
* `TauCeti.AdelicExamples.GL2.levelSpaceBiholomorph`: the biholomorphism `Γ_{g,U}\ℍ ≃ X_U` when
  `det U` contains the everywhere-integral units; `levelSpaceBiholomorphOfEq` is the same for a
  group given as the image of `Γ_{g,U}`.
* `TauCeti.AdelicExamples.GL2.translateBiholomorph`: the biholomorphism `X_U ≃ X_{h⁻¹Uh}`.

## Main results

* `TauCeti.AdelicExamples.GL2.isManifold_levelSpace`: `X_U` is a complex manifold of dimension one.
  It is Hausdorff by `TauCeti.AdelicExamples.GL2.t2Space_levelSpace`.
* `TauCeti.AdelicExamples.GL2.maximalAtlas_levelSpace_eq`: it is the only complex structure for
  which the maps `Γ_{g_c,U}\ℍ → X_U` are local biholomorphisms.
* `TauCeti.AdelicExamples.GL2.maximalAtlas_pullbackChartedSpace_componentHomeomorphPSL`: the
  structure transported along `⊔_c Γ_{g_c,U}\ℍ ≃ X_U` is independent of the representatives `g_c`.
* `TauCeti.AdelicExamples.GL2.mdifferentiable_levelSpace_iff`: holomorphy of maps out of `X_U`.
* `TauCeti.AdelicExamples.GL2.mdifferentiable_levelMap`: change of level is holomorphic.

## References

* J. S. Milne, *Introduction to Shimura varieties*, revision of 16 September 2017, Lemma 5.13,
  p. 57, and the maps `Sh_{K'} → Sh_K` and `T(g)`, p. 58.
-/

public noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix MulAction Topology UpperHalfPlane
open scoped ContDiff Manifold MatrixGroups

namespace TauCeti

namespace AdelicExamples.GL2

/-! ### The components as quotients by subgroups of `PSL₂(ℝ)` -/

section Component

variable {U : Subgroup (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))} {g : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)}

/-- The images of `Γ_{g,U}` in `GL₂(ℝ)` and in `PSL₂(ℝ)` have the same orbits on `ℍ`. -/
theorem orbitRel_componentGroupReal_iff {z w : ℍ} :
    orbitRel (componentGroupReal U g) ℍ z w ↔ orbitRel (componentGroupPSL U g) ℍ z w := by
  rw [orbitRel_apply, orbitRel_apply, mem_orbit_iff, mem_orbit_iff]
  constructor
  · rintro ⟨⟨_, hx⟩, h⟩
    obtain ⟨γ, hγ, rfl⟩ := mem_componentGroupReal_iff.1 hx
    refine ⟨⟨ratPosToPSL2R ⟨γ, componentGroup_le_glpos U g hγ⟩,
      mem_componentGroupPSL_iff.2 ⟨_, hγ, rfl⟩⟩, ?_⟩
    rw [Subgroup.smul_def] at h ⊢
    exact (ratPosToPSL2R_smul _ w).trans h
  · rintro ⟨⟨_, hx⟩, h⟩
    obtain ⟨γ, hγ, rfl⟩ := mem_componentGroupPSL_iff.1 hx
    refine ⟨⟨_, map_mem_componentGroupReal_iff.2 hγ⟩, ?_⟩
    rw [Subgroup.smul_def] at h ⊢
    exact (ratPosToPSL2R_smul γ w).symm.trans h

variable (U g)

/-- The quotients of `ℍ` by the images of `Γ_{g,U}` in `PSL₂(ℝ)` and in `GL₂(ℝ)` are the same
space. -/
def componentQuotientHomeomorph :
    orbitRel.Quotient (componentGroupPSL U g) ℍ ≃ₜ orbitRel.Quotient (componentGroupReal U g) ℍ :=
  Homeomorph.Quotient.congrRight fun _ _ ↦ orbitRel_componentGroupReal_iff.symm

/-- `componentQuotientHomeomorph` sends the orbit of `z` to the orbit of `z`. -/
@[simp]
theorem componentQuotientHomeomorph_mk (z : ℍ) :
    componentQuotientHomeomorph U g (Quotient.mk _ z) = Quotient.mk _ z := by
  rw [componentQuotientHomeomorph, Homeomorph.Quotient.congrRight_mk]

/-- The map `Γ_{g,U}\ℍ → X_U` sending the orbit of `z` to the class of `(z, g)`, on the quotient by
the image of `Γ_{g,U}` in `PSL₂(ℝ)`. -/
def componentMapPSL : orbitRel.Quotient (componentGroupPSL U g) ℍ → LevelSpace U :=
  componentMap U g ∘ componentQuotientHomeomorph U g

/-- `componentMapPSL` is `componentMap` read on the quotient by the image in `PSL₂(ℝ)`. -/
theorem componentMapPSL_def :
    componentMapPSL U g = componentMap U g ∘ componentQuotientHomeomorph U g :=
  (rfl)

/-- `componentMapPSL U g` sends the orbit of `z` to the class of `(z, g)`. -/
@[simp]
theorem componentMapPSL_mk (z : ℍ) :
    componentMapPSL U g (Quotient.mk _ z) = Quotient.mk (levelSetoid U) (z, g) := by
  rw [componentMapPSL, Function.comp_apply, componentQuotientHomeomorph_mk, componentMap_mk]

/-- The composite of `ℍ → Γ_{g,U}\ℍ` and `Γ_{g,U}\ℍ → X_U` is `z ↦ [(z, g)]`. -/
theorem componentMapPSL_comp_mk :
    componentMapPSL U g ∘ Quotient.mk _ = fun z : ℍ ↦ Quotient.mk (levelSetoid U) (z, g) :=
  funext (componentMapPSL_mk U g)

variable {U}

/-- **Each component is an open subspace of the level space**: for open `U`, `[z] ↦ [(z, g)]` is an
open embedding `Γ_{g,U}\ℍ → X_U`. -/
theorem isOpenEmbedding_componentMapPSL
    (hU : IsOpen (U : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ)))) :
    IsOpenEmbedding (componentMapPSL U g) :=
  (isOpenEmbedding_componentMap hU g).comp (componentQuotientHomeomorph U g).isOpenEmbedding

/-- For `q ∈ GL₂(ℚ)^+` and `u ∈ U`, the biholomorphism `Γ_{g,U}\ℍ ≃ Γ_{qgu,U}\ℍ`, `[z] ↦ [q z]`, is
compatible with the maps to `X_U`. -/
theorem componentMapPSL_componentQuotientConjHomeomorph (q : GL(2, ℚ)⁺)
    {u : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)} (hu : u ∈ U)
    (x : orbitRel.Quotient (componentGroupPSL U g) ℍ) :
    componentMapPSL U _ (componentQuotientConjHomeomorph g q hu x) = componentMapPSL U g x := by
  induction x using Quotient.inductionOn with | _ z
  rw [componentQuotientConjHomeomorph_mk, componentMapPSL_mk, componentMapPSL_mk]
  exact (Quotient.sound ((levelSetoid_def U).2 ⟨q, q.property, u, hu, rfl, rfl⟩)).symm

variable (U)

/-- The maps `Γ_{g,U}\ℍ → X_U`, for `g ∈ GL₂(𝔸_f)`, are jointly surjective. -/
theorem exists_componentMapPSL_eq (x : LevelSpace U) : ∃ g y, componentMapPSL U g y = x := by
  induction x using Quotient.inductionOn with | _ x
  exact ⟨x.2, Quotient.mk _ x.1, componentMapPSL_mk U x.2 x.1⟩

variable {U}

/-- The maps `Γ_{rep c,U}\ℍ → X_U` are jointly surjective, for representatives `rep c` of the double
cosets. -/
theorem exists_componentMapPSL_rep_eq {rep : Components U → GL (Fin 2) (FiniteAdeleRing ℤ ℚ)}
    (hrep : ∀ c, DoubleCoset.mk glPosRat U (rep c) = c) (x : LevelSpace U) :
    ∃ c y, componentMapPSL U (rep c) y = x := by
  induction x using Quotient.inductionOn with | _ x
  obtain ⟨y, hy⟩ := mk_mem_range_componentMap U (hrep (DoubleCoset.mk glPosRat U x.2)) x.1
  refine ⟨_, (componentQuotientHomeomorph U _).symm y, ?_⟩
  rwa [componentMapPSL, Function.comp_apply, Homeomorph.apply_symm_apply]

/-- The homeomorphism `⊔_c Γ_{rep c,U}\ℍ ≃ X_U` of `componentHomeomorph`, on the quotients by the
images of the groups `Γ_{rep c,U}` in `PSL₂(ℝ)`. -/
def componentHomeomorphPSL (hU : IsOpen (U : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))))
    (rep : Components U → GL (Fin 2) (FiniteAdeleRing ℤ ℚ))
    (hrep : ∀ c, DoubleCoset.mk glPosRat U (rep c) = c) :
    (Σ c : Components U, orbitRel.Quotient (componentGroupPSL U (rep c)) ℍ) ≃ₜ LevelSpace U :=
  (Homeomorph.sigmaCongrRight fun c ↦ componentQuotientHomeomorph U (rep c)).trans
    (componentHomeomorph hU rep hrep)

/-- `componentHomeomorphPSL` sends the orbit of `z` in the component `c` to the class of
`(z, rep c)`. -/
@[simp]
theorem componentHomeomorphPSL_mk (hU : IsOpen (U : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))))
    (rep : Components U → GL (Fin 2) (FiniteAdeleRing ℤ ℚ))
    (hrep : ∀ c, DoubleCoset.mk glPosRat U (rep c) = c) (c : Components U) (z : ℍ) :
    componentHomeomorphPSL hU rep hrep ⟨c, Quotient.mk _ z⟩ =
      Quotient.mk (levelSetoid U) (z, rep c) := by
  simp [componentHomeomorphPSL]

/-- On the component `c`, `componentHomeomorphPSL` is the map `componentMapPSL U (rep c)`. -/
theorem componentHomeomorphPSL_comp_mk
    (hU : IsOpen (U : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))))
    (rep : Components U → GL (Fin 2) (FiniteAdeleRing ℤ ℚ))
    (hrep : ∀ c, DoubleCoset.mk glPosRat U (rep c) = c) (c : Components U) :
    componentHomeomorphPSL hU rep hrep ∘ Sigma.mk c = componentMapPSL U (rep c) := by
  funext x
  induction x using Quotient.inductionOn with | _ z
  rw [Function.comp_apply, componentHomeomorphPSL_mk, componentMapPSL_mk]

end Component

/-! ### The complex structure -/

section Structure

variable {U : Subgroup (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))}
  (hU : IsCompact (U : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))))
  (hU' : IsOpen (U : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))))

/-- The pieces `Γ_{g,U}\ℍ` and `Γ_{h,U}\ℍ` of `X_U` are glued along holomorphic maps: if they meet,
then `h = q g u`, and the gluing map is `[z] ↦ [q z]`. -/
private theorem exists_contMDiffAt_componentMapPSL_comp
    (g h : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) (x : orbitRel.Quotient (componentGroupPSL U g) ℍ)
    (y : orbitRel.Quotient (componentGroupPSL U h) ℍ)
    (hxy : componentMapPSL U g x = componentMapPSL U h y) :
    letI := fun g ↦ properlyDiscontinuousSMul_componentGroupPSL (g := g) hU hU'
    ∃ T : orbitRel.Quotient (componentGroupPSL U g) ℍ → orbitRel.Quotient (componentGroupPSL U h) ℍ,
      ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω T x ∧ componentMapPSL U h ∘ T =ᶠ[𝓝 x] componentMapPSL U g := by
  have := fun g ↦ properlyDiscontinuousSMul_componentGroupPSL (g := g) hU hU'
  rw [componentMapPSL_def, componentMapPSL_def] at hxy
  obtain ⟨_, hq', u, hu, rfl⟩ := DoubleCoset.eq.1 (mk_eq_mk_of_componentMap_eq U hxy)
  obtain ⟨q, hq, rfl⟩ := mem_glPosRat_iff.1 hq'
  exact ⟨componentQuotientConjHomeomorph g ⟨q, hq⟩ hu,
    (mdifferentiable_componentQuotientConjHomeomorph g ⟨q, hq⟩ hu).contMDiff x,
    .of_forall (componentMapPSL_componentQuotientConjHomeomorph g ⟨q, hq⟩ hu)⟩

/-- **The complex charts on the level space** `X_U`, for compact open `U`: the charts of the coarse
quotients `Γ_{g,U}\ℍ`, for all `g ∈ GL₂(𝔸_f)`, transported along the open embeddings
`[z] ↦ [(z, g)]`. No representatives of the components are chosen. -/
@[instance_reducible]
def levelSpaceChartedSpace : ChartedSpace ℂ (LevelSpace U) :=
  letI := fun g ↦ properlyDiscontinuousSMul_componentGroupPSL (g := g) hU hU'
  chartedSpaceOfIsOpenEmbedding (H := ℂ) (fun g ↦ isOpenEmbedding_componentMapPSL g hU')
    (exists_componentMapPSL_eq U)

/-- **The level space is a Riemann surface** for compact open `U`: its charts are compatible. -/
theorem isManifold_levelSpace :
    letI := levelSpaceChartedSpace hU hU'
    IsManifold 𝓘(ℂ) ω (LevelSpace U) :=
  letI := fun g ↦ properlyDiscontinuousSMul_componentGroupPSL (g := g) hU hU'
  isManifold_chartedSpaceOfIsOpenEmbedding _ _ (exists_contMDiffAt_componentMapPSL_comp hU hU')

/-- **Each component is an open Riemann subsurface**: the open embedding `Γ_{g,U}\ℍ → X_U` is a
local biholomorphism. -/
theorem isLocalDiffeomorph_componentMapPSL (g : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) :
    letI := fun g ↦ properlyDiscontinuousSMul_componentGroupPSL (g := g) hU hU'
    letI := levelSpaceChartedSpace hU hU'
    IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ω (componentMapPSL U g) :=
  letI := fun g ↦ properlyDiscontinuousSMul_componentGroupPSL (g := g) hU hU'
  isLocalDiffeomorph_chartedSpaceOfIsOpenEmbedding _ _
    (exists_contMDiffAt_componentMapPSL_comp hU hU') g

/-- For every `a ∈ GL₂(𝔸_f)` the map `ℍ → X_U`, `z ↦ [(z, a)]`, is holomorphic. -/
theorem mdifferentiable_mk_levelSpace (a : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) :
    letI := levelSpaceChartedSpace hU hU'
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) fun z : ℍ ↦ Quotient.mk (levelSetoid U) (z, a) := by
  have := fun g ↦ properlyDiscontinuousSMul_componentGroupPSL (g := g) hU hU'
  let := levelSpaceChartedSpace hU hU'
  rw [← componentMapPSL_comp_mk]
  exact ((isLocalDiffeomorph_componentMapPSL hU hU' a).mdifferentiable (by simp)).comp
    (Subgroup.mdifferentiable_quotientMk _)

/-- **Holomorphic maps out of the level space.** A map from `X_U` to a complex manifold is
holomorphic exactly when its pullback along `z ↦ [(z, a)]` is holomorphic on `ℍ` for every
`a ∈ GL₂(𝔸_f)`. This includes the elliptic points. -/
theorem mdifferentiable_levelSpace_iff {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
    [CompleteSpace E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℂ E' H'}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']
    {F : LevelSpace U → M'} :
    letI := levelSpaceChartedSpace hU hU'
    MDifferentiable 𝓘(ℂ) I' F ↔ ∀ a : GL (Fin 2) (FiniteAdeleRing ℤ ℚ),
      MDifferentiable 𝓘(ℂ) I' fun z : ℍ ↦ F (Quotient.mk (levelSetoid U) (z, a)) := by
  have := fun g ↦ properlyDiscontinuousSMul_componentGroupPSL (g := g) hU hU'
  let := levelSpaceChartedSpace hU hU'
  refine ⟨fun hF a ↦ hF.comp (mdifferentiable_mk_levelSpace hU hU' a), fun hF ↦ ?_⟩
  refine ((contMDiff_iff_chartedSpaceOfIsOpenEmbedding (n := ω)
    (fun g ↦ isOpenEmbedding_componentMapPSL g hU') (exists_componentMapPSL_eq U)
    (exists_contMDiffAt_componentMapPSL_comp hU hU')).2 fun a ↦
      MDifferentiable.contMDiff fun p ↦ ?_).mdifferentiable (by simp)
  induction p using Quotient.inductionOn with | _ z
  refine Subgroup.mdifferentiableAt_of_eventually_mdifferentiableAt_comp_quotientMk
    (.of_forall fun w ↦ ?_)
  rw [Function.comp_assoc, componentMapPSL_comp_mk]
  exact hF a w

/-! ### Independence of the representatives -/

variable {rep : Components U → GL (Fin 2) (FiniteAdeleRing ℤ ℚ)}
  (hrep : ∀ c, DoubleCoset.mk glPosRat U (rep c) = c)

include hrep in
/-- **Uniqueness of the complex structure.** Let `rep c` represent the double cosets `c`. A complex
structure on the space `X_U` for which the maps `Γ_{rep c,U}\ℍ → X_U` are local biholomorphisms has
the same maximal atlas as `levelSpaceChartedSpace`. -/
theorem maximalAtlas_levelSpace_eq {c' : ChartedSpace ℂ (LevelSpace U)}
    (hc' : letI := c'; IsManifold 𝓘(ℂ) ω (LevelSpace U))
    (h : ∀ c, letI := fun g ↦ properlyDiscontinuousSMul_componentGroupPSL (g := g) hU hU'
      letI := c'
      IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ω (componentMapPSL U (rep c))) :
    (letI := c'; IsManifold.maximalAtlas 𝓘(ℂ) ω (LevelSpace U)) =
      (letI := levelSpaceChartedSpace hU hU'; IsManifold.maximalAtlas 𝓘(ℂ) ω (LevelSpace U)) :=
  letI := fun g ↦ properlyDiscontinuousSMul_componentGroupPSL (g := g) hU hU'
  maximalAtlas_eq_of_forall_isLocalDiffeomorph (exists_componentMapPSL_rep_eq hrep) hc'
    (isManifold_levelSpace hU hU') h fun c ↦ isLocalDiffeomorph_componentMapPSL hU hU' (rep c)

/-- **The transported complex structure does not depend on the representatives.** For all
representatives `rep c` of the double cosets, the complex structure transported from
`⊔_c Γ_{rep c,U}\ℍ` along `componentHomeomorphPSL` has the same maximal atlas as
`levelSpaceChartedSpace`. -/
theorem maximalAtlas_pullbackChartedSpace_componentHomeomorphPSL :
    (letI := fun g ↦ properlyDiscontinuousSMul_componentGroupPSL (g := g) hU hU'
     letI := (componentHomeomorphPSL hU' rep hrep).symm.pullbackChartedSpace (H := ℂ)
     IsManifold.maximalAtlas 𝓘(ℂ) ω (LevelSpace U)) =
      (letI := levelSpaceChartedSpace hU hU'; IsManifold.maximalAtlas 𝓘(ℂ) ω (LevelSpace U)) := by
  have := fun g ↦ properlyDiscontinuousSMul_componentGroupPSL (g := g) hU hU'
  set e := componentHomeomorphPSL hU' rep hrep with he
  refine maximalAtlas_levelSpace_eq hU hU' hrep (e.symm.pullback_isManifold 𝓘(ℂ) ω) fun c ↦ ?_
  let := e.symm.pullbackChartedSpace (H := ℂ)
  -- The map of the component `c` is its inclusion followed by the diffeomorphism `e`.
  have hcomp : ⇑(e.symm.pullbackDiffeomorph 𝓘(ℂ) ω).symm ∘ Sigma.mk c =
      componentMapPSL U (rep c) := by
    rw [Homeomorph.coe_pullbackDiffeomorph_symm, Homeomorph.symm_symm, he,
      componentHomeomorphPSL_comp_mk]
  rw [← hcomp]
  exact fun x ↦ (isLocalDiffeomorph_sigmaMk c x).comp
    (hg := (e.symm.pullbackDiffeomorph 𝓘(ℂ) ω).symm.isLocalDiffeomorph _)

/-- **The level space is the disjoint union of its components as a Riemann surface**: for all
representatives `rep c` of the double cosets, `[z] ↦ [(z, rep c)]` is a biholomorphism
`⊔_c Γ_{rep c,U}\ℍ ≃ X_U`. -/
def componentBiholomorph :
    letI := fun g ↦ properlyDiscontinuousSMul_componentGroupPSL (g := g) hU hU'
    letI := levelSpaceChartedSpace hU hU'
    (Σ c : Components U, orbitRel.Quotient (componentGroupPSL U (rep c)) ℍ)
      ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ LevelSpace U :=
  letI := fun g ↦ properlyDiscontinuousSMul_componentGroupPSL (g := g) hU hU'
  letI := levelSpaceChartedSpace hU hU'
  (diffeomorphOfForallIsLocalDiffeomorphEquiv (φ := fun c ↦ Sigma.mk c)
    (fun x ↦ ⟨x.1, x.2, rfl⟩) (componentHomeomorphPSL hU' rep hrep).symm.toEquiv
    isLocalDiffeomorph_sigmaMk fun c ↦ by
      have h : (componentHomeomorphPSL hU' rep hrep).symm.toEquiv.symm ∘ Sigma.mk c =
          componentMapPSL U (rep c) := componentHomeomorphPSL_comp_mk hU' rep hrep c
      rw [h]
      exact isLocalDiffeomorph_componentMapPSL hU hU' (rep c)).symm

/-- The underlying map of `componentBiholomorph` is the homeomorphism `componentHomeomorphPSL`. -/
@[simp]
theorem coe_componentBiholomorph :
    letI := fun g ↦ properlyDiscontinuousSMul_componentGroupPSL (g := g) hU hU'
    letI := levelSpaceChartedSpace hU hU'
    ⇑(componentBiholomorph hU hU' hrep) = componentHomeomorphPSL hU' rep hrep :=
  letI := fun g ↦ properlyDiscontinuousSMul_componentGroupPSL (g := g) hU hU'
  letI := levelSpaceChartedSpace hU hU'
  coe_diffeomorphOfForallIsLocalDiffeomorphEquiv_symm ..

/-- The underlying map of the inverse of `componentBiholomorph` is the inverse of the homeomorphism
`componentHomeomorphPSL`. -/
@[simp]
theorem coe_componentBiholomorph_symm :
    letI := fun g ↦ properlyDiscontinuousSMul_componentGroupPSL (g := g) hU hU'
    letI := levelSpaceChartedSpace hU hU'
    ⇑(componentBiholomorph hU hU' hrep).symm = (componentHomeomorphPSL hU' rep hrep).symm :=
  letI := fun g ↦ properlyDiscontinuousSMul_componentGroupPSL (g := g) hU hU'
  letI := levelSpaceChartedSpace hU hU'
  coe_diffeomorphOfForallIsLocalDiffeomorphEquiv ..

/-- If `U` is open and `det U` contains the everywhere-integral units, then `[z] ↦ [(z, g)]` is a
bijection `Γ_{g,U}\ℍ → X_U` for every `g ∈ GL₂(𝔸_f)`. -/
theorem bijective_componentMapPSL (hU' : IsOpen (U : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))))
    (hdet : integralUnits ℤ ℚ ≤ U.map GeneralLinearGroup.det)
    (g : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) : Function.Bijective (componentMapPSL U g) := by
  have h : ⇑(levelSpaceHomeomorph hU' hdet g) = componentMap U g :=
    funext (levelSpaceHomeomorph_apply hU' hdet g)
  rw [componentMapPSL_def, ← h]
  exact (levelSpaceHomeomorph hU' hdet g).bijective.comp (componentQuotientHomeomorph U g).bijective

/-- **A connected level space.** If `det U` contains the everywhere-integral units, then
`[z] ↦ [(z, g)]` is a biholomorphism `Γ_{g,U}\ℍ ≃ X_U` for every `g ∈ GL₂(𝔸_f)`. -/
def levelSpaceBiholomorph (hdet : integralUnits ℤ ℚ ≤ U.map GeneralLinearGroup.det)
    (g : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) :
    letI := fun g ↦ properlyDiscontinuousSMul_componentGroupPSL (g := g) hU hU'
    letI := levelSpaceChartedSpace hU hU'
    orbitRel.Quotient (componentGroupPSL U g) ℍ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ LevelSpace U :=
  letI := fun g ↦ properlyDiscontinuousSMul_componentGroupPSL (g := g) hU hU'
  letI := levelSpaceChartedSpace hU hU'
  (isLocalDiffeomorph_componentMapPSL hU hU' g).diffeomorphOfBijective
    (bijective_componentMapPSL hU' hdet g)

/-- `levelSpaceBiholomorph` is the map `componentMapPSL U g`. -/
@[simp]
theorem coe_levelSpaceBiholomorph (hdet : integralUnits ℤ ℚ ≤ U.map GeneralLinearGroup.det)
    (g : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) :
    letI := fun g ↦ properlyDiscontinuousSMul_componentGroupPSL (g := g) hU hU'
    letI := levelSpaceChartedSpace hU hU'
    ⇑(levelSpaceBiholomorph hU hU' hdet g) = componentMapPSL U g :=
  letI := fun g ↦ properlyDiscontinuousSMul_componentGroupPSL (g := g) hU hU'
  letI := levelSpaceChartedSpace hU hU'
  IsLocalDiffeomorph.coe_diffeomorphOfBijective _ _

section OfEq

variable {Γ : Subgroup PSL(2, ℝ)} [ProperlyDiscontinuousSMul Γ ℍ]
  {g : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)}

/-- `levelSpaceBiholomorph` for a group `Γ ≤ PSL₂(ℝ)` that is known to be the image of `Γ_{g,U}`:
if `det U` contains the everywhere-integral units, then `[z] ↦ [(z, g)]` is a biholomorphism
`Γ\ℍ ≃ X_U`. -/
def levelSpaceBiholomorphOfEq (hdet : integralUnits ℤ ℚ ≤ U.map GeneralLinearGroup.det)
    (hΓ : componentGroupPSL U g = Γ) :
    letI := levelSpaceChartedSpace hU hU'
    orbitRel.Quotient Γ ℍ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ LevelSpace U := by
  subst hΓ
  exact levelSpaceBiholomorph hU hU' hdet g

/-- `levelSpaceBiholomorphOfEq` sends the orbit of `z` to the class of `(z, g)`. -/
@[simp]
theorem levelSpaceBiholomorphOfEq_mk (hdet : integralUnits ℤ ℚ ≤ U.map GeneralLinearGroup.det)
    (hΓ : componentGroupPSL U g = Γ) (z : ℍ) :
    letI := levelSpaceChartedSpace hU hU'
    levelSpaceBiholomorphOfEq hU hU' hdet hΓ (Quotient.mk _ z) =
      Quotient.mk (levelSetoid U) (z, g) := by
  subst hΓ
  rw [levelSpaceBiholomorphOfEq, coe_levelSpaceBiholomorph, componentMapPSL_mk]

end OfEq

end Structure

/-! ### Change of level and right translation -/

section Maps

variable {U U' : Subgroup (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))}

/-- **The change-of-level map `X_{U'} → X_U` is holomorphic** for `U'` open, `U` compact and
`U' ≤ U`; then both are compact open, so both level spaces are Riemann surfaces. -/
theorem mdifferentiable_levelMap
    (hU : IsCompact (U : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))))
    (hU' : IsOpen (U' : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ)))) (h : U' ≤ U) :
    letI := levelSpaceChartedSpace (hU.of_isClosed_subset (U'.isClosed_of_isOpen hU') h) hU'
    letI := levelSpaceChartedSpace hU (U'.isOpen_mono h hU')
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (levelMap h) := by
  let := levelSpaceChartedSpace (hU.of_isClosed_subset (U'.isClosed_of_isOpen hU') h) hU'
  let := levelSpaceChartedSpace hU (U'.isOpen_mono h hU')
  have := isManifold_levelSpace hU (U'.isOpen_mono h hU')
  refine (mdifferentiable_levelSpace_iff _ hU').2 fun a ↦ ?_
  simpa only [levelMap_mk] using mdifferentiable_mk_levelSpace hU (U'.isOpen_mono h hU') a

/-- **Right translation is a biholomorphism** `X_U ≃ X_{h⁻¹Uh}`, sending the class of `(z, a)` to
the class of `(z, ah)`, for compact open `U` and `h ∈ GL₂(𝔸_f)`. -/
def translateBiholomorph (hU : IsCompact (U : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))))
    (hU' : IsOpen (U : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))))
    (h : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) :
    letI := levelSpaceChartedSpace hU hU'
    letI := levelSpaceChartedSpace (U := U.map (MulAut.conj h⁻¹ : _ →* _))
      (Subgroup.isCompact_conj_smul h⁻¹ hU) ((Subgroup.isOpen_map_conj_iff h⁻¹).2 hU')
    LevelSpace U ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ LevelSpace (U.map (MulAut.conj h⁻¹ : _ →* _)) :=
  haveI hV : IsCompact ((U.map (MulAut.conj h⁻¹ : _ →* _) :
      Subgroup (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))) : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))) :=
    Subgroup.isCompact_conj_smul h⁻¹ hU
  haveI hV' := (Subgroup.isOpen_map_conj_iff h⁻¹).2 hU'
  letI := levelSpaceChartedSpace hU hU'
  letI := levelSpaceChartedSpace hV hV'
  haveI := isManifold_levelSpace hU hU'
  haveI := isManifold_levelSpace hV hV'
  { toEquiv := (translate U h).toEquiv
    contMDiff_toFun := MDifferentiable.contMDiff <|
      (mdifferentiable_levelSpace_iff hU hU').2 fun a z ↦
        (mdifferentiable_mk_levelSpace hV hV' (a * h) z).congr_of_eventuallyEq
          (.of_forall fun w ↦ translate_mk h (w, a))
    contMDiff_invFun := MDifferentiable.contMDiff <|
      (mdifferentiable_levelSpace_iff hV hV').2 fun a z ↦
        (mdifferentiable_mk_levelSpace hU hU' (a * h⁻¹) z).congr_of_eventuallyEq
          (.of_forall fun w ↦ translate_symm_mk h (w, a)) }

/-- The underlying map of `translateBiholomorph` is the homeomorphism `translate`. -/
@[simp]
theorem coe_translateBiholomorph (hU : IsCompact (U : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))))
    (hU' : IsOpen (U : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))))
    (h : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) :
    letI := levelSpaceChartedSpace hU hU'
    letI := levelSpaceChartedSpace (U := U.map (MulAut.conj h⁻¹ : _ →* _))
      (Subgroup.isCompact_conj_smul h⁻¹ hU) ((Subgroup.isOpen_map_conj_iff h⁻¹).2 hU')
    ⇑(translateBiholomorph hU hU' h) = translate U h :=
  (rfl)

/-- The underlying map of the inverse of `translateBiholomorph` is the inverse of the homeomorphism
`translate`. -/
@[simp]
theorem coe_translateBiholomorph_symm
    (hU : IsCompact (U : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))))
    (hU' : IsOpen (U : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))))
    (h : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) :
    letI := levelSpaceChartedSpace hU hU'
    letI := levelSpaceChartedSpace (U := U.map (MulAut.conj h⁻¹ : _ →* _))
      (Subgroup.isCompact_conj_smul h⁻¹ hU) ((Subgroup.isOpen_map_conj_iff h⁻¹).2 hU')
    ⇑(translateBiholomorph hU hU' h).symm = (translate U h).symm :=
  (rfl)

end Maps

end AdelicExamples.GL2

end TauCeti
