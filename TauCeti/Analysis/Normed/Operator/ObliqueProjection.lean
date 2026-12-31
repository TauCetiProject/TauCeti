/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
import TauCeti.Analysis.Normed.Module.FiniteDimension

/-!
# Correcting a finite-rank operator to a projection

A bounded map into a finite-dimensional subspace that is bounded below there can be
corrected to a projection without changing its fibres. The explicit bound allows the
same construction on a family of subspaces of increasing dimension. In particular this
is the inverse restriction step for constructing commuting finite element projections
(Ern and Guermond, *Finite Elements I*, Theorem 23.12).
-/

public section

namespace ContinuousLinearMap

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- If `T` maps into a finite-dimensional subspace `S` and has lower bound `c > 0` on
`S`, each fibre of `T` meets `S` at the value of a bounded projection of norm at most
`‖T‖ / c`. No completeness of the scalar field or ambient space is needed. -/
theorem exists_isProj_of_mul_norm_le (T : E →L[𝕜] E) {S : Submodule 𝕜 E}
    [FiniteDimensional 𝕜 S] (hS : ∀ x, T x ∈ S) {c : ℝ} (hc : 0 < c)
    (hl : ∀ x ∈ S, c * ‖x‖ ≤ ‖T x‖) :
    ∃ P : E →L[𝕜] E, LinearMap.IsProj S P ∧ ‖P‖ ≤ ‖T‖ / c ∧
      ∀ x y, P x = P y ↔ T x = T y := by
  let R := T.toLinearMap.codRestrict S hS
  have hR (x : E) : ‖R x‖ = ‖T x‖ := by
    rw [← Submodule.norm_coe, LinearMap.codRestrict_apply, coe_coe]
  obtain ⟨G, hAG, hGA, hG⟩ := LinearMap.exists_comp_eq_id_of_mul_norm_le
    (C := R.comp S.subtype) hc fun v ↦ by
      rw [LinearMap.comp_apply, Submodule.subtype_apply, hR, ← Submodule.norm_coe v]
      exact hl v v.property
  have hb (x : E) : ‖(S.subtype.comp (G.comp R)) x‖ ≤ ‖T‖ / c * ‖x‖ := by
    rw [LinearMap.comp_apply, Submodule.subtype_apply, Submodule.norm_coe, LinearMap.comp_apply,
      div_eq_inv_mul, mul_assoc]
    apply (hG _).trans
    rw [hR]
    exact mul_le_mul_of_nonneg_left (T.le_opNorm x) (by positivity)
  refine ⟨(S.subtype.comp (G.comp R)).mkContinuous _ hb, ⟨fun x ↦ (G (R x)).property, ?_⟩,
    LinearMap.mkContinuous_norm_le _ (by positivity) _, ?_⟩
  · intro x hx
    simpa only [LinearMap.mkContinuous_apply, LinearMap.comp_apply, Submodule.subtype_apply,
      LinearMap.id_apply] using congrArg Subtype.val (LinearMap.congr_fun hGA ⟨x, hx⟩)
  · intro x y
    have hinj := LinearMap.injective_of_comp_eq_id _ _ hAG
    simp only [LinearMap.mkContinuous_apply, LinearMap.comp_apply, Submodule.subtype_apply,
      Subtype.val_inj, hinj.eq_iff]
    rw [Subtype.ext_iff, LinearMap.codRestrict_apply, LinearMap.codRestrict_apply, coe_coe]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Correct two approximations preserving a single-valued graph to bounded projections.
Each point of the first subspace must have a graph value in the second. The projected
pair belongs to the graph exactly when the approximating pair does. -/
theorem exists_commutingProjection_of_mul_norm_le (T : E →L[𝕜] E) (U : F →L[𝕜] F)
    {S : Submodule 𝕜 E} {B : Submodule 𝕜 F} [FiniteDimensional 𝕜 S] [FiniteDimensional 𝕜 B]
    (hT : ∀ u, T u ∈ S) (hU : ∀ g, U g ∈ B) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hlT : ∀ u ∈ S, a * ‖u‖ ≤ ‖T u‖) (hlU : ∀ g ∈ B, b * ‖g‖ ≤ ‖U g‖)
    {G : Set (E × F)} (hex : ∀ u ∈ S, ∃ g ∈ B, (u, g) ∈ G)
    (huniq : ∀ ⦃u g g'⦄, (u, g) ∈ G → (u, g') ∈ G → g = g')
    (hcomm : ∀ u g, (u, g) ∈ G → (T u, U g) ∈ G) :
    ∃ J : E →L[𝕜] E, ∃ Jb : F →L[𝕜] F,
      LinearMap.IsProj S J ∧ LinearMap.IsProj B Jb ∧ ‖J‖ ≤ ‖T‖ / a ∧ ‖Jb‖ ≤ ‖U‖ / b ∧
      ∀ u g, (J u, Jb g) ∈ G ↔ (T u, U g) ∈ G := by
  obtain ⟨J, hJ, hnJ, hf⟩ := T.exists_isProj_of_mul_norm_le hT ha hlT
  obtain ⟨Jb, hJb, hnJb, hfb⟩ := U.exists_isProj_of_mul_norm_le hU hb hlU
  refine ⟨J, Jb, hJ, hJb, hnJ, hnJb, fun u g ↦ ?_⟩
  have he : T (J u) = T u := (hf _ _).mp (hJ.map_id _ (hJ.map_mem u))
  have heb : U (Jb g) = U g := (hfb _ _).mp (hJb.map_id _ (hJb.map_mem g))
  constructor
  · intro h
    rw [← he, ← heb]
    exact hcomm _ _ h
  intro h
  obtain ⟨q, hqB, hq⟩ := hex _ (hJ.map_mem u)
  have ht := hcomm _ _ hq
  rw [he] at ht
  have hqg := (hfb q g).mpr (huniq ht h)
  rw [hJb.map_id _ hqB] at hqg
  rwa [← hqg]

end ContinuousLinearMap
