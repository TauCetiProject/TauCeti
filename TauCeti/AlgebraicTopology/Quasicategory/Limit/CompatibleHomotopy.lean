/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Limit.ConeCocone
public import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.Basic
import TauCeti.AlgebraicTopology.SimplicialSet.Join.Cylinder

/-!
# Compatible morphisms of cones and cocones as natural transformations

For a diagram `p : K ⟶ C`, a cocone `e` under a cone `x` over `p` is a map `(Δ[0] ⋆ K) ⋆ Δ[0] ⟶ C`.
The relation `SSet.slice.under.Compatible` between a morphism `x ⟶ x'` of cones over `p` and a
morphism of the cocones under `p` which underlie `e` and `e'` is stated with homotopy categories.
This file shows that compatible morphisms come from a natural transformation of the maps
`(Δ[0] ⋆ K) ⋆ Δ[0] ⟶ C` which is constant on `p`.

## Main results

* `SSet.slice.under.Compatible.exists_homotopy`.

## References

* J. Lurie, *Higher Topos Theory*, Section 4.2.1, for the join and its alternative, whose
  comparison the decomposition of the cylinder of a join replaces here.
-/

public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial

namespace SSet

open HomotopyCategory

variable {K C : SSet.{u}} {p : K ⟶ C}

private lemma ι₀_comp_snd_eq : (ι₀ : Δ[0] ⟶ Δ[0] ⊗ Δ[1]) ≫ snd _ _ = stdSimplex.{u}.δ 1 := by
  simp [ι₀, stdSimplex.δ_one_eq_const]

private lemma ι₁_comp_snd_eq : (ι₁ : Δ[0] ⟶ Δ[0] ⊗ Δ[1]) ≫ snd _ _ = stdSimplex.{u}.δ 0 := by
  simp [ι₁, stdSimplex.δ_zero_eq_const]

/-- The projection `(Δ[0] ⋆ K) ⊗ Δ[1] ⟶ Δ[1] ⋆ K` of a cylinder, which moves the cone point along
`Δ[1]` and is constant on `K`. -/
private lemma exists_join_tensor_projection (K : SSet.{u}) :
    ∃ q : join Δ[0] K ⊗ Δ[1] ⟶ join Δ[1] K, ι₀ ≫ q = join.map (stdSimplex.δ 1) (𝟙 K) ∧
      ι₁ ≫ q = join.map (stdSimplex.δ 0) (𝟙 K) ∧
      join.inl _ _ ▷ Δ[1] ≫ q = snd _ _ ≫ join.inl _ _ ∧
      join.inr _ _ ▷ Δ[1] ≫ q = fst _ _ ≫ join.inr _ _ := by
  obtain ⟨H, hl, hr⟩ := join.exists_homotopy_of_cylinders
    (join.map (snd Δ[0] Δ[1]) (𝟙 K)) (join.map (stdSimplex.δ 1) (fst K Δ[1]))
    (by simp only [← join.map_comp, ι₀_comp_snd_eq]; simp)
  refine ⟨H.h, H.h₀.trans ?_, H.h₁.trans ?_, hl.trans (join.inl_map _ _),
    hr.trans (join.inr_map _ _)⟩
  · simp [← join.map_comp]
  · rw [← join.map_comp, ι₁_comp_snd_eq, Category.comp_id]

private lemma objEquiv_under_map_app {A A' : SSet.{u}} (θ : A' ⟶ A) {f : A ⟶ slice p}
    {f' : A' ⟶ slice p} (h : θ ≫ f = f') {n : SimplexCategory}
    (s : (slice.under f).obj (Opposite.op n)) :
    (coslice.objEquiv ((slice.under.map θ h).app _ s)).val =
      join.map (join.map θ (𝟙 K)) (𝟙 _) ≫ (coslice.objEquiv s).val := by
  rw [slice.under.map_def, coslice.objEquiv_map_app_coe, Category.comp_id]

private lemma objEquiv_under_π_app {A : SSet.{u}} (f : A ⟶ slice p) {n : SimplexCategory}
    (s : (slice.under f).obj (Opposite.op n)) :
    (coslice.objEquiv ((slice.under.π f).app _ s)).val =
      join.map (join.inr _ _) (𝟙 _) ≫ (coslice.objEquiv s).val := by
  rw [coslice.objEquiv_apply, ← yonedaEquiv_symm_comp, slice.under.homEquiv_comp_π_coe,
    ← coslice.objEquiv_apply]

/-- **Compatible morphisms define a natural transformation.** Let `φ` be a morphism of cones over
`p` and `ψ` a compatible morphism of cocones `e ⟶ e'` under these cones. Then `φ` and `ψ` are the
classes of edges `f` and `ε`, and there is a natural transformation between the diagrams
`(Δ[0] ⋆ K) ⋆ Δ[0] ⟶ C` given by `e` and `e'` whose components at the two cone points are the
images of `f` and `ε`, and which is constant on `p`. -/
lemma slice.under.Compatible.exists_homotopy {x x' : (slice p) _⦋0⦌}
    {e : (under (yonedaEquiv.symm x)) _⦋0⦌} {e' : (under (yonedaEquiv.symm x')) _⦋0⦌}
    {φ : mk x ⟶ mk x'} {ψ : mk ((under.π _).app _ e) ⟶ mk ((under.π _).app _ e')}
    (h : under.Compatible e e' φ ψ) :
    ∃ (f : (slice p).Edge x x')
      (ε : (coslice p).Edge ((under.π _).app _ e) ((under.π _).app _ e'))
      (H : Homotopy (coslice.objEquiv e).val (coslice.objEquiv e').val),
      homMk f = φ ∧ homMk ε = ψ ∧
        (join.inl _ _ ≫ join.inl _ _) ▷ Δ[1] ≫ H.h =
          snd _ _ ≫ yonedaEquiv.symm (f.map (slice.π p)).edge ∧
        (join.inr _ _ ≫ join.inl _ _) ▷ Δ[1] ≫ H.h = fst _ _ ≫ p ∧
        join.inr _ _ ▷ Δ[1] ≫ H.h = snd _ _ ≫ yonedaEquiv.symm (ε.map (coslice.π p)).edge := by
  obtain ⟨f, m, hm, ε, hφ, hψ⟩ := (under.compatible_iff _ _ _ _).1 h
  obtain ⟨q, hq₀, hq₁, hq, hq'⟩ := exists_join_tensor_projection K
  let M := (coslice.objEquiv m).val
  let E := (coslice.homEquiv (yonedaEquiv.symm ε.edge)).val
  have hE₀ : join.map (𝟙 _) (stdSimplex.δ 1) ≫ E = (coslice.objEquiv e).val := by
    rw [← coslice.homEquiv_comp_coe, stdSimplex.δ_comp_yonedaEquiv_symm, ε.src_eq,
      ← coslice.objEquiv_apply]
  have hE₁ : join.map (𝟙 _) (stdSimplex.δ 0) ≫ E =
      join.map (join.map (stdSimplex.δ 1) (𝟙 K)) (𝟙 _) ≫ M := by
    rw [← coslice.homEquiv_comp_coe, stdSimplex.δ_comp_yonedaEquiv_symm, ε.tgt_eq,
      ← coslice.objEquiv_apply]
    exact objEquiv_under_map_app _ _ m
  have hM : join.map (join.map (stdSimplex.δ 0) (𝟙 K)) (𝟙 _) ≫ M = (coslice.objEquiv e').val := by
    rw [← hm]
    exact (objEquiv_under_map_app _ _ m).symm
  have hs (i : Fin 2) (j : Δ[0] ⟶ Δ[0] ⊗ Δ[1]) (hj : j ≫ snd _ _ = stdSimplex.{u}.δ i) :
      join.map (𝟙 (join Δ[0] K)) j ≫ join.map (𝟙 _) (snd Δ[0] Δ[1]) =
        join.map (𝟙 _) (stdSimplex.δ i) := by
    rw [← join.map_comp, hj, Category.comp_id]
  obtain ⟨H, hl, hr⟩ := join.exists_homotopy_of_cylinders
    (join.map q (𝟙 Δ[0]) ≫ M) (join.map (𝟙 (join Δ[0] K)) (snd Δ[0] Δ[1]) ≫ E) (by
      rw [← join.map_comp_assoc, hq₀, reassoc_of% hs 0 ι₁ ι₁_comp_snd_eq, hE₁, Category.comp_id])
  refine ⟨f, (ε.map (under.π _)).ofEq rfl _, .mk' H.h (H.h₀.trans ?_) (H.h₁.trans ?_), hφ,
    (edgeClass_eq_homMk _ _ _ _).symm.trans hψ, ?_, ?_, ?_⟩
  · rw [reassoc_of% hs 1 ι₀ ι₀_comp_snd_eq, hE₀]
  · rw [← join.map_comp_assoc, hq₁, Category.comp_id, hM]
  · rw [Homotopy.mk'_h, comp_whiskerRight, Category.assoc, hl, join.inl_map_assoc, reassoc_of% hq,
      Edge.map_edge, slice.π_app, Equiv.symm_apply_apply, (coslice.objEquiv m).property,
      slice.objEquiv_apply]
  · rw [Homotopy.mk'_h, comp_whiskerRight, Category.assoc, hl, join.inl_map_assoc, reassoc_of% hq',
      (coslice.objEquiv m).property, ← slice.objEquiv_apply, (slice.objEquiv _).property]
  · rw [Homotopy.mk'_h, hr, join.inr_map_assoc, Edge.map_edge, coslice.π_app,
      Equiv.symm_apply_apply]
    refine congrArg _ (Eq.trans ?_ (congrArg _ (objEquiv_under_π_app _ ε.edge).symm))
    rw [join.inr_map_assoc, Category.id_comp, coslice.objEquiv_apply]

end SSet
