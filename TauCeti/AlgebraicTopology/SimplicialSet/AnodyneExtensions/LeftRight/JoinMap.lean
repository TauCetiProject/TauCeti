/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.Slice

/-!
# Joins of left and right anodyne extensions with a simplicial set

For a right fibration `p : X ⟶ S` and a diagram `σ : K ⟶ X`, the map of slices
`X_{/σ} ⟶ S_{/σ ≫ p}` is a right fibration (`SSet.slice.rightFibration_map_id`). Through the
universal property of the slice, the join `i ⋆ K` of a right anodyne extension `i` with a
simplicial set `K` is therefore right anodyne
(`SSet.join.rightAnodyneExtensions_map_id_of_rightAnodyneExtensions`). The inclusion of the last
vertex `Δ[0] ⟶ A ⋆ Δ[0]` is right anodyne too (`SSet.join.rightAnodyneExtensions_inr`). The dual
statements concern coslices, left anodyne extensions and the first vertex `Δ[0] ⟶ Δ[0] ⋆ A`.

## References

* J. Lurie, *Higher Topos Theory*, §2.1.2 and §2.1.3.
-/

public section

open CategoryTheory Limits MorphismProperty Simplicial

universe u

namespace SSet

variable {A B K X S : SSet.{u}}

namespace slice

/-- For a right fibration `p : X ⟶ S` and a diagram `σ : K ⟶ X`, the map of slices
`X_{/σ} ⟶ S_{/σ ≫ p}` is a right fibration. -/
instance rightFibration_map_id (p : X ⟶ S) [RightFibration p] (σ : K ⟶ X) {τ : K ⟶ S}
    (h : 𝟙 K ≫ σ ≫ p = τ) : RightFibration (map (𝟙 K) p h) := by
  obtain rfl : σ ≫ p = τ := by simpa using h
  -- The relative slice map along `∅ ⟶ K`, followed by a base change of `p`.
  let j := (⊥ : K.Subcomplex).ι
  have := isIso_π (j ≫ σ) Subcomplex.not_nonempty_bot
  have := isIso_π (j ≫ σ ≫ p) Subcomplex.not_nonempty_bot
  have : RightFibration (map (q := j ≫ σ ≫ p) (𝟙 _) p (by simp) :
      slice (j ≫ σ) ⟶ slice (j ≫ σ ≫ p)) :=
    RightFibration.of_isPullback (f := π _) (g := π _) (.of_horiz_isIso ⟨(map_π _ _ _).symm⟩)
  have : RightFibration (pullback.snd (map (q := j ≫ σ ≫ p) (𝟙 _) p (by simp) :
      slice (j ≫ σ) ⟶ slice (j ≫ σ ≫ p)) (map (p := σ ≫ p) j (𝟙 S) (by simp))) :=
    RightFibration.of_isPullback (IsPullback.of_hasPullback _ _)
  have e : restrictionMap j p σ ≫ pullback.snd _ _ = map (𝟙 K) p h := restrictionMap_snd j p σ
  rw [← e]
  infer_instance

end slice

namespace coslice

/-- For a left fibration `p : X ⟶ S` and a diagram `σ : K ⟶ X`, the map of coslices
`X_{σ/} ⟶ S_{σ ≫ p/}` is a left fibration. -/
instance leftFibration_map_id (p : X ⟶ S) [LeftFibration p] (σ : K ⟶ X) {τ : K ⟶ S}
    (h : 𝟙 K ≫ σ ≫ p = τ) : LeftFibration (map (𝟙 K) p h) := by
  obtain rfl : σ ≫ p = τ := by simpa using h
  let j := (⊥ : K.Subcomplex).ι
  have := isIso_π (p := j ≫ σ) Subcomplex.not_nonempty_bot
  have := isIso_π (p := j ≫ σ ≫ p) Subcomplex.not_nonempty_bot
  have : LeftFibration (map (q := j ≫ σ ≫ p) (𝟙 _) p (by simp) :
      coslice (j ≫ σ) ⟶ coslice (j ≫ σ ≫ p)) :=
    LeftFibration.of_isPullback (f := π _) (g := π _) (.of_horiz_isIso ⟨(map_π _ _ _).symm⟩)
  have : LeftFibration (pullback.snd (map (q := j ≫ σ ≫ p) (𝟙 _) p (by simp) :
      coslice (j ≫ σ) ⟶ coslice (j ≫ σ ≫ p)) (map (p := σ ≫ p) j (𝟙 S) (by simp))) :=
    LeftFibration.of_isPullback (IsPullback.of_hasPullback _ _)
  have e : restrictionMap j p σ ≫ pullback.snd _ _ = map (𝟙 K) p h := restrictionMap_snd j p σ
  rw [← e]
  infer_instance

end coslice

namespace join

/-- The join `i ⋆ K` of a right anodyne extension `i` with a simplicial set `K` is right anodyne.
-/
lemma rightAnodyneExtensions_map_id_of_rightAnodyneExtensions {i : A ⟶ B}
    (hi : rightAnodyneExtensions i) (K : SSet.{u}) :
    rightAnodyneExtensions (map i (𝟙 K)) := by
  rw [rightAnodyneExtensions_eq_llp]
  intro X S p hp
  have : RightFibration p := ⟨hp⟩
  refine ⟨fun {a b} sq ↦ ?_⟩
  -- The square is a lifting problem for `i` against the map of slices over the restriction of `a`.
  have hσ : 𝟙 K ≫ (inr A K ≫ a) ≫ p = inr B K ≫ b := by
    rw [Category.id_comp, Category.assoc, sq.w, inr_map_assoc, Category.id_comp]
  have := hi.hasLiftingProperty (slice.map (𝟙 K) p hσ)
  have sq' : CommSq (slice.homEquiv.symm ⟨a, rfl⟩) i (slice.map (𝟙 K) p hσ)
      (slice.homEquiv.symm ⟨b, rfl⟩) := ⟨slice.hom_ext (by
    rw [slice.homEquiv_comp_map_coe, slice.homEquiv_comp_coe, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply, map_id, Category.id_comp, sq.w])⟩
  refine ⟨⟨⟨(slice.homEquiv sq'.lift).val, ?_, ?_⟩⟩⟩
  · rw [← slice.homEquiv_comp_coe, sq'.fac_left, Equiv.apply_symm_apply]
  · have := congrArg (fun F ↦ (slice.homEquiv F).val) sq'.fac_right
    rwa [slice.homEquiv_comp_map_coe, Equiv.apply_symm_apply, map_id, Category.id_comp] at this

/-- The join `K ⋆ i` of a left anodyne extension `i` with a simplicial set `K` is left anodyne. -/
lemma leftAnodyneExtensions_map_id_of_leftAnodyneExtensions {i : A ⟶ B}
    (hi : leftAnodyneExtensions i) (K : SSet.{u}) :
    leftAnodyneExtensions (map (𝟙 K) i) := by
  rw [leftAnodyneExtensions_eq_llp]
  intro X S p hp
  have : LeftFibration p := ⟨hp⟩
  refine ⟨fun {a b} sq ↦ ?_⟩
  have hσ : 𝟙 K ≫ (inl K A ≫ a) ≫ p = inl K B ≫ b := by
    rw [Category.id_comp, Category.assoc, sq.w, inl_map_assoc, Category.id_comp]
  have := hi.hasLiftingProperty (coslice.map (𝟙 K) p hσ)
  have sq' : CommSq (coslice.homEquiv.symm ⟨a, rfl⟩) i (coslice.map (𝟙 K) p hσ)
      (coslice.homEquiv.symm ⟨b, rfl⟩) := ⟨coslice.hom_ext (by
    rw [coslice.homEquiv_comp_map_coe, coslice.homEquiv_comp_coe, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply, map_id, Category.id_comp, sq.w])⟩
  refine ⟨⟨⟨(coslice.homEquiv sq'.lift).val, ?_, ?_⟩⟩⟩
  · rw [← coslice.homEquiv_comp_coe, sq'.fac_left, Equiv.apply_symm_apply]
  · have := congrArg (fun F ↦ (coslice.homEquiv F).val) sq'.fac_right
    rwa [coslice.homEquiv_comp_map_coe, Equiv.apply_symm_apply, map_id, Category.id_comp] at this

/-- The inclusion of the last vertex into a cocone `A ⋆ Δ[0]` is right anodyne. -/
lemma rightAnodyneExtensions_inr (A : SSet.{u}) : rightAnodyneExtensions (inr A Δ[0]) := by
  rw [rightAnodyneExtensions_eq_llp]
  intro X S p hp
  have : RightFibration p := ⟨hp⟩
  refine ⟨fun {a b} sq ↦ ?_⟩
  -- A lift is a lift of `A ⟶ S_{/p a}` along the trivial fibration `X_{/a} ⟶ S_{/p a}`.
  have ha : 𝟙 Δ[0] ≫ a ≫ p = inr A Δ[0] ≫ b := by rw [Category.id_comp, sq.w]
  have := slice.rlp_map_of_rightFibration p a ha (initial.to A) (inferInstanceAs (Mono _))
  have sq' : CommSq (initial.to _) (initial.to A) (slice.map (𝟙 Δ[0]) p ha)
      (slice.homEquiv.symm ⟨b, rfl⟩) := ⟨initial.hom_ext _ _⟩
  refine ⟨⟨⟨(slice.homEquiv sq'.lift).val, (slice.homEquiv sq'.lift).property, ?_⟩⟩⟩
  have := congrArg (fun F ↦ (slice.homEquiv F).val) sq'.fac_right
  rwa [slice.homEquiv_comp_map_coe, Equiv.apply_symm_apply, map_id, Category.id_comp] at this

/-- The inclusion of the first vertex into a cone `Δ[0] ⋆ A` is left anodyne. -/
lemma leftAnodyneExtensions_inl (A : SSet.{u}) : leftAnodyneExtensions (inl Δ[0] A) := by
  rw [leftAnodyneExtensions_eq_llp]
  intro X S p hp
  have : LeftFibration p := ⟨hp⟩
  refine ⟨fun {a b} sq ↦ ?_⟩
  have ha : 𝟙 Δ[0] ≫ a ≫ p = inl Δ[0] A ≫ b := by rw [Category.id_comp, sq.w]
  have := coslice.rlp_map_of_leftFibration p a ha (initial.to A) (inferInstanceAs (Mono _))
  have sq' : CommSq (initial.to _) (initial.to A) (coslice.map (𝟙 Δ[0]) p ha)
      (coslice.homEquiv.symm ⟨b, rfl⟩) := ⟨initial.hom_ext _ _⟩
  refine ⟨⟨⟨(coslice.homEquiv sq'.lift).val, (coslice.homEquiv sq'.lift).property, ?_⟩⟩⟩
  have := congrArg (fun F ↦ (coslice.homEquiv F).val) sq'.fac_right
  rwa [coslice.homEquiv_comp_map_coe, Equiv.apply_symm_apply, map_id, Category.id_comp] at this

end join

/-- The inclusion of the last vertex of `Δ[n + 1]` is right anodyne. -/
lemma rightAnodyneExtensions_last (n : ℕ) : rightAnodyneExtensions.{u}
    (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last _))) := by
  have e : join.inr Δ[n] Δ[0] ≫ (join.stdSimplexIso n 0).hom =
      stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last _)) := by
    apply yonedaEquiv.injective
    refine stdSimplex.ext _ _ fun t ↦ ?_
    refine (join.yonedaEquiv_inr_comp_stdSimplexIso_hom (n := n) (m := 0) t).trans ?_
    rw [stdSimplex.yonedaEquiv_map_apply]
    fin_cases t
    rfl
  rw [← e, cancel_right_of_respectsIso rightAnodyneExtensions.{u}]
  exact join.rightAnodyneExtensions_inr _

/-- The inclusion of the first vertex of `Δ[n + 1]` is left anodyne. -/
lemma leftAnodyneExtensions_zero (n : ℕ) : leftAnodyneExtensions.{u}
    (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0)) := by
  rw [← join.inl_comp_coneIso_hom, cancel_right_of_respectsIso leftAnodyneExtensions.{u}]
  exact join.leftAnodyneExtensions_inl _

end SSet
