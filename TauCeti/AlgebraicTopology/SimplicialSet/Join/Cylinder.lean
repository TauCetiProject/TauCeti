/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Join.StdSimplex

/-!
# Cylinders, cones and joins

For a simplicial set `Z`, the map `SSet.join.cylinderToCone Z : Z ⊗ Δ[1] ⟶ Δ[0] ⋆ Z` lies over
`Δ[1]`, collapses the start `Z ⊗ {0}` of the cylinder to the cone point and is the inclusion of `Z`
on the end `Z ⊗ {1}`. It turns a cone `Δ[0] ⋆ Z ⟶ X` with cone point `x` into a homotopy from the
constant map at `x` to its restriction to `Z`.

The cylinder on `X ⋆ Y` is the pushout of `(X ⊗ Δ[1]) ⋆ Y` and `X ⋆ (Y ⊗ Δ[1])`. Their common
copy of `X ⋆ Y` maps to the cylinder by the graph of the join projection
(`SSet.join.isPushout_cylinder`). The gluing lemma `SSet.join.exists_homotopy_of_cylinders`
combines compatible maps on these pieces into a homotopy. This gives the cone lifting
construction in `Quasicategory/Limit/NaturalTransformation.lean`.

## References

* J. Lurie, *Higher Topos Theory*, Section 4.2.1, where the analogous comparison of the join with
  the alternative join is studied.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial

namespace SSet.join

/-- The map from the cylinder `Z ⊗ Δ[1]` to the cone `Δ[0] ⋆ Z` over `Δ[1]` which collapses
`Z ⊗ {0}` to the cone point and is the identity of `Z` on `Z ⊗ {1}`. -/
noncomputable def cylinderToCone (Z : SSet.{u}) : Z ⊗ Δ[1] ⟶ join Δ[0] Z :=
  homEquiv.symm
    { p := snd _ _
      left := stdSimplex.isTerminalObj₀.from _
      right := (joinFiber _ 1).ι ≫ fst _ _ }

/-- The join data of the cylinder-to-cone map: its left fibre is collapsed to the cone point,
and its right fibre is projected to `Z`. -/
@[simp]
lemma homEquiv_cylinderToCone (Z : SSet.{u}) :
    homEquiv (cylinderToCone Z) =
      { p := snd Z Δ[1]
        left := stdSimplex.isTerminalObj₀.from _
        right := (joinFiber _ 1).ι ≫ fst _ _ } :=
  Equiv.apply_symm_apply _ _

variable {Z W : SSet.{u}}

/-- The map from the cylinder to the cone lies over `Δ[1]`. -/
@[reassoc (attr := simp)]
lemma cylinderToCone_π : cylinderToCone Z ≫ π Δ[0] Z = snd Z Δ[1] :=
  homEquiv_symm_comp_π _

/-- The map from the cylinder to the cone collapses the start of the cylinder to the cone point. -/
@[reassoc (attr := simp)]
lemma ι₀_cylinderToCone :
    ι₀ ≫ cylinderToCone Z = stdSimplex.isTerminalObj₀.from Z ≫ inl Δ[0] Z := by
  rw [cylinderToCone, comp_homEquiv_symm_left _ ((range_le_joinFiber_iff _ _ _).2 ?_),
    ← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext (_ ≫ _) (stdSimplex.isTerminalObj₀.from Z)]
  simp

/-- The map from the cylinder to the cone is the inclusion of `Z` on the end of the cylinder. -/
@[reassoc (attr := simp)]
lemma ι₁_cylinderToCone : ι₁ ≫ cylinderToCone Z = inr Δ[0] Z := by
  rw [cylinderToCone, comp_homEquiv_symm_right _ ((range_le_joinFiber_iff _ _ _).2 ?_)]
  · simp
  · simp

/-- The map from the cylinder to the cone is natural. -/
@[reassoc]
lemma whiskerRight_cylinderToCone (f : Z ⟶ W) :
    f ▷ Δ[1] ≫ cylinderToCone W = cylinderToCone Z ≫ map (𝟙 _) f := by
  apply homEquiv.injective
  rw [homEquiv_comp, homEquiv_comp_map, cylinderToCone, cylinderToCone, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]
  -- On each fibre both sides are computed pointwise: the components of `f ▷ Δ[1]`, of the fibre
  -- inclusions and of `fst` are the evident maps of tuples, so the two sides agree by `rfl`.
  exact JoinData.ext (by simp) (fun _ _ _ _ ↦ by
    rw [JoinData.precomp_left_app, JoinData.postcomp_left_app]
    rfl) (fun _ _ _ _ ↦ by
    rw [JoinData.precomp_right_app, JoinData.postcomp_right_app]
    rfl)

end SSet.join

namespace SSet

namespace join

variable (X Y : SSet.{u})

/-- The order map on the join of an edge and a point that repeats the final vertex. -/
noncomputable def repeatLast : join Δ[1] Δ[0] ⟶ (Δ[1] : SSet.{u}) :=
  (stdSimplexIso 1 0).hom ≫ stdSimplex.σ 1

@[reassoc (attr := simp)]
lemma inl_repeatLast :
    inl Δ[1] Δ[0] ≫ repeatLast.{u} = 𝟙 _ := by
  refine yonedaEquiv.injective (stdSimplex.ext _ _ fun j ↦ ?_)
  rw [repeatLast, ← Category.assoc, yonedaEquiv_comp, stdSimplex.σ_app_apply,
    yonedaEquiv_inl_comp_stdSimplexIso_hom (n := 1) (m := 0) j]
  fin_cases j <;> rfl

@[reassoc (attr := simp)]
lemma inr_repeatLast :
    inr Δ[1] Δ[0] ≫ repeatLast.{u} = const (stdSimplex.const 1 1 _) := by
  refine yonedaEquiv.injective (stdSimplex.ext _ _ fun j ↦ ?_)
  rw [repeatLast, ← Category.assoc, yonedaEquiv_comp, stdSimplex.σ_app_apply,
    yonedaEquiv_inr_comp_stdSimplexIso_hom (n := 1) (m := 0) j]
  fin_cases j
  rfl

/-- The order map on the join of a point and an edge that repeats the first vertex. -/
noncomputable def repeatFirst : join Δ[0] Δ[1] ⟶ (Δ[1] : SSet.{u}) :=
  (stdSimplexIso 0 1).hom ≫ stdSimplex.σ 0

@[reassoc (attr := simp)]
lemma inl_repeatFirst :
    inl Δ[0] Δ[1] ≫ repeatFirst.{u} = const (stdSimplex.const 1 0 _) := by
  refine yonedaEquiv.injective (stdSimplex.ext _ _ fun j ↦ ?_)
  rw [repeatFirst, ← Category.assoc, yonedaEquiv_comp, stdSimplex.σ_app_apply,
    yonedaEquiv_inl_comp_stdSimplexIso_hom (n := 0) (m := 1) j]
  fin_cases j
  rfl

@[reassoc (attr := simp)]
lemma inr_repeatFirst :
    inr Δ[0] Δ[1] ≫ repeatFirst.{u} = 𝟙 _ := by
  refine yonedaEquiv.injective (stdSimplex.ext _ _ fun j ↦ ?_)
  rw [repeatFirst, ← Category.assoc, yonedaEquiv_comp, stdSimplex.σ_app_apply,
    yonedaEquiv_inr_comp_stdSimplexIso_hom (n := 0) (m := 1) j]
  fin_cases j <;> rfl

/-- The part of the cylinder on a join in which the right factor lies at time one. -/
noncomputable def leftCylinder : join (X ⊗ Δ[1]) Y ⟶ join X Y ⊗ Δ[1] :=
  lift (map (fst X _) (𝟙 Y))
    (map (snd X _) (stdSimplex.isTerminalObj₀.from Y) ≫ repeatLast)

/-- The part of the cylinder on a join in which the left factor lies at time zero. -/
noncomputable def rightCylinder : join X (Y ⊗ Δ[1]) ⟶ join X Y ⊗ Δ[1] :=
  lift (map (𝟙 X) (fst Y _))
    (map (stdSimplex.isTerminalObj₀.from X) (snd Y _) ≫ repeatFirst)

@[reassoc (attr := simp)]
lemma inl_leftCylinder :
    inl _ _ ≫ leftCylinder X Y = inl X Y ▷ Δ[1] := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [leftCylinder]

@[reassoc (attr := simp)]
lemma inr_leftCylinder :
    inr _ _ ≫ leftCylinder X Y = inr X Y ≫ ι₁ := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [leftCylinder]

@[reassoc (attr := simp)]
lemma inl_rightCylinder :
    inl _ _ ≫ rightCylinder X Y = inl X Y ≫ ι₀ := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [rightCylinder]

@[reassoc (attr := simp)]
lemma inr_rightCylinder :
    inr _ _ ≫ rightCylinder X Y = inr X Y ▷ Δ[1] := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [rightCylinder]

@[reassoc (attr := simp)]
lemma leftCylinder_fst :
    leftCylinder X Y ≫ fst _ _ = map (fst X _) (𝟙 Y) := by
  simp [leftCylinder]

@[reassoc (attr := simp)]
lemma rightCylinder_fst :
    rightCylinder X Y ≫ fst _ _ = map (𝟙 X) (fst Y _) := by
  simp [rightCylinder]

@[reassoc (attr := simp)]
lemma leftCylinder_snd :
    leftCylinder X Y ≫ snd _ _ =
      map (snd X _) (stdSimplex.isTerminalObj₀.from Y) ≫ repeatLast := by
  simp [leftCylinder]

@[reassoc (attr := simp)]
lemma rightCylinder_snd :
    rightCylinder X Y ≫ snd _ _ =
      map (stdSimplex.isTerminalObj₀.from X) (snd Y _) ≫ repeatFirst := by
  simp [rightCylinder]

/-- At time zero on the left this inclusion is the graph of the join projection. -/
@[reassoc (attr := simp)]
lemma map_ι₀_id_leftCylinder :
    map ι₀ (𝟙 Y) ≫ leftCylinder X Y = lift (𝟙 _) (π X Y) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [← map_comp]
  · apply hom_ext_stdSimplex <;> simp

/-- At time one on the right this inclusion is the graph of the join projection. -/
@[reassoc (attr := simp)]
lemma map_id_ι₁_rightCylinder :
    map (𝟙 X) ι₁ ≫ rightCylinder X Y = lift (𝟙 _) (π X Y) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [← map_comp]
  · apply hom_ext_stdSimplex <;> simp

/-- The end of the cylinder is contained in the join with the left cylinder. -/
@[reassoc (attr := simp)]
lemma map_ι₁_id_leftCylinder :
    map ι₁ (𝟙 Y) ≫ leftCylinder X Y = ι₁ := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [← map_comp]
  · apply hom_ext_stdSimplex <;> simp

/-- The start of the cylinder is contained in the join with the right cylinder. -/
@[reassoc (attr := simp)]
lemma map_id_ι₀_rightCylinder :
    map (𝟙 X) ι₀ ≫ rightCylinder X Y = ι₀ := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [← map_comp]
  · apply hom_ext_stdSimplex <;> simp

variable {X Y} {Z : SSet.{u}}

instance mono_leftCylinder (X Y : SSet.{u}) : Mono (leftCylinder X Y) :=
  mono_of_mono_inl_of_mono_inr _ (fst _ _ ≫ π X Y) (by simp)
    (by rw [inl_leftCylinder]; exact (tensorRight Δ[1]).map_mono _)
    (by
      have h : (inr _ _ ≫ leftCylinder X Y) ≫ fst _ _ = inr X Y := by simp
      exact mono_of_mono_fac h)

instance mono_rightCylinder (X Y : SSet.{u}) : Mono (rightCylinder X Y) :=
  mono_of_mono_inl_of_mono_inr _ (fst _ _ ≫ π X Y) (by simp)
    (by
      have h : (inl _ _ ≫ rightCylinder X Y) ≫ fst _ _ = inl X Y := by simp
      exact mono_of_mono_fac h)
    (by rw [inr_rightCylinder]; exact (tensorRight Δ[1]).map_mono _)

/-- A map into the cylinder factors through the left piece precisely when its time
coordinate is one over the right end of the join. -/
lemma exists_comp_leftCylinder_iff (a : Z ⟶ join X Y) (b : Z ⟶ Δ[1]) :
    (∃ f, f ≫ leftCylinder X Y = lift a b) ↔
      (joinFiber (a ≫ π X Y) 1).ι ≫ b = const (stdSimplex.const 1 1 _) := by
  constructor
  · rintro ⟨f, hf⟩
    let i := (joinFiber (a ≫ π X Y) 1).ι
    have hi : (i ≫ f) ≫ π _ _ = const (stdSimplex.const 1 1 _) := by
      have e : f ≫ π _ _ = a ≫ π X Y := by
        simpa using congrArg (· ≫ fst _ _ ≫ π X Y) hf
      rw [Category.assoc, e, joinFiber_ι_comp]
    obtain ⟨g, hg⟩ := exists_comp_inr_eq_iff.2 hi
    have e := congrArg (fun h ↦ i ≫ h ≫ snd _ _) hf
    rw [← Category.assoc, ← Category.assoc, ← hg] at e
    simpa using e.symm
  · intro hb
    let d := homEquiv a
    let e : JoinData Z (X ⊗ Δ[1]) Y :=
      ⟨d.p, lift d.left ((joinFiber d.p 0).ι ≫ b), d.right⟩
    refine ⟨homEquiv.symm e, CartesianMonoidalCategory.hom_ext _ _ ?_ ?_⟩
    · rw [Category.assoc, leftCylinder_fst, lift_fst]
      apply homEquiv.injective
      rw [homEquiv_comp_map, Equiv.apply_symm_apply]
      simp [e, d]
    · rw [lift_snd, Category.assoc]
      apply homEquiv_symm_comp_eq_of_joinFiber
      · simp [e]
      · rw [← homEquiv_p] at hb
        simpa [e, d] using hb.symm

/-- A map into the cylinder factors through the right piece precisely when its time
coordinate is zero over the left end of the join. -/
lemma exists_comp_rightCylinder_iff (a : Z ⟶ join X Y) (b : Z ⟶ Δ[1]) :
    (∃ f, f ≫ rightCylinder X Y = lift a b) ↔
      (joinFiber (a ≫ π X Y) 0).ι ≫ b = const (stdSimplex.const 1 0 _) := by
  constructor
  · rintro ⟨f, hf⟩
    let i := (joinFiber (a ≫ π X Y) 0).ι
    have hi : (i ≫ f) ≫ π _ _ = const (stdSimplex.const 1 0 _) := by
      have e : f ≫ π _ _ = a ≫ π X Y := by
        simpa using congrArg (· ≫ fst _ _ ≫ π X Y) hf
      rw [Category.assoc, e, joinFiber_ι_comp]
    obtain ⟨g, hg⟩ := exists_comp_inl_eq_iff.2 hi
    have e := congrArg (fun h ↦ i ≫ h ≫ snd _ _) hf
    rw [← Category.assoc, ← Category.assoc, ← hg] at e
    simpa using e.symm
  · intro hb
    let d := homEquiv a
    let e : JoinData Z X (Y ⊗ Δ[1]) :=
      ⟨d.p, d.left, lift d.right ((joinFiber d.p 1).ι ≫ b)⟩
    refine ⟨homEquiv.symm e, CartesianMonoidalCategory.hom_ext _ _ ?_ ?_⟩
    · rw [Category.assoc, rightCylinder_fst, lift_fst]
      apply homEquiv.injective
      rw [homEquiv_comp_map, Equiv.apply_symm_apply]
      simp [e, d]
    · rw [lift_snd, Category.assoc]
      apply homEquiv_symm_comp_eq_of_joinFiber
      · rw [← homEquiv_p] at hb
        simpa [e, d] using hb.symm
      · simp [e]

variable (X Y)

open Subcomplex (yonedaEquiv_mem_range_iff) in
private lemma bicartSq_cylinder :
    Subcomplex.BicartSq (Subcomplex.range (lift (𝟙 _) (π X Y)))
      (Subcomplex.range (leftCylinder X Y)) (Subcomplex.range (rightCylinder X Y)) ⊤ where
  sup_eq := by
    refine top_unique ?_
    rintro ⟨⟨d⟩⟩ x -
    obtain ⟨a, b, rfl⟩ := exists_yonedaEquiv_lift_eq x
    rcases joinFiber_comp_eq_const_one_or_zero (a ≫ π X Y) b with h | h
    · exact Or.inl ((yonedaEquiv_mem_range_iff _ _).2 ((exists_comp_leftCylinder_iff _ _).2 h))
    · exact Or.inr ((yonedaEquiv_mem_range_iff _ _).2 ((exists_comp_rightCylinder_iff _ _).2 h))
  inf_eq := by
    apply le_antisymm
    · rintro ⟨⟨d⟩⟩ x ⟨hx, hy⟩
      obtain ⟨a, b, rfl⟩ := exists_yonedaEquiv_lift_eq x
      have h₁ := (exists_comp_leftCylinder_iff a b).1 ((yonedaEquiv_mem_range_iff _ _).1 hx)
      have h₀ := (exists_comp_rightCylinder_iff a b).1 ((yonedaEquiv_mem_range_iff _ _).1 hy)
      have e : b = a ≫ π X Y := by
        apply hom_ext_joinFiber_stdSimplex (a ≫ π X Y)
        intro j
        rw [joinFiber_ι_comp]
        fin_cases j
        · exact h₀
        · exact h₁
      exact (yonedaEquiv_mem_range_iff _ _).2 ⟨a, by rw [comp_lift, Category.comp_id, e]⟩
    · apply le_inf
      · rw [← map_ι₀_id_leftCylinder]
        exact Subfunctor.range_comp_le _ _
      · rw [← map_id_ι₁_rightCylinder]
        exact Subfunctor.range_comp_le _ _

/-- The cylinder on a join is obtained by gluing the two joins with cylinders
along the graph of the projection from the join to the interval. -/
theorem isPushout_cylinder : IsPushout (map ι₀ (𝟙 Y)) (map (𝟙 X) ι₁)
    (leftCylinder X Y) (rightCylinder X Y) := by
  have : Mono (lift (𝟙 _) (π X Y)) := mono_of_mono_fac (lift_fst _ _)
  refine (bicartSq_cylinder X Y).isPushout.of_iso' (asIso (Subcomplex.toRange _))
    (asIso (Subcomplex.toRange _)) (asIso (Subcomplex.toRange _)) (Subcomplex.topIso _).symm
    ?_ ?_ ?_ ?_
  all_goals
    rw [← cancel_mono (Subcomplex.ι _)]
    simp

variable {X Y}

/-- Glue two compatible maps on the joins with cylinders into a homotopy. -/
theorem exists_homotopy_of_cylinders {C : SSet.{u}}
    (a : join (X ⊗ Δ[1]) Y ⟶ C) (b : join X (Y ⊗ Δ[1]) ⟶ C)
    (h : map ι₀ (𝟙 Y) ≫ a = map (𝟙 X) ι₁ ≫ b) :
    ∃ H : Homotopy (map (𝟙 X) ι₀ ≫ b) (map ι₁ (𝟙 Y) ≫ a),
      inl X Y ▷ Δ[1] ≫ H.h = inl _ _ ≫ a ∧ inr X Y ▷ Δ[1] ≫ H.h = inr _ _ ≫ b := by
  let push := isPushout_cylinder X Y
  let g := push.desc a b h
  have ha : leftCylinder X Y ≫ g = a := push.inl_desc _ _ _
  have hb : rightCylinder X Y ≫ g = b := push.inr_desc _ _ _
  refine ⟨.mk' g ?_ ?_, ?_, ?_⟩
  · rw [← map_id_ι₀_rightCylinder X Y, Category.assoc, hb]
  · rw [← map_ι₁_id_leftCylinder X Y, Category.assoc, ha]
  · rw [Homotopy.mk'_h, ← inl_leftCylinder X Y, Category.assoc, ha]
  · rw [Homotopy.mk'_h, ← inr_rightCylinder X Y, Category.assoc, hb]

end join

end SSet
