/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Basic
public import TauCeti.AlgebraicTopology.Quasicategory.Slice
public import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Cylinder
public import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy

/-!
# Lifting a natural transformation to cones

For a natural transformation between two diagrams, a cone on the source, and a
limit cone on the target, there is a compatible natural transformation of cones.
In particular, a map of diagrams induces a map between any chosen limit cones.
Dually one may prescribe any cocone on the target and a colimit cocone on the source.

The geometric ingredient is that the cylinder on a join is the pushout of two
joins, one with the cylinder on the first factor and one with the cylinder on the
second. They meet along the graph of the canonical map from the join to the interval.
-/

public section

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory

namespace SSet

namespace join

variable (X Y : SSet.{u})

/-- The order map on the join of an edge and a point that repeats the final vertex. -/
private noncomputable def repeatLast : join Δ[1] Δ[0] ⟶ (Δ[1] : SSet.{u}) :=
  (stdSimplexIso 1 0).hom ≫ stdSimplex.σ 1

private lemma inl_repeatLast :
    inl Δ[1] Δ[0] ≫ repeatLast.{u} = 𝟙 _ := by
  refine yonedaEquiv.injective (stdSimplex.ext _ _ fun j ↦ ?_)
  rw [repeatLast, ← Category.assoc, yonedaEquiv_comp, stdSimplex.σ_app_apply,
    yonedaEquiv_inl_comp_stdSimplexIso_hom (n := 1) (m := 0) j]
  fin_cases j <;> rfl

private lemma inr_repeatLast :
    inr Δ[1] Δ[0] ≫ repeatLast.{u} = const (stdSimplex.const 1 1 _) := by
  refine yonedaEquiv.injective (stdSimplex.ext _ _ fun j ↦ ?_)
  rw [repeatLast, ← Category.assoc, yonedaEquiv_comp, stdSimplex.σ_app_apply,
    yonedaEquiv_inr_comp_stdSimplexIso_hom (n := 1) (m := 0) j]
  fin_cases j
  rfl

/-- The order map on the join of a point and an edge that repeats the first vertex. -/
private noncomputable def repeatFirst : join Δ[0] Δ[1] ⟶ (Δ[1] : SSet.{u}) :=
  (stdSimplexIso 0 1).hom ≫ stdSimplex.σ 0

private lemma inl_repeatFirst :
    inl Δ[0] Δ[1] ≫ repeatFirst.{u} = const (stdSimplex.const 1 0 _) := by
  refine yonedaEquiv.injective (stdSimplex.ext _ _ fun j ↦ ?_)
  rw [repeatFirst, ← Category.assoc, yonedaEquiv_comp, stdSimplex.σ_app_apply,
    yonedaEquiv_inl_comp_stdSimplexIso_hom (n := 0) (m := 1) j]
  fin_cases j
  rfl

private lemma inr_repeatFirst :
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
  apply CartesianMonoidalCategory.hom_ext <;> simp [leftCylinder, inl_repeatLast]

@[reassoc (attr := simp)]
lemma inr_leftCylinder :
    inr _ _ ≫ leftCylinder X Y = inr X Y ≫ ι₁ := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [leftCylinder, inr_repeatLast]

@[reassoc (attr := simp)]
lemma inl_rightCylinder :
    inl _ _ ≫ rightCylinder X Y = inl X Y ≫ ι₀ := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [rightCylinder, inl_repeatFirst]

@[reassoc (attr := simp)]
lemma inr_rightCylinder :
    inr _ _ ≫ rightCylinder X Y = inr X Y ▷ Δ[1] := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [rightCylinder, inr_repeatFirst]

@[reassoc (attr := simp)]
lemma leftCylinder_fst :
    leftCylinder X Y ≫ fst _ _ = map (fst X _) (𝟙 Y) := by
  simp [leftCylinder]

@[reassoc (attr := simp)]
lemma rightCylinder_fst :
    rightCylinder X Y ≫ fst _ _ = map (𝟙 X) (fst Y _) := by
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

variable {X Y} {Z U V : SSet.{u}}

/-- If a map over the interval is monic on both ends of a join, it is monic. -/
private lemma mono_of_mono_inl_inr (a : join X Y ⟶ Z) (p : Z ⟶ Δ[1])
    (hp : a ≫ p = π X Y) (hl : Mono (inl X Y ≫ a)) (hr : Mono (inr X Y ≫ a)) :
    Mono a where
  right_cancellation {T} f g h := by
    have e : f ≫ π X Y = g ≫ π X Y := by rw [← hp, ← Category.assoc, h, Category.assoc]
    refine hom_ext_joinFiber fun i ↦ ?_
    fin_cases i
    · obtain ⟨f', hf⟩ := exists_comp_inl_eq_iff.2
        (show ((joinFiber (f ≫ π X Y) 0).ι ≫ f) ≫ π X Y = _ by simp)
      obtain ⟨g', hg⟩ := exists_comp_inl_eq_iff.2
        (show ((joinFiber (f ≫ π X Y) 0).ι ≫ g) ≫ π X Y = _ by simp [← e])
      have h' : f' = g' := (cancel_mono (inl X Y ≫ a)).1 (by
        rw [← Category.assoc, hf, ← Category.assoc, hg, Category.assoc, h, Category.assoc])
      exact hf.symm.trans (h' ▸ hg)
    · obtain ⟨f', hf⟩ := exists_comp_inr_eq_iff.2
        (show ((joinFiber (f ≫ π X Y) 1).ι ≫ f) ≫ π X Y = _ by simp)
      obtain ⟨g', hg⟩ := exists_comp_inr_eq_iff.2
        (show ((joinFiber (f ≫ π X Y) 1).ι ≫ g) ≫ π X Y = _ by simp [← e])
      have h' : f' = g' := (cancel_mono (inr X Y ≫ a)).1 (by
        rw [← Category.assoc, hf, ← Category.assoc, hg, Category.assoc, h, Category.assoc])
      exact hf.symm.trans (h' ▸ hg)

instance mono_leftCylinder (X Y : SSet.{u}) : Mono (leftCylinder X Y) :=
  mono_of_mono_inl_inr _ (fst _ _ ≫ π X Y) (by simp)
    (by rw [inl_leftCylinder]; exact (tensorRight Δ[1]).map_mono _)
    (mono_of_mono_fac (show _ ≫ fst _ _ = inr X Y by simp))

instance mono_rightCylinder (X Y : SSet.{u}) : Mono (rightCylinder X Y) :=
  mono_of_mono_inl_inr _ (fst _ _ ≫ π X Y) (by simp)
    (mono_of_mono_fac (show _ ≫ fst _ _ = inl X Y by simp))
    (by rw [inr_rightCylinder]; exact (tensorRight Δ[1]).map_mono _)

private lemma time_eq_of_joinData (e : JoinData Z U V) (g : join U V ⟶ Δ[1])
    (b : Z ⟶ Δ[1]) (hl : e.left ≫ inl U V ≫ g = (joinFiber e.p 0).ι ≫ b)
    (hr : e.right ≫ inr U V ≫ g = (joinFiber e.p 1).ι ≫ b) :
    homEquiv.symm e ≫ g = b := by
  apply hom_ext_joinFiber_stdSimplex e.p
  intro j
  rcases (show ∀ j : Fin 2, j = 0 ∨ j = 1 by decide) j with rfl | rfl
  · rw [← Category.assoc, joinFiber_zero_ι_comp_homEquiv_symm, Category.assoc, hl]
  · rw [← Category.assoc, joinFiber_one_ι_comp_homEquiv_symm, Category.assoc, hr]

/-- A map into the cylinder factors through the left piece precisely when its time
coordinate is one over the right end of the join. -/
lemma exists_comp_leftCylinder_iff (a : Z ⟶ join X Y) (b : Z ⟶ Δ[1]) :
    (∃ f, f ≫ leftCylinder X Y = lift a b) ↔
      (joinFiber (a ≫ π X Y) 1).ι ≫ b = const (stdSimplex.const 1 1 _) := by
  constructor
  · rintro ⟨f, hf⟩
    let i := (joinFiber (a ≫ π X Y) 1).ι
    obtain ⟨g, hg⟩ := exists_comp_inr_eq_iff.2 (show (i ≫ f) ≫ π _ _ = _ by
      have e : f ≫ π _ _ = a ≫ π X Y := by
        simpa using congrArg (· ≫ fst _ _ ≫ π X Y) hf
      rw [Category.assoc, e, joinFiber_ι_comp])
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
      apply time_eq_of_joinData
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
    obtain ⟨g, hg⟩ := exists_comp_inl_eq_iff.2 (show (i ≫ f) ≫ π _ _ = _ by
      have e : f ≫ π _ _ = a ≫ π X Y := by
        simpa using congrArg (· ≫ fst _ _ ≫ π X Y) hf
      rw [Category.assoc, e, joinFiber_ι_comp])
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
      apply time_eq_of_joinData
      · rw [← homEquiv_p] at hb
        simpa [e, d] using hb.symm
      · simp [e]

private lemma mem_range_iff {d : ℕ} (f : U ⟶ V) (g : Δ[d] ⟶ V) :
    yonedaEquiv g ∈ (Subcomplex.range f).obj _ ↔ ∃ k, k ≫ f = g := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨yonedaEquiv.symm x, yonedaEquiv.injective (by
      rw [yonedaEquiv_comp, Equiv.apply_symm_apply]; exact hx)⟩
  · rintro ⟨k, rfl⟩
    exact ⟨yonedaEquiv k, (yonedaEquiv_comp _ _).symm⟩

private lemma simplex_eq_lift {d : ℕ} (x : (U ⊗ V) _⦋d⦌) :
    ∃ (a : Δ[d] ⟶ U) (b : Δ[d] ⟶ V), yonedaEquiv (lift a b) = x := by
  obtain ⟨g, rfl⟩ := yonedaEquiv.surjective x
  exact ⟨g ≫ fst _ _, g ≫ snd _ _, by simp⟩

private lemma joinFiber_time_eq {d : ℕ} (p b : Δ[d] ⟶ (Δ[1] : SSet.{u})) (e : Fin 2)
    (h : ∀ j, yonedaEquiv p j = e → yonedaEquiv b j = e) :
    (joinFiber p e).ι ≫ b = const (stdSimplex.const 1 e _) := by
  apply stdSimplex.hom_ext
  rintro ⟨y, hy⟩
  refine stdSimplex.ext _ _ fun j ↦ ?_
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply, stdSimplex.hom_app_apply,
    stdSimplex.const_app_apply]
  exact h _ (yonedaEquiv_apply_of_mem_joinFiber hy j)

/-- Two monotone maps from an ordinal to the interval are comparable. -/
private lemma time_dichotomy {d : ℕ} (p b : Δ[d] ⟶ (Δ[1] : SSet.{u})) :
    (joinFiber p 1).ι ≫ b = const (stdSimplex.const 1 1 _) ∨
    (joinFiber p 0).ι ≫ b = const (stdSimplex.const 1 0 _) := by
  by_cases h : ∀ j, yonedaEquiv p j = 1 → yonedaEquiv b j = 1
  · exact Or.inl (joinFiber_time_eq p b 1 h)
  push Not at h
  obtain ⟨j, hp, hb⟩ := h
  refine Or.inr (joinFiber_time_eq p b 0 fun k hk ↦ ?_)
  have hkj : k ≤ j := le_of_not_gt fun hjk ↦ by
    have := (yonedaEquiv p).down.toOrderHom.monotone hjk.le
    change yonedaEquiv p j ≤ yonedaEquiv p k at this
    rw [hp, hk] at this
    exact (by decide : ¬ (1 : Fin 2) ≤ 0) this
  by_contra hf
  have := (yonedaEquiv b).down.toOrderHom.monotone hkj
  change yonedaEquiv b k ≤ yonedaEquiv b j at this
  rw [Fin.eq_one_of_ne_zero _ hf] at this
  exact hb (le_antisymm (Fin.le_last _) this)

variable (X Y)

private lemma bicartSq_cylinder :
    Subcomplex.BicartSq (Subcomplex.range (lift (𝟙 _) (π X Y)))
      (Subcomplex.range (leftCylinder X Y)) (Subcomplex.range (rightCylinder X Y)) ⊤ where
  sup_eq := by
    refine top_unique ?_
    rintro ⟨⟨d⟩⟩ x -
    obtain ⟨a, b, rfl⟩ := simplex_eq_lift x
    rcases time_dichotomy (a ≫ π X Y) b with h | h
    · exact Or.inl ((mem_range_iff _ _).2 ((exists_comp_leftCylinder_iff _ _).2 h))
    · exact Or.inr ((mem_range_iff _ _).2 ((exists_comp_rightCylinder_iff _ _).2 h))
  inf_eq := by
    apply le_antisymm
    · rintro ⟨⟨d⟩⟩ x ⟨hx, hy⟩
      obtain ⟨a, b, rfl⟩ := simplex_eq_lift x
      have h₁ := (exists_comp_leftCylinder_iff a b).1 ((mem_range_iff _ _).1 hx)
      have h₀ := (exists_comp_rightCylinder_iff a b).1 ((mem_range_iff _ _).1 hy)
      have e : b = a ≫ π X Y := by
        apply hom_ext_joinFiber_stdSimplex (a ≫ π X Y)
        intro j
        rw [joinFiber_ι_comp]
        rcases (show ∀ j : Fin 2, j = 0 ∨ j = 1 by decide) j with rfl | rfl
        · exact h₀
        · exact h₁
      exact (mem_range_iff _ _).2 ⟨a, by rw [comp_lift, Category.comp_id, e]⟩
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

variable {X Y} {C : SSet.{u}} [C.Quasicategory]

/-- A map from a join extends across the cylinder on its second factor given any
homotopy of the second factor starting at the restriction of the map. -/
theorem exists_extension_rightCylinder (f : join X Y ⟶ C) (H : Y ⊗ Δ[1] ⟶ C)
    (h : inr X Y ≫ f = ι₀ ≫ H) :
    ∃ b : join X (Y ⊗ Δ[1]) ⟶ C, map (𝟙 X) ι₀ ≫ b = f ∧ inr _ _ ≫ b = H := by
  let s := inl X Y ≫ f
  let t : Y ⟶ coslice s := coslice.homEquiv.symm ⟨f, rfl⟩
  have sq : CommSq t ι₀ (coslice.π s) H :=
    ⟨by rw [coslice.comp_π, Equiv.apply_symm_apply, h]⟩
  have := (leftAnodyneExtensions_ι₀ Y).hasLiftingProperty (coslice.π s)
  refine ⟨(coslice.homEquiv sq.lift).val, ?_, ?_⟩
  · rw [← coslice.homEquiv_comp_coe, sq.fac_left, Equiv.apply_symm_apply]
  · rw [← coslice.comp_π, sq.fac_right]

/-- A map from a join extends across the cylinder on its first factor given any
homotopy of the first factor ending at the restriction of the map. -/
theorem exists_extension_leftCylinder (f : join X Y ⟶ C) (H : X ⊗ Δ[1] ⟶ C)
    (h : inl X Y ≫ f = ι₁ ≫ H) :
    ∃ a : join (X ⊗ Δ[1]) Y ⟶ C, map ι₁ (𝟙 Y) ≫ a = f ∧ inl _ _ ≫ a = H := by
  let s := inr X Y ≫ f
  let t : X ⟶ slice s := slice.homEquiv.symm ⟨f, rfl⟩
  have sq : CommSq t ι₁ (slice.π s) H :=
    ⟨by rw [slice.comp_π, Equiv.apply_symm_apply, h]⟩
  have := (rightAnodyneExtensions_ι₁ X).hasLiftingProperty (slice.π s)
  refine ⟨(slice.homEquiv sq.lift).val, ?_, ?_⟩
  · rw [← slice.homEquiv_comp_coe, sq.fac_left, Equiv.apply_symm_apply]
  · rw [← slice.comp_π, sq.fac_right]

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
  · change inl X Y ▷ Δ[1] ≫ g = _
    rw [← inl_leftCylinder X Y, Category.assoc, ha]
  · change inr X Y ▷ Δ[1] ≫ g = _
    rw [← inr_rightCylinder X Y, Category.assoc, hb]

end join

variable {X Y C K : SSet.{u}}

private lemma homotopy_of_edge {f g : Δ[0] ⟶ X}
    (e : Edge (yonedaEquiv f) (yonedaEquiv g)) : Nonempty (Homotopy f g) := by
  refine ⟨.mk' (snd _ _ ≫ yonedaEquiv.symm e.edge) ?_ ?_⟩
  · rw [ι₀_snd_assoc, const_comp, e.yonedaEquiv_symm_edge_app_zero]
    exact yonedaEquiv.injective (yonedaEquiv_const _)
  · rw [ι₁_snd_assoc, const_comp, e.yonedaEquiv_symm_edge_app_one]
    exact yonedaEquiv.injective (yonedaEquiv_const _)

namespace slice

variable [C.Quasicategory] {p q : K ⟶ C}

/-- Given a cone on the source diagram and a limit cone on the target diagram,
a natural transformation lifts to a natural transformation between the specified cones. -/
theorem IsLimit.exists_homotopy {d : (slice q) _⦋0⦌} (hd : IsLimit q d)
    (H : Homotopy p q) (c : (slice p) _⦋0⦌) :
    ∃ G : Homotopy (objEquiv c).val (objEquiv d).val, join.inr _ _ ▷ Δ[1] ≫ G.h = H.h := by
  obtain ⟨b, hb, hb'⟩ := join.exists_extension_rightCylinder (objEquiv c).val H.h
    ((objEquiv c).property.trans H.h₀.symm)
  let f : Δ[0] ⟶ slice q := homEquiv.symm ⟨join.map (𝟙 _) ι₁ ≫ b, by
    rw [join.inr_map_assoc, hb', H.h₁]⟩
  obtain ⟨e⟩ := hd.nonempty_edge (yonedaEquiv f)
  obtain ⟨L⟩ := homotopy_of_edge (f := f) (g := yonedaEquiv.symm d) (by
    rw [Equiv.apply_symm_apply]; exact e)
  let a := (homEquiv L.h).val
  have h : join.map ι₀ (𝟙 _) ≫ a = join.map (𝟙 _) ι₁ ≫ b := by
    rw [← homEquiv_comp_coe, L.h₀, Equiv.apply_symm_apply]
  have ha : join.map ι₁ (𝟙 _) ≫ a = (objEquiv d).val := by
    have e' := objEquiv_app_coe L.h (yonedaEquiv (ι₁ : Δ[0] ⟶ Δ[0] ⊗ Δ[1]))
    rw [← yonedaEquiv_comp, L.h₁, Equiv.apply_symm_apply, Equiv.symm_apply_apply] at e'
    exact e'.symm
  obtain ⟨G, -, hG⟩ := join.exists_homotopy_of_cylinders a b h
  exact ⟨.mk' G.h (G.h₀.trans hb) (G.h₁.trans ha), hG.trans hb'⟩

end slice

namespace coslice

variable [C.Quasicategory] {p q : K ⟶ C}

/-- Given a colimit cocone on the source diagram and a cocone on the target diagram,
a natural transformation lifts to a natural transformation between the specified cocones. -/
theorem IsColimit.exists_homotopy {c : (coslice p) _⦋0⦌} (hc : IsColimit p c)
    (H : Homotopy p q) (d : (coslice q) _⦋0⦌) :
    ∃ G : Homotopy (objEquiv c).val (objEquiv d).val, join.inl _ _ ▷ Δ[1] ≫ G.h = H.h := by
  obtain ⟨a, ha, ha'⟩ := join.exists_extension_leftCylinder (objEquiv d).val H.h
    ((objEquiv d).property.trans H.h₁.symm)
  let g : Δ[0] ⟶ coslice p := homEquiv.symm ⟨join.map ι₀ (𝟙 _) ≫ a, by
    rw [join.inl_map_assoc, ha', H.h₀]⟩
  obtain ⟨e⟩ := hc.nonempty_edge (yonedaEquiv g)
  obtain ⟨L⟩ := homotopy_of_edge (f := yonedaEquiv.symm c) (g := g) (by
    rw [Equiv.apply_symm_apply]; exact e)
  let b := (homEquiv L.h).val
  have h : join.map ι₀ (𝟙 _) ≫ a = join.map (𝟙 _) ι₁ ≫ b := by
    rw [← homEquiv_comp_coe, L.h₁, Equiv.apply_symm_apply]
  have hb : join.map (𝟙 _) ι₀ ≫ b = (objEquiv c).val := by
    rw [← homEquiv_comp_coe, L.h₀, objEquiv_apply]
  obtain ⟨G, hG, -⟩ := join.exists_homotopy_of_cylinders a b h
  exact ⟨.mk' G.h (G.h₀.trans hb) (G.h₁.trans ha), hG.trans ha'⟩

end coslice

end SSet
