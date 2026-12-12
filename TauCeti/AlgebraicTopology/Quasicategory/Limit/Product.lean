/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.HasLimits
public import TauCeti.AlgebraicTopology.Quasicategory.Product
public import TauCeti.AlgebraicTopology.Quasicategory.Stable

/-!
# Limits and colimits in products of quasicategories

A cone over a diagram in a product is limiting exactly when its projection to every factor
is limiting. The dual statement holds for colimits. In particular products inherit limits
and colimits of each size, and the projections preserve them. As an application, arbitrary
products of stable quasicategories are stable.

These statements apply to any product fan of simplicial sets. The proof uses the universal
property of the join description of (co)slices and the boundary extension criteria for
terminal and initial vertices. It works without inner horn filling hypotheses.
-/

public section

universe w v u

open CategoryTheory Limits MonoidalCategory Simplicial

namespace SSet

variable {ι : Type v} {X : ι → SSet.{u}} {F : Fan X}

/-- The projections from a product jointly distinguish vertices. -/
lemma vertex_ext_of_isLimit_fan (hF : IsLimit F) {x y : F.pt _⦋0⦌}
    (h : ∀ i, (F.proj i).app _ x = (F.proj i).app _ y) : x = y := by
  apply yonedaEquiv.symm.injective
  refine Fan.IsLimit.hom_ext hF _ _ fun i ↦ yonedaEquiv.injective ?_
  simpa only [yonedaEquiv_comp, Equiv.apply_symm_apply] using h i

/-- A componentwise condition on vertices is realizable in a product if and only if
it is realizable in each factor. -/
lemma exists_vertex_iff_of_isLimit_fan (hF : IsLimit F) (P : ∀ i, X i _⦋0⦌ → Prop) :
    (∃ x : F.pt _⦋0⦌, ∀ i, P i ((F.proj i).app _ x)) ↔ ∀ i, ∃ y, P i y := by
  constructor
  · rintro ⟨x, hx⟩ i
    exact ⟨_, hx i⟩
  · intro h
    choose y hy using h
    refine ⟨yonedaEquiv (Fan.IsLimit.lift hF fun i ↦ yonedaEquiv.symm (y i)), fun i ↦ ?_⟩
    rw [← yonedaEquiv_comp, Fan.IsLimit.fac, Equiv.apply_symm_apply]
    exact hy i

/-- Boundary extension at a prescribed vertex can be tested in each factor. To lift a
boundary in just one factor we use constant boundaries at the other components. -/
private lemma extends_boundary_iff_of_isLimit_fan (hF : IsLimit F) (x : F.pt _⦋0⦌)
    {n : ℕ} (v : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌) :
    (∀ σ₀ : (∂Δ[n + 1] : SSet) ⟶ F.pt, σ₀.app _ v = x →
      ∃ σ : Δ[n + 1] ⟶ F.pt, σ₀ = ∂Δ[n + 1].ι ≫ σ) ↔
    ∀ i, ∀ σ₀ : (∂Δ[n + 1] : SSet) ⟶ X i, σ₀.app _ v = (F.proj i).app _ x →
      ∃ σ : Δ[n + 1] ⟶ X i, σ₀ = ∂Δ[n + 1].ι ≫ σ := by
  classical
  constructor
  · intro h i σ₀ hσ₀
    let t : ∀ j, (∂Δ[n + 1] : SSet) ⟶ X j :=
      Function.update (fun j ↦ const ((F.proj j).app _ x)) i σ₀
    obtain ⟨σ, hσ⟩ := h (Fan.IsLimit.lift hF t) (by
      refine vertex_ext_of_isLimit_fan hF fun j ↦ ?_
      rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, Fan.IsLimit.fac]
      by_cases hj : j = i
      · subst j
        simpa [t] using hσ₀
      · simp [t, Function.update_of_ne hj])
    refine ⟨σ ≫ F.proj i, ?_⟩
    rw [← Category.assoc, ← hσ, Fan.IsLimit.fac]
    simp [t]
  · intro h σ₀ hσ₀
    choose σ hσ using fun i ↦ h i (σ₀ ≫ F.proj i) (by simp [hσ₀])
    refine ⟨Fan.IsLimit.lift hF σ, Fan.IsLimit.hom_ext hF _ _ fun i ↦ ?_⟩
    rw [Category.assoc, Fan.IsLimit.fac, hσ]

/-- A vertex of a product is terminal if and only if all of its components are terminal. -/
lemma isTerminalVertex_iff_of_isLimit_fan (hF : IsLimit F) (x : F.pt _⦋0⦌) :
    F.pt.IsTerminalVertex x ↔ ∀ i, (X i).IsTerminalVertex ((F.proj i).app _ x) := by
  simp only [isTerminalVertex_iff, yonedaEquiv_comp, ← NatTrans.naturality_apply,
    boundary.map_const_yonedaEquiv_ι]
  rw [forall_comm (α := ι)]
  exact forall_congr' fun n ↦ extends_boundary_iff_of_isLimit_fan hF x _

/-- A vertex of a product is initial if and only if all of its components are initial. -/
lemma isInitialVertex_iff_of_isLimit_fan (hF : IsLimit F) (x : F.pt _⦋0⦌) :
    F.pt.IsInitialVertex x ↔ ∀ i, (X i).IsInitialVertex ((F.proj i).app _ x) := by
  simp only [isInitialVertex_iff]
  rw [forall_comm (α := ι)]
  exact forall_congr' fun n ↦ extends_boundary_iff_of_isLimit_fan hF x _

variable {K : SSet.{u}}

/-- If maps into the proposed product and its factors respectively classify extensions
of a diagram and its projections across the same map, they form a product as well. -/
private noncomputable def isLimitFanOfExtensions (hF : IsLimit F) (p : K ⟶ F.pt)
    {Y : ι → SSet.{u}} (G : Fan Y) {J : SSet.{u} → SSet.{u}} (incl : ∀ A, K ⟶ J A)
    (e : ∀ A, (A ⟶ G.pt) ≃ { τ : J A ⟶ F.pt // incl A ≫ τ = p })
    (e' : ∀ A i, (A ⟶ Y i) ≃ { τ : J A ⟶ X i // incl A ≫ τ = p ≫ F.proj i })
    (h : ∀ A (g : A ⟶ G.pt) i, (e' A i (g ≫ G.proj i)).val = (e A g).val ≫ F.proj i) :
    IsLimit G := by
  refine Fan.IsLimit.mk _ (fun s ↦ (e s.pt).symm ⟨Fan.IsLimit.lift hF
      (fun i ↦ (e' s.pt i (s.proj i)).val), ?_⟩) ?_ ?_
  · refine Fan.IsLimit.hom_ext hF _ _ fun i ↦ ?_
    rw [Category.assoc, Fan.IsLimit.fac]
    exact (e' s.pt i (s.proj i)).property
  · intro s i
    apply (e' s.pt i).injective
    apply Subtype.ext
    rw [h, Equiv.apply_symm_apply, Fan.IsLimit.fac]
  · intro s m hm
    apply (e s.pt).injective
    apply Subtype.ext
    rw [Equiv.apply_symm_apply]
    refine Fan.IsLimit.hom_ext hF _ _ fun i ↦ ?_
    rw [Fan.IsLimit.fac, ← hm i, h]

namespace slice

/-- The slice of a product is the product of the slices of the projected diagrams. -/
noncomputable def isLimitFanMap (hF : Limits.IsLimit F) (p : K ⟶ F.pt) :
    Limits.IsLimit (Fan.mk (slice p) (f := fun i ↦ slice (p ≫ F.proj i))
      fun i ↦ map (𝟙 _) (F.proj i) (Category.id_comp _)) :=
  isLimitFanOfExtensions hF p _ (J := fun A ↦ join A K) (fun A ↦ join.inr A K)
    (fun _ ↦ homEquiv) (fun _ _ ↦ homEquiv) fun A g i ↦ by
      change (homEquiv (g ≫ map _ _ _)).val = _
      rw [homEquiv_comp_map_coe, join.map_id, Category.id_comp]

/-- A cone in a product is limiting if and only if its projections are limiting. -/
lemma isLimit_iff_of_isLimit_fan (hF : Limits.IsLimit F) (p : K ⟶ F.pt)
    (c : (slice p) _⦋0⦌) : IsLimit p c ↔
      ∀ i, IsLimit (p ≫ F.proj i) ((map (𝟙 _) (F.proj i) (Category.id_comp _)).app _ c) := by
  simp only [isLimit_iff]
  exact isTerminalVertex_iff_of_isLimit_fan (isLimitFanMap hF p) c

/-- A diagram in a product admits a limit if and only if each projection does. -/
lemma exists_isLimit_iff_of_isLimit_fan (hF : Limits.IsLimit F) (p : K ⟶ F.pt) :
    (∃ c, IsLimit p c) ↔ ∀ i, ∃ c, IsLimit (p ≫ F.proj i) c := by
  simp only [isLimit_iff_of_isLimit_fan hF]
  exact exists_vertex_iff_of_isLimit_fan (isLimitFanMap hF p)
    (fun i ↦ IsLimit (p ≫ F.proj i))

end slice

namespace coslice

/-- The coslice of a product is the product of the coslices of the projected diagrams. -/
noncomputable def isLimitFanMap (hF : Limits.IsLimit F) (p : K ⟶ F.pt) :
    Limits.IsLimit (Fan.mk (coslice p) (f := fun i ↦ coslice (p ≫ F.proj i))
      fun i ↦ map (𝟙 _) (F.proj i) (Category.id_comp _)) :=
  isLimitFanOfExtensions hF p _ (J := fun A ↦ join K A) (fun A ↦ join.inl K A)
    (fun _ ↦ homEquiv) (fun _ _ ↦ homEquiv) fun A g i ↦ by
      change (homEquiv (g ≫ map _ _ _)).val = _
      rw [homEquiv_comp_map_coe, join.map_id, Category.id_comp]

/-- A cocone in a product is colimiting if and only if its projections are colimiting. -/
lemma isColimit_iff_of_isLimit_fan (hF : Limits.IsLimit F) (p : K ⟶ F.pt)
    (c : (coslice p) _⦋0⦌) : IsColimit p c ↔
      ∀ i, IsColimit (p ≫ F.proj i) ((map (𝟙 _) (F.proj i) (Category.id_comp _)).app _ c) := by
  simp only [isColimit_iff]
  exact isInitialVertex_iff_of_isLimit_fan (isLimitFanMap hF p) c

/-- A diagram in a product admits a colimit if and only if each projection does. -/
lemma exists_isColimit_iff_of_isLimit_fan (hF : Limits.IsLimit F) (p : K ⟶ F.pt) :
    (∃ c, IsColimit p c) ↔ ∀ i, ∃ c, IsColimit (p ≫ F.proj i) c := by
  simp only [isColimit_iff_of_isLimit_fan hF]
  exact exists_vertex_iff_of_isLimit_fan (isLimitFanMap hF p)
    (fun i ↦ IsColimit (p ≫ F.proj i))

end coslice

/-- Product projections preserve limits of every size. -/
lemma preservesLimitsOfSize_of_isLimit_fan {Y : ι → SSet.{max w u}} {G : Fan Y}
    (hG : IsLimit G) (i : ι) : PreservesLimitsOfSize.{w} (G.proj i) where
  isLimit_map _ p q h c hc := by
    obtain rfl : p ≫ G.proj i = q := by simpa using h
    exact (slice.isLimit_iff_of_isLimit_fan hG p c).1 hc i

/-- Product projections preserve colimits of every size. -/
lemma preservesColimitsOfSize_of_isLimit_fan {Y : ι → SSet.{max w u}} {G : Fan Y}
    (hG : IsLimit G) (i : ι) : PreservesColimitsOfSize.{w} (G.proj i) where
  isColimit_map _ p q h c hc := by
    obtain rfl : p ≫ G.proj i = q := by simpa using h
    exact (coslice.isColimit_iff_of_isLimit_fan hG p c).1 hc i

/-- A map into a product preserves limits if and only if all its components do. -/
lemma preservesLimitsOfSize_iff_of_isLimit_fan {Y : ι → SSet.{max w u}} {G : Fan Y}
    (hG : IsLimit G) {C : SSet.{max w u}} (f : C ⟶ G.pt) :
    PreservesLimitsOfSize.{w} f ↔ ∀ i, PreservesLimitsOfSize.{w} (f ≫ G.proj i) := by
  constructor
  · intro _ i
    have := preservesLimitsOfSize_of_isLimit_fan.{w} hG i
    infer_instance
  · intro hf
    constructor
    intro K p q h c hc
    refine (slice.isLimit_iff_of_isLimit_fan hG q _).2 fun i ↦ ?_
    have hi : 𝟙 _ ≫ p ≫ f ≫ G.proj i = q ≫ G.proj i := by simp [← h]
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app]
    simp only [slice.map_comp, Category.id_comp]
    exact PreservesLimitsOfSize.isLimit_map hi hc

/-- A map into a product preserves colimits if and only if all its components do. -/
lemma preservesColimitsOfSize_iff_of_isLimit_fan {Y : ι → SSet.{max w u}} {G : Fan Y}
    (hG : IsLimit G) {C : SSet.{max w u}} (f : C ⟶ G.pt) :
    PreservesColimitsOfSize.{w} f ↔ ∀ i, PreservesColimitsOfSize.{w} (f ≫ G.proj i) := by
  constructor
  · intro _ i
    have := preservesColimitsOfSize_of_isLimit_fan.{w} hG i
    infer_instance
  · intro hf
    constructor
    intro K p q h c hc
    refine (coslice.isColimit_iff_of_isLimit_fan hG q _).2 fun i ↦ ?_
    have hi : 𝟙 _ ≫ p ≫ f ≫ G.proj i = q ≫ G.proj i := by simp [← h]
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app]
    simp only [coslice.map_comp, Category.id_comp]
    exact PreservesColimitsOfSize.isColimit_map hi hc

variable (Y : ι → SSet.{max w u}) [HasProduct Y]

/-- Products inherit limits from their factors. -/
instance hasLimitsOfSize_piObj [∀ i, (Y i).HasLimitsOfSize.{w}] :
    (∏ᶜ Y).HasLimitsOfSize.{w} where
  exists_isLimit _ p := (slice.exists_isLimit_iff_of_isLimit_fan (productIsProduct Y) p).2
    fun i ↦ HasLimitsOfSize.exists_isLimit (p ≫ Pi.π Y i)

/-- Products inherit colimits from their factors. -/
instance hasColimitsOfSize_piObj [∀ i, (Y i).HasColimitsOfSize.{w}] :
    (∏ᶜ Y).HasColimitsOfSize.{w} where
  exists_isColimit _ p := (coslice.exists_isColimit_iff_of_isLimit_fan (productIsProduct Y) p).2
    fun i ↦ HasColimitsOfSize.exists_isColimit (p ≫ Pi.π Y i)

/-- Each chosen product projection preserves limits. -/
instance preservesLimitsOfSize_pi_π (i : ι) : PreservesLimitsOfSize.{w} (Pi.π Y i) :=
  preservesLimitsOfSize_of_isLimit_fan (productIsProduct Y) i

/-- Each chosen product projection preserves colimits. -/
instance preservesColimitsOfSize_pi_π (i : ι) : PreservesColimitsOfSize.{w} (Pi.π Y i) :=
  preservesColimitsOfSize_of_isLimit_fan (productIsProduct Y) i

/-- Zero vertices are detected componentwise. -/
lemma isZeroVertex_iff_of_isLimit_fan (hF : IsLimit F) (x : F.pt _⦋0⦌) :
    F.pt.IsZeroVertex x ↔ ∀ i, (X i).IsZeroVertex ((F.proj i).app _ x) := by
  simp only [isZeroVertex_iff, isInitialVertex_iff_of_isLimit_fan hF,
    isTerminalVertex_iff_of_isLimit_fan hF, forall_and]

/-- A product admits a zero vertex if and only if all its factors do. -/
lemma hasZeroVertex_iff_of_isLimit_fan (hF : IsLimit F) :
    F.pt.HasZeroVertex ↔ ∀ i, (X i).HasZeroVertex := by
  simp only [hasZeroVertex_iff, isZeroVertex_iff_of_isLimit_fan hF]
  exact exists_vertex_iff_of_isLimit_fan hF (fun i ↦ (X i).IsZeroVertex)

/-- A square in a product is a pullback if and only if each projection is a pullback. -/
lemma isPullbackSquare_iff_of_isLimit_fan (hF : IsLimit F) (σ : Δ[1] ⊗ Δ[1] ⟶ F.pt) :
    IsPullbackSquare σ ↔ ∀ i, IsPullbackSquare (σ ≫ F.proj i) := by
  rw [isPullbackSquare_iff, slice.isLimit_iff_of_isLimit_fan hF]
  refine forall_congr' fun i ↦ ?_
  have h : square.cospan (σ ≫ F.proj i) = square.cospan σ ≫ F.proj i := by
    simp [square.cospan_def]
  rw [isPullbackSquare_iff_isLimit h]
  refine iff_of_eq (congrArg (slice.IsLimit _) (slice.objEquiv.injective (Subtype.ext ?_)))
  rw [slice.objEquiv_map_app_coe, square.objEquiv_cone, join.map_id, Category.id_comp,
    Equiv.apply_symm_apply, Category.assoc]

/-- A square in a product is a pushout if and only if each projection is a pushout. -/
lemma isPushoutSquare_iff_of_isLimit_fan (hF : IsLimit F) (σ : Δ[1] ⊗ Δ[1] ⟶ F.pt) :
    IsPushoutSquare σ ↔ ∀ i, IsPushoutSquare (σ ≫ F.proj i) := by
  rw [isPushoutSquare_iff, coslice.isColimit_iff_of_isLimit_fan hF]
  refine forall_congr' fun i ↦ ?_
  have h : square.span (σ ≫ F.proj i) = square.span σ ≫ F.proj i := by
    simp [square.span_def]
  rw [isPushoutSquare_iff_isColimit h]
  refine iff_of_eq (congrArg (coslice.IsColimit _) (coslice.objEquiv.injective (Subtype.ext ?_)))
  rw [coslice.objEquiv_map_app_coe, square.objEquiv_cocone, join.map_id, Category.id_comp,
    Equiv.apply_symm_apply, Category.assoc]

/-- A product of stable quasicategories is stable. -/
instance isStable_piObj (X : ι → SSet.{u}) [HasProduct X] [∀ i, (X i).Quasicategory]
    [∀ i, (X i).IsStable] : (∏ᶜ X).IsStable where
  hasZeroVertex := (hasZeroVertex_iff_of_isLimit_fan (productIsProduct X)).2
    fun _ ↦ IsStable.hasZeroVertex
  exists_isLimit p := (slice.exists_isLimit_iff_of_isLimit_fan (productIsProduct X) p).2
    fun i ↦ IsStable.exists_isLimit (p ≫ Pi.π X i)
  exists_isColimit p := (coslice.exists_isColimit_iff_of_isLimit_fan (productIsProduct X) p).2
    fun i ↦ IsStable.exists_isColimit (p ≫ Pi.π X i)
  isPullbackSquare_iff_isPushoutSquare σ := by
    rw [isPullbackSquare_iff_of_isLimit_fan (productIsProduct X),
      isPushoutSquare_iff_of_isLimit_fan (productIsProduct X)]
    exact forall_congr' fun i ↦ IsStable.isPullbackSquare_iff_isPushoutSquare _

end SSet
