/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.AlgebraicTopology.Reedy.Basic
public import TauCeti.CategoryTheory.FiniteInjection
public import TauCeti.CategoryTheory.Action.Transitive
public import Mathlib.AlgebraicTopology.Reedy.SimplexCategory
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.Index
public import Mathlib.CategoryTheory.FintypeCat
public import Mathlib.CategoryTheory.ConcreteCategory.EpiMono

/-!
# Examples of Reedy categories with symmetries

These are the examples of Riehl, *Inductive presentations of generalized Reedy categories*,
p. 32 and Berger–Moerdijk, *On an extension of the notion of Reedy category*, §1.8.
We use nonempty transitive actions as a model for the orbit category.
-/

public section

open CategoryTheory MorphismProperty

namespace TauCeti.ReedyData

variable {C : Type*} [Category* C] {α : Type*}
  [LinearOrder α] [OrderBot α] [SuccOrder α] [WellFoundedLT α]

/-- A grading strictly increasing on non-isomorphisms gives a direct Reedy category. -/
def direct (degree : C → α) (invariant : ∀ ⦃X Y⦄, (X ≅ Y) → degree X = degree Y)
    (strict : ∀ ⦃X Y⦄ (f : X ⟶ Y), ¬ IsIso f → degree X < degree Y) :
    ReedyData (isomorphisms C) ⊤ α where
  deg := degree
  deg_eq_of_iso e := invariant e
  lt₁ _ hf hn := (hn hf).elim
  lt₂ f _ := strict f
  inf_eq := inf_top_eq _
  exists_fac f := ⟨⟨_, 𝟙 _, f, Category.id_comp _, inferInstanceAs (IsIso (𝟙 _)), trivial⟩⟩
  exists_iso f p q := by
    have : IsIso p.i := p.hi
    have : IsIso q.i := q.hi
    exact ⟨(asIso p.i).symm ≪≫ asIso q.i, by simp, by simp [IsIso.inv_comp_eq]⟩

/-- A grading strictly decreasing on non-isomorphisms gives an inverse Reedy category. -/
def inverse (degree : C → α) (invariant : ∀ ⦃X Y⦄, (X ≅ Y) → degree X = degree Y)
    (strict : ∀ ⦃X Y⦄ (f : X ⟶ Y), ¬ IsIso f → degree Y < degree X) :
    ReedyData ⊤ (isomorphisms C) α where
  deg := degree
  deg_eq_of_iso e := invariant e
  lt₁ f _ := strict f
  lt₂ _ hf hn := (hn hf).elim
  inf_eq := top_inf_eq _
  exists_fac f := ⟨⟨_, f, 𝟙 _, Category.comp_id _, trivial, inferInstanceAs (IsIso (𝟙 _))⟩⟩
  exists_iso f p q := by
    have : IsIso p.p := p.hp
    have : IsIso q.p := q.hp
    exact ⟨asIso p.p ≪≫ (asIso q.p).symm, by simp [← Category.assoc, IsIso.comp_inv_eq], by simp⟩

/-- Every groupoid is Reedy with all objects in degree zero. -/
def groupoid (C : Type*) [Category* C] [IsGroupoid C] :
    ReedyData (⊤ : MorphismProperty C) ⊤ ℕ where
  deg _ := 0
  deg_eq_of_iso _ := rfl
  lt₁ _ _ hn := (hn inferInstance).elim
  lt₂ _ _ hn := (hn inferInstance).elim
  inf_eq := by ext; exact iff_of_true ⟨trivial, trivial⟩ (isomorphisms.infer_property _)
  exists_fac f := ⟨⟨_, 𝟙 _, f, Category.id_comp _, trivial, trivial⟩⟩
  exists_iso f p q := by
    exact ⟨(asIso p.i).symm ≪≫ asIso q.i, by simp, by simp [IsIso.inv_comp_eq]⟩

/-- The classical Reedy category of finite nonempty ordinals and monotone maps. -/
abbrev simplex : ReedyData (epimorphisms SimplexCategory) (monomorphisms _) ℕ :=
  SimplexCategory.reedyStructure.toReedyData

private lemma len_le {X Y : FinInj} (f : X ⟶ Y) : X.len ≤ Y.len := by
  simpa using Fintype.card_le_of_embedding (FinInj.toEmbedding f)

/-- Injections between finite sets raise cardinality unless invertible. -/
def finiteInjections : ReedyData (isomorphisms FinInj) ⊤ ℕ :=
  direct FinInj.len (fun _ _ e ↦ le_antisymm (len_le e.hom) (len_le e.inv)) fun X Y f hn ↦ by
    apply lt_of_le_not_ge (len_le f)
    intro h
    let e := FinInj.toEmbedding f
    let equiv := Equiv.ofBijective e (e.injective.bijective_of_nat_card_le (by
      simpa only [Nat.card_fin] using h))
    exact hn ⟨FinInj.homMk equiv.symm.toEmbedding,
      by apply FinInj.hom_ext; intro x; simp only [FinInj.comp_apply, FinInj.id_apply,
        FinInj.toEmbedding_homMk]; exact equiv.symm_apply_apply x,
      by apply FinInj.hom_ext; intro x; simp only [FinInj.comp_apply, FinInj.id_apply,
        FinInj.toEmbedding_homMk]; exact equiv.apply_symm_apply x⟩

private lemma range_eq {X Y : FintypeCat} {f : X ⟶ Y}
    (p : (MorphismProperty.surjective FintypeCat).MapFactorizationData
      (MorphismProperty.injective FintypeCat) f) :
    Set.range p.p = Set.range f := by
  have h : Function.Surjective p.i := p.hi
  exact (h.range_comp p.p).symm.trans (congrArg (fun g : X ⟶ Y ↦ Set.range g) p.fac)

/-- The image factorisation gives a Reedy structure on finite sets graded by cardinality. -/
noncomputable def finiteSets :
    ReedyData (MorphismProperty.surjective FintypeCat) (MorphismProperty.injective _) ℕ where
  deg X := Nat.card X
  deg_eq_of_iso e := Nat.card_congr (FintypeCat.equivEquivIso.symm e)
  lt₁ f hf hn := by
    have h : Function.Surjective f := hf
    exact lt_of_le_not_ge (Nat.card_le_card_of_surjective f h) fun hle ↦
      hn ((ConcreteCategory.isIso_iff_bijective f).mpr (h.bijective_of_nat_card_le hle))
  lt₂ f hf hn := by
    have h : Function.Injective f := hf
    exact lt_of_le_not_ge (Nat.card_le_card_of_injective f h) fun hle ↦
      hn ((ConcreteCategory.isIso_iff_bijective f).mpr (h.bijective_of_nat_card_le hle))
  inf_eq := by
    ext X Y f
    exact and_comm.trans (ConcreteCategory.isIso_iff_bijective f).symm
  exists_fac f := by
    exact ⟨⟨FintypeCat.of (Set.range f), FintypeCat.homMk (Set.rangeFactorization f),
      FintypeCat.homMk Subtype.val, rfl, Set.rangeFactorization_surjective,
      Subtype.val_injective⟩⟩
  exists_iso f p q := by
    let changeRange := Equiv.subtypeEquivRight
      (fun y ↦ Set.ext_iff.mp ((range_eq p).trans (range_eq q).symm) y)
    let e := (Equiv.ofInjective p.p p.hp).trans
      (changeRange.trans (Equiv.ofInjective q.p q.hp).symm)
    let iso : p.Z ≅ q.Z := FintypeCat.equivEquivIso e
    have h : iso.hom ≫ q.p = p.p := by
      apply FintypeCat.hom_ext
      intro x
      exact congrArg Subtype.val ((Equiv.ofInjective q.p q.hp).apply_symm_apply
        (changeRange (Equiv.ofInjective p.p p.hp x)))
    have : Mono q.p := ConcreteCategory.mono_of_injective _ q.hp
    exact ⟨iso, (cancel_mono q.p).mp (by rw [Category.assoc, h, p.fac, q.fac]), h⟩

@[simp] lemma finiteSets_deg (X : FintypeCat) : finiteSets.deg X = Nat.card X := (rfl)

@[simp] lemma finiteInjections_deg (X : FinInj) : finiteInjections.deg X = X.len := (rfl)

@[simp] lemma groupoid_deg [IsGroupoid C] (X : C) : (groupoid C).deg X = 0 := (rfl)

section Orbits

universe u v

variable {G : Type v} [Group G] {X Y : TransitiveAction.{v, u} G}

/-- Every equivariant map of nonempty transitive actions is surjective. -/
lemma orbit_surjective (f : X ⟶ Y) : Function.Surjective f.hom.hom := by
  obtain ⟨x⟩ := ((isTransitiveAction_iff _).mp X.property).2
  have := ((isTransitiveAction_iff _).mp Y.property).1
  intro y
  obtain ⟨g, rfl⟩ := MulAction.surjective_smul (α := ToType Y.obj) G (f.hom.hom x) y
  exact ⟨g • x, ConcreteCategory.congr_hom (f.hom.comm g) x⟩

variable [Finite G]

private lemma finite_orbit (X : TransitiveAction.{v, u} G) : Finite (ToType X.obj) := by
  obtain ⟨h, ⟨x⟩⟩ := (isTransitiveAction_iff _).mp X.property
  exact Finite.of_surjective _ (MulAction.surjective_smul G x)

private lemma orbit_card_lt (f : X ⟶ Y) (hn : ¬ IsIso f) :
    Nat.card (ToType Y.obj) < Nat.card (ToType X.obj) := by
  have := finite_orbit X
  have h := orbit_surjective f
  apply lt_of_le_not_ge (Nat.card_le_card_of_surjective _ h)
  intro hle
  have : IsIso f.hom.hom :=
    (isIso_iff_bijective _).mpr (h.bijective_of_nat_card_le hle)
  have : IsIso ((TransitiveAction.forget G).map f) := Action.isIso_of_hom_isIso f.hom
  exact hn (isIso_of_reflects_iso f (TransitiveAction.forget G))

omit [Finite G] in
private lemma orbit_card_eq (e : X ≅ Y) :
    Nat.card (ToType X.obj) = Nat.card (ToType Y.obj) :=
  Nat.card_eq_of_bijective _ (ConcreteCategory.bijective_of_isIso
    ((TransitiveAction.forget G).mapIso e).hom)

/-- For a transitive action the stabilizer order is independent of the chosen point. -/
lemma stabilizer_card (x : ToType X.obj) :
    Nat.card (MulAction.stabilizer G x) = Nat.card G / Nat.card (ToType X.obj) := by
  have := ((isTransitiveAction_iff _).mp X.property).1
  have := ((isTransitiveAction_iff _).mp X.property).2
  have := finite_orbit X
  have h := (MulAction.stabilizer G x).index_mul_card
  rw [MulAction.index_stabilizer_of_transitive] at h
  exact ((congrArg (· / Nat.card (ToType X.obj)) h).symm.trans
    (Nat.mul_div_cancel_left _ Nat.card_pos)).symm

omit [Finite G] in
private lemma orbit_card_dvd (X : TransitiveAction.{v, u} G) :
    Nat.card (ToType X.obj) ∣ Nat.card G := by
  obtain ⟨h, ⟨x⟩⟩ := (isTransitiveAction_iff _).mp X.property
  rw [← MulAction.index_stabilizer_of_transitive G x]
  exact (MulAction.stabilizer G x).index_dvd_card

variable (G)

/-- Grading an orbit by its cardinality, the index of a stabilizer, makes all maps decreasing. -/
noncomputable def orbitIndex :
    ReedyData (⊤ : MorphismProperty (TransitiveAction.{v, u} G)) (isomorphisms _) ℕ :=
  inverse (fun X ↦ Nat.card (ToType X.obj)) (fun _ _ ↦ orbit_card_eq)
    (fun _ _ ↦ orbit_card_lt)

/-- Grading an orbit by the order of a stabilizer makes all maps increasing. -/
noncomputable def orbitOrder :
    ReedyData (isomorphisms (TransitiveAction.{v, u} G)) ⊤ ℕ :=
  direct (fun X ↦ Nat.card G / Nat.card (ToType X.obj))
    (fun _ _ e ↦ congrArg (Nat.card G / ·) (orbit_card_eq e)) fun X Y f hn ↦
    (Nat.div_lt_div_left Nat.card_pos.ne' (orbit_card_dvd X) (orbit_card_dvd Y)).mpr
      (orbit_card_lt f hn)

@[simp] lemma orbitIndex_deg (X : TransitiveAction.{v, u} G) :
    (orbitIndex G).deg X = Nat.card (ToType X.obj) := (rfl)

@[simp] lemma orbitOrder_deg (X : TransitiveAction.{v, u} G) :
    (orbitOrder G).deg X = Nat.card G / Nat.card (ToType X.obj) := (rfl)

end Orbits

end TauCeti.ReedyData
