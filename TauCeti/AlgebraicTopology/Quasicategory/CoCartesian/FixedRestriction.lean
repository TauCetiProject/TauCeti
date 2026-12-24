/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Functors
public import TauCeti.AlgebraicTopology.SimplicialSet.InternalHom.FixedRestriction

/-!
# Fixed-restriction functors preserving coCartesian edges

Pulling back `SSet.coCartesianFunctors p q` to `SSet.ihomOver.fixedRestriction i a` gives
its full subquasicategory of functors preserving coCartesian edges. Higher simplices retain
all relative natural transformations between the preserving extensions. Evaluation on a
fibre of the base is the existing `SSet.ihomOver.evalFiber` after the inclusions.

Restriction along the identity leaves a terminal preserving subcategory when the prescribed
functor preserves coCartesian edges.

The vertices are the coCartesian functors `SSet.CoCartesianFunctor p q` whose restriction along
`i` is `a` (`SSet.ihomOver.fixedRestriction.coCartesianFunctors.obj₀EquivCoCartesianFunctor`).
The identities and composites of `SSet.ihomOver.fixedRestriction` preserve coCartesian edges, so
these subcomplexes have identities and an associative and unital composition
(`SSet.ihomOver.fixedRestriction.coCartesianFunctors.id`,
`SSet.ihomOver.fixedRestriction.coCartesianFunctors.comp`), which forget to the identities and
composites of `SSet.coCartesianFunctors`.
On vertices these are
`SSet.ihomOver.fixedRestriction.coCartesianFunctors.idVertex` and
`SSet.ihomOver.fixedRestriction.coCartesianFunctors.compVertex`, which satisfy the unit and
associativity laws.

## References

* J. Lurie, *Higher Topos Theory*, §3.1.3.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite Simplicial

namespace SSet.ihomOver

variable {A X Y B Z : SSet.{u}} {p : X ⟶ B} {q : Y ⟶ B}
  (i : A ⟶ X) (a : {a : A ⟶ Y // a ≫ q = i ≫ p})

namespace fixedRestriction

/-- The full subcomplex of fixed-restriction relative functors preserving coCartesian edges,
obtained by pulling back the preserving functors along the fibre inclusion. -/
noncomputable def coCartesianFunctors : (fixedRestriction i a : SSet).Subcomplex :=
  (SSet.coCartesianFunctors p q).preimage (fixedRestriction i a).ι

/-- Preserving extensions are the preimage of preserving relative functors along the fibre
inclusion. -/
lemma coCartesianFunctors_eq_preimage :
    coCartesianFunctors i a =
      (SSet.coCartesianFunctors p q).preimage (fixedRestriction i a).ι :=
  (rfl)

/-- The pulled-back preserving functors are a full subcategory of the fixed-restriction fibre. -/
lemma coCartesianFunctors_eq_fullEnhancedSubcategory :
    coCartesianFunctors i a = (fixedRestriction i a : SSet).fullEnhancedSubcategory
      (fun v ↦ ∀ ⦃x y : X _⦋0⦌⦄ (e : Edge x y), e.IsCoCartesian p →
        (e.map (ihomOver.obj₀Equiv v.val).val).IsCoCartesian q) := by
  ext n v
  simp only [coCartesianFunctors, Subcomplex.preimage_obj, Set.mem_preimage,
    SSet.coCartesianFunctors_eq_fullEnhancedSubcategory, mem_fullEnhancedSubcategory_obj_iff]
  -- The fibre inclusion sends each simplex to its underlying relative simplex.
  rfl

/-- Membership at a vertex means preservation by its underlying relative functor. -/
@[simp]
lemma mem_coCartesianFunctors_obj_zero_iff (v : (fixedRestriction i a : SSet) _⦋0⦌) :
    v ∈ (coCartesianFunctors i a).obj (op ⦋0⦌) ↔
      ∀ ⦃x y : X _⦋0⦌⦄ (e : Edge x y), e.IsCoCartesian p →
        (e.map (ihomOver.obj₀Equiv v.val).val).IsCoCartesian q := by
  rw [coCartesianFunctors_eq_fullEnhancedSubcategory,
    mem_fullEnhancedSubcategory_obj_zero_iff]

/-- A simplex preserves coCartesian edges exactly when its parameter vertices do. -/
@[simp low]
lemma mem_coCartesianFunctors_obj_iff {n : ℕ} (v : (fixedRestriction i a : SSet) _⦋n⦌) :
    v ∈ (coCartesianFunctors i a).obj (op ⦋n⦌) ↔
      ∀ j : Fin (n + 1), ∀ ⦃x y : X _⦋0⦌⦄ (e : Edge x y), e.IsCoCartesian p →
        (e.map (ihomOver.obj₀Equiv (((fixedRestriction i a : SSet).map
          (SimplexCategory.const ⦋0⦌ ⦋n⦌ j).op v).val)).val).IsCoCartesian q := by
  rw [coCartesianFunctors_eq_fullEnhancedSubcategory,
    mem_fullEnhancedSubcategory_obj_iff_forall_fin]

/-- A family in the fixed fibre preserves coCartesian edges exactly when it does so at each
parameter vertex. Transformation edges carry no additional preservation requirement. -/
@[simp]
lemma range_le_coCartesianFunctors_iff (φ : Z ⟶ fixedRestriction i a) :
    Subcomplex.range φ ≤ coCartesianFunctors i a ↔
      ∀ z : Z _⦋0⦌, ∀ ⦃x y : X _⦋0⦌⦄ (e : Edge x y), e.IsCoCartesian p →
        (e.map (ihomOver.obj₀Equiv (φ.app _ z).val).val).IsCoCartesian q := by
  rw [coCartesianFunctors_eq_fullEnhancedSubcategory, range_le_fullEnhancedSubcategory_iff]

/-- When the whole source is prescribed, every extension preserves coCartesian edges if
`a` does. -/
lemma coCartesianFunctors_id_eq_top
    (a : {a : X ⟶ Y // a ≫ q = (𝟙 X) ≫ p})
    (ha : ∀ ⦃x y : X _⦋0⦌⦄ (e : Edge x y), e.IsCoCartesian p →
      (e.map a.val).IsCoCartesian q) :
    coCartesianFunctors (𝟙 X) a = ⊤ := by
  rw [coCartesianFunctors_eq_fullEnhancedSubcategory, ← top_le_iff,
    le_fullEnhancedSubcategory_iff]
  intro v _
  have hv : (ihomOver.obj₀Equiv v.val).val = a.val := by
    simpa using (obj₀Equiv (𝟙 X) a v).property
  intro x y e he
  exact (ha e he).of_edge_eq (congrArg (fun f : X ⟶ Y ↦ f.app _ e.edge) hv.symm)

namespace coCartesianFunctors

/-- Forgetting the prescribed restriction gives a coCartesian-preserving relative functor. -/
noncomputable def toCoCartesianFunctors :
    (coCartesianFunctors i a : SSet) ⟶ SSet.coCartesianFunctors p q :=
  (SSet.coCartesianFunctors p q).fromPreimage (fixedRestriction i a).ι

/-- The two ways to forget preservation and the prescribed restriction agree. -/
@[reassoc (attr := simp)]
lemma toCoCartesianFunctors_ι :
    toCoCartesianFunctors i a ≫ (SSet.coCartesianFunctors p q).ι =
      (coCartesianFunctors i a).ι ≫ (fixedRestriction i a).ι :=
  (rfl)

/-- Forgetting preservation is an inner fibration. -/
instance innerFibration_ι : InnerFibration (coCartesianFunctors i a).ι := by
  rw [coCartesianFunctors_eq_fullEnhancedSubcategory]
  infer_instance

/-- Forgetting preservation is fully faithful. -/
instance isFullyFaithful_ι : IsFullyFaithful (coCartesianFunctors i a).ι := by
  rw [coCartesianFunctors_eq_fullEnhancedSubcategory]
  infer_instance

/-- CoCartesian-preserving extensions of a fixed restriction form a quasicategory. -/
instance quasicategory [Mono i] [InnerFibration q] :
    Quasicategory (coCartesianFunctors i a : SSet) :=
  quasicategory_of_innerFibration (coCartesianFunctors i a).ι

/-- Vertices are relative extensions of `a` preserving coCartesian edges. -/
noncomputable def obj₀Equiv :
    (coCartesianFunctors i a : SSet) _⦋0⦌ ≃
      {f : {f : {f : X ⟶ Y // f ≫ q = p} // i ≫ f.val = a.val} //
        ∀ ⦃x y : X _⦋0⦌⦄ (e : Edge x y), e.IsCoCartesian p →
          (e.map f.val.val).IsCoCartesian q} :=
  (fixedRestriction.obj₀Equiv i a).subtypeEquiv (fun v ↦ by
    rw [mem_coCartesianFunctors_obj_zero_iff, fixedRestriction.obj₀Equiv_apply_val])

/-- Forgetting preservation in the vertex description gives the fixed-restriction extension. -/
@[simp]
lemma obj₀Equiv_apply_val (v : (coCartesianFunctors i a : SSet) _⦋0⦌) :
    dsimp% (obj₀Equiv i a v).val = fixedRestriction.obj₀Equiv i a v.val :=
  (rfl)

/-- An extension preserving coCartesian edges gives the corresponding preserving vertex. -/
@[simp]
lemma obj₀Equiv_symm_apply_val
    (f : {f : {f : {f : X ⟶ Y // f ≫ q = p} // i ≫ f.val = a.val} //
      ∀ ⦃x y : X _⦋0⦌⦄ (e : Edge x y), e.IsCoCartesian p →
        (e.map f.val.val).IsCoCartesian q}) :
    dsimp% ((obj₀Equiv i a).symm f).val = (fixedRestriction.obj₀Equiv i a).symm f.val :=
  (rfl)

/-- Preserving extensions along the identity form a terminal simplicial set when `a` preserves
coCartesian edges. This does not require fibrancy. -/
noncomputable def isTerminalId
    (a : {a : X ⟶ Y // a ≫ q = (𝟙 X) ≫ p})
    (ha : ∀ ⦃x y : X _⦋0⦌⦄ (e : Edge x y), e.IsCoCartesian p →
      (e.map a.val).IsCoCartesian q) :
    IsTerminal (coCartesianFunctors (𝟙 X) a : SSet) :=
  (fixedRestriction.isTerminalId a).ofIso
    ((Subcomplex.topIso (fixedRestriction (𝟙 X) a : SSet)).symm ≪≫
      (Subcomplex.eqToIso (coCartesianFunctors_id_eq_top a ha)).symm)

/-- The unique preserving extension forgets to the unique relative extension. -/
@[reassoc (attr := simp)]
lemma isTerminalId_from_ι
    (a : {a : X ⟶ Y // a ≫ q = (𝟙 X) ≫ p})
    (ha : ∀ ⦃x y : X _⦋0⦌⦄ (e : Edge x y), e.IsCoCartesian p →
      (e.map a.val).IsCoCartesian q) (Z : SSet.{u}) :
    (isTerminalId a ha).from Z ≫ (coCartesianFunctors (𝟙 X) a).ι =
      (fixedRestriction.isTerminalId a).from Z :=
  (fixedRestriction.isTerminalId a).hom_ext _ _

/-- A family of extensions of `a` preserves coCartesian edges exactly when its underlying family
of relative functors does. -/
lemma range_le_iff_range_comp_ι_le (φ : Z ⟶ fixedRestriction i a) :
    Subcomplex.range φ ≤ coCartesianFunctors i a ↔
      Subcomplex.range (φ ≫ (fixedRestriction i a).ι) ≤ SSet.coCartesianFunctors p q := by
  rw [coCartesianFunctors_eq_preimage, Subcomplex.range_comp, Subcomplex.image_le_iff]

/-- Vertices are the coCartesian functors from `p` to `q` whose restriction along `i` is `a`. -/
noncomputable def obj₀EquivCoCartesianFunctor :
    (coCartesianFunctors i a : SSet) _⦋0⦌ ≃
      {F : CoCartesianFunctor p q // i ≫ F.hom = a.val} :=
  (obj₀Equiv i a).trans
    { toFun f := ⟨⟨f.val.val.val, f.val.val.property, fun e ↦ f.property e⟩, f.val.property⟩
      invFun F := ⟨⟨⟨F.val.hom, F.val.hom_comp⟩, F.property⟩, fun _ _ ↦ F.val.isCoCartesian_map⟩
      left_inv _ := rfl
      right_inv _ := rfl }

/-- The underlying map of the coCartesian functor of a vertex is its underlying relative map. -/
@[simp]
lemma obj₀EquivCoCartesianFunctor_apply_hom (v : (coCartesianFunctors i a : SSet) _⦋0⦌) :
    dsimp% (obj₀EquivCoCartesianFunctor i a v).val.hom = (ihomOver.obj₀Equiv v.val.val).val := by
  simp [obj₀EquivCoCartesianFunctor]

/-- The coCartesian functor of a vertex is that of the underlying coCartesian-preserving relative
functor. -/
lemma obj₀EquivCoCartesianFunctor_coe (v : (coCartesianFunctors i a : SSet) _⦋0⦌) :
    dsimp% (obj₀EquivCoCartesianFunctor i a v).val =
      SSet.coCartesianFunctors.obj₀EquivCoCartesianFunctor
        ((toCoCartesianFunctors i a).app _ v) :=
  CoCartesianFunctor.ext (by
    rw [obj₀EquivCoCartesianFunctor_apply_hom,
      SSet.coCartesianFunctors.obj₀EquivCoCartesianFunctor_apply_hom]
    -- `toCoCartesianFunctors` only forgets the membership proof of the prescribed restriction.
    rfl)

/-- On vertices, evaluation on the fibres over `b` is the map of fibres induced by the coCartesian
functor of the vertex. -/
lemma ihomObj₀Equiv_toCoCartesianFunctors_evalFiber_app (b : B _⦋0⦌)
    (v : (coCartesianFunctors i a : SSet) _⦋0⦌) :
    ihomObj₀Equiv _ _ ((toCoCartesianFunctors i a ≫ (SSet.coCartesianFunctors p q).ι ≫
        ihomOver.evalFiber p q b).app _ v) =
      (obj₀EquivCoCartesianFunctor i a v).val.fiberMap b := by
  rw [obj₀EquivCoCartesianFunctor_coe, NatTrans.comp_app, NatTrans.comp_app,
    ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, ihomOver.ihomObj₀Equiv_evalFiber_app]
  simp only [CoCartesianFunctor.fiberMap,
    SSet.coCartesianFunctors.obj₀EquivCoCartesianFunctor_apply_hom, Subfunctor.ι_app]
  -- The inclusion of a subcomplex evaluates a simplex to its underlying simplex.
  rfl

/-- A vertex is determined by its coCartesian functor. -/
@[simp]
lemma obj₀EquivCoCartesianFunctor_symm_apply
    (F : {F : CoCartesianFunctor p q // i ≫ F.hom = a.val}) :
    dsimp% ((obj₀EquivCoCartesianFunctor i a).symm F) =
      (obj₀Equiv i a).symm ⟨⟨⟨F.val.hom, F.val.hom_comp⟩, F.property⟩,
        fun _ _ ↦ F.val.isCoCartesian_map⟩ :=
  (rfl)

section Composition

variable {W P : SSet.{u}} {r : Z ⟶ B} {s : W ⟶ B}
  (b : {b : A ⟶ Z // b ≫ r = a.val ≫ q}) (c : {c : A ⟶ W // c ≫ s = b.val ≫ r})

/-- The identity relative functor preserves coCartesian edges, and its restriction along `i` is
`i` itself. -/
noncomputable def id (i : A ⟶ X) : 𝟙_ SSet.{u} ⟶ coCartesianFunctors (p := p) i ⟨i, rfl⟩ :=
  Subcomplex.lift (fixedRestriction.id i) ((range_le_iff_range_comp_ι_le i _ _).2 (by
    rw [fixedRestriction.id_ι, ← SSet.coCartesianFunctors.id_ι]
    exact (Subfunctor.range_comp_le _ _).trans (Subfunctor.range_ι _).le))

/-- Forgetting preservation sends the identity to the identity with prescribed restriction. -/
@[reassoc (attr := simp)]
lemma id_ι (i : A ⟶ X) :
    id (p := p) i ≫ (coCartesianFunctors i ⟨i, rfl⟩).ι = fixedRestriction.id i :=
  Subcomplex.lift_ι _ _

/-- Forgetting the prescribed restriction sends the identity to the identity coCartesian
functor. -/
@[reassoc (attr := simp)]
lemma id_toCoCartesianFunctors (i : A ⟶ X) :
    id (p := p) i ≫ toCoCartesianFunctors i ⟨i, rfl⟩ = SSet.coCartesianFunctors.id p := by
  rw [← cancel_mono (SSet.coCartesianFunctors p p).ι]
  simp

/-- On vertices, the identity is the identity coCartesian functor. -/
@[simp]
lemma obj₀EquivCoCartesianFunctor_id_app (i : A ⟶ X) (z : (𝟙_ SSet.{u}) _⦋0⦌) :
    dsimp% (obj₀EquivCoCartesianFunctor i ⟨i, rfl⟩ ((id (p := p) i).app _ z)).val =
      CoCartesianFunctor.id p := by
  have h := congrArg (fun φ ↦ SSet.coCartesianFunctors.obj₀EquivCoCartesianFunctor
    (φ.app _ z)) (id_toCoCartesianFunctors (p := p) i)
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at h
  rw [obj₀EquivCoCartesianFunctor_coe, h,
    SSet.coCartesianFunctors.obj₀EquivCoCartesianFunctor_id_app]

/-- The composite of the underlying families preserves coCartesian edges, and its restriction
along `i` is `b`. -/
private lemma range_compHom_le :
    Subcomplex.range (fixedRestriction.compHom i a b
        (fst _ _ ≫ (coCartesianFunctors i a).ι) (snd _ _ ≫ (coCartesianFunctors a.val b).ι)) ≤
      coCartesianFunctors i ⟨b.val, b.property.trans a.property⟩ := by
  have h : fixedRestriction.compHom i a b (fst _ _ ≫ (coCartesianFunctors i a).ι)
      (snd _ _ ≫ (coCartesianFunctors a.val b).ι) ≫ (fixedRestriction i _).ι =
      (toCoCartesianFunctors i a ⊗ₘ toCoCartesianFunctors a.val b) ≫
        SSet.coCartesianFunctors.comp p q r ≫ (SSet.coCartesianFunctors p r).ι := by
    simp [← ihomOver.lift_comp]
  rw [range_le_iff_range_comp_ι_le, h]
  exact (Subfunctor.range_comp_le _ _).trans
    ((Subfunctor.range_comp_le _ _).trans (Subfunctor.range_ι _).le)

/-- Composition of coCartesian-preserving functors with prescribed restrictions: if the first
restricts along `i` to `a` and the second along `a` to `b`, the composite restricts along `i`
to `b`. -/
noncomputable def comp :
    (coCartesianFunctors i a : SSet) ⊗ (coCartesianFunctors a.val b : SSet) ⟶
      coCartesianFunctors i ⟨b.val, b.property.trans a.property⟩ :=
  Subcomplex.lift _ (range_compHom_le i a b)

/-- Forgetting preservation, the composite is the composite with prescribed restrictions. -/
@[reassoc (attr := simp)]
lemma comp_ι :
    comp i a b ≫ (coCartesianFunctors i ⟨b.val, b.property.trans a.property⟩).ι =
      ((coCartesianFunctors i a).ι ⊗ₘ (coCartesianFunctors a.val b).ι) ≫
        fixedRestriction.comp i a b := by
  rw [comp, Subcomplex.lift_ι, ← fixedRestriction.lift_comp, ← lift_fst_comp_snd_comp]

/-- Forgetting the prescribed restrictions, the composite is the composite of coCartesian
functors. -/
@[reassoc (attr := simp)]
lemma comp_toCoCartesianFunctors :
    comp i a b ≫ toCoCartesianFunctors i ⟨b.val, b.property.trans a.property⟩ =
      (toCoCartesianFunctors i a ⊗ₘ toCoCartesianFunctors a.val b) ≫
        SSet.coCartesianFunctors.comp p q r := by
  rw [← cancel_mono (SSet.coCartesianFunctors p r).ι]
  simp only [Category.assoc, toCoCartesianFunctors_ι, comp_ι_assoc, fixedRestriction.comp_ι,
    SSet.coCartesianFunctors.comp_ι, tensorHom_comp_tensorHom_assoc]

/-- On vertices, composition is the composite of coCartesian functors. -/
@[simp]
lemma obj₀EquivCoCartesianFunctor_comp_app (f : (coCartesianFunctors i a : SSet) _⦋0⦌)
    (g : (coCartesianFunctors a.val b : SSet) _⦋0⦌) :
    dsimp% (obj₀EquivCoCartesianFunctor i _ ((comp i a b).app _ (f, g))).val =
      (obj₀EquivCoCartesianFunctor i a f).val.comp (obj₀EquivCoCartesianFunctor a.val b g).val := by
  have h := congrArg (fun φ ↦ SSet.coCartesianFunctors.obj₀EquivCoCartesianFunctor
    (φ.app _ (f, g))) (comp_toCoCartesianFunctors i a b)
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at h
  -- The tensor product of two maps acts on a pair of vertices componentwise.
  have e : (toCoCartesianFunctors i a ⊗ₘ toCoCartesianFunctors a.val b).app _ (f, g) =
      ((toCoCartesianFunctors i a).app _ f, (toCoCartesianFunctors a.val b).app _ g) :=
    tensorHom_app_apply _ _ _
  rw [obj₀EquivCoCartesianFunctor_coe, obj₀EquivCoCartesianFunctor_coe,
    obj₀EquivCoCartesianFunctor_coe, h, e,
    SSet.coCartesianFunctors.obj₀EquivCoCartesianFunctor_comp_app]

/-- Left unit law for coCartesian-preserving functors with prescribed restrictions. -/
@[reassoc (attr := simp)]
lemma id_comp :
    (λ_ (coCartesianFunctors i a : SSet)).inv ≫ id i ▷ _ ≫ comp i ⟨i, rfl⟩ a = 𝟙 _ :=
  TauCeti.leftUnitor_inv_whiskerRight_comp_eq_id_of_mono _ _ (id_ι i) (comp_ι i ⟨i, rfl⟩ a)
    (fixedRestriction.id_comp i a)

/-- Right unit law for coCartesian-preserving functors with prescribed restrictions. -/
@[reassoc (attr := simp)]
lemma comp_id :
    (ρ_ (coCartesianFunctors i a : SSet)).inv ≫ _ ◁ id a.val ≫ comp i a ⟨a.val, rfl⟩ = 𝟙 _ :=
  TauCeti.rightUnitor_inv_whiskerLeft_comp_eq_id_of_mono _ _ (id_ι a.val) (comp_ι i a ⟨a.val, rfl⟩)
    (fixedRestriction.comp_id i a)

/-- Associativity of composition of coCartesian-preserving functors with prescribed
restrictions. -/
@[reassoc]
lemma assoc :
    (α_ (coCartesianFunctors i a : SSet) (coCartesianFunctors a.val b : SSet)
      (coCartesianFunctors b.val c : SSet)).inv ≫ comp i a b ▷ _ ≫
        comp i ⟨b.val, b.property.trans a.property⟩ c =
      _ ◁ comp a.val b c ≫ comp i a ⟨c.val, c.property.trans b.property⟩ :=
  TauCeti.associator_inv_whiskerRight_comp_eq_whiskerLeft_comp_of_mono _ _ _ _ _ _
    (comp_ι i a b) (comp_ι a.val b c) (comp_ι i ⟨b.val, b.property.trans a.property⟩ c)
    (comp_ι i a ⟨c.val, c.property.trans b.property⟩) (fixedRestriction.assoc i a b c)

end Composition

/-! ### Identities and composites on vertices -/

section Vertices

variable {W : SSet.{u}} {r : Z ⟶ B} {s : W ⟶ B} {i : A ⟶ X} {j : A ⟶ Y} {k : A ⟶ Z} {l : A ⟶ W}

/-- Two coCartesian functors with prescribed restriction are equal when their underlying maps of
total spaces are. -/
lemma vertex_ext {h : j ≫ q = i ≫ p} {F F' : (coCartesianFunctors i ⟨j, h⟩ : SSet) _⦋0⦌}
    (hF : (obj₀EquivCoCartesianFunctor i ⟨j, h⟩ F).val.hom =
      (obj₀EquivCoCartesianFunctor i ⟨j, h⟩ F').val.hom) : F = F' :=
  (obj₀EquivCoCartesianFunctor i ⟨j, h⟩).injective (Subtype.ext (CoCartesianFunctor.ext hF))

variable (p i) in
/-- The identity of `p`, as a vertex of the coCartesian functors from `p` to `p` restricting along
`i` to `i`. -/
noncomputable def idVertex : (coCartesianFunctors (p := p) (q := p) i ⟨i, rfl⟩ : SSet) _⦋0⦌ :=
  unitHomEquiv _ (id i)

variable (p i) in
/-- The identity vertex is the value of the simplicial identity at the point. -/
lemma idVertex_def : idVertex p i = unitHomEquiv _ (id i) :=
  (rfl)

/-- The coCartesian functor of the identity vertex is the identity. -/
@[simp]
lemma obj₀EquivCoCartesianFunctor_idVertex :
    dsimp% (obj₀EquivCoCartesianFunctor i ⟨i, rfl⟩ (idVertex p i)).val = CoCartesianFunctor.id p :=
  obj₀EquivCoCartesianFunctor_id_app i _

/-- The composite of a vertex `F` of the coCartesian functors from `p` to `q` and a vertex `G` of
those from `q` to `r`, as a vertex of the coCartesian functors from `p` to `r`. -/
noncomputable def compVertex {hj : j ≫ q = i ≫ p} {hk : k ≫ r = j ≫ q}
    (F : (coCartesianFunctors i ⟨j, hj⟩ : SSet) _⦋0⦌)
    (G : (coCartesianFunctors j ⟨k, hk⟩ : SSet) _⦋0⦌) :
    (coCartesianFunctors i ⟨k, hk.trans hj⟩ : SSet) _⦋0⦌ :=
  (comp i ⟨j, hj⟩ ⟨k, hk⟩).app _ (F, G)

/-- The composite of two vertices is the value of the simplicial composition at their pair. -/
lemma compVertex_def {hj : j ≫ q = i ≫ p} {hk : k ≫ r = j ≫ q}
    (F : (coCartesianFunctors i ⟨j, hj⟩ : SSet) _⦋0⦌)
    (G : (coCartesianFunctors j ⟨k, hk⟩ : SSet) _⦋0⦌) :
    compVertex F G = (comp i ⟨j, hj⟩ ⟨k, hk⟩).app _ (F, G) :=
  (rfl)

/-- The coCartesian functor of a composite of vertices is the composite of their coCartesian
functors. -/
@[simp]
lemma obj₀EquivCoCartesianFunctor_compVertex {hj : j ≫ q = i ≫ p} {hk : k ≫ r = j ≫ q}
    (F : (coCartesianFunctors i ⟨j, hj⟩ : SSet) _⦋0⦌)
    (G : (coCartesianFunctors j ⟨k, hk⟩ : SSet) _⦋0⦌) :
    dsimp% (obj₀EquivCoCartesianFunctor i ⟨k, hk.trans hj⟩ (compVertex F G)).val =
      (obj₀EquivCoCartesianFunctor i ⟨j, hj⟩ F).val.comp
        (obj₀EquivCoCartesianFunctor j ⟨k, hk⟩ G).val :=
  obj₀EquivCoCartesianFunctor_comp_app i ⟨j, hj⟩ ⟨k, hk⟩ F G

/-- The identity vertex is a left unit for the composition of vertices. -/
@[simp]
lemma idVertex_compVertex {h : j ≫ q = i ≫ p}
    (F : (coCartesianFunctors i ⟨j, h⟩ : SSet) _⦋0⦌) : compVertex (idVertex p i) F = F :=
  vertex_ext (by simp)

/-- The identity vertex is a right unit for the composition of vertices. -/
@[simp]
lemma compVertex_idVertex {h : j ≫ q = i ≫ p}
    (F : (coCartesianFunctors i ⟨j, h⟩ : SSet) _⦋0⦌) : compVertex F (idVertex q j) = F :=
  vertex_ext (by simp)

/-- The composition of vertices is associative. -/
lemma compVertex_assoc {hj : j ≫ q = i ≫ p} {hk : k ≫ r = j ≫ q} {hl : l ≫ s = k ≫ r}
    (F : (coCartesianFunctors i ⟨j, hj⟩ : SSet) _⦋0⦌)
    (G : (coCartesianFunctors j ⟨k, hk⟩ : SSet) _⦋0⦌)
    (H : (coCartesianFunctors k ⟨l, hl⟩ : SSet) _⦋0⦌) :
    compVertex (compVertex F G) H = compVertex F (compVertex G H) :=
  vertex_ext (by simp)

end Vertices

end coCartesianFunctors

end fixedRestriction

end SSet.ihomOver
