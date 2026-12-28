/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.RightFibration.HomotopyPresheaf
import TauCeti.AlgebraicTopology.Quasicategory.RightFibration.Fiberwise
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Slice.Fiber
public import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.TrivialFibration
public import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory.Homotopy
import TauCeti.AlgebraicTopology.SimplicialSet.Join.Cylinder

/-!
# Transport of cone spaces along natural transformations

The fibre of the projection from the slice over a diagram consists of cones with a fixed
apex. A natural transformation of diagrams induces a morphism between these Kan complexes
in the homotopy category of spaces. It is obtained by restricting cones on the cylinder of
the diagram: restriction to its initial end is a trivial fibration.

A functor also acts on cones. Following this action by transport of the apex along an edge
gives `SSet.slice.coneComparison`, which commutes with restriction of the diagram
(`SSet.slice.coneComparison_comp_restrictionClass`). A functor preserves a limit cone when these
comparisons are invertible for the cone and for its base diagram
(`SSet.slice.isLimit_map_of_isIso_coneComparison`).
-/

public section

universe u

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  MorphismProperty Opposite TauCeti SimplicialHomotopyCategory

namespace SSet.slice

open Homotopy Edge

variable {K L M C : SSet.{u}} {p : K ⟶ C} {q : L ⟶ C} {r : M ⟶ C}
  [C.Quasicategory]

/-- Restriction along a map of diagram shapes as a morphism of cone spaces in the homotopy
category of Kan complexes, with the apex fixed. -/
noncomputable def restrictionClass (i : L ⟶ K) (h : i ≫ p = q) (x : C _⦋0⦌) :
    of (RightFibration.fiberSpace (π p) x) ⟶ of (RightFibration.fiberSpace (π q) x) :=
  SpacesΔ.homotopyClass (fiber.map (map i (𝟙 C) (by rw [Category.comp_id, h]))
    (by rw [map_π, Category.comp_id]) x)

/-- Restriction on cone spaces is the homotopy class of the induced fibre map. -/
lemma restrictionClass_def (i : L ⟶ K) (h : i ≫ p = q) (x : C _⦋0⦌) :
    restrictionClass i h x =
      SpacesΔ.homotopyClass (A := RightFibration.fiberSpace (π p) x)
        (B := RightFibration.fiberSpace (π q) x)
        (fiber.map (map i (𝟙 C) (by rw [Category.comp_id, h]))
          (by rw [map_π, Category.comp_id]) x) := by rfl

@[simp]
lemma restrictionClass_id (h : 𝟙 K ≫ p = p) (x : C _⦋0⦌) :
    restrictionClass (𝟙 K) h x = 𝟙 (of (RightFibration.fiberSpace (π p) x)) := by
  unfold restrictionClass
  simp only [map_id, fiber.map_id]
  exact SpacesΔ.homotopyClass_id (RightFibration.fiberSpace (π p) x)

@[reassoc]
lemma restrictionClass_comp (i : L ⟶ K) (h : i ≫ p = q)
    (j : M ⟶ L) (h' : j ≫ q = r) (x : C _⦋0⦌) :
    restrictionClass i h x ≫ restrictionClass j h' x =
      restrictionClass (j ≫ i) (by rw [Category.assoc, h, h']) x := by
  unfold restrictionClass
  rw [← SpacesΔ.homotopyClass_comp, ← fiber.map_comp]
  apply congrArg (SpacesΔ.homotopyClass (A := RightFibration.fiberSpace (π p) x)
    (B := RightFibration.fiberSpace (π r) x))
  rw [← cancel_mono (fiber (π r) x).ι, fiber.map_ι, fiber.map_ι, map_comp]
  simp only [Category.id_comp]

/-- Restriction of cones along equal maps of diagram shapes gives equal morphisms. -/
lemma restrictionClass_congr {i j : L ⟶ K} (hi : i ≫ p = q) (hj : j ≫ p = q)
    (e : i = j) (x : C _⦋0⦌) : restrictionClass i hi x = restrictionClass j hj x := by
  subst j
  rfl

/-- Restricting the diagram along a left anodyne map induces an isomorphism of cone spaces
in the homotopy category of spaces. -/
lemma isIso_restrictionClass_of_leftAnodyneExtensions (i : L ⟶ K)
    (hi : leftAnodyneExtensions i) (h : i ≫ p = q) (x : C _⦋0⦌) :
    IsIso (restrictionClass i h x) := by
  have hm := (map_mem_iff (monomorphisms SSet.{u}).rlp i (by rw [Category.comp_id, h])).2
    (rlp_map_of_leftAnodyneExtensions p hi)
  rw [restrictionClass, SpacesΔ.isIso_homotopyClass_iff]
  exact isWeakHomotopyEquivalence_of_rlp_monomorphisms
    (MorphismProperty.of_isPullback (fiber.isPullback_map _ _ _) hm)

/-- Restriction of cones along a monomorphism is a trivial fibration exactly when the
induced morphisms of cone spaces at every apex are invertible. -/
lemma rlp_map_iff_forall_isIso_restrictionClass (i : L ⟶ K) [Mono i] (h : i ≫ p = q) :
    (monomorphisms SSet.{u}).rlp (map (p := p) (q := q) i (𝟙 C) (by rw [Category.comp_id, h])) ↔
      ∀ x : C _⦋0⦌, IsIso (restrictionClass i h x) := by
  subst q
  rw [RightFibration.rlp_monomorphisms_iff_forall_isWeakHomotopyEquivalence_fiber_map
    _ (π (i ≫ p)) (q := π p) (by rw [map_π, Category.comp_id]) (fun _ ↦ inferInstance)]
  exact forall_congr' fun x ↦ (SpacesΔ.isIso_homotopyClass_iff
    (A := RightFibration.fiberSpace (π p) x) (B := RightFibration.fiberSpace (π (i ≫ p)) x) _).symm

/-- A cone is limiting exactly when restriction along its base diagram is invertible
in the homotopy category of spaces on every fibre of the cone-point projection. -/
lemma isLimit_iff_forall_isIso_restrictionClass (c : (slice p) _⦋0⦌) :
    IsLimit p c ↔ ∀ x : C _⦋0⦌,
      IsIso (restrictionClass (join.inr Δ[0] K) (objEquiv c).property x) :=
  (isLimit_iff_rlp_map_inr c).trans
    (rlp_map_iff_forall_isIso_restrictionClass _ (objEquiv c).property)

section transport

variable {q : K ⟶ C} (H : Homotopy p q) (x : C _⦋0⦌)

/-- The morphism of cone spaces obtained by composing cones with a natural transformation
of diagrams. Both ends of the diagram cylinder are restricted, and restriction to the
initial end is inverted in the homotopy category of spaces. -/
noncomputable def _root_.SSet.Homotopy.diagramTransportClass :
    of (RightFibration.fiberSpace (π p) x) ⟶ of (RightFibration.fiberSpace (π q) x) :=
  have := isIso_restrictionClass_of_leftAnodyneExtensions ι₀ (leftAnodyneExtensions_ι₀ K) H.h₀ x
  inv (restrictionClass ι₀ H.h₀ x) ≫ restrictionClass ι₁ H.h₁ x

/-- Restriction to the final end of a diagram cylinder factors through restriction to the
initial end followed by transport. -/
@[reassoc]
lemma _root_.SSet.Homotopy.restrictionClass_ι₀_comp_diagramTransportClass :
    restrictionClass ι₀ H.h₀ x ≫ diagramTransportClass H x = restrictionClass ι₁ H.h₁ x := by
  have := isIso_restrictionClass_of_leftAnodyneExtensions ι₀ (leftAnodyneExtensions_ι₀ K) H.h₀ x
  simp [diagramTransportClass]

/-- Transport can be calculated by restriction from any diagram containing the given
cylinder. -/
lemma _root_.SSet.Homotopy.restrictionClass_comp_diagramTransportClass {s : L ⟶ C}
    (j : K ⊗ Δ[1] ⟶ L) (hj : j ≫ s = H.h) :
    restrictionClass (p := s) (q := p) (ι₀ ≫ j) (by simp [hj]) x ≫ diagramTransportClass H x =
      restrictionClass (p := s) (q := q) (ι₁ ≫ j) (by simp [hj]) x := by
  rw [← restrictionClass_comp j hj ι₀ H.h₀, Category.assoc,
    restrictionClass_ι₀_comp_diagramTransportClass, restrictionClass_comp]

end transport

/-- Transport along a constant natural transformation is the identity. -/
lemma _root_.SSet.Homotopy.diagramTransportClass_eq_id {p : K ⟶ C} (H : Homotopy p p)
    (hH : H.h = fst K Δ[1] ≫ p) (x : C _⦋0⦌) : diagramTransportClass H x = 𝟙 _ := by
  have h := restrictionClass_comp_diagramTransportClass H x (fst K Δ[1]) hH.symm
  have e₀ := restrictionClass_congr (p := p) (q := p) (by simp) (Category.id_comp p) (ι₀_fst K) x
  have e₁ := restrictionClass_congr (p := p) (q := p) (by simp) (Category.id_comp p) (ι₁_fst K) x
  rw [e₀, e₁, restrictionClass_id, Category.id_comp] at h
  exact h

/-- Transport along the homotopy given by a degenerate edge of the internal hom is the identity. -/
@[simp]
lemma _root_.SSet.Homotopy.diagramTransportClass_ihomEdgeEquiv_id (p : K ⟶ C) (x : C _⦋0⦌) :
    diagramTransportClass (ihomEdgeEquiv p p (Edge.id _)) x = 𝟙 _ :=
  diagramTransportClass_eq_id _ (ihomEdgeEquiv_id_h p) x

/-- A two-simplex of diagrams compares transport along its long side with transport
along its two successive sides. -/
lemma _root_.SSet.Homotopy.diagramTransportClass_comp {q r : K ⟶ C} (H₀₁ : Homotopy p q)
    (H₁₂ : Homotopy q r) (H₀₂ : Homotopy p r) (T : K ⊗ Δ[2] ⟶ C)
    (h₀₁ : K ◁ stdSimplex.δ 2 ≫ T = H₀₁.h)
    (h₁₂ : K ◁ stdSimplex.δ 0 ≫ T = H₁₂.h)
    (h₀₂ : K ◁ stdSimplex.δ 1 ≫ T = H₀₂.h) (x : C _⦋0⦌) :
    diagramTransportClass H₀₁ x ≫ diagramTransportClass H₁₂ x =
      diagramTransportClass H₀₂ x := by
  have a := restrictionClass_comp_diagramTransportClass H₀₁ x _ h₀₁
  have b := restrictionClass_comp_diagramTransportClass H₁₂ x _ h₁₂
  have c := restrictionClass_comp_diagramTransportClass H₀₂ x _ h₀₂
  -- The ends of the faces of `Δ[2]`, by the cosimplicial identities.
  have hleft : (ι₀ : K ⟶ K ⊗ Δ[1]) ≫ K ◁ stdSimplex.δ 2 = ι₀ ≫ K ◁ stdSimplex.δ 1 := by
    simp only [← fstStdSimplexZeroIso_inv_whiskerLeft_stdSimplex_δ_one, Category.assoc]
    exact congrArg (_ ≫ ·) (whiskerLeft_stdSimplex_δ_comp_δ K (i := 1) (j := 1) le_rfl)
  have hmiddle : (ι₁ : K ⟶ K ⊗ Δ[1]) ≫ K ◁ stdSimplex.δ 2 = ι₀ ≫ K ◁ stdSimplex.δ 0 := by
    simp only [← fstStdSimplexZeroIso_inv_whiskerLeft_stdSimplex_δ_one,
      ← fstStdSimplexZeroIso_inv_whiskerLeft_stdSimplex_δ_zero, Category.assoc]
    exact congrArg (_ ≫ ·) (whiskerLeft_stdSimplex_δ_comp_δ K (i := 0) (j := 1) (by decide))
  have hright : (ι₁ : K ⟶ K ⊗ Δ[1]) ≫ K ◁ stdSimplex.δ 0 = ι₁ ≫ K ◁ stdSimplex.δ 1 := by
    simp only [← fstStdSimplexZeroIso_inv_whiskerLeft_stdSimplex_δ_zero, Category.assoc]
    exact congrArg (_ ≫ ·) (whiskerLeft_stdSimplex_δ_comp_δ K (i := 0) (j := 0) le_rfl).symm
  have hstart : leftAnodyneExtensions ((ι₀ : K ⟶ K ⊗ Δ[1]) ≫ K ◁ stdSimplex.δ 2) := by
    rw [hleft]
    exact leftAnodyneExtensions.comp_mem _ _ (leftAnodyneExtensions_ι₀ K)
      (leftAnodyneExtensions.δ_two_one.whiskerLeft K)
  have := isIso_restrictionClass_of_leftAnodyneExtensions (p := T) (q := p) _ hstart
    (by simp [h₀₁]) x
  apply (cancel_epi (restrictionClass (p := T) (q := p) (ι₀ ≫ K ◁ stdSimplex.δ 2)
    (by simp [h₀₁]) x)).1
  rw [← Category.assoc, a,
    restrictionClass_congr (p := T) (q := q) (by simp [h₀₁]) (by simp [h₁₂]) hmiddle,
    b, restrictionClass_congr (p := T) (q := r) (by simp [h₁₂]) (by simp [h₀₂]) hright,
    restrictionClass_congr (p := T) (q := p) (by simp [h₀₁]) (by simp [h₀₂]) hleft, c]

/-- Composing natural transformations composes their actions on cone spaces, provided
composition is taken in the homotopy category of the functor quasicategory. -/
lemma _root_.SSet.Homotopy.diagramTransportClass_comp_of_homMk_comp_eq {q r : K ⟶ C}
    (H : Homotopy p q) (J : Homotopy q r) (N : Homotopy p r)
    (h : HomotopyCategory.homMk ((ihomEdgeEquiv p q).symm H) ≫
      HomotopyCategory.homMk ((ihomEdgeEquiv q r).symm J) =
        HomotopyCategory.homMk ((ihomEdgeEquiv p r).symm N)) (x : C _⦋0⦌) :
    diagramTransportClass H x ≫ diagramTransportClass J x = diagramTransportClass N x := by
  obtain ⟨T, h₂, h₀, h₁⟩ := (Homotopy.homMk_comp_eq_iff H J N).1 h
  exact diagramTransportClass_comp H J N T h₂ h₀ h₁ x

/-- If two natural transformations compose to the identity in the homotopy category,
transport along their restrictions to any diagram also composes to the identity. The
restrictions are specified by their underlying maps on the cylinder. -/
lemma _root_.SSet.Homotopy.diagramTransportClass_comp_eq_id_of_h_eq {B : SSet.{u}} {f g : B ⟶ C}
    (H : Homotopy f g) (J : Homotopy g f)
    (h : HomotopyCategory.homMk ((ihomEdgeEquiv f g).symm H) ≫
      HomotopyCategory.homMk ((ihomEdgeEquiv g f).symm J) = 𝟙 _) (i : K ⟶ B) {q : K ⟶ C}
    (H' : Homotopy p q) (J' : Homotopy q p) (hH : H'.h = i ▷ Δ[1] ≫ H.h)
    (hJ : J'.h = i ▷ Δ[1] ≫ J.h) (x : C _⦋0⦌) :
    diagramTransportClass H' x ≫ diagramTransportClass J' x = 𝟙 _ := by
  -- The constant homotopy at `p`, whose cylinder map is `fst K Δ[1] ≫ p` by definition.
  let N : Homotopy p p := RelativeMorphism.Homotopy.refl (RelativeMorphism.botEquiv.symm p)
  have hN : N.h = fst K Δ[1] ≫ p := RelativeMorphism.Homotopy.refl_h _
  have hp : i ≫ f = p := by rw [← H'.h₀, hH, ι₀_comp_assoc, H.h₀]
  obtain ⟨T, h₂, h₀, h₁⟩ := (Homotopy.homMk_comp_eq_id_iff H J).1 h
  rw [← diagramTransportClass_eq_id N hN x]
  refine diagramTransportClass_comp H' J' N (i ▷ Δ[2] ≫ T) ?_ ?_ ?_ x
  · rw [whisker_exchange_assoc, h₂, hH]
  · rw [whisker_exchange_assoc, h₀, hJ]
  · rw [whisker_exchange_assoc, h₁, whiskerRight_fst_assoc, hN, hp]

/-- The action of a natural transformation on cone spaces only depends on its class
in the homotopy category of the functor quasicategory. -/
lemma _root_.SSet.Homotopy.diagramTransportClass_eq_of_homMk_eq {q : K ⟶ C} (H J : Homotopy p q)
    (h : HomotopyCategory.homMk ((ihomEdgeEquiv p q).symm H) =
      HomotopyCategory.homMk ((ihomEdgeEquiv p q).symm J)) (x : C _⦋0⦌) :
    diagramTransportClass H x = diagramTransportClass J x := by
  let N := ihomEdgeEquiv q q (Edge.id _)
  have hs := diagramTransportClass_comp_of_homMk_comp_eq H N J (by
    dsimp only [N]
    rw [Equiv.symm_apply_apply, HomotopyCategory.homMk_id, Category.comp_id, h]) x
  rw [diagramTransportClass_ihomEdgeEquiv_id, Category.comp_id] at hs
  exact hs

/-- Transport of cones commutes with restriction of the diagram shape. -/
lemma _root_.SSet.Homotopy.restrictionClass_comp_diagramTransportClass_precomp {q : K ⟶ C}
    (H : Homotopy p q) (i : L ⟶ K) (x : C _⦋0⦌) :
    restrictionClass i rfl x ≫ diagramTransportClass (H.precomp i) x =
      diagramTransportClass H x ≫ restrictionClass i rfl x := by
  have h := restrictionClass_comp_diagramTransportClass (H.precomp i) x
    (i ▷ Δ[1]) (Homotopy.precomp_h H i).symm
  have := isIso_restrictionClass_of_leftAnodyneExtensions ι₀ (leftAnodyneExtensions_ι₀ K) H.h₀ x
  apply (cancel_epi (restrictionClass ι₀ H.h₀ x)).1
  rw [← Category.assoc, restrictionClass_comp,
    restrictionClass_congr (by simp) (by rw [ι₀_comp, Category.assoc, H.h₀]) (ι₀_comp i).symm,
    h, restrictionClass_ι₀_comp_diagramTransportClass_assoc, restrictionClass_comp]
  exact restrictionClass_congr _ _ (ι₁_comp i) x

section pushforward

variable {D E : SSet.{u}} [D.Quasicategory] [E.Quasicategory]

/-- The map on cone spaces induced by a functor, viewed in the homotopy category of spaces. -/
noncomputable def pushforwardClass (g : C ⟶ D) {q : K ⟶ D} (h : p ≫ g = q) (x : C _⦋0⦌) :
    of (RightFibration.fiberSpace (π p) x) ⟶ of (RightFibration.fiberSpace (π q) (g.app _ x)) :=
  SpacesΔ.homotopyClass (pushforward g h x)

/-- Pushforward on cone spaces is the homotopy class of the induced fibre map. -/
lemma pushforwardClass_def (g : C ⟶ D) {q : K ⟶ D} (h : p ≫ g = q) (x : C _⦋0⦌) :
    pushforwardClass g h x =
      SpacesΔ.homotopyClass (A := RightFibration.fiberSpace (π p) x)
        (B := RightFibration.fiberSpace (π q) (g.app _ x)) (pushforward g h x) := by rfl

@[simp]
lemma pushforwardClass_id (h : p ≫ 𝟙 C = p) (x : C _⦋0⦌) :
    pushforwardClass (𝟙 C) h x = 𝟙 (of (RightFibration.fiberSpace (π p) x)) := by
  rw [pushforwardClass, pushforward_id]
  exact SpacesΔ.homotopyClass_id (RightFibration.fiberSpace (π p) x)

@[reassoc]
lemma pushforwardClass_comp (g : C ⟶ D) {q : K ⟶ D} (h : p ≫ g = q)
    (k : D ⟶ E) {r : K ⟶ E} (h' : q ≫ k = r) (x : C _⦋0⦌) :
    pushforwardClass g h x ≫ pushforwardClass k h' (g.app _ x) =
      pushforwardClass (g ≫ k) (by rw [← Category.assoc, h, h']) x := by
  unfold pushforwardClass
  rw [← SpacesΔ.homotopyClass_comp]
  -- The two apexes agree by the definition of the components of a composite.
  exact congrArg (SpacesΔ.homotopyClass (A := RightFibration.fiberSpace (π p) x)
    (B := RightFibration.fiberSpace (π r) (k.app _ (g.app _ x)))) (pushforward_comp g h k h' x)

/-- Applying a functor to cones commutes with restriction of the diagram. -/
@[reassoc]
lemma restrictionClass_comp_pushforwardClass (i : L ⟶ K) {q : L ⟶ C} (h : i ≫ p = q)
    (g : C ⟶ D) {p' : K ⟶ D} (hp : p ≫ g = p') {q' : L ⟶ D} (hq : q ≫ g = q')
    (x : C _⦋0⦌) : restrictionClass i h x ≫ pushforwardClass g hq x =
      pushforwardClass g hp x ≫ restrictionClass i (by rw [← hp, ← Category.assoc, h, hq])
        (g.app _ x) := by
  unfold restrictionClass pushforwardClass
  rw [← SpacesΔ.homotopyClass_comp, ← SpacesΔ.homotopyClass_comp]
  exact congrArg (SpacesΔ.homotopyClass (A := RightFibration.fiberSpace (π p) x)
    (B := RightFibration.fiberSpace (π q') (g.app _ x))) (fiber_map_comp_pushforward i h g hp hq x)

/-- Applying a functor to cones commutes with transport along a natural transformation
of diagrams. -/
@[reassoc]
lemma _root_.SSet.Homotopy.diagramTransportClass_comp_pushforwardClass {q : K ⟶ C}
    (H : Homotopy p q) (g : C ⟶ D) (x : C _⦋0⦌) :
    diagramTransportClass H x ≫ pushforwardClass (p := q) g rfl x =
      pushforwardClass (p := p) g rfl x ≫ diagramTransportClass (H.postcomp g) (g.app _ x) := by
  have := isIso_restrictionClass_of_leftAnodyneExtensions ι₀ (leftAnodyneExtensions_ι₀ K) H.h₀ x
  apply (cancel_epi (restrictionClass ι₀ H.h₀ x)).1
  rw [restrictionClass_ι₀_comp_diagramTransportClass_assoc,
    restrictionClass_comp_pushforwardClass ι₁ H.h₁ g (Homotopy.postcomp_h H g).symm rfl,
    ← Category.assoc,
    restrictionClass_comp_pushforwardClass ι₀ H.h₀ g (Homotopy.postcomp_h H g).symm rfl,
    Category.assoc]
  exact congrArg (pushforwardClass (p := H.h) g (Homotopy.postcomp_h H g).symm x ≫ ·)
    (restrictionClass_ι₀_comp_diagramTransportClass (H.postcomp g) (g.app _ x)).symm

/-- Applying a functor to cones commutes with transport along an edge of their apex. -/
@[reassoc]
lemma _root_.SSet.Edge.transportClass_comp_pushforwardClass {x y : C _⦋0⦌} (e : Edge x y)
    (g : C ⟶ D) {q : K ⟶ D} (h : p ≫ g = q) :
    RightFibration.transportClass (π p) e ≫ pushforwardClass g h x =
      pushforwardClass g h y ≫ RightFibration.transportClass (π q) (e.map g) := by
  obtain ⟨H, hH⟩ := fiber.hasLiftOver_iff.1 (RightFibration.hasLiftOver_transport (π p) e)
  let m := map (𝟙 K) g (by rw [Category.id_comp, h])
  have hl : fiber.HasLiftOver (π q) (e.map g)
      (RightFibration.transport (π p) e ≫ pushforward g h x) (pushforward g h y) := by
    refine fiber.hasLiftOver_iff.2 ⟨Homotopy.mk' (H.h ≫ m) ?_ ?_, ?_⟩
    · simp only [H.h₀_assoc, Category.assoc, pushforward_ι, m]
    · rw [H.h₁_assoc, Category.id_comp, pushforward_ι]
    · rw [Homotopy.mk'_h, Category.assoc, map_π, reassoc_of% hH,
        Edge.map_edge, yonedaEquiv_symm_comp]
  rw [RightFibration.transportClass_eq _ (RightFibration.hasLiftOver_transport (π p) e),
    RightFibration.transportClass_eq _ (RightFibration.hasLiftOver_transport (π q) (e.map g)),
    pushforwardClass, pushforwardClass, ← SpacesΔ.homotopyClass_comp, ← SpacesΔ.homotopyClass_comp]
  exact (SpacesΔ.homotopyClass_eq_iff.2 (RightFibration.homotopy_transport _ hl)).symm

/-! ### Naturality along a homotopy of functors -/

variable {f g : C ⟶ D} (H : Homotopy f g) (x : C _⦋0⦌)

omit [C.Quasicategory] [D.Quasicategory] in
/-- The two parts of the cylinder on a join give a family of cones over the diagram
cylinder and a family of lifts of the component at the apex. -/
private lemma exists_cone_family_of_homotopy :
    ∃ s : (fiber (π p) x : SSet) ⟶ fiber (π (H.precomp p).h) (f.app _ x),
      s ≫ fiber.map (map ι₀ (𝟙 D) (by rw [Category.comp_id, (H.precomp p).h₀]))
          (by rw [map_π, Category.comp_id]) (f.app _ x) = pushforward f rfl x ∧
      fiber.HasLiftOver (π (p ≫ g)) (H.component x)
        (s ≫ fiber.map (map ι₁ (𝟙 D) (by rw [Category.comp_id, (H.precomp p).h₁]))
          (by rw [map_π, Category.comp_id]) (f.app _ x)) (pushforward g rfl x) := by
  have he := (Equiv.symm_apply_eq _).2 (Homotopy.component_edge H x)
  let A : SSet := fiber (π p) x
  let a := (homEquiv (fiber (π p) x).ι).val
  have ha₀ : join.inl A K ≫ a = const x := by
    rw [← comp_π, fiber.ι_comp]
  have ha₁ : join.inr A K ≫ a = p := (homEquiv (fiber (π p) x).ι).property
  let W := a ▷ Δ[1] ≫ H.h
  let t : A ⟶ slice (H.precomp p).h := homEquiv.symm
    ⟨join.rightCylinder A K ≫ W, by
      rw [join.inr_rightCylinder_assoc, Homotopy.precomp_h]
      dsimp only [W]
      rw [← comp_whiskerRight_assoc, ha₁]⟩
  have ht : (homEquiv t).val = join.rightCylinder A K ≫ W := by simp [t]
  have htπ : t ≫ π (H.precomp p).h = const (f.app _ x) := by
    rw [comp_π, ht, join.inl_rightCylinder_assoc]
    dsimp only [W]
    rw [ι₀_comp_assoc, H.h₀, reassoc_of% ha₀, const_comp]
  let s := fiber.lift t _ _ htπ
  refine ⟨s, ?_, ?_⟩
  · rw [← cancel_mono (fiber (π (p ≫ f)) (f.app _ x)).ι, Category.assoc, fiber.map_ι,
      fiber.lift_ι_assoc, pushforward_ι]
    apply hom_ext
    simp only [homEquiv_comp_map_coe, ht, Category.comp_id, A,
      join.map_id_ι₀_rightCylinder_assoc, W, ι₀_comp_assoc, H.h₀, join.map_id, Category.id_comp]
    -- The map on the join is the one encoded by the chosen cone map a.
    rfl
  · let l : A ⊗ Δ[1] ⟶ slice (p ≫ g) := homEquiv.symm
      ⟨join.leftCylinder A K ≫ W, by
        rw [join.inr_leftCylinder_assoc]
        dsimp only [W]
        rw [ι₁_comp_assoc, H.h₁, reassoc_of% ha₁]⟩
    have hl : (homEquiv l).val = join.leftCylinder A K ≫ W := by simp [l]
    refine fiber.hasLiftOver_iff.2 ⟨Homotopy.mk' l ?_ ?_, ?_⟩
    · rw [Category.assoc, fiber.map_ι, fiber.lift_ι_assoc]
      apply hom_ext
      rw [homEquiv_comp_map_coe, homEquiv_comp_coe, hl, ht, Category.comp_id]
      simp only [A, join.map_ι₀_id_leftCylinder_assoc, join.map_id_ι₁_rightCylinder_assoc]
    · rw [pushforward_ι]
      apply hom_ext
      rw [homEquiv_comp_map_coe, homEquiv_comp_coe, hl, join.map_id, Category.id_comp]
      simp only [A, join.map_ι₁_id_leftCylinder_assoc, W, ι₁_comp_assoc, H.h₁]
      -- The join map is encoded by the same cone map a.
      rfl
    · rw [Homotopy.mk'_h, comp_π, hl, join.inl_leftCylinder_assoc]
      dsimp only [W]
      rw [← comp_whiskerRight_assoc, ha₀, he, const_whiskerRight, Category.assoc]

/-- **Naturality of cone spaces in the ambient quasicategory.** Applying the initial
functor and transporting the diagram gives the same morphism of cone spaces as applying
the final functor and transporting the apex backwards along the component of the
natural transformation. The transformation of diagrams is specified by its underlying map on
the cylinder, so that its ends need only be propositionally equal to the composites. -/
lemma _root_.SSet.Homotopy.pushforwardClass_comp_diagramTransportClass {q r : K ⟶ D}
    (J : Homotopy q r) (hJ : J.h = p ▷ Δ[1] ≫ H.h) (hq : p ≫ f = q) (hr : p ≫ g = r) :
    pushforwardClass f hq x ≫ diagramTransportClass J (f.app _ x) =
      pushforwardClass g hr x ≫ RightFibration.transportClass (π r) (H.component x) := by
  subst hq hr
  obtain rfl : J = H.precomp p :=
    RelativeMorphism.Homotopy.ext (by rw [hJ, Homotopy.precomp_h])
  obtain ⟨s, hs, h⟩ := exists_cone_family_of_homotopy (p := p) H x
  have hh := RightFibration.homotopy_transport (π (p ≫ g)) h
  have hc := (SpacesΔ.homotopyClass_eq_iff (A := RightFibration.fiberSpace (π p) x)
    (B := RightFibration.fiberSpace (π (p ≫ g)) (f.app _ x))).2 hh
  let A := RightFibration.fiberSpace (π p) x
  let B := RightFibration.fiberSpace (π (H.precomp p).h) (f.app _ x)
  let C₀ := RightFibration.fiberSpace (π (p ≫ f)) (f.app _ x)
  let C₁ := RightFibration.fiberSpace (π (p ≫ g)) (f.app _ x)
  let C₂ := RightFibration.fiberSpace (π (p ≫ g)) (g.app _ x)
  have hs₀ : pushforwardClass f rfl x = SpacesΔ.homotopyClass (A := A) (B := B) s ≫
      restrictionClass ι₀ (H.precomp p).h₀ (f.app _ x) := by
    rw [pushforwardClass, restrictionClass]
    exact (congrArg (SpacesΔ.homotopyClass (A := A) (B := C₀)) hs.symm).trans
      (SpacesΔ.homotopyClass_comp (A := A) (B := B) (C := C₀) _ _)
  rw [hs₀, Category.assoc, restrictionClass_ι₀_comp_diagramTransportClass, restrictionClass,
    pushforwardClass, RightFibration.transportClass_eq _
      (RightFibration.hasLiftOver_transport (π (p ≫ g)) (H.component x))]
  exact (SpacesΔ.homotopyClass_comp (A := A) (B := B) (C := C₁) _ _).symm.trans
    (hc.symm.trans (SpacesΔ.homotopyClass_comp (A := A) (B := C₂) (C := C₁) _ _))

end pushforward

/-- Restriction of a diagram commutes with transport of cones along an edge of their
apex. -/
@[reassoc]
lemma transportClass_comp_restrictionClass (i : L ⟶ K) (h : i ≫ p = q)
    {x y : C _⦋0⦌} (e : Edge x y) :
    RightFibration.transportClass (π p) e ≫ restrictionClass i h x =
      restrictionClass i h y ≫ RightFibration.transportClass (π q) e :=
  RightFibration.transportClass_naturality e (map i (𝟙 C) (by rw [Category.comp_id, h]))
    (by rw [map_π, Category.comp_id])

section coneComparison

variable {D : SSet.{u}} [D.Quasicategory] (g : C ⟶ D) (p : K ⟶ C) (c : C _⦋0⦌) {x : D _⦋0⦌}

/-- Apply a functor to a cone and transport its apex backwards along an edge.
For the unit of an adjunction, this is the comparison on cone spaces. -/
noncomputable def coneComparison (e : Edge x (g.app _ c)) :
    of (RightFibration.fiberSpace (π p) c) ⟶ of (RightFibration.fiberSpace (π (p ≫ g)) x) :=
  pushforwardClass g rfl c ≫ RightFibration.transportClass (π (p ≫ g)) e

/-- The comparison factors as pushforward of cones followed by transport of the apex. -/
lemma coneComparison_def (e : Edge x (g.app _ c)) :
    coneComparison g p c e =
      pushforwardClass g rfl c ≫ RightFibration.transportClass (π (p ≫ g)) e := by rfl

/-- The comparison depends only on the class of the edge at the apex. -/
lemma coneComparison_congr {e e' : Edge x (g.app _ c)}
    (h : HomotopyCategory.homMk e = HomotopyCategory.homMk e') :
    coneComparison g p c e = coneComparison g p c e' := by
  rw [coneComparison_def, coneComparison_def, ← RightFibration.homotopyPresheaf_map_homMk,
    ← RightFibration.homotopyPresheaf_map_homMk, h]

variable {p} in
/-- The comparison commutes with restriction of the diagram. -/
@[reassoc]
lemma coneComparison_comp_restrictionClass (i : L ⟶ K) {q : L ⟶ C} (h : i ≫ p = q)
    (e : Edge x (g.app _ c)) :
    coneComparison g p c e ≫ restrictionClass i (by rw [← Category.assoc, h]) x =
      restrictionClass i h c ≫ coneComparison g q c e := by
  rw [coneComparison_def, coneComparison_def, Category.assoc,
    transportClass_comp_restrictionClass, restrictionClass_comp_pushforwardClass_assoc]

variable {p c} in
/-- If restriction of cones with apex `c` is invertible, so is restriction of cones on the image
diagrams with apex `x`, provided the comparisons for both diagrams are invertible. -/
private lemma isIso_restrictionClass_of_isIso_coneComparison (i : L ⟶ K) {q : L ⟶ C}
    (h : i ≫ p = q) (e : Edge x (g.app _ c)) (hp : IsIso (coneComparison g p c e))
    (hq : IsIso (coneComparison g q c e)) (hi : IsIso (restrictionClass i h c)) :
    IsIso (restrictionClass (p := p ≫ g) (q := q ≫ g) i (by rw [← Category.assoc, h]) x) := by
  apply (isIso_comp_left_iff (coneComparison g p c e) _).1
  rw [coneComparison_comp_restrictionClass g c i h e]
  infer_instance

variable {p} in
/-- **A criterion for preservation of a limit.** Suppose that every vertex `x` of `D` has an edge
to the image of some vertex `y x` of `C`, such that applying `g` to cones with apex `y x` and
transporting the apex to `x` is invertible, both for the diagram `p` and for the diagram
underlying a limit cone on `p`. Then `g` preserves this limit cone. -/
lemma isLimit_map_of_isIso_coneComparison {y : D _⦋0⦌ → C _⦋0⦌}
    (e : ∀ x, Edge x (g.app _ (y x))) {s : (slice p) _⦋0⦌} (hs : IsLimit p s)
    (hbase : ∀ x, IsIso (coneComparison g p (y x) (e x)))
    (hcone : ∀ x, IsIso (coneComparison g (objEquiv s).val (y x) (e x))) :
    IsLimit (p ≫ g) ((map (𝟙 K) g (by simp)).app _ s) := by
  let i := join.inr Δ[0] K
  let p' := (objEquiv s).val
  have hp' : i ≫ p' = p := (objEquiv s).property
  rw [isLimit_iff_forall_isIso_restrictionClass] at hs
  have he : p' ≫ g = (objEquiv ((map (p := p) (q := p ≫ g) (𝟙 K) g (by simp)).app _ s)).val := by
    rw [objEquiv_map_app_coe, join.map_id, Category.id_comp]
  rw [isLimit_iff_rlp_map_inr, ← rlp_map_iff_of_eq i (𝟙 D) he
    (by rw [Category.comp_id, ← Category.assoc, hp']),
    rlp_map_iff_forall_isIso_restrictionClass i (by rw [← Category.assoc, hp'])]
  exact fun x ↦
    isIso_restrictionClass_of_isIso_coneComparison g i hp' (e x) (hcone x) (hbase x) (hs (y x))

end coneComparison

/-- Transport in the cone apex commutes with transport in the diagram. -/
@[reassoc]
lemma _root_.SSet.Homotopy.transportClass_comp_diagramTransportClass {q : K ⟶ C} (H : Homotopy p q)
    {x y : C _⦋0⦌} (e : Edge x y) :
    RightFibration.transportClass (π p) e ≫ diagramTransportClass H x =
      diagramTransportClass H y ≫ RightFibration.transportClass (π q) e := by
  have := isIso_restrictionClass_of_leftAnodyneExtensions ι₀ (leftAnodyneExtensions_ι₀ K) H.h₀ y
  apply (cancel_epi (restrictionClass ι₀ H.h₀ y)).1
  rw [← transportClass_comp_restrictionClass_assoc,
    restrictionClass_ι₀_comp_diagramTransportClass, transportClass_comp_restrictionClass,
    restrictionClass_ι₀_comp_diagramTransportClass_assoc]

end SSet.slice
