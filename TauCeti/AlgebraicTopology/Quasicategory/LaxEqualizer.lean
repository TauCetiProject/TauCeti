/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CategoricalFibration.Core
public import TauCeti.AlgebraicTopology.Quasicategory.Conservative
public import TauCeti.AlgebraicTopology.Quasicategory.InnerFibration
public import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.Equalizer

/-!
# Lax equalizers of quasicategories

For functors `f g : A ⟶ X` of quasicategories, `SSet.homotopyEqualizer f g` models their
lax equalizer. Indeed it pulls back the categorical fibration from the arrow quasicategory
of `X` to the diagrams on the two endpoints along the pair `(f, g)`. The arrow over a
vertex `a` goes from `f a` to `g a` and need not be invertible.

The projection to `A` is a conservative categorical fibration. Equivalences in the pullback
are detected on the two factors, and the endpoints already detect equivalences between arrows.

For every simplicial set `K`, applying `Fun(K, −)` and taking cores gives a pullback of
Kan complexes along a Kan fibration (`SSet.homotopyEqualizer.isPullback_core_ihom`).
Thus one can test the pullback on the mapping spaces used by the simplicial category of
quasicategories.

## References

* T. Nikolaus and P. Scholze, *On topological cyclic homology*, Definition II.1.4 and
  Proposition II.1.5.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed Simplicial

namespace SSet

section Pullback

variable {X S X' S' : SSet.{u}} {t : X' ⟶ X} {p' : X' ⟶ S'} {p : X ⟶ S} {b : S' ⟶ S}
  [Quasicategory S] [Quasicategory S']

/-- In a pullback along an inner fibration of quasicategories, an edge is an equivalence
if its images under both projections are equivalences. -/
theorem Edge.isEquivalence_of_isPullback (sq : IsPullback t p' p b) [InnerFibration p]
    {x y : X' _⦋0⦌} (e : Edge x y) (ht : (e.map t).IsEquivalence)
    (hp : (e.map p').IsEquivalence) : e.IsEquivalence := by
  have := InnerFibration.of_isPullback sq
  have := quasicategory_of_innerFibration p'
  refine (Edge.isEquivalence_iff_hornFilling_zero e).2 fun n σ hσ ↦ ?_
  -- Fill the projected horn in the base and lift that filler along the original fibration.
  obtain ⟨τ, hτ⟩ := (Edge.isEquivalence_iff_hornFilling_zero _).1 hp n (σ ≫ p')
    (by rw [NatTrans.comp_app_apply, hσ, Edge.map_edge])
  have h : CommSq (σ ≫ t) Λ[n + 2, 0].ι p (τ ≫ b) :=
    ⟨by rw [Category.assoc, sq.w, ← Category.assoc, hτ, Category.assoc]⟩
  have := InnerFibration.hasLift_horn_zero p h
    ((Edge.isEquivalence_iff_of_edge_eq (e' := e.map t) (by
      rw [Edge.mk'_edge, NatTrans.comp_app_apply, hσ, Edge.map_edge])).2 ht)
  refine ⟨sq.lift h.lift τ h.fac_right, sq.hom_ext ?_ ?_⟩
  · rw [Category.assoc, sq.lift_fst, h.fac_left]
  · rw [Category.assoc, sq.lift_snd, hτ]

/-- Taking cores preserves pullbacks of quasicategories along inner fibrations.
The two projected simplices detect membership in the core on each edge. -/
theorem core.isPullback_map (sq : IsPullback t p' p b) [InnerFibration p] :
    IsPullback (core.map t) (core.map p') (core.map p) (core.map b) := by
  refine IsPullback.mk' (by rw [← core.map_comp, sq.w, core.map_comp]) ?_ ?_
  · intro T a a' h₁ h₂
    rw [← cancel_mono X'.core.ι]
    apply sq.hom_ext
    · simpa using h₁ =≫ X.core.ι
    · simpa using h₂ =≫ S'.core.ι
  · intro T a c h
    obtain ⟨l, hl, hl'⟩ := sq.exists_lift (a ≫ X.core.ι) (c ≫ S'.core.ι)
      (by simpa using h =≫ S.core.ι)
    have hr : Subcomplex.range l ≤ X'.core := by
      have ht : Subcomplex.range (l ≫ t) ≤ X.core := by
        rw [hl]
        exact (Subfunctor.range_comp_le _ _).trans (Subfunctor.range_ι _).le
      have hp : Subcomplex.range (l ≫ p') ≤ S'.core := by
        rw [hl']
        exact (Subfunctor.range_comp_le _ _).trans (Subfunctor.range_ι _).le
      exact (range_le_core_iff l).2 fun s ↦ Edge.isEquivalence_of_isPullback sq _
        ((Edge.isEquivalence_mk'_edge_iff _).1 ((range_le_core_iff _).1 ht s))
        ((Edge.isEquivalence_mk'_edge_iff _).1 ((range_le_core_iff _).1 hp s))
    refine ⟨Subcomplex.lift l hr, ?_, ?_⟩
    · rw [← cancel_mono X.core.ι, Category.assoc, core.map_ι, Subcomplex.lift_ι_assoc, hl]
    · rw [← cancel_mono S'.core.ι, Category.assoc, core.map_ι, Subcomplex.lift_ι_assoc, hl']

/-- Base change of a categorical fibration along a functor between quasicategories. -/
theorem CategoricalFibration.of_isPullback (sq : IsPullback t p' p b)
    [CategoricalFibration p] : CategoricalFibration p' where
  toInnerFibration := InnerFibration.of_isPullback sq
  exists_isEquivalence_lift x _ e he := by
    have hx : b.app _ (p'.app _ x) = p.app _ (t.app _ x) := by
      simpa using (ConcreteCategory.congr_hom (NatTrans.congr_app sq.w _) x).symm
    obtain ⟨_, g, hg, hge⟩ := CategoricalFibration.exists_isEquivalence_lift (p := p) (t.app _ x)
      ((e.map b).ofEq hx rfl) ((Edge.isEquivalence_ofEq_iff _ _).2 (he.map b))
    obtain ⟨_, f, hft, hfp⟩ := Edge.exists_map_edge_eq_of_isPullback sq g e
      (hge.trans (Edge.ofEq_edge _ _ _))
    exact ⟨_, f, Edge.isEquivalence_of_isPullback sq f
      ((Edge.isEquivalence_iff_of_edge_eq hft).2 hg)
      ((Edge.isEquivalence_iff_of_edge_eq hfp).2 he), hfp⟩

end Pullback

/-- On diagrams of any shape `K`, restriction along a monomorphism is still a categorical
fibration. By currying, the new restriction is along the product with `K`. -/
instance categoricalFibration_ihom_map_pre_app {A B : SSet.{u}} (i : A ⟶ B) [Mono i]
    (X K : SSet.{u}) [Quasicategory X] :
    CategoricalFibration ((ihom K).map ((pre i).app X)) := by
  have h : (pre (i ▷ K)).app X ≫ (ihomCurryIso A K X).hom =
      (ihomCurryIso B K X).hom ≫ (ihom K).map ((pre i).app X) := by
    apply uncurry_injective
    apply uncurry_injective
    rw [uncurry_uncurry_comp_ihomCurryIso_hom, uncurry_pre, uncurry_natural_right,
      uncurry_pre_app, ihomCurryIso_hom, uncurry_uncurry_ihomCurry,
      associator_inv_naturality_left_assoc]
  rw [← (Iso.inv_comp_eq _).mpr h]
  have : Mono (i ▷ K) := (tensorRight K).map_mono i
  infer_instance

namespace homotopyEqualizer

variable {A X : SSet.{u}} (f g : A ⟶ X)

instance innerFibration_parameter [Quasicategory X] : InnerFibration (parameter f g) :=
  InnerFibration.of_isPullback (isPullback f g)

variable [Quasicategory A] [Quasicategory X]

instance quasicategory : Quasicategory (homotopyEqualizer f g) :=
  quasicategory_of_innerFibration (parameter f g)

instance categoricalFibration_parameter : CategoricalFibration (parameter f g) :=
  CategoricalFibration.of_isPullback (isPullback f g)

/-- The mapping-space universal property of the lax equalizer. On the cores of diagram
quasicategories the defining square is a pullback along the Kan fibration induced by
endpoint evaluation. -/
theorem isPullback_core_ihom (K : SSet.{u}) :
    IsPullback (core.map ((ihom K).map (path f g))) (core.map ((ihom K).map (parameter f g)))
      (core.map ((ihom K).map ((pre ∂Δ[1].ι).app X)))
      (core.map ((ihom K).map (pathEndpoints f g))) :=
  core.isPullback_map ((isPullback f g).map (ihom K))

/-- A morphism in the lax equalizer is an equivalence precisely when its underlying
morphism is an equivalence. The two vertices of the arrow already lie in its boundary. -/
theorem isEquivalence_map_parameter_iff {x y : (homotopyEqualizer f g) _⦋0⦌} (e : Edge x y) :
    (e.map (parameter f g)).IsEquivalence ↔ e.IsEquivalence := by
  refine ⟨fun he ↦ Edge.isEquivalence_of_isPullback (isPullback f g) e ?_ he, fun he ↦ he.map _⟩
  refine Edge.isEquivalence_of_forall_exists_map_pre _ fun v ↦
    ⟨_, ∂Δ[1].ι, ⟨v, by rw [boundary_obj_eq_univ 0 1]; exact Set.mem_univ _⟩, rfl, ?_⟩
  apply (Edge.isEquivalence_iff_of_edge_eq (e.map_map_edge_of_comp_eq (isPullback f g).w)).2
  rw [Edge.map_comp]
  exact he.map _

/-- The projection from the lax equalizer is conservative. -/
instance reflectsIsomorphisms_mapHomotopyCategory_parameter :
    (mapHomotopyCategory (parameter f g)).ReflectsIsomorphisms :=
  (reflectsIsomorphisms_mapHomotopyCategory_iff _).2 fun _ _ e ↦
    (isEquivalence_map_parameter_iff f g e).1

end homotopyEqualizer

end SSet
