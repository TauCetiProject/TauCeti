/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.IsoCat
public import Mathlib.CategoryTheory.Monad.Adjunction
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
import Mathlib.CategoryTheory.Monad.Limits
import Mathlib.CategoryTheory.Monad.Coequalizer
import Mathlib.CategoryTheory.Monad.Equalizer

/-!
# Strict monadicity

Beck's strict monadicity theorem (Mac Lane, *Categories for the Working Mathematician*,
VI.7, Theorem 1) and its dual characterize when the comparison functor is an isomorphism
of categories. The two categories may have different hom universes.

* `Functor.isStrictlyMonadic_iff_strictlyCreatesSplitCoequalizers`: a right adjoint is
  strictly monadic iff it strictly creates coequalizers of pairs that split under it.
* `Functor.isStrictlyComonadic_iff_strictlyCreatesSplitEqualizers`: a left adjoint is
  strictly comonadic iff it strictly creates equalizers of pairs that cosplit under it.

Strict creation requires a unique lift of the specified object and map on the nose.
For instance, the recognition theorem for algebraic weak factorization systems needs a
bijection between structured arrows and algebras, with the underlying arrow fixed.

We use Mathlib's lifted (co)cones in the Eilenberg–Moore categories from
`Mathlib.CategoryTheory.Monad.Limits` and the split presentations from
`Monad.beckSplitCoequalizer` and `Comonad.beckSplitEqualizer`.
-/

public section

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory

open Limits Category

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {E : Type u₃} [Category.{v₃} E]

namespace Functor

/-- A functor is strictly monadic if it has a left adjoint whose comparison functor
is an isomorphism of categories. -/
def IsStrictlyMonadic (G : D ⥤ C) : Prop :=
  ∃ (F : C ⥤ D) (adj : F ⊣ G), (Monad.comparison adj).IsIso

/-- A functor is strictly comonadic if it has a right adjoint whose comparison functor
is an isomorphism of categories. -/
def IsStrictlyComonadic (F : C ⥤ D) : Prop :=
  ∃ (G : D ⥤ C) (adj : F ⊣ G), (Comonad.comparison adj).IsIso

/-- A strictly monadic functor has a left adjoint. -/
theorem IsStrictlyMonadic.isRightAdjoint {G : D ⥤ C} (h : G.IsStrictlyMonadic) :
    G.IsRightAdjoint := by
  obtain ⟨_, adj, _⟩ := h
  exact adj.isRightAdjoint

/-- A strictly comonadic functor has a right adjoint. -/
theorem IsStrictlyComonadic.isLeftAdjoint {F : C ⥤ D} (h : F.IsStrictlyComonadic) :
    F.IsLeftAdjoint := by
  obtain ⟨_, adj, _⟩ := h
  exact adj.isLeftAdjoint

/-- Strict creation of coequalizers of split pairs. Every specified split coequalizer
downstairs lifts to a coequalizer with exactly the given underlying object and map.
Uniqueness is among all coequalizing maps over the given one, including those for
which no universal property is assumed. -/
@[to_dual
/-- Strict creation of equalizers of cosplit pairs. A specified split equalizer
lifts to an equalizer, uniquely among all equalizing maps over the given one. -/]
def StrictlyCreatesSplitCoequalizers (G : D ⥤ C) : Prop :=
  ∀ ⦃X Y : D⦄ (f g : X ⟶ Y) ⦃Z : C⦄ (q : G.obj Y ⟶ Z),
    IsSplitCoequalizer (G.map f) (G.map g) q →
    ∃ (W : D) (p : Y ⟶ W) (w : f ≫ p = g ≫ p) (e : G.obj W = Z),
      G.map p ≫ eqToHom e = q ∧ Nonempty (IsColimit (Cofork.ofπ p w)) ∧
      ∀ (W' : D) (p' : Y ⟶ W'), f ≫ p' = g ≫ p' → ∀ e' : G.obj W' = Z,
        G.map p' ≫ eqToHom e' = q → ∃ h : W' = W, p' ≫ eqToHom h = p

/-- Strict creation amounts to a coequalizer lift unique among all coequalizing lifts. -/
@[to_dual
/-- Strict creation amounts to an equalizer lift unique among all equalizing lifts. -/]
theorem strictlyCreatesSplitCoequalizers_iff (G : D ⥤ C) :
    G.StrictlyCreatesSplitCoequalizers ↔
      ∀ ⦃X Y : D⦄ (f g : X ⟶ Y) ⦃Z : C⦄ (q : G.obj Y ⟶ Z),
        IsSplitCoequalizer (G.map f) (G.map g) q →
        ∃ (W : D) (p : Y ⟶ W) (w : f ≫ p = g ≫ p) (e : G.obj W = Z),
          G.map p ≫ eqToHom e = q ∧ Nonempty (IsColimit (Cofork.ofπ p w)) ∧
          ∀ (W' : D) (p' : Y ⟶ W'), f ≫ p' = g ≫ p' → ∀ e' : G.obj W' = Z,
            G.map p' ≫ eqToHom e' = q → ∃ h : W' = W, p' ≫ eqToHom h = p :=
  Iff.rfl

/-- Any cofork whose image is split is colimiting under strict creation. -/
@[to_dual
/-- Any fork whose image is split is limiting under strict creation. -/]
theorem StrictlyCreatesSplitCoequalizers.isColimit {G : D ⥤ C}
    (H : G.StrictlyCreatesSplitCoequalizers) {X Y W : D} {f g : X ⟶ Y} {p : Y ⟶ W}
    (w : f ≫ p = g ≫ p) (s : IsSplitCoequalizer (G.map f) (G.map g) (G.map p)) :
    Nonempty (IsColimit (Cofork.ofπ p w)) := by
  obtain ⟨V, r, _, _, _, hc, hu⟩ := H f g _ s
  obtain ⟨rfl, he⟩ := hu W p w rfl (comp_id _)
  rw [eqToHom_refl, comp_id] at he
  subst r
  exact hc

attribute [to_dual existing (reorder := X Y)]
  isColimitOfIsColimitCoforkMap

/-- Strict creation is stable under precomposition with an isomorphism of categories. -/
@[to_dual /-- Strict creation is stable under precomposition with an isomorphism of categories. -/]
theorem StrictlyCreatesSplitCoequalizers.comp {G : D ⥤ C}
    (H : G.StrictlyCreatesSplitCoequalizers) (K : E ⥤ D) [K.IsIso] :
    (K ⋙ G).StrictlyCreatesSplitCoequalizers := by
  intro X Y f g Z q s
  obtain ⟨V, p, w, e, he, ⟨hc⟩, hu⟩ := H (K.map f) (K.map g) q s
  obtain ⟨W, rfl⟩ := K.bijective_obj.surjective V
  obtain ⟨r, rfl⟩ := K.map_surjective p
  have wr : f ≫ r = g ≫ r := K.map_injective (by simpa only [K.map_comp] using w)
  have : ReflectsColimit (parallelPair f g) K :=
    (fullyFaithful_reflectsColimits K).reflectsColimitsOfShape.reflectsColimit
  refine ⟨W, r, wr, e, he, ⟨isColimitOfIsColimitCoforkMap K wr hc⟩, ?_⟩
  intro W' r' w' e' he'
  obtain ⟨h, hr⟩ := hu _ (K.map r') (by rw [← K.map_comp, w', K.map_comp]) e' he'
  obtain rfl := K.bijective_obj.injective h
  rw [eqToHom_refl, comp_id] at hr
  exact ⟨rfl, (comp_id _).trans (K.map_injective hr)⟩

end Functor

namespace Monad

open ForgetCreatesColimits

/-- An algebra map with fixed source determines its target structure whenever the monad
sends the underlying map to an epimorphism. -/
@[to_dual
/-- A coalgebra map with fixed target determines its source structure whenever the comonad
sends the underlying map to a monomorphism. -/]
theorem Algebra.Hom.exists_eq_of_epi_map {T : Monad C} {Y B A : T.Algebra}
    (p : Y ⟶ B) (q : Y ⟶ A) (e : B.A = A.A) (h : p.f ≫ eqToHom e = q.f)
    [Epi (T.map q.f)] : ∃ h : B = A, p ≫ eqToHom h = q := by
  obtain ⟨X, b, bu, ba⟩ := B
  dsimp only at e
  subst X
  rw [eqToHom_refl, comp_id] at h
  have hb : T.map q.f ≫ b = Y.a ≫ q.f := by rw [← h]; exact p.h
  have be : b = A.a := (cancel_epi (T.map q.f)).mp (hb.trans q.h.symm)
  subst b
  exact ⟨rfl, by rw [eqToHom_refl, comp_id]; exact Algebra.Hom.ext h⟩

/-- The forgetful functor on Eilenberg–Moore algebras strictly creates coequalizers
of pairs that split on underlying objects. -/
theorem forget_strictlyCreatesSplitCoequalizers (T : Monad C) :
    T.forget.StrictlyCreatesSplitCoequalizers := by
  intro X Y f g Z q s
  let D := parallelPair f g
  let i := diagramIsoParallelPair (D ⋙ T.forget)
  let c := (Cocone.precompose i.hom).obj s.asCofork
  let hc : IsColimit c := (IsColimit.precomposeHomEquiv i _).symm s.isCoequalizer
  let : HasSplitCoequalizer f.f g.f := ⟨_, _, ⟨s⟩⟩
  let : PreservesColimit (D ⋙ T.forget) T.toFunctor :=
    preservesColimit_of_iso_diagram (K₁ := parallelPair f.f g.f) _ i.symm
  let : PreservesColimit ((D ⋙ T.forget) ⋙ T.toFunctor) T.toFunctor :=
    preservesColimit_of_iso_diagram (K₁ := parallelPair (T.map f.f) (T.map g.f)) _
      (diagramIsoParallelPair ((D ⋙ T.forget) ⋙ T.toFunctor)).symm
  let d : Cofork f g := liftedCocone c hc
  have hp : d.π.f = q := by
    rw [← Cofork.app_one_eq_π, liftedCocone_ι_app_f]
    simp only [c, i, Cocone.precompose, NatTrans.comp_app, diagramIsoParallelPair_hom_app,
      eqToHom_refl, Cofork.app_one_eq_π, IsSplitCoequalizer.asCofork_ι]
    exact id_comp q
  refine ⟨d.pt, d.π, d.condition, rfl, (comp_id _).trans hp, ?_, ?_⟩
  · exact ⟨IsColimit.ofIsoColimit (liftedCoconeIsColimit c hc) d.isoCoforkOfπ⟩
  · intro W p _ e he
    have : Epi (T.map d.π.f) := by
      rw [hp]
      exact epi_of_isColimit_cofork (s.map T.toFunctor).isCoequalizer
    exact Algebra.Hom.exists_eq_of_epi_map p d.π e (he.trans hp.symm)

variable {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)

-- A lift of the action of A has to be the counit, after identifying its target.
private theorem comparison_obj_eq_of_map_eq {A : adj.toMonad.Algebra} {W : D}
    (p : F.obj A.A ⟶ W) (e : G.obj W = A.A) (he : G.map p ≫ eqToHom e = A.a) :
    (comparison adj).obj W = A := by
  obtain ⟨X, a, u, ha⟩ := A
  dsimp only at e
  subst X
  rw [eqToHom_refl, comp_id] at he
  have hp : p = adj.counit.app W := by
    apply (adj.homEquiv _ _).injective
    rw [adj.homEquiv_unit, he, adj.homEquiv_unit, adj.right_triangle_components]
    exact u
  subst p
  dsimp only at he
  subst a
  rfl

private theorem comparison_bijective_obj (H : G.StrictlyCreatesSplitCoequalizers) :
    (comparison adj).obj.Bijective := by
  rw [Function.bijective_iff_existsUnique]
  intro A
  obtain ⟨W, p, _, e, he, _, hu⟩ :=
    H (F.map A.a) (adj.counit.app (F.obj A.A)) A.a (beckSplitCoequalizer A)
  refine ⟨W, comparison_obj_eq_of_map_eq adj p e he, ?_⟩
  intro B h
  subst A
  exact (hu B (adj.counit.app B) (adj.counit_naturality _) rfl (comp_id _)).choose

private theorem comparison_full (H : G.StrictlyCreatesSplitCoequalizers) :
    (comparison adj).Full where
  map_surjective {X Y} u := by
    obtain ⟨hc⟩ := H.isColimit (adj.counit_naturality (adj.counit.app X))
      (beckSplitCoequalizer ((comparison adj).obj X))
    let a : G.obj X ⟶ G.obj Y := u.f
    let p : F.obj (G.obj X) ⟶ Y := F.map a ≫ adj.counit.app Y
    have ha : G.map (adj.counit.app X) ≫ a = G.map p := by
      rw [G.map_comp]
      exact u.h.symm
    have w : F.map (G.map (adj.counit.app X)) ≫ p =
        adj.counit.app (F.obj (G.obj X)) ≫ p := by
      rw [← adj.counit_naturality p, ← ha, F.map_comp, Category.assoc]
    obtain ⟨r, hr⟩ := Cofork.IsColimit.desc' hc p w
    refine ⟨r, Algebra.Hom.ext ?_⟩
    rw [comparison_map_f]
    apply (adj.homEquiv (G.obj X) Y).symm.injective
    rw [adj.homEquiv_counit, adj.counit_naturality]
    exact hr

end Monad

namespace Adjunction

variable {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)

/-- For an adjunction `F ⊣ G`, the comparison functor to algebras is an isomorphism of
categories iff `G` strictly creates coequalizers of `G`-split pairs. -/
theorem isIso_comparison_iff_strictlyCreatesSplitCoequalizers :
    (Monad.comparison adj).IsIso ↔ G.StrictlyCreatesSplitCoequalizers := by
  constructor
  · intro h
    exact (Monad.forget_strictlyCreatesSplitCoequalizers adj.toMonad).comp
      (Monad.comparison adj)
  · intro H
    have : ∀ X, Epi (adj.counit.app X) := fun X =>
      epi_of_isColimit_cofork (H.isColimit (adj.counit_naturality (adj.counit.app X))
        (Monad.beckSplitCoequalizer ((Monad.comparison adj).obj X))).some
    have := adj.faithful_R_of_epi_counit_app
    exact ⟨inferInstance, Monad.comparison_full adj H, Monad.comparison_bijective_obj adj H⟩

/-- Strict monadicity can be tested with any adjunction having the given right adjoint. -/
theorem isStrictlyMonadic_iff_isIso_comparison :
    G.IsStrictlyMonadic ↔ (Monad.comparison adj).IsIso := by
  refine ⟨?_, fun h => ⟨F, adj, h⟩⟩
  rintro ⟨_, adj', h⟩
  exact adj.isIso_comparison_iff_strictlyCreatesSplitCoequalizers.mpr
    (adj'.isIso_comparison_iff_strictlyCreatesSplitCoequalizers.mp h)

end Adjunction

/-- A right adjoint is strictly monadic precisely when it strictly creates coequalizers
of split pairs. -/
theorem Functor.isStrictlyMonadic_iff_strictlyCreatesSplitCoequalizers
    (G : D ⥤ C) [G.IsRightAdjoint] :
    G.IsStrictlyMonadic ↔ G.StrictlyCreatesSplitCoequalizers :=
  (Adjunction.ofIsRightAdjoint G).isStrictlyMonadic_iff_isIso_comparison.trans
    (Adjunction.ofIsRightAdjoint G).isIso_comparison_iff_strictlyCreatesSplitCoequalizers

namespace Comonad

open ForgetCreatesLimits'

/-- The forgetful functor on Eilenberg–Moore coalgebras strictly creates equalizers
of pairs that cosplit on underlying objects. -/
theorem forget_strictlyCreatesSplitEqualizers (T : Comonad C) :
    T.forget.StrictlyCreatesSplitEqualizers := by
  intro Y X f g Z q s
  let D := parallelPair f g
  let i := diagramIsoParallelPair (D ⋙ T.forget)
  let c := (Cone.postcompose i.inv).obj s.asFork
  let hc : IsLimit c := (IsLimit.postcomposeInvEquiv i _).symm s.isEqualizer
  let : HasSplitEqualizer f.f g.f := ⟨_, _, ⟨s⟩⟩
  let : PreservesLimit (D ⋙ T.forget) T.toFunctor :=
    preservesLimit_of_iso_diagram (K₁ := parallelPair f.f g.f) _ i.symm
  let : PreservesLimit ((D ⋙ T.forget) ⋙ T.toFunctor) T.toFunctor :=
    preservesLimit_of_iso_diagram (K₁ := parallelPair (T.map f.f) (T.map g.f)) _
      (diagramIsoParallelPair ((D ⋙ T.forget) ⋙ T.toFunctor)).symm
  let d : Fork f g := liftedCone c hc
  have hp : d.ι.f = q := by
    rw [← Fork.app_zero_eq_ι, liftedCone_π_app_f]
    simp only [c, i, Cone.postcompose, NatTrans.comp_app, diagramIsoParallelPair_inv_app,
      eqToHom_refl, Fork.app_zero_eq_ι, IsSplitEqualizer.asFork_ι]
    exact comp_id q
  refine ⟨d.pt, d.ι, d.condition, rfl, (id_comp _).trans hp, ?_, ?_⟩
  · exact ⟨IsLimit.ofIsoLimit (liftedConeIsLimit c hc) d.isoForkOfι⟩
  · intro W p _ e he
    have : Mono (T.map d.ι.f) := by
      rw [hp]
      exact mono_of_isLimit_fork (s.map T.toFunctor).isEqualizer
    exact Coalgebra.Hom.exists_eq_of_mono_map p d.ι e (he.trans hp.symm)

variable {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)

-- A lift of the coaction of A has to be the unit, after identifying its source.
private theorem comparison_obj_eq_of_map_eq {A : adj.toComonad.Coalgebra} {W : C}
    (p : W ⟶ G.obj A.A) (e : F.obj W = A.A) (he : eqToHom e.symm ≫ F.map p = A.a) :
    (comparison adj).obj W = A := by
  obtain ⟨X, a, u, ha⟩ := A
  dsimp only at e
  subst X
  rw [eqToHom_refl, id_comp] at he
  have hp : p = adj.unit.app W := by
    apply (adj.homEquiv _ _).symm.injective
    rw [adj.homEquiv_counit, he, adj.homEquiv_counit, adj.left_triangle_components]
    exact u
  subst p
  dsimp only at he
  subst a
  rfl

private theorem comparison_bijective_obj (H : F.StrictlyCreatesSplitEqualizers) :
    (comparison adj).obj.Bijective := by
  rw [Function.bijective_iff_existsUnique]
  intro A
  obtain ⟨W, p, _, e, he, _, hu⟩ :=
    H (G.map A.a) (adj.unit.app (G.obj A.A)) A.a (beckSplitEqualizer A)
  refine ⟨W, comparison_obj_eq_of_map_eq adj p e he, ?_⟩
  intro B h
  subst A
  exact (hu B (adj.unit.app B) (adj.unit_naturality _) rfl (id_comp _)).choose

private theorem comparison_full (H : F.StrictlyCreatesSplitEqualizers) :
    (comparison adj).Full where
  map_surjective {X Y} u := by
    obtain ⟨hc⟩ := H.isLimit (adj.unit_naturality (adj.unit.app Y))
      (beckSplitEqualizer ((comparison adj).obj Y))
    let a : F.obj X ⟶ F.obj Y := u.f
    let p : X ⟶ G.obj (F.obj Y) := adj.unit.app X ≫ G.map a
    have ha : a ≫ F.map (adj.unit.app Y) = F.map p := by
      rw [F.map_comp]
      exact u.h.symm
    have w : p ≫ G.map (F.map (adj.unit.app Y)) =
        p ≫ adj.unit.app (G.obj (F.obj Y)) := by
      rw [← adj.unit_naturality p, ← ha, G.map_comp, ← Category.assoc]
    obtain ⟨r, hr⟩ := Fork.IsLimit.lift' hc p w
    refine ⟨r, Coalgebra.Hom.ext ?_⟩
    rw [comparison_map_f]
    apply (adj.homEquiv X (F.obj Y)).injective
    rw [adj.homEquiv_unit, adj.unit_naturality]
    exact hr

end Comonad

namespace Adjunction

variable {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)

/-- For an adjunction `F ⊣ G`, the comparison functor to coalgebras is an isomorphism of
categories iff `F` strictly creates equalizers of `F`-cosplit pairs. -/
theorem isIso_comparison_iff_strictlyCreatesSplitEqualizers :
    (Comonad.comparison adj).IsIso ↔ F.StrictlyCreatesSplitEqualizers := by
  constructor
  · intro h
    exact (Comonad.forget_strictlyCreatesSplitEqualizers adj.toComonad).comp
      (Comonad.comparison adj)
  · intro H
    have : ∀ Y, Mono (adj.unit.app Y) := fun Y =>
      mono_of_isLimit_fork (H.isLimit (adj.unit_naturality (adj.unit.app Y))
        (Comonad.beckSplitEqualizer ((Comonad.comparison adj).obj Y))).some
    have := adj.faithful_L_of_mono_unit_app
    exact ⟨inferInstance, Comonad.comparison_full adj H, Comonad.comparison_bijective_obj adj H⟩

/-- Strict comonadicity can be tested with any adjunction having the given left adjoint. -/
theorem isStrictlyComonadic_iff_isIso_comparison :
    F.IsStrictlyComonadic ↔ (Comonad.comparison adj).IsIso := by
  refine ⟨?_, fun h => ⟨G, adj, h⟩⟩
  rintro ⟨_, adj', h⟩
  exact adj.isIso_comparison_iff_strictlyCreatesSplitEqualizers.mpr
    (adj'.isIso_comparison_iff_strictlyCreatesSplitEqualizers.mp h)

end Adjunction

/-- A left adjoint is strictly comonadic precisely when it strictly creates equalizers
of cosplit pairs. -/
theorem Functor.isStrictlyComonadic_iff_strictlyCreatesSplitEqualizers
    (F : C ⥤ D) [F.IsLeftAdjoint] :
    F.IsStrictlyComonadic ↔ F.StrictlyCreatesSplitEqualizers :=
  (Adjunction.ofIsLeftAdjoint F).isStrictlyComonadic_iff_isIso_comparison.trans
    (Adjunction.ofIsLeftAdjoint F).isIso_comparison_iff_strictlyCreatesSplitEqualizers

end CategoryTheory
