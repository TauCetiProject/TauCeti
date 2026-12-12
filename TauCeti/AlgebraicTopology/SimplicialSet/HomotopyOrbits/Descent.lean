/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
public import Mathlib.CategoryTheory.Limits.Shapes.KernelPair
public import TauCeti.CategoryTheory.Monoidal.Mod.Orbits
import Mathlib.CategoryTheory.Functor.RegularEpi
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
import Mathlib.CategoryTheory.Limits.Types.Coequalizers
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.CategoryTheory.Types.Epimorphisms

/-!
# Descent along a principal simplicial action

For an equivariant map `q : Q ⟶ X` into a principal simplicial action, the square of
orbit projections is a pullback. To prove injectivity, the translates of a simplex
of `Q` form a saturated set. Even for a monoid action, the unique translation property
in `X` supplies the inverse translation needed for saturation.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
open CategoryTheory.Mod

universe u

namespace SSet.PrincipalBundle

variable {G Y : SSet.{u}} [MonObj G] {Q X : Mod SSet G} (q : Q ⟶ X) (p : X.X ⟶ Y)
  (h : IsKernelPair p (snd G X.X) γ[G,X.X]) {n : SimplexCategoryᵒᵖ}

private lemma unit_act (X : Mod SSet G) (x : X.X.obj n) :
    γ[G,X.X].app n (η[G].app n PUnit.unit, x) = x := by
  have he := ConcreteCategory.congr_hom (NatTrans.congr_app (ModObj.one_smul_self G X.X) n)
  exact he (PUnit.unit, x)

private lemma mul_act (X : Mod SSet G) (g k : G.obj n) (x : X.X.obj n) :
    γ[G,X.X].app n (μ[G].app n (g, k), x) = γ[G,X.X].app n (g, γ[G,X.X].app n (k, x)) := by
  have he := ConcreteCategory.congr_hom (NatTrans.congr_app (ModObj.mul_smul_self G X.X) n)
  exact he ((g, k), x)

private lemma map_act (g : G.obj n) (x : Q.X.obj n) :
    q.hom.app n (γ[G,Q.X].app n (g, x)) = γ[G,X.X].app n (g, q.hom.app n x) := by
  have he := ConcreteCategory.congr_hom (NatTrans.congr_app q.isModHom.smul_hom n)
  exact he (g, x)

private lemma orbitπ_act (X : Mod SSet G) (g : G.obj n) (x : X.X.obj n) :
    (orbitπ G X).app n (γ[G,X.X].app n (g, x)) = (orbitπ G X).app n x := by
  have he := ConcreteCategory.congr_hom (NatTrans.congr_app (smul_orbitπ G X) n)
  exact he (g, x)

include h in
private lemma proj_act (g : G.obj n) (x : X.X.obj n) :
    p.app n (γ[G,X.X].app n (g, x)) = p.app n x := by
  have he := ConcreteCategory.congr_hom (NatTrans.congr_app h.w.symm n)
  exact he (g, x)

include h in
private lemma act_injective (x : X.X.obj n) :
    Function.Injective fun g : G.obj n ↦ γ[G,X.X].app n (g, x) := by
  intro g k he
  have he' : (g, x) = (k, x) := Types.ext_of_isPullback (h.app n) rfl he
  exact congrArg Prod.fst he'

include h in
private lemma exists_act (x y : X.X.obj n) (he : p.app n x = p.app n y) :
    ∃ g : G.obj n, γ[G,X.X].app n (g, x) = y := by
  obtain ⟨⟨g, z⟩, hz, hg⟩ := Types.exists_of_isPullback (h.app n) x y he
  change z = x at hz
  subst z
  exact ⟨g, hg⟩

include h q in
private lemma inverse_translate (g : G.obj n) (x : Q.X.obj n) :
    ∃ k : G.obj n, γ[G,Q.X].app n (k, γ[G,Q.X].app n (g, x)) = x := by
  obtain ⟨k, hk⟩ := exists_act p h _ _ (proj_act p h g (q.hom.app n x))
  have he : μ[G].app n (k, g) = η[G].app n PUnit.unit := by
    apply act_injective p h (q.hom.app n x)
    dsimp only
    rw [mul_act, hk, unit_act]
  exact ⟨k, by rw [← mul_act, he, unit_act]⟩

include h q in
/-- For an action over a principal one, two simplices have the same orbit
precisely when one is a translate of the other. -/
theorem orbitπ_eq_iff (x y : Q.X.obj n) :
    (orbitπ G Q).app n x = (orbitπ G Q).app n y ↔
      ∃ g : G.obj n, γ[G,Q.X].app n (g, x) = y := by
  refine ⟨fun he ↦ ?_, ?_⟩
  · let U : Set (Q.X.obj n) := {z | ∃ g : G.obj n, γ[G,Q.X].app n (g, x) = z}
    have hs : ((snd G Q.X).app n) ⁻¹' U = (γ[G,Q.X].app n) ⁻¹' U := by
      ext ⟨g, z⟩
      change z ∈ U ↔ γ[G,Q.X].app n (g, z) ∈ U
      constructor
      · rintro ⟨k, rfl⟩
        exact ⟨μ[G].app n (g, k), mul_act Q g k x⟩
      · rintro ⟨k, hk⟩
        obtain ⟨l, hl⟩ := inverse_translate q p h g z
        exact ⟨μ[G].app n (l, k), by rw [mul_act, hk, hl]⟩
    have hc := isColimitCoforkMapOfIsColimit ((evaluation _ _).obj n)
      (coequalizer.condition (snd G Q.X) γ[G,Q.X])
      (coequalizerIsCoequalizer _ _)
    have hU := Types.coequalizer_preimage_image_eq_of_preimage_eq _ _ _ _ hc U hs
    change y ∈ U
    rw [← hU]
    exact ⟨x, ⟨_, unit_act Q x⟩, he⟩
  · rintro ⟨g, rfl⟩
    exact (orbitπ_act Q g x).symm

include h q in
/-- The source of an equivariant map into a principal action is principal over its orbits. -/
theorem isKernelPair_orbitπ :
    IsKernelPair (orbitπ G Q) (snd G Q.X) γ[G,Q.X] := by
  apply IsPullback.of_forall_isPullback_app
  intro m
  rw [Types.isPullback_iff]
  refine ⟨NatTrans.congr_app (smul_orbitπ G Q).symm m, ?_, ?_⟩
  · rintro ⟨g, x⟩ ⟨k, y⟩ ⟨he, he'⟩
    change x = y at he
    subst y
    refine Prod.ext (act_injective p h (q.hom.app m x) ?_) rfl
    dsimp only
    rw [← map_act, ← map_act, he']
  · intro x y he
    obtain ⟨g, hg⟩ := (orbitπ_eq_iff q p h x y).mp he
    exact ⟨(g, x), rfl, hg⟩

include h in
/-- The orbit square of an equivariant map into a principal action is cartesian. -/
theorem isPullback_orbits_map :
    IsPullback q.hom (orbitπ G Q) (orbitπ G X) ((orbits G).map q) := by
  apply IsPullback.of_forall_isPullback_app
  intro m
  rw [Types.isPullback_iff]
  refine ⟨NatTrans.congr_app (orbitπ_map G q).symm m, ?_, ?_⟩
  · intro x y he
    obtain ⟨g, hg⟩ := (orbitπ_eq_iff q p h x y).mp he.2
    have hu : g = η[G].app m PUnit.unit := by
      apply act_injective p h (q.hom.app m x)
      dsimp only
      rw [← map_act, hg, unit_act, he.1]
    rw [hu, unit_act] at hg
    exact hg
  · intro x z he
    obtain ⟨y, rfl⟩ := (epi_iff_surjective ((orbitπ G Q).app m)).mp inferInstance z
    have hy : (orbitπ G X).app m (q.hom.app m y) = (orbitπ G X).app m x :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app (orbitπ_map G q).symm m) y).trans he.symm
    obtain ⟨g, hg⟩ := (orbitπ_eq_iff (𝟙 X) p h _ _).mp hy
    exact ⟨γ[G,Q.X].app m (g, y), (map_act q g y).trans hg, orbitπ_act Q g y⟩

variable (X) [Epi p]

/-- A degreewise surjection whose kernel pair is the simplicial action presents its
codomain as the orbit simplicial set. -/
def orbitsIso : (orbits G).obj X ≅ Y :=
  (coequalizerIsCoequalizer (snd G X.X) γ[G,X.X]).coconePointUniqueUpToIso
    (h.toCoequalizer (regularEpiOfEpi p))

/-- The comparison with the base identifies the quotient map with the projection. -/
@[reassoc (attr := simp)]
lemma orbitπ_orbitsIso_hom : orbitπ G X ≫ (orbitsIso X p h).hom = p :=
  (coequalizerIsCoequalizer (snd G X.X) γ[G,X.X]).comp_coconePointUniqueUpToIso_hom
    (h.toCoequalizer (regularEpiOfEpi p)) WalkingParallelPair.one

/-- For an equivariant map into the principal action, the source is recovered by
pulling the bundle back along the map from the source orbits. -/
theorem isPullback_orbits_map_comp_orbitsIso_hom :
    IsPullback q.hom (orbitπ G Q) p ((orbits G).map q ≫ (orbitsIso X p h).hom) :=
  (isPullback_orbits_map q p h).of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (orbitsIso X p h) (by simp) (by simp) (by simp) (by simp)

/-- The orbit comparisons are natural for equivariant maps of principal bundles. -/
@[reassoc]
lemma orbitsIso_hom_naturality {Y' : SSet.{u}} (p' : Q.X ⟶ Y') [Epi p']
    (h' : IsKernelPair p' (snd G Q.X) γ[G,Q.X]) (f : Y' ⟶ Y)
    (w : q.hom ≫ p = p' ≫ f) :
    (orbits G).map q ≫ (orbitsIso X p h).hom = (orbitsIso Q p' h').hom ≫ f := by
  apply (cancel_epi (orbitπ G Q)).mp
  rw [orbitπ_map_assoc, orbitπ_orbitsIso_hom, orbitπ_orbitsIso_hom_assoc, w]

end SSet.PrincipalBundle
