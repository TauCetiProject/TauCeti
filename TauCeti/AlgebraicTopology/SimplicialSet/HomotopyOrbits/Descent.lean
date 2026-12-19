/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Action
public import Mathlib.CategoryTheory.Limits.Shapes.KernelPair
import TauCeti.CategoryTheory.Monoidal.Cartesian.FunctorCategory
import Mathlib.CategoryTheory.Functor.RegularEpi
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
import Mathlib.CategoryTheory.Limits.Types.Coequalizers
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.CategoryTheory.Types.Epimorphisms

/-!
# Descent along a principal simplicial action

For an equivariant map `q : Q ⟶ X` into a principal simplicial action, the square of
orbit projections is a pullback (`isPullback_orbits_map`) and `Q` is principal over
its orbits (`isKernelPair_orbitπ`). When the bundle projection is surjective, `orbitsIso`
identifies the orbits of `X` with its base. This identification is natural for maps
of principal bundles (`orbitsIso_hom_naturality`).

## References

* P. G. Goerss and J. F. Jardine, *Simplicial homotopy theory*, Chapter V, Section 2.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
open CategoryTheory.Mod

universe u

namespace SSet.PrincipalBundle

variable {G Y : SSet.{u}} [MonObj G] {Q X : Mod SSet G} (q : Q ⟶ X) (p : X.X ⟶ Y)
  (h : IsKernelPair p (snd G X.X) γ[G,X.X]) {n : SimplexCategoryᵒᵖ}

include h in
/-- The projection is invariant under the action on simplices. -/
lemma app_smul_eq (g : G.obj n) (x : X.X.obj n) :
    p.app n (γ[G,X.X].app n (g, x)) = p.app n x := by
  have he := ConcreteCategory.congr_hom (NatTrans.congr_app h.w.symm n)
  exact he (g, x)

include h in
/-- The action is free on each simplex. -/
lemma smul_app_left_injective (x : X.X.obj n) :
    Function.Injective fun g : G.obj n ↦ γ[G,X.X].app n (g, x) := by
  intro g k he
  have he' : (g, x) = (k, x) := Types.ext_of_isPullback (h.app n) rfl he
  exact congrArg Prod.fst he'

include h in
/-- Two simplices with the same projection lie in a common orbit. -/
lemma exists_smul_eq_of_app_eq (x y : X.X.obj n) (he : p.app n x = p.app n y) :
    ∃ g : G.obj n, γ[G,X.X].app n (g, x) = y := by
  obtain ⟨⟨g, z⟩, hz, hg⟩ := Types.exists_of_isPullback (h.app n) x y he
  simp only [Functor.Monoidal.snd_app_apply] at hz
  subst z
  exact ⟨g, hg⟩

include h q in
/-- An equivariant map to a principal bundle lets us undo a translation. -/
lemma exists_smul_inv (g : G.obj n) (x : Q.X.obj n) :
    ∃ k : G.obj n, γ[G,Q.X].app n (k, γ[G,Q.X].app n (g, x)) = x := by
  obtain ⟨k, hk⟩ := exists_smul_eq_of_app_eq p h _ _ (app_smul_eq p h g (q.hom.app n x))
  have he : μ[G].app n (k, g) = η[G].app n PUnit.unit := by
    apply smul_app_left_injective p h (q.hom.app n x)
    dsimp only
    rw [smul_app_mul, hk, smul_app_one]
  exact ⟨k, by rw [← smul_app_mul, he, smul_app_one]⟩

include h q in
/-- For an action over a principal one, two simplices have the same orbit
precisely when one is a translate of the other. -/
theorem orbitπ_eq_iff (x y : Q.X.obj n) :
    (orbitπ G Q).app n x = (orbitπ G Q).app n y ↔
      ∃ g : G.obj n, γ[G,Q.X].app n (g, x) = y := by
  refine ⟨fun he ↦ ?_, ?_⟩
  · -- The inverse translation supplied by the principal target makes the set of
    -- translates saturated even though the acting object is only a monoid.
    let U : Set (Q.X.obj n) := {z | ∃ g : G.obj n, γ[G,Q.X].app n (g, x) = z}
    have hs : ((snd G Q.X).app n) ⁻¹' U = (γ[G,Q.X].app n) ⁻¹' U := by
      ext ⟨g, z⟩
      simp only [Set.mem_preimage, Functor.Monoidal.snd_app_apply]
      constructor
      · rintro ⟨k, rfl⟩
        exact ⟨μ[G].app n (g, k), smul_app_mul Q g k x⟩
      · rintro ⟨k, hk⟩
        obtain ⟨l, hl⟩ := exists_smul_inv q p h g z
        exact ⟨μ[G].app n (l, k), by rw [smul_app_mul, hk, hl]⟩
    have hc := isColimitCoforkMapOfIsColimit ((evaluation _ _).obj n)
      (smul_orbitπ G Q).symm (isColimitOrbitsCofork G Q)
    have hU := Types.coequalizer_preimage_image_eq_of_preimage_eq _ _ _ _ hc U hs
    refine (Set.ext_iff.mp hU y).mp ?_
    exact ⟨x, ⟨_, smul_app_one Q x⟩, he⟩
  · rintro ⟨g, rfl⟩
    exact (orbitπ_app_smul Q g x).symm

include h q in
/-- The source of an equivariant map into a principal action is principal over its orbits. -/
theorem isKernelPair_orbitπ :
    IsKernelPair (orbitπ G Q) (snd G Q.X) γ[G,Q.X] := by
  apply IsPullback.of_forall_isPullback_app
  intro m
  rw [Types.isPullback_iff]
  refine ⟨NatTrans.congr_app (smul_orbitπ G Q).symm m, ?_, ?_⟩
  · rintro ⟨g, x⟩ ⟨k, y⟩ ⟨he, he'⟩
    simp only [Functor.Monoidal.snd_app_apply] at he
    subst y
    refine Prod.ext (smul_app_left_injective p h (q.hom.app m x) ?_) rfl
    dsimp only
    rw [← app_smul, ← app_smul, he']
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
      apply smul_app_left_injective p h (q.hom.app m x)
      dsimp only
      rw [← app_smul, hg, smul_app_one, he.1]
    rw [hu, smul_app_one] at hg
    exact hg
  · intro x z he
    obtain ⟨y, rfl⟩ := (epi_iff_surjective ((orbitπ G Q).app m)).mp inferInstance z
    have hy : (orbitπ G X).app m (q.hom.app m y) = (orbitπ G X).app m x :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app (orbitπ_map G q).symm m) y).trans he.symm
    obtain ⟨g, hg⟩ := (orbitπ_eq_iff (𝟙 X) p h _ _).mp hy
    exact ⟨γ[G,Q.X].app m (g, y), (app_smul q g y).trans hg, orbitπ_app_smul Q g y⟩

variable (X) [Epi p]

/-- A degreewise surjection whose kernel pair is the simplicial action presents its
codomain as the orbit simplicial set. -/
def orbitsIso : (orbits G).obj X ≅ Y :=
  (isColimitOrbitsCofork G X).coconePointUniqueUpToIso
    (h.toCoequalizer (regularEpiOfEpi p))

/-- The comparison with the base identifies the quotient map with the projection. -/
@[reassoc (attr := simp)]
lemma orbitπ_orbitsIso_hom : orbitπ G X ≫ (orbitsIso X p h).hom = p :=
  (isColimitOrbitsCofork G X).comp_coconePointUniqueUpToIso_hom
    (h.toCoequalizer (regularEpiOfEpi p)) WalkingParallelPair.one

/-- The inverse comparison sends the bundle projection to the quotient map. -/
@[reassoc (attr := simp)]
lemma p_orbitsIso_inv : p ≫ (orbitsIso X p h).inv = orbitπ G X := by
  rw [Iso.comp_inv_eq, orbitπ_orbitsIso_hom]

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
