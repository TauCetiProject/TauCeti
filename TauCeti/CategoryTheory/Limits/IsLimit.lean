/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.IsLimit

/-!
# Limit cones

`CategoryTheory.Limits.IsLimit.interchange` states that limits commute with limits, for arbitrary
limit cones instead of chosen limits.

`CategoryTheory.Limits.IsLimit.mono_π_app_of_exists_mono_map` gives a criterion for the
projection to `i` to be monic. For each `j`, it suffices to find a common source of `i` and
`j` whose map to `i` becomes monic under the diagram.

## References

* The Stacks Project, *Cohomology on Sites*, Lemma 21.23.6, Tag 0D6L, for the case of towers.
* Mathlib's `CategoryTheory.Limits.IsLimit.hom_ext` for joint detection by all projections.
-/

public section

namespace CategoryTheory.Limits

/-- Let `c` be a limit cone over `F`. If every `j` admits a span `i ← k → j` for which
`F` maps the leg to `i` to a monomorphism, the projection from the limit to `F.obj i` is monic. -/
theorem IsLimit.mono_π_app_of_exists_mono_map {J C : Type*} [Category* J] [Category* C]
    {F : J ⥤ C} {c : Cone F} (hc : IsLimit c) (i : J)
    (h : ∀ j, ∃ (k : J) (a : k ⟶ i) (_ : k ⟶ j), Mono (F.map a)) :
    Mono (c.π.app i) := by
  refine ⟨fun {Z} f g e ↦ hc.hom_ext fun j ↦ ?_⟩
  obtain ⟨k, a, b, ha⟩ := h j
  have he : f ≫ c.π.app k = g ≫ c.π.app k := by
    apply (cancel_mono (F.map a)).mp
    rw [Category.assoc, Category.assoc, c.w a]
    exact e
  rw [← c.w b, ← Category.assoc, he, Category.assoc]

variable {C I J : Type*} [Category* C] [Category* I] [Category* J]

/-- **Interchange of limits.** Let `G : J ⥤ I ⥤ C`, let `X j` be the limit of `G j` for
every `j`, let `c` be a limit cone over `X` and let `d` be a cone over `G` which is a limit at
every `i`. Then `c.pt` is the limit of `d.pt`. This is the Fubini
theorem of `Mathlib.CategoryTheory.Limits.Fubini` for arbitrary limit cones, with the projections
of `c.pt` given by any `ρ` compatible with those of `X` and `d`. -/
def IsLimit.interchange {G : J ⥤ I ⥤ C} {X : J ⥤ C} (π : X ⋙ Functor.const I ⟶ G)
    (hπ : ∀ j, IsLimit (Cone.mk (X.obj j) (π.app j))) {c : Cone X} (hc : IsLimit c) {d : Cone G}
    (hd : ∀ i, IsLimit (((evaluation I C).obj i).mapCone d))
    (ρ : (Functor.const I).obj c.pt ⟶ d.pt)
    (hρ : ∀ j i, ρ.app i ≫ (d.π.app j).app i = c.π.app j ≫ (π.app j).app i) :
    IsLimit (Cone.mk c.pt ρ) := by
  -- for a cone `t` over `d.pt`, the legs of the lift to `c.pt`
  let u (t : Cone d.pt) (j : J) : Cone (G.obj j) :=
    { pt := t.pt
      π := t.π ≫ d.π.app j }
  have hfac (t j i) : (hπ j).lift (u t j) ≫ (π.app j).app i = t.π.app i ≫ (d.π.app j).app i :=
    (hπ j).fac (u t j) i
  let v (t : Cone d.pt) : Cone X :=
    { pt := t.pt
      π :=
        { app j := (hπ j).lift (u t j)
          naturality j j' f := (hπ j').hom_ext fun i ↦ by
            have h₁ := NatTrans.congr_app (π.naturality f) i
            have h₂ := NatTrans.congr_app (d.w f) i
            dsimp at h₁ h₂ ⊢
            rw [Category.id_comp, hfac, Category.assoc, h₁, reassoc_of% hfac t j i, h₂] } }
  exact
    { lift t := hc.lift (v t)
      fac t i := (hd i).hom_ext fun j ↦ by
        have := hc.fac_assoc (v t) j ((π.app j).app i)
        dsimp at this ⊢
        rw [Category.assoc, hρ, this, hfac]
      uniq t m hm := hc.hom_ext fun j ↦ (hπ j).hom_ext fun i ↦ by
        have h₁ := hc.fac_assoc (v t) j ((π.app j).app i)
        have h₂ := hm i
        dsimp at h₁ h₂ ⊢
        rw [Category.assoc, Category.assoc, h₁, hfac, ← h₂, Category.assoc, hρ] }

end CategoryTheory.Limits
