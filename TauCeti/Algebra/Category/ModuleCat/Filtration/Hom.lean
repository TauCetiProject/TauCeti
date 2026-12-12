/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Filtration.Graded

/-!
# Filtered morphisms of filtered modules

A linear map `g : M →ₗ[R] N` sending each step `F i` of a family of submodules of `M` into the
step `G i` of a family of submodules of `N`, over any index category, is a morphism of filtered
modules `ofSubmodules F hF ⟶ ofSubmodules G hG` (`CategoryTheory.FilteredObject.ofSubmodulesHom`).
For antitone families indexed by `ℤ` it is a morphism of the decreasingly filtered modules
`ofAntitone F hF ⟶ ofAntitone G hG`
(`CategoryTheory.FilteredObject.ofAntitoneHom`). Through `grIsoOfAntitone`, the map it induces on
the graded piece `gr^p` is the map `F p ⧸ F (p + 1) → G p ⧸ G (p + 1)` induced by `g`
(`CategoryTheory.FilteredObject.gr_map_ofAntitoneHom`), so it is an isomorphism when that map of
quotients is bijective (`CategoryTheory.FilteredObject.isIso_gr_map_ofAntitoneHom`).

## Main definitions

* `CategoryTheory.FilteredObject.ofSubmodulesHom`: the filtered morphism given by `g`.
* `CategoryTheory.FilteredObject.ofAntitoneHom`: the same for antitone families indexed by `ℤ`.
* `CategoryTheory.FilteredObject.grMapOfAntitone`: the linear map `F p ⧸ F (p + 1) →
  G p ⧸ G (p + 1)` induced by `g`.
-/

public section

open CategoryTheory Limits Opposite

universe v u

namespace CategoryTheory.FilteredObject

variable {R : Type u} [Ring R] {M N : Type v} [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N]

section ofSubmodules

variable {I : Type*} [Category* I] {F : I → Submodule R M} {hF : ∀ ⦃i j⦄, (i ⟶ j) → F i ≤ F j}
  {G : I → Submodule R N} {hG : ∀ ⦃i j⦄, (i ⟶ j) → G i ≤ G j} (g : M →ₗ[R] N)
  (hg : ∀ i, F i ≤ (G i).comap g)

/-- A linear map sending every step `F i` into `G i`, as a morphism of filtered modules
`ofSubmodules F hF ⟶ ofSubmodules G hG`. -/
noncomputable def ofSubmodulesHom : ofSubmodules F hF ⟶ ofSubmodules G hG :=
  homMk (ModuleCat.ofHom g) (fun i ↦ ModuleCat.ofHom (g.restrict (hg i))) fun _ ↦ rfl

@[simp]
lemma ofSubmodulesHom_hom :
    (ofSubmodulesHom (hF := hF) (hG := hG) g hg).hom = ModuleCat.ofHom g :=
  (rfl)

@[simp]
lemma ofSubmodulesHom_natTrans_app (i : I) :
    (ofSubmodulesHom (hF := hF) (hG := hG) g hg).natTrans.app i =
      ModuleCat.ofHom (g.restrict (hg i)) :=
  (rfl)

end ofSubmodules

variable {F : ℤ → Submodule R M} {hF : Antitone F} {G : ℤ → Submodule R N} {hG : Antitone G}
  (g : M →ₗ[R] N) (hg : ∀ p, F p ≤ (G p).comap g)

/-- A linear map sending every step `F p` into `G p`, as a morphism of decreasingly filtered
modules `ofAntitone F hF ⟶ ofAntitone G hG`. -/
noncomputable abbrev ofAntitoneHom : ofAntitone F hF ⟶ ofAntitone G hG :=
  ofSubmodulesHom g fun p ↦ hg p.unop

/-- The linear map `F p ⧸ F (p + 1) → G p ⧸ G (p + 1)` (both quotients seen inside the steps)
induced by a linear map sending every step `F p` into `G p`. -/
noncomputable def grMapOfAntitone (p : ℤ) :
    F p ⧸ (F (p + 1)).comap (F p).subtype →ₗ[R] G p ⧸ (G (p + 1)).comap (G p).subtype :=
  Submodule.mapQ _ _ (g.restrict (hg p)) fun _ hx ↦ hg (p + 1) hx

@[simp]
lemma grMapOfAntitone_mk (p : ℤ) (x : F p) :
    grMapOfAntitone g hg p (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (g.restrict (hg p) x) :=
  (rfl)

/-- Through `grIsoOfAntitone`, the map induced on `gr^p` by `ofAntitoneHom g hg` is
`grMapOfAntitone g hg p`. -/
theorem gr_map_ofAntitoneHom (p : ℤ) :
    (gr p).map (ofAntitoneHom (hF := hF) (hG := hG) g hg) =
      (grIsoOfAntitone F hF p).hom ≫ ModuleCat.ofHom (grMapOfAntitone g hg p) ≫
        (grIsoOfAntitone G hG p).inv := by
  rw [← Category.assoc, Iso.eq_comp_inv]
  set φ := ofAntitoneHom (hF := hF) (hG := hG) g hg
  -- `π ≫ gr^p(φ) = φ_p ≫ π`: the right square of the map of short complexes
  have h := ((grShortComplex p).map φ).comm₂₃.symm
  have := (shortExact_grShortComplex (ofAntitone F hF) p).epi_g
  refine (cancel_epi ((grShortComplex p).obj (ofAntitone F hF)).g).1 ?_
  -- The objects `(gr p).obj _` and `((grShortComplex p).obj _).X₃` agree only up to unfolding, so
  -- `rw` cannot rewrite across them; the chain of equalities is assembled by hand. After the two
  -- projections are replaced by quotient maps (`cokernel_π_grIsoOfAntitone_hom`), both sides are
  -- `mkQ ≫ grMapOfAntitone g hg p` by definition.
  refine (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ _) h).trans <|
    (Category.assoc _ _ _).trans <|
      (congrArg (_ ≫ ·) (cokernel_π_grIsoOfAntitone_hom G hG p)).trans ?_
  refine Eq.trans ?_ ((congrArg (· ≫ _) (cokernel_π_grIsoOfAntitone_hom F hF p)).symm.trans
    (Category.assoc _ _ _))
  rfl

/-- The map induced on `gr^p` by `ofAntitoneHom g hg` is an isomorphism when the induced map
`F p ⧸ F (p + 1) → G p ⧸ G (p + 1)` is bijective. -/
theorem isIso_gr_map_ofAntitoneHom (p : ℤ) (h : Function.Bijective (grMapOfAntitone g hg p)) :
    IsIso ((gr p).map (ofAntitoneHom (hF := hF) (hG := hG) g hg)) := by
  rw [gr_map_ofAntitoneHom]
  have : IsIso (ModuleCat.ofHom (grMapOfAntitone g hg p)) :=
    (LinearEquiv.ofBijective _ h).toModuleIso.isIso_hom
  infer_instance

end CategoryTheory.FilteredObject
