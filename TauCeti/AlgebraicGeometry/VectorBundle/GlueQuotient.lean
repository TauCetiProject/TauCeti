/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Stalk
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
import TauCeti.AlgebraicGeometry.Modules.Restriction.Stalk
import TauCeti.AlgebraicGeometry.Modules.Sections
import TauCeti.AlgebraicGeometry.Modules.Sheaf
import TauCeti.AlgebraicGeometry.VectorBundle.OpenCover
import TauCeti.AlgebraicGeometry.VectorBundle.Reduced

/-!
# Glueing locally free quotients on reduced schemes

Let `X` be a reduced scheme, `W` a dense open subset of `X` and `M` an `𝒪_X`-module. An
epimorphism `q` from `M` onto a finite locally free sheaf which is injective on the stalks at the
points of `W` is determined by `W`: its kernel consists of the sections of `M` vanishing on `W`.
Such quotients therefore glue without any choice of cocycle. If every point of `X` has an open
neighbourhood `V` on which `M|_V` has a finite locally free quotient of rank `r`, injective on the
stalks at the points of `V ∩ W`, then `M` has a finite locally free quotient of rank `r`, injective
on the stalks at the points of `W`.

The glued quotient is the image of the unit `M ⟶ j_* j^* M` of the inclusion `j` of `W`, that is
the quotient of `M` by its sections vanishing on `W`. No finiteness or quasi-coherence of `M` is
needed.

## Main results

* `AlgebraicGeometry.Scheme.Modules.exists_iso_comp_eq_of_app_eq_zero_iff`: two epimorphisms of
  `𝒪_X`-modules killing the same sections differ by an isomorphism;
* `FiniteLocallyFreeSheaf.app_eq_zero_iff_map_eq_zero`: the kernel of a finite locally free
  quotient that is injective on the stalks over a dense open `W` consists of the sections
  vanishing on `W`;
* `FiniteLocallyFreeSheaf.exists_epi_fixedRank_of_forall_exists_open`: the glueing theorem.
-/

public section

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {M N P : X.Modules}

/-- A monomorphism of `𝒪_X`-modules is injective on sections. -/
private theorem app_injective_of_mono (f : M ⟶ N) [Mono f] (U : X.Opens) :
    Function.Injective (f.app U) := by
  have := (ModuleCat.mono_iff_injective _).mp ((sectionsFunctor U).map_mono f)
  intro s t h
  refine this ?_
  rw [sectionsFunctor_map_hom_apply, sectionsFunctor_map_hom_apply]
  exact h

/-- If `g` kills every section killed by `f`, then `g` vanishes on the kernel of `f`. -/
private theorem kernel_ι_comp_eq_zero (f : M ⟶ N) (g : M ⟶ P)
    (h : ∀ (U : X.Opens) (s : Γ(M, U)), f.app U s = 0 → g.app U s = 0) :
    Limits.kernel.ι f ≫ g = 0 := by
  refine hom_ext _ _ fun U ↦ ?_
  ext s
  rw [Hom.comp_app, ConcreteCategory.comp_apply, Hom.zero_app, AddCommGrpCat.zero_apply]
  refine h U _ ?_
  rw [← ConcreteCategory.comp_apply, ← Hom.comp_app, Limits.kernel.condition, Hom.zero_app,
    AddCommGrpCat.zero_apply]

/-- **Quotients with the same kernel are isomorphic.** Two epimorphisms `f : M ⟶ N` and
`g : M ⟶ P` of `𝒪_X`-modules that kill the same sections of `M` differ by an isomorphism
`N ≅ P`. -/
theorem exists_iso_comp_eq_of_app_eq_zero_iff (f : M ⟶ N) (g : M ⟶ P) [Epi f] [Epi g]
    (h : ∀ (U : X.Opens) (s : Γ(M, U)), f.app U s = 0 ↔ g.app U s = 0) :
    ∃ e : N ≅ P, f ≫ e.hom = g := by
  have hfg := kernel_ι_comp_eq_zero f g fun U s ↦ (h U s).mp
  have hgf := kernel_ι_comp_eq_zero g f fun U s ↦ (h U s).mpr
  refine ⟨⟨Abelian.epiDesc f g hfg, Abelian.epiDesc g f hgf, ?_, ?_⟩, Abelian.comp_epiDesc _ _ _⟩
  · rw [← cancel_epi f, Abelian.comp_epiDesc_assoc, Abelian.comp_epiDesc, Category.comp_id]
  · rw [← cancel_epi g, Abelian.comp_epiDesc_assoc, Abelian.comp_epiDesc, Category.comp_id]

variable (M) in
/-- Every `𝒪_X`-module has a quotient whose kernel consists of the sections vanishing on a given
open `W`, namely the image of `M` in `j_* j^* M` for the inclusion `j` of `W`. -/
theorem exists_epi_app_eq_zero_iff (W : X.Opens) :
    ∃ (Q : X.Modules) (π : M ⟶ Q), Epi π ∧ ∀ (U : X.Opens) (s : Γ(M, U)),
      π.app U s = 0 ↔ M.presheaf.map (homOfLE (inf_le_left : U ⊓ W ≤ U)).op s = 0 := by
  let η := (restrictAdjunction W.ι).unit.app M
  refine ⟨Abelian.image η, Abelian.factorThruImage η, inferInstance, fun U s ↦ ?_⟩
  have hW : W.ι ''ᵁ W.ι ⁻¹ᵁ U = U ⊓ W := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_comm]
  have hη : η.app U s = 0 ↔
      M.presheaf.map (homOfLE (inf_le_left : U ⊓ W ≤ U)).op s = 0 := by
    have key : ∀ (V : X.Opens) (hV : V ≤ U) (_ : V = U ⊓ W),
        M.presheaf.map (homOfLE hV).op s = 0 ↔
          M.presheaf.map (homOfLE (inf_le_left : U ⊓ W ≤ U)).op s = 0 := by
      rintro V hV rfl
      rfl
    exact key _ (W.ι.image_preimage_le U) hW
  rw [← hη, ← (app_injective_of_mono (Abelian.image.ι η) U).eq_iff, map_zero,
    ← ConcreteCategory.comp_apply, ← Hom.comp_app, Abelian.image.fac]

end AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

variable {X : Scheme.{u}} [IsReduced X] {M : X.Modules} {W : X.Opens}

/-- **The kernel of a generically injective quotient.** On a reduced scheme, let `q : M ⟶ E` be a
morphism into a finite locally free sheaf that is injective on the stalks at the points of a dense
open `W`. Then `q` kills exactly the sections of `M` with zero germs at the points of `W`. -/
theorem app_eq_zero_iff_forall_germ_eq_zero {E : FiniteLocallyFreeSheaf X}
    (hW : Dense (W : Set X)) (q : M ⟶ E.obj) (hq : ∀ x ∈ W, Function.Injective (q.stalkₗ x))
    (U : X.Opens) (s : Γ(M, U)) :
    q.app U s = 0 ↔ ∀ x (hx : x ∈ U), x ∈ W → M.presheaf.germ U x hx s = 0 := by
  refine ⟨fun h x hx hxW ↦ hq x hxW ?_, fun h ↦ E.eq_zero_of_germ_eq_zero hW _ fun x hx hxW ↦ ?_⟩
  · rw [Scheme.Modules.Hom.stalkₗ_germ, h, map_zero, map_zero]
  · rw [← Scheme.Modules.Hom.stalkₗ_germ, h x hx hxW, map_zero]

/-- A section of an `𝒪_X`-module vanishes on `U ∩ W` if and only if its germs at the points of
`U ∩ W` vanish. -/
private theorem map_eq_zero_iff_forall_germ_eq_zero {X : Scheme.{u}} (M : X.Modules)
    (W U : X.Opens) (s : Γ(M, U)) :
    M.presheaf.map (homOfLE (inf_le_left : U ⊓ W ≤ U)).op s = 0 ↔
      ∀ x (hx : x ∈ U), x ∈ W → M.presheaf.germ U x hx s = 0 := by
  constructor
  · intro h x hx hxW
    rw [← M.presheaf.germ_res_apply (homOfLE (inf_le_left : U ⊓ W ≤ U)) x ⟨hx, hxW⟩ s, h, map_zero]
  · intro h
    refine TopCat.Presheaf.section_ext ⟨M.presheaf, M.isSheaf⟩ _ _ _ fun x hx ↦ ?_
    exact (M.presheaf.germ_res_apply (homOfLE (inf_le_left : U ⊓ W ≤ U)) x hx s).trans
      ((h x hx.1 hx.2).trans (map_zero _).symm)

/-- On a reduced scheme, let `q : M ⟶ E` be a morphism into a finite locally free sheaf that is
injective on the stalks at the points of a dense open `W`. Then `q` kills exactly the sections of
`M` vanishing on `W`; in particular its kernel does not depend on `q`. -/
theorem app_eq_zero_iff_map_eq_zero {E : FiniteLocallyFreeSheaf X}
    (hW : Dense (W : Set X)) (q : M ⟶ E.obj) (hq : ∀ x ∈ W, Function.Injective (q.stalkₗ x))
    (U : X.Opens) (s : Γ(M, U)) :
    q.app U s = 0 ↔ M.presheaf.map (homOfLE (inf_le_left : U ⊓ W ≤ U)).op s = 0 :=
  (app_eq_zero_iff_forall_germ_eq_zero hW q hq U s).trans
    (map_eq_zero_iff_forall_germ_eq_zero M W U s).symm

/-- The local step of the glueing theorem: the quotient of `M` by its sections vanishing on `W`
restricts on `V` to any finite locally free quotient that is injective on the stalks over `W`. -/
private theorem exists_iso_restrict {V : X.Opens} (hW : Dense (W : Set X))
    {E : FiniteLocallyFreeSheaf V} (q : M.restrict V.ι ⟶ E.obj) [Epi q]
    (hq : ∀ y : V.toScheme, V.ι y ∈ W → Function.Injective (q.stalkₗ y)) {Q : X.Modules} (π : M ⟶ Q)
    [Epi π] (hπ : ∀ (U : X.Opens) (s : Γ(M, U)),
      π.app U s = 0 ↔ ∀ x (hx : x ∈ U), x ∈ W → M.presheaf.germ U x hx s = 0) :
    Nonempty (Q.restrict V.ι ≅ E.obj) := by
  have := isReduced_of_isOpenImmersion V.ι
  have hVW : Dense ((V.ι ⁻¹ᵁ W : V.toScheme.Opens) : Set V) :=
    hW.preimage V.ι.isOpenEmbedding.isOpenMap
  have hepi : Epi ((Scheme.Modules.restrictFunctor V.ι).map π) := inferInstance
  obtain ⟨e, -⟩ := Scheme.Modules.exists_iso_comp_eq_of_app_eq_zero_iff
    ((Scheme.Modules.restrictFunctor V.ι).map π) q fun U s ↦ by
      rw [app_eq_zero_iff_forall_germ_eq_zero hVW q hq U s]
      refine (hπ (V.ι ''ᵁ U) s).trans ⟨fun h y hy hyW ↦ ?_, ?_⟩
      · refine (Scheme.Modules.restrictStalkAddEquiv V.ι M y).injective ?_
        rw [Scheme.Modules.restrictStalkAddEquiv_germ, map_zero]
        exact h _ _ hyW
      · rintro h _ ⟨y, hy, rfl⟩ hyW
        have := congrArg (Scheme.Modules.restrictStalkAddEquiv V.ι M y) (h y hy hyW)
        rwa [Scheme.Modules.restrictStalkAddEquiv_germ, map_zero] at this
  exact ⟨e⟩

/-- **Glueing of locally free quotients.** Let `X` be a reduced scheme, `W` a dense open subset and
`M` an `𝒪_X`-module. Suppose every point of `X` has an open neighbourhood `V` such that `M|_V` has
a finite locally free quotient of rank `r` that is injective on the stalks at the points of `W`.
Then `M` has a finite locally free quotient of rank `r` that is injective on the stalks at the
points of `W`. -/
theorem exists_epi_fixedRank_of_forall_exists_open (hW : Dense (W : Set X)) {r : ℕ}
    (h : ∀ x : X, ∃ V : X.Opens, x ∈ V ∧
      ∃ (E : FixedRank V r) (q : M.restrict V.ι ⟶ E.obj.obj),
        Epi q ∧ ∀ y : V.toScheme, V.ι y ∈ W → Function.Injective (q.stalkₗ y)) :
    ∃ (E : FixedRank X r) (q : M ⟶ E.obj.obj),
      Epi q ∧ ∀ x ∈ W, Function.Injective (q.stalkₗ x) := by
  obtain ⟨Q, π, _, hπ⟩ := Scheme.Modules.exists_epi_app_eq_zero_iff M W
  replace hπ U s := (hπ U s).trans (map_eq_zero_iff_forall_germ_eq_zero M W U s)
  have key (x : X) : ∃ V : X.Opens, x ∈ V ∧
      ∃ E : FixedRank V r, Nonempty (Q.restrict V.ι ≅ E.obj.obj) := by
    obtain ⟨V, hxV, E, q, _, hq⟩ := h x
    exact ⟨V, hxV, E, exists_iso_restrict hW q hq π hπ⟩
  have hQ : Scheme.Modules.isFiniteLocallyFree X Q :=
    Scheme.Modules.isFiniteLocallyFree_of_forall_exists_open Q fun x ↦ by
      obtain ⟨V, hxV, E, ⟨e⟩⟩ := key x
      exact ⟨V, hxV, (Scheme.Modules.isFiniteLocallyFree V).prop_of_iso e.symm E.obj.property⟩
  refine ⟨⟨⟨Q, hQ⟩, (isConstantRank_iff _ _).mpr fun x ↦ ?_⟩, π, inferInstance, fun x hxW ↦ ?_⟩
  · obtain ⟨V, hxV, E, ⟨e⟩⟩ := key x
    have hr := congrArg (fun q : LocallyConstant V ℕ ↦ q ⟨x, hxV⟩)
      (rank_eq_of_iso (E := (pullback V.ι).obj ⟨Q, hQ⟩) (F := E.obj)
        (eqToIso (pullback_obj_obj V.ι ⟨Q, hQ⟩) ≪≫
          ((Scheme.Modules.restrictFunctorIsoPullback V.ι).app Q).symm ≪≫ e))
    exact (rank_pullback_apply V.ι ⟨Q, hQ⟩ ⟨x, hxV⟩).symm.trans (hr.trans (E.rank_apply _))
  · refine (injective_iff_map_eq_zero _).mpr fun m hm ↦ ?_
    obtain ⟨U, hxU, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq M.presheaf m
    rw [Scheme.Modules.Hom.stalkₗ_germ] at hm
    -- The section `π s` has zero germ at `x`, so it vanishes near `x`; hence so does `s` on `W`.
    obtain ⟨U', hxU', i, _, hs⟩ := Q.presheaf.germ_eq x hxU hxU (π.app U s) 0
      (hm.trans (map_zero _).symm)
    rw [map_zero, ← Scheme.Modules.Hom.naturality_apply, hπ] at hs
    exact (M.presheaf.germ_res_apply i x hxU' s).symm.trans (hs x hxU' hxW)

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
