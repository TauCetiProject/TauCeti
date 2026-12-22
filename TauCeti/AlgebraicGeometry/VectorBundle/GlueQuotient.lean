/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Stalk
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.SupportedKernel.Basic
import TauCeti.AlgebraicGeometry.Modules.Restriction.Stalk
import TauCeti.AlgebraicGeometry.Modules.Sections.Vanishing
import TauCeti.AlgebraicGeometry.Modules.Sheaf
import TauCeti.AlgebraicGeometry.Modules.Stalk.Exact
import TauCeti.Topology.Sheaves.Stalks.Support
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
the quotient `AlgebraicGeometry.Scheme.Modules.supportedQuotient` of `M` by its sections vanishing
on `W`. It is compared with the given local quotients by
`AlgebraicGeometry.Scheme.Modules.exists_iso_comp_eq_of_app_eq_zero_iff`, using the description
`TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.app_eq_zero_iff_forall_germ_eq_zero` of their
kernels. No finiteness or
quasi-coherence of `M` is needed.

## Main results

* `FiniteLocallyFreeSheaf.exists_epi_fixedRank_of_forall_exists_open`: the glueing theorem.
-/

public section

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

noncomputable section

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

variable {X : Scheme.{u}} [IsReduced X] {M : X.Modules} {W : X.Opens}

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
      -- `restrictAppIso` identifies the sections of `M|_V` over `U` with those of `M` over
      -- `V.ι ''ᵁ U`, and the sections of `π|_V` with those of `π`.
      have hU := ConcreteCategory.congr_hom
        (Scheme.Modules.restrictFunctor_map_app_restrictAppIso_hom V.ι π U) s
      rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hU
      rw [app_eq_zero_iff_forall_germ_eq_zero hVW q hq U s,
        ← (Q.restrictAppIso V.ι U).addCommGroupIsoToAddEquiv.map_eq_zero_iff,
        Iso.addCommGroupIsoToAddEquiv_apply, hU, hπ]
      refine ⟨fun h y hy hyW ↦ ?_, ?_⟩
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
  set Q := M.supportedQuotient W.ι
  set π := M.supportedQuotientπ W.ι
  have hπ (U : X.Opens) (s : Γ(M, U)) :
      π.app U s = 0 ↔ ∀ x (hx : x ∈ U), x ∈ W → M.presheaf.germ U x hx s = 0 := by
    rw [Scheme.Modules.supportedQuotientπ_app_eq_zero_iff,
      Scheme.Modules.mem_range_supportedKernelι_app_iff,
      TopCat.Presheaf.map_eq_zero_iff_forall_germ_eq_zero ⟨M.presheaf, M.isSheaf⟩,
      Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
    exact forall₂_congr fun x hx ↦ imp_congr_left (and_iff_left hx)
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
  · exact (Scheme.Modules.Hom.stalkₗ_bijective_of_isIso_restrictFunctor_map W.ι π
      (by simpa using hxW)).injective

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
