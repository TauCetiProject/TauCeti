/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Compactification.CartierBoundary
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
import TauCeti.AlgebraicGeometry.Compactification.LocallyConstant
import TauCeti.AlgebraicGeometry.Modules.FittingIdeal.StrictTransform
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Extension.FinitePresentation

/-!
# Compactifications to which a vector bundle extends

Let `f : X ⟶ S` be a separated morphism of finite type to a quasi-compact quasi-separated scheme and
`E` a finite locally free sheaf on `X`, whose rank may differ between the open and closed pieces of
`X`. This file proves that the compactifications of `f` to which `E` extends as a finite locally
free sheaf form an initial full subcategory of all compactifications, and that the refinements into
it can be taken strict. Boxer–Pilloni prove this over a noetherian affine base.

Let `C` be a compactification of `f`. After a strict refinement, the interior of `C` is
scheme-theoretically dense and the rank of `E` extends to a locally constant function `ρ` on the
ambient scheme (`TauCeti.Compactification.exists_strict_extend_rank`). Extend `E` to a finitely
presented module `M` on the ambient scheme, and let `I` be the ideal sheaf that is the `r`-th
Fitting ideal of `M` on `ρ⁻¹(r)`. It is of finite type and it is the unit ideal on the interior, so
the blowup of `C` along `I` is again a compactification and its map to `C` is strict. The strict
transform of `M` is finite locally free and agrees with `E` on the interior.

## Main declarations

* `TauCeti.Compactification.vectorBundleExtensionProperty`: the compactifications to which `E`
  extends as a finite locally free sheaf.
* `TauCeti.Compactification.exists_vectorBundleExtensionProperty_blowup`: if the interior of `C` is
  dense and the rank of `E` extends to the ambient scheme, `E` extends to a blowup of `C` with
  centre in the boundary.
* `TauCeti.Compactification.exists_strict_vectorBundleExtension`: every compactification with
  quasi-compact quasi-separated ambient scheme is strictly refined by one to which `E` extends.
* `TauCeti.Compactification.initial_ι_vectorBundleExtensionProperty`: over a quasi-compact
  quasi-separated base, the compactifications to which `E` extends form an initial full subcategory.

## References

* G. Boxer and V. Pilloni, *Higher Hida theory for Siegel modular forms*, Lemma 2.1.6.
* [The Stacks Project, Tag 0ESN](https://stacks.math.columbia.edu/tag/0ESN): the blowup of a
  Fitting ideal makes the strict transform locally free.
* [The Stacks Project, Tag 0G41](https://stacks.math.columbia.edu/tag/0G41): finitely presented
  extensions of a module from an open subscheme.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace TauCeti.Compactification

open Scheme.Modules TauCeti.AlgebraicGeometry

variable {X S : Scheme.{u}} {f : X ⟶ S} (E : FiniteLocallyFreeSheaf X)

variable (f) in
/-- The compactifications of `f : X ⟶ S` to which a finite locally free sheaf `E` on `X` extends as
a finite locally free sheaf. -/
def vectorBundleExtensionProperty : ObjectProperty (Compactification f) :=
  fun C ↦ ∃ F : FiniteLocallyFreeSheaf C.Xbar,
    Nonempty ((Scheme.Modules.pullback C.j).obj F.obj ≅ E.obj)

@[simp]
theorem vectorBundleExtensionProperty_iff (C : Compactification f) :
    vectorBundleExtensionProperty f E C ↔ ∃ F : FiniteLocallyFreeSheaf C.Xbar,
      Nonempty ((Scheme.Modules.pullback C.j).obj F.obj ≅ E.obj) :=
  (Iff.rfl)

/-- If `E` extends to `C`, it extends to every compactification that maps to `C`. -/
theorem vectorBundleExtensionProperty_of_hom {C D : Compactification f} (g : D ⟶ C)
    (hC : vectorBundleExtensionProperty f E C) : vectorBundleExtensionProperty f E D := by
  obtain ⟨F, ⟨e⟩⟩ := hC
  refine ⟨(FiniteLocallyFreeSheaf.pullback g.hom.h).obj F, ⟨?_⟩⟩
  rw [FiniteLocallyFreeSheaf.pullback_obj_obj]
  exact (pullbackComp D.j g.hom.h).app F.obj ≪≫ (pullbackCongr g.hom.ι_h).app F.obj ≪≫ e

instance : (vectorBundleExtensionProperty f E).IsClosedUnderIsomorphisms where
  of_iso e := vectorBundleExtensionProperty_of_hom E e.inv

/-- Every finite locally free sheaf extends to the identity compactification of a proper
morphism. -/
theorem vectorBundleExtensionProperty_identity [IsProper f] :
    vectorBundleExtensionProperty f E (identity f) :=
  ⟨E, ⟨(pullbackId X).app E.obj⟩⟩

/-- **A vector bundle extends after a blowup with centre in the boundary.** Let `C` be a
compactification of `f : X ⟶ S` with scheme-theoretically dense interior and quasi-compact
quasi-separated ambient scheme, and suppose that the rank of `E` extends to a locally constant
function `ρ` on the ambient scheme. Then there is an ideal sheaf `I` of finite type on the ambient
scheme that is the unit ideal on the interior and such that `E` extends to the blowup of `C` along
`I` as a finite locally free sheaf. One can take for `I` the ideal sheaf that is, on `ρ⁻¹(r)`, the
`r`-th Fitting ideal of a finitely presented extension of `E`. -/
theorem exists_vectorBundleExtensionProperty_blowup (C : Compactification f)
    [IsSchemeTheoreticallyDominant C.j] [CompactSpace C.Xbar] [QuasiSeparatedSpace C.Xbar]
    (ρ : LocallyConstant C.Xbar ℕ) (hρ : ∀ x, ρ (C.j x) = E.rank x) :
    ∃ (I : C.Xbar.IdealSheafData) (hI : (I.comap C.j).IsEffectiveCartier)
      (hfg : ∀ U : C.Xbar.affineOpens, (I.ideal U).FG),
      I.comap C.j = ⊤ ∧ vectorBundleExtensionProperty f E (C.blowup I hI hfg) := by
  -- Extend `E` to a finitely presented module `M` on the ambient scheme.
  obtain ⟨M, hMfp, ⟨e⟩⟩ := exists_isFinitePresentation_restrict_iso C.j E.obj
  have hM (U : C.Xbar.affineOpens) : Module.Finite Γ(C.Xbar, U) Γ(M, U) :=
    M.finite_sections_of_isAffineOpen U.val U.property
  let e' : (Scheme.Modules.pullback C.j).obj M ≅ E.obj :=
    ((restrictFunctorIsoPullback C.j).app M).symm ≪≫ e
  have h : isFiniteLocallyFree X ((Scheme.Modules.pullback C.j).obj M) :=
    (isFiniteLocallyFree X).prop_of_iso e'.symm E.property
  have hrank (x : X) : FiniteLocallyFreeSheaf.rank ⟨_, h⟩ x = ρ (C.j x) := by
    rw [FiniteLocallyFreeSheaf.rank_eq_of_iso (F := E) e', hρ]
  -- The ideal sheaf given by `Fitt_r(M)` on `ρ⁻¹(r)` is the unit ideal on the interior.
  let I := Scheme.IdealSheafData.piecewise ρ (M.fittingIdeal hM)
  have htop : I.comap C.j = ⊤ :=
    (M.comap_piecewise_fittingIdeal_eq_top_iff hM ρ C.j h).2 fun x ↦ (hrank x).le
  have hI : (I.comap C.j).IsEffectiveCartier :=
    htop ▸ Scheme.IdealSheafData.isEffectiveCartier_top X
  obtain ⟨h', -⟩ := M.exists_isFiniteLocallyFree_supportedQuotient_blowup_piecewise_fittingIdeal
    hM ρ C.j h fun x ↦ (hrank x).ge
  refine ⟨I, hI, Scheme.IdealSheafData.fg_ideal_piecewise ρ _ fun r ↦ M.fittingIdeal_ideal_fg hM r,
    htop, ⟨_, h'⟩, ⟨?_⟩⟩
  -- So the strict transform of `M` agrees with `M` on the interior.
  have hj : I.blowupLift C.j hI ≫ I.blowupToBase = C.j := I.blowupLift_blowupToBase C.j hI
  have := ((Scheme.Modules.pullback I.blowupToBase).obj M).isIso_pullback_map_supportedQuotientπ
    (Scheme.Opens.ι (I.blowupToBase ⁻¹ᵁ I.support.compl)) (I.blowupLift C.j hI) (by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨x, rfl⟩
      rw [SetLike.mem_coe, Scheme.Hom.mem_preimage, ← Scheme.Hom.comp_apply, hj]
      exact ((Scheme.IdealSheafData.comap_eq_top_iff I C.j).1 htop).ge (Set.mem_univ x))
  exact (asIso ((Scheme.Modules.pullback (I.blowupLift C.j hI)).map
    (((Scheme.Modules.pullback I.blowupToBase).obj M).supportedQuotientπ _))).symm ≪≫
      (pullbackComp (I.blowupLift C.j hI) I.blowupToBase).app M ≪≫
        (pullbackCongr hj).app M ≪≫ e'

/-- **Compactifications to which a vector bundle extends are cofinal.** Let `E` be a finite locally
free sheaf on `X`, whose rank may vary. Every compactification of `f : X ⟶ S` with quasi-compact
quasi-separated ambient scheme is strictly refined by one to which `E` extends as a finite locally
free sheaf. -/
theorem exists_strict_vectorBundleExtension (C : Compactification f)
    [CompactSpace C.Xbar] [QuasiSeparatedSpace C.Xbar] :
    ∃ (D : Compactification f) (g : D ⟶ C), strict f g ∧ vectorBundleExtensionProperty f E D := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace C.j
  obtain ⟨C', g, ρ, hg, hρ⟩ := exists_strict_extend_rank C E
  have : IsProper g.hom.h := Hom.proper g
  have := QuasiCompact.compactSpace_of_compactSpace g.hom.h
  have := quasiSeparatedSpace_of_quasiSeparated g.hom.h
  obtain ⟨I, hI, hfg, -, hD⟩ := exists_vectorBundleExtensionProperty_blowup E C'.obj ρ hρ
  exact ⟨_, C'.obj.blowupHom I hI hfg ≫ g,
    (strict f).comp_mem _ _ (C'.obj.strict_blowupHom I hI hfg) hg, hD⟩

/-- **Compactifications to which a vector bundle extends form an initial subcategory.** Over a
quasi-compact quasi-separated base, the inclusion of the full subcategory of compactifications to
which `E` extends as a finite locally free sheaf is an initial functor. -/
instance initial_ι_vectorBundleExtensionProperty [CompactSpace S] [QuasiSeparatedSpace S] :
    (vectorBundleExtensionProperty f E).ι.Initial :=
  Functor.initial_of_exists_of_isCofiltered_of_fullyFaithful _ fun C ↦ by
    have := QuasiCompact.compactSpace_of_compactSpace C.p
    have := quasiSeparatedSpace_of_quasiSeparated C.p
    obtain ⟨D, g, -, hD⟩ := exists_strict_vectorBundleExtension E C
    exact ⟨⟨D, hD⟩, ⟨g⟩⟩

end TauCeti.Compactification
