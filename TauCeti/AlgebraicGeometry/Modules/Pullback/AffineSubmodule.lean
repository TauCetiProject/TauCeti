/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Affine.Submodule

import Mathlib.CategoryTheory.Abelian.DiagramLemmas.Four
import TauCeti.Algebra.Category.ModuleCat.Sheaf.OpensBasis
import TauCeti.Algebra.Homology.ShortComplex.Exact
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
import TauCeti.AlgebraicGeometry.Modules.Pullback.RightExact
import TauCeti.AlgebraicGeometry.Modules.Sheaf
import TauCeti.LinearAlgebra.Span.Basic

/-!
# Pullback of quasi-coherent submodules and their quotients

Let `g : Y ⟶ X` be a morphism of schemes, let `N` be a quasi-coherent submodule of a
quasi-coherent module `M` on `X`, and let `φ : g^* M ⟶ M'` be a morphism to a quasi-coherent
module on `Y`. A submodule `N'` of `M'` is the pullback of `N` along `φ` if it is the image of
`g^* N ⟶ g^* M ⟶ M'`
(`AlgebraicGeometry.Scheme.Modules.AffineSubmoduleData.IsPullbackAlong`). It suffices that
over affine opens `V ≤ g ⁻¹ᵁ U` the submodule `N'(V)` is spanned by the images of the elements
of `N(U)` (`IsPullbackAlong.of_forall_submodule_eq_span`), and this always holds for a pullback
(`IsPullbackAlong.submodule_eq_span`). In terms of affine ranges, `N'` is the pullback of `N`
exactly when it is the affine range of `g^* N ⟶ M'` (`IsPullbackAlong.iff_affineRange_eq`).

When `φ` is an isomorphism this gives `g^* (M / N) ≅ M' / N'`, compatibly with the projections
from `g^* M` and `M'` (`IsPullbackAlong.quotientIso`). No flatness is needed, since pullback is
right exact. Conversely, if the quotients correspond under pullback, then so do the submodules
(`IsPullbackAlong.of_ker_appₗ_eq`). The map `g^* N ⟶ N'` (`IsPullbackAlong.sheafHom`) is always
an epimorphism, and is an isomorphism when `g^* N ⟶ g^* M ⟶ M'` is a monomorphism.

For nested submodules `U ≤ V` of `M` it follows that `g^* (V / U) ≅ V' / U'`, compatibly with
the projections from `g^* V` and `V'` (`IsPullbackAlong.subquotientIso`). Here only
`g^* V ⟶ g^* M ⟶ M'` has to be a monomorphism. When `φ` is an isomorphism this holds for example
if `g` is flat, or if `M / V` is finite locally free.

On sections over affine opens, the map `g^* N ⟶ N'` and the isomorphism `g^* (V / U) ≅ V' / U'` are
induced by `s ↦ φ (g^* s)` (`IsPullbackAlong.sheafHom_app_pullbackSectionsLE` and
`IsPullbackAlong.subquotientIso_hom_app_pullbackSectionsLE`).

Allowing `φ` to be any isomorphism lets these comparisons compose. If `M'` is `g^* M` and `M''`
is `(f ≫ g)^* M`, then the second comparison is along the canonical isomorphism
`f^* g^* M ≅ (f ≫ g)^* M`. The isomorphisms for a composite and for the identity are computed in
`IsPullbackAlong.subquotientIso_comp` and `IsPullbackAlong.subquotientIso_id`.
-/

public section

noncomputable section

open CategoryTheory Limits

namespace AlgebraicGeometry.Scheme.Modules.AffineSubmoduleData

universe u

variable {X Y Z : Scheme.{u}} {g : Y ⟶ X} {M : X.Modules} [M.IsQuasicoherent]
  {M' : Y.Modules} [M'.IsQuasicoherent]

/-- The submodule `N'` of `M'` given by `D'` is the pullback along `φ : g^* M ⟶ M'` of the
submodule `N` of `M` given by `D`: the image of `g^* N ⟶ g^* M ⟶ M'` is the kernel of the
projection `M' ⟶ M' / N'`. -/
structure IsPullbackAlong (φ : (pullback g).obj M ⟶ M') (D : M.AffineSubmoduleData)
    (D' : M'.AffineSubmoduleData) : Prop where
  /-- The image of `g^* N` in `M'` is contained in `N'`. -/
  comp_π : ((pullback g).map D.ι ≫ φ) ≫ D'.π = 0
  /-- The image of `g^* N` in `M'` contains `N'`. -/
  exact : (ShortComplex.mk ((pullback g).map D.ι ≫ φ) D'.π comp_π).Exact

namespace IsPullbackAlong

section

variable {φ : (pullback g).obj M ⟶ M'} {D U V : M.AffineSubmoduleData}
  {D' U' V' : M'.AffineSubmoduleData}

/-- A submodule is the pullback along `φ` if over all affine opens `B ≤ g ⁻¹ᵁ A` it is spanned
by the images of sections of the original submodule. -/
theorem of_forall_submodule_eq_span
    (h : ∀ (A : X.affineOpens) (B : Y.affineOpens) (hB : B.val ≤ g ⁻¹ᵁ A.val),
      D'.submodule B = Submodule.span Γ(Y, B)
        ((fun s ↦ φ.app B (g.pullbackSectionsLE M A B hB s)) '' D.submodule A)) :
    IsPullbackAlong φ D D' := by
  have hw : ((pullback g).map D.ι ≫ φ) ≫ D'.π = 0 := by
    refine pullback_hom_ext_of_isAffineOpen fun A hA t ↦ ?_
    simp only [Hom.comp_app, ConcreteCategory.comp_apply, Hom.zero_app, AddCommGrpCat.zero_apply]
    rw [g.pullbackSections_naturality, D'.π_app_eq_zero_iff, D'.mem_sections_iff]
    intro B hB
    rw [h ⟨A, hA⟩ B hB, ← Hom.naturality_apply, ← g.pullbackSectionsLE_apply]
    exact Submodule.subset_span ⟨_, D.ι_app_mem_submodule ⟨A, hA⟩ t, rfl⟩
  -- The projection is a cokernel: a morphism killing `g^* N` kills the generators of `N'`.
  refine ⟨hw, ShortComplex.exact_of_g_is_cokernel _ (CokernelCofork.IsColimit.ofπ' _ _
    fun {P} ψ hψ ↦ ⟨D'.desc ψ ?_, D'.π_desc _ _⟩)⟩
  refine TauCeti.SheafOfModules.hom_ext_of_isBasis g.isBasis_range_affineOpens_le_preimage
    fun ⟨⟨B, A⟩, hB⟩ s ↦ ?_
  -- `hom_ext_of_isBasis` compares the maps `f.val.app (op B)`, of which `f.app B` is the
  -- underlying additive map.
  change ψ.app B (D'.ι.app B s) = 0
  refine Hom.app_eq_zero_of_mem_span ψ ?_ ((h A B hB).le (D'.ι_app_mem_submodule B s))
  rintro _ ⟨t, ht, rfl⟩
  have h0 := ConcreteCategory.congr_hom (congrArg (fun ρ ↦ Hom.app ρ B) hψ)
    (g.pullbackSectionsLE D.sheaf A B hB ((D.sectionsEquiv A).symm ⟨t, ht⟩))
  simpa only [Hom.comp_app, ConcreteCategory.comp_apply, g.pullbackSectionsLE_naturality,
    ι_app_sectionsEquiv_symm_apply, Hom.zero_app, AddCommGrpCat.zero_apply] using h0

/-- Being the pullback only depends on the submodules over affine opens. -/
theorem congr {D₁ : M.AffineSubmoduleData} {D₁' : M'.AffineSubmoduleData}
    (H : IsPullbackAlong φ D D') (h : ∀ A, D₁.submodule A = D.submodule A)
    (h' : ∀ B, D₁'.submodule B = D'.submodule B) : IsPullbackAlong φ D₁ D₁' := by
  obtain rfl : D₁ = D := AffineSubmoduleData.ext (funext h)
  obtain rfl : D₁' = D' := AffineSubmoduleData.ext (funext h')
  exact H

/-- The zero submodule pulls back to the zero submodule. -/
theorem of_eq_bot (h : ∀ A, D.submodule A = ⊥) (h' : ∀ B, D'.submodule B = ⊥) :
    IsPullbackAlong φ D D' :=
  of_forall_submodule_eq_span fun A B hB ↦ by simp [h, h']

/-- Along an epimorphism `φ` the whole module pulls back to the whole module. -/
theorem of_eq_top [Epi φ] (h : ∀ A, D.submodule A = ⊤) (h' : ∀ B, D'.submodule B = ⊤) :
    IsPullbackAlong φ D D' := by
  have := D.isIso_ι_of_top h
  have := D'.isIso_ι_of_top h'
  have hz : D'.π = 0 := by rw [← cancel_epi D'.ι, D'.ι_π, comp_zero]
  have he : Epi ((pullback g).map D.ι ≫ φ) := inferInstance
  exact ⟨by rw [hz, comp_zero], (ShortComplex.exact_iff_epi _ hz).mpr he⟩

/-- If `g^* N ⟶ M'` and a morphism `j` to `M'` whose image is `N'` agree after composition with
epimorphisms onto their sources, then `N'` is the pullback of `N`. -/
private theorem of_epi_comp_eq {P Q : Y.Modules} {p : P ⟶ (pullback g).obj D.sheaf} {q : P ⟶ Q}
    {j : Q ⟶ M'} [Epi p] [Epi q] (h : p ≫ (pullback g).map D.ι ≫ φ = q ≫ j)
    (hj : j ≫ D'.π = 0) (hex : (ShortComplex.mk j D'.π hj).Exact) : IsPullbackAlong φ D D' := by
  have hq : (q ≫ j) ≫ D'.π = 0 := by rw [Category.assoc, hj, comp_zero]
  have hw : ((pullback g).map D.ι ≫ φ) ≫ D'.π = 0 := by
    rw [← cancel_epi p, comp_zero, ← Category.assoc, h, hq]
  refine ⟨hw, (ShortComplex.exact_mk_epi_comp_iff p _ _ (h ▸ hq) hw).mp ?_⟩
  simpa only [h] using (ShortComplex.exact_mk_epi_comp_iff q j _ hq hj).mpr hex

/-- An epimorphism `g^* N ⟶ N'` compatible with `φ` exhibits `N'` as the pullback of `N`. -/
theorem of_epi (e : (pullback g).obj D.sheaf ⟶ D'.sheaf) [Epi e]
    (he : e ≫ D'.ι = (pullback g).map D.ι ≫ φ) : IsPullbackAlong φ D D' :=
  of_epi_comp_eq (p := 𝟙 _) ((Category.id_comp _).trans he.symm) D'.ι_π D'.exact_ι_π

/-- Let `p : M ⟶ Q` be an epimorphism with kernel `N`, and let `p' : M' ⟶ Q'` have kernel `N'`. If
an epimorphism `φ : g^* M ⟶ M'` and a monomorphism `g^* Q ⟶ Q'`, for example an isomorphism, are
compatible with `p` and `p'`, then `N'` is the pullback of `N`. -/
theorem of_ker_appₗ_eq {Q : X.Modules} {Q' : Y.Modules} {p : M ⟶ Q} {p' : M' ⟶ Q'}
    [Epi p] [Epi φ]
    (hD : ∀ A : X.affineOpens, LinearMap.ker (p.appₗ A) = D.submodule A)
    (hD' : ∀ B : Y.affineOpens, LinearMap.ker (p'.appₗ B) = D'.submodule B)
    (e : (pullback g).obj Q ⟶ Q') [Mono e] (h : (pullback g).map p ≫ e = φ ≫ p') :
    IsPullbackAlong φ D D' := by
  have hp : D.ι ≫ p = 0 := (D.ι_comp_eq_zero_iff p).mpr fun A ↦ (hD A).ge
  have hp' : D'.ι ≫ p' = 0 := (D'.ι_comp_eq_zero_iff p').mpr fun B ↦ (hD' B).ge
  have hN := D.exact_ι_of_ker_appₗ_eq hp hD
  have hN' := D'.exact_ι_of_ker_appₗ_eq hp' hD'
  have hz : ((pullback g).map D.ι ≫ φ) ≫ p' = 0 := by
    rw [Category.assoc, ← h, ← Functor.map_comp_assoc, hp, Functor.map_zero, zero_comp]
  -- Pullback is right exact, so `φ` and `e` give a map of exact sequences. Its first component
  -- `g^* N ⟶ N'` is an epimorphism by the four lemma.
  let ψ : (ShortComplex.mk D.ι p hp).map (pullback g) ⟶ ShortComplex.mk D'.ι p' hp' :=
    { τ₁ := hN'.lift _ hz
      τ₂ := φ
      τ₃ := e
      comm₁₂ := hN'.lift_f _ hz
      comm₂₃ := h.symm }
  have : Epi (hN'.lift _ hz) := ShortComplex.epi_of_mono_of_epi_of_mono ψ
    (exact_map_pullback g hN) (inferInstanceAs (Mono D'.ι)) ‹Epi φ› ‹Mono e›
  exact of_epi _ (hN'.lift_f _ hz)

variable (H : IsPullbackAlong φ D D') (HU : IsPullbackAlong φ U U')
  (HV : IsPullbackAlong φ V V')

/-- The morphism `g^* N ⟶ N'` induced by `φ`. -/
def sheafHom : (pullback g).obj D.sheaf ⟶ D'.sheaf :=
  D'.exact_ι_π.lift ((pullback g).map D.ι ≫ φ) H.comp_π

/-- Followed by the inclusion `N' ⟶ M'`, the comparison `g^* N ⟶ N'` is the pullback
`g^* N ⟶ g^* M` of the inclusion `N ⟶ M` followed by `φ`. -/
@[reassoc (attr := simp)]
theorem sheafHom_ι : H.sheafHom ≫ D'.ι = (pullback g).map D.ι ≫ φ :=
  D'.exact_ι_π.lift_f _ _

/-- The comparison `g^* N ⟶ N'` is an epimorphism. -/
instance epi_sheafHom : Epi H.sheafHom :=
  H.exact.epi_lift_of_isLimit D'.exact_ι_π.fIsKernel

/-- The comparison `g^* N ⟶ N'` is an isomorphism if `g^* N ⟶ g^* M ⟶ M'` is a monomorphism. -/
instance isIso_sheafHom [Mono ((pullback g).map D.ι ≫ φ)] : IsIso H.sheafHom :=
  have := mono_of_mono_fac H.sheafHom_ι
  isIso_of_mono_of_epi _

/-- On sections over affine opens `B ≤ g⁻¹ A`, `sheafHom` sends the pullback of a section `s` of
`D` to the section `s'` of `D'` that is the image of the pullback of `s` under `φ`. -/
theorem sheafHom_app_pullbackSectionsLE {A : X.affineOpens} {B : Y.affineOpens}
    (hB : B.val ≤ g ⁻¹ᵁ A.val) (s : D.submodule A) (s' : D'.submodule B)
    (hs : φ.app B (g.pullbackSectionsLE M A B hB s) = s') :
    H.sheafHom.app B (g.pullbackSectionsLE D.sheaf A B hB ((D.sectionsEquiv A).symm s)) =
      (D'.sectionsEquiv B).symm s' := by
  apply D'.ι_app_injective B
  rw [ι_app_sectionsEquiv_symm_apply, ← hs, ← Hom.comp_app_apply, H.sheafHom_ι]
  rw [Hom.comp_app_apply, Scheme.Hom.pullbackSectionsLE_naturality, ι_app_sectionsEquiv_symm_apply]

/-- `N'` is the pullback of `N` exactly when it is the affine range of `g^* N ⟶ g^* M ⟶ M'`. -/
theorem iff_affineRange_eq :
    IsPullbackAlong φ D D' ↔ ((pullback g).map D.ι ≫ φ).affineRange = D' := by
  constructor
  · intro H
    ext1
    funext B
    rw [Hom.affineRange_submodule, ← H.sheafHom_ι, Hom.appₗ_comp,
      LinearMap.range_comp_of_range_eq_top, D'.range_ι_appₗ, D'.sections_eq]
    exact LinearMap.range_eq_top.mpr
      (H.sheafHom.appₗ_surjective_of_epi_of_isAffineOpen B B.property)
  · rintro rfl
    exact of_epi _ (Hom.toAffineRange_ι _)

include H in
/-- The pullback of a submodule is spanned, over affine opens `B ≤ g ⁻¹ᵁ A`, by the images of
sections of the original submodule. This is the converse of `of_forall_submodule_eq_span`. -/
theorem submodule_eq_span {A : X.affineOpens} {B : Y.affineOpens} (hB : B.val ≤ g ⁻¹ᵁ A.val) :
    D'.submodule B = Submodule.span Γ(Y, B)
      ((fun s ↦ φ.app B (g.pullbackSectionsLE M A B hB s)) '' D.submodule A) := by
  -- The range of `g^* N ⟶ M'` on sections over `B` is spanned by its values on the pulled-back
  -- sections, which span the sections of `g^* N`.
  have hspan := Submodule.span_range_eq_span_range_comp_of_span_eq_top (S := Γ(Y, B))
    (g.span_range_pullbackSectionsLE D.sheaf A.property B.property hB)
    (((pullback g).map D.ι ≫ φ).appₗ B)
  have hcomp : ((pullback g).map D.ι ≫ φ).appₗ B ∘ g.pullbackSectionsLE D.sheaf A B hB =
      (fun s ↦ φ.app B (g.pullbackSectionsLE M A B hB s)) ∘ D.ι.app A := by
    funext t
    simp only [Function.comp_apply, Hom.appₗ_apply, Hom.comp_app, ConcreteCategory.comp_apply,
      g.pullbackSectionsLE_naturality]
  rwa [← LinearMap.coe_range, ← Hom.affineRange_submodule, iff_affineRange_eq.mp H,
    Submodule.span_eq, hcomp, Set.range_comp, D.range_ι_app, D.sections_eq] at hspan

/-- **Pullback commutes with quotients.** The isomorphism `g^* (M / N) ≅ M' / N'` induced by an
isomorphism `φ : g^* M ⟶ M'`. No flatness is assumed. -/
def quotientIso [IsIso φ] : (pullback g).obj D.quotient ≅ D'.quotient :=
  CokernelCofork.mapIsoOfIsColimit (CokernelCofork.mapIsColimit _ D.isColimit (pullback g))
    H.exact.gIsCokernel (Arrow.isoMk (Iso.refl _) (asIso φ) (by simp))

/-- The isomorphism of quotients is compatible with the projections. -/
@[reassoc (attr := simp)]
theorem map_π_quotientIso_hom [IsIso φ] :
    (pullback g).map D.π ≫ H.quotientIso.hom = φ ≫ D'.π :=
  CokernelCofork.π_mapOfIsColimit _ (CokernelCofork.mapIsColimit _ D.isColimit (pullback g)) _

section Subquotient

variable (h : ∀ W, U.submodule W ≤ V.submodule W)

include HU HV h in
/-- Pullback preserves inclusions between submodules. -/
theorem submodule_le (W : Y.affineOpens) : U'.submodule W ≤ V'.submodule W := by
  have hz : U'.ι ≫ V'.π = 0 := by
    rw [← cancel_epi HU.sheafHom, comp_zero, sheafHom_ι_assoc, ← U.inclusion_ι V h,
      Functor.map_comp_assoc, ← Category.assoc ((pullback g).map V.ι), HV.comp_π, comp_zero]
  intro s hs
  have := (V'.comp_π_eq_zero_iff U'.ι).mp hz W ((U'.sectionsEquiv W).symm ⟨s, hs⟩)
  rwa [ι_app_sectionsEquiv_symm_apply] at this

/-- The comparisons are compatible with inclusions between submodules. -/
@[reassoc]
theorem map_inclusion_sheafHom :
    (pullback g).map (U.inclusion V h) ≫ HV.sheafHom =
      HU.sheafHom ≫ U'.inclusion V' (HU.submodule_le HV h) := by
  rw [← cancel_mono V'.ι, Category.assoc, Category.assoc, sheafHom_ι, inclusion_ι, sheafHom_ι,
    ← Functor.map_comp_assoc, inclusion_ι]

include HU h in
/-- For nested submodules `U ≤ V` of `M`, the submodule `U'` of `V'` is the pullback of the
submodule `U` of `V` along `g^* V ⟶ V'`. -/
theorem submoduleOf : IsPullbackAlong HV.sheafHom (U.submoduleOf V) (U'.submoduleOf V') := by
  have h' := HU.submodule_le HV h
  have hW := (U.submoduleOf V).exact_ι_π
  -- The kernel `U` of `V ⟶ V / U` maps onto the inverse image of `U` in `V`.
  let a := hW.lift (U.inclusion V h) (U.inclusion_π V h)
  have ha : a ≫ (U.submoduleOf V).ι = U.inclusion V h := hW.lift_f _ _
  have : Epi a := (U.shortExact_subquotient V h).exact.epi_lift_of_isLimit hW.fIsKernel
  -- Both images agree with that of `U'` since `g^* U ⟶ U'` is an epimorphism.
  refine of_epi_comp_eq (p := (pullback g).map a) (q := HU.sheafHom) ?_ (U'.inclusion_π V' h')
    (U'.shortExact_subquotient V' h').exact
  rw [← Functor.map_comp_assoc, ha, map_inclusion_sheafHom HU HV h]

variable [Mono ((pullback g).map V.ι ≫ φ)]

/-- **Pullback commutes with subquotients.** For nested submodules `U ≤ V` of `M`, the
isomorphism `g^* (V / U) ≅ V' / U'`. Only `g^* V ⟶ g^* M ⟶ M'` is required to be a
monomorphism. -/
def subquotientIso : (pullback g).obj (U.submoduleOf V).quotient ≅ (U'.submoduleOf V').quotient :=
  (HU.submoduleOf HV h).quotientIso

/-- The isomorphism of subquotients is compatible with the projections from `g^* V` and `V'`. -/
@[reassoc (attr := simp)]
theorem map_π_subquotientIso_hom :
    (pullback g).map (U.submoduleOf V).π ≫ (HU.subquotientIso HV h).hom =
      HV.sheafHom ≫ (U'.submoduleOf V').π :=
  (HU.submoduleOf HV h).map_π_quotientIso_hom

/-- Let `U ≤ V` be nested submodules of `M` such that `g^* V ⟶ g^* M ⟶ M'` is a monomorphism. On
sections over affine opens `B ≤ g⁻¹ A`, the isomorphism `g^* (V / U) ≅ V' / U'` sends the pullback
of the class of a section `s` of `V` to the class of the image `s'` of the pullback of `s`
under `φ`. -/
theorem subquotientIso_hom_app_pullbackSectionsLE {A : X.affineOpens} {B : Y.affineOpens}
    (hB : B.val ≤ g ⁻¹ᵁ A.val) (s : V.submodule A) (s' : V'.submodule B)
    (hs : φ.app B (g.pullbackSectionsLE M A B hB s) = s') :
    (HU.subquotientIso HV h).hom.app B (g.pullbackSectionsLE (U.submoduleOf V).quotient A B hB
        ((U.submoduleOf V).π.app A ((V.sectionsEquiv A).symm s))) =
      (U'.submoduleOf V').π.app B ((V'.sectionsEquiv B).symm s') := by
  rw [← Scheme.Hom.pullbackSectionsLE_naturality, ← Hom.comp_app_apply,
    HU.map_π_subquotientIso_hom HV h]
  rw [Hom.comp_app_apply, HV.sheafHom_app_pullbackSectionsLE hB s s' hs]

end Subquotient

end

/-! ### Identity -/

section Id

variable (D : M.AffineSubmoduleData)

/-- Each submodule is its own pullback along the identity. -/
theorem id : IsPullbackAlong (M' := M) ((pullbackId X).hom.app M) D D :=
  of_epi ((pullbackId X).hom.app D.sheaf) ((pullbackId X).hom.naturality D.ι).symm

/-- Along the identity, the comparison of submodules is the canonical isomorphism. -/
@[simp]
theorem sheafHom_id : (IsPullbackAlong.id D).sheafHom = (pullbackId X).hom.app D.sheaf := by
  rw [← cancel_mono D.ι, sheafHom_ι]
  exact (pullbackId X).hom.naturality D.ι

/-- Along the identity, the comparison of quotients is the canonical isomorphism. -/
@[simp]
theorem quotientIso_id : (IsPullbackAlong.id D).quotientIso = (pullbackId X).app D.quotient := by
  ext1
  rw [← cancel_epi ((pullback (𝟙 X)).map D.π), map_π_quotientIso_hom]
  exact ((pullbackId X).hom.naturality D.π).symm

/-- Along the identity, the comparison of subquotients is the canonical isomorphism. -/
@[simp]
theorem subquotientIso_id {U V : M.AffineSubmoduleData}
    (h : ∀ W, U.submodule W ≤ V.submodule W) :
    (IsPullbackAlong.id U).subquotientIso (IsPullbackAlong.id V) h =
      (pullbackId X).app (U.submoduleOf V).quotient := by
  -- The subquotient is a quotient of `V`, along a comparison equal to the canonical isomorphism.
  have key {ρ : (pullback (𝟙 X)).obj V.sheaf ⟶ V.sheaf} [IsIso ρ]
      (hρ : ρ = (pullbackId X).hom.app V.sheaf)
      (H : IsPullbackAlong ρ (U.submoduleOf V) (U.submoduleOf V)) :
      H.quotientIso = (pullbackId X).app (U.submoduleOf V).quotient := by
    subst hρ
    exact quotientIso_id _
  exact key (sheafHom_id V) _

end Id

/-! ### Composition -/

section Comp

variable {f : Z ⟶ Y} {N : Z.Modules} [N.IsQuasicoherent] {φ : (pullback g).obj M ⟶ M'}
  {ψ : (pullback f).obj M' ⟶ N} {χ : (pullback (f ≫ g)).obj M ⟶ N}
  {D U V : M.AffineSubmoduleData} {D' U' V' : M'.AffineSubmoduleData}
  {E U₂ V₂ : N.AffineSubmoduleData}

variable (hχ : (pullbackComp f g).hom.app M ≫ χ = (pullback f).map φ ≫ ψ)
include hχ

omit [N.IsQuasicoherent] in
/-- The two routes from `f^* g^* N` to the target agree. -/
private theorem map_sheafHom_map_ι (H : IsPullbackAlong φ D D') :
    (pullback f).map H.sheafHom ≫ (pullback f).map D'.ι ≫ ψ =
      (pullbackComp f g).hom.app D.sheaf ≫ (pullback (f ≫ g)).map D.ι ≫ χ := by
  rw [← NatTrans.naturality_assoc, hχ, Functor.comp_map, ← Functor.map_comp_assoc,
    ← Functor.map_comp_assoc, sheafHom_ι]

/-- The pullback of a pullback is the pullback along the composite. -/
theorem comp (H : IsPullbackAlong φ D D') (K : IsPullbackAlong ψ D' E) :
    IsPullbackAlong χ D E :=
  of_epi ((pullbackComp f g).inv.app D.sheaf ≫ (pullback f).map H.sheafHom ≫ K.sheafHom) (by
    rw [← cancel_epi ((pullbackComp f g).hom.app D.sheaf), Category.assoc, Category.assoc,
      Iso.hom_inv_id_app_assoc, sheafHom_ι, map_sheafHom_map_ι hχ H])

/-- If a submodule has pullback `N'` along `g`, then its pullback along `f ≫ g` is also the
pullback of `N'` along `f`. -/
theorem of_comp (H : IsPullbackAlong φ D D') (L : IsPullbackAlong χ D E) :
    IsPullbackAlong ψ D' E :=
  -- Both images agree with that of `(f ≫ g)^* N`.
  of_epi_comp_eq (map_sheafHom_map_ι hχ H) L.comp_π L.exact

/-- The comparisons of submodules compose. -/
@[reassoc]
theorem sheafHom_comp (H : IsPullbackAlong φ D D') (K : IsPullbackAlong ψ D' E) :
    (pullbackComp f g).hom.app D.sheaf ≫ (H.comp hχ K).sheafHom =
      (pullback f).map H.sheafHom ≫ K.sheafHom := by
  rw [← cancel_mono E.ι, Category.assoc, Category.assoc, sheafHom_ι, sheafHom_ι,
    map_sheafHom_map_ι hχ H]

omit [N.IsQuasicoherent] in
/-- If `g^* N ⟶ M'` and `f^* N' ⟶ M''` are monomorphisms, then so is `(f ≫ g)^* N ⟶ M''`. -/
theorem mono_map_ι_comp (H : IsPullbackAlong φ D D') [Mono ((pullback g).map D.ι ≫ φ)]
    [Mono ((pullback f).map D'.ι ≫ ψ)] : Mono ((pullback (f ≫ g)).map D.ι ≫ χ) := by
  rw [← mono_comp_iff_of_isIso ((pullbackComp f g).hom.app D.sheaf), ← map_sheafHom_map_ι hχ H]
  infer_instance

/-- The isomorphisms of quotients compose. Since `φ` and `ψ` are isomorphisms, so is `χ`. -/
@[reassoc]
theorem quotientIso_comp [IsIso φ] [IsIso ψ] (H : IsPullbackAlong φ D D')
    (K : IsPullbackAlong ψ D' E) :
    haveI : IsIso χ := IsIso.of_isIso_fac_left hχ
    (pullbackComp f g).hom.app D.quotient ≫ (H.comp hχ K).quotientIso.hom =
      (pullback f).map H.quotientIso.hom ≫ K.quotientIso.hom := by
  have : IsIso χ := IsIso.of_isIso_fac_left hχ
  rw [← cancel_epi ((pullback g ⋙ pullback f).map D.π), NatTrans.naturality_assoc,
    map_π_quotientIso_hom, reassoc_of% hχ, Functor.comp_map, ← Functor.map_comp_assoc,
    map_π_quotientIso_hom, Functor.map_comp_assoc, map_π_quotientIso_hom]

/-- The isomorphisms of subquotients compose. The monomorphism needed for the composite follows
from the other two (`mono_map_ι_comp`). -/
@[reassoc]
theorem subquotientIso_comp (HU : IsPullbackAlong φ U U') (HV : IsPullbackAlong φ V V')
    (KU : IsPullbackAlong ψ U' U₂) (KV : IsPullbackAlong ψ V' V₂)
    (h : ∀ W, U.submodule W ≤ V.submodule W) [Mono ((pullback g).map V.ι ≫ φ)]
    [Mono ((pullback f).map V'.ι ≫ ψ)] :
    haveI := mono_map_ι_comp hχ HV
    (pullbackComp f g).hom.app (U.submoduleOf V).quotient ≫
        ((HU.comp hχ KU).subquotientIso (HV.comp hχ KV) h).hom =
      (pullback f).map (HU.subquotientIso HV h).hom ≫
        (KU.subquotientIso KV (HU.submodule_le HV h)).hom :=
  quotientIso_comp (sheafHom_comp hχ HV KV) (HU.submoduleOf HV h)
    (KU.submoduleOf KV (HU.submodule_le HV h))

end Comp

end IsPullbackAlong

end AlgebraicGeometry.Scheme.Modules.AffineSubmoduleData
