/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Fiber.BaseChange
public import TauCeti.AlgebraicGeometry.Modules.BaseStalk
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.AlgebraicGeometry.Modules.Restriction.FinitePresentation
import TauCeti.AlgebraicGeometry.Modules.Restriction.Stalk
import TauCeti.AlgebraicGeometry.Restrict

/-!
# Restricting a family of sheaves to an affine open of the base

Let `f : X ⟶ S` be a morphism of schemes, `M` a sheaf of modules on `X` and `U` an affine open of
`S`. Through `f ∣_ U` and `U ≅ Spec Γ(S, U)`, the preimage `f⁻¹ U` is a scheme over
`Spec Γ(S, U)`, and the restriction of `M` to `f⁻¹ U` is a family of sheaves over the ring
`Γ(S, U)`. This file shows that this restriction inherits the hypotheses of the theorems on
cohomology over a ring, so that statements over a general base reduce to those over an affine one.

* If the stalks of `M` are flat over the local rings of `S`, the stalks of the restriction are flat
  over `Γ(S, U)` (`AlgebraicGeometry.Scheme.Hom.flat_stalk_restrict_of_isAffineOpen`).
* The fibres of `f⁻¹ U ⟶ Spec Γ(S, U)` are those of `f` over the corresponding points of `U`, so
  the fibre cohomology finranks agree
  (`AlgebraicGeometry.Scheme.Hom.fiberCohomologyFinrank_restrict_of_isAffineOpen`) and the fibre
  cohomology vanishes at the same points
  (`AlgebraicGeometry.Scheme.Hom.subsingleton_cohomology_fiber_restrict_iff_of_isAffineOpen`).
  Read on the concrete fibres over the primes `p` of `Γ(S, U)`, the base changes along
  `Spec κ(p) ⟶ Spec Γ(S, U)` used by the theorems over a ring, these are
  `fiberCohomologyFinrank_eq_finrank_cohomology_restrict_of_isAffineOpen` and
  `subsingleton_cohomology_fiber_iff_cohomology_restrict_of_isAffineOpen`, in the namespace
  `AlgebraicGeometry.Scheme.Hom`.
* If `f` is proper, `S` is locally Noetherian and `M` is coherent, the cohomology of the
  restriction is finitely generated over `Γ(S, U)`
  (`AlgebraicGeometry.Scheme.Hom.finite_cohomology_restrict_of_isAffineOpen`).
* The preimage `f⁻¹ U` is quasi-compact when `f` is
  (`AlgebraicGeometry.Scheme.Hom.compactSpace_preimage_of_isCompact`) and separated when `f` is
  (`AlgebraicGeometry.Scheme.Hom.isSeparated_preimage`), as the theorems over a ring require of
  the total space.
-/

public section

noncomputable section

open CategoryTheory Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} (f : X ⟶ S) {U : S.Opens} (hU : IsAffineOpen U)

/-- The restriction of `f` over an affine open `U` of `S`, as a morphism to `Spec Γ(S, U)`. -/
private abbrev chart : (f ⁻¹ᵁ U).toScheme ⟶ Spec (.of Γ(S, U)) :=
  f ∣_ U ≫ hU.isoSpec.hom

/-- Through the chart of `f` over an affine open `U`, an element of `Γ(S, U)` maps to the local ring
of `f⁻¹ U` at `y` as its germ at `f y`, pulled back along the stalk maps of `f` and of the
inclusion `f⁻¹ U ⟶ X`. -/
private lemma baseRingToStalk_chart (y : (f ⁻¹ᵁ U).toScheme) :
    letI : (f ⁻¹ᵁ U).toScheme.Over (Spec (.of Γ(S, U))) := ⟨chart f hU⟩
    Scheme.baseRingToStalk Γ(S, U) (f ⁻¹ᵁ U).toScheme y =
      (S.presheaf.germ U (f ((f ⁻¹ᵁ U).ι y)) y.property ≫ f.stalkMap ((f ⁻¹ᵁ U).ι y) ≫
        (f ⁻¹ᵁ U).ι.stalkMap y).hom := by
  -- Both sides are germs at `y`: compare them through the restriction `f ∣_ U` and `U ⊆ S`.
  have hU' (z : U.toScheme) (hz : U.ι z ∈ U) :
      U.topIso.inv ≫ U.toScheme.presheaf.germ ⊤ z (TopologicalSpace.Opens.mem_top z) =
        S.presheaf.germ U (U.ι z) hz ≫ U.ι.stalkMap z := by
    refine Eq.trans ?_ (U.ι.germ_stalkMap U z hz).symm
    rw [← U.toScheme.presheaf.germ_res (homOfLE (le_top : U.ι ⁻¹ᵁ U ≤ ⊤)) z hz,
      ← Category.assoc]
    congr 1
    exact (S.presheaf.map_comp _ _).symm.trans (congrArg S.presheaf.map (Subsingleton.elim _ _))
  have key : ∀ (g : (f ⁻¹ᵁ U).toScheme ⟶ S) (h : g y ∈ U), g = (f ⁻¹ᵁ U).ι ≫ f →
      S.presheaf.germ U (g y) h ≫ g.stalkMap y =
        S.presheaf.germ U (f ((f ⁻¹ᵁ U).ι y)) y.property ≫ f.stalkMap ((f ⁻¹ᵁ U).ι y) ≫
          (f ⁻¹ᵁ U).ι.stalkMap y := by
    rintro _ _ rfl
    rw [Scheme.Hom.stalkMap_comp]
    -- The points `((f ⁻¹ᵁ U).ι ≫ f) y` and `f ((f ⁻¹ᵁ U).ι y)` agree by definition.
    rfl
  have h : (f ∣_ U).appTop ≫
      (f ⁻¹ᵁ U).toScheme.presheaf.germ ⊤ y (TopologicalSpace.Opens.mem_top y) =
        U.toScheme.presheaf.germ ⊤ ((f ∣_ U) y) (TopologicalSpace.Opens.mem_top _) ≫
          (f ∣_ U).stalkMap y :=
    ((f ∣_ U).germ_stalkMap ⊤ y (TopologicalSpace.Opens.mem_top _)).symm
  have hmor : (Scheme.ΓSpecIso (.of Γ(S, U))).inv ≫ (chart f hU).appTop ≫
      (f ⁻¹ᵁ U).toScheme.presheaf.germ ⊤ y (TopologicalSpace.Opens.mem_top y) =
        S.presheaf.germ U (f ((f ⁻¹ᵁ U).ι y)) y.property ≫ f.stalkMap ((f ⁻¹ᵁ U).ι y) ≫
          (f ⁻¹ᵁ U).ι.stalkMap y := by
    rw [Scheme.Hom.comp_appTop, hU.isoSpec_hom_appTop]
    simp only [Category.assoc]
    rw [show (Scheme.ΓSpecIso (.of Γ(S, U))).inv ≫ (Scheme.ΓSpecIso Γ(S, U)).hom ≫ _ = _ from
        Iso.inv_hom_id_assoc _ _, h, reassoc_of% hU' _ ((f ∣_ U) y).property,
      ← Scheme.Hom.stalkMap_comp]
    exact key _ _ (morphismRestrict_ι f U)
  -- The base-ring map is the pullback to global sections followed by the germ at `y`.
  ext a
  rw [Scheme.baseRingToStalk_apply, Scheme.Modules.baseRingToGlobalSections_apply]
  exact ConcreteCategory.congr_hom hmor a

include hU in
/-- Over an affine open `U`, if the stalks of `M` are flat over the local rings of `S`, then the
stalks of the restriction of `M` to `f⁻¹ U` are flat over `Γ(S, U)`, for the structure of a scheme
over `Spec Γ(S, U)` given by `f ∣_ U` and `U ≅ Spec Γ(S, U)`. -/
theorem flat_stalk_restrict_of_isAffineOpen (M : X.Modules)
    (hM : ∀ x : X, letI := Module.compHom (M.presheaf.stalk x) (f.stalkMap x).hom
      Module.Flat (S.presheaf.stalk (f x)) (M.presheaf.stalk x))
    (y : (f ⁻¹ᵁ U).toScheme) :
    letI : (f ⁻¹ᵁ U).toScheme.Over (Spec (.of Γ(S, U))) := ⟨f ∣_ U ≫ hU.isoSpec.hom⟩
    Module.Flat Γ(S, U) ((M.restrict (f ⁻¹ᵁ U).ι).presheaf.stalk y) := by
  let _ : (f ⁻¹ᵁ U).toScheme.Over (Spec (.of Γ(S, U))) := ⟨chart f hU⟩
  let x := (f ⁻¹ᵁ U).ι y
  let s : U := ⟨f x, y.property⟩
  let _ : Module (S.presheaf.stalk s) (M.presheaf.stalk x) := Module.compHom _ (f.stalkMap x).hom
  have := hM x
  -- The localization `Γ(S, U) ⟶ 𝒪_{S, s}` is flat, so `M_x` is flat over `Γ(S, U)`.
  let _ := S.presheaf.algebra_section_stalk s
  have := hU.isLocalization_stalk s
  have : Module.Flat Γ(S, U) (S.presheaf.stalk s) :=
    IsLocalization.flat _ (hU.primeIdealOf s).asIdeal.primeCompl
  let _ : Module Γ(S, U) (M.presheaf.stalk x) :=
    Module.compHom _ (algebraMap Γ(S, U) (S.presheaf.stalk s))
  have : IsScalarTower Γ(S, U) (S.presheaf.stalk s) (M.presheaf.stalk x) :=
    IsScalarTower.of_compHom _ _ _
  have : Module.Flat Γ(S, U) (M.presheaf.stalk x) := Module.Flat.trans _ (S.presheaf.stalk s) _
  refine Module.Flat.of_linearEquiv
    { Scheme.Modules.restrictStalkAddEquiv (f ⁻¹ᵁ U).ι M y with map_smul' := fun a m ↦ ?_ }
  -- `a` acts on both stalks through the image of its germ in the local ring of `X` at `x`.
  change Scheme.Modules.restrictStalkAddEquiv _ M y (Scheme.baseRingToStalk Γ(S, U) _ y a • m) =
    f.stalkMap x (S.presheaf.germ U s s.property a) • Scheme.Modules.restrictStalkAddEquiv _ M y m
  rw [baseRingToStalk_chart]
  exact Scheme.Modules.restrictStalkAddEquiv_stalkMap_smul _ M y _ m

section QuasiCompact

variable [QuasiCompact f] [QuasiSeparated f] (M : X.Modules) [M.IsQuasicoherent]

include hU in
/-- The fibre cohomology finranks of the restriction of `M` over an affine open `U`, along
`f ∣_ U` followed by `U ≅ Spec Γ(S, U)`, are those of `M` at the corresponding points of `U`. -/
theorem fiberCohomologyFinrank_restrict_of_isAffineOpen (n : ℕ) (q : Spec (.of Γ(S, U))) :
    Scheme.Modules.fiberCohomologyFinrank (M.restrict (f ⁻¹ᵁ U).ι) (f ∣_ U ≫ hU.isoSpec.hom) n q =
      Scheme.Modules.fiberCohomologyFinrank M f n (hU.fromSpec q) := by
  rw [Scheme.Modules.fiberCohomologyFinrank_congr
    ((Scheme.Modules.restrictFunctorIsoPullback (f ⁻¹ᵁ U).ι).app M)]
  exact (hU.isPullback_morphismRestrict_isoSpec f).fiberCohomologyFinrank_baseChange M n q

include hU in
/-- The cohomology of the restriction of `M` over an affine open `U` on the fibres of
`f ∣_ U` followed by `U ≅ Spec Γ(S, U)` vanishes exactly where that of `M` vanishes on the fibres
at the corresponding points of `U`. -/
theorem subsingleton_cohomology_fiber_restrict_iff_of_isAffineOpen (n : ℕ)
    (q : Spec (.of Γ(S, U))) :
    Subsingleton (Cohomology ((Scheme.Modules.pullback ((f ∣_ U ≫ hU.isoSpec.hom).fiberι q)).obj
        (M.restrict (f ⁻¹ᵁ U).ι)) n) ↔
      Subsingleton
        (Cohomology ((Scheme.Modules.pullback (f.fiberι (hU.fromSpec q))).obj M) n) := by
  let := (chart f hU).fiberOverSpecResidueField q
  let e := Scheme.Modules.cohomologyBaseLinearEquivOfIso ((Spec (.of Γ(S, U))).residueField q)
    ((Scheme.Modules.pullback ((chart f hU).fiberι q)).mapIso
      ((Scheme.Modules.restrictFunctorIsoPullback (f ⁻¹ᵁ U).ι).app M)) n
  rw [e.toEquiv.subsingleton_congr]
  exact (hU.isPullback_morphismRestrict_isoSpec f).subsingleton_cohomology_fiber_baseChange_iff
    M n q

include hU in
/-- For a prime `p` of `Γ(S, U)`, the fibre cohomology finrank of `M` at the corresponding point of
the affine open `U` is the dimension over `κ(p)` of the cohomology of the base change of the
restriction of `M` to `f⁻¹ U` along `Spec κ(p) ⟶ Spec Γ(S, U)`, for the structure of a scheme over
`Spec Γ(S, U)` given by `f ∣_ U` and `U ≅ Spec Γ(S, U)`. -/
theorem fiberCohomologyFinrank_eq_finrank_cohomology_restrict_of_isAffineOpen (n : ℕ)
    (p : PrimeSpectrum Γ(S, U)) :
    letI : (f ⁻¹ᵁ U).toScheme.Over (Spec (.of Γ(S, U))) := ⟨f ∣_ U ≫ hU.isoSpec.hom⟩
    Scheme.Modules.fiberCohomologyFinrank M f n (hU.fromSpec p) =
      Module.finrank p.asIdeal.ResidueField
        (Cohomology ((Scheme.Modules.pullback (pullback.fst
          ((f ⁻¹ᵁ U).toScheme ↘ Spec (.of Γ(S, U)))
            (Spec.map (CommRingCat.ofHom (algebraMap Γ(S, U) p.asIdeal.ResidueField))))).obj
              (M.restrict (f ⁻¹ᵁ U).ι)) n) := by
  let _ : (f ⁻¹ᵁ U).toScheme.Over (Spec (.of Γ(S, U))) := ⟨chart f hU⟩
  have : QuasiCompact ((f ⁻¹ᵁ U).toScheme ↘ Spec (.of Γ(S, U))) :=
    inferInstanceAs (QuasiCompact (chart f hU))
  have : QuasiSeparated ((f ⁻¹ᵁ U).toScheme ↘ Spec (.of Γ(S, U))) :=
    inferInstanceAs (QuasiSeparated (chart f hU))
  rw [← fiberCohomologyFinrank_restrict_of_isAffineOpen f hU M n p]
  exact Scheme.Modules.fiberCohomologyFinrank_eq_finrank_cohomology_pullback _ p n

include hU in
/-- For a prime `p` of `Γ(S, U)`, the cohomology of `M` vanishes on the fibre of `f` at the
corresponding point of the affine open `U` exactly when that of the base change of the restriction
of `M` to `f⁻¹ U` along `Spec κ(p) ⟶ Spec Γ(S, U)` vanishes, for the structure of a scheme over
`Spec Γ(S, U)` given by `f ∣_ U` and `U ≅ Spec Γ(S, U)`. -/
theorem subsingleton_cohomology_fiber_iff_cohomology_restrict_of_isAffineOpen (n : ℕ)
    (p : PrimeSpectrum Γ(S, U)) :
    letI : (f ⁻¹ᵁ U).toScheme.Over (Spec (.of Γ(S, U))) := ⟨f ∣_ U ≫ hU.isoSpec.hom⟩
    Subsingleton (Cohomology ((Scheme.Modules.pullback (f.fiberι (hU.fromSpec p))).obj M) n) ↔
      Subsingleton (Cohomology ((Scheme.Modules.pullback (pullback.fst
        ((f ⁻¹ᵁ U).toScheme ↘ Spec (.of Γ(S, U)))
          (Spec.map (CommRingCat.ofHom (algebraMap Γ(S, U) p.asIdeal.ResidueField))))).obj
            (M.restrict (f ⁻¹ᵁ U).ι)) n) := by
  let _ : (f ⁻¹ᵁ U).toScheme.Over (Spec (.of Γ(S, U))) := ⟨chart f hU⟩
  have : QuasiCompact ((f ⁻¹ᵁ U).toScheme ↘ Spec (.of Γ(S, U))) :=
    inferInstanceAs (QuasiCompact (chart f hU))
  have : QuasiSeparated ((f ⁻¹ᵁ U).toScheme ↘ Spec (.of Γ(S, U))) :=
    inferInstanceAs (QuasiSeparated (chart f hU))
  rw [← subsingleton_cohomology_fiber_restrict_iff_of_isAffineOpen f hU M n p]
  exact Scheme.Modules.subsingleton_cohomology_fiber_iff_cohomology_pullback _ p n

end QuasiCompact

/-- Over a quasi-compact open `V` of `S`, for instance an affine one, the preimage `f⁻¹ V` is
quasi-compact when `f` is. -/
theorem compactSpace_preimage_of_isCompact [QuasiCompact f] {V : S.Opens}
    (hV : IsCompact (V : Set S)) : CompactSpace (f ⁻¹ᵁ V) :=
  isCompact_iff_compactSpace.1 (f.isCompact_preimage hV)

/-- Over an open `V` of `S` that is a separated scheme, for instance an affine one, the preimage
`f⁻¹ V` is a separated scheme when `f` is separated. -/
theorem isSeparated_preimage [IsSeparated f] (V : S.Opens) [V.toScheme.IsSeparated] :
    (f ⁻¹ᵁ V).toScheme.IsSeparated :=
  ⟨by rw [← terminal.comp_from (f ∣_ V)]; infer_instance⟩

include hU in
/-- Over an affine open `U` of a locally Noetherian scheme `S`, the cohomology of the restriction
of a coherent sheaf `M` to `f⁻¹ U` is a finitely generated `Γ(S, U)`-module when `f` is proper, for
the structure of a scheme over `Spec Γ(S, U)` given by `f ∣_ U` and `U ≅ Spec Γ(S, U)`. -/
theorem finite_cohomology_restrict_of_isAffineOpen [IsProper f] [IsLocallyNoetherian S]
    (M : X.Modules) [M.IsFinitePresentation] (n : ℕ) :
    letI : (f ⁻¹ᵁ U).toScheme.Over (Spec (.of Γ(S, U))) := ⟨f ∣_ U ≫ hU.isoSpec.hom⟩
    Module.Finite Γ(S, U) (Cohomology (M.restrict (f ⁻¹ᵁ U).ι) n) := by
  let _ : (f ⁻¹ᵁ U).toScheme.Over (Spec (.of Γ(S, U))) := ⟨chart f hU⟩
  have : IsProper ((f ⁻¹ᵁ U).toScheme ↘ Spec (.of Γ(S, U))) :=
    MorphismProperty.of_isPullback (hU.isPullback_morphismRestrict_isoSpec f) inferInstance
  have : (M.restrict (f ⁻¹ᵁ U).ι).IsFinitePresentation :=
    inferInstanceAs (M.restrict (f ⁻¹ᵁ U).ι).IsFinitePresentation
  have : IsNoetherianRing Γ(S, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  exact Scheme.Modules.finite_cohomology_of_isProper Γ(S, U) _ n

end AlgebraicGeometry.Scheme.Hom
