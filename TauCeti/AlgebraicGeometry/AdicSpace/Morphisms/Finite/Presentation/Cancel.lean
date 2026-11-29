/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Morphisms.Finite.Presentation.Chart

import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.Affinoid.Complete.Chart
import TauCeti.RingTheory.Huber.NoetherianType.TopologicallyFiniteType

/-!
# Cancellation and open restriction for morphisms locally of finite presentation

Proves `LocallyOfFinitePresentation.of_comp` (Huber 1996, Proposition 1.6.7(iii); Stacks Project,
Tag 02FV), `LocallyOfFinitePresentation.restrict`, and source open-cover descent.

## Main results

* `TauCeti.AdicSpace.LocallyOfFinitePresentation.of_comp`, `.restrict`
* `TauCeti.AdicSpace.locallyOfFinitePresentation_iff_of_iSup_eq_top_source`

## References

* R. Huber, *Étale cohomology of rigid analytic varieties and adic spaces* (1996),
  Proposition 1.6.7(iii).
* The Stacks Project, [Tag 02FV](https://stacks.math.columbia.edu/tag/02FV).
-/

public section

open CategoryTheory TopologicalSpace Topology

namespace TauCeti.AdicSpace

open Huber PreAdicSpace ValuationSpectrum CompleteAffinoidOpen

universe u

variable {X Y Z : AdicSpace.{u}}

/-- **Right-cancellation of `LocallyOfFinitePresentation` along `LocallyOfFiniteType`**
(Huber 1996, Proposition 1.6.7(iii); Stacks Project, Tag 02FV). -/
theorem LocallyOfFinitePresentation.of_comp {f : X ⟶ Y} {g : Y ⟶ Z}
    (hfg : LocallyOfFinitePresentation (f ≫ g)) (hg : LocallyOfFiniteType g) :
    LocallyOfFinitePresentation f := (locallyOfFinitePresentation_iff f).mpr fun x ↦ by
  obtain ⟨CZ, CX₀, _, χ, hχ, hχ_fp, c₀₀, hc₀₀, hsq_fg⟩ :=
    (locallyOfFinitePresentationAt_iff_exists_openImmersion_chart (f ≫ g) x).mp
      ((locallyOfFinitePresentation_iff (f ≫ g)).mp hfg x)
  obtain ⟨TA, sA, hTA, -, CY, ψ, hψ, b₀, hb₀, hsq_g⟩ :=
    hg.exists_openImmersion_over_rationalLocalization CZ (f.hom.base x)
      (CZ.pairComap_comp_hom_base_comp CX₀ χ (f := f.hom) (g := g.hom) hsq_fg hc₀₀)
  let ψ₀ := ψ.comp (CZ.rationalLocalizationHom TA sA hTA)
  have hψ₀_tft := hψ.comp (isTopologicallyFiniteType_toRationalLocalizationHom
    CZ.pairOfDefinition CZ.le_plus CZ.isSheaf CZ.hom TA sA hTA)
  have : IsHuberStandard CY.Ring :=
    .of_isTopologicallyFiniteType hψ₀_tft.isTopologicallyFiniteType_toRingHom
  obtain ⟨TC, sC, hTC, φ, c₁, hc₁, hsq_f, hφψ₀⟩ := exists_rationalLocalization_lift_sq CZ CY CX₀
    ψ₀ χ hb₀ hc₀₀ ((CZ.pairComap_comp_rationalLocalizationHom_comp_hom CY ψ).trans hsq_g) hsq_fg
  obtain ⟨hφ_tft, hφ_fp⟩ :=
    isTopologicallyFiniteType_and_finitePresentation_of_comp_rationalLocalization
      hψ₀_tft hχ hχ_fp hφψ₀
  exact (locallyOfFinitePresentationAt_iff_exists_openImmersion_chart f x).mpr
    ⟨CY, CX₀.rationalLocalization TC sC hTC, inferInstance, φ, hφ_tft, hφ_fp, c₁, hc₁, hsq_f⟩

/-- **Restriction of `LocallyOfFinitePresentation` along open immersions**: if `g ≫ iV = iU ≫ f`
with `iU`, `iV` open immersions and `f` locally of finite presentation, then so is `g`. -/
theorem LocallyOfFinitePresentation.restrict {U V : AdicSpace.{u}} {iU : U ⟶ X} {iV : V ⟶ Y}
    {f : X ⟶ Y} {g : U ⟶ V} [PreAdicSpace.IsOpenImmersion iU.hom]
    [PreAdicSpace.IsOpenImmersion iV.hom] (hcomm : g ≫ iV = iU ≫ f)
    (hf : LocallyOfFinitePresentation f) : LocallyOfFinitePresentation g :=
  LocallyOfFinitePresentation.of_comp
    (hcomm ▸ (LocallyOfFinitePresentation.of_isOpenImmersion iU
      ((IsLocallyHuberStandard.of_locallyOfFinitePresentation hf).of_isOpenImmersion iU)).comp hf)
    (LocallyOfFiniteType.of_isOpenImmersion iV)

/-- **Open-cover descent on the source for `LocallyOfFinitePresentation`**. -/
theorem locallyOfFinitePresentation_iff_of_iSup_eq_top_source {f : X ⟶ Y} {ι : Type*}
    (U : ι → Opens X.obj) (hU : iSup U = ⊤) :
    LocallyOfFinitePresentation f ↔ ∀ i, LocallyOfFinitePresentation (X.ofRestrict (U i) ≫ f) := by
  refine ⟨fun hf i ↦ hf.restrict (iU := X.ofRestrict (U i)) (iV := 𝟙 Y) (Category.comp_id _),
    fun h ↦ (locallyOfFinitePresentation_iff f).mpr fun x ↦ ?_⟩
  obtain ⟨i, hx⟩ := Opens.mem_iSup.mp (hU.ge (Opens.mem_top x))
  let xᵢ : (X.restrict (U i)).obj := ⟨x, hx⟩
  obtain ⟨CY, CX, _, φ, hφ, hfp, b₀, hb₀, hsq⟩ :=
    (locallyOfFinitePresentationAt_iff_exists_openImmersion_chart _ xᵢ).mp
      ((locallyOfFinitePresentation_iff _).mp (h i) xᵢ)
  refine (locallyOfFinitePresentationAt_iff_exists_openImmersion_chart f x).mpr
    ⟨CY, CX.compOpenImmersion (X.ofRestrict (U i)).hom, inferInstance, φ, hφ, hfp, b₀, ?_, ?_⟩
  · rw [compOpenImmersion_hom_base, hb₀, AdicSpace.ofRestrict_base_apply]
  · rw [pairComap_compOpenImmersion_right_eq_comp_iff]
    simpa only [ObjectProperty.FullSubcategory.comp_hom] using hsq

end TauCeti.AdicSpace
