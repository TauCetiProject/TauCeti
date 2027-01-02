/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FormalScheme.EffectiveCartierDivisor

/-!
# Inverse images of ideal sheaves as modules

Let `f : Z ⟶ X` be a morphism of formal schemes and `𝒥` an ideal sheaf on `X`. Two sheaves on `Z`
are attached to `𝒥`: the inverse image `f^* 𝒥` of the module `𝒥`, and the ideal sheaf
`𝒥.extension f = 𝒥 𝒪_Z` of the inverse image `f⁻¹ V(𝒥)`. The ideal sheaf is the image of
`f^* 𝒥 ⟶ f^* 𝒪_X ≅ 𝒪_Z`, so there is an epimorphism `f^* 𝒥 ⟶ 𝒥 𝒪_Z`
(`TauCeti.FormalScheme.IdealSheafData.pullbackToExtension`), and the inverse image of the structure
sheaf of `V(𝒥)` is the structure sheaf of `f⁻¹ V(𝒥)`:

`f^* (𝒪_X ⧸ 𝒥) ≅ 𝒪_Z ⧸ 𝒥 𝒪_Z`.

The epimorphism is an isomorphism if `f` is flat, but not in general. If `𝒥` is the ideal sheaf of
an effective Cartier divisor `D`, it is an isomorphism when the inverse image `f⁻¹ D` is again an
effective Cartier divisor, and this happens exactly when `f^* 𝒥 ⟶ f^* 𝒪_X` is a monomorphism. At
the other extreme, `𝒥 𝒪_Z = 0` if `f` factors through `D`, while `f^* 𝒥` is still a line bundle: for
the inclusion of `D` it is the conormal bundle of `D`.

## Main definitions

* `TauCeti.FormalScheme.IdealSheafData.pullbackToExtension`: the epimorphism `f^* 𝒥 ⟶ 𝒥 𝒪_Z`.
* `TauCeti.FormalScheme.IdealSheafData.cokernelPullbackMapιIso`,
  `TauCeti.FormalScheme.IdealSheafData.pullbackCokernelιIso`: the isomorphisms of
  `𝒪_Z ⧸ 𝒥 𝒪_Z` with the cokernel of `f^* 𝒥 ⟶ f^* 𝒪_X` and with `f^* (𝒪_X ⧸ 𝒥)`.
* `TauCeti.FormalScheme.IdealSheafData.pullbackCokernelKerιIso`: `f^* (𝒪_X ⧸ ker f) ≅ 𝒪_Z`.

## Main results

* `TauCeti.FormalScheme.IdealSheafData.isIso_pullbackToExtension_iff`: `f^* 𝒥` is the ideal sheaf
  `𝒥 𝒪_Z` exactly when `f^* 𝒥 ⟶ f^* 𝒪_X` is a monomorphism.
* `TauCeti.FormalScheme.IdealSheafData.IsEffectiveCartier.mono_pullback_map_ι_iff`: for an
  effective Cartier divisor `D`, this happens exactly when `f⁻¹ D` is an effective Cartier divisor.

## References

* C. Li and W. Zhang, *Kudla–Rapoport cycles and derivatives of local densities*, J. Amer. Math.
  Soc. 35 (2022), 705–797, Lemma 10.4.2, for inverse images of Cartier divisors on formal schemes.
* [Stacks Project, Tag 01WQ](https://stacks.math.columbia.edu/tag/01WQ), for inverse images of
  effective Cartier divisors on schemes.
-/

public section

universe u

open CategoryTheory Limits TopologicalSpace Opposite AlgebraicGeometry
open _root_.SheafOfModules.Submodule

namespace TauCeti.FormalScheme.IdealSheafData

variable {X Z : FormalScheme.{u}} (𝒥 : X.IdealSheafData) (f : Z ⟶ X)

/-- The morphism `f^* 𝒥 ⟶ f^* 𝒪_X ≅ 𝒪_Z` sends the inverse image of a section of `𝒥` to its image
under `f`. -/
theorem pullback_map_ι_pullbackObjUnitIso_hom_val_app_unit (U : Opens X)
    (m : 𝒥.toSheafOfModules.val.obj (op U)) :
    ((Modules.pullback f).map 𝒥.ι ≫ (Modules.pullbackObjUnitIso f).hom).val.app
        (op ((Opens.map f.hom.base).obj U))
        (((Modules.pullbackPushforwardAdjunction f).unit.app 𝒥.toSheafOfModules).val.app (op U) m) =
      f.hom.c.app (op U) m.val := by
  have h : (Modules.pullbackPushforwardAdjunction f).homEquiv _ _
      ((Modules.pullback f).map 𝒥.ι ≫ (Modules.pullbackObjUnitIso f).hom) =
        𝒥.ι ≫ SheafOfModules.unitToPushforwardObjUnit (toRingCatSheafHom f) := by
    rw [Adjunction.homEquiv_naturality_left, Modules.homEquiv_pullbackObjUnitIso_hom,
      Modules.unitToPushforwardObjUnit_eq]
    -- `Modules.pushforward f` is by definition the direct image along `toRingCatSheafHom f`
    rfl
  rw [Adjunction.homEquiv_unit] at h
  -- the component of a direct image over `U` is by definition the component over `f⁻¹ U`
  exact (congr(($h).val.app (op U) m)).trans
    (SheafOfModules.unitToPushforwardObjUnit_val_app_apply (toRingCatSheafHom f) m.val)

/-- The morphism `f^* 𝒥 ⟶ 𝒥 𝒪_Z` from the inverse image of the module `𝒥` to the ideal sheaf of
`f⁻¹ V(𝒥)`, induced by `f^* 𝒥 ⟶ f^* 𝒪_X ≅ 𝒪_Z`. -/
noncomputable def pullbackToExtension :
    (Modules.pullback f).obj 𝒥.toSheafOfModules ⟶ (𝒥.extension f).toSheafOfModules :=
  (𝒥.extension f).lift ((Modules.pullback f).map 𝒥.ι ≫ (Modules.pullbackObjUnitIso f).hom) <|
    val_app_mem_of_forall_unit_app_mem (toRingCatSheafHom f) _ _ fun U m ↦ by
      rw [← Modules.pullbackPushforwardAdjunction_eq]
      exact (pullback_map_ι_pullbackObjUnitIso_hom_val_app_unit 𝒥 f U.unop m).symm ▸
        (mem_sections (R := Z.sheaf)).mp
          (map_mem_extension_sections 𝒥 f ((mem_sections (R := X.sheaf)).mpr m.property))

/-- The composite `f^* 𝒥 ⟶ 𝒥 𝒪_Z ⟶ 𝒪_Z` is the inverse image of the inclusion `𝒥 ⟶ 𝒪_X`. -/
@[reassoc (attr := simp)]
theorem pullbackToExtension_ι : pullbackToExtension 𝒥 f ≫ (𝒥.extension f).ι =
    (Modules.pullback f).map 𝒥.ι ≫ (Modules.pullbackObjUnitIso f).hom :=
  lift_ι _ _ _

/-- The ideal sheaf `𝒥 𝒪_Z` is the image of `f^* 𝒥` in `𝒪_Z`. -/
instance epi_pullbackToExtension : Epi (pullbackToExtension 𝒥 f) := by
  let ψ := (Modules.pullback f).map 𝒥.ι ≫ (Modules.pullbackObjUnitIso f).hom
  let N : (SheafOfModules.unit Z.ringCatSheaf).val.Submodule :=
    { obj U := LinearMap.range (ψ.val.app U).hom
      map := by
        rintro U V i _ ⟨s, rfl⟩
        exact ⟨_, PresheafOfModules.naturality_apply ψ.val i s⟩ }
  have hle : 𝒥.extension f ≤ N.sheafify := extension_le_iff.mpr fun U s hs ↦
    (mem_sections (R := Z.sheaf)).mpr <| N.le_sheafify _
      ⟨_, pullback_map_ι_pullbackObjUnitIso_hom_val_app_unit 𝒥 f U
        ⟨s, (mem_sections (R := X.sheaf)).mp hs⟩⟩
  rw [SheafOfModules.epi_iff_isLocallySurjective]
  refine ⟨fun {U} s ↦ ?_⟩
  obtain ⟨S, hS, h⟩ := N.mem_sheafify_iff.mp (le_iff.mp hle _ s.property)
  refine GrothendieckTopology.superset_covering _ (fun V i hi ↦ ?_) hS
  obtain ⟨t, ht⟩ := h i hi
  exact ⟨t, Subtype.ext ((lift_val_app_coe _ _ _ _ t).trans ht)⟩

/-- The inverse image `f^* 𝒥` is the ideal sheaf `𝒥 𝒪_Z` exactly when the inverse image of the
inclusion `𝒥 ⟶ 𝒪_X` is a monomorphism. -/
theorem isIso_pullbackToExtension_iff :
    IsIso (pullbackToExtension 𝒥 f) ↔ Mono ((Modules.pullback f).map 𝒥.ι) :=
  calc IsIso (pullbackToExtension 𝒥 f)
    _ ↔ Mono (pullbackToExtension 𝒥 f) := ⟨fun _ ↦ inferInstance, fun _ ↦ isIso_of_mono_of_epi _⟩
    _ ↔ Mono ((Modules.pullback f).map 𝒥.ι) := by
      rw [← mono_comp_iff_of_mono _ (𝒥.extension f).ι, pullbackToExtension_ι,
        mono_comp_iff_of_mono]

/-- Along a flat morphism `f`, the inverse image `f^* 𝒥` is the ideal sheaf `𝒥 𝒪_Z`. -/
instance isIso_pullbackToExtension_of_flat [Flat f] : IsIso (pullbackToExtension 𝒥 f) :=
  (isIso_pullbackToExtension_iff 𝒥 f).mpr inferInstance

/-- The cokernel of the inverse image of the inclusion `𝒥 ⟶ 𝒪_X` is the quotient of `𝒪_Z` by the
extension of `𝒥`. -/
noncomputable def cokernelPullbackMapιIso :
    cokernel ((Modules.pullback f).map 𝒥.ι) ≅ cokernel (𝒥.extension f).ι :=
  (cokernelCompIsIso (Modules.pullbackObjUnitIso f).hom _).symm ≪≫
    cokernelIsoOfEq (pullbackToExtension_ι 𝒥 f).symm ≪≫ cokernelEpiComp _ _

@[reassoc (attr := simp)]
theorem π_cokernelPullbackMapιIso_hom :
    cokernel.π ((Modules.pullback f).map 𝒥.ι) ≫ (cokernelPullbackMapιIso 𝒥 f).hom =
      (Modules.pullbackObjUnitIso f).hom ≫ cokernel.π (𝒥.extension f).ι := by
  simp [cokernelPullbackMapιIso, -Modules.pullbackObjUnitIso_hom]

@[reassoc (attr := simp)]
theorem π_cokernelPullbackMapιIso_inv :
    cokernel.π (𝒥.extension f).ι ≫ (cokernelPullbackMapιIso 𝒥 f).inv =
      (Modules.pullbackObjUnitIso f).inv ≫ cokernel.π ((Modules.pullback f).map 𝒥.ι) := by
  rw [Iso.comp_inv_eq, Category.assoc, π_cokernelPullbackMapιIso_hom, Iso.inv_hom_id_assoc]

/-- **The inverse image of a closed formal subscheme.** The inverse image of the structure sheaf
`𝒪_X ⧸ 𝒥` of `V(𝒥)` is the structure sheaf `𝒪_Z ⧸ 𝒥 𝒪_Z` of `f⁻¹ V(𝒥)`. -/
noncomputable def pullbackCokernelιIso :
    (Modules.pullback f).obj (cokernel 𝒥.ι) ≅ cokernel (𝒥.extension f).ι :=
  PreservesCokernel.iso (Modules.pullback f) 𝒥.ι ≪≫ cokernelPullbackMapιIso 𝒥 f

@[reassoc (attr := simp)]
theorem map_π_pullbackCokernelιIso_hom :
    (Modules.pullback f).map (cokernel.π 𝒥.ι) ≫ (pullbackCokernelιIso 𝒥 f).hom =
      (Modules.pullbackObjUnitIso f).hom ≫ cokernel.π (𝒥.extension f).ι := by
  simp [pullbackCokernelιIso, -Modules.pullbackObjUnitIso_hom]

@[reassoc (attr := simp)]
theorem π_pullbackCokernelιIso_inv :
    cokernel.π (𝒥.extension f).ι ≫ (pullbackCokernelιIso 𝒥 f).inv =
      (Modules.pullbackObjUnitIso f).inv ≫ (Modules.pullback f).map (cokernel.π 𝒥.ι) := by
  rw [Iso.comp_inv_eq, Category.assoc, map_π_pullbackCokernelιIso_hom, Iso.inv_hom_id_assoc]

/-- The ideal sheaf `𝒥 = ker f` has the inverse image `𝒥 𝒪_Z = 0`, so the inverse image of
`𝒪_X ⧸ ker f` is the structure sheaf `𝒪_Z`. -/
noncomputable def pullbackCokernelKerιIso :
    (Modules.pullback f).obj (cokernel (ker f).ι) ≅ SheafOfModules.unit Z.ringCatSheaf :=
  pullbackCokernelιIso (ker f) f ≪≫
    cokernelIsoOfEq (g := 0) (by rw [extension_ker]; exact ι_bot) ≪≫ cokernelZeroIsoTarget

@[reassoc (attr := simp)]
theorem map_π_pullbackCokernelKerιIso_hom :
    (Modules.pullback f).map (cokernel.π (ker f).ι) ≫ (pullbackCokernelKerιIso f).hom =
      (Modules.pullbackObjUnitIso f).hom := by
  simp [pullbackCokernelKerιIso, -Modules.pullbackObjUnitIso_hom]

/-- The inverse of `pullbackCokernelKerιIso` is the inverse image of the projection
`𝒪_X ⟶ 𝒪_X ⧸ ker f`. -/
theorem pullbackCokernelKerιIso_inv :
    (pullbackCokernelKerιIso f).inv =
      (Modules.pullbackObjUnitIso f).inv ≫ (Modules.pullback f).map (cokernel.π (ker f).ι) := by
  rw [Iso.eq_inv_comp, Iso.comp_inv_eq, map_π_pullbackCokernelKerιIso_hom]

variable {𝒥}

/-- **When the ideal sheaf of a Cartier divisor pulls back to an ideal sheaf.** For an effective
Cartier ideal sheaf `𝒥`, the inverse image of the inclusion `𝒥 ⟶ 𝒪_X` along `f` is a monomorphism
exactly when the extension of `𝒥` along `f` is effective Cartier. -/
theorem IsEffectiveCartier.mono_pullback_map_ι_iff (h : 𝒥.IsEffectiveCartier) :
    Mono ((Modules.pullback f).map 𝒥.ι) ↔ (𝒥.extension f).IsEffectiveCartier := by
  rw [_root_.SheafOfModules.mono_iff_forall_injective_stalkMapCommRing (R := Z.sheaf),
    h.extension_iff]
  refine forall_congr' fun z ↦ ?_
  have key {t : X.presheaf.stalk (f.hom.base z)} (ht : t ∈ nonZeroDivisors _)
      (hspan : 𝒥.stalkIdeal (R := X.sheaf) (f.hom.base z) = Ideal.span {t}) :=
    injective_stalkMapCommRing_pullback_map_ι_iff (𝒪X := X.sheaf) (𝒪Y := Z.sheaf)
      (toRingCatSheafHom f) 𝒥 z ht hspan
  simp only [ringStalkMap_toRingCatSheafHom] at key
  obtain ⟨t, ht, hspan⟩ := h.exists_stalkIdeal_eq_span_singleton (f.hom.base z)
  exact ⟨fun h' t ht hspan ↦ (key ht hspan).mp h', fun h' ↦ (key ht hspan).mpr (h' t ht hspan)⟩

/-- If `𝒥` and its extension along `f` are effective Cartier, the inverse image `f^* 𝒥` is the ideal
sheaf `𝒥 𝒪_Z`. -/
theorem IsEffectiveCartier.isIso_pullbackToExtension (h : 𝒥.IsEffectiveCartier)
    (h' : (𝒥.extension f).IsEffectiveCartier) : IsIso (pullbackToExtension 𝒥 f) :=
  (isIso_pullbackToExtension_iff 𝒥 f).mpr ((h.mono_pullback_map_ι_iff f).mpr h')

end TauCeti.FormalScheme.IdealSheafData
