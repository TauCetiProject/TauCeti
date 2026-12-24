/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.RelativeSpec.Counit
public import TauCeti.AlgebraicGeometry.RelativeSpec.Equalizer
import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import TauCeti.AlgebraicGeometry.Scheme.Opens

/-!
# Relative coequalizers of affine morphisms

Let `a, b : Z ⟶ T` be morphisms of schemes over `S`, with `T` and `Z` affine over `S`. The functions
on `T` over an open of `S` whose pullbacks along `a` and `b` agree form a quasi-coherent subalgebra
of the direct image of `𝒪_T`, and its relative spectrum over `S` is the *relative coequalizer* of
`a` and `b`: the quotient of `T` by the relation `a z ∼ b z` among the schemes affine over `S`. It
is in general not a coequalizer in the category of all schemes.

For `a` and `b` the action and the projection of a descent datum along an affine morphism this is
the descended scheme. For an endomorphism `a` of `T` over `S` and `b` the identity it is the
quotient of `T` by the endomorphism.

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.relativeCoequalizer`: the relative coequalizer, with its affine
  structure morphism `AlgebraicGeometry.Scheme.Hom.relativeCoequalizerToBase` and the projection
  `AlgebraicGeometry.Scheme.Hom.relativeCoequalizerπ` from `T`.
* `AlgebraicGeometry.Scheme.Hom.relativeCoequalizerDesc`: the morphism from the relative coequalizer
  to a scheme affine over `S` induced by a morphism `u : T ⟶ W` over `S` with `a ≫ u = b ≫ u`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.fromSpec_relativeCoequalizerπ`: over an affine open of `S`, the
  projection is `Spec` of the inclusion of the functions equalized by `a` and `b`.
* `AlgebraicGeometry.Scheme.Hom.relativeCoequalizerπ_appLE_injective` and
  `AlgebraicGeometry.Scheme.Hom.mem_range_relativeCoequalizerπ_appLE`: over every open of `S`, the
  functions on the relative coequalizer are the functions on `T` with the same pullback along `a`
  and `b`.
* `AlgebraicGeometry.Scheme.Hom.mem_range_relativeCoequalizerπ_id_appLE`: the functions on the
  quotient of `T` by an endomorphism are the functions on `T` fixed by it.
* `AlgebraicGeometry.Scheme.Hom.existsUnique_relativeCoequalizerπ_comp_eq`: the universal property
  for morphisms to schemes affine over `S`. Uniqueness holds for all schemes separated over `S`
  (`AlgebraicGeometry.Scheme.Hom.relativeCoequalizer_hom_ext`), since the projection is
  scheme-theoretically dominant.

## References

* A. Grothendieck, *Revêtements étales et groupe fondamental* (SGA 1), Exposé V, §1, for quotients
  of schemes affine over a base.
* A. Grothendieck, *EGA II*, §1, for the relative spectrum.
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.Hom

noncomputable section

variable {S T Z : Scheme.{u}} (a b : Z ⟶ T) (π : T ⟶ S) (h : a ≫ π = b ≫ π)
  [IsAffineHom π] [IsAffineHom (b ≫ π)]

/-- The presheaf of functions on `T` over the opens of `S` whose pullbacks along `a` and `b`
agree. -/
abbrev relativeCoequalizerFunctions : π.pushforwardStructureAlgebra.SubalgebraPresheaf :=
  CommMon.equalizerSubalgebraPresheaf (Hom.pushforwardStructureAlgebraMap a h)
    (Hom.pushforwardStructureAlgebraMap b rfl)

/-- The relative coequalizer over `S` of two morphisms `a, b : Z ⟶ T` of schemes affine over `S`:
the relative spectrum of the functions on `T` whose pullbacks along `a` and `b` agree. -/
-- Implicitly reducible, so that the lemmas on the relative spectrum of the equalizer rewrite
-- morphisms into the relative coequalizer.
@[expose, implicit_reducible]
def relativeCoequalizer : Scheme.{u} :=
  (relativeCoequalizerFunctions a b π h).relativeSpec

/-- The structure morphism of the relative coequalizer. -/
def relativeCoequalizerToBase : relativeCoequalizer a b π h ⟶ S :=
  (relativeCoequalizerFunctions a b π h).relativeSpecToBase

/-- The structure morphism of the relative coequalizer is that of the relative spectrum. -/
theorem relativeCoequalizerToBase_def :
    relativeCoequalizerToBase a b π h =
      (relativeCoequalizerFunctions a b π h).relativeSpecToBase :=
  (rfl)

instance isAffineHom_relativeCoequalizerToBase :
    IsAffineHom (relativeCoequalizerToBase a b π h) :=
  CommMon.SubalgebraPresheaf.isAffineHom_relativeSpecToBase _

/-- The projection from `T` to the relative coequalizer of `a, b : Z ⟶ T`. -/
def relativeCoequalizerπ : T ⟶ relativeCoequalizer a b π h :=
  inv π.relativeSpecFunctionsToScheme ≫ (relativeCoequalizerFunctions a b π h).relativeSpecπ

/-- Through the identification of `T` with the relative spectrum of its functions over `S`, the
projection to the relative coequalizer is `CommMon.SubalgebraPresheaf.relativeSpecπ`. -/
@[reassoc]
theorem relativeSpecFunctionsToScheme_relativeCoequalizerπ :
    π.relativeSpecFunctionsToScheme ≫ relativeCoequalizerπ a b π h =
      (relativeCoequalizerFunctions a b π h).relativeSpecπ := by
  rw [relativeCoequalizerπ, IsIso.hom_inv_id_assoc]

/-- The projection to the relative coequalizer lies over the base. -/
@[reassoc (attr := simp)]
theorem relativeCoequalizerπ_toBase :
    relativeCoequalizerπ a b π h ≫ relativeCoequalizerToBase a b π h = π := by
  rw [relativeCoequalizerπ, relativeCoequalizerToBase, Category.assoc,
    CommMon.SubalgebraPresheaf.relativeSpecπ_relativeSpecToBase, IsIso.inv_comp_eq,
    Hom.relativeSpecFunctionsToScheme_comp]

/-- The projection to the relative coequalizer coequalizes `a` and `b`. -/
@[reassoc]
theorem relativeCoequalizer_condition :
    a ≫ relativeCoequalizerπ a b π h = b ≫ relativeCoequalizerπ a b π h := by
  rw [relativeCoequalizerπ, Hom.inv_relativeSpecFunctionsToScheme_naturality_assoc a h,
    Hom.inv_relativeSpecFunctionsToScheme_naturality_assoc b rfl,
    CommMon.relativeSpecMap_equalizerSubalgebraPresheaf_relativeSpecπ]

instance isAffineHom_relativeCoequalizerπ : IsAffineHom (relativeCoequalizerπ a b π h) := by
  rw [← IsAffineHom.comp_iff (g := relativeCoequalizerToBase a b π h),
    relativeCoequalizerπ_toBase]
  infer_instance

/-- The projection to the relative coequalizer is scheme-theoretically dominant. -/
instance isSchemeTheoreticallyDominant_relativeCoequalizerπ :
    IsSchemeTheoreticallyDominant (relativeCoequalizerπ a b π h) := by
  rw [relativeCoequalizerπ]
  infer_instance

/-- Over an affine open `U` of the base, the projection to the relative coequalizer is, in the chart
of the relative spectrum over `U`, `Spec` of the inclusion of the functions equalized by `a` and
`b`. -/
theorem fromSpec_relativeCoequalizerπ {U : S.Opens} (hU : IsAffineOpen U) :
    (hU.preimage π).fromSpec ≫ relativeCoequalizerπ a b π h =
      Spec.map (CommRingCat.ofHom
          ((relativeCoequalizerFunctions a b π h).sections U).val.toRingHom ≫
        CommRingCat.ofHom (π.pushforwardStructureAlgebraSectionsRingEquiv U).toRingHom) ≫
        (relativeCoequalizerFunctions a b π h).relativeSpecCover.f ⟨U, hU⟩ := by
  let E := relativeCoequalizerFunctions a b π h
  let V : S.AffineZariskiSite := ⟨U, hU⟩
  -- Rebind the charts and the ring maps at their explicit sources and targets. The objects of the
  -- covers are these spectra only after unfolding `relativeSpecCover` (`relativeSpecCover_X`),
  -- which `rw` does not do, so the `change` below restates the goal at the rebound chart.
  let cA : Spec (CommRingCat.of Γ(π.pushforwardStructureAlgebra.X, U)) ⟶
      π.pushforwardStructureAlgebra.relativeSpec :=
    π.pushforwardStructureAlgebra.relativeSpecCover.f V
  let cE : Spec (CommRingCat.of (E.sections U)) ⟶ relativeCoequalizer a b π h :=
    E.relativeSpecCover.f V
  let iE : CommRingCat.of (E.sections U) ⟶ CommRingCat.of Γ(π.pushforwardStructureAlgebra.X, U) :=
    CommRingCat.ofHom (E.sections U).val.toRingHom
  let e : CommRingCat.of Γ(π.pushforwardStructureAlgebra.X, U) ≅ Γ(T, π ⁻¹ᵁ U) :=
    (π.pushforwardStructureAlgebraSectionsRingEquiv U).toCommRingCatIso
  have hA : cA ≫ π.relativeSpecFunctionsToScheme =
      Spec.map e.inv ≫ (hU.preimage π).fromSpec := by
    have h := Hom.relativeSpecCover_f_relativeSpecFunctionsToScheme π V
    rw [Hom.pushforwardStructureAlgebraPresheafIso_inv_app] at h
    exact h
  have hA' : (hU.preimage π).fromSpec ≫ inv π.relativeSpecFunctionsToScheme =
      Spec.map e.hom ≫ cA := by
    rw [IsIso.comp_inv_eq, Category.assoc, hA, ← Spec.map_comp_assoc, e.inv_hom_id, Spec.map_id,
      Category.id_comp]
  have hπ : cA ≫ E.relativeSpecπ = Spec.map iE ≫ cE := by
    have h := E.relativeSpecCover_f_relativeSpecπ V
    rw [CommMon.SubalgebraPresheaf.sectionsPresheafι_app] at h
    exact h
  change _ = Spec.map (iE ≫ _) ≫ cE
  rw [relativeCoequalizerπ, reassoc_of% hA', hπ, Spec.map_comp, Category.assoc,
    RingEquiv.toCommRingCatIso_hom, RingEquiv.toRingHom_eq_coe]

/-- Over an affine open `U` of the base, the pullback of functions along the projection is, up to an
isomorphism, the inclusion of the functions equalized by `a` and `b`. -/
private theorem exists_isIso_comp_eq_appLE {U : S.Opens} (hU : IsAffineOpen U) :
    ∃ k : Γ(relativeCoequalizer a b π h, relativeCoequalizerToBase a b π h ⁻¹ᵁ U) ⟶
        CommRingCat.of ((relativeCoequalizerFunctions a b π h).sections U),
      IsIso k ∧
        (relativeCoequalizerπ a b π h).appLE (relativeCoequalizerToBase a b π h ⁻¹ᵁ U) (π ⁻¹ᵁ U)
          (by rw [← Hom.comp_preimage, relativeCoequalizerπ_toBase]) =
        k ≫ CommRingCat.ofHom
          ((relativeCoequalizerFunctions a b π h).sections U).val.toRingHom ≫
          CommRingCat.ofHom (π.pushforwardStructureAlgebraSectionsRingEquiv U).toRingHom := by
  let E := relativeCoequalizerFunctions a b π h
  let V : S.AffineZariskiSite := ⟨U, hU⟩
  let cE : Spec (CommRingCat.of (E.sections U)) ⟶ relativeCoequalizer a b π h :=
    E.relativeSpecCover.f V
  have hq := fromSpec_relativeCoequalizerπ a b π h hU
  have : IsOpenImmersion cE := E.isOpenImmersion_relativeSpecCover_f V
  have hr : relativeCoequalizerToBase a b π h ⁻¹ᵁ U = cE ''ᵁ ⊤ := by
    rw [Hom.image_top_eq_opensRange]
    exact E.relativeSpecToBase_preimage V
  have hle : ⊤ ≤ cE ⁻¹ᵁ (relativeCoequalizerToBase a b π h ⁻¹ᵁ U) := by
    rw [hr, Hom.preimage_image_eq]
  refine ⟨cE.appLE _ ⊤ hle ≫ (ΓSpecIso _).hom, ?_, ?_⟩
  · have := cE.isIso_app (relativeCoequalizerToBase a b π h ⁻¹ᵁ U)
      (hr.trans (Hom.image_top_eq_opensRange cE)).le
    have : IsIso (cE.appLE (relativeCoequalizerToBase a b π h ⁻¹ᵁ U) ⊤ hle) :=
      (Hom.appLE_congr cE hle rfl (top_le_iff.mp hle).symm fun φ ↦ IsIso φ).mpr
        (by rwa [Hom.appLE_eq_app])
    infer_instance
  · have hW : π ⁻¹ᵁ U ≤ relativeCoequalizerπ a b π h ⁻¹ᵁ
        (relativeCoequalizerToBase a b π h ⁻¹ᵁ U) := by
      rw [← Hom.comp_preimage, relativeCoequalizerπ_toBase]
    have hT := (hU.preimage π).fromSpec_preimage_self
    have h₁ := Hom.appLE_ΓSpecIso_hom_naturality cE _ hq hle
      (hT.ge.trans (Hom.preimage_mono _ hW))
    rw [← Hom.appLE_comp_appLE _ _ _ _ _ hW hT.ge, Category.assoc,
      (hU.preimage π).fromSpec_appLE_self hT.ge, Iso.inv_hom_id, Category.comp_id] at h₁
    rw [h₁, Category.assoc]

/-- Pullback of functions from the base to `T` factors through the relative coequalizer. -/
@[reassoc (attr := simp), elementwise (attr := simp)]
theorem relativeCoequalizerToBase_app_comp_relativeCoequalizerπ_appLE (U : S.Opens)
    (e : π ⁻¹ᵁ U ≤ relativeCoequalizerπ a b π h ⁻¹ᵁ relativeCoequalizerToBase a b π h ⁻¹ᵁ U) :
    (relativeCoequalizerToBase a b π h).app U ≫ (relativeCoequalizerπ a b π h).appLE _ _ e =
      π.app U := by
  rw [Hom.app_eq_appLE, Hom.app_eq_appLE, Hom.appLE_comp_appLE]
  exact Hom.congr_appLE _ (relativeCoequalizerπ_toBase a b π h) _ _ _ _

/-- Over every open `U` of the base, functions on the relative coequalizer inject into the functions
on `T`. -/
theorem relativeCoequalizerπ_appLE_injective (U : S.Opens) :
    Function.Injective ((relativeCoequalizerπ a b π h).appLE
      (relativeCoequalizerToBase a b π h ⁻¹ᵁ U) (π ⁻¹ᵁ U)
      (by rw [← Hom.comp_preimage, relativeCoequalizerπ_toBase])) := by
  have hU : π ⁻¹ᵁ U =
      relativeCoequalizerπ a b π h ⁻¹ᵁ relativeCoequalizerToBase a b π h ⁻¹ᵁ U := by
    rw [← Hom.comp_preimage, relativeCoequalizerπ_toBase]
  refine (Hom.appLE_congr _ hU.le rfl hU fun φ ↦ Function.Injective φ).mpr ?_
  rw [Hom.appLE_eq_app]
  exact Hom.app_injective _ _

/-- The case of an affine open of `mem_range_relativeCoequalizerπ_appLE`. -/
private theorem mem_range_relativeCoequalizerπ_appLE_of_isAffineOpen {U : S.Opens}
    (hU : IsAffineOpen U) {s : Γ(T, π ⁻¹ᵁ U)} :
    s ∈ Set.range ((relativeCoequalizerπ a b π h).appLE
        (relativeCoequalizerToBase a b π h ⁻¹ᵁ U) (π ⁻¹ᵁ U)
        (by rw [← Hom.comp_preimage, relativeCoequalizerπ_toBase])) ↔
      a.appLE (π ⁻¹ᵁ U) ((b ≫ π) ⁻¹ᵁ U) (by rw [← Hom.comp_preimage, h]) s =
        b.appLE (π ⁻¹ᵁ U) ((b ≫ π) ⁻¹ᵁ U) (by rw [Hom.comp_preimage]) s := by
  obtain ⟨k, hk, hq⟩ := exists_isIso_comp_eq_appLE a b π h hU
  let e := π.pushforwardStructureAlgebraSectionsRingEquiv U
  have hs : a.appLE (π ⁻¹ᵁ U) ((b ≫ π) ⁻¹ᵁ U) (by rw [← Hom.comp_preimage, h]) s =
      b.appLE (π ⁻¹ᵁ U) ((b ≫ π) ⁻¹ᵁ U) (by rw [Hom.comp_preimage]) s ↔
        e.symm s ∈ (relativeCoequalizerFunctions a b π h).sections U := by
    rw [CommMon.equalizerSubalgebraPresheaf_sections, CommMon.mem_equalizerSections,
      Hom.sectionsAlgHom_pushforwardStructureAlgebraMap_apply,
      Hom.sectionsAlgHom_pushforwardStructureAlgebraMap_apply, RingEquiv.apply_symm_apply,
      EmbeddingLike.apply_eq_iff_eq]
  let i := ((relativeCoequalizerFunctions a b π h).sections U).val.toRingHom
  have hi : CommRingCat.ofHom i ≫ CommRingCat.ofHom e.toRingHom =
      CommRingCat.ofHom (e.toRingHom.comp i) := (CommRingCat.ofHom_comp _ _).symm
  have hk' (x) : (k ≫ CommRingCat.ofHom i ≫ CommRingCat.ofHom e.toRingHom) x = e (k x).val := by
    rw [hi, CommRingCat.comp_apply, CommRingCat.ofHom_apply, RingHom.comp_apply]
    simp [i]
  rw [hs, hq]
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨x, rfl⟩
    rw [hk' x, RingEquiv.symm_apply_apply]
    exact (k x).property
  · obtain ⟨x, hx'⟩ := (ConcreteCategory.bijective_of_isIso k).surjective ⟨e.symm s, hx⟩
    exact ⟨x, by rw [hk' x, hx', RingEquiv.apply_symm_apply]⟩

/-- Over every open `U` of the base, the functions on the relative coequalizer are the functions on
`T` whose pullbacks along `a` and `b` agree. -/
theorem mem_range_relativeCoequalizerπ_appLE (U : S.Opens) {s : Γ(T, π ⁻¹ᵁ U)} :
    s ∈ Set.range ((relativeCoequalizerπ a b π h).appLE
        (relativeCoequalizerToBase a b π h ⁻¹ᵁ U) (π ⁻¹ᵁ U)
        (by rw [← Hom.comp_preimage, relativeCoequalizerπ_toBase])) ↔
      a.appLE (π ⁻¹ᵁ U) ((b ≫ π) ⁻¹ᵁ U) (by rw [← Hom.comp_preimage, h]) s =
        b.appLE (π ⁻¹ᵁ U) ((b ≫ π) ⁻¹ᵁ U) (by rw [Hom.comp_preimage]) s := by
  let q := relativeCoequalizerπ a b π h
  let r := relativeCoequalizerToBase a b π h
  have hqr (V : S.Opens) : π ⁻¹ᵁ V ≤ q ⁻¹ᵁ r ⁻¹ᵁ V := by
    rw [← Hom.comp_preimage, relativeCoequalizerπ_toBase]
  refine ⟨?_, fun hs ↦ ?_⟩
  · rintro ⟨x, rfl⟩
    rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, Hom.appLE_comp_appLE,
      Hom.appLE_comp_appLE]
    exact congr($(Hom.congr_appLE _ (relativeCoequalizer_condition a b π h) _ _ _ _) x)
  -- Glue the functions obtained over the affine opens contained in `U`.
  let ι := {V : S.affineOpens // V.val ≤ U}
  have hcov : U ≤ ⨆ V : ι, V.val.val := fun x hx ↦ by
    obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWU⟩ :=
      S.isBasis_affineOpens.exists_subset_of_mem_open hx U.isOpen
    exact Opens.mem_iSup.mpr ⟨⟨⟨W, hW⟩, hWU⟩, hxW⟩
  have hx (V : ι) : T.presheaf.map (homOfLE (Hom.preimage_mono π V.property)).op s ∈
      Set.range (q.appLE (r ⁻¹ᵁ V.val) (π ⁻¹ᵁ V.val) (hqr _)) := by
    refine (mem_range_relativeCoequalizerπ_appLE_of_isAffineOpen a b π h V.val.property).mpr ?_
    have hV := congr((Z.presheaf.map (homOfLE (Hom.preimage_mono (b ≫ π) V.property)).op) $hs)
    simpa only [← CommRingCat.comp_apply, Hom.appLE_map, Hom.map_appLE] using hV
  choose x hx using hx
  have hres {V W : S.Opens} (hVW : W ≤ V) (y : Γ(relativeCoequalizer a b π h, r ⁻¹ᵁ V)) :
      q.appLE (r ⁻¹ᵁ W) (π ⁻¹ᵁ W) (hqr W)
        ((relativeCoequalizer a b π h).presheaf.map (homOfLE (Hom.preimage_mono r hVW)).op y) =
      T.presheaf.map (homOfLE (Hom.preimage_mono π hVW)).op
        (q.appLE (r ⁻¹ᵁ V) (π ⁻¹ᵁ V) (hqr V) y) := by
    simp only [← CommRingCat.comp_apply, Hom.appLE_map, Hom.map_appLE]
  obtain ⟨t, ht, -⟩ := (relativeCoequalizer a b π h).sheaf.existsUnique_gluing'
    (fun V : ι ↦ r ⁻¹ᵁ V.val) (r ⁻¹ᵁ U) (fun V ↦ homOfLE (Hom.preimage_mono r V.property))
    (by rw [← Hom.preimage_iSup]; exact Hom.preimage_mono r hcov) x fun V W ↦ by
      apply relativeCoequalizerπ_appLE_injective a b π h (V.val.val ⊓ W.val.val)
      refine (hres inf_le_left (x V)).trans (.trans ?_ (hres inf_le_right (x W)).symm)
      rw [hx, hx, ← CommRingCat.comp_apply, ← CommRingCat.comp_apply, ← Functor.map_comp,
        ← Functor.map_comp]
      -- Both sides are now the restriction of `s` along the same inclusion of opens.
      rfl
  refine ⟨t, T.sheaf.eq_of_locally_eq' (fun V : ι ↦ π ⁻¹ᵁ V.val) _
    (fun V ↦ homOfLE (Hom.preimage_mono π V.property))
    (by rw [← Hom.preimage_iSup]; exact Hom.preimage_mono π hcov) _ _ fun V ↦ ?_⟩
  exact ((hres V.property t).symm.trans congr(q.appLE _ _ (hqr _) $(ht V))).trans (hx V)

/-- For an endomorphism `a` of `T` over `S`, the functions on the quotient of `T` by `a`, the
relative coequalizer of `a` and the identity, are the functions on `T` fixed by `a`. -/
theorem mem_range_relativeCoequalizerπ_id_appLE (a : T ⟶ T) (h : a ≫ π = 𝟙 T ≫ π) (U : S.Opens)
    (e : π ⁻¹ᵁ U ≤ a ⁻¹ᵁ π ⁻¹ᵁ U) {s : Γ(T, π ⁻¹ᵁ U)} :
    s ∈ Set.range ((relativeCoequalizerπ a (𝟙 T) π h).appLE
        (relativeCoequalizerToBase a (𝟙 T) π h ⁻¹ᵁ U) (π ⁻¹ᵁ U)
        (by rw [← Hom.comp_preimage, relativeCoequalizerπ_toBase])) ↔
      a.appLE (π ⁻¹ᵁ U) (π ⁻¹ᵁ U) e s = s :=
  (mem_range_relativeCoequalizerπ_appLE a (𝟙 T) π h U).trans
    (Eq.congr_right congr($(Hom.appLE_eq_id_of_eq_id rfl (π ⁻¹ᵁ U) le_rfl) s))

/-- Morphisms from the relative coequalizer to a scheme separated over `S` which agree over `S` are
determined by their composites with the projection. -/
theorem relativeCoequalizer_hom_ext {W : Scheme.{u}} (z : W ⟶ S) [IsSeparated z]
    {v v' : relativeCoequalizer a b π h ⟶ W} (hv : v ≫ z = v' ≫ z)
    (H : relativeCoequalizerπ a b π h ≫ v = relativeCoequalizerπ a b π h ≫ v') : v = v' :=
  TauCeti.ext_of_isSchemeTheoreticallyDominant (relativeCoequalizerπ a b π h) z hv H

section Desc

variable {W : Scheme.{u}} (z : W ⟶ S) [IsAffineHom z] (u : T ⟶ W) (hu : u ≫ z = π)
  (hab : a ≫ u = b ≫ u)

omit [IsAffineHom π] [IsAffineHom (b ≫ π)] [IsAffineHom z] in
include hab in
/-- Pullback of functions along a morphism `u` over `S` with `a ≫ u = b ≫ u` takes values in the
functions equalized by `a` and `b`. -/
private theorem sectionsAlgHom_mem_relativeCoequalizerFunctions (U : S.Opens)
    (x : Γ(z.pushforwardStructureAlgebra.X, U)) :
    CommMon.sectionsAlgHom (Hom.pushforwardStructureAlgebraMap u hu) U x ∈
      (relativeCoequalizerFunctions a b π h).sections U := by
  rw [CommMon.equalizerSubalgebraPresheaf_sections, CommMon.mem_equalizerSections,
    ← AlgHom.comp_apply, ← AlgHom.comp_apply, ← CommMon.sectionsAlgHom_comp,
    ← CommMon.sectionsAlgHom_comp, ← Hom.pushforwardStructureAlgebraMap_comp,
    ← Hom.pushforwardStructureAlgebraMap_comp]
  simp only [hab]

/-- The morphism from the relative coequalizer of `a` and `b` to a scheme `W` affine over `S`
induced by a morphism `u : T ⟶ W` over `S` with `a ≫ u = b ≫ u`. -/
def relativeCoequalizerDesc : relativeCoequalizer a b π h ⟶ W :=
  (relativeCoequalizerFunctions a b π h).relativeSpecDesc (Hom.pushforwardStructureAlgebraMap u hu)
    (sectionsAlgHom_mem_relativeCoequalizerFunctions a b π h z u hu hab) ≫
      z.relativeSpecFunctionsToScheme

/-- The projection followed by the induced morphism is the given morphism. -/
@[reassoc (attr := simp)]
theorem relativeCoequalizerπ_desc :
    relativeCoequalizerπ a b π h ≫ relativeCoequalizerDesc a b π h z u hu hab = u := by
  rw [relativeCoequalizerπ, relativeCoequalizerDesc, Category.assoc,
    CommMon.SubalgebraPresheaf.relativeSpecπ_relativeSpecDesc_assoc,
    Hom.relativeSpecFunctionsToScheme_naturality, IsIso.inv_hom_id_assoc]

/-- The induced morphism lies over the base. -/
@[reassoc (attr := simp)]
theorem relativeCoequalizerDesc_comp :
    relativeCoequalizerDesc a b π h z u hu hab ≫ z = relativeCoequalizerToBase a b π h := by
  rw [relativeCoequalizerDesc, relativeCoequalizerToBase_def, Category.assoc,
    Hom.relativeSpecFunctionsToScheme_comp,
    CommMon.SubalgebraPresheaf.relativeSpecDesc_relativeSpecToBase]

include hu hab in
/-- **The universal property of the relative coequalizer.** A morphism `u : T ⟶ W` to a scheme `W`
affine over `S`, lying over `S` and with `a ≫ u = b ≫ u`, factors uniquely over `S` through the
relative coequalizer of `a` and `b`. -/
theorem existsUnique_relativeCoequalizerπ_comp_eq :
    ∃! v : relativeCoequalizer a b π h ⟶ W,
      v ≫ z = relativeCoequalizerToBase a b π h ∧ relativeCoequalizerπ a b π h ≫ v = u :=
  ⟨relativeCoequalizerDesc a b π h z u hu hab, ⟨by simp, by simp⟩, fun _ hv ↦
    relativeCoequalizer_hom_ext a b π h z (by simp [hv.1]) (by simp [hv.2])⟩

end Desc

end

end AlgebraicGeometry.Scheme.Hom
