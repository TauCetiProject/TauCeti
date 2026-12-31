/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FormalScheme.IdealSheaf
public import TauCeti.AlgebraicGeometry.FormalScheme.SchemeOverSpf.Basic
public import TauCeti.AlgebraicGeometry.FormalScheme.Noetherian
public import TauCeti.AlgebraicGeometry.Morphisms.Thickening
public import TauCeti.Geometry.RingedSpace.LocallyRingedSpace.Quotient

/-!
# The quotient of a formal scheme by an ideal of definition

An ideal of definition `𝒥` of a formal scheme `X` is a proper ideal over every nonempty open set
(`IdealSheafData.IsIdealOfDefinition.eq_bot_of_sections_eq_top`): locally it is the ideal sheaf
`J^Δ` of an ideal of definition `J` of an adic ring `A`, whose sections are killed by the projection
onto the structure sheaf of the nonempty spectrum `Spec (A ⧸ J)`. Hence the quotient
`X_𝒥 = (X, O_X ⧸ 𝒥)` is a locally ringed space with the same underlying space as `X`
(`AlgebraicGeometry.LocallyRingedSpace.quotient`), together with the canonical morphism
`X_𝒥 ⟶ X` whose kernel is `𝒥`, which is surjective on stalks, and through which every morphism to
`X` killing `𝒥` factors uniquely.

On the formal spectrum `Spf A` of an adic ring, the quotient by `J^Δ` is the spectrum
`Spec (A ⧸ J)`: the canonical morphism `Spec (A ⧸ J) ⟶ Spf A` induces an isomorphism onto the
quotient (`TauCeti.FormalScheme.Spf.specQuotientIsoQuotient`).

The quotient is an ordinary scheme (`IdealSheafData.IsIdealOfDefinition.quotientScheme`).
We use Mathlib's `LocallyRingedSpace.IsOpenImmersion.scheme` to assemble its affine cover
and `specQuotientIsoQuotientScheme` to identify the affine quotient as a scheme.
Morphisms respecting the chosen ideals induce maps of quotient schemes.

## References

* A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique I*, Ch. I, 10.3.2,
  10.5.2 and 10.5.6.
* K. Fujiwara and F. Kato, *Foundations of Rigid Geometry I*, Ch. I, 1.1.19–1.1.20.
-/

public noncomputable section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry
open TauCeti.SheafOfModules

universe u

namespace TauCeti.FormalScheme.IdealSheafData

variable {X : FormalScheme.{u}} {𝒥 : X.IdealSheafData}

/-- An ideal of definition of a formal scheme is a proper ideal over every nonempty open set: an
open set over which `1` is a section of `𝒥` is empty. -/
theorem IsIdealOfDefinition.eq_bot_of_sections_eq_top (h : 𝒥.IsIdealOfDefinition) {U : Opens X}
    (hU : 𝒥.sections (op U) = ⊤) : U = ⊥ := by
  refine eq_bot_iff.mpr fun x hx ↦ ?_
  obtain ⟨A, _, _, _, _, f, -, ⟨y, rfl⟩, J, hJ, hfJ⟩ := isIdealOfDefinition_iff.mp h x
  -- the unit section restricts to a unit section of `J^Δ` over the preimage `V` of `U` in `Spf A`
  have h1 := map_mem_extension_sections 𝒥 f ((Ideal.eq_top_iff_one _).mp hU)
  rw [map_one, hfJ] at h1
  replace h1 := (SheafOfModules.Submodule.mem_sections
    (R := Spf.structureSheaf (IsAdicRing.ideal_spec A).2.1)).mp h1
  replace h1 := (Spf.idealSheaf_sections (IsAdicRing.ideal_spec A).2.1 hJ
    ((Opens.map f.hom.base).obj U)).le h1
  -- the unit section of the module `O_X` is the unit of the ring of sections
  have h2 : (Spf.toQuotientSheaf (IsAdicRing.ideal_spec A).2.1 hJ).hom.app
      (op ((Opens.map f.hom.base).obj U)) 1 = 0 := RingHom.mem_ker.mp h1
  rw [map_one] at h2
  -- so `1 = 0` on the nonempty preimage of `V` in `Spec (A ⧸ J)`, whose stalks are local rings
  obtain ⟨q, hq⟩ := (Spf.fromSpecQuotient_isHomeomorph hJ).surjective y
  rw [Spf.fromSpecQuotient_base] at hq
  subst hq
  have h0 := congrArg ((Spec.locallyRingedSpaceObj (CommRingCat.of (A ⧸ J))).presheaf.germ
    ((Opens.map (Spf.quotientInclusion hJ)).obj ((Opens.map f.hom.base).obj U)) q hx) h2
  exact one_ne_zero ((map_one _).symm.trans (h0.trans (map_zero _)))

end TauCeti.FormalScheme.IdealSheafData

namespace TauCeti.FormalScheme.Spf

variable {A : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsAdicRing A]
  {J : Ideal A}

/-- The sections of `J^Δ` are those killed by the canonical morphism `Spec (A ⧸ J) ⟶ Spf A`. -/
theorem mem_idealSheaf_sections_iff (hJ : IsAdic J) {U : Opens (Spf A)}
    {s : (Spf A).presheaf.obj (op U)} :
    s ∈ (idealSheaf (IsAdicRing.ideal_spec A).2.1 hJ).sections (op U) ↔
      (fromSpecQuotient hJ).c.app (op U) s = 0 := by
  -- the sheaf map of `fromSpecQuotient` is the projection `toQuotientSheaf` onto `Spec (A ⧸ J)`
  rw [fromSpecQuotient_toHom]
  exact (SheafOfModules.Submodule.mem_sections
    (R := structureSheaf (IsAdicRing.ideal_spec A).2.1)).trans
      ((SetLike.ext_iff.mp (idealSheaf_sections (IsAdicRing.ideal_spec A).2.1 hJ U) s).trans
        RingHom.mem_ker)

/-- **The thickening of `Spf A` along `J`.** The canonical morphism `Spec (A ⧸ J) ⟶ Spf A`
identifies `Spec (A ⧸ J)` with the quotient of `Spf A` by the ideal sheaf `J^Δ` of an ideal of
definition `J`. -/
def specQuotientIsoQuotient (hJ : IsAdic J) :
    Spec.locallyRingedSpaceObj (CommRingCat.of (A ⧸ J)) ≅
      (Spf A).quotient (idealSheaf (IsAdicRing.ideal_spec A).2.1 hJ)
        fun _ ↦ (IdealSheafData.isIdealOfDefinition_idealSheaf hJ).eq_bot_of_sections_eq_top :=
  have := LocallyRingedSpace.isIso_quotientLift (fromSpecQuotient hJ)
    (fun _ _ ↦ mem_idealSheaf_sections_iff hJ) (fromSpecQuotient_isHomeomorph hJ)
    (fromSpecQuotient_stalk_surjective hJ)
  asIso (LocallyRingedSpace.quotientLift (fromSpecQuotient hJ)
    fun _ _ ↦ (mem_idealSheaf_sections_iff hJ).mp)

/-- The identification of `Spec (A ⧸ J)` with the quotient of `Spf A` by `J^Δ` lies over `Spf A`. -/
@[reassoc (attr := simp)]
theorem specQuotientIsoQuotient_hom_quotientι (hJ : IsAdic J) :
    (specQuotientIsoQuotient hJ).hom ≫ (Spf A).quotientι _ _ = fromSpecQuotient hJ :=
  LocallyRingedSpace.quotientLift_quotientι (fromSpecQuotient hJ)
    fun _ _ ↦ (mem_idealSheaf_sections_iff hJ).mp

end TauCeti.FormalScheme.Spf

namespace TauCeti.FormalScheme

open SheafOfModules.Submodule

/-! ## The scheme cut out by an ideal of definition -/

variable {X Y Z : FormalScheme.{u}} {𝒥 : X.IdealSheafData}

namespace IdealSheafData

/-- The formal morphism from the spectrum of a quotient has kernel `J^Δ`. -/
@[simp]
theorem ker_specQuotientι {A : Type u} [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] [IsAdicRing A] {J : Ideal A} (hJ : IsAdic J) :
    ker (specQuotientι hJ) = Spf.idealSheaf (IsAdicRing.ideal_spec A).2.1 hJ := by
  refine ext_sections (R := (ofSpf A).sheaf) fun U ↦ Ideal.ext fun s ↦ ?_
  refine (mem_ker_sections_iff (specQuotientι hJ)).trans ?_
  rw [← forgetToLocallyRingedSpace_map, forgetToLocallyRingedSpace_map_specQuotientι]
  exact (Spf.mem_idealSheaf_sections_iff hJ).symm

/-- On an open chart `Y`, a quotient with kernel `𝒥 · O_Y` kills exactly the germs of `𝒥`. -/
private theorem ker_stalkMap_chart (f : Y ⟶ X)
    [LocallyRingedSpace.IsOpenImmersion (forgetToLocallyRingedSpace.map f)]
    (g : Z ⟶ Y) (hg : Topology.IsInducing g.hom.base) (he : 𝒥.extension f = ker g) (z : Z) :
    RingHom.ker ((g.hom ≫ f.hom).stalkMap z).hom =
      𝒥.stalkIdeal (R := X.sheaf) ((g.hom ≫ f.hom).base z) := by
  have h := stalkIdeal_extension 𝒥 f (g.hom.base z)
  rw [he, stalkIdeal_ker hg] at h
  rw [LocallyRingedSpace.stalkMap_comp]
  refine (RingHom.comap_ker (g.hom.stalkMap z).hom
    (f.hom.stalkMap (g.hom.base z)).hom).symm.trans ?_
  rw [h]
  exact Ideal.comap_map_of_bijective _ (stalkMap_bijective_of_isOpenImmersion f _)

namespace IsIdealOfDefinition

variable (h : 𝒥.IsIdealOfDefinition)

private theorem exists_quotient_chart (x : X) :
    ∃ (A : Type u) (_ : CommRing A) (_ : TopologicalSpace A) (_ : IsTopologicalRing A)
      (_ : IsAdicRing A) (f : ofSpf A ⟶ X), LocallyRingedSpace.IsOpenImmersion f.hom ∧
      ∃ (J : Ideal A) (φ : Spec.locallyRingedSpaceObj (.of (A ⧸ J)) ⟶
        X.toLocallyRingedSpace.quotient 𝒥 fun _ ↦ h.eq_bot_of_sections_eq_top),
        x ∈ Set.range φ.base ∧ LocallyRingedSpace.IsOpenImmersion φ := by
  obtain ⟨A, _, _, _, _, f, hf, ⟨y, rfl⟩, J, hJ, he⟩ := isIdealOfDefinition_iff.mp h x
  let g := specQuotientι hJ
  have eg : g.hom = Spf.fromSpecQuotient hJ := forgetToLocallyRingedSpace_map_specQuotientι hJ
  have hg : IsHomeomorph g.hom.base := eg.symm ▸ Spf.fromSpecQuotient_isHomeomorph hJ
  have hs : ∀ z, Function.Surjective (g.hom.stalkMap z) := by
    rw [eg]
    exact Spf.fromSpecQuotient_stalk_surjective hJ
  have hker : 𝒥.extension f = ker g := he.trans (ker_specQuotientι hJ).symm
  have hle : 𝒥 ≤ ker (g ≫ f) := by
    rw [← contraction_ker, ← extension_le_iff_le_contraction, hker]
  have hzero : ∀ (U : Opens X) (s : X.presheaf.obj (op U)), s ∈ 𝒥.sections (op U) →
      (g.hom ≫ f.hom).c.app (op U) s = 0 :=
    fun U s hmem ↦ (mem_ker_sections_iff (g ≫ f)).mp ((le_iff_sections (N₁ := 𝒥)).mp hle _ hmem)
  refine ⟨A, inferInstance, inferInstance, inferInstance, inferInstance, f, hf, J,
    LocallyRingedSpace.quotientLift _ hzero, ?_, ?_⟩
  · obtain ⟨z, hz⟩ := hg.surjective y
    refine ⟨z, ?_⟩
    -- The formal scheme of Spec has the same locally ringed space as Spec.
    erw [LocallyRingedSpace.quotientLift_base, LocallyRingedSpace.comp_base, TopCat.comp_app]
    exact congrArg f.hom.base hz
  · have : LocallyRingedSpace.IsOpenImmersion (forgetToLocallyRingedSpace.map f) := hf
    refine LocallyRingedSpace.isOpenImmersion_of_comp_quotientι_eq (g.hom ≫ f.hom)
      (hf.base_open.comp hg.isOpenEmbedding) ?_ (ker_stalkMap_chart f g hg.isInducing hker) _
      (LocallyRingedSpace.quotientLift_quotientι _ hzero)
    intro z
    rw [LocallyRingedSpace.stalkMap_comp]
    exact (hs z).comp (stalkMap_bijective_of_isOpenImmersion f _).surjective

/-- The ordinary scheme cut out by an ideal of definition. Its underlying locally ringed
space is exposed to identify its points and opens with those of the formal scheme. -/
@[expose] def quotientScheme : Scheme.{u} :=
  LocallyRingedSpace.IsOpenImmersion.scheme
    (X.toLocallyRingedSpace.quotient 𝒥 fun _ ↦ h.eq_bot_of_sections_eq_top) fun x ↦ by
      obtain ⟨A, _, _, _, _, _, _, J, φ, hx, hφ⟩ := exists_quotient_chart h x
      exact ⟨.of (A ⧸ J), φ, hx, hφ⟩

@[simp]
theorem quotientScheme_toLocallyRingedSpace :
    h.quotientScheme.toLocallyRingedSpace =
      X.toLocallyRingedSpace.quotient 𝒥 fun _ ↦ h.eq_bot_of_sections_eq_top := (rfl)

/-- The quotient of a locally noetherian formal scheme by an ideal of definition
is locally noetherian. -/
instance [X.IsLocallyNoetherian] :
    _root_.AlgebraicGeometry.IsLocallyNoetherian h.quotientScheme := by
  refine (isLocallyNoetherian_toFormalScheme_iff _).mp ⟨fun x ↦ ?_⟩
  obtain ⟨A, _, _, _, _, f, hf, J, φ, hx, hφ⟩ := exists_quotient_chart h x
  have : IsNoetherianRing A := @isNoetherianRing_of_isOpenImmersion X _ A _ _ _ _ f.hom hf
  let R := A ⧸ J
  let : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  let e := Spf.discreteIsoSpec R
  exact ⟨R, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstanceAs (IsNoetherianRing (A ⧸ J)), e.hom ≫ φ,
    @LocallyRingedSpace.IsOpenImmersion.comp _ _ _ e.hom inferInstance φ hφ,
    (LocallyRingedSpace.range_iso_inv_comp e.symm φ).ge hx⟩

/-- The canonical morphism from the quotient to the formal scheme. -/
def quotientι : ofScheme.obj h.quotientScheme ⟶ X :=
  InducedCategory.homMk (X.toLocallyRingedSpace.quotientι 𝒥 fun _ ↦ h.eq_bot_of_sections_eq_top)

@[simp]
theorem quotientι_hom : h.quotientι.hom =
    X.toLocallyRingedSpace.quotientι 𝒥 fun _ ↦ h.eq_bot_of_sections_eq_top := (rfl)

instance : Mono h.quotientι := by
  apply forgetToLocallyRingedSpace.mono_of_mono_map
  rw [forgetToLocallyRingedSpace_map, quotientι_hom]
  exact inferInstanceAs (Mono (X.toLocallyRingedSpace.quotientι 𝒥
    fun _ ↦ h.eq_bot_of_sections_eq_top))

/-- The scheme quotient has exactly the given ideal sheaf as kernel. -/
@[simp]
theorem ker_quotientι : ker h.quotientι = 𝒥 := by
  refine ext_sections (R := X.sheaf) fun U ↦ Ideal.ext fun s ↦ ?_
  rw [mem_ker_sections_iff, quotientι_hom]
  exact LocallyRingedSpace.quotientι_c_app_eq_zero_iff _ _ _

/-- The canonical morphism from the quotient fixes every point. -/
theorem quotientι_base_apply (x : h.quotientScheme) : h.quotientι.hom.base x = x := by
  rw [quotientι_hom]
  exact LocallyRingedSpace.quotientι_base_apply _ _ _ _

/-- The quotient morphism leaves the underlying topological space unchanged. -/
theorem isHomeomorph_quotientι : IsHomeomorph h.quotientι.hom.base := by
  rw [funext h.quotientι_base_apply]
  -- The quotient scheme carries the topology of X by construction.
  exact (Homeomorph.refl X).isHomeomorph

/-- The restriction to the quotient is surjective on local rings. -/
theorem quotientι_stalkMap_surjective (x : h.quotientScheme) :
    Function.Surjective (h.quotientι.hom.stalkMap x) := by
  rw [quotientι_hom]
  exact LocallyRingedSpace.quotientι_stalkMap_surjective _ _ _ _

/-- The unique factorization through the quotient of a morphism killing `𝒥`. -/
def quotientLift (f : Y ⟶ X) (hf : 𝒥 ≤ ker f) : Y ⟶ ofScheme.obj h.quotientScheme :=
  InducedCategory.homMk (LocallyRingedSpace.quotientLift
    (h𝒥 := fun _ ↦ h.eq_bot_of_sections_eq_top) f.hom fun U _ hs ↦
    (mem_ker_sections_iff f).mp ((le_iff_sections (N₁ := 𝒥)).mp hf (op U) hs))

@[reassoc (attr := simp)]
theorem quotientLift_quotientι (f : Y ⟶ X) (hf : 𝒥 ≤ ker f) :
    h.quotientLift f hf ≫ h.quotientι = f :=
  InducedCategory.hom_ext (LocallyRingedSpace.quotientLift_quotientι
    (h𝒥 := fun _ ↦ h.eq_bot_of_sections_eq_top) f.hom fun U _ hs ↦
    (mem_ker_sections_iff f).mp ((le_iff_sections (N₁ := 𝒥)).mp hf (op U) hs))

variable {𝒦 : Y.IdealSheafData} {ℒ : Z.IdealSheafData}
  (k : 𝒦.IsIdealOfDefinition) (l : ℒ.IsIdealOfDefinition)

/-- A map of the quotient schemes over `f` exists precisely under the ideal condition. -/
theorem exists_ofScheme_map_comp_quotientι_eq_iff (f : X ⟶ Y) :
    (∃ g : h.quotientScheme ⟶ k.quotientScheme,
      ofScheme.map g ≫ k.quotientι = h.quotientι ≫ f) ↔ 𝒦.extension f ≤ 𝒥 := by
  have eker : ker (h.quotientι ≫ f) = 𝒥.contraction f := by
    rw [← contraction_ker, ker_quotientι]
  rw [extension_le_iff_le_contraction, ← eker]
  constructor
  · rintro ⟨g, e⟩
    rw [← e]
    exact k.ker_quotientι.ge.trans (ker_le_ker_comp _ _)
  · intro hf
    exact ⟨ofScheme.preimage (k.quotientLift _ hf), by rw [Functor.map_preimage,
      quotientLift_quotientι]⟩

/-- The morphism of quotient schemes induced by a morphism respecting the ideals. -/
def quotientMap (f : X ⟶ Y) (hf : 𝒦.extension f ≤ 𝒥) : h.quotientScheme ⟶ k.quotientScheme :=
  ((h.exists_ofScheme_map_comp_quotientι_eq_iff k f).mpr hf).choose

@[reassoc (attr := simp)]
theorem quotientMap_quotientι (f : X ⟶ Y) (hf : 𝒦.extension f ≤ 𝒥) :
    ofScheme.map (h.quotientMap k f hf) ≫ k.quotientι = h.quotientι ≫ f :=
  ((h.exists_ofScheme_map_comp_quotientι_eq_iff k f).mpr hf).choose_spec

/-- For nested ideals of definition the quotient map over the identity acts by the
canonical factor map on the quotient sheaves. -/
theorem quotientMap_id_toHom {ℐ : X.IdealSheafData} (i : ℐ.IsIdealOfDefinition) (hle : ℐ ≤ 𝒥) :
    (ofScheme.map (h.quotientMap i (𝟙 X) ((extension_id _).trans_le hle))).hom.toHom =
      ⟨𝟙 X.carrier, (_root_.SheafOfModules.Submodule.quotientFactor hle).hom⟩ := by
  let t : h.quotientScheme.toPresheafedSpace ⟶ i.quotientScheme.toPresheafedSpace :=
    ⟨𝟙 X.carrier, (_root_.SheafOfModules.Submodule.quotientFactor hle).hom⟩
  have ht : t ≫ i.quotientι.hom.toHom = h.quotientι.hom.toHom := by
    rw [quotientι_hom, quotientι_hom]
    -- Pushforward along the identity leaves the quotient factor map unchanged.
    exact congrArg (fun c ↦ PresheafedSpace.Hom.mk (X := h.quotientScheme.toPresheafedSpace)
      (Y := X.toPresheafedSpace) (𝟙 X.carrier) c)
      (congrArg (fun f ↦ f.hom)
        (_root_.SheafOfModules.Submodule.toQuotient_quotientFactor hle))
  let g : ofScheme.obj h.quotientScheme ⟶ ofScheme.obj i.quotientScheme :=
    InducedCategory.homMk ⟨t, fun x ↦
      LocallyRingedSpace.isLocalHom_stalkMap_of_comp_eq_of_surjective t
        i.quotientι.hom h.quotientι.hom ht x
        (i.quotientι_stalkMap_surjective _)⟩
  have hg : ofScheme.map (h.quotientMap i (𝟙 X) ((extension_id _).trans_le hle)) = g := by
    apply (cancel_mono i.quotientι).mp
    rw [quotientMap_quotientι, Category.comp_id]
    exact InducedCategory.hom_ext (LocallyRingedSpace.Hom.ext' ht.symm)
  exact congrArg (fun f ↦ f.hom.toHom) hg

/-- The quotient morphism is unique over the given formal morphism. -/
theorem quotientι_hom_ext {a b : h.quotientScheme ⟶ k.quotientScheme}
    (e : ofScheme.map a ≫ k.quotientι = ofScheme.map b ≫ k.quotientι) : a = b :=
  ofScheme.map_injective ((cancel_mono k.quotientι).mp e)

@[simp]
theorem quotientMap_id : h.quotientMap h (𝟙 X) (extension_id 𝒥).le = 𝟙 _ := by
  apply h.quotientι_hom_ext h
  rw [quotientMap_quotientι, ofScheme.map_id, Category.id_comp, Category.comp_id]

@[reassoc (attr := simp)]
theorem quotientMap_comp (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : 𝒦.extension f ≤ 𝒥) (hg : ℒ.extension g ≤ 𝒦) :
    h.quotientMap k f hf ≫ k.quotientMap l g hg =
      h.quotientMap l (f ≫ g) (by rw [extension_comp]; exact (extension_mono hg f).trans hf) := by
  apply h.quotientι_hom_ext l
  simp only [ofScheme.map_comp, Category.assoc, quotientMap_quotientι, quotientMap_quotientι_assoc]

/-- On points, the induced map of quotient schemes is the original map. -/
@[simp]
theorem quotientMap_apply (f : X ⟶ Y) (hf : 𝒦.extension f ≤ 𝒥) (x : h.quotientScheme) :
    h.quotientMap k f hf x = f.hom.base x := by
  -- Passing to formal schemes preserves the action of a scheme morphism on points.
  refine (k.quotientι_base_apply (h.quotientMap k f hf x)).symm.trans ?_
  refine Eq.trans ?_ (congrArg f.hom.base (h.quotientι_base_apply x))
  exact congrArg (fun a ↦ a.hom.base x) (h.quotientMap_quotientι k f hf)

/-- For two nested ideals of definition the transition on quotients is a closed immersion. -/
instance {ℐ : X.IdealSheafData} (i : ℐ.IsIdealOfDefinition) (hle : ℐ.extension (𝟙 X) ≤ 𝒥) :
    TauCeti.AlgebraicGeometry.IsThickening (h.quotientMap i (𝟙 X) hle) where
  surj y := ⟨y, h.quotientMap_apply i _ hle y⟩
  isClosedEmbedding := by
    rw [funext (h.quotientMap_apply i (𝟙 X) hle)]
    -- Both quotient schemes carry the topology of X, and the formal identity acts by id.
    exact (Homeomorph.refl X).isClosedEmbedding
  stalkMap_surjective x := by
    have e := congrArg (fun a ↦ forgetToLocallyRingedSpace.map a)
      ((h.quotientMap_quotientι i (𝟙 X) hle).trans (Category.comp_id _))
    rw [forgetToLocallyRingedSpace.map_comp, forgetToLocallyRingedSpace_map_ofScheme_map,
      forgetToLocallyRingedSpace_map h.quotientι] at e
    have hs := h.quotientι_stalkMap_surjective x
    -- The underlying space of a scheme viewed as formal is definitionally the same.
    erw [← e, LocallyRingedSpace.stalkMap_comp] at hs
    exact Function.Surjective.of_comp hs

/-- The quotient inclusion is invertible precisely for the zero ideal sheaf. -/
@[simp]
theorem isIso_quotientι_iff : IsIso h.quotientι ↔ 𝒥 = ⊥ := by
  constructor
  · intro hi
    exact h.ker_quotientι.symm.trans (ker_eq_bot_of_isIso _)
  · intro he
    have hle : 𝒥 ≤ ker (𝟙 X) := he.trans_le bot_le
    have : IsSplitEpi h.quotientι := ⟨⟨h.quotientLift _ hle, h.quotientLift_quotientι _ hle⟩⟩
    exact isIso_of_mono_of_isSplitEpi _

end IsIdealOfDefinition

end IdealSheafData

/-! ## Affine quotients -/

open IdealSheafData

variable {A : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [IsAdicRing A] {J : Ideal A} (hJ : IsAdic J)

variable {𝒥 𝒦 : (ofSpf A).IdealSheafData} (j : 𝒥.IsIdealOfDefinition)

/-- The quotient of `Spf A` by an ideal sheaf identified with `J^Δ` is `Spec (A ⧸ J)`. -/
def specQuotientIsoQuotientScheme (eJ : 𝒥 = Spf.idealSheaf (IsAdicRing.ideal_spec A).2.1 hJ) :
    Spec (.of (A ⧸ J)) ≅ j.quotientScheme := by
  subst 𝒥
  exact Scheme.forgetToLocallyRingedSpace.preimageIso (Spf.specQuotientIsoQuotient hJ)

variable (eJ : 𝒥 = Spf.idealSheaf (IsAdicRing.ideal_spec A).2.1 hJ)

/-- The affine quotient identification lies over the formal spectrum. -/
@[reassoc (attr := simp)]
theorem specQuotientIsoQuotientScheme_hom_quotientι :
    ofScheme.map (specQuotientIsoQuotientScheme hJ j eJ).hom ≫ j.quotientι =
      specQuotientι hJ := by
  subst 𝒥
  apply forgetToLocallyRingedSpace.map_injective
  -- The formal atlas and the scheme atlas leave the underlying locally ringed space unchanged.
  erw [Functor.map_comp, forgetToLocallyRingedSpace_map_ofScheme_map,
    forgetToLocallyRingedSpace_map_specQuotientι, forgetToLocallyRingedSpace_map,
    j.quotientι_hom]
  have ei : (specQuotientIsoQuotientScheme hJ j rfl).hom.toLRSHom =
      (Spf.specQuotientIsoQuotient hJ).hom :=
    Scheme.forgetToLocallyRingedSpace.map_preimage _
  erw [ei]
  exact Spf.specQuotientIsoQuotient_hom_quotientι hJ

/-- For nested ideals of definition, the map of affine quotients is induced by reduction
from `A ⧸ J` to `A ⧸ K`. -/
@[reassoc]
theorem specQuotientIsoQuotientScheme_hom_quotientMap {K : Ideal A} (hK : IsAdic K)
    (k : 𝒦.IsIdealOfDefinition) (eK : 𝒦 = Spf.idealSheaf (IsAdicRing.ideal_spec A).2.1 hK)
    (hJK : J ≤ K) :
    (specQuotientIsoQuotientScheme hK k eK).hom ≫
        k.quotientMap j (𝟙 _) (by
          rw [extension_id, eJ, eK]
          exact Spf.idealSheaf_mono _ hJ hK hJK) =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor hJK)) ≫
        (specQuotientIsoQuotientScheme hJ j eJ).hom := by
  apply ofScheme.map_injective
  rw [← cancel_mono j.quotientι]
  simp only [ofScheme.map_comp, Category.assoc, IsIdealOfDefinition.quotientMap_quotientι,
    Category.comp_id, specQuotientIsoQuotientScheme_hom_quotientι]
  apply forgetToLocallyRingedSpace.map_injective
  simp only [forgetToLocallyRingedSpace.map_comp, forgetToLocallyRingedSpace_map_specQuotientι,
    forgetToLocallyRingedSpace_map_ofScheme_map]
  exact (Spf.fromSpecQuotient_naturality hJ hK hJK).symm

end TauCeti.FormalScheme
