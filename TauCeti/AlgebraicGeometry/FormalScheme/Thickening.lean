/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FormalScheme.Quotient
public import TauCeti.AlgebraicGeometry.FormalScheme.SchemeOverSpf.Basic
public import TauCeti.AlgebraicGeometry.FormalScheme.Noetherian
public import TauCeti.AlgebraicGeometry.Morphisms.Thickening

/-!
# Thickenings of a formal scheme

An ideal of definition `𝒥` on a formal scheme `X` cuts out an ordinary scheme on the same
space. Over a chart `Spf A` where the ideal is `J^Δ`, the quotient has an open chart
`Spec (A ⧸ J)`. The comparison on local rings uses the stalk of the extension of an ideal
sheaf and the surjectivity on stalks of both quotient projections.

Applying this construction to the positive powers of `𝒥` gives the infinitesimal
neighbourhoods of the first quotient in `X`. The closed immersions between them form
`thickeningDiagram`, with a canonical cocone in formal schemes. A formal morphism lifts
to a unique compatible family over it exactly when it respects the two ideals of definition
(`existsUnique_mapThickening_iff`).

We use Mathlib's `LocallyRingedSpace.IsOpenImmersion.scheme` to assemble the affine cover
and `Spf.specQuotientIsoQuotient` to compute the affine thickenings.

## References

* A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique I*, Ch. I, §10.5.
* K. Fujiwara and F. Kato, *Foundations of Rigid Geometry I*, Ch. I, §1.1(d).
-/

public noncomputable section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry
open TauCeti.SheafOfModules SheafOfModules.Submodule

universe u

namespace TauCeti.FormalScheme

variable {X Y Z : FormalScheme.{u}} {𝒥 : X.IdealSheafData}

namespace IdealSheafData

/-- Positive powers of an ideal of definition are ideals of definition. -/
theorem IsIdealOfDefinition.pow (h : 𝒥.IsIdealOfDefinition) {n : ℕ} (hn : 0 < n) :
    IsIdealOfDefinition (𝒥 ^ n) := by
  apply isIdealOfDefinition_iff.mpr
  intro x
  obtain ⟨A, _, _, _, _, f, hf, hx, J, hJ, e⟩ := isIdealOfDefinition_iff.mp h x
  refine ⟨A, inferInstance, inferInstance, inferInstance, inferInstance, f, hf, hx,
    J ^ n, is_ideal_adic_pow hJ hn, ?_⟩
  rw [extension_pow, e]
  exact (Spf.idealSheaf_pow _ (IsAdicRing.ideal_spec A).1 hJ hn).symm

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

/-- The lift of a chart of the quotient is an open immersion if it gives precisely
the prescribed quotient on local rings. -/
private theorem isOpenImmersion_lift {T : LocallyRingedSpace.{u}}
    (g : T ⟶ X.toLocallyRingedSpace)
    (hb : Topology.IsOpenEmbedding g.base) (hs : ∀ y, Function.Surjective (g.stalkMap y))
    (hk : ∀ y, RingHom.ker (g.stalkMap y).hom = 𝒥.stalkIdeal (R := X.sheaf) (g.base y))
    (φ : T ⟶ X.toLocallyRingedSpace.quotient 𝒥
      fun _ ↦ h.eq_bot_of_sections_eq_top)
    (e : φ ≫ X.toLocallyRingedSpace.quotientι 𝒥 _ = g) :
    LocallyRingedSpace.IsOpenImmersion φ := by
  subst g
  let ι := X.toLocallyRingedSpace.quotientι 𝒥 fun _ ↦ h.eq_bot_of_sections_eq_top
  -- The quotient projection is the identity on points.
  refine LocallyRingedSpace.IsOpenImmersion.of_stalk_iso φ hb (stalk_iso := fun y ↦
    (ConcreteCategory.isIso_iff_bijective _).mpr
      (LocallyRingedSpace.stalkMap_bijective_of_comp φ ι y
        (LocallyRingedSpace.quotientι_stalkMap_surjective _ _ _ _) (hs y) ?_))
  intro b hb
  obtain ⟨U, hy, s, hs, rfl⟩ := mem_stalkIdeal_iff.mp ((hk y).le (RingHom.mem_ker.mpr hb))
  refine (LocallyRingedSpace.stalkMap_germ_apply ι U (φ.base y) hy s).trans ?_
  rw [(LocallyRingedSpace.quotientι_c_app_eq_zero_iff _ _ _).mpr hs, map_zero]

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
    exact ⟨z, congrArg f.hom.base hz⟩
  · have : LocallyRingedSpace.IsOpenImmersion (forgetToLocallyRingedSpace.map f) := hf
    refine isOpenImmersion_lift h (g.hom ≫ f.hom)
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

/-- The quotient morphism leaves the underlying topological space unchanged. -/
theorem isHomeomorph_quotientι : IsHomeomorph h.quotientι.hom.base := by
  rw [quotientι_hom]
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
theorem exists_quotientMap_iff (f : X ⟶ Y) :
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
  ((h.exists_quotientMap_iff k f).mpr hf).choose

@[reassoc (attr := simp)]
theorem quotientMap_quotientι (f : X ⟶ Y) (hf : 𝒦.extension f ≤ 𝒥) :
    ofScheme.map (h.quotientMap k f hf) ≫ k.quotientι = h.quotientι ≫ f :=
  ((h.exists_quotientMap_iff k f).mpr hf).choose_spec

/-- The quotient morphism is unique over the given formal morphism. -/
theorem quotientMap_ext {a b : h.quotientScheme ⟶ k.quotientScheme}
    (e : ofScheme.map a ≫ k.quotientι = ofScheme.map b ≫ k.quotientι) : a = b :=
  ofScheme.map_injective ((cancel_mono k.quotientι).mp e)

@[simp]
theorem quotientMap_id : h.quotientMap h (𝟙 X) (extension_id 𝒥).le = 𝟙 _ := by
  apply h.quotientMap_ext h
  rw [quotientMap_quotientι, ofScheme.map_id, Category.id_comp, Category.comp_id]

@[reassoc (attr := simp)]
theorem quotientMap_comp (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : 𝒦.extension f ≤ 𝒥) (hg : ℒ.extension g ≤ 𝒦) :
    h.quotientMap k f hf ≫ k.quotientMap l g hg =
      h.quotientMap l (f ≫ g) (by rw [extension_comp]; exact (extension_mono hg f).trans hf) := by
  apply h.quotientMap_ext l
  simp only [ofScheme.map_comp, Category.assoc, quotientMap_quotientι, quotientMap_quotientι_assoc]

/-- On points, the induced map of quotient schemes is the original map. -/
@[simp]
theorem quotientMap_apply (f : X ⟶ Y) (hf : 𝒦.extension f ≤ 𝒥) (x : h.quotientScheme) :
    h.quotientMap k f hf x = f.hom.base x := by
  have e := congrArg (fun a ↦ forgetToLocallyRingedSpace.map a) (h.quotientMap_quotientι k f hf)
  simp only [forgetToLocallyRingedSpace.map_comp, forgetToLocallyRingedSpace_map_ofScheme_map] at e
  -- The two quotient projections are identities on the underlying spaces.
  exact congrArg (fun a ↦ a.base x) e

/-- For two nested ideals of definition the transition on quotients is a closed immersion. -/
instance {ℐ : X.IdealSheafData} (i : ℐ.IsIdealOfDefinition) (hle : ℐ.extension (𝟙 X) ≤ 𝒥) :
    TauCeti.AlgebraicGeometry.IsThickening (h.quotientMap i (𝟙 X) hle) where
  surj y := ⟨y, h.quotientMap_apply i _ hle y⟩
  isClosedEmbedding := by
    rw [funext (h.quotientMap_apply i (𝟙 X) hle)]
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

open IdealSheafData

/-! ## The system of thickenings -/

variable (h : 𝒥.IsIdealOfDefinition) {m n r : ℕ}

/-- The `n`th thickening of a formal scheme along an ideal of definition is the ordinary
scheme with structure sheaf `O_X / 𝒥^(n+1)`. The abbreviation retains the quotient scheme API. -/
abbrev thickening (n : ℕ) : Scheme.{u} :=
  (h.pow (Nat.succ_pos n)).quotientScheme

/-- The inclusion of the `n`th thickening into the formal scheme. As a quotient inclusion
it is a monomorphism, a homeomorphism on points and surjective on stalks. -/
abbrev thickeningι (n : ℕ) : ofScheme.obj (thickening h n) ⟶ X :=
  (h.pow (Nat.succ_pos n)).quotientι

/-- The transition from the smaller to the larger infinitesimal neighbourhood. -/
def thickeningMap (hmn : m ≤ n) : thickening h m ⟶ thickening h n :=
  (h.pow (Nat.succ_pos m)).quotientMap (h.pow (Nat.succ_pos n)) (𝟙 X)
    ((extension_id _).trans_le
      (SheafOfModules.Submodule.pow_le_pow_right 𝒥 (Nat.succ_le_succ hmn)))

instance (hmn : m ≤ n) :
    TauCeti.AlgebraicGeometry.IsThickening (thickeningMap h hmn) := by
  unfold thickeningMap
  infer_instance

/-- The transitions are morphisms over the original formal scheme. -/
@[reassoc (attr := simp)]
theorem thickeningMap_thickeningι (hmn : m ≤ n) :
    ofScheme.map (thickeningMap h hmn) ≫ thickeningι h n = thickeningι h m := by
  unfold thickeningMap thickeningι
  rw [IsIdealOfDefinition.quotientMap_quotientι, Category.comp_id]

@[simp]
theorem thickeningMap_refl (n : ℕ) : thickeningMap h (le_refl n) = 𝟙 _ :=
  (h.pow (Nat.succ_pos n)).quotientMap_id

@[reassoc (attr := simp)]
theorem thickeningMap_comp (hmn : m ≤ n) (hnr : n ≤ r) :
    thickeningMap h hmn ≫ thickeningMap h hnr = thickeningMap h (hmn.trans hnr) := by
  apply ofScheme.map_injective
  apply (cancel_mono (thickeningι h r)).mp
  simp only [ofScheme.map_comp, Category.assoc, thickeningMap_thickeningι]

/-- The increasing sequence of ordinary schemes cut out by powers of `𝒥`.
Its objects reduce to the individual thickenings for constructing natural transformations. -/
@[expose, simps]
def thickeningDiagram : ℕ ⥤ Scheme.{u} where
  obj := thickening h
  map i := thickeningMap h (leOfHom i)
  map_id _ := thickeningMap_refl h _
  map_comp _ _ := (thickeningMap_comp h _ _).symm

/-- The inclusions of all thickenings into the original formal scheme.
The vertex reduces to `X` so morphisms out of `X` can be used directly. -/
@[expose, simps]
def thickeningCocone : Limits.Cocone (thickeningDiagram h ⋙ ofScheme) where
  pt := X
  ι :=
    { app := thickeningι h
      naturality := fun _ _ f ↦ (thickeningMap_thickeningι h (leOfHom f)).trans
        (Category.comp_id _).symm }

/-! ## Morphisms of systems -/

variable {𝒦 : Y.IdealSheafData} (k : 𝒦.IsIdealOfDefinition) (f : X ⟶ Y) (hf : 𝒦.extension f ≤ 𝒥)

include hf in
/-- A morphism respecting two ideal sheaves also respects their powers. -/
theorem IdealSheafData.extension_pow_le (n : ℕ) : (𝒦 ^ n).extension f ≤ 𝒥 ^ n := by
  rw [extension_pow]
  exact pow_le_pow_left hf n

/-- The morphism on infinitesimal neighbourhoods induced by a morphism respecting
the chosen ideals of definition. -/
def mapThickening : thickeningDiagram h ⟶ thickeningDiagram k where
  app n := (h.pow (Nat.succ_pos n)).quotientMap (k.pow (Nat.succ_pos n)) f
    (extension_pow_le f hf _)
  naturality i j a := by
    apply (h.pow (Nat.succ_pos i)).quotientMap_ext (k.pow (Nat.succ_pos j))
    -- Components of the diagram are the power quotients by definition.
    simp only [thickeningDiagram, ofScheme.map_comp, Category.assoc, thickeningMap,
      IsIdealOfDefinition.quotientMap_quotientι, IsIdealOfDefinition.quotientMap_quotientι_assoc,
      Category.id_comp, Category.comp_id]

/-- At each level the map is induced by passing to the quotient by the corresponding power.
Use this explicitly to keep the compatibility with `thickeningι` available to simplification. -/
theorem mapThickening_app (n : ℕ) :
    (mapThickening h k f hf).app n =
      (h.pow (Nat.succ_pos n)).quotientMap (k.pow (Nat.succ_pos n)) f
        (extension_pow_le f hf _) := (rfl)

/-- Each level of the induced natural transformation lies over the given morphism. -/
@[simp]
theorem mapThickening_app_thickeningι (n : ℕ) :
    ofScheme.map ((mapThickening h k f hf).app n) ≫ thickeningι k n = thickeningι h n ≫ f :=
  IsIdealOfDefinition.quotientMap_quotientι (h.pow (Nat.succ_pos n)) (k.pow (Nat.succ_pos n)) f
    (extension_pow_le f hf _)

/-- The ideal condition is necessary and sufficient for a compatible family of maps
over `f` to exist. Such a family is unique. -/
theorem existsUnique_mapThickening_iff :
    (∃! g : thickeningDiagram h ⟶ thickeningDiagram k,
      ∀ n, ofScheme.map (g.app n) ≫ thickeningι k n = thickeningι h n ≫ f) ↔
      𝒦.extension f ≤ 𝒥 := by
  constructor
  · rintro ⟨g, hg, -⟩
    have h₀ := ((h.pow (Nat.succ_pos 0)).exists_quotientMap_iff (k.pow (Nat.succ_pos 0)) f).mp
      ⟨g.app 0, hg 0⟩
    simpa only [pow_one] using h₀
  · intro he
    refine ⟨mapThickening h k f he, mapThickening_app_thickeningι h k f he, fun g hg ↦ ?_⟩
    ext n : 2
    apply ofScheme.map_injective
    apply (cancel_mono (thickeningι k n)).mp
    exact (hg n).trans (mapThickening_app_thickeningι h k f he n).symm

@[simp]
theorem mapThickening_id : mapThickening h h (𝟙 X) (extension_id _).le = 𝟙 _ := by
  ext n : 2
  exact (h.pow (Nat.succ_pos n)).quotientMap_id

@[reassoc (attr := simp)]
theorem mapThickening_comp {ℒ : Z.IdealSheafData} (l : ℒ.IsIdealOfDefinition)
    (g : Y ⟶ Z) (hg : ℒ.extension g ≤ 𝒦) :
    mapThickening h k f hf ≫ mapThickening k l g hg =
      mapThickening h l (f ≫ g) (by rw [extension_comp]; exact (extension_mono hg f).trans hf) := by
  ext n : 2
  exact (h.pow (Nat.succ_pos n)).quotientMap_comp (k.pow (Nat.succ_pos n))
    (l.pow (Nat.succ_pos n)) f g (extension_pow_le f hf _) (extension_pow_le g hg _)

/-! ## Affine and discrete computations -/

section Affine

variable {A : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [IsAdicRing A] {J : Ideal A} (hJ : IsAdic J)

private theorem exists_specQuotientIso {𝒦 : (ofSpf A).IdealSheafData}
    (k : 𝒦.IsIdealOfDefinition) (e : 𝒦 = Spf.idealSheaf (IsAdicRing.ideal_spec A).2.1 hJ) :
    ∃ i : Spec (.of (A ⧸ J)) ≅ k.quotientScheme,
      ofScheme.map i.hom ≫ k.quotientι = specQuotientι hJ := by
  subst 𝒦
  let i : Spec (.of (A ⧸ J)) ≅ k.quotientScheme :=
    Scheme.forgetToLocallyRingedSpace.preimageIso (Spf.specQuotientIsoQuotient hJ)
  refine ⟨i, forgetToLocallyRingedSpace.map_injective ?_⟩
  -- The formal atlas and the scheme atlas leave the underlying locally ringed space unchanged.
  erw [Functor.map_comp, forgetToLocallyRingedSpace_map_ofScheme_map,
    forgetToLocallyRingedSpace_map_specQuotientι, forgetToLocallyRingedSpace_map,
    k.quotientι_hom]
  have ei : i.hom.toLRSHom = (Spf.specQuotientIsoQuotient hJ).hom :=
    Scheme.forgetToLocallyRingedSpace.map_preimage _
  erw [ei]
  exact Spf.specQuotientIsoQuotient_hom_quotientι hJ

private theorem exists_specQuotientIsoThickening (n : ℕ) :
    ∃ i : Spec (.of (A ⧸ J ^ (n + 1))) ≅ thickening (isIdealOfDefinition_idealSheaf hJ) n,
      ofScheme.map i.hom ≫ thickeningι (isIdealOfDefinition_idealSheaf hJ) n =
        specQuotientι (is_ideal_adic_pow hJ (Nat.succ_pos n)) :=
  exists_specQuotientIso _ _ (Spf.idealSheaf_pow _ (IsAdicRing.ideal_spec A).1 hJ
    (Nat.succ_pos n)).symm

/-- The `n`th thickening of `Spf A` along `J^Δ` is the affine scheme `Spec (A ⧸ J^(n+1))`. -/
def specQuotientIsoThickening (n : ℕ) :
    Spec (.of (A ⧸ J ^ (n + 1))) ≅ thickening (isIdealOfDefinition_idealSheaf hJ) n :=
  (exists_specQuotientIsoThickening hJ n).choose

/-- The affine identification respects the inclusion into the formal spectrum. -/
@[reassoc (attr := simp)]
theorem specQuotientIsoThickening_hom_thickeningι (n : ℕ) :
    ofScheme.map (specQuotientIsoThickening hJ n).hom ≫
      thickeningι (isIdealOfDefinition_idealSheaf hJ) n =
        specQuotientι (is_ideal_adic_pow hJ (Nat.succ_pos n)) :=
  (exists_specQuotientIsoThickening hJ n).choose_spec

/-- In affine coordinates the transition is induced by reduction from `J^(n+1)` to `J^(m+1)`. -/
@[reassoc]
theorem specQuotientIsoThickening_hom_thickeningMap (hmn : m ≤ n) :
    (specQuotientIsoThickening hJ m).hom ≫ thickeningMap (isIdealOfDefinition_idealSheaf hJ) hmn =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor
        (Ideal.pow_le_pow_right (I := J) (Nat.succ_le_succ hmn)))) ≫
          (specQuotientIsoThickening hJ n).hom := by
  apply ofScheme.map_injective
  rw [← cancel_mono (thickeningι (isIdealOfDefinition_idealSheaf hJ) n)]
  -- Identify the ideal sheaf of the formal spectrum with that of its structure sheaf.
  simp only [ofScheme.map_comp, Category.assoc]
  erw [thickeningMap_thickeningι]
  simp only [specQuotientIsoThickening_hom_thickeningι]
  apply forgetToLocallyRingedSpace.map_injective
  simp only [forgetToLocallyRingedSpace.map_comp, forgetToLocallyRingedSpace_map_specQuotientι,
    forgetToLocallyRingedSpace_map_ofScheme_map]
  exact (Spf.fromSpecQuotient_naturality (is_ideal_adic_pow hJ (Nat.succ_pos n))
    (is_ideal_adic_pow hJ (Nat.succ_pos m)) (Ideal.pow_le_pow_right (Nat.succ_le_succ hmn))).symm

end Affine

/-- For an ordinary scheme every thickening along zero is the original scheme. -/
instance (W : Scheme.{u}) (n : ℕ) :
    IsIso (thickeningι W.isIdealOfDefinition_bot_toFormalScheme n) := by
  apply (IsIdealOfDefinition.isIso_quotientι_iff _).mpr
  rw [← zero_eq_bot (R := W.toFormalScheme.sheaf), zero_pow (Nat.succ_ne_zero _)]

end TauCeti.FormalScheme
