/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FormalScheme.Quotient

/-!
# Thickenings of a formal scheme

An ideal of definition `𝒥` on a formal scheme `X` cuts out an ordinary scheme on the same
space. Applying `IdealSheafData.IsIdealOfDefinition.quotientScheme` to the positive powers
of `𝒥` gives the infinitesimal neighbourhoods of the first quotient in `X`.
The closed immersions between them form `thickeningDiagram`, with a canonical cocone
in formal schemes. A formal morphism lifts to a unique compatible family over it exactly
when it respects the two ideals of definition
(`existsUnique_ofScheme_map_app_comp_thickeningι_eq_iff`).

When the target ideal is extended from the base, `restrictRelativeThickeningHom`
restricts a single relative morphism to any lower level.

On `Spf A`, the affine comparison `specQuotientIsoQuotientScheme` identifies the transitions
with the maps induced by reduction modulo smaller powers of the ideal of definition.

The structure sheaves `O_X ⧸ 𝒥 ^ (n + 1)` of the thickenings live on the common underlying space
of `X` and form the inverse system `thickeningSheafDiagram`, receiving the projections
`thickeningSheafCone` from `O_X`. This cone is a limit
(`IdealSheafData.IsIdealOfDefinition.isLimitThickeningSheafCone`), so
`O_X ≅ lim_n O_X ⧸ 𝒥 ^ (n + 1)` as sheaves of rings (`structureSheafIsoLimit`). On sections this
says that a section of `O_X` lying in every power of `𝒥` vanishes
(`IdealSheafData.IsIdealOfDefinition.eq_zero_of_forall_mem_pow`), so that sections of `O_X` are
determined by their images in all thickenings (`IdealSheafData.IsIdealOfDefinition.sections_ext`),
and that compatible sections of all thickenings lift to `O_X`
(`IdealSheafData.IsIdealOfDefinition.exists_toQuotient_eq`). Both
are local: on an open chart `Spf A` along which `𝒥` is `J^Δ`, the thickenings are
`Spec (A ⧸ J ^ (n + 1))` and the statements are the limit description of the structure sheaf of
`Spf A`, for the powers of an arbitrary ideal of definition `J`
(`Spf.structureSheaf.sections_ext_pow`, `Spf.structureSheaf.exists_toQuotientSheaf_pow_eq`).
No noetherian hypothesis is needed. The limit is the input to the description of `X` as the colimit
of its thickenings.

## References

* A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique I*, Ch. I,
  §§10.5–10.6, especially 10.5.3, 10.5.6 and 10.6.7.
* K. Fujiwara and F. Kato, *Foundations of Rigid Geometry I*, Ch. I, §1.1(d).
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace TauCeti.FormalScheme

variable {X Y Z : FormalScheme.{u}} {𝒥 : X.IdealSheafData}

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
def thickeningTransition (hmn : m ≤ n) : thickening h m ⟶ thickening h n :=
  (h.pow (Nat.succ_pos m)).quotientMap (h.pow (Nat.succ_pos n)) (𝟙 X)
    ((extension_id _).trans_le
      (SheafOfModules.Submodule.pow_le_pow_right 𝒥 (Nat.succ_le_succ hmn)))

/-- Each transition fixes the points of the underlying space. -/
@[simp]
theorem thickeningTransition_apply (hmn : m ≤ n) (x : X) :
    thickeningTransition h hmn x = x := by
  -- The formal identity acts by the identity on the common underlying space.
  unfold thickeningTransition
  exact (h.pow (Nat.succ_pos m)).quotientMap_apply (h.pow (Nat.succ_pos n)) (𝟙 X) _ x

instance (hmn : m ≤ n) :
    TauCeti.AlgebraicGeometry.IsThickening (thickeningTransition h hmn) := by
  unfold thickeningTransition
  infer_instance

/-- The transitions are morphisms over the original formal scheme. -/
@[reassoc (attr := simp)]
theorem thickeningTransition_thickeningι (hmn : m ≤ n) :
    ofScheme.map (thickeningTransition h hmn) ≫ thickeningι h n = thickeningι h m := by
  unfold thickeningTransition thickeningι
  rw [IsIdealOfDefinition.quotientMap_quotientι, Category.comp_id]

@[simp]
theorem thickeningTransition_refl (n : ℕ) : thickeningTransition h (le_refl n) = 𝟙 _ :=
  (h.pow (Nat.succ_pos n)).quotientMap_id

@[reassoc (attr := simp)]
theorem thickeningTransition_comp (hmn : m ≤ n) (hnr : n ≤ r) :
    thickeningTransition h hmn ≫ thickeningTransition h hnr =
      thickeningTransition h (hmn.trans hnr) := by
  apply ofScheme.map_injective
  apply (cancel_mono (thickeningι h r)).mp
  simp only [ofScheme.map_comp, Category.assoc, thickeningTransition_thickeningι]

/-- The increasing sequence of ordinary schemes cut out by powers of `𝒥`.
The abbreviation lets reassociation and simplification recognize the objects of the diagram
as the individual thickenings in composites with `thickeningι`. -/
@[simps]
abbrev thickeningDiagram : ℕ ⥤ Scheme.{u} where
  obj := thickening h
  map i := thickeningTransition h (leOfHom i)
  map_id _ := thickeningTransition_refl h _
  map_comp _ _ := (thickeningTransition_comp h _ _).symm

/-- The inclusions of all thickenings into the original formal scheme.
The vertex reduces to `X` so morphisms out of `X` can be used directly. -/
@[expose, simps]
def thickeningCocone : Limits.Cocone (thickeningDiagram h ⋙ ofScheme) where
  pt := X
  ι :=
    { app := thickeningι h
      naturality := fun _ _ f ↦ (thickeningTransition_thickeningι h (leOfHom f)).trans
        (Category.comp_id _).symm }

/-! ## Morphisms of systems -/

variable {𝒦 : Y.IdealSheafData} (k : 𝒦.IsIdealOfDefinition) (f : X ⟶ Y) (hf : 𝒦.extension f ≤ 𝒥)

/-- The morphism on infinitesimal neighbourhoods induced by a morphism respecting
the chosen ideals of definition. -/
def mapThickening : thickeningDiagram h ⟶ thickeningDiagram k where
  app n := (h.pow (Nat.succ_pos n)).quotientMap (k.pow (Nat.succ_pos n)) f
    (extension_pow_le f hf _)
  naturality i j a := by
    apply (h.pow (Nat.succ_pos i)).quotientι_hom_ext (k.pow (Nat.succ_pos j))
    -- Components of the diagram are the power quotients by definition.
    simp only [thickeningDiagram, ofScheme.map_comp, Category.assoc, thickeningTransition,
      IsIdealOfDefinition.quotientMap_quotientι, IsIdealOfDefinition.quotientMap_quotientι_assoc,
      Category.id_comp, Category.comp_id]

/-- At each level the map is induced by passing to the quotient by the corresponding power.
Use this explicitly to keep the compatibility with `thickeningι` available to simplification. -/
theorem mapThickening_app (n : ℕ) :
    (mapThickening h k f hf).app n =
      (h.pow (Nat.succ_pos n)).quotientMap (k.pow (Nat.succ_pos n)) f
        (extension_pow_le f hf _) := (rfl)

-- Simplify the application before reducing the diagram objects to individual quotients.
/-- On points every component acts by the underlying map of the formal morphism. -/
@[simp↓]
theorem mapThickening_app_apply (n : ℕ) (x : thickening h n) :
    (mapThickening h k f hf).app n x = f.hom.base x := by
  rw [mapThickening_app]
  exact (h.pow (Nat.succ_pos n)).quotientMap_apply (k.pow (Nat.succ_pos n)) f
    (extension_pow_le f hf _) x

/-- Each level of the induced natural transformation lies over the given morphism. -/
@[reassoc (attr := simp)]
theorem mapThickening_app_thickeningι (n : ℕ) :
    ofScheme.map ((mapThickening h k f hf).app n) ≫ thickeningι k n = thickeningι h n ≫ f := by
  rw [mapThickening_app]
  exact (h.pow (Nat.succ_pos n)).quotientMap_quotientι (k.pow (Nat.succ_pos n)) f
    (extension_pow_le f hf _)

/-- The ideal condition is necessary and sufficient for a compatible family of maps
over `f` to exist. Such a family is unique. -/
theorem existsUnique_ofScheme_map_app_comp_thickeningι_eq_iff :
    (∃! g : thickeningDiagram h ⟶ thickeningDiagram k,
      ∀ n, ofScheme.map (g.app n) ≫ thickeningι k n = thickeningι h n ≫ f) ↔
      𝒦.extension f ≤ 𝒥 := by
  constructor
  · rintro ⟨g, hg, -⟩
    have h₀ := ((h.pow (Nat.succ_pos 0)).exists_ofScheme_map_comp_quotientι_eq_iff
      (k.pow (Nat.succ_pos 0)) f).mp ⟨g.app 0, hg 0⟩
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
  rw [mapThickening_app, NatTrans.id_app]
  exact (h.pow (Nat.succ_pos n)).quotientMap_id

@[reassoc (attr := simp)]
theorem mapThickening_comp {ℒ : Z.IdealSheafData} (l : ℒ.IsIdealOfDefinition)
    (g : Y ⟶ Z) (hg : ℒ.extension g ≤ 𝒦) :
    mapThickening h k f hf ≫ mapThickening k l g hg =
      mapThickening h l (f ≫ g) (by rw [extension_comp]; exact (extension_mono hg f).trans hf) := by
  ext n : 2
  rw [NatTrans.comp_app, mapThickening_app, mapThickening_app, mapThickening_app]
  exact (h.pow (Nat.succ_pos n)).quotientMap_comp (k.pow (Nat.succ_pos n))
    (l.pow (Nat.succ_pos n)) f g (extension_pow_le f hf _) (extension_pow_le g hg _)

/-! ## Restriction of relative morphisms -/

section Relative

variable {S : FormalScheme.{u}} {ℒ : S.IdealSheafData} (l : ℒ.IsIdealOfDefinition)
  {p : X ⟶ S} {q : Y ⟶ S} (hp : ℒ.extension p ≤ 𝒥) (hq : ℒ.extension q = 𝒦)

/-- Morphisms of the individual thickenings over the corresponding base thickening. -/
abbrev RelativeThickeningHom (hq' : ℒ.extension q ≤ 𝒦) (n : ℕ) :=
  { a : thickening h n ⟶ thickening k n //
    a ≫ (mapThickening k l q hq').app n = (mapThickening h l p hp).app n }

private theorem exists_relativeThickeningHom (hmn : m ≤ n)
    (a : RelativeThickeningHom h k l hp hq.le n) :
    ∃ b : RelativeThickeningHom h k l hp hq.le m,
      b.val ≫ thickeningTransition k hmn = thickeningTransition h hmn ≫ a.val := by
  let t := ofScheme.map (thickeningTransition h hmn ≫ a.val) ≫ thickeningι k n
  have ht : t ≫ q = thickeningι h m ≫ p := by
    have e := congrArg ofScheme.map a.property
    rw [Functor.map_comp] at e
    unfold t
    rw [Functor.map_comp, Category.assoc, Category.assoc,
      ← mapThickening_app_thickeningι k l q hq.le, ← Category.assoc (ofScheme.map a.val), e,
      mapThickening_app_thickeningι, thickeningTransition_thickeningι_assoc]
  have hk : 𝒦 ^ (m + 1) ≤ ker t := by
    rw [← hq, ← extension_pow, extension_le_iff_le_contraction, contraction_ker, ht,
      ← contraction_ker, ← extension_le_iff_le_contraction, IsIdealOfDefinition.ker_quotientι]
    exact extension_pow_le p hp _
  let b := ofScheme.preimage ((k.pow (Nat.succ_pos m)).quotientLift t hk)
  have hb : ofScheme.map b ≫ thickeningι k m = t := by
    unfold b
    rw [Functor.map_preimage]
    exact (k.pow (Nat.succ_pos m)).quotientLift_quotientι t hk
  refine ⟨⟨b, ?_⟩, ?_⟩
  · apply ofScheme.map_injective
    apply (cancel_mono (thickeningι l m)).mp
    rw [Functor.map_comp, Category.assoc, mapThickening_app_thickeningι,
      ← Category.assoc, hb, ht, mapThickening_app_thickeningι]
  · apply ofScheme.map_injective
    apply (cancel_mono (thickeningι k n)).mp
    rw [Functor.map_comp, Category.assoc, thickeningTransition_thickeningι, hb]

/-- Restrict a morphism over the base at level `n` to level `m ≤ n` by factoring
through the target thickening. Only the target ideal must come from the base. -/
def restrictRelativeThickeningHom (hmn : m ≤ n)
    (a : RelativeThickeningHom h k l hp hq.le n) : RelativeThickeningHom h k l hp hq.le m :=
  (exists_relativeThickeningHom h k l hp hq hmn a).choose

@[reassoc (attr := simp)]
theorem restrictRelativeThickeningHom_thickeningTransition (hmn : m ≤ n)
    (a : RelativeThickeningHom h k l hp hq.le n) :
    (restrictRelativeThickeningHom h k l hp hq hmn a).val ≫ thickeningTransition k hmn =
      thickeningTransition h hmn ≫ a.val :=
  (exists_relativeThickeningHom h k l hp hq hmn a).choose_spec

/-- The factorization is unique even among all scheme morphisms. -/
theorem restrictRelativeThickeningHom_eq_iff (hmn : m ≤ n)
    (a : RelativeThickeningHom h k l hp hq.le n) (b : thickening h m ⟶ thickening k m) :
    (restrictRelativeThickeningHom h k l hp hq hmn a).val = b ↔
      thickeningTransition h hmn ≫ a.val = b ≫ thickeningTransition k hmn := by
  rw [← restrictRelativeThickeningHom_thickeningTransition h k l hp hq hmn a, cancel_mono]

@[simp]
theorem restrictRelativeThickeningHom_refl (a : RelativeThickeningHom h k l hp hq.le n) :
    restrictRelativeThickeningHom h k l hp hq (le_refl n) a = a := by
  apply Subtype.ext
  rw [restrictRelativeThickeningHom_eq_iff]
  simp

@[simp]
theorem restrictRelativeThickeningHom_trans (hmn : m ≤ n) (hnr : n ≤ r)
    (a : RelativeThickeningHom h k l hp hq.le r) :
    restrictRelativeThickeningHom h k l hp hq hmn
      (restrictRelativeThickeningHom h k l hp hq hnr a) =
        restrictRelativeThickeningHom h k l hp hq (hmn.trans hnr) a := by
  symm
  apply Subtype.ext
  rw [restrictRelativeThickeningHom_eq_iff, ← thickeningTransition_comp k hmn hnr,
    ← Category.assoc, restrictRelativeThickeningHom_thickeningTransition, Category.assoc,
    restrictRelativeThickeningHom_thickeningTransition, thickeningTransition_comp_assoc]

end Relative

/-! ## Affine and discrete computations -/

section Affine

variable {A : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [IsAdicRing A] {J : Ideal A} (hJ : IsAdic J)

/-- The `n`th thickening of `Spf A` along `J^Δ` is the affine scheme `Spec (A ⧸ J^(n+1))`. -/
def specQuotientIsoThickening (n : ℕ) :
    Spec (.of (A ⧸ J ^ (n + 1))) ≅ thickening (isIdealOfDefinition_idealSheaf hJ) n :=
  specQuotientIsoQuotientScheme (is_ideal_adic_pow hJ (Nat.succ_pos n)) _
    (Spf.idealSheaf_pow _ (IsAdicRing.ideal_spec A).1 hJ (Nat.succ_pos n)).symm

/-- The affine identification respects the inclusion into the formal spectrum. -/
@[reassoc (attr := simp)]
theorem specQuotientIsoThickening_hom_thickeningι (n : ℕ) :
    ofScheme.map (specQuotientIsoThickening hJ n).hom ≫
      thickeningι (isIdealOfDefinition_idealSheaf hJ) n =
        specQuotientι (is_ideal_adic_pow hJ (Nat.succ_pos n)) :=
  specQuotientIsoQuotientScheme_hom_quotientι (is_ideal_adic_pow hJ (Nat.succ_pos n)) _
    (Spf.idealSheaf_pow _ (IsAdicRing.ideal_spec A).1 hJ (Nat.succ_pos n)).symm

/-- In affine coordinates the transition is induced by reduction from `J^(n+1)` to `J^(m+1)`. -/
@[reassoc]
theorem specQuotientIsoThickening_hom_thickeningTransition (hmn : m ≤ n) :
    (specQuotientIsoThickening hJ m).hom ≫
        thickeningTransition (isIdealOfDefinition_idealSheaf hJ) hmn =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor
        (Ideal.pow_le_pow_right (I := J) (Nat.succ_le_succ hmn)))) ≫
          (specQuotientIsoThickening hJ n).hom := by
  unfold specQuotientIsoThickening thickeningTransition
  apply specQuotientIsoQuotientScheme_hom_quotientMap

end Affine

/-- For an ordinary scheme every thickening along zero is the original scheme. -/
instance (W : Scheme.{u}) (n : ℕ) :
    IsIso (thickeningι W.isIdealOfDefinition_bot_toFormalScheme n) := by
  apply (IsIdealOfDefinition.isIso_quotientι_iff _).mpr
  rw [← SheafOfModules.Submodule.zero_eq_bot (R := W.toFormalScheme.sheaf),
    zero_pow (Nat.succ_ne_zero _)]

open Limits TopologicalSpace Opposite

/-! ## The structure sheaf as the limit of the thickenings -/

variable (𝒥) in
/-- For `m ≤ n`, the reduction `O_X ⧸ 𝒥 ^ (n + 1) ⟶ O_X ⧸ 𝒥 ^ (m + 1)` between the structure
sheaves of the thickenings, induced by the identity of `O_X`. -/
def thickeningSheafTransition (hmn : m ≤ n) :
    (𝒥 ^ (n + 1)).quotient ⟶ (𝒥 ^ (m + 1)).quotient :=
  _root_.SheafOfModules.Submodule.quotientFactor (N := 𝒥 ^ (n + 1)) (N' := 𝒥 ^ (m + 1))
    (SheafOfModules.Submodule.pow_le_pow_right 𝒥 (Nat.succ_le_succ hmn))

/-- The reductions commute with the projections from `O_X`. -/
@[reassoc (attr := simp)]
theorem toQuotient_thickeningSheafTransition (hmn : m ≤ n) :
    (𝒥 ^ (n + 1)).toQuotient ≫ thickeningSheafTransition 𝒥 hmn = (𝒥 ^ (m + 1)).toQuotient :=
  _root_.SheafOfModules.Submodule.toQuotient_quotientFactor (N := 𝒥 ^ (n + 1)) _

/-- On presheafed spaces the inclusion is the identity on the space with the quotient
projection on the structure sheaf. -/
theorem thickeningι_toHom (n : ℕ) :
    (thickeningι h n).hom.toHom = ⟨𝟙 X.carrier, (𝒥 ^ (n + 1)).toQuotient.hom⟩ := by
  rw [thickeningι, IdealSheafData.IsIdealOfDefinition.quotientι_hom]
  rfl

/-- On the common space of the thickenings the transition acts by the canonical
factor map between quotient sheaves. -/
theorem thickeningTransition_toHom {m n : ℕ} (hmn : m ≤ n) :
    (ofScheme.map (thickeningTransition h hmn)).hom.toHom =
      ⟨𝟙 X.carrier, (thickeningSheafTransition 𝒥 hmn).hom⟩ := by
  let t : (thickening h m).toPresheafedSpace ⟶ (thickening h n).toPresheafedSpace :=
    ⟨𝟙 X.carrier, (thickeningSheafTransition 𝒥 hmn).hom⟩
  have ht : t ≫ (thickeningι h n).hom.toHom = (thickeningι h m).hom.toHom := by
    rw [thickeningι_toHom, thickeningι_toHom]
    -- Pushforward along the identity leaves the quotient factor map unchanged.
    exact congrArg (fun c ↦ PresheafedSpace.Hom.mk (X := (thickening h m).toPresheafedSpace)
      (Y := X.toPresheafedSpace) (𝟙 X.carrier) c)
      (congrArg (fun f ↦ f.hom) (toQuotient_thickeningSheafTransition (𝒥 := 𝒥) hmn))
  let g : ofScheme.obj (thickening h m) ⟶ ofScheme.obj (thickening h n) :=
    InducedCategory.homMk ⟨t, fun x ↦
      LocallyRingedSpace.isLocalHom_stalkMap_of_comp_eq_of_surjective t
        (thickeningι h n).hom (thickeningι h m).hom ht x
        ((h.pow (Nat.succ_pos n)).quotientι_stalkMap_surjective _)⟩
  have hg : ofScheme.map (thickeningTransition h hmn) = g := by
    apply (cancel_mono (thickeningι h n)).mp
    rw [thickeningTransition_thickeningι]
    exact InducedCategory.hom_ext (LocallyRingedSpace.Hom.ext' ht.symm)
  exact congrArg (fun f ↦ f.hom.toHom) hg

/-- The reduction from a thickening to itself is the identity. -/
@[simp]
theorem thickeningSheafTransition_refl (n : ℕ) :
    thickeningSheafTransition 𝒥 (le_refl n) = 𝟙 _ :=
  _root_.SheafOfModules.Submodule.quotientFactor_refl (N := 𝒥 ^ (n + 1))

/-- The reductions compose. -/
@[reassoc (attr := simp)]
theorem thickeningSheafTransition_comp (hmn : m ≤ n) (hnr : n ≤ r) :
    thickeningSheafTransition 𝒥 hnr ≫ thickeningSheafTransition 𝒥 hmn =
      thickeningSheafTransition 𝒥 (hmn.trans hnr) :=
  _root_.SheafOfModules.Submodule.quotientFactor_comp (N := 𝒥 ^ (r + 1)) _ _

variable (𝒥) in
/-- The inverse system `O_X ⧸ 𝒥 ← O_X ⧸ 𝒥 ^ 2 ← O_X ⧸ 𝒥 ^ 3 ← ⋯` of the structure sheaves of
the thickenings, on the common underlying space of `X`. -/
@[expose, simps]
def thickeningSheafDiagram : ℕᵒᵖ ⥤ Sheaf (Opens.grothendieckTopology X) CommRingCat.{u} where
  obj n := (𝒥 ^ (n.unop + 1)).quotient
  map f := thickeningSheafTransition 𝒥 (leOfHom f.unop)
  map_id _ := thickeningSheafTransition_refl _
  map_comp _ _ := (thickeningSheafTransition_comp _ _).symm

variable (𝒥) in
/-- The projections `O_X ⟶ O_X ⧸ 𝒥 ^ (n + 1)` onto the structure sheaves of the thickenings. -/
@[expose, simps]
def thickeningSheafCone : Cone (thickeningSheafDiagram 𝒥) where
  pt := X.sheaf
  π :=
    { app n := (𝒥 ^ (n.unop + 1)).toQuotient
      naturality _ _ f := (Category.id_comp _).trans
        (toQuotient_thickeningSheafTransition (leOfHom f.unop)).symm }

/-- On a chart along which `𝒥` extends to `J^Δ`, a section of `O_{Spf A}` lies in the extension
of `𝒥 ^ (n + 1)` exactly when it vanishes in the thickening `Spec (A ⧸ J ^ (n + 1))`. -/
private theorem mem_extension_pow_sections_iff {A : Type u} [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] [IsAdicRing A] {f : ofSpf A ⟶ X} {J : Ideal A} {hJ : IsAdic J}
    (he : 𝒥.extension f = Spf.idealSheaf (IsAdicRing.ideal_spec A).2.1 hJ) (n : ℕ)
    {W : Opens (ofSpf A)} {s : (ofSpf A).presheaf.obj (op W)} :
    s ∈ ((𝒥 ^ (n + 1)).extension f).sections (op W) ↔
      (Spf.toQuotientSheaf (IsAdicRing.ideal_spec A).2.1
        (is_ideal_adic_pow hJ n.succ_pos)).hom.app (op W) s = 0 := by
  rw [extension_pow_eq_idealSheaf_of_extension_eq he n.succ_pos]
  refine (Spf.mem_idealSheaf_sections_iff (is_ideal_adic_pow hJ n.succ_pos)).trans ?_
  rw [Spf.fromSpecQuotient_toHom]
  -- The map on sections of the bundled morphism is the projection to the thickening.
  exact Iff.rfl

namespace IdealSheafData.IsIdealOfDefinition

variable (h : 𝒥.IsIdealOfDefinition)
include h

/-- **Separatedness.** A section of `O_X` lying in every power of an ideal of definition is
zero. -/
theorem eq_zero_of_forall_mem_pow {U : Opens X} {s : X.presheaf.obj (op U)}
    (hs : ∀ n : ℕ, s ∈ (𝒥 ^ (n + 1)).sections (op U)) : s = 0 := by
  refine TopCat.Presheaf.section_ext X.sheaf U s 0 fun x hx ↦ ?_
  obtain ⟨A, _, _, _, _, f, hf, ⟨y, rfl⟩, J, hJ, he⟩ := isIdealOfDefinition_iff.mp h x
  have : LocallyRingedSpace.IsOpenImmersion (forgetToLocallyRingedSpace.map f) := hf
  -- in the chart, the image of `s` lies in every `(J ^ (n + 1))^Δ`, so it vanishes
  have h0 : f.hom.c.app (op U) s = 0 := by
    refine Spf.structureSheaf.sections_ext_pow (IsAdicRing.ideal_spec A).2.1 hJ fun n ↦ ?_
    exact ((mem_extension_pow_sections_iff he n).mp
      (map_mem_extension_sections (𝒥 ^ (n + 1)) f (hs n))).trans (map_zero _).symm
  apply (stalkMap_bijective_of_isOpenImmersion f y).1
  rw [map_zero, map_zero]
  exact (LocallyRingedSpace.stalkMap_germ_apply f.hom U y hx s).trans (by rw [h0, map_zero])

/-- Sections of `O_X` are determined by their images in the structure sheaves of all
thickenings. -/
theorem sections_ext {U : Opens X} {s t : X.presheaf.obj (op U)}
    (hst : ∀ n : ℕ, (𝒥 ^ (n + 1)).toQuotient.hom.app (op U) s =
      (𝒥 ^ (n + 1)).toQuotient.hom.app (op U) t) : s = t :=
  sub_eq_zero.mp <| h.eq_zero_of_forall_mem_pow fun n ↦
    (_root_.SheafOfModules.Submodule.toQuotient_app_eq_zero_iff (𝒥 ^ (n + 1))).mp (by
      rw [map_sub, hst n, sub_self])

end IdealSheafData.IsIdealOfDefinition

/-! ### Thickenings over an open chart -/

section Chart

variable {A : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsAdicRing A]
  {f : ofSpf A ⟶ X} {J : Ideal A} {hJ : IsAdic J}
  (he : 𝒥.extension f = Spf.idealSheaf (IsAdicRing.ideal_spec A).2.1 hJ)
include he

/-- On an open chart `f : Spf A ⟶ X` along which `𝒥` extends to `J^Δ`, the map from
`O_X ⧸ 𝒥 ^ (n + 1)` to the pushforward of the structure sheaf of `Spec (A ⧸ J ^ (n + 1))`. -/
private def chartQuotientMap (n : ℕ) :
    (𝒥 ^ (n + 1)).quotient ⟶ (TopCat.Sheaf.pushforward CommRingCat f.hom.base).obj
      (Spf.quotientSheaf (is_ideal_adic_pow hJ n.succ_pos)) :=
  (𝒥 ^ (n + 1)).quotientLift ((⟨f.hom.c⟩ : X.sheaf ⟶
      (TopCat.Sheaf.pushforward CommRingCat f.hom.base).obj (ofSpf A).sheaf) ≫
    (TopCat.Sheaf.pushforward CommRingCat f.hom.base).map
      (Spf.toQuotientSheaf (IsAdicRing.ideal_spec A).2.1 (is_ideal_adic_pow hJ n.succ_pos))) (by
    refine (Sheaf.le_idealKernel_iff (J := Opens.grothendieckTopology X) _ _).mpr fun U s hs ↦ ?_
    -- The composite with the pushforward evaluates on `s` to the image in the thickening of the
    -- section `f.hom.c.app U s` of `Spf A`, which vanishes since that section lies in
    -- `(J ^ (n + 1))^Δ`.
    exact (mem_extension_pow_sections_iff he n).mp (map_mem_extension_sections (𝒥 ^ (n + 1)) f
      (U := U.unop) ((SheafOfModules.Submodule.mem_sections (R := X.sheaf)).mpr hs)))

/-- The chart map sends the class of a section of `O_X` to the class of its image in `Spf A`. -/
@[reassoc]
private theorem toQuotient_chartQuotientMap (n : ℕ) :
    (𝒥 ^ (n + 1)).toQuotient ≫ chartQuotientMap he n =
      (⟨f.hom.c⟩ : X.sheaf ⟶
        (TopCat.Sheaf.pushforward CommRingCat f.hom.base).obj (ofSpf A).sheaf) ≫
      (TopCat.Sheaf.pushforward CommRingCat f.hom.base).map
        (Spf.toQuotientSheaf (IsAdicRing.ideal_spec A).2.1 (is_ideal_adic_pow hJ n.succ_pos)) :=
  _root_.SheafOfModules.Submodule.toQuotient_quotientLift (𝒥 ^ (n + 1)) _ _

/-- On sections, the chart map sends the class of a section `r` of `O_X` to the image in the
thickening `Spec (A ⧸ J ^ (n + 1))` of the section of `Spf A` induced by `r`. -/
private theorem chartQuotientMap_app_toQuotient (n : ℕ) {W : Opens X} (r : X.presheaf.obj (op W)) :
    (chartQuotientMap he n).hom.app (op W) ((𝒥 ^ (n + 1)).toQuotient.hom.app (op W) r) =
      (Spf.toQuotientSheaf (IsAdicRing.ideal_spec A).2.1
        (is_ideal_adic_pow hJ n.succ_pos)).hom.app _ (f.hom.c.app (op W) r) := by
  rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app,
    ← ObjectProperty.FullSubcategory.comp_hom, toQuotient_chartQuotientMap]
  -- The composite of `f.hom.c` with the pushforward of the projection to the thickening is
  -- evaluated factor by factor on sections.
  rfl

/-- The chart maps commute with the reductions of both systems of thickenings. -/
private theorem thickeningSheafTransition_chartQuotientMap (hmn : m ≤ n) :
    thickeningSheafTransition 𝒥 hmn ≫ chartQuotientMap he m =
      chartQuotientMap he n ≫ (TopCat.Sheaf.pushforward CommRingCat f.hom.base).map
        (Spf.quotientTransition _ _ (Ideal.pow_le_pow_right (Nat.succ_le_succ hmn))) :=
  _root_.SheafOfModules.Submodule.quotient_hom_ext (𝒥 ^ (n + 1)) (by
    rw [toQuotient_thickeningSheafTransition_assoc, toQuotient_chartQuotientMap,
      toQuotient_chartQuotientMap_assoc, ← Spf.toQuotientSheaf_comp_quotientTransition _
        (is_ideal_adic_pow hJ n.succ_pos) (is_ideal_adic_pow hJ m.succ_pos)
        (Ideal.pow_le_pow_right (Nat.succ_le_succ hmn))]
    -- `rw [Functor.map_comp]` fails here: the source of the pushforward is `(ofSpf A).sheaf`,
    -- which agrees with `Spf.structureSheaf _` only up to unfolding, so the rewrite motive is not
    -- type correct.
    exact (congrArg (_ ≫ ·) (Functor.map_comp _ _ _)).trans (Category.assoc _ _ _).symm)

/-- Over an open set inside the chart, the chart map is injective on sections. -/
private theorem chartQuotientMap_app_injective
    [LocallyRingedSpace.IsOpenImmersion (forgetToLocallyRingedSpace.map f)] (n : ℕ)
    {V : Opens X} (hV : (V : Set X) ⊆ Set.range f.hom.base) :
    Function.Injective ((chartQuotientMap he n).hom.app (op V)) := by
  refine (injective_iff_map_eq_zero _).mpr fun q hq ↦ ?_
  refine TopCat.Presheaf.section_ext (𝒥 ^ (n + 1)).quotient V q 0 fun x hx ↦ ?_
  -- near `x`, the section `q` is the class of a section `r` of `O_X`
  obtain ⟨W, hWV, ⟨r, hr⟩, hxW⟩ := (TopCat.Presheaf.isLocallySurjective_iff _).mp
    (_root_.SheafOfModules.Submodule.isLocallySurjective_toQuotient (𝒥 ^ (n + 1))) V q x hx
  have h0 : (chartQuotientMap he n).hom.app (op W)
      ((𝒥 ^ (n + 1)).toQuotient.hom.app (op W) r) = 0 := by
    rw [hr, TopCat.Presheaf.map_restrict, hq]
    exact map_zero _
  rw [chartQuotientMap_app_toQuotient] at h0
  -- so the image of `r` in the chart lies in `(J ^ (n + 1))^Δ`, and `r` lies in `𝒥 ^ (n + 1)`
  have hmem : r ∈ (𝒥 ^ (n + 1)).sections (op W) :=
    (map_mem_extension_sections_iff _ f (subset_trans hWV hV)).mp
      ((mem_extension_pow_sections_iff he n).mpr h0)
  have hrq : q |_ W = 0 := by
    rw [← hr]
    exact (_root_.SheafOfModules.Submodule.toQuotient_app_eq_zero_iff (𝒥 ^ (n + 1))).mpr hmem
  rw [← TopCat.Presheaf.germ_res_apply _ (homOfLE hWV) x hxW q, map_zero]
  exact (congrArg _ hrq).trans (map_zero _)

end Chart

/-! ### The limit -/

namespace IdealSheafData.IsIdealOfDefinition

variable (h : 𝒥.IsIdealOfDefinition)
include h

/-- Near every point, a compatible family of sections of the structure sheaves of the thickenings
comes from a section of `O_X`. -/
private theorem exists_restrict_toQuotient_eq {U : Opens X}
    (t : ∀ n : ℕ, (𝒥 ^ (n + 1)).quotient.obj.obj (op U))
    (ht : ∀ {m n : ℕ} (hmn : m ≤ n),
      (thickeningSheafTransition 𝒥 hmn).hom.app (op U) (t n) = t m)
    (x : X) (hx : x ∈ U) :
    ∃ (V : Opens X) (i : V ⟶ U), x ∈ V ∧ ∃ s : X.presheaf.obj (op V),
      ∀ n, (𝒥 ^ (n + 1)).toQuotient.hom.app (op V) s =
        (𝒥 ^ (n + 1)).quotient.obj.map i.op (t n) := by
  obtain ⟨A, _, _, _, _, f, hf, ⟨y, rfl⟩, J, hJ, he⟩ := isIdealOfDefinition_iff.mp h x
  have : LocallyRingedSpace.IsOpenImmersion (forgetToLocallyRingedSpace.map f) := hf
  -- work on the part `V` of `U` inside the chart
  let V : Opens X := U ⊓ ⟨Set.range f.hom.base, hf.base_open.isOpen_range⟩
  let i : V ⟶ U := homOfLE inf_le_left
  have hV : (V : Set X) ⊆ Set.range f.hom.base := fun _ hz ↦ hz.2
  -- the family becomes a compatible family on the thickenings `Spec (A ⧸ J ^ (n + 1))`
  let z (n : ℕ) := (𝒥 ^ (n + 1)).quotient.obj.map i.op (t n)
  have hy {m n : ℕ} (hmn : m ≤ n) :
      (Spf.quotientTransition (is_ideal_adic_pow hJ n.succ_pos) (is_ideal_adic_pow hJ m.succ_pos)
        (Ideal.pow_le_pow_right (Nat.succ_le_succ hmn))).hom.app
          (op ((Opens.map f.hom.base).obj V)) ((chartQuotientMap he n).hom.app (op V) (z n)) =
        (chartQuotientMap he m).hom.app (op V) (z m) := by
    refine (congrArg (fun φ ↦ φ.hom.app (op V) (z n))
      (thickeningSheafTransition_chartQuotientMap he hmn)).symm.trans ?_
    -- Evaluate the composite on sections, then move the reduction past the restriction.
    change (chartQuotientMap he m).hom.app (op V)
      ((thickeningSheafTransition 𝒥 hmn).hom.app (op V) (z n)) = _
    refine congrArg ((chartQuotientMap he m).hom.app (op V)) ?_
    rw [NatTrans.naturality_apply, ht hmn]
  obtain ⟨s', hs'⟩ := Spf.structureSheaf.exists_toQuotientSheaf_pow_eq
    (IsAdicRing.ideal_spec A).2.1 hJ _ _ hy
  -- the chart identifies the sections over `V` with those of `Spf A` over the preimage of `V`
  have : IsIso (f.hom.c.app (op V)) :=
    PresheafedSpace.IsOpenImmersion.isIso_of_subset f.hom.toHom V hV
  refine ⟨V, i, ⟨hx, y, rfl⟩, inv (f.hom.c.app (op V)) s', fun n ↦
    chartQuotientMap_app_injective he n hV ?_⟩
  rw [chartQuotientMap_app_toQuotient]
  exact (congrArg _ (IsIso.inv_hom_id_apply (f.hom.c.app (op V)) s')).trans (hs' n)

/-- **Completeness.** A compatible family of sections of the structure sheaves `O_X ⧸ 𝒥 ^ (n + 1)`
of the thickenings over an open set `U` comes from a section of `O_X` over `U`. -/
theorem exists_toQuotient_eq {U : Opens X}
    (t : ∀ n : ℕ, (𝒥 ^ (n + 1)).quotient.obj.obj (op U))
    (ht : ∀ {m n : ℕ} (hmn : m ≤ n),
      (thickeningSheafTransition 𝒥 hmn).hom.app (op U) (t n) = t m) :
    ∃ s : X.presheaf.obj (op U), ∀ n, (𝒥 ^ (n + 1)).toQuotient.hom.app (op U) s = t n := by
  choose V i hxV s hs using fun x : U ↦ exists_restrict_toQuotient_eq h t ht x.val x.property
  have hcover : U ≤ iSup V := fun x hx ↦ Opens.mem_iSup.mpr ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩
  -- the local lifts agree on overlaps, since their images in every thickening agree
  obtain ⟨g, hg, -⟩ := TopCat.Sheaf.existsUnique_gluing' X.sheaf V U i hcover s fun a b ↦
    sections_ext h fun n ↦ by
      rw [NatTrans.naturality_apply, NatTrans.naturality_apply, hs a n, hs b n,
        ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
        ← Functor.map_comp]
      -- both sides restrict along the unique inclusion of the overlap into `U`
      rfl
  refine ⟨g, fun n ↦ TopCat.Sheaf.eq_of_locally_eq' (𝒥 ^ (n + 1)).quotient V U i hcover _ _
    fun a ↦ ?_⟩
  rw [← NatTrans.naturality_apply, hg a, hs a n]

/-- **The structure sheaf is the limit of the thickenings.** For an ideal of definition `𝒥` of a
formal scheme `X`, the projections `O_X ⟶ O_X ⧸ 𝒥 ^ (n + 1)` exhibit `O_X` as the limit of the
structure sheaves of the thickenings of `X` along `𝒥`. -/
def isLimitThickeningSheafCone : IsLimit (thickeningSheafCone 𝒥) := by
  refine isLimitOfReflects (sheafToPresheaf _ _) (evaluationJointlyReflectsLimits _ fun U ↦ ?_)
  have : ReflectsLimitsOfShape ℕᵒᵖ (CategoryTheory.forget CommRingCat.{u}) :=
    reflectsLimitsOfShape_of_reflectsIsomorphisms
  refine isLimitOfReflects (CategoryTheory.forget CommRingCat) ?_
  refine ((Types.isLimit_iff_bijective_sectionOfCone _).mpr ⟨fun s t hst ↦ ?_, fun u ↦ ?_⟩).some
  · exact sections_ext h fun n ↦ congrArg (fun u ↦ u.val (op n)) hst
  · obtain ⟨s, hs⟩ := exists_toQuotient_eq h (U := U.unop) (fun n ↦ u.val (op n))
      fun hmn ↦ u.property (homOfLE hmn).op
    exact ⟨s, Subtype.ext (funext fun n ↦ hs n.unop)⟩

end IdealSheafData.IsIdealOfDefinition

/-- **The structure sheaf as an inverse limit.** For an ideal of definition `𝒥` of a formal scheme
`X`, `O_X ≅ lim_n O_X ⧸ 𝒥 ^ (n + 1)` as sheaves of rings. -/
def structureSheafIsoLimit (h : 𝒥.IsIdealOfDefinition) :
    X.sheaf ≅ limit (thickeningSheafDiagram 𝒥) :=
  h.isLimitThickeningSheafCone.conePointUniqueUpToIso (limit.isLimit _)

/-- The isomorphism `structureSheafIsoLimit` is compatible with the projections to the
thickenings. -/
@[reassoc (attr := simp)]
theorem structureSheafIsoLimit_hom_π (h : 𝒥.IsIdealOfDefinition) (n : ℕ) :
    (structureSheafIsoLimit h).hom ≫ limit.π (thickeningSheafDiagram 𝒥) (op n) =
      (𝒥 ^ (n + 1)).toQuotient :=
  IsLimit.conePointUniqueUpToIso_hom_comp _ _ _

/-- The inverse of `structureSheafIsoLimit` is compatible with the projections to the
thickenings. -/
@[reassoc (attr := simp)]
theorem structureSheafIsoLimit_inv_toQuotient (h : 𝒥.IsIdealOfDefinition) (n : ℕ) :
    (structureSheafIsoLimit h).inv ≫ (𝒥 ^ (n + 1)).toQuotient =
      limit.π (thickeningSheafDiagram 𝒥) (op n) :=
  IsLimit.conePointUniqueUpToIso_inv_comp _ _ _

end TauCeti.FormalScheme
