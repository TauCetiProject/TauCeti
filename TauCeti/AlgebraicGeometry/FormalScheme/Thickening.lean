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

On `Spf A`, the affine comparison `specQuotientIsoQuotientScheme` identifies the transitions
with the maps induced by reduction modulo smaller powers of the ideal of definition.

## References

* A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique I*, Ch. I,
  §§10.5–10.6, especially 10.5.6 and 10.6.7.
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

end TauCeti.FormalScheme
