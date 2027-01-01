/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.KInjective
public import TauCeti.Algebra.Homology.Monoidal.KFlat.Resolution
public import TauCeti.CategoryTheory.Localization.DerivabilityStructure.OfFunctorialResolutions
public import Mathlib.CategoryTheory.ObjectProperty.Shift
import Mathlib.Algebra.Homology.DerivedCategory.Fractions
import TauCeti.CategoryTheory.EssentialImage
import TauCeti.CategoryTheory.Localization.DerivabilityStructure.FullyFaithful

/-!
# The K-flat left derivability structure from functorial flat covers

Let `C` be an abelian monoidal preadditive category in which cochain tensor products exist. This
file defines the full subcategory
`CochainComplex.KFlat C` of K-flat cochain complexes in `C`, together with the class
`CochainComplex.KFlat.quasiIso C` of quasi-isomorphisms between K-flat complexes and the inclusion
localizer morphism `CochainComplex.KFlat.localizerMorphism C`.

Suppose sequential colimits in `C` are exact, sequential colimits and countable coproducts in `C`
commute with tensoring on the right, and `C` carries a functor `E : C ⥤ C` and a natural
transformation `p : E ⟶ 𝟭 C` such that every `p.app X` is an epimorphism and every `E.obj X` is
flat. Then the functorial cell-attachment resolution `CochainComplex.kFlatResolutionFunctor E p`
from `TauCeti.Algebra.Homology.Monoidal.KFlat.Resolution` lands in `CochainComplex.KFlat C`, and
every component of `CochainComplex.kFlatResolutionNatTrans E p` is a quasi-isomorphism.
Consequently, `CochainComplex.KFlat.localizerMorphism C` admits left resolutions of arrows, induces
an equivalence on localized categories, has connected left-resolution categories, and forms a left
derivability structure.

## Main definitions

* `CochainComplex.KFlat`: the full subcategory for the object property `CochainComplex.kFlat C`
  from `TauCeti.Algebra.Homology.Monoidal.KFlat.Basic`.
* `CochainComplex.KFlat.quasiIso`, `CochainComplex.KFlat.localizerMorphism`: quasi-isomorphisms of
  K-flat complexes and the induced localizer morphism to `CochainComplex C ℤ`.
* `CochainComplex.KFlat.toDerivedCategory`: the functor from K-flat complexes to the derived
  category.

## Main results

* `CochainComplex.KFlat.hasLeftResolutions_arrow_localizerMorphism`,
  `CochainComplex.KFlat.isConnected_leftResolution_localizerMorphism`,
  `CochainComplex.KFlat.isLeftDerivabilityStructure_localizerMorphism`: when sequential
  colimits in `C` are exact, sequential colimits and countable coproducts commute with tensoring on
  the right, and `C` admits a functorial flat epimorphic cover `(E, p)`,
  `CochainComplex.KFlat.localizerMorphism C` is a left derivability structure.
* `CochainComplex.KFlat.isLocalization_toDerivedCategory`: if the K-flat localizer morphism is a
  localized equivalence, for instance if it is a left derivability structure
  (`CochainComplex.KFlat.isLocalizedEquivalence_localizerMorphism_of_isLeftDerivabilityStructure`),
  the derived category is a localization of the category of K-flat complexes.
* `CochainComplex.exists_quasiIso_isKFlat_of_hasLeftResolutions`: when the K-flat localizer
  morphism has left resolutions, every cochain complex receives a quasi-isomorphism from a K-flat
  complex.
* `DerivedCategory.exists_isKFlat_Q_obj_iso`: under the same condition, every object of the derived
  category is isomorphic to the image of a K-flat complex. Hence natural transformations of functors
  and of bifunctors on the derived category are determined by their values on K-flat complexes
  (`DerivedCategory.natTrans_ext_of_isKFlat`, `DerivedCategory.natTrans₂_ext_of_isKFlat`).
* `DerivedCategory.exists_isKFlat_quasiIso_comp_eq`: under the same condition, if `C` also has
  K-injective resolutions, a morphism of the derived category is represented by a roof with K-flat
  apex between models of its source and target, compatibly with K-injective replacement.

## References

* N. Spaltenstein, *Resolutions of unbounded complexes*, Compositio Math. 65 (1988), 121–154.
* Bruno Kahn and Georges Maltsiniotis, *Structures de dérivabilité*, Adv. Math. 218 (2008),
  1286–1318.
* Joël Riou, *Formalization of derived categories in Lean/mathlib*, Ann. Formaliz. Math. 1 (2025),
  1–42.
* [The Stacks Project][stacks], Section 15.60, Lemmas 15.60.5 and 15.60.10 (Tags 06Y2 and 06Y4).
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory HomologicalComplex

universe w

namespace CochainComplex

variable (C : Type*) [Category* C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [∀ K L : CochainComplex C ℤ, HasTensor K L]

/-- The full subcategory of `CochainComplex C ℤ` consisting of K-flat complexes. -/
abbrev KFlat := (CochainComplex.kFlat C).FullSubcategory

namespace KFlat

/-- Bundle a K-flat cochain complex as an object of `CochainComplex.KFlat C`. -/
def mk {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
    [∀ K L : CochainComplex C ℤ, HasTensor K L]
    (K : CochainComplex C ℤ) [hK : K.IsKFlat] : KFlat C :=
  ⟨K, (kFlat_iff K).2 hK⟩

@[simp]
lemma mk_obj {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
    [∀ K L : CochainComplex C ℤ, HasTensor K L]
    (K : CochainComplex C ℤ) [K.IsKFlat] :
    (mk K).obj = K := (rfl)

/-- The fully faithful inclusion of K-flat cochain complexes into all cochain complexes. -/
abbrev ι : KFlat C ⥤ CochainComplex C ℤ :=
  ObjectProperty.ι (CochainComplex.kFlat C)

instance {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
    [∀ K L : CochainComplex C ℤ, HasTensor K L] (K : KFlat C) : K.obj.IsKFlat :=
  (kFlat_iff _).1 K.property

/-- Quasi-isomorphisms in the full subcategory of K-flat cochain complexes. -/
def quasiIso : MorphismProperty (KFlat C) :=
  (HomologicalComplex.quasiIso C (.up ℤ)).inverseImage (ι C)

@[simp]
lemma quasiIso_iff {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C]
    [MonoidalPreadditive C] [∀ K L : CochainComplex C ℤ, HasTensor K L]
    {K L : KFlat C} (f : K ⟶ L) :
    quasiIso C f ↔ QuasiIso f.hom := (Iff.rfl)

instance : (quasiIso C).ContainsIdentities := by
  dsimp [quasiIso]
  infer_instance

instance : (quasiIso C).IsMultiplicative := by
  dsimp [quasiIso]
  infer_instance

instance : (quasiIso C).HasTwoOutOfThreeProperty := by
  dsimp [quasiIso]
  infer_instance

/-- The localizer morphism given by the inclusion `CochainComplex.KFlat C ⥤ CochainComplex C ℤ`
with respect to quasi-isomorphisms. -/
def localizerMorphism :
    LocalizerMorphism (quasiIso C) (HomologicalComplex.quasiIso C (.up ℤ)) where
  functor := ι C
  map _ _ _ h := h

@[simp]
lemma localizerMorphism_functor :
    (localizerMorphism C).functor = ι C := (rfl)

instance : (localizerMorphism C).IsInduced where
  inverseImage_eq := rfl

instance : (localizerMorphism C).functor.Full := by
  rw [localizerMorphism_functor]
  infer_instance

instance : (localizerMorphism C).functor.Faithful := by
  rw [localizerMorphism_functor]
  infer_instance

/-- If K-flat complexes form a left derivability structure, then they have the same localization as
all complexes, because they form a full subcategory. -/
instance isLocalizedEquivalence_localizerMorphism_of_isLeftDerivabilityStructure
    [(localizerMorphism C).IsLeftDerivabilityStructure] :
    (localizerMorphism C).IsLocalizedEquivalence :=
  (localizerMorphism C).isLocalizedEquivalence_of_isLeftDerivabilityStructure_of_fullyFaithful

section ToDerivedCategory

variable [HasDerivedCategory.{w} C]

/-- The functor from K-flat complexes to the derived category. -/
@[expose]
def toDerivedCategory : KFlat C ⥤ DerivedCategory C := ι C ⋙ DerivedCategory.Q

variable {C} in
/-- The functor from K-flat complexes to the derived category sends `K` to the image of its
underlying complex. -/
@[simp]
lemma toDerivedCategory_obj (K : KFlat C) :
    (toDerivedCategory C).obj K = DerivedCategory.Q.obj K.obj := (rfl)

variable {C} in
/-- The functor from K-flat complexes to the derived category sends `f` to the image of its
underlying morphism of complexes. -/
@[simp]
lemma toDerivedCategory_map {K L : KFlat C} (f : K ⟶ L) :
    (toDerivedCategory C).map f = DerivedCategory.Q.map f.hom := (rfl)

/-- If K-flat complexes have the same localization as all complexes, then the derived category is
the localization of the category of K-flat complexes at the quasi-isomorphisms. -/
instance isLocalization_toDerivedCategory [(localizerMorphism C).IsLocalizedEquivalence] :
    (toDerivedCategory C).IsLocalization (quasiIso C) := by
  rw [toDerivedCategory, ← localizerMorphism_functor]
  infer_instance

end ToDerivedCategory

section DerivabilityStructure

variable {C}
variable (E : C ⥤ C) (p : E ⟶ 𝟭 C)
  [HasColimitsOfShape ℕ C] [HasExactColimitsOfShape ℕ C]
  [∀ X : C, PreservesColimitsOfShape ℕ (tensorRight X)]
  [HasColimitsOfShape (Discrete ℤ) C]
  [∀ X : C, PreservesColimitsOfShape (Discrete ℤ) (tensorRight X)]
  [∀ X : C, Epi (p.app X)]
  [∀ X : C, PreservesFiniteLimits (tensorLeft (E.obj X))]
  [∀ X : C, PreservesFiniteColimits (tensorLeft (E.obj X))]

private def liftedResolutionFunctor : CochainComplex C ℤ ⥤ KFlat C :=
  (CochainComplex.kFlat C).lift (kFlatResolutionFunctor E p) fun K ↦ by
    rw [kFlat_iff]
    infer_instance

include E p

/-- When sequential colimits in `C` are exact, sequential colimits and countable coproducts commute
with tensoring on the right, and `(E, p)` is a functorial flat epimorphic cover, the K-flat
localizer morphism admits left resolutions in the category of arrows. -/
theorem hasLeftResolutions_arrow_localizerMorphism :
    (localizerMorphism C).arrow.HasLeftResolutions :=
  (localizerMorphism C).hasLeftResolutions_arrow_of_functorial_resolutions
    (ρ := liftedResolutionFunctor E p) (kFlatResolutionNatTrans E p)
    fun K ↦ (HomologicalComplex.mem_quasiIso_iff _).2 (quasiIso_kFlatResolutionNatTrans_app E p K)

/-- When sequential colimits in `C` are exact, sequential colimits and countable coproducts commute
with tensoring on the right, and `(E, p)` is a functorial flat epimorphic cover, the category of
K-flat left resolutions of every cochain complex `K` is connected. -/
theorem isConnected_leftResolution_localizerMorphism (K : CochainComplex C ℤ) :
    IsConnected ((localizerMorphism C).LeftResolution K) :=
  (localizerMorphism C).isConnected_leftResolution_of_functorial_resolutions
    (ρ := liftedResolutionFunctor E p) (kFlatResolutionNatTrans E p)
    (fun L ↦ (HomologicalComplex.mem_quasiIso_iff _).2
      (quasiIso_kFlatResolutionNatTrans_app E p L)) K

/-- **The K-flat left derivability structure.** When sequential colimits in `C` are exact,
sequential colimits and countable coproducts commute with tensoring on the right, and `(E, p)` is a
functorial flat epimorphic cover, `CochainComplex.KFlat.localizerMorphism C` is a left derivability
structure. -/
theorem isLeftDerivabilityStructure_localizerMorphism :
    (localizerMorphism C).IsLeftDerivabilityStructure :=
  (localizerMorphism C).isLeftDerivabilityStructure_of_functorial_resolutions
    (ρ := liftedResolutionFunctor E p) (kFlatResolutionNatTrans E p)
    (fun K ↦ (HomologicalComplex.mem_quasiIso_iff _).2
      (quasiIso_kFlatResolutionNatTrans_app E p K)) rfl

end DerivabilityStructure

end KFlat

variable {C} in
/-- If the K-flat localizer morphism has left resolutions, every cochain complex receives a
quasi-isomorphism from a K-flat complex. -/
theorem exists_quasiIso_isKFlat_of_hasLeftResolutions
    [(KFlat.localizerMorphism C).HasLeftResolutions] (K : CochainComplex C ℤ) :
    ∃ (P : CochainComplex C ℤ) (π : P ⟶ K), QuasiIso π ∧ P.IsKFlat := by
  obtain ⟨@⟨X₁, π, hπ⟩⟩ := ‹(KFlat.localizerMorphism C).HasLeftResolutions› K
  exact ⟨X₁.obj, π, (mem_quasiIso_iff π).1 hπ, inferInstance⟩

end CochainComplex

/-- If the K-flat localizer morphism has left resolutions, the functor from K-flat complexes to the
derived category is essentially surjective. -/
instance DerivedCategory.essSurj_kFlat_ι_comp_Q {C : Type*} [Category* C] [Abelian C]
    [MonoidalCategory C] [MonoidalPreadditive C] [∀ K L : CochainComplex C ℤ, HasTensor K L]
    [(CochainComplex.KFlat.localizerMorphism C).HasLeftResolutions] [HasDerivedCategory.{w} C] :
    (CochainComplex.KFlat.ι C ⋙ Q).EssSurj := by
  simpa only [CochainComplex.KFlat.localizerMorphism_functor] using
    (CochainComplex.KFlat.localizerMorphism C).essSurj_of_hasLeftResolutions Q

/-- If the K-flat localizer morphism has left resolutions, every object of the derived category is
isomorphic to the image of a K-flat complex. -/
theorem DerivedCategory.exists_isKFlat_Q_obj_iso {C : Type*} [Category* C] [Abelian C]
    [MonoidalCategory C] [MonoidalPreadditive C] [∀ K L : CochainComplex C ℤ, HasTensor K L]
    [(CochainComplex.KFlat.localizerMorphism C).HasLeftResolutions] [HasDerivedCategory.{w} C]
    (X : DerivedCategory C) :
    ∃ P : CochainComplex C ℤ, P.IsKFlat ∧ Nonempty (Q.obj P ≅ X) := by
  let P := (CochainComplex.KFlat.ι C ⋙ Q).objPreimage X
  exact ⟨P.obj, (CochainComplex.kFlat_iff _).1 P.property,
    ⟨(CochainComplex.KFlat.ι C ⋙ Q).objObjPreimageIso X⟩⟩

section KInjectiveReplacement

open TauCeti

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory.{w} C]
  [HasKInjectiveResolutions C]

namespace DerivedCategory

private lemma Qh_map_quotient_map_comp_counit (L : DerivedCategory C) {Z : CochainComplex C ℤ}
    (x : Z ⟶ ((kInjectiveReplacement C).obj L).as) :
    Qh.map ((HomotopyCategory.quotient _ _).map x) ≫
        (kInjectiveReplacementAdjunction C).counit.app L =
      (quotientCompQhIso C).hom.app Z ≫ Q.map x ≫ (QObjKInjectiveReplacementIso L).hom := by
  rw [QObjKInjectiveReplacementIso_hom]
  exact (NatIso.naturality_2_assoc (quotientCompQhIso C) x _).symm

/-- Let `p : P ⟶ I(L)` and `p' : P' ⟶ I(L')` be maps of complexes to the K-injective replacements,
with `p` a quasi-isomorphism, and let `c : Q.obj P ⟶ L` and `c' : Q.obj P' ⟶ L'` be the induced
morphisms. Every `f : L' ⟶ L` has a roof `r : W ⟶ P'`, `s : W ⟶ P` with `W` K-flat and `r` a
quasi-isomorphism that represents `c' ≫ f ≫ inv c` in the derived category. Moreover, `r ≫ p'`
followed by `kInjectiveReplacement.map f` is `s ≫ p` in the homotopy category. If `p'` is a
quasi-isomorphism, the roof represents `f` under the identifications `c'` and `c`. -/
theorem exists_isKFlat_quasiIso_comp_eq
    [MonoidalCategory C] [MonoidalPreadditive C] [∀ K L : CochainComplex C ℤ, HasTensor K L]
    [(CochainComplex.KFlat.localizerMorphism C).HasLeftResolutions]
    {L L' : DerivedCategory C} (f : L' ⟶ L) {P P' : CochainComplex C ℤ}
    (p : P ⟶ ((kInjectiveReplacement C).obj L).as) [QuasiIso p]
    (p' : P' ⟶ ((kInjectiveReplacement C).obj L').as) :
    ∃ (W : CochainComplex C ℤ) (r : W ⟶ P') (s : W ⟶ P), W.IsKFlat ∧ QuasiIso r ∧
      Q.map r ≫ (Q.map p' ≫ (QObjKInjectiveReplacementIso L').hom) ≫ f =
        Q.map s ≫ Q.map p ≫ (QObjKInjectiveReplacementIso L).hom ∧
      (HomotopyCategory.quotient _ _).map (r ≫ p') ≫ (kInjectiveReplacement C).map f =
        (HomotopyCategory.quotient _ _).map (s ≫ p) := by
  let c := Q.map p ≫ (QObjKInjectiveReplacementIso L).hom
  let c' := Q.map p' ≫ (QObjKInjectiveReplacementIso L').hom
  obtain ⟨W₀, r₀, _, s₀, hrs⟩ := right_fac (c' ≫ f ≫ inv c)
  obtain ⟨W, t, _, hW⟩ := CochainComplex.exists_quasiIso_isKFlat_of_hasLeftResolutions W₀
  have : QuasiIso r₀ := (isIso_Q_map_iff_quasiIso _ r₀).1 inferInstance
  have h₀ : Q.map r₀ ≫ c' ≫ f = Q.map s₀ ≫ c := by
    rw [← cancel_mono (inv c)]
    simp [hrs]
  have h : Q.map (t ≫ r₀) ≫ c' ≫ f = Q.map (t ≫ s₀) ≫ c := by
    simp only [Functor.map_comp, Category.assoc, h₀]
  refine ⟨W, t ≫ r₀, t ≫ s₀, hW, inferInstance, h, ?_⟩
  apply ((kInjectiveReplacementAdjunction C).homEquiv _ _).symm.injective
  rw [Adjunction.homEquiv_naturality_right_symm, Adjunction.homEquiv_counit,
    Adjunction.homEquiv_counit, Qh_map_quotient_map_comp_counit, Qh_map_quotient_map_comp_counit]
  simpa only [c, c', Functor.map_comp, Category.assoc] using
    (quotientCompQhIso C).hom.app W ≫= h

end DerivedCategory

end KInjectiveReplacement

section Ext

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [∀ K L : CochainComplex C ℤ, HasTensor K L]
  [(CochainComplex.KFlat.localizerMorphism C).HasLeftResolutions] [HasDerivedCategory.{w} C]
  {E : Type*} [Category* E]

/-- Two natural transformations of functors on the derived category agree if they agree on K-flat
complexes. -/
theorem DerivedCategory.natTrans_ext_of_isKFlat {G₁ G₂ : DerivedCategory C ⥤ E} {τ₁ τ₂ : G₁ ⟶ G₂}
    (h : ∀ (P : CochainComplex C ℤ) [P.IsKFlat], τ₁.app (Q.obj P) = τ₂.app (Q.obj P)) :
    τ₁ = τ₂ :=
  NatTrans.ext_of_essSurj (CochainComplex.KFlat.ι C ⋙ Q) fun P ↦
    have := (CochainComplex.kFlat_iff _).1 P.property
    h P.obj

/-- Two natural transformations of bifunctors on the derived category agree if they agree on pairs
of K-flat complexes. -/
theorem DerivedCategory.natTrans₂_ext_of_isKFlat
    {G₁ G₂ : DerivedCategory C ⥤ DerivedCategory C ⥤ E} {τ₁ τ₂ : G₁ ⟶ G₂}
    (h : ∀ (P R : CochainComplex C ℤ) [P.IsKFlat] [R.IsKFlat],
      (τ₁.app (Q.obj P)).app (Q.obj R) = (τ₂.app (Q.obj P)).app (Q.obj R)) : τ₁ = τ₂ :=
  natTrans_ext_of_isKFlat fun P _ ↦ natTrans_ext_of_isKFlat fun R _ ↦ h P R

end Ext
