/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.CategoryTheory.ObjectProperty.LimitsOfShape
public import Mathlib.CategoryTheory.Triangulated.Subcategory
public import TauCeti.Algebra.Category.ModuleCat.Tower.Product
public import TauCeti.Algebra.Homology.DerivedCategory.MappingCone
public import TauCeti.Algebra.Homology.HomotopyCategory.MappingCocone.Basic
public import TauCeti.CategoryTheory.Preadditive.FunctorCategory
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.ModuleCat.Products
import TauCeti.Algebra.Homology.DerivedCategory.Product

/-!
# Derived limits of towers of complexes of modules

Let `K` be a cochain complex of towers of `R`-modules, an object of
`CochainComplex (ℕᵒᵖ ⥤ ModuleCat R) ℤ`. Its product complex `∏ₙ Kₙ` carries the shift chain
map `δ(x)ₙ = xₙ - φₙ(xₙ₊₁)`, and the *homotopy limit* `holim K` is the mapping cocone
`Cone(δ)[-1]` of `δ`. This file shows that `holim` is a functor sending quasi-isomorphisms of
complexes of towers to quasi-isomorphisms, so that it descends to the **derived limit functor**
`Rlim : D(ℕᵒᵖ ⥤ ModuleCat R) ⥤ D(R)` between derived categories, computed on every complex of
towers by its homotopy limit. By construction `holim K` sits in the fibre triangle
`holim K → ∏ₙ Kₙ → ∏ₙ Kₙ → (holim K)[1]` of `δ`, which is distinguished in `D(R)`; consequently
the projections `Rlim K → Kₙ` are compatible with the transition maps `Kₙ₊₁ → Kₙ` in `D(R)`,
although the corresponding maps of complexes are only compatible up to homotopy.

When every term of `K` is a tower with vanishing `lim¹`, for instance when all transitions are
surjective, the derived limit is the termwise limit complex `lim K`: the inclusion
`lim K → ∏ₙ Kₙ` lifts to a quasi-isomorphism `lim K → holim K`, because
`0 → lim K → ∏ₙ Kₙ → ∏ₙ Kₙ → 0` is then a short exact sequence of complexes. Under the resulting
isomorphism `Rlim K ≅ lim K` the projections of `Rlim K` are the projections of the limit.

The homotopy limit is the mapping cocone functor of the natural transformation `δ`
(`NatTrans.mappingCoconeFunctor`), so it commutes with the shifts of complexes, and its projection
`holim K → ∏ₙ Kₙ` is compatible with these isomorphisms. Through the localization this equips
`Rlim` with `Functor.CommShift ℤ`, that is with coherent isomorphisms `Rlim (K⟦a⟧) ≅ (Rlim K)⟦a⟧`,
compatible with the identification of `Rlim` with the homotopy limit. The homotopy limit sends
the mapping cone triangle of a morphism of complexes of towers to the mapping cone triangle of its
image (`NatTrans.mappingCoconeFunctorMapTriangleIso`), so `Rlim` is a triangulated functor: it
sends distinguished triangles of towers, with their connecting morphisms, to distinguished
triangles of `D(R)`.

The key input is that products of modules are exact: the product functor `A ↦ ∏ₙ Aₙ` on towers
(`TauCeti.ModuleTower.productFunctor`) preserves homology, hence quasi-isomorphisms of complexes,
and a commutative square of quasi-isomorphisms induces a quasi-isomorphism of mapping cones.

Here a complex of towers is a cochain complex in the functor category `ℕᵒᵖ ⥤ ModuleCat R`, the
setting of the derived category of towers. The product complex of `TauCeti.ComplexTower`, for
towers of complexes `ℕᵒᵖ ⥤ CochainComplex (ModuleCat R) ℤ`, has the same terms and
differentials; the functorial form `ModuleTower.productComplexFunctor` is the one compatible
with localization.

## Main declarations

* `TauCeti.ModuleTower.productComplexFunctor`: the product complex `∏ₙ Kₙ`, which preserves
  quasi-isomorphisms.
* `TauCeti.ModuleTower.complexShift`: the shift chain maps `δ`, as a natural endomorphism of the
  product complex functor.
* `TauCeti.ModuleTower.homotopyLimitFunctor`: the homotopy limit `Cone(δ)[-1]`, which preserves
  quasi-isomorphisms (`TauCeti.ModuleTower.quasiIso_homotopyLimitFunctor_map`).
* `TauCeti.ModuleTower.homotopyLimitTriangle`: the fibre triangle of `δ`, distinguished in the
  derived category (`TauCeti.ModuleTower.homotopyLimitTriangle_distinguished`).
* `TauCeti.ModuleTower.derivedLimit`: the derived limit functor `Rlim`, with
  `TauCeti.ModuleTower.derivedLimitFactors : Q ⋙ Rlim ≅ holim ⋙ Q`, and its commutation with
  the shifts, as a `Functor.CommShift ℤ` instance compatible with `derivedLimitFactors`, which
  makes it a triangulated functor (`Functor.IsTriangulated`).
* `TauCeti.ModuleTower.compDerivedLimitFactors`: the composite of the derived limit with a functor
  computed on complexes, computed by homotopy limits.
* `TauCeti.ModuleTower.derivedLimitπ`: the projections `Rlim K → Kₙ`, compatible with the
  transitions (`TauCeti.ModuleTower.derivedLimitπ_comp_transition`); in functorial form on the
  derived category of towers they are `TauCeti.ModuleTower.derivedLimitπNatTrans`.
* `TauCeti.ModuleTower.homotopyLimitLift`: the natural comparison map `lim K → holim K`, whose
  projections are the inclusion of `lim K` and zero, a quasi-isomorphism when every term has
  vanishing `lim¹` (`TauCeti.ModuleTower.quasiIso_homotopyLimitLift`).
* `TauCeti.ModuleTower.derivedLimitIsoLimComplex`: the isomorphism `Rlim K ≅ lim K` in that case,
  compatible with the projections
  (`TauCeti.ModuleTower.derivedLimitIsoLimComplex_inv_comp_derivedLimitπ`).
* `TauCeti.ModuleTower.constLimComplexIso`: the termwise limit of the constant tower on a complex
  `K` is `K`; its levels are identified with `K` by `TauCeti.ModuleTower.constComplexEvalIso`.
* `TauCeti.ModuleTower.constDerivedLimitIso`: the derived limit of the constant tower on an object
  `M` of `D(R)` is `M`.
* `CategoryTheory.ObjectProperty.derivedLimit`: a triangulated property closed under isomorphisms
  and countable products passes from all stages of a tower to its derived limit.

## References

* [Stacks: More on Algebra, Lemma 15.87.1, Tag 0919](https://stacks.math.columbia.edu/tag/0919)
* [Stacks, Tag 091D](https://stacks.math.columbia.edu/tag/091D) (derived limits of inverse
  systems as fibres of `1 - shift` on products)
* M. Bökstedt and A. Neeman, *Homotopy limits in triangulated categories*, Compositio Math. 86
  (1993), 209–234.
-/

public section

noncomputable section

namespace TauCeti

open CategoryTheory Opposite CochainComplex

universe w w' w'' v u

namespace ModuleTower

variable (R : Type u) [Ring R]

section Complexes

/-- The product complex `∏ₙ Kₙ` of a cochain complex of towers. -/
abbrev productComplexFunctor :
    CochainComplex (ModuleTower.{v} R) ℤ ⥤ CochainComplex (ModuleCat.{v} R) ℤ :=
  (productFunctor R).mapHomologicalComplex _

/-- The shift chain maps `δ : ∏ₙ Kₙ → ∏ₙ Kₙ`, natural in the complex of towers `K`. -/
def complexShift : productComplexFunctor.{v} R ⟶ productComplexFunctor.{v} R :=
  NatTrans.mapHomologicalComplex (shiftNatTrans R) _

@[simp]
theorem complexShift_app_f (K : CochainComplex (ModuleTower.{v} R) ℤ) (i : ℤ) :
    ((complexShift R).app K).f i = ModuleCat.ofHom (K.X i).shift :=
  (rfl)

variable {R}

/-- The product complex functor preserves quasi-isomorphisms, since products of modules are
exact. -/
instance quasiIso_productComplexFunctor_map {K L : CochainComplex (ModuleTower.{v} R) ℤ}
    (f : K ⟶ L) [QuasiIso f] : QuasiIso ((productComplexFunctor R).map f) :=
  HomologicalComplex.quasiIso_map_of_preservesHomology f _

variable (R)

/-- The homotopy limit `Cone(δ)[-1]` of a cochain complex of towers `K`: the mapping cocone of
the shift chain map `δ : ∏ₙ Kₙ → ∏ₙ Kₙ`. It computes the derived limit `Rlim K`. -/
@[expose]
def homotopyLimitFunctor :
    CochainComplex (ModuleTower.{v} R) ℤ ⥤ CochainComplex (ModuleCat.{v} R) ℤ :=
  NatTrans.mappingCoconeFunctor (complexShift R)

theorem homotopyLimitFunctor_obj (K : CochainComplex (ModuleTower.{v} R) ℤ) :
    (homotopyLimitFunctor R).obj K = mappingCocone ((complexShift R).app K) :=
  (rfl)

theorem homotopyLimitFunctor_map {K L : CochainComplex (ModuleTower.{v} R) ℤ} (f : K ⟶ L) :
    (homotopyLimitFunctor R).map f = mappingCocone.map _ _ ((productComplexFunctor R).map f)
      ((productComplexFunctor R).map f) ((complexShift R).naturality f).symm :=
  (rfl)

variable {R}

/-- The map `holim K → ∏ₙ Kₙ` from the homotopy limit of a complex of towers to its product
complex. -/
def homotopyLimitFst (K : CochainComplex (ModuleTower.{v} R) ℤ) :
    (homotopyLimitFunctor R).obj K ⟶ (productComplexFunctor R).obj K :=
  mappingCocone.fst _

theorem homotopyLimitFst_def (K : CochainComplex (ModuleTower.{v} R) ℤ) :
    homotopyLimitFst K = mappingCocone.fst ((complexShift R).app K) :=
  (rfl)

/-- The map `holim K → ∏ₙ Kₙ` is natural in the complex of towers `K`. -/
@[reassoc]
theorem homotopyLimitFunctor_map_comp_homotopyLimitFst
    {K L : CochainComplex (ModuleTower.{v} R) ℤ} (f : K ⟶ L) :
    (homotopyLimitFunctor R).map f ≫ homotopyLimitFst L =
      homotopyLimitFst K ≫ (productComplexFunctor R).map f :=
  mappingCocone.map_fst _ _ _ _
    ((complexShift R).naturality f).symm

variable (R) in
/-- The shift chain maps `δ` commute with the shifts of complexes of towers. -/
instance : NatTrans.CommShift (complexShift R) ℤ :=
  inferInstanceAs (NatTrans.CommShift (NatTrans.mapHomologicalComplex (shiftNatTrans R) _) ℤ)

/-- The homotopy limit commutes with the shifts, as the mapping cocone functor of the shift chain
maps `δ` (`NatTrans.mappingCoconeFunctor`). For this structure the projection `holim K → ∏ₙ Kₙ`
commutes with the shifts: it is the natural transformation `NatTrans.mappingCoconeFunctorFst`,
whose compatibility with the shifts is an instance. -/
noncomputable instance : (homotopyLimitFunctor R).CommShift ℤ :=
  inferInstanceAs ((NatTrans.mappingCoconeFunctor (complexShift R)).CommShift ℤ)

/-- The fibre triangle `holim K → ∏ₙ Kₙ → ∏ₙ Kₙ → (holim K)[1]` of the shift chain map, the
mapping cocone triangle of `δ`. -/
@[expose, simps! obj₁ obj₂ obj₃ mor₁ mor₂ mor₃]
def homotopyLimitTriangle (K : CochainComplex (ModuleTower.{v} R) ℤ) :
    Pretriangulated.Triangle (CochainComplex (ModuleCat.{v} R) ℤ) :=
  Pretriangulated.Triangle.mk (homotopyLimitFst K) ((complexShift R).app K)
    (mappingCocone.triangle ((complexShift R).app K)).mor₃

/-- The fibre triangle of the shift becomes distinguished in the derived category. -/
theorem homotopyLimitTriangle_distinguished [HasDerivedCategory.{w'} (ModuleCat.{v} R)]
    (K : CochainComplex (ModuleTower.{v} R) ℤ) :
    DerivedCategory.Q.mapTriangle.obj (homotopyLimitTriangle K) ∈
      distTriang (DerivedCategory (ModuleCat.{v} R)) :=
  DerivedCategory.mappingCocone_triangle_distinguished _

/-- In the derived category, the map `holim K → ∏ₙ Kₙ` composes to zero with the shift. -/
@[reassoc (attr := simp)]
theorem Q_map_homotopyLimitFst_comp_Q_map_complexShift
    [HasDerivedCategory.{w'} (ModuleCat.{v} R)] (K : CochainComplex (ModuleTower.{v} R) ℤ) :
    DerivedCategory.Q.map (homotopyLimitFst K) ≫ DerivedCategory.Q.map ((complexShift R).app K) =
      0 :=
  Pretriangulated.comp_distTriang_mor_zero₁₂ _ (homotopyLimitTriangle_distinguished K)

/-- The homotopy limit sends quasi-isomorphisms of complexes of towers to quasi-isomorphisms. -/
instance quasiIso_homotopyLimitFunctor_map {K L : CochainComplex (ModuleTower.{v} R) ℤ}
    (f : K ⟶ L) [QuasiIso f] : QuasiIso ((homotopyLimitFunctor R).map f) := by
  rw [homotopyLimitFunctor_map]
  exact (quasiIso_shift_iff _ (-1)).2 inferInstance

variable (R)

/-- The homotopy limit inverts quasi-isomorphisms after localization. -/
theorem quasiIso_isInvertedBy_homotopyLimitFunctor_comp_Q
    [HasDerivedCategory.{w'} (ModuleCat.{v} R)] :
    (HomologicalComplex.quasiIso (ModuleTower.{v} R) (ComplexShape.up ℤ)).IsInvertedBy
      (homotopyLimitFunctor R ⋙ DerivedCategory.Q) := fun _ _ f hf ↦ by
  have : QuasiIso f := hf
  dsimp only [Functor.comp_map]
  infer_instance

/-- The termwise limit `lim K` of a cochain complex of towers `K`. -/
abbrev limComplexFunctor :
    CochainComplex (ModuleTower.{v} R) ℤ ⥤ CochainComplex (ModuleCat.{v} R) ℤ :=
  (limFunctor R).mapHomologicalComplex _

/-- The inclusion `lim K → ∏ₙ Kₙ` of the termwise limit into the product complex. -/
def limComplexι : limComplexFunctor.{v} R ⟶ productComplexFunctor.{v} R :=
  NatTrans.mapHomologicalComplex (limι R) _

variable {R}

@[simp]
theorem limComplexι_app_f (K : CochainComplex (ModuleTower.{v} R) ℤ) (i : ℤ) :
    ((limComplexι R).app K).f i = (limι R).app (K.X i) :=
  (rfl)

variable (R) in
/-- The termwise limit of the constant tower on a complex `K` is `K`, naturally in `K`. -/
def constLimComplexIso : 𝟭 (CochainComplex (ModuleCat.{v} R) ℤ) ≅
    (Functor.const ℕᵒᵖ).mapHomologicalComplex _ ⋙ limComplexFunctor R :=
  (Functor.mapHomologicalComplexCompIso constLimIso.symm _ ≪≫
    Functor.mapHomologicalComplexIdIso _ _).symm

/-- In each degree, `constLimComplexIso` is the isomorphism `constLimIso` for modules. -/
@[simp]
theorem constLimComplexIso_hom_app_f (K : CochainComplex (ModuleCat.{v} R) ℤ) (n : ℤ) :
    ((constLimComplexIso R).hom.app K).f n = constLimIso.hom.app (K.X n) :=
  -- By definition, the left side is the identity, from `Functor.mapHomologicalComplexIdIso`,
  -- followed by the right side.
  Category.id_comp _

/-- The `n`-th level of the constant tower on a complex `K` is `K`, by the identity in each
degree. -/
@[expose, simps! hom_f inv_f]
def constComplexEvalIso (n : ℕ) (K : CochainComplex (ModuleCat.{v} R) ℤ) :
    (((evaluation ℕᵒᵖ (ModuleCat.{v} R)).obj (op n)).mapHomologicalComplex _).obj
      (((Functor.const ℕᵒᵖ).mapHomologicalComplex (.up ℤ)).obj K) ≅ K :=
  (Functor.mapHomologicalComplexCompIso (Functor.constCompEvaluationObj _ (op n)) _ ≪≫
    Functor.mapHomologicalComplexIdIso _ _).app K

/-- The termwise limit is killed by the shift: `lim K → ∏ₙ Kₙ → ∏ₙ Kₙ` vanishes. -/
@[reassoc (attr := simp)]
theorem limComplexι_app_comp_complexShift_app (K : CochainComplex (ModuleTower.{v} R) ℤ) :
    (limComplexι R).app K ≫ (complexShift R).app K = 0 := by
  ext i : 1
  exact limι_app_comp_shiftNatTrans_app R (K.X i)

/-- The comparison map `lim K → holim K` from the termwise limit of a complex of towers to its
homotopy limit, lifting the inclusion `lim K → ∏ₙ Kₙ` through the mapping cocone of `δ`. -/
def homotopyLimitLift (K : CochainComplex (ModuleTower.{v} R) ℤ) :
    (limComplexFunctor R).obj K ⟶ (homotopyLimitFunctor R).obj K :=
  mappingCocone.lift _ ((limComplexι R).app K) 0 (by simp)

/-- The comparison map `lim K → holim K` followed by `holim K → ∏ₙ Kₙ` is the inclusion of the
termwise limit. -/
@[reassoc (attr := simp)]
theorem homotopyLimitLift_comp_homotopyLimitFst (K : CochainComplex (ModuleTower.{v} R) ℤ) :
    homotopyLimitLift K ≫ homotopyLimitFst K = (limComplexι R).app K :=
  mappingCocone.lift_fst _ _ _ _

/-- The comparison map `lim K → holim K` has vanishing second component in the mapping cocone
of `δ`. -/
@[simp, reassoc]
theorem homotopyLimitLift_f_snd_v (K : CochainComplex (ModuleTower.{v} R) ℤ) (p q : ℤ)
    (hpq : p + -1 = q) :
    (homotopyLimitLift K).f p ≫ (mappingCocone.snd ((complexShift R).app K)).v p q hpq = 0 :=
  (mappingCocone.lift_f_snd_v _ _ _ _ p q hpq).trans (HomComplex.Cochain.zero_v ..)

/-- The comparison map `lim K → holim K` is natural in the complex of towers `K`. -/
@[reassoc]
theorem homotopyLimitLift_naturality {K L : CochainComplex (ModuleTower.{v} R) ℤ} (f : K ⟶ L) :
    (limComplexFunctor R).map f ≫ homotopyLimitLift L =
      homotopyLimitLift K ≫ (homotopyLimitFunctor R).map f := by
  -- Both sides are compared through the two projections of the mapping cocone.
  have hfst : (limComplexFunctor R).map f ≫ homotopyLimitLift L ≫ homotopyLimitFst L =
      homotopyLimitLift K ≫ (homotopyLimitFunctor R).map f ≫ homotopyLimitFst L := by
    rw [homotopyLimitLift_comp_homotopyLimitFst, homotopyLimitFunctor_map_comp_homotopyLimitFst,
      homotopyLimitLift_comp_homotopyLimitFst_assoc]
    exact (limComplexι R).naturality f
  have hsnd := mappingCocone.map_f_snd_v _ _
    ((productComplexFunctor R).map f) ((productComplexFunctor R).map f)
    ((complexShift R).naturality f).symm
  ext p : 1
  apply mappingCocone.ext_to _ p (p + -1) rfl
  · have h := HomologicalComplex.congr_hom hfst p
    simp only [HomologicalComplex.comp_f] at h
    exact (Category.assoc _ _ _).trans (h.trans (Category.assoc _ _ _).symm)
  · have h₁ : ((limComplexFunctor R).map f).f p ≫ (homotopyLimitLift L).f p ≫
        (mappingCocone.snd _).v p (p + -1) rfl = 0 := by
      rw [homotopyLimitLift_f_snd_v, Limits.comp_zero]
    have h₂ : (homotopyLimitLift K).f p ≫ ((homotopyLimitFunctor R).map f).f p ≫
        (mappingCocone.snd _).v p (p + -1) rfl = 0 := by
      -- `(homotopyLimitFunctor R).map f` is `mappingCocone.map` only up to unfolding.
      erw [hsnd p, homotopyLimitLift_f_snd_v_assoc K p (p + -1) rfl, Limits.zero_comp]
    exact (Category.assoc _ _ _).trans (h₁.trans (h₂.symm.trans (Category.assoc _ _ _).symm))

/-- For a complex of towers whose terms have vanishing `lim¹`, for instance towers with surjective
transitions, the comparison map `lim K → holim K` is a quasi-isomorphism. -/
theorem quasiIso_homotopyLimitLift {K : CochainComplex (ModuleTower.{v} R) ℤ}
    (hK : ∀ i, Subsingleton (K.X i).limOne) :
    QuasiIso (homotopyLimitLift K) :=
  mappingCocone.quasiIso_lift_of_shortExact (S := ShortComplex.mk _ _
    (limComplexι_app_comp_complexShift_app K))
    (HomologicalComplex.shortExact_of_degreewise_shortExact _ fun i ↦
      shortExact_limι_shiftNatTrans (hK i))

end Complexes

section Derived

variable [HasDerivedCategory.{w} (ModuleTower.{v} R)] [HasDerivedCategory.{w'} (ModuleCat.{v} R)]

/-- The **derived limit** functor `Rlim : D(ℕᵒᵖ ⥤ ModuleCat R) ⥤ D(R)` on the derived category of
towers of `R`-modules, induced by the homotopy limit `Cone(δ)[-1]`
(`ModuleTower.derivedLimitFactors`). -/
def derivedLimit :
    DerivedCategory (ModuleTower.{v} R) ⥤ DerivedCategory (ModuleCat.{v} R) :=
  Localization.lift _ (quasiIso_isInvertedBy_homotopyLimitFunctor_comp_Q R)
    (DerivedCategory.Q (C := ModuleTower.{v} R))

@[no_expose]
instance : Localization.Lifting (DerivedCategory.Q (C := ModuleTower.{v} R))
    (HomologicalComplex.quasiIso (ModuleTower.{v} R) (ComplexShape.up ℤ))
    (homotopyLimitFunctor R ⋙ DerivedCategory.Q) (derivedLimit R) :=
  Localization.liftingLift _ (quasiIso_isInvertedBy_homotopyLimitFunctor_comp_Q R) _

/-- On a complex of towers, the derived limit is computed by the homotopy limit. -/
def derivedLimitFactors :
    DerivedCategory.Q ⋙ derivedLimit R ≅ homotopyLimitFunctor R ⋙ DerivedCategory.Q :=
  Localization.Lifting.iso (DerivedCategory.Q (C := ModuleTower.{v} R))
    (HomologicalComplex.quasiIso (ModuleTower.{v} R) (ComplexShape.up ℤ)) _ _

variable {R} in
/-- If a functor `F` to the derived category of towers is computed on complexes by `P`, then its
composite with the derived limit is computed by the homotopy limits of the complexes of towers
`P K`. -/
def compDerivedLimitFactors {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory.{w''} C]
    {F : DerivedCategory C ⥤ DerivedCategory (ModuleTower.{v} R)}
    {P : CochainComplex C ℤ ⥤ CochainComplex (ModuleTower.{v} R) ℤ}
    (e : DerivedCategory.Q ⋙ F ≅ P ⋙ DerivedCategory.Q) :
    DerivedCategory.Q ⋙ F ⋙ derivedLimit R ≅ (P ⋙ homotopyLimitFunctor R) ⋙ DerivedCategory.Q :=
  Functor.isoWhiskerRight e (derivedLimit R) ≪≫ Functor.isoWhiskerLeft P (derivedLimitFactors R)

variable {R} in
/-- The inverse of `compDerivedLimitFactors` in terms of the identifications for the derived limit
and for `F`. -/
theorem compDerivedLimitFactors_inv_app {C : Type*} [Category* C] [Abelian C]
    [HasDerivedCategory.{w''} C] {F : DerivedCategory C ⥤ DerivedCategory (ModuleTower.{v} R)}
    {P : CochainComplex C ℤ ⥤ CochainComplex (ModuleTower.{v} R) ℤ}
    (e : DerivedCategory.Q ⋙ F ≅ P ⋙ DerivedCategory.Q) (K : CochainComplex C ℤ) :
    (compDerivedLimitFactors e).inv.app K =
      (derivedLimitFactors R).inv.app (P.obj K) ≫ (derivedLimit R).map (e.inv.app K) :=
  (rfl)

/-- The derived limit commutes with the shifts: `Rlim (K⟦a⟧) ≅ (Rlim K)⟦a⟧`, induced by the
commutation of the homotopy limit with the shifts. -/
noncomputable instance : (derivedLimit R).CommShift ℤ :=
  Functor.commShiftOfLocalization DerivedCategory.Q
    (HomologicalComplex.quasiIso (ModuleTower.{v} R) (ComplexShape.up ℤ)) ℤ
    (homotopyLimitFunctor R ⋙ DerivedCategory.Q) (derivedLimit R)

/-- The identification of the derived limit with the homotopy limit is compatible with the
shifts. -/
instance : NatTrans.CommShift (derivedLimitFactors R).hom ℤ :=
  inferInstanceAs (NatTrans.CommShift (Localization.Lifting.iso DerivedCategory.Q
    (HomologicalComplex.quasiIso (ModuleTower.{v} R) (ComplexShape.up ℤ))
    (homotopyLimitFunctor R ⋙ DerivedCategory.Q) (derivedLimit R)).hom ℤ)

/-- The derived limit is a triangulated functor: it sends distinguished triangles of the derived
category of towers to distinguished triangles of `D(R)`, retaining their connecting morphisms
through its commutation with the shifts. This rests on the homotopy limit sending the mapping
cone triangle of a morphism of complexes of towers to the mapping cone triangle of its image
(`NatTrans.mappingCoconeFunctorMapTriangleIso`). -/
instance : (derivedLimit R).IsTriangulated :=
  (derivedLimit R).isTriangulated_of_mapTriangle_mappingCone_triangle (homotopyLimitFunctor R)
    (derivedLimitFactors R) fun φ ↦
      -- homotopyLimitFunctor uses the mapping cocone functor and its shift structure.
      -- Its complexShift is mapHomologicalComplex applied to shiftNatTrans R.
      NatTrans.mappingCoconeFunctorMapTriangleIso (shiftNatTrans R) φ

end Derived

section Projections

variable [HasDerivedCategory.{w} (ModuleTower.{v} R)] [HasDerivedCategory.{w'} (ModuleCat.{v} R)]
  {R}

/-- The projection `Rlim K → Kₙ` of the derived limit of a complex of towers onto its `n`-th
complex, induced by the projection `∏ₖ Kₖ → Kₙ`. -/
def derivedLimitπ (K : CochainComplex (ModuleTower.{v} R) ℤ) (n : ℕ) :
    (derivedLimit R).obj (DerivedCategory.Q.obj K) ⟶
      DerivedCategory.Q.obj
        ((((evaluation ℕᵒᵖ (ModuleCat.{v} R)).obj (op n)).mapHomologicalComplex _).obj K) :=
  (derivedLimitFactors R).hom.app K ≫ DerivedCategory.Q.map
    (homotopyLimitFst K ≫ (NatTrans.mapHomologicalComplex (productπ R n) _).app K)

theorem derivedLimitπ_def (K : CochainComplex (ModuleTower.{v} R) ℤ) (n : ℕ) :
    derivedLimitπ K n = (derivedLimitFactors R).hom.app K ≫ DerivedCategory.Q.map
      (homotopyLimitFst K ≫ (NatTrans.mapHomologicalComplex (productπ R n) _).app K) :=
  (rfl)

/-- The projections of the derived limit are compatible with the transition maps
`Kₙ₊₁ → Kₙ` of the tower. -/
theorem derivedLimitπ_comp_transition (K : CochainComplex (ModuleTower.{v} R) ℤ) (n : ℕ) :
    derivedLimitπ K (n + 1) ≫ DerivedCategory.Q.map
        ((NatTrans.mapHomologicalComplex
          ((evaluation ℕᵒᵖ (ModuleCat.{v} R)).map (homOfLE (Nat.le_succ n)).op) _).app K) =
      derivedLimitπ K n := by
  -- At the level of complexes, `πₙ₊₁ ≫ φₙ = πₙ - δ ≫ πₙ`.
  have h : (NatTrans.mapHomologicalComplex (productπ R (n + 1)) _).app K ≫
      (NatTrans.mapHomologicalComplex
        ((evaluation ℕᵒᵖ (ModuleCat.{v} R)).map (homOfLE (Nat.le_succ n)).op) _).app K =
        (NatTrans.mapHomologicalComplex (productπ R n) _).app K -
          (complexShift R).app K ≫ (NatTrans.mapHomologicalComplex (productπ R n) _).app K := by
    have h₀ := shiftNatTrans_comp_productπ R n
    rw [eq_sub_iff_add_eq, ← eq_sub_iff_add_eq'] at h₀
    ext i : 1
    exact congr_app h₀ (K.X i)
  -- The correction term factors through `holim K → ∏ₙ Kₙ → ∏ₙ Kₙ`, which vanishes in `D(R)`.
  rw [derivedLimitπ_def, derivedLimitπ_def, Category.assoc, ← CategoryTheory.Functor.map_comp,
    Category.assoc, h]
  simp [Preadditive.comp_sub]

variable (R) in
/-- The projection `Rlim M → Mₙ` of the derived limit onto the `n`-th level, as a natural
transformation of functors on the derived category of towers. -/
def derivedLimitπNatTrans (n : ℕ) :
    derivedLimit R ⟶ ((evaluation ℕᵒᵖ (ModuleCat.{v} R)).obj (op n)).mapDerivedCategory :=
  Localization.liftNatTrans DerivedCategory.Q
    (HomologicalComplex.quasiIso (ModuleTower.{v} R) (ComplexShape.up ℤ))
    (homotopyLimitFunctor R ⋙ DerivedCategory.Q)
    (((evaluation ℕᵒᵖ (ModuleCat.{v} R)).obj (op n)).mapHomologicalComplex _ ⋙ DerivedCategory.Q)
    _ _
    { app K := DerivedCategory.Q.map
        (homotopyLimitFst K ≫ (NatTrans.mapHomologicalComplex (productπ R n) _).app K)
      naturality K L f := by
        simp only [Functor.comp_map, ← Functor.map_comp, Category.assoc,
          homotopyLimitFunctor_map_comp_homotopyLimitFst_assoc, NatTrans.naturality] }

/-- On a complex of towers, `derivedLimitπNatTrans` is the projection `derivedLimitπ`. -/
theorem derivedLimitπNatTrans_app_Q_obj (K : CochainComplex (ModuleTower.{v} R) ℤ) (n : ℕ) :
    (derivedLimitπNatTrans R n).app (DerivedCategory.Q.obj K) = derivedLimitπ K n ≫
      ((evaluation ℕᵒᵖ (ModuleCat.{v} R)).obj (op n)).mapDerivedCategoryFactors.inv.app K := by
  rw [derivedLimitπNatTrans, Localization.liftNatTrans_app, derivedLimitπ_def, Category.assoc]
  -- The two lifting isomorphisms are `derivedLimitFactors` and `mapDerivedCategoryFactors`, by
  -- definition of the instances.
  rfl

/-- The projections of the derived limit are compatible with the transitions of the tower. -/
@[reassoc (attr := simp)]
theorem derivedLimitπNatTrans_app_comp_transition (M : DerivedCategory (ModuleTower.{v} R))
    (n : ℕ) :
    (derivedLimitπNatTrans R (n + 1)).app M ≫ (NatTrans.mapDerivedCategory
      ((evaluation ℕᵒᵖ (ModuleCat.{v} R)).map (homOfLE (Nat.le_succ n)).op)).app M =
        (derivedLimitπNatTrans R n).app M := by
  suffices h : derivedLimitπNatTrans R (n + 1) ≫ NatTrans.mapDerivedCategory
      ((evaluation ℕᵒᵖ (ModuleCat.{v} R)).map (homOfLE (Nat.le_succ n)).op) =
        derivedLimitπNatTrans R n from congr_app h M
  refine Localization.natTrans_ext DerivedCategory.Q
    (HomologicalComplex.quasiIso (ModuleTower.{v} R) (ComplexShape.up ℤ)) fun K ↦ ?_
  rw [NatTrans.comp_app, derivedLimitπNatTrans_app_Q_obj, derivedLimitπNatTrans_app_Q_obj,
    NatTrans.mapDerivedCategory_app_Q_obj, Category.assoc, Iso.inv_hom_id_app_assoc,
    ← derivedLimitπ_comp_transition K n, Category.assoc]

end Projections

section LimComplex

variable [HasDerivedCategory.{w} (ModuleTower.{v} R)] [HasDerivedCategory.{w'} (ModuleCat.{v} R)]
  {R}

/-- For a complex of towers whose terms have vanishing `lim¹`, for instance towers with surjective
transitions, the derived limit is the termwise limit: `Rlim K ≅ lim K` in `D(R)`, through the
comparison map `lim K → holim K`. -/
def derivedLimitIsoLimComplex (K : CochainComplex (ModuleTower.{v} R) ℤ)
    (hK : ∀ i, Subsingleton (K.X i).limOne) :
    (derivedLimit R).obj (DerivedCategory.Q.obj K) ≅
      DerivedCategory.Q.obj ((limComplexFunctor R).obj K) :=
  have := quasiIso_homotopyLimitLift hK
  (derivedLimitFactors R).app K ≪≫ (asIso (DerivedCategory.Q.map (homotopyLimitLift K))).symm

theorem derivedLimitIsoLimComplex_inv (K : CochainComplex (ModuleTower.{v} R) ℤ)
    (hK : ∀ i, Subsingleton (K.X i).limOne) :
    (derivedLimitIsoLimComplex K hK).inv =
      DerivedCategory.Q.map (homotopyLimitLift K) ≫ (derivedLimitFactors R).inv.app K :=
  (rfl)

/-- Under the identification of the derived limit with the termwise limit, the projections
`Rlim K → Kₙ` become the projections `lim K → Kₙ`. -/
@[reassoc (attr := simp)]
theorem derivedLimitIsoLimComplex_inv_comp_derivedLimitπ
    (K : CochainComplex (ModuleTower.{v} R) ℤ)
    (hK : ∀ i, Subsingleton (K.X i).limOne) (n : ℕ) :
    (derivedLimitIsoLimComplex K hK).inv ≫ derivedLimitπ K n =
      DerivedCategory.Q.map
        ((limComplexι R).app K ≫ (NatTrans.mapHomologicalComplex (productπ R n) _).app K) := by
  rw [derivedLimitIsoLimComplex_inv, derivedLimitπ_def, Category.assoc,
    Iso.inv_hom_id_app_assoc, ← CategoryTheory.Functor.map_comp,
    homotopyLimitLift_comp_homotopyLimitFst_assoc]

end LimComplex

section Const

variable [HasDerivedCategory.{w} (ModuleTower.{v} R)] [HasDerivedCategory.{w'} (ModuleCat.{v} R)]
  {R}

omit [HasDerivedCategory.{w'} (ModuleCat.{v} R)] [HasDerivedCategory.{w} (ModuleTower.{v} R)] in
/-- The isomorphism from a complex `K` to the termwise limit of the constant tower on `K`, followed
by the projection to the `n`-th level, is the identification of that level with `K`. -/
theorem constLimComplexIso_hom_app_comp_productπ (K : CochainComplex (ModuleCat.{v} R) ℤ) (n : ℕ) :
    (constLimComplexIso R).hom.app K ≫ (limComplexι R).app _ ≫
      (NatTrans.mapHomologicalComplex (productπ R n) _).app _ = (constComplexEvalIso n K).inv := by
  ext i : 1
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, constLimComplexIso_hom_app_f,
    limComplexι_app_f, NatTrans.mapHomologicalComplex_app_f, constComplexEvalIso_inv_f]
  -- In degree `i` the constant tower on `K` is the constant tower on `K.X i`, by definition of
  -- `Functor.mapHomologicalComplex`.
  exact constLimIso_hom_app_comp_limι_app_comp_productπ_app (K.X i) n

omit [HasDerivedCategory.{w} (ModuleTower.{v} R)] in
variable (R) in
/-- On a complex `K`, the homotopy limit of the constant tower on `K` is `K`, through the map from
`K` given by the constant families. -/
private def constHomotopyLimitIso : DerivedCategory.Q ≅
    ((Functor.const ℕᵒᵖ : ModuleCat.{v} R ⥤ ModuleTower.{v} R).mapHomologicalComplex (.up ℤ) ⋙
      homotopyLimitFunctor R) ⋙ DerivedCategory.Q :=
  NatIso.ofComponents
    (fun K ↦
      have := quasiIso_homotopyLimitLift
        (K := ((Functor.const ℕᵒᵖ).mapHomologicalComplex (.up ℤ)).obj K)
        fun i ↦ subsingleton_limOne_const (K.X i)
      asIso (DerivedCategory.Q.map ((constLimComplexIso R).hom.app K ≫ homotopyLimitLift _)))
    fun {K L} f ↦ by
      have h : f ≫ (constLimComplexIso R).hom.app L =
          (constLimComplexIso R).hom.app K ≫ (limComplexFunctor R).map
            (((Functor.const ℕᵒᵖ).mapHomologicalComplex (.up ℤ)).map f) :=
        (constLimComplexIso R).hom.naturality f
      simp only [asIso_hom, Functor.comp_map, ← Functor.map_comp, reassoc_of% h, Category.assoc,
        homotopyLimitLift_naturality]

variable (R) in
/-- **The derived limit of a constant tower.** The derived limit of the constant tower on `M` is
`M`, naturally in `M`. -/
def constDerivedLimitIso : 𝟭 (DerivedCategory (ModuleCat.{v} R)) ≅
    (Functor.const ℕᵒᵖ : ModuleCat.{v} R ⥤ ModuleTower.{v} R).mapDerivedCategory ⋙
      derivedLimit R :=
  letI : Localization.Lifting DerivedCategory.Q
      (HomologicalComplex.quasiIso (ModuleCat.{v} R) (ComplexShape.up ℤ))
      (((Functor.const ℕᵒᵖ).mapHomologicalComplex _ ⋙ homotopyLimitFunctor R) ⋙ DerivedCategory.Q)
      ((Functor.const ℕᵒᵖ : ModuleCat.{v} R ⥤ ModuleTower.{v} R).mapDerivedCategory ⋙
        derivedLimit R) := 
    ⟨compDerivedLimitFactors (Functor.const ℕᵒᵖ).mapDerivedCategoryFactors⟩
  Localization.liftNatIso DerivedCategory.Q
    (HomologicalComplex.quasiIso (ModuleCat.{v} R) (ComplexShape.up ℤ)) DerivedCategory.Q
    (((Functor.const ℕᵒᵖ).mapHomologicalComplex _ ⋙ homotopyLimitFunctor R) ⋙ DerivedCategory.Q)
    _ _ (constHomotopyLimitIso R)

/-- On a complex `K`, the isomorphism from `K` to the derived limit of the constant tower on `K` is
the map from `K` to the homotopy limit of that tower given by the constant families. -/
theorem constDerivedLimitIso_hom_app_Q_obj (K : CochainComplex (ModuleCat.{v} R) ℤ) :
    (constDerivedLimitIso R).hom.app (DerivedCategory.Q.obj K) =
      DerivedCategory.Q.map ((constLimComplexIso R).hom.app K ≫ homotopyLimitLift _) ≫
        (derivedLimitFactors R).inv.app _ ≫
          (derivedLimit R).map ((Functor.const ℕᵒᵖ).mapDerivedCategoryFactors.inv.app K) := by
  rw [← compDerivedLimitFactors_inv_app, constDerivedLimitIso, Localization.liftNatIso_hom,
    Localization.liftNatTrans_app, Localization.Lifting.id_iso, Functor.rightUnitor_hom_app]
  -- The first factor is the identity of `(Q ⋙ 𝟭 _).obj K`, which is `Q.obj K` by definition, and
  -- the last one is the inverse of the lifting isomorphism chosen in `constDerivedLimitIso`.
  exact Category.id_comp _

/-- On a complex `K`, the composite of `K ≅ Rlim K` with the projection to the `n`-th level of the
constant tower is the identification of that level with `K`. -/
theorem constDerivedLimitIso_hom_app_comp_derivedLimitπNatTrans_app_Q_obj
    (K : CochainComplex (ModuleCat.{v} R) ℤ) (n : ℕ) :
    (constDerivedLimitIso R).hom.app (DerivedCategory.Q.obj K) ≫ (derivedLimitπNatTrans R n).app _ =
      DerivedCategory.Q.map (constComplexEvalIso n K).inv ≫
        ((evaluation ℕᵒᵖ (ModuleCat.{v} R)).obj (op n)).mapDerivedCategoryFactors.inv.app _ ≫
          ((evaluation ℕᵒᵖ (ModuleCat.{v} R)).obj (op n)).mapDerivedCategory.map
            ((Functor.const ℕᵒᵖ).mapDerivedCategoryFactors.inv.app K) := by
  have h : (derivedLimit R).map ((Functor.const ℕᵒᵖ).mapDerivedCategoryFactors.inv.app K) ≫
      (derivedLimitπNatTrans R n).app _ = (derivedLimitπNatTrans R n).app _ ≫
        ((evaluation ℕᵒᵖ (ModuleCat.{v} R)).obj (op n)).mapDerivedCategory.map
          ((Functor.const ℕᵒᵖ).mapDerivedCategoryFactors.inv.app K) :=
    (derivedLimitπNatTrans R n).naturality _
  rw [constDerivedLimitIso_hom_app_Q_obj, Category.assoc, Category.assoc]
  refine (congrArg (_ ≫ _ ≫ ·) h).trans ?_
  dsimp only [Functor.comp_obj]
  rw [derivedLimitπNatTrans_app_Q_obj, derivedLimitπ_def,
    ← constLimComplexIso_hom_app_comp_productπ]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc, ← Functor.map_comp_assoc,
    homotopyLimitLift_comp_homotopyLimitFst_assoc]

end Const

end ModuleTower

end TauCeti

open CategoryTheory CategoryTheory.Limits DerivedCategory Opposite TauCeti TauCeti.ModuleTower

/-- A triangulated property closed under isomorphisms and countable products holds for the
derived limit of any tower whose stages have the property. -/
theorem CategoryTheory.ObjectProperty.derivedLimit {R : Type u} [Ring R]
    [HasDerivedCategory.{w} (ModuleTower.{v} R)] [HasDerivedCategory.{w'} (ModuleCat.{v} R)]
    (P : ObjectProperty (DerivedCategory (ModuleCat.{v} R))) [P.IsTriangulated]
    [P.IsClosedUnderIsomorphisms] [P.IsClosedUnderLimitsOfShape (Discrete ℕ)]
    (M : DerivedCategory (ModuleTower.{v} R))
    (h : ∀ n : ℕ, P (((evaluation ℕᵒᵖ (ModuleCat.{v} R)).obj (op n)).mapDerivedCategory.obj M)) :
    P ((TauCeti.ModuleTower.derivedLimit R).obj M) := by
  let K := Q.objPreimage M
  let F := fun n : ℕ ↦ (evaluation ℕᵒᵖ (ModuleCat.{v} R)).obj (op n)
  let c : Fan (fun n ↦ ((F n).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) :=
    Fan.mk ((productComplexFunctor R).obj K) fun n ↦
      (NatTrans.mapHomologicalComplex (productπ R n) _).app K
  -- In each degree the projections are the concrete product projections of modules.
  have hc : IsLimit c := HomologicalComplex.isLimitOfEval _ c fun i ↦
    (Fan.isLimitMapConeEquiv (HomologicalComplex.eval _ _ i) _ c).symm <|
      ModuleCat.productConeIsLimit (fun n : ℕ ↦ (K.X i).obj (op n))
  -- The ring and its modules may lie in different universes.
  have := (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}).preservesFiniteColimits_of_preservesHomology
  have : HasExactLimitsOfShape (Discrete ℕ) (ModuleCat.{v} R) :=
    HasExactLimitsOfShape.domain_of_functor _ (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})
  have hp : P (Q.obj ((productComplexFunctor R).obj K)) := by
    refine P.prop_of_isLimit (isLimitOfPreserves Q hc) ?_
    intro ⟨n⟩
    exact P.prop_of_iso ((F n).mapDerivedCategory.mapIso (Q.objObjPreimageIso M).symm ≪≫
      (F n).mapDerivedCategoryFactors.app K) (h n)
  let e := ((derivedLimitFactors R).app K).symm ≪≫
    (TauCeti.ModuleTower.derivedLimit R).mapIso (Q.objObjPreimageIso M)
  exact P.prop_of_iso e
    (P.ext_of_isTriangulatedClosed₁ _ (homotopyLimitTriangle_distinguished K) hp hp)
