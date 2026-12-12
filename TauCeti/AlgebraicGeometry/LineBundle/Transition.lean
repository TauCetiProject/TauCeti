/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Cocycle
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import TauCeti.AlgebraicGeometry.Modules.Sections
import TauCeti.AlgebraicGeometry.Modules.Pushforward.Basic
import TauCeti.AlgebraicGeometry.Modules.Restriction.Basic
import TauCeti.AlgebraicGeometry.Modules.SectionLimits
import TauCeti.AlgebraicGeometry.Scheme.Opens

/-!
# Invertible sheaves from transition functions

The transition module realizes a line bundle by compatible tuples of functions on an open
cover. Its component projections compute the chart coordinates of each global section.
The component on chart `i` is the component on chart `j` multiplied by the restriction
of `a i j`. This formula identifies the nonvanishing locus of the global coordinate
section indexed by `j` with the corresponding chart when the coefficients cut out the overlaps.

## References

* The Stacks Project, Tag 00AL, for the construction by compatible tuples and Tag 0B8M for
  invertibility of locally free modules of rank one.
-/

public section

open CategoryTheory Limits Opposite TopCat.Presheaf AlgebraicGeometry AlgebraicGeometry.Scheme
open scoped AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

universe u

variable {X : Scheme.{u}}

private theorem presheaf_map_apply_eq_restrictOpen {V W : X.Opens} (h : W ≤ V) (s : Γ(X, V)) :
    X.presheaf.map (homOfLE h).op s = restrictOpen (F := X.presheaf) s W h := rfl

private theorem restrictOpen_mul {V W : X.Opens} (h : W ≤ V) (s t : Γ(X, V)) :
    restrictOpen (F := X.presheaf) (s * t) W h =
      restrictOpen (F := X.presheaf) s W h * restrictOpen (F := X.presheaf) t W h :=
  map_mul (X.presheaf.map (homOfLE h).op).hom s t

/-- Coordinate coefficients on a family of opens obey the overlap multiplication law. -/
@[expose]
def IsCoordinateCocycle {I : Type*} (U : I → X.Opens) (a : ∀ i : I, I → Γ(X, U i)) :
    Prop :=
  ∀ i j k,
    X.presheaf.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op (a i j) *
      X.presheaf.map (homOfLE (inf_le_right : U i ⊓ U j ≤ U j)).op (a j k) =
    X.presheaf.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op (a i k)

/-- The coordinate cocycle law expressed using restriction to an open. -/
private theorem IsCoordinateCocycle.restrictOpen {I : Type*} {U : I → X.Opens}
    {a : ∀ i : I, I → Γ(X, U i)} (h : IsCoordinateCocycle U a) (i j k : I) :
    TopCat.Presheaf.restrictOpen (F := X.presheaf) (a i j) (U i ⊓ U j) inf_le_left *
      TopCat.Presheaf.restrictOpen (F := X.presheaf) (a j k) (U i ⊓ U j) inf_le_right =
    TopCat.Presheaf.restrictOpen (F := X.presheaf) (a i k) (U i ⊓ U j) inf_le_left := by
  simpa only [TopCat.Presheaf.restrict] using h i j k

/-- The coordinate cocycle identity restricts to every open inside the first overlap. -/
theorem IsCoordinateCocycle.restrict {I : Type*} {U : I → X.Opens}
    {a : ∀ i : I, I → Γ(X, U i)} (h : IsCoordinateCocycle U a) (i j k : I)
    {W : X.Opens} (hW : W ≤ U i ⊓ U j) :
    TopCat.Presheaf.restrictOpen (F := X.presheaf) (a i j) W (hW.trans inf_le_left) *
      TopCat.Presheaf.restrictOpen (F := X.presheaf) (a j k) W (hW.trans inf_le_right) =
    TopCat.Presheaf.restrictOpen (F := X.presheaf) (a i k) W (hW.trans inf_le_left) := by
  simpa only [restrictOpen_mul, restrict_restrict] using
      congrArg (fun s ↦ TopCat.Presheaf.restrictOpen (F := X.presheaf) s W hW)
        (h.restrictOpen i j k)

/-- The coordinate transition coefficient on the overlap of two charts. -/
abbrev coordinateTransition {I : Type*} (U : I → X.Opens)
    (a : ∀ i : I, I → Γ(X, U i)) (i j : I) : Γ(X, U i ⊓ U j) :=
  restrictOpen (F := X.presheaf) (a i j) _ inf_le_left

/-- Coordinate coefficients with the identity and multiplication laws determine a unit
cocycle on the open cover. The transition from chart `i` to chart `j` is the restriction
of the coefficient `a j i`. -/
noncomputable def IsCoordinateCocycle.toUnitCocycle {I : Type u} {U : I → X.Opens}
    {a : ∀ i : I, I → Γ(X, U i)} (hmul : IsCoordinateCocycle U a) (hself : ∀ i, a i i = 1) :
    UnitCocycle fun i ↦ (U i).ι := by
  refine UnitCocycle.ofOpens (U := U)
    (fun i j ↦ (U i ⊓ U j).topIso.inv
      (TopCat.Presheaf.restrictOpen (F := X.presheaf) (a j i) _ inf_le_right)) ?_ ?_
  · intro i
    simp only [TopCat.Presheaf.restrict, hself, map_one]
  · intro i j k
    simp only [homOfLE_appTop_topIso_inv, ← map_mul]
    apply congrArg (U i ⊓ U j ⊓ U k).topIso.inv
    have h := IsCoordinateCocycle.restrict hmul k j i
      (le_inf inf_le_right (inf_le_left.trans inf_le_right) : U i ⊓ U j ⊓ U k ≤ U k ⊓ U j)
    rw [mul_comm]
    simpa only [presheaf_map_apply_eq_restrictOpen, restrict_restrict] using h

/-- The overlap value of the native unit cocycle is the restricted coordinate coefficient. -/
theorem IsCoordinateCocycle.toUnitCocycle_valInf {I : Type u} {U : I → X.Opens}
    {a : ∀ i : I, I → Γ(X, U i)} (hmul : IsCoordinateCocycle U a) (hself : ∀ i, a i i = 1)
    (i j : I) :
    (hmul.toUnitCocycle hself).valInf i j =
      (U i ⊓ U j).topIso.inv
        (TopCat.Presheaf.restrictOpen (F := X.presheaf) (a j i) _ inf_le_right) := by
  unfold IsCoordinateCocycle.toUnitCocycle
  exact UnitCocycle.valInf_ofOpens _ _ _ i j

private noncomputable abbrev chartUnit (V : X.Opens) : V.toScheme.Modules :=
  SheafOfModules.unit V.toScheme.ringCatSheaf

/-- The direct image of the unit module on an open subscheme. -/
noncomputable abbrev openUnitPushforward (U : X.Opens) : X.Modules :=
  (Modules.pushforward U.ι).obj (SheafOfModules.unit U.toScheme.ringCatSheaf)

/-- Restriction between the direct images of the unit modules, followed by multiplication
by the given section. -/
noncomputable def openUnitPushforwardMap {U V : X.Opens} (h : V ≤ U)
    (s : Γ(X, V)) : openUnitPushforward U ⟶ openUnitPushforward V :=
  let a := X.homOfLE h
  let M := (Modules.pushforward a).obj (chartUnit V)
  (Modules.pushforward U.ι).map (M.unitHomEquivTop.symm (V.topIso.inv s)) ≫
    (Modules.pushforwardComp a U.ι).hom.app _ ≫
    (Modules.pushforwardCongr (X.homOfLE_ι h)).hom.app _

/-- The open where sections of the direct image of the unit on `U` over `W` are functions. -/
abbrev openUnitPushforwardDomain (U W : X.Opens) : X.Opens :=
  U.ι ''ᵁ (U.ι ⁻¹ᵁ W)

/-- Sections of the chart pushforward identify with functions on its section domain. -/
noncomputable def openUnitPushforwardSections (U W : X.Opens) :
    Γ(openUnitPushforward U, W) ≃ Γ(X, openUnitPushforwardDomain U W) :=
  Equiv.refl _

/-- The domain of a direct-image section is the intersection of the two opens. -/
theorem openUnitPushforwardDomain_eq (U W : X.Opens) : openUnitPushforwardDomain U W = U ⊓ W := by
  rw [openUnitPushforwardDomain, Hom.image_preimage_eq_opensRange_inf, Opens.opensRange_ι]

/-- The section domain shrinks under restriction of the chart. -/
theorem openUnitPushforwardDomain_mono {U V : X.Opens} (h : V ≤ U) (W : X.Opens) :
    openUnitPushforwardDomain V W ≤ openUnitPushforwardDomain U W := by
  rw [openUnitPushforwardDomain_eq, openUnitPushforwardDomain_eq]
  exact inf_le_inf_right W h

/-- The section domain is contained in the chart. -/
theorem openUnitPushforwardDomain_le (V W : X.Opens) : openUnitPushforwardDomain V W ≤ V :=
  (openUnitPushforwardDomain_eq V W).trans_le inf_le_left

/-- The section domain is contained in the test open. -/
theorem openUnitPushforwardDomain_le_right (V W : X.Opens) : openUnitPushforwardDomain V W ≤ W :=
  (openUnitPushforwardDomain_eq V W).trans_le inf_le_right

/-- On an open, the chart pushforward map restricts the section and multiplies by the
restriction of the coefficient on the section domain. -/
theorem openUnitPushforwardMap_app {U V : X.Opens} (h : V ≤ U)
    (s : Γ(X, V)) (W : X.Opens) (t : Γ(openUnitPushforward U, W)) :
    openUnitPushforwardSections V W ((openUnitPushforwardMap h s).app W t) =
      TopCat.Presheaf.restrictOpen (F := X.presheaf) (openUnitPushforwardSections U W t)
        (openUnitPushforwardDomain V W) (openUnitPushforwardDomain_mono h W) *
      TopCat.Presheaf.restrictOpen (F := X.presheaf) s
        (openUnitPushforwardDomain V W) (openUnitPushforwardDomain_le V W) := by
  simp only [openUnitPushforwardSections]
  let a := X.homOfLE h
  let M := (Modules.pushforward a).obj (chartUnit V)
  let WU := U.ι ⁻¹ᵁ W
  have e : V.ι ⁻¹ᵁ W = a ⁻¹ᵁ WU :=
    congrArg (fun f : V.toScheme ⟶ X ↦ f ⁻¹ᵁ W) (X.homOfLE_ι h).symm
  have hmul :
      Modules.Hom.app (M.unitHomEquivTop.symm (V.topIso.inv s)) WU t =
        a.app WU t * V.toScheme.presheaf.map (homOfLE le_top).op (V.topIso.inv s) := by
    exact (Modules.unitHomEquivTop_symm_val_app M (V.topIso.inv s) WU t).trans
      (TauCeti.AlgebraicGeometry.pushforward_obj_smul a (chartUnit V) t _)
  have happ :
      (openUnitPushforwardMap h s).app W t =
        V.toScheme.presheaf.map (eqToHom e).op
          (Modules.Hom.app (M.unitHomEquivTop.symm (V.topIso.inv s)) WU t) :=
    TauCeti.AlgebraicGeometry.pushforward_composite_app a U.ι V.ι (X.homOfLE_ι h)
      (chartUnit V) (chartUnit U) (M.unitHomEquivTop.symm (V.topIso.inv s)) W t
  have hleft :
      a.app WU ≫ V.toScheme.presheaf.map (eqToHom e).op =
        X.presheaf.map (homOfLE (openUnitPushforwardDomain_mono h W)).op :=
    X.homOfLE_app_comp_toScheme_presheaf_map h WU (eqToHom e)
  have hright :
      V.topIso.inv ≫ V.toScheme.presheaf.map (homOfLE le_top).op ≫
          V.toScheme.presheaf.map (eqToHom e).op =
        X.presheaf.map (homOfLE (openUnitPushforwardDomain_le V W)).op := by
    exact (congrArg (V.topIso.inv ≫ ·)
      (V.toScheme.presheaf.map_comp (homOfLE le_top).op (eqToHom e).op).symm).trans
      (V.topIso_inv_comp_toScheme_presheaf_map (eqToHom e ≫ homOfLE le_top))
  refine happ.trans ((congrArg (fun x : Γ(V.toScheme, a ⁻¹ᵁ WU) ↦
    V.toScheme.presheaf.map (eqToHom e).op x) hmul).trans ?_)
  refine (map_mul (V.toScheme.presheaf.map (eqToHom e).op).hom _ _).trans ?_
  exact congrArg₂ (fun x y : Γ(X, openUnitPushforwardDomain V W) ↦ x * y)
    (ConcreteCategory.congr_hom hleft t) (ConcreteCategory.congr_hom hright s)

variable {I : Type u} (U : I → X.Opens)
  (r : ∀ i j, Γ(X, U i ⊓ U j))

private noncomputable def productToOverlapsLeft :
    piObj (C := X.Modules) (fun i ↦ openUnitPushforward (U i)) ⟶
      piObj (C := X.Modules) (fun ij : I × I ↦ openUnitPushforward (U ij.1 ⊓ U ij.2)) :=
  Pi.lift (C := X.Modules) fun indices ↦
    Pi.π (C := X.Modules) (fun i ↦ openUnitPushforward (U i)) indices.fst ≫
      openUnitPushforwardMap inf_le_left 1

private noncomputable def productToOverlapsRight :
    piObj (C := X.Modules) (fun i ↦ openUnitPushforward (U i)) ⟶
      piObj (C := X.Modules) (fun ij : I × I ↦ openUnitPushforward (U ij.1 ⊓ U ij.2)) :=
  Pi.lift (C := X.Modules) fun indices ↦
    Pi.π (C := X.Modules) (fun i ↦ openUnitPushforward (U i)) indices.snd ≫
      openUnitPushforwardMap inf_le_right (r indices.fst indices.snd)

@[reassoc]
private theorem productToOverlapsLeft_π (i j : I) :
    productToOverlapsLeft U ≫ Pi.π (C := X.Modules) _ (i, j) =
      Pi.π (C := X.Modules) (fun k ↦ openUnitPushforward (U k)) i ≫
        openUnitPushforwardMap inf_le_left 1 :=
  Pi.lift_comp_π (C := X.Modules) _ _

@[reassoc]
private theorem productToOverlapsRight_π (i j : I) :
    productToOverlapsRight U r ≫ Pi.π (C := X.Modules) _ (i, j) =
      Pi.π (C := X.Modules) (fun k ↦ openUnitPushforward (U k)) j ≫
        openUnitPushforwardMap inf_le_right (r i j) :=
  Pi.lift_comp_π (C := X.Modules) _ _

/-- The module of tuples of local sections agreeing on the overlaps after
multiplication by the given transition functions. -/
noncomputable def transitionModule : X.Modules :=
  equalizer (C := X.Modules) (productToOverlapsLeft U) (productToOverlapsRight U r)

private noncomputable def transitionModuleι :
    transitionModule U r ⟶ piObj (C := X.Modules) (fun i ↦ openUnitPushforward (U i)) :=
  equalizer.ι (C := X.Modules) _ _

/-- Project a compatible tuple of local sections to its component on the chosen open. -/
noncomputable def transitionModuleπ (i : I) :
    transitionModule U r ⟶ openUnitPushforward (U i) :=
  CategoryStruct.comp (obj := X.Modules) (transitionModuleι U r)
    (Pi.π (C := X.Modules) (fun i ↦ openUnitPushforward (U i)) i)

/-- Components of a transition-module section agree on the overlap after multiplication
by the transition function. -/
theorem transitionModuleπ_comp_overlap (i j : I) :
    transitionModuleπ U r i ≫ openUnitPushforwardMap inf_le_left 1 =
      transitionModuleπ U r j ≫ openUnitPushforwardMap inf_le_right (r i j) := by
  let p := Pi.π (C := X.Modules) (fun k : I × I ↦ openUnitPushforward (U k.1 ⊓ U k.2)) (i, j)
  have h : transitionModuleι U r ≫ productToOverlapsLeft U ≫ p =
      transitionModuleι U r ≫ productToOverlapsRight U r ≫ p :=
    equalizer.condition_assoc (C := X.Modules) _ _ _
  simpa only [p, productToOverlapsLeft_π, productToOverlapsRight_π,
    transitionModuleπ, Category.assoc] using h

/-- Compatible components over an open assemble to a section of the transition module. -/
theorem exists_transitionModuleπ_app {W : X.Opens}
    (t : ∀ i, Γ(openUnitPushforward (U i), W))
    (ht : ∀ i j, (openUnitPushforwardMap inf_le_left 1).app W (t i) =
      (openUnitPushforwardMap inf_le_right (r i j)).app W (t j)) :
    ∃ s : Γ(transitionModule U r, W), ∀ i, (transitionModuleπ U r i).app W s = t i := by
  obtain ⟨y, hy⟩ := Modules.exists_productSections t
  have hOverlaps : (productToOverlapsLeft U).app W y = (productToOverlapsRight U r).app W y := by
    apply Modules.productSections_ext
    rintro ⟨i, j⟩
    have hLeft := congrArg (fun m ↦ Modules.Hom.app m W y) (productToOverlapsLeft_π U i j)
    have hRight := congrArg (fun m ↦ Modules.Hom.app m W y) (productToOverlapsRight_π U r i j)
    simp only [Modules.Hom.comp_app, ConcreteCategory.comp_apply, hy] at hLeft hRight
    exact hLeft.trans ((ht i j).trans hRight.symm)
  obtain ⟨s, hι⟩ : ∃ s : Γ(transitionModule U r, W), (transitionModuleι U r).app W s = y := by
    unfold transitionModuleι
    exact Modules.exists_equalizerSections _ _ y hOverlaps
  refine ⟨s, fun i ↦ ?_⟩
  rw [transitionModuleπ, Modules.Hom.comp_app, ConcreteCategory.comp_apply, hι]
  exact hy i

/-- Sections of the transition module are determined by their local components. -/
theorem transitionModule_ext {W : X.Opens} {s t : Γ(transitionModule U r, W)}
    (h : ∀ i, (transitionModuleπ U r i).app W s = (transitionModuleπ U r i).app W t) :
    s = t := by
  have hι : (transitionModuleι U r).app W s = (transitionModuleι U r).app W t :=
    Modules.productSections_ext h
  exact Modules.equalizerι_app_injective _ _ _ hι

open TopCat.Presheaf in
private theorem restrict_injective_of_eq {A B : X.Opens} (h : B = A) :
    Function.Injective (fun s : Γ(X, A) ↦ restrictOpen (F := X.presheaf) s B h.le) := by
  subst B
  intro s t he
  simpa only [restrict_self] using he

variable (a : ∀ i : I, I → Γ(X, U i))

open TopCat.Presheaf in
private noncomputable def chartTuple {W : X.Opens} (i : I) (v : Γ(X, W))
    (j : I) : Γ(openUnitPushforward (U j), W) :=
  (openUnitPushforwardSections (U j) W).symm
    (restrictOpen (F := X.presheaf) (a j i) _ (openUnitPushforwardDomain_le (U j) W) *
      restrictOpen (F := X.presheaf) v _ (openUnitPushforwardDomain_le_right (U j) W))

open TopCat.Presheaf in
private theorem chartTuple_compatible (hmul : IsCoordinateCocycle U a)
    {W T : X.Opens} {i j k : I} (v : Γ(X, W))
    (hj : T ≤ openUnitPushforwardDomain (U j) W) (hk : T ≤ openUnitPushforwardDomain (U k) W) :
    restrictOpen (F := X.presheaf) (a j k) T (hj.trans (openUnitPushforwardDomain_le _ _)) *
      restrictOpen (F := X.presheaf) (openUnitPushforwardSections (U k) W (chartTuple U a i v k))
        T hk =
    restrictOpen (F := X.presheaf) (openUnitPushforwardSections (U j) W (chartTuple U a i v j))
      T hj := by
  have hT : T ≤ U j ⊓ U k := le_inf (hj.trans (openUnitPushforwardDomain_le _ _))
    (hk.trans (openUnitPushforwardDomain_le _ _))
  simp only [chartTuple, Equiv.apply_symm_apply, restrictOpen_mul, restrict_restrict]
  rw [← mul_assoc, IsCoordinateCocycle.restrict hmul j k i hT]

open TopCat.Presheaf in
private theorem chartTuple_overlap (hmul : IsCoordinateCocycle U a)
    {W : X.Opens} (i : I) (v : Γ(X, W)) (j k : I) :
    (openUnitPushforwardMap (U := U j) (V := U j ⊓ U k) inf_le_left 1).app W
        (chartTuple U a i v j) =
      (openUnitPushforwardMap inf_le_right (coordinateTransition U a j k)).app W
        (chartTuple U a i v k) := by
  apply (openUnitPushforwardSections (U j ⊓ U k) W).injective
  have hj := openUnitPushforwardMap_app (inf_le_left : U j ⊓ U k ≤ U j) 1 W
    (chartTuple U a i v j)
  have hk := openUnitPushforwardMap_app (inf_le_right : U j ⊓ U k ≤ U k)
    (coordinateTransition U a j k) W (chartTuple U a i v k)
  refine hj.trans (Eq.trans ?_ hk.symm)
  have hone : restrictOpen (F := X.presheaf) (1 : Γ(X, U j ⊓ U k))
      (openUnitPushforwardDomain (U j ⊓ U k) W) (openUnitPushforwardDomain_le _ _) = 1 :=
    map_one (X.presheaf.map (homOfLE (openUnitPushforwardDomain_le (U j ⊓ U k) W)).op).hom
  simp only [coordinateTransition, hone, mul_one, restrict_restrict]
  exact ((mul_comm _ _).trans (chartTuple_compatible U a hmul (i := i) (j := j) (k := k) v
    (openUnitPushforwardDomain_mono inf_le_left W)
    (openUnitPushforwardDomain_mono inf_le_right W))).symm

open TopCat.Presheaf in
private theorem chartTuple_self (hself : ∀ i, a i i = 1)
    {W : X.Opens} (i : I) (v : Γ(X, W)) :
    openUnitPushforwardSections (U i) W (chartTuple U a i v i) =
      restrictOpen (F := X.presheaf) v _ (openUnitPushforwardDomain_le_right (U i) W) := by
  simp only [chartTuple, Equiv.apply_symm_apply, hself, TopCat.Presheaf.restrict, map_one, one_mul]

private theorem transitionModuleπ_app_injective (i : I) {W : X.Opens} (hW : W ≤ U i) :
    Function.Injective ((transitionModuleπ U r i).app W) := by
  intro s t h
  apply transitionModule_ext U r
  intro j
  have hEq : openUnitPushforwardDomain (U j ⊓ U i) W = openUnitPushforwardDomain (U j) W := by
    rw [openUnitPushforwardDomain_eq, openUnitPushforwardDomain_eq, inf_assoc, inf_eq_right.mpr hW]
  apply (openUnitPushforwardSections (U j) W).injective
  apply restrict_injective_of_eq hEq
  have hCompat (x : Γ(transitionModule U r, W)) :=
    ConcreteCategory.congr_hom
      (congrArg (fun m ↦ Modules.Hom.app m W) (transitionModuleπ_comp_overlap U r j i)) x
  have hs := hCompat s
  have ht := hCompat t
  simp only [Modules.Hom.comp_app, ConcreteCategory.comp_apply, h] at hs ht
  have hsections := congrArg (openUnitPushforwardSections (U j ⊓ U i) W) (hs.trans ht.symm)
  have hRestrict (x : Γ(transitionModule U r, W)) :=
    openUnitPushforwardMap_app (inf_le_left : U j ⊓ U i ≤ U j) 1 W
      ((transitionModuleπ U r j).app W x)
  have hs' := hRestrict s
  have ht' := hRestrict t
  simp only [TopCat.Presheaf.restrict, map_one, mul_one] at hs' ht'
  exact hs'.symm.trans (hsections.trans ht')

open TopCat.Presheaf in
private theorem transitionModuleπ_app_surjective
    (hself : ∀ i, a i i = 1)
    (hmul : IsCoordinateCocycle U a)
    (i : I) {W : X.Opens} (hW : W ≤ U i) :
    Function.Surjective ((transitionModuleπ U
      (fun j k ↦ restrictOpen (F := X.presheaf) (a j k) (U j ⊓ U k) inf_le_left) i).app W) := by
  intro t
  have hEq : openUnitPushforwardDomain (U i) W = W :=
    (openUnitPushforwardDomain_eq _ _).trans (inf_eq_right.mpr hW)
  let t' := openUnitPushforwardSections (U i) W t
  let v := restrictOpen (F := X.presheaf) t' W hEq.ge
  let q (j : I) : Γ(openUnitPushforward (U j), W) := chartTuple U a i v j
  obtain ⟨s, hs⟩ := exists_transitionModuleπ_app U
    (coordinateTransition U a) q (chartTuple_overlap U a hmul i v)
  have hFinal : openUnitPushforwardSections (U i) W (chartTuple U a i v i) = t' := by
    rw [chartTuple_self U a hself]
    dsimp only [v]
    rw [restrict_restrict, restrict_self]
  exact ⟨s, (hs i).trans ((openUnitPushforwardSections (U i) W).injective hFinal)⟩

private noncomputable def transitionModuleRestrictHom (i : I) :
    (transitionModule U r).restrict (U i).ι ⟶ chartUnit (U i) :=
  ((Modules.restrictAdjunction (U i).ι).homEquiv _ _).symm (transitionModuleπ U r i)

private theorem transitionModuleRestrictHom_app (i : I) (W : (U i).toScheme.Opens)
    (t : Γ((transitionModule U r).restrict (U i).ι, W)) :
    (transitionModuleRestrictHom U r i).app W t =
      (chartUnit (U i)).presheaf.map
        (eqToHom ((U i).ι.preimage_image_eq W).symm).op
        ((transitionModuleπ U r i).app ((U i).ι ''ᵁ W)
          (((transitionModule U r).restrictAppIso (U i).ι W).hom t)) := by
  rw [transitionModuleRestrictHom, Adjunction.homEquiv_counit, Modules.Hom.comp_app,
    Modules.restrictAdjunction_counit_app_app]
  have h := Modules.restrictFunctor_map_app_restrictAppIso_hom (U i).ι
    (transitionModuleπ U r i) W
  exact congrArg (fun z : Γ(openUnitPushforward (U i), (U i).ι ''ᵁ W) ↦
    (chartUnit (U i)).presheaf.map (eqToHom ((U i).ι.preimage_image_eq W).symm).op z)
      (ConcreteCategory.congr_hom h t)

open TopCat.Presheaf in
private theorem isIso_transitionModuleRestrictHom
    (hself : ∀ i, a i i = 1)
    (hmul : IsCoordinateCocycle U a) (i : I) :
    IsIso (transitionModuleRestrictHom U
      (fun j k ↦ restrictOpen (F := X.presheaf) (a j k) (U j ⊓ U k) inf_le_left) i) := by
  refine Modules.Hom.isIso_iff_isIso_app.mpr fun W ↦ ?_
  -- State the pointwise component formula as a function equality for the bijectivity goal.
  rw [ConcreteCategory.isIso_iff_bijective,
    show ⇑((transitionModuleRestrictHom U
      (fun j k ↦ restrictOpen (F := X.presheaf) (a j k) (U j ⊓ U k) inf_le_left) i).app W) = _ from
        funext (transitionModuleRestrictHom_app U _ i W)]
  have hW := (U i).ι_image_le W
  apply (ConcreteCategory.bijective_of_isIso _).comp
  exact (Function.Bijective.comp
    ⟨transitionModuleπ_app_injective U _ i hW,
      transitionModuleπ_app_surjective U a hself hmul i hW⟩
    (ConcreteCategory.bijective_of_isIso _))

section NativeComparison

open Pseudofunctor Pseudofunctor.LocallyDiscreteOpToCat Scheme.Modules Descent
open scoped MonoidalCategory

/-- The unit morphism into a pushforward corresponds to the section one. -/
private lemma unitHomEquivTop_unitToPushforward {Y Z : Scheme.{u}} (g : Y ⟶ Z) :
    ((pushforward g).obj (𝟙_ Y.Modules)).unitHomEquivTop
      (SheafOfModules.unitToPushforwardObjUnit g.toRingCatSheafHom) = (1 : Γ(Y, ⊤)) := by
  exact (unitHomEquivTop_apply _ _).trans
    ((SheafOfModules.unitToPushforwardObjUnit_val_app_apply g.toRingCatSheafHom _).trans
      (map_one (g.app ⊤).hom))

/-- A pushed-forward scalar map sends the unit section to its multiplying function. -/
private lemma unitHomEquivTop_pushforward_smul {Y Z : Scheme.{u}} (g : Y ⟶ Z) (s : Γ(Y, ⊤)) :
    let M := (pushforward g).obj (𝟙_ Y.Modules)
    M.unitHomEquivTop (M.unitHomEquivTop.symm (1 : Γ(Y, ⊤)) ≫
      (pushforward g).map (globalSectionsSmul (𝟙_ Y.Modules) s)) = s := by
  let M := (pushforward g).obj (𝟙_ Y.Modules)
  let ψ := globalSectionsSmul (𝟙_ Y.Modules) s
  refine (unitHomEquivTop_comp M _ _).trans ?_
  refine (congrArg (((pushforward g).map ψ).app ⊤)
    (M.unitHomEquivTop.apply_symm_apply (1 : Γ(Y, ⊤)))).trans ?_
  refine (ConcreteCategory.congr_hom (pushforward_map_app g ψ ⊤) (1 : Γ(Y, ⊤))).trans ?_
  exact (globalSectionsSmul_app_top_apply (𝟙_ Y.Modules) s (1 : Γ(Y, ⊤))).trans (mul_one s)

private lemma openUnitPushforwardMap_factor {U V : X.Opens} (h : V ≤ U) (s : Γ(X, V)) :
    openUnitPushforwardMap h s =
      openUnitPushforwardMap h 1 ≫
        (pushforward V.ι).map (globalSectionsSmul (𝟙_ V.toScheme.Modules) (V.topIso.inv s)) := by
  let g := X.homOfLE h
  let M : U.toScheme.Modules := (pushforward g).obj (𝟙_ V.toScheme.Modules)
  let ψ : 𝟙_ V.toScheme.Modules ⟶ 𝟙_ V.toScheme.Modules :=
    globalSectionsSmul _ (V.topIso.inv s)
  have hp : M.unitHomEquivTop.symm (V.topIso.inv s) =
      M.unitHomEquivTop.symm (V.topIso.inv 1) ≫ (pushforward g).map ψ := by
    apply M.unitHomEquivTop.injective
    refine (M.unitHomEquivTop.apply_symm_apply _).trans ?_
    refine (unitHomEquivTop_pushforward_smul g (V.topIso.inv s)).symm.trans ?_
    exact congrArg (fun t : Γ(M, ⊤) ↦
      M.unitHomEquivTop (M.unitHomEquivTop.symm t ≫ (pushforward g).map ψ))
      (map_one V.topIso.inv.hom).symm
  let P := pushforwardComp g U.ι
  let Q := pushforwardCongr (X.homOfLE_ι h)
  have hP : (pushforward U.ι).map ((pushforward g).map ψ) ≫
      P.hom.app (𝟙_ V.toScheme.Modules) =
    P.hom.app (𝟙_ V.toScheme.Modules) ≫ (pushforward (g ≫ U.ι)).map ψ :=
    P.hom.naturality ψ
  have hQ : (pushforward (g ≫ U.ι)).map ψ ≫ Q.hom.app (𝟙_ V.toScheme.Modules) =
    Q.hom.app (𝟙_ V.toScheme.Modules) ≫ (pushforward V.ι).map ψ :=
    Q.hom.naturality ψ
  have hcomp :
      (pushforward U.ι).map ((pushforward g).map ψ) ≫ P.hom.app (𝟙_ V.toScheme.Modules) ≫
          Q.hom.app (𝟙_ V.toScheme.Modules) =
        P.hom.app (𝟙_ V.toScheme.Modules) ≫ Q.hom.app (𝟙_ V.toScheme.Modules) ≫
          (pushforward V.ι).map ψ := by
    rw [← Category.assoc, hP, Category.assoc, hQ]
  let p := M.unitHomEquivTop.symm (V.topIso.inv 1)
  have hmap := (congrArg ((pushforward U.ι).map) hp).trans
    ((pushforward U.ι).map_comp p ((pushforward g).map ψ))
  calc
    _ = ((pushforward U.ι).map p ≫ (pushforward U.ι).map ((pushforward g).map ψ)) ≫
        P.hom.app (𝟙_ V.toScheme.Modules) ≫ Q.hom.app (𝟙_ V.toScheme.Modules) :=
      congrArg (fun f ↦ f ≫ P.hom.app (𝟙_ V.toScheme.Modules) ≫
        Q.hom.app (𝟙_ V.toScheme.Modules)) hmap
    _ = _ := by
      simp only [Category.assoc]
      exact congrArg ((pushforward U.ι).map p ≫ ·) hcomp

/-- With coefficient one, the chart pushforward map is induced by the unit morphism. -/
lemma openUnitPushforwardMap_one {U V : X.Opens} (h : V ≤ U) :
    openUnitPushforwardMap h 1 =
      (pushforward U.ι).map
        (SheafOfModules.unitToPushforwardObjUnit (X.homOfLE h).toRingCatSheafHom) ≫
        (pushforwardComp (X.homOfLE h) U.ι).hom.app (𝟙_ V.toScheme.Modules) ≫
        (pushforwardCongr (X.homOfLE_ι h)).hom.app (𝟙_ V.toScheme.Modules) := by
  let g := X.homOfLE h
  let M : U.toScheme.Modules := (pushforward g).obj (𝟙_ V.toScheme.Modules)
  have hunit : M.unitHomEquivTop.symm (V.topIso.inv 1) =
      SheafOfModules.unitToPushforwardObjUnit g.toRingCatSheafHom := by
    apply M.unitHomEquivTop.injective
    exact (M.unitHomEquivTop.apply_symm_apply _).trans
      ((map_one V.topIso.inv.hom).trans (unitHomEquivTop_unitToPushforward g).symm)
  exact congrArg (fun m ↦ (pushforward U.ι).map m ≫
    (pushforwardComp g U.ι).hom.app (𝟙_ V.toScheme.Modules) ≫
    (pushforwardCongr (X.homOfLE_ι h)).hom.app (𝟙_ V.toScheme.Modules)) hunit

private lemma chart_pushforward_one {U V : X.Opens} (h : V ≤ U) :
    openUnitPushforwardMap h 1 =
      (pushforward U.ι).map
        ((pullbackPushforwardAdjunction (X.homOfLE h)).homEquiv
          (𝟙_ U.toScheme.Modules) (chartUnit V)
          (pullbackObjUnitIso (X.homOfLE h)).hom) ≫
        (pushforwardComp (X.homOfLE h) U.ι).hom.app (chartUnit V) ≫
        (pushforwardCongr (X.homOfLE_ι h)).hom.app (chartUnit V) := by
  exact (openUnitPushforwardMap_one h).trans (congrArg (fun m ↦ (pushforward U.ι).map m ≫
    (pushforwardComp (X.homOfLE h) U.ι).hom.app (chartUnit V) ≫
    (pushforwardCongr (X.homOfLE_ι h)).hom.app (chartUnit V))
    (pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitIso_hom (X.homOfLE h)).symm)

private lemma transpose_pullHom_onOpen {U V : X.Opens} (h : V ≤ U) (M : X.Modules)
    (φ : (Modules.pullback U.ι).obj M ⟶ (Modules.pullback U.ι).obj (𝟙_ X.Modules)) :
    (pullbackPushforwardAdjunction V.ι).homEquiv _ _
      (pullHom (F := modulesPseudofunctor) φ (X.homOfLE h) V.ι V.ι
        (X.homOfLE_ι h) (X.homOfLE_ι h) ≫ (pullbackObjUnitIso V.ι).hom) =
      (pullbackPushforwardAdjunction U.ι).homEquiv _ _
        (φ ≫ (pullbackObjUnitIso U.ι).hom) ≫ openUnitPushforwardMap h 1 := by
  let g := X.homOfLE h
  have hw := X.homOfLE_ι h
  have hφ := modulesPseudofunctor_pullHom (M₁ := M) (M₂ := (𝟙_ X.Modules)) φ g V.ι V.ι hw hw
  have hu := pullbackObjUnitIso_comp g U.ι
  have hc := pullbackObjUnitIso_congr hw
  have hunit :
      (pullbackComp g U.ι).hom.app (𝟙_ X.Modules) ≫
        (pullbackCongr hw).hom.app (𝟙_ X.Modules) ≫ (pullbackObjUnitIso V.ι).hom =
      (Modules.pullback g).map (pullbackObjUnitIso U.ι).hom ≫ (pullbackObjUnitIso g).hom := by
    rw [hc, ← hu, Iso.hom_inv_id_app_assoc]
  have haux :
      pullHom (F := modulesPseudofunctor) φ g V.ι V.ι hw hw ≫ (pullbackObjUnitIso V.ι).hom =
        (pullbackCongr hw).inv.app M ≫ (pullbackComp g U.ι).inv.app M ≫
          (Modules.pullback g).map (φ ≫ (pullbackObjUnitIso U.ι).hom) ≫
            (pullbackObjUnitIso g).hom := by
    let fromCongr := (pullbackCongr hw).inv.app M
    let fromComp := (pullbackComp g U.ι).inv.app M
    let pulled := (Modules.pullback g).map φ
    let toComp := (pullbackComp g U.ι).hom.app (𝟙_ X.Modules)
    let toCongr := (pullbackCongr hw).hom.app (𝟙_ X.Modules)
    let unitIso := (pullbackObjUnitIso V.ι).hom
    calc
      _ = (fromCongr ≫ fromComp ≫ pulled ≫ toComp ≫ toCongr) ≫ unitIso :=
        congrArg (· ≫ unitIso) hφ
      _ = fromCongr ≫ fromComp ≫ pulled ≫ toComp ≫ toCongr ≫ unitIso := by
        simp only [Category.assoc]
      _ = fromCongr ≫ fromComp ≫ pulled ≫
          (Modules.pullback g).map (pullbackObjUnitIso U.ι).hom ≫ (pullbackObjUnitIso g).hom :=
        congrArg (fun tail ↦ fromCongr ≫ fromComp ≫ pulled ≫ tail) hunit
      _ = _ := by simp only [Functor.map_comp, ← Category.assoc, fromCongr, fromComp, pulled]
  refine (congrArg ((pullbackPushforwardAdjunction V.ι).homEquiv M (chartUnit V)) haux).trans ?_
  rw [homEquiv_pullbackComp_congr g U.ι V.ι hw]
  simp only [Adjunction.comp_homEquiv, Equiv.trans_apply]
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]
  simp only [Category.assoc]
  exact congrArg (((pullbackPushforwardAdjunction U.ι).homEquiv M _
    (φ ≫ (pullbackObjUnitIso U.ι).hom)) ≫ ·) (chart_pushforward_one h).symm

private lemma transpose_pullHom_smul_onOpen {U V : X.Opens} (h : V ≤ U) (M : X.Modules)
    (φ : (Modules.pullback U.ι).obj M ⟶ (Modules.pullback U.ι).obj (𝟙_ X.Modules))
    (s : Γ(X, V)) :
    (pullbackPushforwardAdjunction V.ι).homEquiv _ _
      ((pullHom (F := modulesPseudofunctor) φ (X.homOfLE h) V.ι V.ι
        (X.homOfLE_ι h) (X.homOfLE_ι h) ≫
          globalSectionsSmul ((Modules.pullback V.ι).obj (𝟙_ X.Modules)) (V.topIso.inv s)) ≫
        (pullbackObjUnitIso V.ι).hom) =
      (pullbackPushforwardAdjunction U.ι).homEquiv _ _
        (φ ≫ (pullbackObjUnitIso U.ι).hom) ≫ openUnitPushforwardMap h s := by
  let q := V.ι
  let g := X.homOfLE h
  have hq := X.homOfLE_ι h
  let e := (pullbackObjUnitIso q).hom
  let a := (pullbackPushforwardAdjunction q).homEquiv M (𝟙_ V.toScheme.Modules)
  let m : (Modules.pullback q).obj M ⟶ (Modules.pullback q).obj (𝟙_ X.Modules) :=
    pullHom (F := modulesPseudofunctor) φ g q q hq hq
  let σ := globalSectionsSmul ((Modules.pullback q).obj (𝟙_ X.Modules)) (V.topIso.inv s)
  let σ' := globalSectionsSmul (𝟙_ V.toScheme.Modules) (V.topIso.inv s)
  let p := (pullbackPushforwardAdjunction U.ι).homEquiv M (𝟙_ U.toScheme.Modules)
    (φ ≫ (pullbackObjUnitIso U.ι).hom)
  have he : (m ≫ σ) ≫ e = (m ≫ e) ≫ σ' := by
    rw [Category.assoc, globalSectionsSmul_naturality, ← Category.assoc]
  have hn := (pullbackPushforwardAdjunction q).homEquiv_naturality_right (m ≫ e) σ'
  have ht : a (m ≫ e) = p ≫ openUnitPushforwardMap h 1 := transpose_pullHom_onOpen h M φ
  have hs : openUnitPushforwardMap h 1 ≫ (pushforward q).map σ' = openUnitPushforwardMap h s :=
    (openUnitPushforwardMap_factor h s).symm
  calc
    a ((m ≫ σ) ≫ e) = a ((m ≫ e) ≫ σ') := congrArg a he
    _ = a (m ≫ e) ≫ (pushforward q).map σ' := hn
    _ = (p ≫ openUnitPushforwardMap h 1) ≫ (pushforward q).map σ' :=
      congrArg (· ≫ (pushforward q).map σ') ht
    _ = p ≫ openUnitPushforwardMap h s :=
      (Category.assoc p _ _).trans (congrArg (p ≫ ·) hs)

private lemma openUnitPushforwardMap_overlap_of_pullHom {A B V : X.Opens}
    (hA : V ≤ A) (hB : V ≤ B) (M : X.Modules)
    (φ : (Modules.pullback A.ι).obj M ⟶ (Modules.pullback A.ι).obj (𝟙_ X.Modules))
    (ψ : (Modules.pullback B.ι).obj M ⟶ (Modules.pullback B.ι).obj (𝟙_ X.Modules))
    (s : Γ(X, V))
    (h : pullHom (F := modulesPseudofunctor) φ (X.homOfLE hA) V.ι V.ι
        (X.homOfLE_ι hA) (X.homOfLE_ι hA) =
      pullHom (F := modulesPseudofunctor) ψ (X.homOfLE hB) V.ι V.ι
        (X.homOfLE_ι hB) (X.homOfLE_ι hB) ≫
        globalSectionsSmul ((Modules.pullback V.ι).obj (𝟙_ X.Modules)) (V.topIso.inv s)) :
    (pullbackPushforwardAdjunction A.ι).homEquiv _ _ (φ ≫ (pullbackObjUnitIso A.ι).hom) ≫
        openUnitPushforwardMap hA 1 =
      (pullbackPushforwardAdjunction B.ι).homEquiv _ _ (ψ ≫ (pullbackObjUnitIso B.ι).hom) ≫
        openUnitPushforwardMap hB s := by
  let e := (pullbackObjUnitIso V.ι).hom
  let adj := (pullbackPushforwardAdjunction V.ι).homEquiv M (𝟙_ V.toScheme.Modules)
  have hm := congrArg (fun f ↦ adj (f ≫ e)) h
  exact (transpose_pullHom_onOpen hA M φ).symm.trans
    (hm.trans (transpose_pullHom_smul_onOpen hB M ψ s))

private noncomputable abbrev coverDescent := qcohPseudofunctor.toDescentData (fun i ↦ (U i).ι)

private noncomputable def nativeChartProjection {N : QuasicoherentSheaf X}
    {c : UnitCocycle (fun i ↦ (U i).ι)}
    (e : (coverDescent U).obj N ≅ c.twist ((coverDescent U).obj (𝟙_ (QuasicoherentSheaf X))))
    (i : I) : (N.obj : X.Modules) ⟶ openUnitPushforward (U i) :=
  (pullbackPushforwardAdjunction (U i).ι).homEquiv _ _
    ((e.hom.hom i).hom ≫ (pullbackObjUnitIso (U i).ι).hom)

private lemma pullHom_comp_eq_id {Y Z : Scheme.{u}} {f : Y ⟶ X} {M N : X.Modules}
    (φ : (Modules.pullback f).obj M ⟶ (Modules.pullback f).obj N)
    (ψ : (Modules.pullback f).obj N ⟶ (Modules.pullback f).obj M)
    (h : φ ≫ ψ = 𝟙 _) (g : Z ⟶ Y) (q : Z ⟶ X) (hq : g ≫ f = q) :
    pullHom (F := modulesPseudofunctor) φ g q q hq hq ≫
      pullHom (F := modulesPseudofunctor) ψ g q q hq hq = 𝟙 _ := by
  refine (pullHom_comp (F := modulesPseudofunctor) φ ψ g q q q hq hq hq).symm.trans ?_
  exact (congrArg (fun m ↦ pullHom (F := modulesPseudofunctor) m g q q hq hq) h).trans
    (pullHom_id_self (F := modulesPseudofunctor) (M := M) f g q hq)

private lemma nativeOverlapPullHom {N : QuasicoherentSheaf X}
    {c : UnitCocycle (fun i ↦ (U i).ι)}
    (e : (coverDescent U).obj N ≅ c.twist ((coverDescent U).obj (𝟙_ (QuasicoherentSheaf X))))
    {i j : I} {V : Scheme.{u}} (q : V ⟶ X) (gi : V ⟶ (U i).toScheme) (gj : V ⟶ (U j).toScheme)
    (hi : gi ≫ (U i).ι = q) (hj : gj ≫ (U j).ι = q) :
    pullHom (F := modulesPseudofunctor) (e.hom.hom i).hom gi q q hi hi =
      pullHom (F := modulesPseudofunctor) (e.hom.hom j).hom gj q q hj hj ≫
        globalSectionsSmul ((Modules.pullback q).obj (𝟙_ X.Modules))
          (c.val gj gi (hj.trans hi.symm)) := by
  let P := Modules.pullback q
  let Si (k : I) := Modules.pullback (U k).ι
  let φ (k : I) : (Si k).obj N.obj ⟶ (Si k).obj (𝟙_ X.Modules) := (e.hom.hom k).hom
  let ψ (k : I) : (Si k).obj (𝟙_ X.Modules) ⟶ (Si k).obj N.obj := (e.inv.hom k).hom
  let φi : P.obj N.obj ⟶ P.obj (𝟙_ X.Modules) :=
    pullHom (F := modulesPseudofunctor) (M₁ := N.obj) (M₂ := 𝟙_ X.Modules)
      (f₁ := (U i).ι) (f₂ := (U i).ι) (φ i) gi q q hi hi
  let φj : P.obj N.obj ⟶ P.obj (𝟙_ X.Modules) :=
    pullHom (F := modulesPseudofunctor) (M₁ := N.obj) (M₂ := 𝟙_ X.Modules)
      (f₁ := (U j).ι) (f₂ := (U j).ι) (φ j) gj q q hj hj
  let ψi : P.obj (𝟙_ X.Modules) ⟶ P.obj N.obj :=
    pullHom (F := modulesPseudofunctor) (M₁ := 𝟙_ X.Modules) (M₂ := N.obj)
      (f₁ := (U i).ι) (f₂ := (U i).ι) (ψ i) gi q q hi hi
  let ψj : P.obj (𝟙_ X.Modules) ⟶ P.obj N.obj :=
    pullHom (F := modulesPseudofunctor) (M₁ := 𝟙_ X.Modules) (M₂ := N.obj)
      (f₁ := (U j).ι) (f₂ := (U j).ι) (ψ j) gj q q hj hj
  let σ : P.obj (𝟙_ X.Modules) ⟶ P.obj (𝟙_ X.Modules) :=
    globalSectionsSmul _ (c.val gj gi (hj.trans hi.symm))
  have hψ : ψj = σ ≫ ψi := c.pullHom_hom_eq_globalSectionsSmul_comp _ _ e.inv q gj gi hj hi
  have hφj : φj ≫ ψj = 𝟙 (P.obj N.obj) := by
    have hcomp : φ j ≫ ψ j = 𝟙 ((Si j).obj N.obj) :=
      congrArg (fun m ↦ (m.hom j).hom) e.hom_inv_id
    exact pullHom_comp_eq_id (f := (U j).ι) (M := N.obj) (N := 𝟙_ X.Modules)
      (φ j) (ψ j) hcomp gj q hj
  have hψi : ψi ≫ φi = 𝟙 (P.obj (𝟙_ X.Modules)) := by
    have hcomp : ψ i ≫ φ i = 𝟙 ((Si i).obj (𝟙_ X.Modules)) :=
      congrArg (fun m ↦ (m.hom i).hom) e.inv_hom_id
    exact pullHom_comp_eq_id (f := (U i).ι) (M := 𝟙_ X.Modules) (N := N.obj)
      (ψ i) (φ i) hcomp gi q hi
  calc
    φi = (φj ≫ ψj) ≫ φi := by rw [hφj, Category.id_comp]
    _ = φj ≫ σ := by rw [hψ, Category.assoc, Category.assoc, hψi, Category.comp_id]

-- The transition multiplies the chart-j component by the coefficient on the overlap.
private lemma nativeChartProjection_overlap {N : QuasicoherentSheaf X}
    {c : UnitCocycle (fun i ↦ (U i).ι)}
    (e : (coverDescent U).obj N ≅ c.twist ((coverDescent U).obj (𝟙_ (QuasicoherentSheaf X))))
    (i j : I) (s : Γ(X, U i ⊓ U j))
    (hs : c.val (i₁ := j) (i₂ := i)
        (X.homOfLE (inf_le_right : U i ⊓ U j ≤ U j)) (X.homOfLE inf_le_left) (by simp) =
      (U i ⊓ U j).topIso.inv s) :
    nativeChartProjection U e i ≫ openUnitPushforwardMap inf_le_left 1 =
      nativeChartProjection U e j ≫ openUnitPushforwardMap inf_le_right s := by
  let V := U i ⊓ U j
  let gi : V.toScheme ⟶ (U i).toScheme := X.homOfLE inf_le_left
  let gj : V.toScheme ⟶ (U j).toScheme := X.homOfLE inf_le_right
  have hi : gi ≫ (U i).ι = V.ι := X.homOfLE_ι inf_le_left
  have hj : gj ≫ (U j).ι = V.ι := X.homOfLE_ι inf_le_right
  have ht := nativeOverlapPullHom U e V.ι gi gj hi hj
  rw [hs] at ht
  exact openUnitPushforwardMap_overlap_of_pullHom inf_le_left inf_le_right N.obj _ _ s ht


private theorem coordinateCocycle_val_overlap (hmul : IsCoordinateCocycle U a)
    (hself : ∀ i, a i i = 1) (i j : I) :
    (hmul.toUnitCocycle hself).val (i₁ := j) (i₂ := i)
        (X.homOfLE (inf_le_right : U i ⊓ U j ≤ U j)) (X.homOfLE inf_le_left) (by simp) =
      (U i ⊓ U j).topIso.inv (coordinateTransition U a i j) := by
  rw [UnitCocycle.val_eq_appTop_valInf, IsCoordinateCocycle.toUnitCocycle_valInf]
  have h : U i ⊓ U j ≤ U j ⊓ U i := le_of_eq (inf_comm _ _)
  have hlift :
      (isPullback_opens_inf (U j) (U i)).lift
          (X.homOfLE inf_le_right) (X.homOfLE inf_le_left) (by simp) = X.homOfLE h := by
    apply (isPullback_opens_inf (U j) (U i)).hom_ext
    · rw [IsPullback.lift_fst, Scheme.homOfLE_homOfLE]
    · rw [IsPullback.lift_snd, Scheme.homOfLE_homOfLE]
  rw [hlift, Scheme.homOfLE_appTop_topIso_inv]
  simp only [coordinateTransition, presheaf_map_apply_eq_restrictOpen, restrict_restrict]

variable {a} (hself : ∀ i, a i i = 1) (hmul : IsCoordinateCocycle U a)

private noncomputable def nativeChartProduct {N : QuasicoherentSheaf X}
    (e : (coverDescent U).obj N ≅
      (hmul.toUnitCocycle hself).twist ((coverDescent U).obj (𝟙_ (QuasicoherentSheaf X)))) :
    (N.obj : X.Modules) ⟶ piObj (C := X.Modules) (fun i ↦ openUnitPushforward (U i)) :=
  Pi.lift (C := X.Modules) (nativeChartProjection U e)

@[reassoc]
private theorem nativeChartProduct_π {N : QuasicoherentSheaf X}
    (e : (coverDescent U).obj N ≅
      (hmul.toUnitCocycle hself).twist ((coverDescent U).obj (𝟙_ (QuasicoherentSheaf X))))
    (i : I) :
    nativeChartProduct U hself hmul e ≫
      Pi.π (C := X.Modules) (fun k ↦ openUnitPushforward (U k)) i =
      nativeChartProjection U e i :=
  Pi.lift_comp_π (C := X.Modules) _ _

private theorem nativeChartProduct_condition {N : QuasicoherentSheaf X}
    (e : (coverDescent U).obj N ≅
      (hmul.toUnitCocycle hself).twist ((coverDescent U).obj (𝟙_ (QuasicoherentSheaf X)))) :
    CategoryStruct.comp (obj := X.Modules) (nativeChartProduct U hself hmul e)
        (productToOverlapsLeft U) =
      CategoryStruct.comp (obj := X.Modules) (nativeChartProduct U hself hmul e)
        (productToOverlapsRight U (coordinateTransition U a)) := by
  apply Pi.hom_ext (C := X.Modules)
  rintro ⟨i, j⟩
  let p := nativeChartProduct U hself hmul e
  let π := Pi.π (C := X.Modules)
    (fun ij : I × I ↦ openUnitPushforward (U ij.1 ⊓ U ij.2)) (i, j)
  refine (Category.assoc (obj := X.Modules) p (productToOverlapsLeft U) π).trans
    (Eq.trans ?_ (Category.assoc (obj := X.Modules) p
      (productToOverlapsRight U (coordinateTransition U a)) π).symm)
  simp only [π, productToOverlapsLeft_π, productToOverlapsRight_π]
  exact (nativeChartProduct_π_assoc U hself hmul e i _).trans
    (Eq.trans (nativeChartProjection_overlap U e i j _
      (coordinateCocycle_val_overlap U a hmul hself i j))
      (nativeChartProduct_π_assoc U hself hmul e j _).symm)

private noncomputable def transitionComparison {N : QuasicoherentSheaf X}
    (e : (coverDescent U).obj N ≅
      (hmul.toUnitCocycle hself).twist ((coverDescent U).obj (𝟙_ (QuasicoherentSheaf X)))) :
    (N.obj : X.Modules) ⟶ transitionModule U (coordinateTransition U a) :=
  equalizer.lift (C := X.Modules) (nativeChartProduct U hself hmul e)
    (nativeChartProduct_condition U hself hmul e)

@[reassoc]
private theorem transitionComparison_π {N : QuasicoherentSheaf X}
    (e : (coverDescent U).obj N ≅
      (hmul.toUnitCocycle hself).twist ((coverDescent U).obj (𝟙_ (QuasicoherentSheaf X))))
    (i : I) :
    CategoryStruct.comp (obj := X.Modules) (transitionComparison U hself hmul e)
        (transitionModuleπ U (coordinateTransition U a) i) =
      nativeChartProjection U e i := by
  unfold transitionModuleπ transitionComparison transitionModuleι
  exact (equalizer.lift_ι_assoc (C := X.Modules) _ _ _).trans
    (nativeChartProduct_π U hself hmul e i)

private theorem isIso_transitionComparison (hcover : ⨆ i, U i = ⊤) {N : QuasicoherentSheaf X}
    (e : (coverDescent U).obj N ≅
      (hmul.toUnitCocycle hself).twist ((coverDescent U).obj (𝟙_ (QuasicoherentSheaf X)))) :
    IsIso (transitionComparison U hself hmul e) := by
  refine (isIso_iff_of_isOpenCover (.mk hcover) _).2 fun i ↦ ?_
  let j := (U i).ι
  let M : X.Modules := N.obj
  let T := transitionModule U (coordinateTransition U a)
  let P := (Modules.pullback j).obj T
  let adj := pullbackPushforwardAdjunction j
  let p := transitionModuleπ U (coordinateTransition U a) i
  let β : P ⟶ chartUnit (U i) := (adj.homEquiv T _).symm p
  have hβ : IsIso β := by
    have hcomp : IsIso ((restrictFunctorIsoPullback j).hom.app _ ≫ β) := by
      rw [restrictFunctorIsoPullback_hom_app_comp_homEquiv_symm]
      exact isIso_transitionModuleRestrictHom U a hself hmul i
    exact @IsIso.of_isIso_comp_left _ _ _ _ _ ((restrictFunctorIsoPullback j).hom.app _) β _ hcomp
  let γ : (Modules.pullback j).obj M ⟶ (Modules.pullback j).obj (𝟙_ X.Modules) :=
    (e.hom.hom i).hom
  let γIso : (Modules.pullback j).obj M ≅ (Modules.pullback j).obj (𝟙_ X.Modules) :=
    ⟨γ, (e.inv.hom i).hom,
      congrArg (fun m ↦ (m.hom i).hom) e.hom_inv_id,
      congrArg (fun m ↦ (m.hom i).hom) e.inv_hom_id⟩
  have hγ : IsIso γ := γIso.isIso_hom
  let f : M ⟶ T := transitionComparison U hself hmul e
  let ε := (pullbackObjUnitIso j).hom
  have hcomp : (Modules.pullback j).map f ≫ β = γ ≫ ε := by
    apply (adj.homEquiv M _).injective
    calc
      _ = f ≫ adj.homEquiv T _ β := adj.homEquiv_naturality_left f β
      _ = f ≫ p := congrArg (f ≫ ·) ((adj.homEquiv T _).apply_symm_apply p)
      _ = adj.homEquiv M _ (γ ≫ ε) := transitionComparison_π U hself hmul e i
  have hcompIso : IsIso ((Modules.pullback j).map f ≫ β) :=
    hcomp.symm ▸ (inferInstance : IsIso (γ ≫ ε))
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ β hβ hcompIso

/-- The compatible-tuple module is the underlying module of a line bundle obtained by native
effective descent of the coordinate unit cocycle. -/
theorem exists_iso_transitionModule_of_coordinateCocycle (hcover : ⨆ i, U i = ⊤) :
    ∃ N : QuasicoherentSheaf X, SheafOfModules.isInvertible X N.obj ∧
      Nonempty ((qcohPseudofunctor.toDescentData (fun i ↦ (U i).ι)).obj N ≅
        (hmul.toUnitCocycle hself).twist
          ((qcohPseudofunctor.toDescentData (fun i ↦ (U i).ι)).obj (𝟙_ (QuasicoherentSheaf X)))) ∧
      Nonempty (N.obj ≅ transitionModule U (coordinateTransition U a)) := by
  have hfpqc : Sieve.ofArrows _ (fun i ↦ (U i).ι) ∈ Scheme.fpqcTopology X :=
    Scheme.zariskiTopology_le_fpqcTopology _
      (Scheme.openCoverOfIsOpenCover _ _ (.mk hcover)).mem_grothendieckTopology
  obtain ⟨N, hN, ⟨e⟩⟩ := (hmul.toUnitCocycle hself).exists_isInvertible_iso_twist hfpqc
  let := isIso_transitionComparison U hself hmul hcover e
  exact ⟨N, hN, ⟨e⟩, ⟨asIso (transitionComparison U hself hmul e)⟩⟩

end NativeComparison

open TopCat.Presheaf in
private theorem exists_coordinateSection
    (hmul : IsCoordinateCocycle U a) (k : I) :
    ∃ s : Γ(transitionModule U (coordinateTransition U a), ⊤),
      ∀ i, openUnitPushforwardSections (U i) ⊤
          ((transitionModuleπ U (coordinateTransition U a) i).app ⊤ s) =
        restrictOpen (F := X.presheaf) (a i k) _ (openUnitPushforwardDomain_le (U i) ⊤) := by
  let q (i : I) : Γ(openUnitPushforward (U i), ⊤) :=
    chartTuple U a k 1 i
  obtain ⟨s, hs⟩ := exists_transitionModuleπ_app U (coordinateTransition U a) q
    (chartTuple_overlap U a hmul k 1)
  refine ⟨s, fun i ↦ (congrArg (openUnitPushforwardSections (U i) ⊤) (hs i)).trans ?_⟩
  simp only [q, chartTuple, Equiv.apply_symm_apply, TopCat.Presheaf.restrict, map_one, mul_one]

private theorem transitionModuleRestrictHom_coordinateSection (i : I)
    (s : Γ(transitionModule U r, ⊤)) (a : Γ(X, U i))
    (hs : openUnitPushforwardSections (U i) ⊤ ((transitionModuleπ U r i).app ⊤ s) =
      TopCat.Presheaf.restrictOpen (F := X.presheaf) a _ (openUnitPushforwardDomain_le (U i) ⊤)) :
    (transitionModuleRestrictHom U r i).app ⊤
      (((transitionModule U r).restrictAppIso (U i).ι ⊤).inv
        ((transitionModule U r).presheaf.map (homOfLE le_top).op s)) =
      (U i).topIso.inv a := by
  let V := (U i).ι ''ᵁ (⊤ : (U i).toScheme.Opens)
  let πi := transitionModuleπ U r i
  have hnat : πi.app V ((transitionModule U r).presheaf.map (homOfLE le_top).op s) =
      (openUnitPushforward (U i)).presheaf.map (homOfLE le_top).op (πi.app ⊤ s) := by
    simpa only [Modules.mapPresheaf_app, unop_op] using
      (πi.mapPresheaf.naturality_apply (homOfLE (show V ≤ ⊤ from le_top)).op s)
  rw [transitionModuleRestrictHom_app]
  have h := congrArg (fun z : Γ(openUnitPushforward (U i), V) ↦
    (U i).toScheme.presheaf.map (eqToHom ((U i).ι.preimage_image_eq ⊤).symm).op z) hnat
  refine h.trans ?_
  rw [← (openUnitPushforwardSections (U i) ⊤).symm_apply_apply (πi.app ⊤ s)]
  dsimp only [πi]
  rw [hs]
  simp only [openUnitPushforward, openUnitPushforwardSections]
  let b := homOfLE ((U i).ι.preimage_mono (show V ≤ ⊤ from le_top))
  let c := eqToHom ((U i).ι.preimage_image_eq (⊤ : (U i).toScheme.Opens)).symm
  let d := homOfLE (openUnitPushforwardDomain_le (U i) ⊤)
  have hMaps :
      X.presheaf.map d.op ≫ (U i).toScheme.presheaf.map b.op ≫
        (U i).toScheme.presheaf.map c.op = (U i).topIso.inv := by
    refine (congrArg (X.presheaf.map d.op ≫ ·)
      ((U i).toScheme.presheaf.map_comp b.op c.op).symm).trans ?_
    refine ((U i).presheaf_map_comp_toScheme_presheaf_map (c ≫ b) _).trans ?_
    exact (congrArg X.presheaf.map (Subsingleton.elim _ _)).trans (U i).topIso_inv.symm
  exact ConcreteCategory.congr_hom hMaps a

/-- The invertible sheaf whose sections glue using the given coordinate cocycle. -/
noncomputable def _root_.TauCeti.AlgebraicGeometry.InvertibleSheaf.ofCoordinateCover
    (hcover : ⨆ i, U i = ⊤) (hself : ∀ i, a i i = 1) (hmul : IsCoordinateCocycle U a) :
    TauCeti.AlgebraicGeometry.InvertibleSheaf X := by
  refine ⟨transitionModule U (coordinateTransition U a), ?_⟩
  obtain ⟨N, hN, _, ⟨e⟩⟩ :=
    exists_iso_transitionModule_of_coordinateCocycle U hself hmul hcover
  exact (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X).prop_of_iso e hN

open TauCeti.AlgebraicGeometry.InvertibleSheaf in
/-- The coordinate-cover bundle has the compatible-tuple module as its underlying module. -/
theorem _root_.TauCeti.AlgebraicGeometry.InvertibleSheaf.ofCoordinateCover_obj
    (hcover : ⨆ i, U i = ⊤) (hself : ∀ i, a i i = 1) (hmul : IsCoordinateCocycle U a) :
    (ofCoordinateCover U a hcover hself hmul).obj = transitionModule U (coordinateTransition U a) :=
  (rfl)

open TauCeti.AlgebraicGeometry.InvertibleSheaf in
/-- The bundle from a coordinate cover is trivialized by the local component on each chart. -/
noncomputable def _root_.TauCeti.AlgebraicGeometry.InvertibleSheaf.ofCoordinateCoverRestrictIso
    (hcover : ⨆ i, U i = ⊤) (hself : ∀ i, a i i = 1) (hmul : IsCoordinateCocycle U a)
    (i : I) :
    ((ofCoordinateCover U a hcover hself hmul).obj.restrict (U i).ι) ≅
      SheafOfModules.unit (U i).toScheme.ringCatSheaf :=
  @asIso _ _ _ _ (transitionModuleRestrictHom U (coordinateTransition U a) i)
    (isIso_transitionModuleRestrictHom U a hself hmul i)

open TauCeti.AlgebraicGeometry.InvertibleSheaf in
/-- The global section whose local component on the chart indexed by i is a i k. -/
noncomputable def _root_.TauCeti.AlgebraicGeometry.InvertibleSheaf.ofCoordinateCoverSection
    (hcover : ⨆ i, U i = ⊤) (hself : ∀ i, a i i = 1) (hmul : IsCoordinateCocycle U a)
    (k : I) : Γ((ofCoordinateCover U a hcover hself hmul).obj, ⊤) :=
  Classical.choose (exists_coordinateSection U a hmul k)

open TauCeti.AlgebraicGeometry.InvertibleSheaf in
/-- The chart trivialization sends the restricted global coordinate section to its coefficient. -/
theorem _root_.TauCeti.AlgebraicGeometry.InvertibleSheaf.ofCoordinateCoverRestrictIso_section
    (hcover : ⨆ i, U i = ⊤) (hself : ∀ i, a i i = 1) (hmul : IsCoordinateCocycle U a)
    (i k : I) :
    let M := (ofCoordinateCover U a hcover hself hmul).obj
    let s := ofCoordinateCoverSection U a hcover hself hmul k
    (ofCoordinateCoverRestrictIso U a hcover hself hmul i).hom.app ⊤
        ((M.restrictAppIso (U i).ι ⊤).inv (M.presheaf.map (homOfLE le_top).op s)) =
      (U i).topIso.inv (a i k) :=
  transitionModuleRestrictHom_coordinateSection U (coordinateTransition U a) i _ _
    (Classical.choose_spec (exists_coordinateSection U a hmul k) i)

open TauCeti.AlgebraicGeometry.InvertibleSheaf in
/-- If the ratio basic opens are exactly the overlaps, the global coordinate section
has nonvanishing locus equal to its indexed chart. -/
theorem _root_.TauCeti.AlgebraicGeometry.InvertibleSheaf.nonvanishingLocus_ofCoordinateCoverSection
    (hcover : ⨆ i, U i = ⊤)
    (hBasic : ∀ i j, X.basicOpen (a i j) = U i ⊓ U j)
    (hself : ∀ i, a i i = 1)
    (hmul : IsCoordinateCocycle U a) (k : I) :
    (ofCoordinateCover U a hcover hself hmul).obj.nonvanishingLocus
      (ofCoordinateCoverSection U a hcover hself hmul k) = U k := by
  let L := ofCoordinateCover U a hcover hself hmul
  let M := L.obj
  let : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M := L.property
  let iso (i : I) : M.restrict (U i).ι ≅ chartUnit (U i) :=
    ofCoordinateCoverRestrictIso U a hcover hself hmul i
  let s : Γ(M, ⊤) := ofCoordinateCoverSection U a hcover hself hmul k
  have hLocal (i : I) : U i ⊓ M.nonvanishingLocus s = U i ⊓ U k := by
    let V := (U i).ι ''ᵁ (⊤ : (U i).toScheme.Opens)
    let t : Γ(M, V) := M.presheaf.map (homOfLE le_top).op s
    let t' := (M.restrictAppIso (U i).ι ⊤).inv t
    have hUnit : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible
        (U i).toScheme (chartUnit (U i)) :=
      TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_unit (U i).toScheme
    have hCoord := ofCoordinateCoverRestrictIso_section U a hcover hself hmul i k
    have hNv : (M.restrict (U i).ι).nonvanishingLocus t' =
        (U i).toScheme.basicOpen ((U i).topIso.inv (a i k)) := by
      rw [← Modules.nonvanishingLocus_hom_app (iso i)]
      exact (congrArg (chartUnit (U i)).nonvanishingLocus hCoord).trans
        (Modules.nonvanishingLocus_unit _)
    have hImage := congrArg ((U i).ι ''ᵁ ·) hNv
    rw [Hom.nonvanishingLocus_restrictAppIso_inv, Hom.image_preimage_eq_opensRange_inf,
      Opens.opensRange_ι, Opens.ι_image_basicOpen_topIso_inv, hBasic] at hImage
    simp only [t, V, Modules.nonvanishingLocus_map, Opens.ι_image_top,
      ← inf_assoc, inf_idem] at hImage
    exact hImage
  calc
    M.nonvanishingLocus s = (⨆ i, U i) ⊓ M.nonvanishingLocus s := by
      rw [hcover, top_inf_eq]
    _ = ⨆ i, U i ⊓ U k := by rw [iSup_inf_eq]; exact iSup_congr hLocal
    _ = U k := by rw [← iSup_inf_eq, hcover, top_inf_eq]

/-- A cover by basic opens of compatible coordinate ratios comes from global sections of an
invertible sheaf whose coordinate sections have the given nonvanishing loci. -/
theorem exists_invertibleSheaf_of_coordinateCover
    (hcover : ⨆ i, U i = ⊤) (hBasic : ∀ i j, X.basicOpen (a i j) = U i ⊓ U j)
    (hself : ∀ i, a i i = 1) (hmul : IsCoordinateCocycle U a) :
    ∃ (L : TauCeti.AlgebraicGeometry.InvertibleSheaf X) (s : I → Γ(L.obj, ⊤)),
      ∀ i, L.obj.nonvanishingLocus (s i) = U i := by
  open TauCeti.AlgebraicGeometry.InvertibleSheaf in
  exact ⟨ofCoordinateCover U a hcover hself hmul, ofCoordinateCoverSection U a hcover hself hmul,
    nonvanishingLocus_ofCoordinateCoverSection U a hcover hBasic hself hmul⟩

end TauCeti.AlgebraicGeometry
