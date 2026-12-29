/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.CategoryTheory.Limits.Shapes.End
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Mathlib.CategoryTheory.Monoidal.Opposite
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import Mathlib.LinearAlgebra.Basis.Basic
public import TauCeti.CategoryTheory.Monoidal.Rigid.Autoequivalence
public import TauCeti.CategoryTheory.Monoidal.Rigid.Exact
import TauCeti.CategoryTheory.Monoidal.Rigid.Preadditive

/- AI assistance: aided by Muse Spark and Codex. -/

/-!
# Ends from finite projective presentations

The end of a separately linear bifunctor can be computed at a projective generator when the
contravariant variable carries its chosen finite presentations to kernels. The kernel of the
difference between the two actions of a finite basis of endomorphisms of the generator supplies
the universal evaluation map.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15],
  Definition 1.8.6 and Propositions 1.8.10, 2.5.4, and 7.16.5.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v u' v' s

namespace CategoryTheory

attribute [local instance] Abelian.hasFiniteBiproducts

namespace ProjectiveGenerator

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]

/-- A finite biproduct of copies of the generator. -/
abbrev power (P : C) (n : ℕ) : C := ⨁ fun _ : Fin n ↦ P

/-- A right-exact presentation by two finite powers of a fixed object. -/
structure Presentation (P X : C) where
  /-- The number of copies in the relation object. -/
  relations : ℕ
  /-- The number of copies in the object mapping onto `X`. -/
  generators : ℕ
  /-- The relation morphism. -/
  d : power P relations ⟶ power P generators
  /-- The presentation map. -/
  p : power P generators ⟶ X
  /-- The relations are killed by the presentation map. -/
  zero : d ≫ p = 0
  /-- The presentation map is a cokernel of the relation morphism. -/
  isCokernel : IsColimit (CokernelCofork.ofπ p zero)

variable {D : Type u'} [Category.{v'} D] [Preadditive D] (T : Cᵒᵖ ⥤ C ⥤ D)

/-- The action on a morphism in the contravariant variable. -/
abbrev leftMap {U V : C} (f : U ⟶ V) (Y : C) :
    (T.obj (op V)).obj Y ⟶ (T.obj (op U)).obj Y :=
  (T.map f.op).app Y

/-- The action on a morphism in the covariant variable. -/
abbrev rightMap (X : C) {U V : C} (f : U ⟶ V) :
    (T.obj (op X)).obj U ⟶ (T.obj (op X)).obj V :=
  (T.obj (op X)).map f

/-- The two actions on a map into the diagonal at the generator agree for every endomorphism. -/
@[expose]
def Compatible {P : C} {B : D} (x : B ⟶ (T.obj (op P)).obj P) : Prop :=
  ∀ f : P ⟶ P, x ≫ rightMap T P f = x ≫ leftMap T f P

omit [Preadditive C] [HasFiniteBiproducts C] [Preadditive D] in
private theorem left_comp {U V Z : C} (f : U ⟶ V) (g : V ⟶ Z) (Y : C) :
    leftMap T (f ≫ g) Y = leftMap T g Y ≫ leftMap T f Y := by
  simp only [leftMap, op_comp, Functor.map_comp, NatTrans.comp_app]

omit [Preadditive C] [HasFiniteBiproducts C] [Preadditive D] in
private theorem right_left {U V Y Z : C} (f : U ⟶ V) (g : Y ⟶ Z) :
    rightMap T V g ≫ leftMap T f Z = leftMap T f Y ≫ rightMap T U g :=
  (T.map f.op).naturality g

section Extend

variable [T.Additive] {P : C}
variable (F : ∀ X, Presentation P X)

/-- The kernel forks required of the contravariant variable on the chosen presentations. -/
@[expose]
def TakesPresentationsToKernels : Prop :=
  ∀ (X Y : C), Nonempty (IsLimit (KernelFork.ofι (leftMap T (F X).p Y) (show
    leftMap T (F X).p Y ≫ leftMap T (F X).d Y = 0 by
      rw [← left_comp, (F X).zero]
      simp [leftMap])))

variable (hF : TakesPresentationsToKernels T F)

private def presentationKernel (X Y : C) : IsLimit (KernelFork.ofι (leftMap T (F X).p Y)
    (show leftMap T (F X).p Y ≫ leftMap T (F X).d Y = 0 by
      rw [← left_comp, (F X).zero]
      simp [leftMap])) :=
  (hF X Y).some

private theorem generatorTests_power {B : D} {n : ℕ} {Y : C}
    {x y : B ⟶ (T.obj (op (power P n))).obj Y}
    (h : ∀ f : P ⟶ power P n, x ≫ leftMap T f Y = y ≫ leftMap T f Y) : x = y := by
  classical
  let ι (i : Fin n) : P ⟶ power P n := biproduct.ι (fun _ : Fin n ↦ P) i
  let π (i : Fin n) : power P n ⟶ P := biproduct.π (fun _ : Fin n ↦ P) i
  have he : ∑ i, leftMap T (ι i) Y ≫ leftMap T (π i) Y = 𝟙 _ := by
    let A := T ⋙ (evaluation C D).obj Y
    have hsum : A.map (∑ i, π i ≫ ι i).op = 𝟙 _ := by
      rw [show ∑ i, π i ≫ ι i = 𝟙 (power P n) from biproduct.total, op_id, A.map_id]
    simp only [← left_comp]
    change ∑ i, A.map (π i ≫ ι i).op = 𝟙 _
    rw [op_sum, A.map_sum] at hsum
    exact hsum
  calc
    x = x ≫ ∑ i, leftMap T (ι i) Y ≫ leftMap T (π i) Y := by simp [he]
    _ = y ≫ ∑ i, leftMap T (ι i) Y ≫ leftMap T (π i) Y := by
      simp only [Preadditive.comp_sum, ← Category.assoc, h]
    _ = y := by simp [he]

include hF in
/-- The tests by arrows out of the generator detect maps into any value of the bifunctor. -/
theorem hom_ext_of_generator {B : D} {X Y : C}
    {x y : B ⟶ (T.obj (op X)).obj Y}
    (h : ∀ f : P ⟶ X, x ≫ leftMap T f Y = y ≫ leftMap T f Y) : x = y := by
  let : Mono (leftMap T (F X).p Y) := mono_of_isLimit_fork (presentationKernel T F hF X Y)
  apply (cancel_mono (leftMap T (F X).p Y)).1
  apply generatorTests_power T
  intro f
  simpa only [Category.assoc, ← left_comp] using h (f ≫ (F X).p)

variable [∀ X : Cᵒᵖ, (T.obj X).Additive]

private def powerMap {B : D} {n : ℕ} {Y : C} (p : power P n ⟶ Y)
    (x : B ⟶ (T.obj (op P)).obj P) : B ⟶ (T.obj (op (power P n))).obj Y :=
  ∑ i : Fin n, x ≫ rightMap T P (biproduct.ι (fun _ : Fin n ↦ P) i ≫ p) ≫
    leftMap T (biproduct.π (fun _ : Fin n ↦ P) i) Y

omit [T.Additive] in
private theorem powerMap_comp {B : D} {n : ℕ} {Y : C} (p : power P n ⟶ Y)
    {x : B ⟶ (T.obj (op P)).obj P} (hx : Compatible T x) (f : P ⟶ power P n) :
    powerMap T p x ≫ leftMap T f Y = x ≫ rightMap T P (f ≫ p) := by
  classical
  let ι (i : Fin n) : P ⟶ power P n := biproduct.ι (fun _ : Fin n ↦ P) i
  let π (i : Fin n) : power P n ⟶ P := biproduct.π (fun _ : Fin n ↦ P) i
  have he : ∑ i, (f ≫ π i) ≫ ι i ≫ p = f ≫ p := calc
    _ = f ≫ (∑ i, π i ≫ ι i) ≫ p := by
      simp only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]
    _ = _ := by rw [show ∑ i, π i ≫ ι i = 𝟙 (power P n) from biproduct.total, Category.id_comp]
  rw [← he]
  simp only [rightMap, Functor.map_sum, Preadditive.comp_sum]
  simp only [powerMap, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (x ≫ rightMap T P (ι i ≫ p) ≫ leftMap T (π i) Y) ≫ leftMap T f Y = _
  simp only [Category.assoc, ← left_comp]
  rw [right_left, ← Category.assoc, ← hx (f ≫ π i), Category.assoc]
  simp only [rightMap, Functor.map_comp, Category.assoc]

private theorem powerMap_relation {B : D} {X : C} {x : B ⟶ (T.obj (op P)).obj P}
    (hx : Compatible T x) :
    powerMap T (F X).p x ≫ leftMap T (F X).d X = 0 := by
  apply generatorTests_power T
  intro f
  rw [Category.assoc, ← left_comp, powerMap_comp T _ hx, Category.assoc, (F X).zero]
  simp [rightMap, leftMap]

/-- The unique diagonal projection extending a compatible map at the generator. -/
def extend {B : D} {x : B ⟶ (T.obj (op P)).obj P} (hx : Compatible T x)
    (X : C) : B ⟶ (T.obj (op X)).obj X :=
  (KernelFork.IsLimit.lift' (presentationKernel T F hF X X) _
    (powerMap_relation T F (X := X) hx)).val

private theorem extend_comp_present {B : D} {x : B ⟶ (T.obj (op P)).obj P}
    (hx : Compatible T x) (X : C) :
    extend T F hF hx X ≫ leftMap T (F X).p X = powerMap T (F X).p x :=
  (KernelFork.IsLimit.lift' (presentationKernel T F hF X X) _
    (powerMap_relation T F (X := X) hx)).property

variable [Projective P]

private theorem extend_comp {B : D} {x : B ⟶ (T.obj (op P)).obj P} (hx : Compatible T x)
    {X : C} (f : P ⟶ X) : extend T F hF hx X ≫ leftMap T f X = x ≫ rightMap T P f := by
  let : Epi (F X).p := epi_of_isColimit_cofork (F X).isCokernel
  let q := Projective.factorThru f (F X).p
  have hq : q ≫ (F X).p = f := Projective.factorThru_comp _ _
  rw [← hq, left_comp, ← Category.assoc, extend_comp_present, powerMap_comp T _ hx]

private theorem extend_dinatural {B : D} {x : B ⟶ (T.obj (op P)).obj P}
    (hx : Compatible T x) {X Y : C} (f : X ⟶ Y) :
    extend T F hF hx X ≫ rightMap T X f = extend T F hF hx Y ≫ leftMap T f Y := by
  apply hom_ext_of_generator T F hF
  intro g
  rw [Category.assoc, right_left, ← Category.assoc, extend_comp, Category.assoc,
    Category.assoc, ← left_comp, extend_comp]
  simp only [rightMap, Functor.map_comp]

/-- A compatible map at the generator extends to a wedge by the finite presentations. -/
@[expose]
def wedgeOfCompatible {B : D} {x : B ⟶ (T.obj (op P)).obj P} (hx : Compatible T x) :
    Wedge T :=
  Wedge.mk B (extend T F hF hx) (by
    intro i j f
    exact extend_dinatural T F hF hx f)

@[reassoc]
theorem wedgeOfCompatible_ι_comp {B : D} {x : B ⟶ (T.obj (op P)).obj P}
    (hx : Compatible T x) {X : C} (f : P ⟶ X) :
    (wedgeOfCompatible T F hF hx).ι X ≫ leftMap T f X = x ≫ rightMap T P f :=
  extend_comp T F hF hx f

@[simp]
theorem wedgeOfCompatible_ι_generator {B : D} {x : B ⟶ (T.obj (op P)).obj P}
    (hx : Compatible T x) : (wedgeOfCompatible T F hF hx).ι P = x := by
  have eq := wedgeOfCompatible_ι_comp T F hF hx (𝟙 P)
  have idMap : leftMap T (𝟙 P) P = 𝟙 _ := by simp [leftMap]
  rw [idMap] at eq
  have eq' : x ≫ rightMap T P (𝟙 P) = x := by simp [rightMap]
  exact (Category.comp_id _).symm.trans (eq.trans eq')

include hF in
omit [∀ X : Cᵒᵖ, (T.obj X).Additive] [Projective P] in
/-- A map to a wedge is determined on all projections by its projection at the generator. -/
theorem wedge_ι_eq_of_generator {B : D} (w w' : Wedge T) (m : B ⟶ w.pt) (m' : B ⟶ w'.pt)
    (h : m ≫ w.ι P = m' ≫ w'.ι P) (X : C) : m ≫ w.ι X = m' ≫ w'.ι X := by
  apply hom_ext_of_generator T F hF
  intro f
  change (m ≫ w.ι X) ≫ (T.map f.op).app X =
    (m' ≫ w'.ι X) ≫ (T.map f.op).app X
  calc
    _ = m ≫ (w.ι X ≫ (T.map f.op).app X) := Category.assoc _ _ _
    _ = m ≫ (w.ι P ≫ (T.obj (op P)).map f) := congrArg (m ≫ ·) (w.condition f).symm
    _ = (m ≫ w.ι P) ≫ (T.obj (op P)).map f := (Category.assoc _ _ _).symm
    _ = (m' ≫ w'.ι P) ≫ (T.obj (op P)).map f := congrArg (· ≫ (T.obj (op P)).map f) h
    _ = m' ≫ (w'.ι P ≫ (T.obj (op P)).map f) := Category.assoc _ _ _
    _ = m' ≫ (w'.ι X ≫ (T.map f.op).app X) := congrArg (m' ≫ ·) (w'.condition f)
    _ = _ := (Category.assoc _ _ _).symm

/-- Changing the presentations does not change the projections of the extended wedge. -/
theorem wedgeOfCompatible_independent {B : D} {x : B ⟶ (T.obj (op P)).obj P}
    (hx : Compatible T x) (F' : ∀ X, Presentation P X)
    (hF' : TakesPresentationsToKernels T F') (X : C) :
    (wedgeOfCompatible T F hF hx).ι X = (wedgeOfCompatible T F' hF' hx).ι X := by
  have eq := wedge_ι_eq_of_generator T F hF
    (wedgeOfCompatible T F hF hx) (wedgeOfCompatible T F' hF' hx) (𝟙 B) (𝟙 B)
    (by rw [wedgeOfCompatible_ι_generator, wedgeOfCompatible_ι_generator]; rfl) X
  exact (Category.id_comp _).symm.trans (eq.trans (Category.id_comp _))

end Extend

section Basis

variable (k : Type s) [Semiring k] [Linear k C] [Linear k D]
variable {P : C} {ι : Type*} [Fintype ι] (b : Module.Basis ι k (P ⟶ P))
variable [HasFiniteProducts D]

/-- The differences of the two actions of the basis endomorphisms at the generator. -/
def generatorDifference : (T.obj (op P)).obj P ⟶ ∏ᶜ fun _ : ι ↦ (T.obj (op P)).obj P :=
  Pi.lift fun i ↦ rightMap T P (b i) - leftMap T (b i) P

omit [Linear k D] [HasFiniteBiproducts C] in
@[reassoc (attr := simp)]
theorem generatorDifference_π (i : ι) :
    generatorDifference T k b ≫ Pi.π (fun _ : ι ↦ (T.obj (op P)).obj P) i =
      rightMap T P (b i) - leftMap T (b i) P :=
  by simp [generatorDifference]

variable [(T.obj (op P)).Linear k] [(T.flip.obj P).Linear k]
variable [T.Additive] [∀ X : Cᵒᵖ, (T.obj X).Additive]

omit [HasFiniteBiproducts C] in
theorem compatible_iff_comp_generatorDifference {B : D} (x : B ⟶ (T.obj (op P)).obj P) :
    Compatible T x ↔ x ≫ generatorDifference T k b = 0 := by
  constructor
  · intro h
    apply Pi.hom_ext
    intro i
    simpa only [Category.assoc, generatorDifference_π, Preadditive.comp_sub, sub_eq_zero,
      zero_comp] using h (b i)
  · intro h f
    have hi (i : ι) : x ≫ rightMap T P (b i) = x ≫ leftMap T (b i) P := by
      have eq := congrArg (fun a ↦ a ≫ Pi.π (fun _ : ι ↦ (T.obj (op P)).obj P) i) h
      simpa only [Category.assoc, generatorDifference_π, Preadditive.comp_sub, sub_eq_zero,
        zero_comp] using eq
    have hs : ∑ i, b.repr f i • b i = f := b.sum_repr f
    rw [← hs]
    change x ≫ (T.obj (op P)).map _ = x ≫ (T.flip.obj P).map (∑ i, b.repr f i • b i).op
    rw [op_sum]
    change x ≫ (T.obj (op P)).map _ =
      x ≫ (T.flip.obj P).map (∑ i, b.repr f i • (b i).op)
    let : (T.flip.obj P).Additive := inferInstanceAs (T ⋙ (evaluation C D).obj P).Additive
    rw [Functor.map_sum, Functor.map_sum, Preadditive.comp_sum, Preadditive.comp_sum]
    simp only [Functor.map_smul, Linear.comp_smul]
    exact Finset.sum_congr rfl fun i _ ↦ congrArg (b.repr f i • ·) (hi i)

variable [HasKernels D] [Projective P]
variable (F : ∀ X, Presentation P X) (hF : TakesPresentationsToKernels T F)

/-- The finite kernel, with its universal map extended to every object of the category. -/
@[expose]
def finiteEndWedge : Wedge T :=
  wedgeOfCompatible T F hF
    ((compatible_iff_comp_generatorDifference T k b _).2 (kernel.condition _))

@[simp]
theorem finiteEndWedge_ι_generator :
    (finiteEndWedge T k b F hF).ι P = kernel.ι (generatorDifference T k b) :=
  wedgeOfCompatible_ι_generator T F hF _

/-- The wedge constructed from the finite kernel is an end. -/
def finiteEndIsLimit : IsLimit (finiteEndWedge T k b F hF) := by
  let factor (w : Wedge T) : w.pt ⟶ (finiteEndWedge T k b F hF).pt :=
    kernel.lift (generatorDifference T k b) (w.ι P)
      ((compatible_iff_comp_generatorDifference T k b _).1 (fun f ↦ w.condition f))
  have ev := finiteEndWedge_ι_generator T k b F hF
  have atGenerator (w : Wedge T) : factor w ≫ (finiteEndWedge T k b F hF).ι P = w.ι P :=
    (congrArg (factor w ≫ ·) ev).trans (kernel.lift_ι (generatorDifference T k b) (w.ι P) _)
  refine Multifork.IsLimit.mk _ factor (fun w X ↦ ?_) (fun w m hm ↦ ?_)
  · exact wedge_ι_eq_of_generator T F hF _ w _ (𝟙 _) (by simpa using atGenerator w) X |>.trans
      (Category.id_comp _)
  · let j := kernel.ι (generatorDifference T k b)
    have h : m ≫ j = factor w ≫ j :=
      (congrArg (m ≫ ·) ev.symm).trans
        ((hm P).trans ((atGenerator w).symm.trans (congrArg (factor w ≫ ·) ev)))
    exact (cancel_mono j).1 h

omit [Fintype ι] in
include hF in
/-- The native end exists under the finite projective presentation hypotheses. -/
theorem hasEnd [Finite ι] (b : Module.Basis ι k (P ⟶ P)) : HasEnd T := by
  let := Fintype.ofFinite ι
  exact ⟨⟨finiteEndWedge T k b F hF, finiteEndIsLimit T k b F hF⟩⟩

end Basis

section Preservation

variable {E : Type*} [Category* E] [Preadditive E]
variable (G : D ⥤ E) [G.Additive] [PreservesFiniteLimits G]

/-- Postcomposition of each value of the bifunctor with a functor on its target. -/
abbrev postcompose : Cᵒᵖ ⥤ C ⥤ E := T ⋙ (Functor.whiskeringRight C D E).obj G

private instance postcompose_additive [T.Additive] : (postcompose T G).Additive where
  map_add := by
    intro U V f g
    ext Y
    change G.map ((T.map (f + g)).app Y) = G.map ((T.map f).app Y) + G.map ((T.map g).app Y)
    simp

private instance postcompose_obj_additive (U : Cᵒᵖ) [(T.obj U).Additive] :
    ((postcompose T G).obj U).Additive :=
  inferInstanceAs ((T.obj U) ⋙ G).Additive

private theorem postcompose_takesPresentationsToKernels
    [T.Additive] {P : C} (F : ∀ X, Presentation P X)
    (hF : TakesPresentationsToKernels T F) :
    TakesPresentationsToKernels (postcompose T G) F := by
  intro X Y
  exact ⟨KernelFork.mapIsLimit _ (presentationKernel T F hF X Y) G⟩

private def multicospanPostcomposeIso :
    (multicospanIndexEnd T).multicospan ⋙ G ≅
      (multicospanIndexEnd (postcompose T G)).multicospan :=
  NatIso.ofComponents (fun j ↦ match j with
    | .left _ => Iso.refl _
    | .right _ => Iso.refl _) (by
      intro U V f
      cases f with
      | id U =>
        rw [WalkingMulticospan.Hom.id_eq_id, Functor.map_id, Functor.map_id]
        exact (Category.id_comp _).trans (Category.comp_id _).symm
      | fst f => exact (Category.comp_id _).trans (Category.id_comp _).symm
      | snd f => exact (Category.comp_id _).trans (Category.id_comp _).symm)

variable (k : Type s) [Semiring k] [Linear k C] [Linear k D]
variable {P : C} {ι : Type*} [Fintype ι] (b : Module.Basis ι k (P ⟶ P))
variable [HasFiniteProducts D]

omit [Linear k D] [HasFiniteBiproducts C] in
private theorem postcompose_compatible_zero {B : E} {x : B ⟶ ((postcompose T G).obj (op P)).obj P}
    (hx : Compatible (postcompose T G) x) :
    x ≫ G.map (generatorDifference T k b) = 0 := by
  let h := isLimitFanMkObjOfIsLimit G _ _ (productIsProduct (fun _ : ι ↦ (T.obj (op P)).obj P))
  apply Fan.IsLimit.hom_ext h
  intro i
  change (x ≫ G.map (generatorDifference T k b)) ≫
    G.map (Pi.π (fun _ : ι ↦ (T.obj (op P)).obj P) i) = 0 ≫ _
  rw [Category.assoc, ← G.map_comp, generatorDifference_π, G.map_sub,
    Preadditive.comp_sub, zero_comp, sub_eq_zero]
  exact hx (b i)

variable [HasKernels D]
variable [(T.obj (op P)).Linear k] [(T.flip.obj P).Linear k]
variable [T.Additive] [∀ X : Cᵒᵖ, (T.obj X).Additive] [Projective P]
variable (F : ∀ X, Presentation P X) (hF : TakesPresentationsToKernels T F)

omit [Fintype ι] in
include hF in
/-- Every additive functor that preserves finite limits preserves this end. -/
theorem preservesFiniteEnd [Finite ι] (b : Module.Basis ι k (P ⟶ P)) :
    PreservesLimit (multicospanIndexEnd T).multicospan G := by
  let := Fintype.ofFinite ι
  let w := finiteEndWedge T k b F hF
  let e := multicospanPostcomposeIso T G
  let w' : Wedge (postcompose T G) := (Cone.postcompose e.hom).obj (G.mapCone w)
  have atGenerator : w'.ι P = G.map (kernel.ι (generatorDifference T k b)) := by
    change G.map (w.ι P) ≫ 𝟙 _ = _
    rw [Category.comp_id, finiteEndWedge_ι_generator]
    rfl
  let hk := KernelFork.mapIsLimit _ (kernelIsKernel (generatorDifference T k b)) G
  let factor (s : Wedge (postcompose T G)) : s.pt ⟶ w'.pt :=
    (KernelFork.IsLimit.lift' hk _ (postcompose_compatible_zero T G k b
      (fun f ↦ s.condition f))).val
  have hf (s : Wedge (postcompose T G)) : factor s ≫ w'.ι P = s.ι P := by
    rw [atGenerator]
    exact (KernelFork.IsLimit.lift' hk _ (postcompose_compatible_zero T G k b
      (fun f ↦ s.condition f))).property
  have hs : IsLimit w' := by
    refine Multifork.IsLimit.mk _ factor (fun s X ↦ ?_) (fun s m hm ↦ ?_)
    · simpa only [Category.id_comp] using wedge_ι_eq_of_generator (postcompose T G) F
        (postcompose_takesPresentationsToKernels T G F hF) w' s (factor s) (𝟙 _) (by simp [hf]) X
    · apply Fork.IsLimit.hom_ext hk
      change m ≫ G.map (kernel.ι (generatorDifference T k b)) =
        factor s ≫ G.map (kernel.ι (generatorDifference T k b))
      exact (congrArg (m ≫ ·) atGenerator.symm).trans
        ((hm P).trans ((hf s).symm.trans (congrArg (factor s ≫ ·) atGenerator)))
  exact preservesLimit_of_preserves_limit_cone (finiteEndIsLimit T k b F hF)
    ((IsLimit.postcomposeHomEquiv e (G.mapCone w)) hs)

end Preservation

end ProjectiveGenerator
end CategoryTheory

namespace CategoryTheory.Center

open MonoidalCategory MonoidalOpposite ProjectiveGenerator TauCeti

attribute [local instance] Abelian.hasFiniteBiproducts

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]

/-- Right duality, expressed as a covariant functor on the opposite category. -/
abbrev rightDualOnOp : Cᵒᵖ ⥤ C :=
  ((rightDualEquivalence C).trans (unmopEquiv Cᵒᵖ)).functor.op ⋙ unopUnop C

/-- The bifunctor for the carrier of central induction, with the right dual on its first input. -/
abbrev inductionEndBifunctor (X : C) : Cᵒᵖ ⥤ C ⥤ C :=
  rightDualOnOp ⋙ tensorLeft X ⋙ tensoringRight C

variable [Abelian C] [MonoidalPreadditive C]
variable (k : Type s) [Semiring k] [Linear k C] [MonoidalLinear k C]

instance inductionEndBifunctor_additive (X : C) : (inductionEndBifunctor X).Additive where
  map_add := by
    intro U V f g
    ext Y
    change Y ◁ X ◁ (f + g).unopᘁ = Y ◁ X ◁ f.unopᘁ + Y ◁ X ◁ g.unopᘁ
    simp [rightAdjointMate_add]

instance inductionEndBifunctor_obj_additive (X : C) (U : Cᵒᵖ) :
    ((inductionEndBifunctor X).obj U).Additive :=
  inferInstanceAs (tensorRight (X ⊗ U.unopᘁ)).Additive

instance inductionEndBifunctor_obj_linear (X : C) (U : Cᵒᵖ) :
    ((inductionEndBifunctor X).obj U).Linear k :=
  (inferInstance : (tensorRight (X ⊗ U.unopᘁ)).Linear k)

instance inductionEndBifunctor_flip_linear (X Y : C) :
    ((inductionEndBifunctor X).flip.obj Y).Linear k where
  map_smul := by
    intro U V f r
    change Y ◁ X ◁ (r • f).unopᘁ = r • (Y ◁ X ◁ f.unopᘁ)
    simp [rightAdjointMate_smul]

/-- Duality and left tensoring take the chosen presentations to kernels. -/
theorem inductionEndBifunctor_takesPresentationsToKernels (X : C)
    {P : C} (F : ∀ Y, Presentation P Y) :
    TakesPresentationsToKernels (inductionEndBifunctor X) F := by
  intro U V
  let G := rightDualOnOp ⋙ tensorLeft X ⋙ tensorLeft V
  have : PreservesLimitsOfSize.{0, 0} (tensorLeft X) :=
    (tensorLeftAdjunction X Xᘁ).rightAdjoint_preservesLimits
  have : PreservesLimitsOfSize.{0, 0} (tensorLeft V) :=
    (tensorLeftAdjunction V Vᘁ).rightAdjoint_preservesLimits
  have : G.PreservesZeroMorphisms :=
    ⟨fun A B ↦ by
      change V ◁ X ◁ ((0 : A ⟶ B).unop)ᘁ = 0
      simp [rightAdjointMate_zero]⟩
  exact ⟨KernelFork.mapIsLimit _
    (CokernelCofork.IsColimit.ofπOp (F U).p (F U).zero (F U).isCokernel) G⟩

variable {P : C} [Projective P] {ι : Type*} (F : ∀ Y, Presentation P Y)
variable (b : Module.Basis ι k (P ⟶ P))

/-- The finite-kernel wedge for central induction, carrying the projection at each object. -/
@[expose]
def finiteInductionWedge [Fintype ι] (X : C) : Wedge (inductionEndBifunctor X) :=
  finiteEndWedge _ k b F (inductionEndBifunctor_takesPresentationsToKernels X F)

/-- The projection of the finite central induction end at an object. -/
abbrev finiteInductionπ [Fintype ι] (X Y : C) :
    (finiteInductionWedge k F b X).pt ⟶ Y ⊗ (X ⊗ Yᘁ) :=
  (finiteInductionWedge k F b X).ι Y

/-- The finite-kernel wedge for central induction satisfies the end universal property. -/
def finiteInductionIsLimit [Fintype ι] (X : C) :
    IsLimit (finiteInductionWedge k F b X) :=
  finiteEndIsLimit _ k b F (inductionEndBifunctor_takesPresentationsToKernels X F)

include F b in
/-- The native end for the carrier of central induction exists. -/
theorem hasInductionEnd [Finite ι] (X : C) : HasEnd (inductionEndBifunctor X) :=
  ProjectiveGenerator.hasEnd _ k F (inductionEndBifunctor_takesPresentationsToKernels X F) b

include F b in
/-- Left tensor product preserves the finite central induction end. -/
theorem preservesInductionEndTensorLeft [Finite ι] (X U : C) :
    PreservesLimit (multicospanIndexEnd (inductionEndBifunctor X)).multicospan (tensorLeft U) :=
  preservesFiniteEnd _ (tensorLeft U) k F (inductionEndBifunctor_takesPresentationsToKernels X F) b

include F b in
/-- Right tensor product preserves the finite central induction end. -/
theorem preservesInductionEndTensorRight [Finite ι] (X U : C) :
    PreservesLimit (multicospanIndexEnd (inductionEndBifunctor X)).multicospan (tensorRight U) :=
  preservesFiniteEnd _ (tensorRight U) k F (inductionEndBifunctor_takesPresentationsToKernels X F) b

end CategoryTheory.Center
