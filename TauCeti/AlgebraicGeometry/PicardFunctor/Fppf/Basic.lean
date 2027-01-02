/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.Relative
import TauCeti.AlgebraicGeometry.LineBundle.Zariski.Cohomology
import TauCeti.AlgebraicGeometry.Sites.Fppf.Covering
import TauCeti.AlgebraicGeometry.Sites.Fppf.Field
import TauCeti.AlgebraicGeometry.Sites.Fpqc
import TauCeti.CategoryTheory.Sites.Over.Basic
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.Category.Grp.EquivalenceGroupAddGroup
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.Algebra.Group.TypeTags.Hom
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.HomCongr
public import Mathlib.CategoryTheory.ShrinkYoneda
public import Mathlib.CategoryTheory.Sites.LeftExact
import TauCeti.CategoryTheory.Sites.LocallyBijective
import TauCeti.CategoryTheory.Sites.Whiskering

/-!
# The relative Picard fppf sheaf

For a morphism of schemes `f : X ⟶ S`, the relative Picard presheaf sends an `S`-scheme `T`
to `Pic(X_T) / Pic(T)`. The relative Picard functor is its associated sheaf for the fppf topology
on schemes over `S`.

This file constructs that sheaf and records its universal property. It makes no representability
claim: constructing a scheme that represents the sheaf, and identifying its degree-zero
component, require additional geometric input.

## Main declarations

* `TauCeti.AlgebraicGeometry.relativePicardAddPresheaf`: the relative Picard presheaf written as
  an additive commutative group;
* `TauCeti.AlgebraicGeometry.relativePicardAddPresheafMk`: the canonical section represented by
  a line-bundle class;
* `TauCeti.AlgebraicGeometry.relativePicardGrpPresheaf`: the relative Picard presheaf with values
  in groups, and `TauCeti.AlgebraicGeometry.relativePicardAddPresheafForgetIso`, which identifies
  its underlying presheaf of sets with that of the additive one;
* `TauCeti.AlgebraicGeometry.relativePicardFppfSheaf`: its fppf sheafification;
* `TauCeti.AlgebraicGeometry.relativePicardToFppfSheaf`: the canonical map from
  `T ↦ Pic(X_T) / Pic(T)` to the relative Picard fppf sheaf;
* `TauCeti.AlgebraicGeometry.relativePicardGrpPresheafForgetIso`: if that map is an isomorphism,
  the relative Picard presheaf and the fppf sheaf have the same underlying presheaf of sets, which
  is then a Zariski sheaf
  (`TauCeti.AlgebraicGeometry.isSheaf_zariskiTopology_relativePicardGrpPresheaf`);
* `TauCeti.AlgebraicGeometry.relativePicardToFppfSheaf_app_eq_iff_equalizerSieve_mem`: two
  classes have the same image exactly when their equalizer sieve is fppf covering;
* `TauCeti.AlgebraicGeometry.relativePicardToFppfSheafOfMul`: the same map on the relative Picard
  presheaf written multiplicatively;
* `TauCeti.AlgebraicGeometry.relativePicardFppfSheafHomEquiv`: the universal property of the
  sheafification;
* `TauCeti.AlgebraicGeometry.exists_fppfCover_relativePicardToFppfSheaf_app_eq_map`: every section
  of the sheaf is represented by line bundles on an fppf cover;
* `TauCeti.AlgebraicGeometry.exists_isFinite_relativePicardToFppfSheaf_app_eq`: field-valued
  sections are represented by line bundles after finite field extensions.

## References

* S. Bosch, W. Lütkebohmert, M. Raynaud, *Néron Models*, Section 8.1.
* S. Kleiman, *The Picard scheme*, in *Fundamental Algebraic Geometry: Grothendieck's FGA
  Explained*, Section 9.2.
-/

public section

open CategoryTheory Limits Opposite

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {S X : Scheme.{u}} (f : X ⟶ S)

/-- The relative Picard presheaf, transported from multiplicative to additive notation. This
changes only the presentation of the abelian group law: addition is tensor product of
line-bundle classes. -/
def relativePicardAddPresheaf : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{u + 1} :=
  relativePicardPresheaf f ⋙ CommGrpCat.toAddCommGrp

/-- The additive relative Picard presheaf is obtained from the multiplicative one by the
equivalence between commutative groups and additive commutative groups. -/
theorem relativePicardAddPresheaf_eq :
    relativePicardAddPresheaf f = relativePicardPresheaf f ⋙ CommGrpCat.toAddCommGrp := by
  rw [relativePicardAddPresheaf]

/-- The relative Picard presheaf with values in groups, forgetting commutativity. -/
abbrev relativePicardGrpPresheaf : (Over S)ᵒᵖ ⥤ GrpCat.{u + 1} :=
  relativePicardPresheaf f ⋙ forget₂ CommGrpCat GrpCat

/-- The additive relative Picard presheaf and the group-valued relative Picard presheaf have the
same underlying presheaf of sets. -/
def relativePicardAddPresheafForgetIso :
    relativePicardAddPresheaf f ⋙ forget AddCommGrpCat ≅
      relativePicardGrpPresheaf f ⋙ forget GrpCat :=
  Functor.isoWhiskerRight (eqToIso (relativePicardAddPresheaf_eq f)) _ ≪≫
    NatIso.ofComponents (fun T ↦ Equiv.toIso
      (Additive.toMul (α := (relativePicardPresheaf f).obj T))) (fun _ ↦ rfl)

/-- The values of the relative Picard presheaf of a morphism of schemes in universe `u` are
`u`-small. -/
instance small_relativePicardGrpPresheaf :
    FunctorToTypes.Small.{u} (relativePicardGrpPresheaf f ⋙ forget GrpCat) := fun T ↦
  small_of_surjective (β := (relativePicardPresheaf f).obj T) QuotientGroup.mk_surjective

/-- The section of the additive relative Picard presheaf represented by a line-bundle class. -/
def relativePicardAddPresheafMk (T : (Over S)ᵒᵖ)
    (a : LineBundleClass (pullback T.unop.hom f)) : (relativePicardAddPresheaf f).obj T :=
  by
    unfold relativePicardAddPresheaf
    exact Additive.ofMul (QuotientGroup.mk a)

/-- `relativePicardAddPresheafForgetIso` sends the additive section represented by a line-bundle
class to the relative Picard class of that line-bundle class. -/
lemma relativePicardAddPresheafForgetIso_hom_app_mk (T : (Over S)ᵒᵖ)
    (a : LineBundleClass (pullback T.unop.hom f)) :
    (relativePicardAddPresheafForgetIso f).hom.app T (relativePicardAddPresheafMk f T a) =
      (QuotientGroup.mk a : (relativePicardPresheaf f).obj T) :=
  (rfl)

/-- The inverse of `relativePicardAddPresheafForgetIso` sends the relative Picard class of a
line-bundle class to the additive section it represents. -/
lemma relativePicardAddPresheafForgetIso_inv_app_mk (T : (Over S)ᵒᵖ)
    (a : LineBundleClass (pullback T.unop.hom f)) :
    (relativePicardAddPresheafForgetIso f).inv.app T
      (QuotientGroup.mk a : (relativePicardPresheaf f).obj T) = relativePicardAddPresheafMk f T a :=
  (rfl)

/-- Transport along `relativePicardAddPresheaf_eq` sends a represented additive section to the
corresponding multiplicative class, written additively. -/
lemma relativePicardAddPresheaf_eqToHom_app_mk (T : (Over S)ᵒᵖ)
    (a : LineBundleClass (pullback T.unop.hom f)) :
    (eqToHom (relativePicardAddPresheaf_eq f)).app T (relativePicardAddPresheafMk f T a) =
      Additive.ofMul (QuotientGroup.mk a : (relativePicardPresheaf f).obj T) :=
  (rfl)

/-- A represented additive section is the transport of the corresponding multiplicative class. -/
lemma relativePicardAddPresheafMk_eq (T : (Over S)ᵒᵖ)
    (a : LineBundleClass (pullback T.unop.hom f)) :
    relativePicardAddPresheafMk f T a =
      (eqToHom (relativePicardAddPresheaf_eq f).symm).app T
        (Additive.ofMul (QuotientGroup.mk a : (relativePicardPresheaf f).obj T)) := by
  unfold relativePicardAddPresheafMk relativePicardAddPresheaf
  rfl

/-- Every section of the additive relative Picard presheaf is represented by a line-bundle
class. -/
theorem relativePicardAddPresheafMk_surjective (T : (Over S)ᵒᵖ) :
    Function.Surjective (relativePicardAddPresheafMk f T) := by
  unfold relativePicardAddPresheafMk relativePicardAddPresheaf
  intro a
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a.toMul
  exact ⟨a, rfl⟩

/-- Pulling back a represented section of the additive relative Picard presheaf pulls back its
line-bundle class. -/
@[simp]
lemma relativePicardAddPresheaf_map_mk {T T' : (Over S)ᵒᵖ} (φ : T ⟶ T')
    (a : LineBundleClass (pullback T.unop.hom f)) :
    (relativePicardAddPresheaf f).map φ (relativePicardAddPresheafMk f T a) =
      relativePicardAddPresheafMk f T'
        (LineBundleClass.pullback ((Over.pullback f).map φ.unop).left a) :=
  by
    unfold relativePicardAddPresheafMk relativePicardAddPresheaf
    exact congrArg Additive.ofMul (relativePicardPresheaf_map_mk f φ a)

/-- The trivial line-bundle class represents the zero section of the additive relative Picard
presheaf. -/
@[simp]
lemma relativePicardAddPresheafMk_one (T : (Over S)ᵒᵖ) :
    relativePicardAddPresheafMk f T 1 = 0 := by
  unfold relativePicardAddPresheafMk relativePicardAddPresheaf
  exact congrArg Additive.ofMul (map_one (QuotientGroup.mk' _))

/-- The tensor product of line-bundle classes represents the sum of the represented sections of
the additive relative Picard presheaf. -/
@[simp]
lemma relativePicardAddPresheafMk_mul (T : (Over S)ᵒᵖ)
    (a b : LineBundleClass (pullback T.unop.hom f)) :
    relativePicardAddPresheafMk f T (a * b) =
      relativePicardAddPresheafMk f T a + relativePicardAddPresheafMk f T b := by
  unfold relativePicardAddPresheafMk relativePicardAddPresheaf
  exact congrArg Additive.ofMul (map_mul (QuotientGroup.mk' _) a b)

/-- Dualizing a line-bundle class negates its represented section. -/
@[simp]
lemma relativePicardAddPresheafMk_inv (T : (Over S)ᵒᵖ)
    (a : LineBundleClass (pullback T.unop.hom f)) :
    relativePicardAddPresheafMk f T a⁻¹ = -relativePicardAddPresheafMk f T a := by
  unfold relativePicardAddPresheafMk relativePicardAddPresheaf
  exact congrArg Additive.ofMul (map_inv (QuotientGroup.mk' _) a)

/-- A quotient of line-bundle classes represents the difference of their sections. -/
@[simp]
lemma relativePicardAddPresheafMk_div (T : (Over S)ᵒᵖ)
    (a b : LineBundleClass (pullback T.unop.hom f)) :
    relativePicardAddPresheafMk f T (a / b) =
      relativePicardAddPresheafMk f T a - relativePicardAddPresheafMk f T b := by
  simp only [div_eq_mul_inv, relativePicardAddPresheafMk_mul,
    relativePicardAddPresheafMk_inv, sub_eq_add_neg]

/-- A natural tensor power represents a natural multiple of the represented section. -/
@[simp]
lemma relativePicardAddPresheafMk_pow (T : (Over S)ᵒᵖ)
    (a : LineBundleClass (pullback T.unop.hom f)) (n : ℕ) :
    relativePicardAddPresheafMk f T (a ^ n) = n • relativePicardAddPresheafMk f T a := by
  unfold relativePicardAddPresheafMk relativePicardAddPresheaf
  exact congrArg Additive.ofMul (map_pow (QuotientGroup.mk' _) a n)

/-- An integer tensor power represents an integer multiple of the represented section. -/
@[simp]
lemma relativePicardAddPresheafMk_zpow (T : (Over S)ᵒᵖ)
    (a : LineBundleClass (pullback T.unop.hom f)) (n : ℤ) :
    relativePicardAddPresheafMk f T (a ^ n) = n • relativePicardAddPresheafMk f T a := by
  unfold relativePicardAddPresheafMk relativePicardAddPresheaf
  exact congrArg Additive.ofMul (map_zpow (QuotientGroup.mk' _) a n)

/-- A line-bundle class on `X_T` represents the zero section of the additive relative Picard
presheaf exactly when it is pulled back from `T`. -/
lemma relativePicardAddPresheafMk_eq_zero_iff (T : (Over S)ᵒᵖ)
    (a : LineBundleClass (pullback T.unop.hom f)) :
    relativePicardAddPresheafMk f T a = 0 ↔
      a ∈ (LineBundleClass.pullbackHom (pullback.fst T.unop.hom f)).range := by
  unfold relativePicardAddPresheafMk relativePicardAddPresheaf
  exact (ofMul_eq_zero (A := _ ⧸ _)).trans (QuotientGroup.eq_one_iff a)

/-- Two line-bundle classes on `X_T` represent the same section of the additive relative Picard
presheaf exactly when they have the same image in `Pic(X_T) / Pic(T)`. -/
lemma relativePicardAddPresheafMk_eq_iff (T : (Over S)ᵒᵖ)
    (a b : LineBundleClass (pullback T.unop.hom f)) :
    relativePicardAddPresheafMk f T a = relativePicardAddPresheafMk f T b ↔
      (QuotientGroup.mk a : (relativePicardPresheaf f).obj T) = QuotientGroup.mk b := by
  unfold relativePicardAddPresheafMk relativePicardAddPresheaf
  exact Additive.ofMul.injective.eq_iff

/-- A line-bundle class pulled back from the base represents zero in the relative Picard
presheaf. -/
@[simp]
lemma relativePicardAddPresheafMk_pullback_fst (T : (Over S)ᵒᵖ)
    (b : LineBundleClass T.unop.left) :
    relativePicardAddPresheafMk f T
      (LineBundleClass.pullback (pullback.fst T.unop.hom f) b) = 0 :=
  (relativePicardAddPresheafMk_eq_zero_iff f T _).mpr ⟨b, LineBundleClass.pullbackHom_apply _ _⟩

/-- The **relative Picard fppf sheaf** of `f : X ⟶ S`, obtained by sheafifying the presheaf
`T ↦ Pic(X_T) / Pic(T)` on the fppf site of schemes over `S`.

This definition does not assert that the resulting sheaf is representable. -/
def relativePicardFppfSheaf : Sheaf (Scheme.fppfTopology.over S) AddCommGrpCat.{u + 1} :=
  (presheafToSheaf (Scheme.fppfTopology.over S) AddCommGrpCat.{u + 1}).obj
    (relativePicardAddPresheaf f)

/-- The relative Picard fppf sheaf is obtained by applying the fppf sheafification functor to
the additive relative Picard presheaf. -/
theorem relativePicardFppfSheaf_eq :
    relativePicardFppfSheaf f =
      (presheafToSheaf (Scheme.fppfTopology.over S) AddCommGrpCat.{u + 1}).obj
        (relativePicardAddPresheaf f) :=
  by rw [relativePicardFppfSheaf]

/-- The underlying presheaf of the relative Picard fppf sheaf is the sheafification of
`relativePicardPresheaf f`. -/
@[simp]
theorem relativePicardFppfSheaf_obj :
    (relativePicardFppfSheaf f).obj =
      sheafify (Scheme.fppfTopology.over S) (relativePicardAddPresheaf f) :=
  by rw [relativePicardFppfSheaf]

/-- Restriction of sections of the relative Picard fppf sheaf commutes with addition. -/
lemma relativePicardFppfSheaf_forget_map_add {T T' : (Over S)ᵒᵖ} (g : T ⟶ T')
    (a b : ((relativePicardFppfSheaf f).obj ⋙ forget AddCommGrpCat).obj T) :
    ((relativePicardFppfSheaf f).obj ⋙ forget AddCommGrpCat).map g (a + b) =
      ((relativePicardFppfSheaf f).obj ⋙ forget AddCommGrpCat).map g a +
        ((relativePicardFppfSheaf f).obj ⋙ forget AddCommGrpCat).map g b :=
  ((relativePicardFppfSheaf f).obj.map g).hom.map_add a b

/-- Restriction of sections of the relative Picard fppf sheaf commutes with subtraction. -/
lemma relativePicardFppfSheaf_forget_map_sub {T T' : (Over S)ᵒᵖ} (g : T ⟶ T')
    (a b : ((relativePicardFppfSheaf f).obj ⋙ forget AddCommGrpCat).obj T) :
    ((relativePicardFppfSheaf f).obj ⋙ forget AddCommGrpCat).map g (a - b) =
      ((relativePicardFppfSheaf f).obj ⋙ forget AddCommGrpCat).map g a -
        ((relativePicardFppfSheaf f).obj ⋙ forget AddCommGrpCat).map g b :=
  ((relativePicardFppfSheaf f).obj.map g).hom.map_sub a b

/-- Restriction of sections of the relative Picard fppf sheaf commutes with negation. -/
lemma relativePicardFppfSheaf_forget_map_neg {T T' : (Over S)ᵒᵖ} (g : T ⟶ T')
    (a : ((relativePicardFppfSheaf f).obj ⋙ forget AddCommGrpCat).obj T) :
    ((relativePicardFppfSheaf f).obj ⋙ forget AddCommGrpCat).map g (-a) =
      -((relativePicardFppfSheaf f).obj ⋙ forget AddCommGrpCat).map g a :=
  ((relativePicardFppfSheaf f).obj.map g).hom.map_neg a

/-- Restriction of sections of the relative Picard fppf sheaf commutes with integer multiples. -/
lemma relativePicardFppfSheaf_forget_map_zsmul {T T' : (Over S)ᵒᵖ} (g : T ⟶ T') (n : ℤ)
    (a : ((relativePicardFppfSheaf f).obj ⋙ forget AddCommGrpCat).obj T) :
    ((relativePicardFppfSheaf f).obj ⋙ forget AddCommGrpCat).map g (n • a) =
      n • ((relativePicardFppfSheaf f).obj ⋙ forget AddCommGrpCat).map g a :=
  ((relativePicardFppfSheaf f).obj.map g).hom.map_zsmul n a

/-- The canonical map from the relative Picard presheaf to its fppf sheafification. -/
def relativePicardToFppfSheaf :
    relativePicardAddPresheaf f ⟶ (relativePicardFppfSheaf f).obj :=
  (toSheafify (Scheme.fppfTopology.over S) (relativePicardAddPresheaf f) :
      relativePicardAddPresheaf f ⟶
        sheafify (Scheme.fppfTopology.over S) (relativePicardAddPresheaf f)) ≫
    eqToHom (relativePicardFppfSheaf_obj f).symm

/-- The canonical map to the relative Picard fppf sheaf is the unit of fppf sheafification. -/
theorem relativePicardToFppfSheaf_eq :
    relativePicardToFppfSheaf f =
      toSheafify (Scheme.fppfTopology.over S) (relativePicardAddPresheaf f) ≫
        eqToHom (relativePicardFppfSheaf_obj f).symm :=
  (rfl)

section IsIso

variable [IsIso (relativePicardToFppfSheaf f)]

/-- If the relative Picard presheaf is an fppf sheaf, that is, if the map to its sheafification is
an isomorphism, it agrees with its sheafification as a presheaf of sets. -/
def relativePicardGrpPresheafForgetIso : relativePicardGrpPresheaf f ⋙ forget GrpCat ≅
    (relativePicardFppfSheaf f).obj ⋙ forget AddCommGrpCat :=
  (relativePicardAddPresheafForgetIso f).symm ≪≫
    Functor.isoWhiskerRight (asIso (relativePicardToFppfSheaf f)) (forget AddCommGrpCat)

/-- `relativePicardGrpPresheafForgetIso` sends the relative Picard class of a line-bundle class to
the image in the fppf sheafification of the additive section it represents. -/
@[simp↓]
theorem relativePicardGrpPresheafForgetIso_hom_app_mk (T : (Over S)ᵒᵖ)
    (a : LineBundleClass (pullback T.unop.hom f)) :
    (relativePicardGrpPresheafForgetIso f).hom.app T
        (QuotientGroup.mk a : (relativePicardPresheaf f).obj T) =
      (relativePicardToFppfSheaf f).app T (relativePicardAddPresheafMk f T a) :=
  (rfl)

/-- The inverse of `relativePicardGrpPresheafForgetIso` sends a section of the fppf sheaf to the
relative Picard class whose image in the sheafification is that section. -/
theorem relativePicardToFppfSheaf_app_relativePicardGrpPresheafForgetIso_inv_app
    (T : (Over S)ᵒᵖ) (x : ((relativePicardFppfSheaf f).obj ⋙ forget AddCommGrpCat).obj T) :
    (relativePicardToFppfSheaf f).app T ((relativePicardAddPresheafForgetIso f).inv.app T
      ((relativePicardGrpPresheafForgetIso f).inv.app T x)) = x := by
  simp [relativePicardGrpPresheafForgetIso]

/-- If the relative Picard presheaf is an fppf sheaf, its underlying presheaf of sets is a sheaf for
the Zariski topology. -/
theorem isSheaf_zariskiTopology_relativePicardGrpPresheaf :
    Presheaf.IsSheaf (Scheme.zariskiTopology.over S)
      (relativePicardGrpPresheaf f ⋙ forget GrpCat) := by
  have h := (Presheaf.isSheaf_of_iso_iff (relativePicardGrpPresheafForgetIso f)).2
    ((Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget AddCommGrpCat)).1
      (relativePicardFppfSheaf f).property)
  exact (isSheaf_iff_isSheaf_of_type _ _).2 (Presieve.isSheaf_of_le _
    (GrothendieckTopology.over_mono Scheme.zariskiTopology_le_fppfTopology _)
    ((isSheaf_iff_isSheaf_of_type _ _).1 h))

end IsIso

/-- The canonical map to the relative Picard fppf sheaf at `T`, as an additive group
homomorphism out of `T ↦ Pic(X_T) / Pic(T)` written additively. -/
private def relativePicardToFppfSheafOfMulAddHom (T : (Over S)ᵒᵖ) :
    Additive ((relativePicardPresheaf f).obj T) →+ (relativePicardFppfSheaf f).obj.obj T :=
  ((eqToHom (relativePicardAddPresheaf_eq f).symm ≫ relativePicardToFppfSheaf f).app T).hom

/-- The image in the relative Picard fppf sheaf of a section of `T ↦ Pic(X_T) / Pic(T)` written
multiplicatively. -/
private def relativePicardToFppfSheafOfMulApp (T : (Over S)ᵒᵖ)
    (c : (relativePicardPresheaf f).obj T) : (relativePicardFppfSheaf f).obj.obj T :=
  relativePicardToFppfSheafOfMulAddHom f T (Additive.ofMul c)

private lemma relativePicardToFppfSheafOfMulApp_mk (T : (Over S)ᵒᵖ)
    (a : LineBundleClass (pullback T.unop.hom f)) :
    relativePicardToFppfSheafOfMulApp f T (QuotientGroup.mk a) =
      (relativePicardToFppfSheaf f).app T (relativePicardAddPresheafMk f T a) := by
  rw [relativePicardAddPresheafMk_eq]
  -- After unfolding the private definition, both sides are the same sheafification image.
  rfl

/-- The canonical map to the relative Picard fppf sheaf, on the relative Picard presheaf
`T ↦ Pic(X_T) / Pic(T)` written multiplicatively. -/
def relativePicardToFppfSheafOfMul :
    relativePicardPresheaf f ⋙ forget CommGrpCat ⟶
      (relativePicardFppfSheaf f).obj ⋙ forget AddCommGrpCat where
  app T := TypeCat.ofHom (relativePicardToFppfSheafOfMulApp f T)
  naturality T T' φ := by
    ext c
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective c
    -- Expose the pointwise form hidden by the two forgetful-functor composites.
    change relativePicardToFppfSheafOfMulApp f T' ((relativePicardPresheaf f).map φ _) =
      (relativePicardFppfSheaf f).obj.map φ (relativePicardToFppfSheafOfMulApp f T _)
    rw [relativePicardPresheaf_map_mk, relativePicardToFppfSheafOfMulApp_mk,
      relativePicardToFppfSheafOfMulApp_mk, ← relativePicardAddPresheaf_map_mk]
    exact ConcreteCategory.congr_hom ((relativePicardToFppfSheaf f).naturality φ) _

/-- The canonical map from the multiplicative relative Picard presheaf commutes with
pullback of sections. -/
lemma relativePicardToFppfSheafOfMul_app_map {T U : (Over S)ᵒᵖ} (g : T ⟶ U)
    (x : (relativePicardPresheaf f).obj T) :
    (relativePicardToFppfSheafOfMul f).app U ((relativePicardPresheaf f).map g x) =
      (relativePicardFppfSheaf f).obj.map g ((relativePicardToFppfSheafOfMul f).app T x) := by
  -- The forgetful composites evaluate to the underlying group homomorphisms.
  exact NatTrans.naturality_apply (relativePicardToFppfSheafOfMul f) g x

/-- The canonical map from the multiplicative relative Picard presheaf at `T`, read on the group
`Pic(X_T) / Pic(T)`, is the bundled additive map applied to `Additive.ofMul`. -/
private lemma relativePicardToFppfSheafOfMul_app_eq_addHom {T : (Over S)ᵒᵖ}
    (c : (relativePicardPresheaf f).obj T) :
    ConcreteCategory.hom (C := Type (u + 1)) (X := ToType ((relativePicardPresheaf f).obj T))
        (Y := ToType ((relativePicardFppfSheaf f).obj.obj T))
        ((relativePicardToFppfSheafOfMul f).app T) c =
      relativePicardToFppfSheafOfMulAddHom f T (Additive.ofMul c) :=
  rfl

/-- The canonical map from the multiplicative relative Picard presheaf sends the class of a line
bundle to the sheafification image of the additive section it represents. -/
@[simp]
lemma relativePicardToFppfSheafOfMul_app_mk {T : (Over S)ᵒᵖ}
    (a : LineBundleClass (pullback T.unop.hom f)) :
    ConcreteCategory.hom (C := Type (u + 1)) (X := ToType ((relativePicardPresheaf f).obj T))
        (Y := ToType ((relativePicardFppfSheaf f).obj.obj T))
        ((relativePicardToFppfSheafOfMul f).app T) (QuotientGroup.mk a) =
      (relativePicardToFppfSheaf f).app T (relativePicardAddPresheafMk f T a) :=
  relativePicardToFppfSheafOfMulApp_mk f T a

/-- The canonical map from the multiplicative relative Picard presheaf sends the trivial class to
zero. -/
@[simp]
lemma relativePicardToFppfSheafOfMul_app_one {T : (Over S)ᵒᵖ} :
    ConcreteCategory.hom (C := Type (u + 1)) (X := ToType ((relativePicardPresheaf f).obj T))
        (Y := ToType ((relativePicardFppfSheaf f).obj.obj T))
        ((relativePicardToFppfSheafOfMul f).app T) 1 = 0 := by
  rw [relativePicardToFppfSheafOfMul_app_eq_addHom, ofMul_one, map_zero]

/-- The canonical map from the multiplicative relative Picard presheaf turns products into
sums. -/
@[simp]
lemma relativePicardToFppfSheafOfMul_app_mul {T : (Over S)ᵒᵖ}
    (c d : (relativePicardPresheaf f).obj T) :
    ConcreteCategory.hom (C := Type (u + 1)) (X := ToType ((relativePicardPresheaf f).obj T))
        (Y := ToType ((relativePicardFppfSheaf f).obj.obj T))
        ((relativePicardToFppfSheafOfMul f).app T) (c * d) =
      (relativePicardToFppfSheafOfMul f).app T c + (relativePicardToFppfSheafOfMul f).app T d := by
  rw [relativePicardToFppfSheafOfMul_app_eq_addHom, ofMul_mul, map_add]
  exact congrArg₂ (· + ·) (relativePicardToFppfSheafOfMul_app_eq_addHom f c).symm
    (relativePicardToFppfSheafOfMul_app_eq_addHom f d).symm

/-- The canonical map from the multiplicative relative Picard presheaf turns powers into
multiples. -/
@[simp]
lemma relativePicardToFppfSheafOfMul_app_pow {T : (Over S)ᵒᵖ}
    (c : (relativePicardPresheaf f).obj T) (n : ℕ) :
    ConcreteCategory.hom (C := Type (u + 1)) (X := ToType ((relativePicardPresheaf f).obj T))
        (Y := ToType ((relativePicardFppfSheaf f).obj.obj T))
        ((relativePicardToFppfSheafOfMul f).app T) (c ^ n) =
      n • (relativePicardToFppfSheafOfMul f).app T c := by
  rw [relativePicardToFppfSheafOfMul_app_eq_addHom, ofMul_pow, map_nsmul]
  exact congrArg (n • ·) (relativePicardToFppfSheafOfMul_app_eq_addHom f c).symm

/-- The canonical map from the multiplicative relative Picard presheaf turns inverses into
negatives. -/
@[simp]
lemma relativePicardToFppfSheafOfMul_app_inv {T : (Over S)ᵒᵖ}
    (c : (relativePicardPresheaf f).obj T) :
    ConcreteCategory.hom (C := Type (u + 1)) (X := ToType ((relativePicardPresheaf f).obj T))
        (Y := ToType ((relativePicardFppfSheaf f).obj.obj T))
        ((relativePicardToFppfSheafOfMul f).app T) c⁻¹ =
      -(relativePicardToFppfSheafOfMul f).app T c := by
  rw [relativePicardToFppfSheafOfMul_app_eq_addHom, ofMul_inv, map_neg]
  exact congrArg (-·) (relativePicardToFppfSheafOfMul_app_eq_addHom f c).symm

/-- The canonical map from the multiplicative relative Picard presheaf turns quotients into
differences. -/
@[simp]
lemma relativePicardToFppfSheafOfMul_app_div {T : (Over S)ᵒᵖ}
    (c d : (relativePicardPresheaf f).obj T) :
    ConcreteCategory.hom (C := Type (u + 1)) (X := ToType ((relativePicardPresheaf f).obj T))
        (Y := ToType ((relativePicardFppfSheaf f).obj.obj T))
        ((relativePicardToFppfSheafOfMul f).app T) (c / d) =
      (relativePicardToFppfSheafOfMul f).app T c - (relativePicardToFppfSheafOfMul f).app T d := by
  rw [relativePicardToFppfSheafOfMul_app_eq_addHom, ofMul_div, map_sub]
  exact congrArg₂ (· - ·) (relativePicardToFppfSheafOfMul_app_eq_addHom f c).symm
    (relativePicardToFppfSheafOfMul_app_eq_addHom f d).symm

/-- Two sections of `T ↦ Pic(X_T) / Pic(T)` with the same image in the relative Picard fppf sheaf
agree fppf-locally. -/
instance isLocallyInjective_relativePicardToFppfSheaf :
    Presheaf.IsLocallyInjective (Scheme.fppfTopology.over S) (relativePicardToFppfSheaf f) := by
  rw [relativePicardToFppfSheaf_eq]
  infer_instance

/-- Two relative Picard classes have the same image in the fppf sheafification exactly when
they agree fppf locally on the test scheme. -/
theorem relativePicardToFppfSheaf_app_eq_iff_equalizerSieve_mem {T : Over S}
    (a b : (relativePicardAddPresheaf f).obj (op T)) :
    (relativePicardToFppfSheaf f).app (op T) a =
        (relativePicardToFppfSheaf f).app (op T) b ↔
      Presheaf.equalizerSieve a b ∈ Scheme.fppfTopology.over S T :=
  Presheaf.app_eq_iff_equalizerSieve_mem (Scheme.fppfTopology.over S)
    (relativePicardToFppfSheaf f)
    ((relativePicardFppfSheaf f).isSheaf_obj_comp (forget AddCommGrpCat)).isSeparated a b

/-- Relative Picard classes with the same image in the fppf sheaf agree on a covering sieve
of the test scheme. -/
theorem exists_covering_of_relativePicardToFppfSheafOfMul_app_eq {T : Over S}
    {x y : (relativePicardPresheaf f).obj (op T)}
    (h : (relativePicardToFppfSheafOfMul f).app (op T) x =
      (relativePicardToFppfSheafOfMul f).app (op T) y) :
    ∃ R : Sieve T, R ∈ Scheme.fppfTopology.over S T ∧
      ∀ ⦃U : Over S⦄ (g : U ⟶ T), R g →
        (relativePicardPresheaf f).map g.op x = (relativePicardPresheaf f).map g.op y := by
  obtain ⟨L, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨M, rfl⟩ := QuotientGroup.mk_surjective y
  rw [relativePicardToFppfSheafOfMul_app_mk, relativePicardToFppfSheafOfMul_app_mk,
    relativePicardToFppfSheaf_app_eq_iff_equalizerSieve_mem] at h
  refine ⟨_, h, fun U g hg ↦ ?_⟩
  rw [relativePicardPresheaf_map_mk, relativePicardPresheaf_map_mk]
  rwa [Presheaf.equalizerSieve_apply, relativePicardAddPresheaf_map_mk,
    relativePicardAddPresheaf_map_mk, relativePicardAddPresheafMk_eq_iff] at hg

/-- Every section of the relative Picard fppf sheaf is fppf-locally represented by a section
of the relative Picard presheaf. -/
instance isLocallySurjective_relativePicardToFppfSheaf :
    Presheaf.IsLocallySurjective (Scheme.fppfTopology.over S) (relativePicardToFppfSheaf f) := by
  rw [relativePicardToFppfSheaf_eq]
  infer_instance

/-- Every section of the relative Picard fppf sheaf over `T` is represented by a line bundle over
each member of some fppf cover of `T`. -/
theorem exists_fppfCover_relativePicardToFppfSheaf_app_eq_map
    {T : Over S} (σ : (relativePicardFppfSheaf f).obj.obj (op T)) :
    ∃ 𝒰 : Scheme.Cover.{u} Scheme.fppfPrecoverage T.left, ∀ i,
      ∃ a : LineBundleClass (pullback (𝒰.f i ≫ T.hom) f),
        (relativePicardToFppfSheaf f).app (op (Over.mk (𝒰.f i ≫ T.hom)))
            (relativePicardAddPresheafMk f (op (Over.mk (𝒰.f i ≫ T.hom))) a) =
          (relativePicardFppfSheaf f).obj.map
            (Over.homMk (𝒰.f i) : Over.mk (𝒰.f i ≫ T.hom) ⟶ T).op σ := by
  have h := Presheaf.imageSieve_mem (Scheme.fppfTopology.over S) (relativePicardToFppfSheaf f) σ
  rw [GrothendieckTopology.mem_over_iff] at h
  obtain ⟨𝒰, h𝒰⟩ := Scheme.exists_cover_of_mem_grothendieckTopology
    (P := @Flat ⊓ @LocallyOfFinitePresentation) h
  refine ⟨𝒰, fun i ↦ ?_⟩
  have hi := h𝒰 _ _ (.mk i)
  rw [Sieve.overEquiv_iff] at hi
  obtain ⟨b, hb⟩ := hi
  obtain ⟨a, rfl⟩ := relativePicardAddPresheafMk_surjective f _ b
  exact ⟨a, hb⟩

/-- A Picard sheaf section pulls back to a line-bundle representative along an open map
whose image contains the given point. -/
theorem exists_relativePicardToFppfSheaf_app_eq_map_and_mem_range {T : Over S}
    (σ : (relativePicardFppfSheaf f).obj.obj (op T)) (t : T.left) :
    ∃ (U : Over S) (g : U ⟶ T), IsOpenMap g.left ∧ t ∈ Set.range g.left ∧
      ∃ a : LineBundleClass (pullback U.hom f),
        (relativePicardToFppfSheaf f).app (op U) (relativePicardAddPresheafMk f (op U) a) =
          (relativePicardFppfSheaf f).obj.map g.op σ := by
  obtain ⟨𝒰, h𝒰⟩ := exists_fppfCover_relativePicardToFppfSheaf_app_eq_map f σ
  obtain ⟨i, ht⟩ := 𝒰.exists_eq t
  have : Flat (𝒰.f i) := (𝒰.map_prop i).1
  have : LocallyOfFinitePresentation (𝒰.f i) := (𝒰.map_prop i).2
  exact ⟨Over.mk (𝒰.f i ≫ T.hom), Over.homMk (𝒰.f i), (𝒰.f i).isOpenMap, ht, h𝒰 i⟩

/-- Restricting a represented Picard sheaf section pulls back its line-bundle class. -/
@[simp]
theorem relativePicardFppfSheaf_map_toFppfSheaf_mk {T U : Over S} (g : U ⟶ T)
    (a : LineBundleClass (pullback T.hom f)) :
    (relativePicardFppfSheaf f).obj.map g.op
        ((relativePicardToFppfSheaf f).app (op T) (relativePicardAddPresheafMk f (op T) a)) =
      (relativePicardToFppfSheaf f).app (op U) (relativePicardAddPresheafMk f (op U)
        (LineBundleClass.pullback ((Over.pullback f).map g).left a)) := by
  rw [← NatTrans.naturality_apply, relativePicardAddPresheaf_map_mk, Quiver.Hom.unop_op]

/-- If the test scheme has trivial Picard group and the sheafification map is bijective there,
line-bundle classes on the base change identify with sections of the relative Picard sheaf. -/
def lineBundleClassPicardFppfAddEquivOfBijective (T : Over S)
    [Subsingleton (LineBundleClass T.left)]
    (h : Function.Bijective ((relativePicardToFppfSheaf f).app (op T))) :
    Additive (LineBundleClass (pullback T.hom f)) ≃+ (relativePicardFppfSheaf f).obj.obj (op T) :=
  ((relativePicardPresheafObjMulEquiv f (op T)).symm.toAdditive).trans
    ((((eqToIso (relativePicardAddPresheaf_eq f).symm).app (op T)).addCommGroupIsoToAddEquiv).trans
      (AddEquiv.ofBijective ((relativePicardToFppfSheaf f).app (op T)).hom h))

/-- The comparison sends a line-bundle class to the Picard sheaf section it represents. -/
@[simp]
theorem lineBundleClassPicardFppfAddEquivOfBijective_apply (T : Over S)
    [Subsingleton (LineBundleClass T.left)]
    (h : Function.Bijective ((relativePicardToFppfSheaf f).app (op T)))
    (a : Additive (LineBundleClass (pullback T.hom f))) :
    lineBundleClassPicardFppfAddEquivOfBijective f T h a =
      (relativePicardToFppfSheaf f).app (op T) (relativePicardAddPresheafMk f (op T) a.toMul) := by
  let e₁ : Additive (LineBundleClass (pullback T.hom f)) ≃+
      (relativePicardPresheaf f ⋙ CommGrpCat.toAddCommGrp).obj (op T) :=
    (relativePicardPresheafObjMulEquiv f (op T)).symm.toAdditive
  let e₂ := ((eqToIso (relativePicardAddPresheaf_eq f).symm).app (op T)).addCommGroupIsoToAddEquiv
  -- The tagged group in `e₁` is the value of the additive presheaf before transport.
  change (e₁.trans (e₂.trans (AddEquiv.ofBijective ((relativePicardToFppfSheaf f).app
    (op T)).hom h))) a = _
  rw [AddEquiv.trans_apply, AddEquiv.trans_apply, AddEquiv.ofBijective_apply,
    relativePicardAddPresheafMk_eq]
  -- The type tag writes the multiplicative equivalence additively, and the isomorphism
  -- of additive groups acts by its underlying homomorphism.
  exact congrArg
    (fun b : (relativePicardPresheaf f).obj (op T) ↦
      (relativePicardToFppfSheaf f).app (op T)
        ((eqToHom (relativePicardAddPresheaf_eq f).symm).app (op T) (.ofMul b)))
    (relativePicardPresheafObjMulEquiv_symm_apply f (op T) a.toMul)

/-- The inverse comparison recovers the line-bundle class representing a Picard section. -/
@[simp]
theorem lineBundleClassPicardFppfAddEquivOfBijective_symm_apply_toFppfSheaf_mk (T : Over S)
    [Subsingleton (LineBundleClass T.left)]
    (h : Function.Bijective ((relativePicardToFppfSheaf f).app (op T)))
    (q : LineBundleClass (pullback T.hom f)) :
    (lineBundleClassPicardFppfAddEquivOfBijective f T h).symm
      ((relativePicardToFppfSheaf f).app (op T) (relativePicardAddPresheafMk f (op T) q)) =
        .ofMul q := by
  apply (lineBundleClassPicardFppfAddEquivOfBijective f T h).injective
  rw [AddEquiv.apply_symm_apply, lineBundleClassPicardFppfAddEquivOfBijective_apply, toMul_ofMul]

/-- Under the line-bundle comparison, restricting Picard sections is pullback. -/
theorem map_lineBundleClassPicardFppfAddEquivOfBijective {T U : Over S} (i : U ⟶ T)
    [Subsingleton (LineBundleClass T.left)] [Subsingleton (LineBundleClass U.left)]
    (hT : Function.Bijective ((relativePicardToFppfSheaf f).app (op T)))
    (hU : Function.Bijective ((relativePicardToFppfSheaf f).app (op U)))
    (a : Additive (LineBundleClass (pullback T.hom f))) :
    ((relativePicardFppfSheaf f).obj.map i.op).hom
        (lineBundleClassPicardFppfAddEquivOfBijective f T hT a) =
      lineBundleClassPicardFppfAddEquivOfBijective f U hU
        ((LineBundleClass.pullbackHom ((Over.pullback f).map i).left).toAdditive a) := by
  rw [lineBundleClassPicardFppfAddEquivOfBijective_apply,
    lineBundleClassPicardFppfAddEquivOfBijective_apply]
  have h : ((LineBundleClass.pullbackHom ((Over.pullback f).map i).left).toAdditive a).toMul =
      LineBundleClass.pullback ((Over.pullback f).map i).left a.toMul :=
    LineBundleClass.pullbackHom_apply _ _
  rw [h]
  exact relativePicardFppfSheaf_map_toFppfSheaf_mk f i a.toMul

/-- **Universal property of the relative Picard fppf sheaf.** Maps from the sheafification to an
fppf sheaf `F` are naturally equivalent to maps from the relative Picard presheaf to the
underlying presheaf of `F`. -/
def relativePicardFppfSheafHomEquiv
    (F : Sheaf (Scheme.fppfTopology.over S) AddCommGrpCat.{u + 1}) :
    (relativePicardFppfSheaf f ⟶ F) ≃ (relativePicardAddPresheaf f ⟶ F.obj) :=
  (Iso.homCongr (eqToIso (relativePicardFppfSheaf_eq f)) (Iso.refl F)).trans <|
    (sheafificationAdjunction (Scheme.fppfTopology.over S) AddCommGrpCat.{u + 1}).homEquiv
      (relativePicardAddPresheaf f) F

/-- The universal-property equivalence restricts a sheaf morphism along the canonical map from
the relative Picard presheaf. -/
@[simp]
theorem relativePicardFppfSheafHomEquiv_apply
    (F : Sheaf (Scheme.fppfTopology.over S) AddCommGrpCat.{u + 1})
    (g : relativePicardFppfSheaf f ⟶ F) :
    relativePicardFppfSheafHomEquiv f F g = relativePicardToFppfSheaf f ≫ g.hom :=
  by
    rw [relativePicardFppfSheafHomEquiv]
    dsimp only [Equiv.trans_apply, Iso.homCongr_apply]
    rw [Adjunction.homEquiv_unit]
    simp [relativePicardToFppfSheaf, Category.assoc]

end

open Opposite in
/-- A field-valued section of the relative Picard fppf sheaf is represented by a line
bundle after a finite extension of the field. -/
theorem exists_isFinite_relativePicardToFppfSheaf_app_eq {k : Type u} [Field k]
    {X S : Scheme.{u}} (f : X ⟶ S) (g : Spec (.of k) ⟶ S)
    (s : (relativePicardFppfSheaf f).obj.obj (op (Over.mk g))) :
    ∃ (K : Type u) (_ : Field K) (e : Spec (.of K) ⟶ Spec (.of k)) (_ : IsFinite e)
      (a : LineBundleClass (pullback (e ≫ g) f)),
      (relativePicardToFppfSheaf f).app (op (Over.mk (e ≫ g)))
        (relativePicardAddPresheafMk f (op (Over.mk (e ≫ g))) a) =
          (relativePicardFppfSheaf f).obj.map
            (Over.homMk e : Over.mk (e ≫ g) ⟶ Over.mk g).op s := by
  have hl : Presheaf.IsLocallySurjective (Scheme.fppfTopology.over S)
    (relativePicardToFppfSheaf f) := inferInstance
  obtain ⟨K, _, _, _, c, hc⟩ :=
    Scheme.exists_finite_extension_of_mem_fppfTopology_over k g (hl.imageSieve_mem s)
  obtain ⟨a, rfl⟩ := relativePicardAddPresheafMk_surjective f _ c
  exact ⟨K, inferInstance, Spec.map (CommRingCat.ofHom (algebraMap k K)),
    (IsFinite.SpecMap_iff _).2 (RingHom.finite_algebraMap.2 inferInstance), a, hc⟩

end TauCeti.AlgebraicGeometry
