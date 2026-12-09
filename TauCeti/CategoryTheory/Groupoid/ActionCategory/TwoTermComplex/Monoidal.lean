/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Groupoid.ActionCategory.TwoTermComplex.Basic
public import TauCeti.CategoryTheory.Monoidal.PicardGroupoid
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
import Mathlib.Tactic.Abel

/-!
# The Picard structure on the quotient groupoid of a two-term complex

For a homomorphism `d : A →+ B` of abelian groups, addition of objects and arrow labels
makes the quotient groupoid `[B/A]` a symmetric monoidal groupoid. Its associator, unitors
and braiding have label zero. The self-braiding is the identity, so this is strictly
commutative in Deligne's sense. Negation of an object supplies a tensor inverse.

This is the sectionwise Picard structure underlying the stack `h¹/h⁰` of a two-term
complex of abelian sheaves. Chain maps preserve this structure, and chain homotopies
give monoidal natural isomorphisms.

## References

* P. Deligne, *La formule de dualité globale*, SGA 4, Exposé XVIII, §1.4.
* K. Behrend and B. Fantechi, *The intrinsic normal cone*, Invent. Math. 128 (1997), §2.
-/

public section

open CategoryTheory MonoidalCategory

namespace AddMonoidHom.QuotientGroupoid

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B] (d : A →+ B)

/-- Addition of objects and labels, with zero-labelled coherence isomorphisms. -/
instance monoidalCategoryStruct : MonoidalCategoryStruct d.QuotientGroupoid where
  tensorObj X Y := objEquiv d ((objEquiv d).symm X + (objEquiv d).symm Y)
  whiskerLeft X _ _ f := homMk (label f) (by
    simp only [Equiv.symm_apply_apply]
    have := apply_label_add f
    calc
      _ = (objEquiv d).symm X + (d (label f) + (objEquiv d).symm _) := by abel
      _ = _ := congrArg ((objEquiv d).symm X + ·) this)
  whiskerRight f Y := homMk (label f) (by
    simp only [Equiv.symm_apply_apply]
    rw [← add_assoc, apply_label_add])
  tensorUnit := objEquiv d 0
  associator X Y Z := eqToIso (by simp [add_assoc])
  leftUnitor X := eqToIso (by simp)
  rightUnitor X := eqToIso (by simp)

/-- The coordinate of a tensor product is the sum of its coordinates. -/
@[simp]
lemma objEquiv_symm_tensorObj (X Y : d.QuotientGroupoid) :
    (objEquiv d).symm (X ⊗ Y) = (objEquiv d).symm X + (objEquiv d).symm Y :=
  (objEquiv d).symm_apply_apply _

/-- Tensoring objects represented by `x` and `y` represents `x + y`. -/
@[simp]
lemma tensorObj_objEquiv (x y : B) : objEquiv d x ⊗ objEquiv d y = objEquiv d (x + y) := by
  simp [MonoidalCategory.tensorObj, MonoidalCategoryStruct.tensorObj]

/-- The tensor unit is represented by zero. -/
@[simp]
lemma tensorUnit_eq : 𝟙_ d.QuotientGroupoid = objEquiv d 0 := (rfl)

variable {d}

/-- Left whiskering preserves arrow labels. -/
@[simp]
lemma label_whiskerLeft (X : d.QuotientGroupoid) {Y Z : d.QuotientGroupoid} (f : Y ⟶ Z) :
    label (X ◁ f) = label f := by
  simp [MonoidalCategory.whiskerLeft]

/-- Right whiskering preserves arrow labels. -/
@[simp]
lemma label_whiskerRight {X Y : d.QuotientGroupoid} (f : X ⟶ Y) (Z : d.QuotientGroupoid) :
    label (f ▷ Z) = label f := by
  simp [MonoidalCategory.whiskerRight]

/-- Tensoring arrows adds their labels. -/
@[simp]
lemma label_tensorHom {X Y X' Y' : d.QuotientGroupoid} (f : X ⟶ Y) (g : X' ⟶ Y') :
    label (f ⊗ₘ g) = label f + label g := by
  simp [MonoidalCategory.tensorHom, MonoidalCategoryStruct.tensorHom]

/-- The associator has label zero. -/
@[simp]
lemma label_associator_hom (X Y Z : d.QuotientGroupoid) : label (α_ X Y Z).hom = 0 := by
  simp [MonoidalCategory.associator]

/-- The inverse associator has label zero. -/
@[simp]
lemma label_associator_inv (X Y Z : d.QuotientGroupoid) : label (α_ X Y Z).inv = 0 := by
  simp [MonoidalCategory.associator]

/-- The left unitor has label zero. -/
@[simp]
lemma label_leftUnitor_hom (X : d.QuotientGroupoid) : label (λ_ X).hom = 0 := by
  simp [MonoidalCategory.leftUnitor]

/-- The right unitor has label zero. -/
@[simp]
lemma label_rightUnitor_hom (X : d.QuotientGroupoid) : label (ρ_ X).hom = 0 := by
  simp [MonoidalCategory.rightUnitor]

/-- The inverse left unitor has label zero. -/
@[simp]
lemma label_leftUnitor_inv (X : d.QuotientGroupoid) : label (λ_ X).inv = 0 := by
  simp [MonoidalCategory.leftUnitor]

/-- The inverse right unitor has label zero. -/
@[simp]
lemma label_rightUnitor_inv (X : d.QuotientGroupoid) : label (ρ_ X).inv = 0 := by
  simp [MonoidalCategory.rightUnitor]

variable (d)

/-- The tensor product on the quotient groupoid adds objects and arrow labels. -/
instance monoidalCategory : MonoidalCategory d.QuotientGroupoid where
  tensorHom_def _ _ := by apply hom_ext; simp
  id_tensorHom_id _ _ := by apply hom_ext; simp
  tensorHom_comp_tensorHom _ _ _ _ := by apply hom_ext; simp [add_add_add_comm]
  whiskerLeft_id _ _ := by apply hom_ext; simp
  id_whiskerRight _ _ := by apply hom_ext; simp
  associator_naturality _ _ _ := by apply hom_ext; simp [add_assoc]
  leftUnitor_naturality _ := by apply hom_ext; simp
  rightUnitor_naturality _ := by apply hom_ext; simp
  pentagon _ _ _ _ := by apply hom_ext; simp
  triangle _ _ := by apply hom_ext; simp

/-- The symmetry of addition gives the zero-labelled braiding. -/
instance symmetricCategory : SymmetricCategory d.QuotientGroupoid where
  braiding X Y := eqToIso ((objEquiv d).symm.injective (by simp [add_comm]))
  braiding_naturality_right := by intros; apply hom_ext; simp
  braiding_naturality_left := by intros; apply hom_ext; simp
  hexagon_forward _ _ _ := by apply hom_ext; simp
  hexagon_reverse _ _ _ := by apply hom_ext; simp
  symmetry _ _ := by apply hom_ext; simp

variable {d}

/-- The braiding has label zero. -/
@[simp]
lemma label_braiding_hom (X Y : d.QuotientGroupoid) : label (β_ X Y).hom = 0 := by
  simp [BraidedCategory.braiding]

/-- The inverse braiding has label zero. -/
@[simp]
lemma label_braiding_inv (X Y : d.QuotientGroupoid) : label (β_ X Y).inv = 0 := by
  simp [BraidedCategory.braiding]

/-- The self-braiding is the identity: the Picard groupoid is strictly commutative. -/
@[simp]
lemma braiding_self (X : d.QuotientGroupoid) : (β_ X X).hom = 𝟙 (X ⊗ X) := by
  apply hom_ext
  simp

variable (d)

/-- Every object has a tensor inverse, represented by the negative of its coordinate in `B`. -/
instance picardGroupoid : TauCeti.PicardGroupoid d.QuotientGroupoid where
  exists_tensor_iso_unit X :=
    ⟨objEquiv d (- (objEquiv d).symm X), ⟨eqToIso (by
      apply (objEquiv d).symm.injective
      simp)⟩⟩

section Map

variable {d}

variable {A' B' : Type*} [AddCommGroup A'] [AddCommGroup B']
  {d' : A' →+ B'}
  (f₀ : A →+ A') (f₁ : B →+ B') (h : f₁.comp d = d'.comp f₀)

/-- A chain map preserves addition on the quotient groupoids. The unit comparison and
tensorator are the zero-labelled arrows expressing `f₁ 0 = 0` and additivity of `f₁`. -/
instance mapMonoidal : (map f₀ f₁ h).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := eqToIso ((objEquiv d').symm.injective (by simp))
      μIso X Y := eqToIso ((objEquiv d').symm.injective (by simp))
      μIso_hom_natural_left := by intros; apply hom_ext; simp
      μIso_hom_natural_right := by intros; apply hom_ext; simp
      associativity := by intros; apply hom_ext; simp
      left_unitality := by intros; apply hom_ext; simp
      right_unitality := by intros; apply hom_ext; simp }

/-- The unit comparison of a chain map has label zero. -/
@[simp]
lemma label_map_ε : label (Functor.LaxMonoidal.ε (map f₀ f₁ h)) = 0 := by
  simp [Functor.LaxMonoidal.ε]

/-- The tensorator of a chain map has label zero. -/
@[simp]
lemma label_map_μ (X Y : d.QuotientGroupoid) :
    label (Functor.LaxMonoidal.μ (map f₀ f₁ h) X Y) = 0 := by
  simp [Functor.LaxMonoidal.μ]

/-- The oplax unit comparison of a chain map has label zero. -/
@[simp]
lemma label_map_η : label (Functor.OplaxMonoidal.η (map f₀ f₁ h)) = 0 := by
  simp [Functor.OplaxMonoidal.η]

/-- The oplax tensorator of a chain map has label zero. -/
@[simp]
lemma label_map_δ (X Y : d.QuotientGroupoid) :
    label (Functor.OplaxMonoidal.δ (map f₀ f₁ h) X Y) = 0 := by
  simp [Functor.OplaxMonoidal.δ]

/-- A chain map preserves the symmetry as well as the tensor product. -/
instance mapBraided : (map f₀ f₁ h).Braided where
  braided X Y := by apply hom_ext; simp

variable {f₀ f₁} {g₀ : A →+ A'} {g₁ : B →+ B'}

/-- The natural isomorphism induced by a chain homotopy is monoidal: its component
at a sum has label `-s (x + y) = -s x + -s y`. -/
instance mapIsoOfHomotopy_isMonoidal (hg : g₁.comp d = d'.comp g₀) (s : B →+ A')
    (h₀ : f₀ - g₀ = s.comp d) (h₁ : f₁ - g₁ = d'.comp s) :
    NatTrans.IsMonoidal (mapIsoOfHomotopy h hg s h₀ h₁).hom where
  unit := by apply hom_ext; simp
  tensor X Y := by apply hom_ext; simp [add_comm]

end Map

variable (d : A →+ B)

/-- The group of isomorphism classes of the Picard groupoid `[B/A]` is the cokernel
`B ⧸ range d`, with tensor product corresponding to addition. -/
noncomputable def pi0MulEquiv :
    TauCeti.PicardGroupoid.pi0 d.QuotientGroupoid ≃* Multiplicative (B ⧸ d.range) where
  toEquiv := (isomorphismClassesEquiv d).trans Multiplicative.ofAdd
  map_mul' x y := by
    -- The skeleton is the quotient by isomorphism, so we use quotient induction.
    induction x using Quotient.inductionOn with | h X =>
      induction y using Quotient.inductionOn with | h Y =>
        obtain ⟨x, rfl⟩ := (objEquiv d).surjective X
        obtain ⟨y, rfl⟩ := (objEquiv d).surjective Y
        simp [← Skeleton.toSkeleton_tensorObj]

/-- The underlying equivalence is the cokernel comparison, read multiplicatively. -/
lemma toEquiv_pi0MulEquiv :
    (pi0MulEquiv d).toEquiv = (isomorphismClassesEquiv d).trans Multiplicative.ofAdd := by
  rfl

/-- The cokernel comparison sends the class of `x` to its residue class. -/
@[simp]
lemma pi0MulEquiv_toSkeleton (x : B) :
    pi0MulEquiv d (toSkeleton (objEquiv d x)) = Multiplicative.ofAdd (x : B ⧸ d.range) := by
  change Multiplicative.ofAdd (isomorphismClassesEquiv d (toSkeleton (objEquiv d x))) = _
  -- `toSkeleton` abbreviates the quotient class used by `isomorphismClassesEquiv_mk`.
  exact congrArg Multiplicative.ofAdd (isomorphismClassesEquiv_mk x)

/-- The inverse cokernel comparison sends a residue class to its object class. -/
@[simp]
lemma pi0MulEquiv_symm_ofAdd (x : B) :
    (pi0MulEquiv d).symm (Multiplicative.ofAdd (x : B ⧸ d.range)) =
      toSkeleton (objEquiv d x) := by
  apply (pi0MulEquiv d).injective
  simp

end AddMonoidHom.QuotientGroupoid
