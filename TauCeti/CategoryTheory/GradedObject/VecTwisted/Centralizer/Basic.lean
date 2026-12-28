/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.GradedObject.VecTwisted.Braided
public import TauCeti.CategoryTheory.GradedObject.VecTwisted.Homogeneous
public import TauCeti.CategoryTheory.GradedObject.VecTwisted.Simple
public import TauCeti.CategoryTheory.Monoidal.Braided.TransparentCenter
public import TauCeti.CategoryTheory.GradedObject.VecTwisted.Biproducts
public import TauCeti.CategoryTheory.Monoidal.SumOfUnits
import TauCeti.CategoryTheory.GradedObject.VecTwisted.UnitBiproducts
import TauCeti.LinearAlgebra.TensorProduct.Separation

/-!
# Subgroup centralizers of braided pointed categories

The double braiding on a tensor summand is the polarization of the quadratic form.
Subgroup support is closed under the unit and convolution tensor product.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15],
  §8.4 and Example 8.20.6.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory
open CategoryTheory.GradedObject.Monoidal

universe u

namespace TauCeti.GradedObject.AbelianCocycle

variable {R G : Type*} [CommMonoid R] [CommGroup G]

/-- The subgroup orthogonal to `H` for the double-braiding bicharacter. No isotropy
condition is imposed on `H`. -/
def orthogonalSubgroup (σ : AbelianCocycle (Additive G) R) (H : Subgroup G) :
    Subgroup G where
  carrier := {g | ∀ h ∈ H, σ.bicharacter (.ofMul g) (.ofMul h) = 1}
  one_mem' := by intro h _; simp
  mul_mem' {a b} ha hb h hh := by
    rw [ofMul_mul, AddChar.map_add_eq_mul, mul_apply, ha h hh, hb h hh,
      one_mul]
  inv_mem' {a} ha h hh := by
    rw [ofMul_inv, σ.bicharacter_comm, AddChar.map_neg_eq_inv,
      σ.bicharacter_comm, ha h hh, inv_one]

/-- Membership in the orthogonal subgroup is the scalar double-braiding condition. -/
@[simp]
theorem mem_orthogonalSubgroup (σ : AbelianCocycle (Additive G) R) (H : Subgroup G)
    (g : G) : g ∈ σ.orthogonalSubgroup H ↔
      ∀ h ∈ H, σ.bicharacter (.ofMul g) (.ofMul h) = 1 := Iff.rfl

/-- The trivial subgroup has every degree in its orthogonal subgroup. -/
@[simp]
theorem orthogonalSubgroup_bot (σ : AbelianCocycle (Additive G) R) :
    σ.orthogonalSubgroup (⊥ : Subgroup G) = ⊤ := by
  apply top_unique
  intro g _
  rw [mem_orthogonalSubgroup]
  intro h hh
  obtain rfl : h = 1 := Subgroup.mem_bot.mp hh
  simp

end TauCeti.GradedObject.AbelianCocycle

namespace TauCeti.VecTwisted

section Tensor

variable {k G : Type u} [CommRing k] [NoZeroDivisors k] [Monoid G] [DecidableEq G]
  {c : GradedObject.TwistingCocycle (Additive G) k}

/-- Nonzero homogeneous vectors have a nonzero tensor product also after inclusion
in their convolution component. -/
theorem tmul_ne_zero {X Y : VecTwisted k G c}
    {i j n : Additive G} (h : i + j = n) {x : X.obj i} {y : Y.obj j}
    (hx : x ≠ 0) (hy : y ≠ 0) : tmul X Y h x y ≠ 0 := by
  let := CategoryTheory.GradedObject.Monoidal.isSplitMono_ιTensorObj X.obj Y.obj i j n h
  rw [tmul_def]
  exact (map_ne_zero_iff _
    ((ModuleCat.mono_iff_injective (ιTensorObj X.obj Y.obj i j n h)).mp inferInstance)).2
      (TauCeti.tmul_ne_zero hx hy)

end Tensor

section CommMonoid

variable {k G : Type u} [CommRing k] [CommMonoid G] [DecidableEq G]
  (σ : GradedObject.AbelianCocycle (Additive G) k)

/-- The original braiding used by the monoid-level double-braiding comparisons. -/
local instance doubleBraidingAmbientBraiding :
    BraidedCategory (VecTwisted k G σ.toTwistingCocycle) := braidedCategory σ

/-- Trivial polarization on the two supports forces trivial double braiding over
any commutative ring, including zero components. -/
theorem doubleBraiding_eq_id_of_support (X Y : VecTwisted k G σ.toTwistingCocycle)
    (h : ∀ i ∈ X.obj.support, ∀ j ∈ Y.obj.support, σ.bicharacter i j = 1) :
    (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y) := by
  apply tensor_hom_ext
  intro i j n hij x y
  rw [id_hom_hom_apply]
  have hs := ι_braiding_hom_braiding_hom_hom X Y i j n hij
  have hs' : (((β_ X Y).hom ≫ (β_ Y X).hom).hom n).hom (tmul X Y hij x y) =
      (σ.bicharacter i j : k) • tmul X Y hij x y := by
    simpa only [tmul_def, ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_smul,
      LinearMap.smul_apply] using congr((($hs).hom) (x ⊗ₜ[k] y))
  rw [hs']
  by_cases hi : i ∈ X.obj.support
  · by_cases hj : j ∈ Y.obj.support
    · simp [h i hi j hj]
    · have hz := not_not.mp ((CategoryTheory.GradedObject.mem_support Y.obj j).not.1 hj)
      have := ModuleCat.isZero_iff_subsingleton.mp hz
      rw [Subsingleton.elim y 0]
      simp
  · have hz := not_not.mp ((CategoryTheory.GradedObject.mem_support X.obj i).not.1 hi)
    have := ModuleCat.isZero_iff_subsingleton.mp hz
    rw [Subsingleton.elim x 0]
    simp

/-- Every sum of units is transparent, regardless of the quadratic form on the radical or
the choice of associator: the transparent center contains the unit and is closed under finite
products and isomorphisms. -/
theorem transparentCenter_of_isSumOfUnits {X : VecTwisted k G σ.toTwistingCocycle}
    (hX : IsSumOfUnits X) : transparentCenter (VecTwisted k G σ.toTwistingCocycle) X := by
  obtain ⟨ι, _, ⟨e⟩⟩ := isSumOfUnits_iff.mp hX
  let P := transparentCenter (VecTwisted k G σ.toTwistingCocycle)
  exact P.prop_of_iso e.symm (P.prop_of_isLimit_fan (biproduct.isLimit _) fun _ ↦ P.prop_unit)

/-- If the double braiding of two graded lines is the identity, the bicharacter is one on
their degrees. This holds over every commutative ring. -/
theorem bicharacter_eq_one_of_doubleBraiding_delta {g h : G}
    (hgh : (β_ (delta (c := σ.toTwistingCocycle) g) (delta h)).hom ≫
      (β_ (delta h) (delta g)).hom = 𝟙 _) :
    σ.bicharacter (.ofMul g) (.ofMul h) = 1 := by
  let x := (deltaObjIso (c := σ.toTwistingCocycle) g _ rfl).inv.hom 1
  let y := (deltaObjIso (c := σ.toTwistingCocycle) h _ rfl).inv.hom 1
  have hs := ι_braiding_hom_braiding_hom_hom (delta (c := σ.toTwistingCocycle) g) (delta h)
    (.ofMul g) (.ofMul h) _ rfl
  have hs' : (((β_ (delta (c := σ.toTwistingCocycle) g) (delta h)).hom ≫
      (β_ (delta h) (delta g)).hom).hom (.ofMul g + .ofMul h)).hom
        ((ιTensorObj (delta (c := σ.toTwistingCocycle) g).obj (delta h).obj
          (.ofMul g) (.ofMul h) _ rfl).hom (x ⊗ₜ[k] y)) =
      (σ.bicharacter (.ofMul g) (.ofMul h) : k) •
        (ιTensorObj (delta (c := σ.toTwistingCocycle) g).obj (delta h).obj
          (.ofMul g) (.ofMul h) _ rfl).hom (x ⊗ₜ[k] y) := by
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_smul,
      LinearMap.smul_apply] using congr((($hs).hom) (x ⊗ₜ[k] y))
  rw [hgh, id_hom_hom_apply] at hs'
  have hl : (λ_ (ModuleCat.of k k)).hom.hom (1 ⊗ₜ[k] (1 : k)) = 1 := by
    simpa using ModuleCat.MonoidalCategory.leftUnitor_hom_apply (M := ModuleCat.of k k) (1 : k) 1
  have key : ((deltaTensorIso (c := σ.toTwistingCocycle) g h).hom.hom
      (.ofMul g + .ofMul h)).hom ((ιTensorObj (delta (c := σ.toTwistingCocycle) g).obj
        (delta h).obj (.ofMul g) (.ofMul h) _ rfl).hom (x ⊗ₜ[k] y)) =
      (deltaObjIso (c := σ.toTwistingCocycle) (g * h) _ rfl).inv.hom 1 := by
    simpa [-ι_deltaTensorIso_hom_hom, -ι_deltaTensorIso_hom_hom_assoc, x, y, hl] using
      congr(($(ι_deltaTensorIso_hom_hom (c := σ.toTwistingCocycle) g h)).hom (x ⊗ₜ[k] y))
  have h2 := congr((deltaObjIso (c := σ.toTwistingCocycle) (g * h) _ rfl).hom.hom
    (((deltaTensorIso (c := σ.toTwistingCocycle) g h).hom.hom (.ofMul g + .ofMul h)).hom $hs'))
  rw [map_smul, key, map_smul] at h2
  simp [-GradedObject.AbelianCocycle.bicharacter_apply_apply] at h2
  exact Units.ext h2.symm

end CommMonoid

section NoZeroDivisors

variable {k G : Type u} [CommRing k] [NoZeroDivisors k] [CommMonoid G] [DecidableEq G]
  (σ : GradedObject.AbelianCocycle (Additive G) k)

omit [NoZeroDivisors k] in
/-- The original braiding used by the domain-level double-braiding comparisons. -/
local instance doubleBraidingDomainBraiding :
    BraidedCategory (VecTwisted k G σ.toTwistingCocycle) := braidedCategory σ

/-- On arbitrary finite graded objects the double braiding is the identity exactly
when its bicharacter is one on every pair of nonzero components. -/
theorem doubleBraiding_eq_id_iff (X Y : VecTwisted k G σ.toTwistingCocycle) :
    (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y) ↔
      ∀ i ∈ X.obj.support, ∀ j ∈ Y.obj.support, σ.bicharacter i j = 1 := by
  refine ⟨fun h i hi j hj ↦ ?_, doubleBraiding_eq_id_of_support σ X Y⟩
  have hi' := (CategoryTheory.GradedObject.mem_support X.obj i).1 hi
  have hj' := (CategoryTheory.GradedObject.mem_support Y.obj j).1 hj
  rw [ModuleCat.isZero_iff_subsingleton, not_subsingleton_iff_nontrivial] at hi' hj'
  obtain ⟨x, hx⟩ := exists_ne (0 : X.obj i)
  obtain ⟨y, hy⟩ := exists_ne (0 : Y.obj j)
  have hs := ι_braiding_hom_braiding_hom_hom X Y i j (i + j) rfl
  have hs' : (((β_ X Y).hom ≫ (β_ Y X).hom).hom (i + j)).hom (tmul X Y rfl x y) =
      (σ.bicharacter i j : k) • tmul X Y rfl x y := by
    simpa only [tmul_def, ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_smul,
      LinearMap.smul_apply] using congr((($hs).hom) (x ⊗ₜ[k] y))
  rw [h, id_hom_hom_apply] at hs'
  exact Units.ext (smul_left_injective k (tmul_ne_zero rfl hx hy) (by simpa using hs'.symm))

end NoZeroDivisors

section Ring

variable {k G : Type u} [CommRing k] [CommGroup G] [DecidableEq G]
  (σ : GradedObject.AbelianCocycle (Additive G) k)

/-- The full subcategory property of objects supported in a subgroup. -/
@[expose]
def supported (H : Subgroup G) : ObjectProperty (VecTwisted k G σ.toTwistingCocycle) :=
  fun X ↦ ∀ g ∈ X.obj.support, g.toMul ∈ H

/-- Objects supported in a subgroup contain the unit and are closed under the tensor product,
so `supported σ H` is a monoidal object property and its full subcategory inherits the monoidal
structure of `VecTwisted`. -/
instance supported_isMonoidal (H : Subgroup G) : (supported σ H).IsMonoidal where
  prop_unit := by
    intro g hg
    have hg' := (CategoryTheory.GradedObject.mem_support
      (𝟙_ (VecTwisted k G σ.toTwistingCocycle)).obj g).1 hg
    by_cases h : g = 0
    · simp [h]
    · exact False.elim (hg' (isZero_tensorUnit_obj h))
  prop_tensor := by
    intro X Y hX hY g hg
    obtain ⟨⟨i, j⟩, ⟨hi, hj⟩, rfl⟩ :=
      CategoryTheory.GradedObject.support_tensorObj_subset X.obj Y.obj hg
    exact H.mul_mem (hX i hi) (hY j hj)

/-- The original braiding used by the ring-level support comparisons. -/
local instance supportAmbientBraiding :
    BraidedCategory (VecTwisted k G σ.toTwistingCocycle) := braidedCategory σ

omit [DecidableEq G] in
/-- Every graded object is supported in the whole grading group. -/
@[simp]
theorem supported_top : supported σ (⊤ : Subgroup G) = ⊤ := by
  ext X
  simp [supported]

omit [DecidableEq G] in
/-- The subgroup-support property is invariant under isomorphism. -/
instance supported_isClosedUnderIsomorphisms (H : Subgroup G) :
    (supported σ H).IsClosedUnderIsomorphisms where
  of_iso {X Y} e hX := by
    intro g hg
    have hs := CategoryTheory.GradedObject.support_eq_of_iso
      ((forget σ.toTwistingCocycle).mapIso e)
    exact hX g (hs.symm ▸ hg)

/-- The subgroup-supported full subcategory inherits the original braiding. -/
@[expose, instance_reducible]
def supportedBraidedCategory (H : Subgroup G) :
    BraidedCategory (supported σ H).FullSubcategory := inferInstance

/-- A graded line is supported in `H` precisely when its degree belongs to `H`. -/
@[simp]
theorem supported_delta [Nontrivial k] (H : Subgroup G) (g : G) :
    supported σ H (delta g) ↔ g ∈ H := by
  simp [supported, support_delta]

/-- A graded line is transparent exactly when its degree lies in the radical. This holds over
every commutative ring: transparency is tested against every graded line. -/
@[simp]
theorem transparentCenter_delta (g : G) :
    transparentCenter (VecTwisted k G σ.toTwistingCocycle) (delta g) ↔
      g ∈ σ.orthogonalSubgroup ⊤ := by
  rw [transparentCenter_iff]
  refine ⟨fun h h' _ ↦ bicharacter_eq_one_of_doubleBraiding_delta σ (h (delta h')), fun hg Y ↦ ?_⟩
  apply doubleBraiding_eq_id_of_support
  intro i hi j _
  by_cases hig : i = .ofMul g
  · subst i
    exact hg j.toMul trivial
  · exact False.elim ((CategoryTheory.GradedObject.mem_support _ i).1 hi
      (isZero_delta_obj_of_ne g hig))

end Ring

section NoZeroDivisorsGroup

variable {k G : Type u} [CommRing k] [NoZeroDivisors k] [CommGroup G] [DecidableEq G]
  (σ : GradedObject.AbelianCocycle (Additive G) k)

omit [NoZeroDivisors k] in
/-- The original braiding used by the domain-level centralizer comparisons. -/
local instance centralizerAmbientBraiding :
    BraidedCategory (VecTwisted k G σ.toTwistingCocycle) := braidedCategory σ

/-- The centralizer of the subgroup-supported objects is exactly the property of
being supported in the orthogonal subgroup. -/
theorem supported_braidedCentralizer (H : Subgroup G) :
    (supported σ H).braidedCentralizer = supported σ (σ.orthogonalSubgroup H) := by
  ext X
  rw [ObjectProperty.braidedCentralizer_iff]
  by_cases hk : Nontrivial k
  · let := hk
    constructor
    · intro h i hi g hg
      have hd := (supported_delta σ H g).2 hg
      have hs := (doubleBraiding_eq_id_iff σ X (delta g)).1 (h (delta g) hd)
      exact hs i hi (.ofMul g) (by simp)
    · intro h Y hY
      apply (doubleBraiding_eq_id_iff σ X Y).2
      intro i hi j hj
      exact h i hi j.toMul (hY j hj)
  · have : Subsingleton k := not_nontrivial_iff_subsingleton.mp hk
    constructor
    · intro _ i _ g _
      exact Units.ext (Subsingleton.elim _ _)
    · intro _ Y _
      apply doubleBraiding_eq_id_of_support
      intro i _ j _
      exact Units.ext (Subsingleton.elim _ _)

/-- The full Müger center consists exactly of the radical-supported objects. -/
theorem transparentCenter_eq_supported :
    transparentCenter (VecTwisted k G σ.toTwistingCocycle) =
      supported σ (σ.orthogonalSubgroup ⊤) := by
  rw [transparentCenter, ← supported_top σ, supported_braidedCentralizer]

end NoZeroDivisorsGroup

variable {k G : Type u} [Field k] [CommGroup G] [DecidableEq G]
  (σ : GradedObject.AbelianCocycle (Additive G) k)

/-- The original braiding used by the field-level simple-class comparisons. -/
local instance simpleClassAmbientBraiding :
    BraidedCategory (VecTwisted k G σ.toTwistingCocycle) := braidedCategory σ

/-- The chosen representative of the simple class of `δ_g` is transparent exactly
when `g` belongs to the radical. -/
theorem transparentCenter_simpleClassesEquiv (g : G) :
    transparentCenter (VecTwisted k G σ.toTwistingCocycle)
        ((simpleClassesEquiv σ.toTwistingCocycle g).repr) ↔
      g ∈ σ.orthogonalSubgroup ⊤ := by
  rw [simpleClassesEquiv_apply, ← transparentCenter_delta σ g]
  exact (transparentCenter _).prop_iff_of_iso (SimpleClasses.classOfReprIso (delta g))

/-- The radical subgroup parametrizes the transparent simple classes through the
existing graded-line classification. -/
def transparentSimpleClassesEquiv : σ.orthogonalSubgroup (⊤ : Subgroup G) ≃
    {S : SimpleClasses (VecTwisted k G σ.toTwistingCocycle) //
      transparentCenter (VecTwisted k G σ.toTwistingCocycle) S.repr} :=
  (simpleClassesEquiv σ.toTwistingCocycle).subtypeEquiv
    (fun g ↦ (transparentCenter_simpleClassesEquiv σ g).symm)

/-- The transparent-simple-class bijection sends a radical degree to its graded line. -/
@[simp]
theorem transparentSimpleClassesEquiv_apply (g : σ.orthogonalSubgroup (⊤ : Subgroup G)) :
    (transparentSimpleClassesEquiv σ g).val = SimpleClasses.classOf (delta g.val) := by
  simp [transparentSimpleClassesEquiv, Equiv.subtypeEquiv, simpleClassesEquiv_apply]

/-- Support in the trivial subgroup is exactly the property of being a sum of units,
including the empty sum. -/
theorem supported_bot_iff_isSumOfUnits (X : VecTwisted k G σ.toTwistingCocycle) :
    supported σ (⊥ : Subgroup G) X ↔ IsSumOfUnits X := by
  refine ⟨fun hX ↦ isSumOfUnits_of_isZero_obj X fun g hg ↦ ?_, fun hX g hg ↦ ?_⟩
  · by_contra hz
    have he : g.toMul = 1 :=
      Subgroup.mem_bot.1 (hX g ((CategoryTheory.GradedObject.mem_support X.obj g).2 hz))
    exact hg he
  · by_contra hnot
    have hzero : g ≠ 0 := fun he ↦ hnot (by simp [he])
    exact ((CategoryTheory.GradedObject.mem_support X.obj g).1 hg)
      (isZero_obj_of_isSumOfUnits hX g hzero)

/-- Müger nondegeneracy of the pointed category is exactly triviality of the
radical: every transparent object is a sum of units. -/
theorem radical_eq_bot_iff_forall_transparentCenter_isSumOfUnits :
    σ.orthogonalSubgroup (⊤ : Subgroup G) = ⊥ ↔
      ∀ X : VecTwisted k G σ.toTwistingCocycle,
        transparentCenter (VecTwisted k G σ.toTwistingCocycle) X → IsSumOfUnits X := by
  constructor
  · intro hr X hX
    apply (supported_bot_iff_isSumOfUnits σ X).1
    rwa [transparentCenter_eq_supported σ, hr] at hX
  · intro h
    apply le_antisymm _ bot_le
    intro g hg
    have hX := (supported_bot_iff_isSumOfUnits σ (delta g)).2
      (h (delta g) ((transparentCenter_delta σ g).2 hg))
    exact (supported_delta σ ⊥ g).1 hX

end TauCeti.VecTwisted
