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
public import TauCeti.CategoryTheory.GradedObject.Twisted.AbelianCocycle.Comap
public import TauCeti.CategoryTheory.GradedObject.VecTwisted.UnitBiproducts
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
  mul_mem' := by
    intro a b ha hb h hh
    change σ.bicharacter (.ofMul a + .ofMul b) (.ofMul h) = 1
    rw [AddChar.map_add_eq_mul, mul_apply, ha h hh, hb h hh]
    exact one_mul 1
  inv_mem' := by
    intro a ha h hh
    change σ.bicharacter (-.ofMul a) (.ofMul h) = 1
    rw [σ.bicharacter_comm, AddChar.map_neg_eq_inv, σ.bicharacter_comm, ha h hh, inv_one]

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

section Ring

variable {k G : Type u} [CommRing k] [CommGroup G] [DecidableEq G]
  (σ : GradedObject.AbelianCocycle (Additive G) k)

/-- The full subcategory property of objects supported in a subgroup. -/
@[expose]
def supported (H : Subgroup G) : ObjectProperty (VecTwisted k G σ.toTwistingCocycle) :=
  fun X ↦ ∀ g ∈ X.obj.support, g.toMul ∈ H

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

/-- A graded line is supported in `H` precisely when its degree belongs to `H`. -/
@[simp]
theorem supported_delta [Nontrivial k] (H : Subgroup G) (g : G) :
    supported σ H (delta g) ↔ g ∈ H := by
  simp [supported, support_delta]

/-- Every finite biproduct of tensor units is transparent, regardless of the
quadratic form on the radical or the choice of associator. -/
theorem transparentCenter_of_unitBiproduct {X : VecTwisted k G σ.toTwistingCocycle} {N : ℕ}
    (e : X ≅ ⨁ fun _ : Fin N ↦ 𝟙_ (VecTwisted k G σ.toTwistingCocycle)) :
    transparentCenter (VecTwisted k G σ.toTwistingCocycle) X := by
  rw [transparentCenter_iff]
  intro Y
  apply doubleBraiding_eq_id_of_support
  intro i hi j _
  by_cases hi0 : i = 0
  · simp [hi0]
  · exact False.elim ((CategoryTheory.GradedObject.mem_support X.obj i).1 hi
      (isZero_obj_of_iso_unitBiproduct e i hi0))

end Ring

section NoZeroDivisors

variable {k G : Type u} [CommRing k] [NoZeroDivisors k] [CommGroup G] [DecidableEq G]
  (σ : GradedObject.AbelianCocycle (Additive G) k)

omit [NoZeroDivisors k] in
/-- The original braiding used by the domain-level centralizer comparisons. -/
local instance centralizerAmbientBraiding :
    BraidedCategory (VecTwisted k G σ.toTwistingCocycle) := braidedCategory σ

/-- Nonzero homogeneous vectors have a nonzero tensor product also after inclusion
in their convolution component. -/
theorem tmul_ne_zero {X Y : VecTwisted k G σ.toTwistingCocycle}
    {i j n : Additive G} (h : i + j = n) {x : X.obj i} {y : Y.obj j}
    (hx : x ≠ 0) (hy : y ≠ 0) : tmul X Y h x y ≠ 0 := by
  let := CategoryTheory.GradedObject.Monoidal.isSplitMono_ιTensorObj X.obj Y.obj i j n h
  rw [tmul_def]
  exact (map_ne_zero_iff _
    ((ModuleCat.mono_iff_injective (ιTensorObj X.obj Y.obj i j n h)).mp inferInstance)).2
      (TauCeti.tmul_ne_zero hx hy)

/-- On arbitrary finite graded objects the double braiding is the identity exactly
when its bicharacter is one on every pair of nonzero components. -/
theorem doubleBraiding_eq_id_iff (X Y : VecTwisted k G σ.toTwistingCocycle) :
    (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y) ↔
      ∀ i ∈ X.obj.support, ∀ j ∈ Y.obj.support, σ.bicharacter i j = 1 := by
  constructor
  · intro h i hi j hj
    have hi' := (CategoryTheory.GradedObject.mem_support X.obj i).1 hi
    have hj' := (CategoryTheory.GradedObject.mem_support Y.obj j).1 hj
    obtain ⟨x, hx⟩ : ∃ x : X.obj i, x ≠ 0 := by
      by_contra! h
      exact hi' (ModuleCat.isZero_iff_subsingleton.mpr ⟨fun x y ↦ (h x).trans (h y).symm⟩)
    obtain ⟨y, hy⟩ : ∃ y : Y.obj j, y ≠ 0 := by
      by_contra! h
      exact hj' (ModuleCat.isZero_iff_subsingleton.mpr ⟨fun x y ↦ (h x).trans (h y).symm⟩)
    have hs := ι_braiding_hom_braiding_hom_hom X Y i j (i + j) rfl
    have hs' : (((β_ X Y).hom ≫ (β_ Y X).hom).hom (i + j)).hom (tmul X Y rfl x y) =
        (σ.bicharacter i j : k) • tmul X Y rfl x y := by
      simpa only [tmul_def, ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_smul,
        LinearMap.smul_apply] using congr((($hs).hom) (x ⊗ₜ[k] y))
    rw [h, id_hom_hom_apply] at hs'
    have hz : tmul X Y rfl x y ≠ 0 := tmul_ne_zero σ rfl hx hy
    obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero k hz
    apply Units.ext
    apply mul_right_cancel₀ hf
    simpa only [Units.val_one, one_mul, map_smul, smul_eq_mul] using
      (congrArg f hs').symm
  · exact doubleBraiding_eq_id_of_support σ X Y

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

/-- A graded line is transparent exactly when its degree lies in the radical. -/
@[simp]
theorem transparentCenter_delta (g : G) :
    transparentCenter (VecTwisted k G σ.toTwistingCocycle) (delta g) ↔
      g ∈ σ.orthogonalSubgroup ⊤ := by
  by_cases hk : Nontrivial k
  · let := hk
    rw [transparentCenter_eq_supported, supported_delta]
  · have : Subsingleton k := not_nontrivial_iff_subsingleton.mp hk
    constructor
    · intro _ h _
      exact Units.ext (Subsingleton.elim _ _)
    · intro _
      rw [transparentCenter_iff]
      intro Y
      apply doubleBraiding_eq_id_of_support
      intro i _ j _
      exact Units.ext (Subsingleton.elim _ _)

end NoZeroDivisors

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
  constructor
  · exact (transparentCenter _).prop_of_iso (SimpleClasses.classOfReprIso (delta g))
  · exact (transparentCenter _).prop_of_iso (SimpleClasses.classOfReprIso (delta g)).symm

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

/-- Support in the trivial subgroup is exactly the property of being a finite
biproduct of tensor units, including the empty biproduct. -/
theorem supported_bot_iff_unitBiproduct (X : VecTwisted k G σ.toTwistingCocycle) :
    supported σ (⊥ : Subgroup G) X ↔
      ∃ N : ℕ, Nonempty (X ≅ ⨁ fun _ : Fin N ↦ 𝟙_ (VecTwisted k G σ.toTwistingCocycle)) := by
  constructor
  · intro hX
    apply exists_iso_unitBiproduct_of_supportZero X
    intro g hg
    by_contra hz
    have he : g.toMul = 1 :=
      Subgroup.mem_bot.1 (hX g ((CategoryTheory.GradedObject.mem_support X.obj g).2 hz))
    exact hg he
  · rintro ⟨N, ⟨e⟩⟩ g hg
    by_contra hnot
    have hzero : g ≠ 0 := fun he ↦ hnot (by simp [he])
    exact ((CategoryTheory.GradedObject.mem_support X.obj g).1 hg)
      (isZero_obj_of_iso_unitBiproduct e g hzero)

/-- Müger nondegeneracy of the pointed category is exactly triviality of the
radical: every transparent object is a finite biproduct of tensor units. -/
theorem radical_eq_bot_iff_transparent_unitBiproduct :
    σ.orthogonalSubgroup (⊤ : Subgroup G) = ⊥ ↔
      ∀ X : VecTwisted k G σ.toTwistingCocycle,
        transparentCenter (VecTwisted k G σ.toTwistingCocycle) X →
          ∃ N : ℕ, Nonempty (X ≅ ⨁ fun _ : Fin N ↦ 𝟙_ (VecTwisted k G σ.toTwistingCocycle)) := by
  constructor
  · intro hr X hX
    apply (supported_bot_iff_unitBiproduct σ X).1
    rwa [transparentCenter_eq_supported σ, hr] at hX
  · intro h
    apply le_antisymm _ bot_le
    intro g hg
    have hX := (supported_bot_iff_unitBiproduct σ (delta g)).2
      (h (delta g) ((transparentCenter_delta σ g).2 hg))
    exact (supported_delta σ ⊥ g).1 hX

end TauCeti.VecTwisted
