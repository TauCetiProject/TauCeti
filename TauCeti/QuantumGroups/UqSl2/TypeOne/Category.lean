/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.QuantumGroups.UqSl2.TypeOne.Closure
public import TauCeti.QuantumGroups.UqSl2.Pivotal
public import TauCeti.CategoryTheory.Monoidal.Rigid.Functor.Subcategory
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Subcategory
public import TauCeti.Algebra.Category.FiniteHopfModuleCat.Biproducts
public import TauCeti.CategoryTheory.ObjectProperty.Biproducts
public import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts

/-!
# Finite type-1 representations of the native rank-one quantum group

The full subcategory uses the native finite Hopf modules, coproduct tensor product and counit
unit. Its rigidity, pivotal structure with pivot K⁻¹ and spherical structure are inherited
from the ambient category through the native object-property APIs.

## References

* J. C. Jantzen, Lectures on Quantum Groups, Sections 5.1--5.4.
-/

public noncomputable section

open CategoryTheory MonoidalCategory

namespace TauCeti.UqSl2

variable (q : ℂ) [Fact (q ≠ 0)]

/-- The object property of finite-dimensional native representations with integral q-weights. -/
@[expose]
def typeOne : ObjectProperty (FiniteHopfModuleCat ℂ (UqSl2 q)) :=
  fun V => IsTypeOne q V

/-- The finite positive-K representation category, as a native full subcategory. -/
abbrev TypeOne := (typeOne q).FullSubcategory

instance : (typeOne q).IsClosedUnderIsomorphisms where
  of_iso e hV := hV.of_surjective e.hom.hom.hom (by
    simpa only [Function.Surjective, FiniteHopfModuleCat.isoToLinearEquiv_apply] using
      (FiniteHopfModuleCat.isoToLinearEquiv e).surjective)

instance : (typeOne q).IsMonoidal where
  prop_unit := isWeightModule_trivial ⟨0, by simp⟩
  prop_tensor _ _ hV hW := hV.tensor hW

instance : (typeOne q).ContainsZero where
  exists_zero := ⟨FiniteHopfModuleCat.of (k := ℂ) (H := UqSl2 q) PUnit,
    FiniteHopfModuleCat.isZero_of_subsingleton _, by
      refine isWeightModule_iff.mpr (eq_top_iff.mpr fun v _ => ?_)
      have : v = 0 := Subsingleton.elim _ _
      rw [this]
      exact zero_mem _⟩


namespace TypeOne

/-- The fully faithful monoidal inclusion keeps the underlying native finite Hopf module. -/
abbrev inclusion := (typeOne q).ι

/-- Bundle a finite-dimensional type-1 native module. -/
@[expose]
def of (V : Type) [hA : AddCommGroup V] [hC : Module ℂ V] [hU : Module (UqSl2 q) V]
    [hT : IsScalarTower ℂ (UqSl2 q) V] [FiniteDimensional ℂ V] (hV : IsTypeOne q V) : TypeOne q :=
  let M := FiniteHopfModuleCat.of (k := ℂ) (H := UqSl2 q) V
  ⟨M, @IsWeightModule.of_surjective q M
    (FiniteHopfModuleCat.instAddCommGroupCarrier ℂ (UqSl2 q) M)
    (FiniteHopfModuleCat.instModuleCarrier_1 ℂ (UqSl2 q) M)
    (FiniteHopfModuleCat.instModuleCarrier ℂ (UqSl2 q) M)
    (FiniteHopfModuleCat.instIsScalarTowerCarrier ℂ (UqSl2 q) M)
    (Set.range fun n : ℤ => q ^ n) V hA hC hU hT hV
    (LinearMap.id : V →ₗ[UqSl2 q] M) Function.surjective_id⟩

/-- The positive ladder modules as objects of the positive-K category. -/
@[expose]
def ladderModule (m : ℕ) : TypeOne q := of q (LadderModule q m 1) LadderModule.isTypeOne

end TypeOne

instance : (typeOne q).IsClosedUnderBinaryProducts :=
  ObjectProperty.isClosedUnderBinaryProducts_of_prop_biprod (typeOne q) fun M N hM hN => by
    let W : Bool → Type := fun b => if b then M else N
    let : ∀ b, AddCommGroup (W b) := fun b => by cases b <;> dsimp [W] <;> exact inferInstance
    let : ∀ b, Module ℂ (W b) := fun b => by cases b <;> dsimp [W] <;> exact inferInstance
    let : ∀ b, Module (UqSl2 q) (W b) := fun b => by cases b <;> dsimp [W] <;> exact inferInstance
    let : ∀ b, IsScalarTower ℂ (UqSl2 q) (W b) := fun b => by
      cases b <;> dsimp [W] <;> exact inferInstance
    let φ : ∀ b, W b →ₗ[UqSl2 q] M × N := fun b => by
      cases b <;> dsimp [W]
      · exact LinearMap.inr (UqSl2 q) M N
      · exact LinearMap.inl (UqSl2 q) M N
    have hp : IsTypeOne q (M × N) := IsWeightModule.of_iSup_range_eq_top φ (by
      apply top_unique
      rintro ⟨m, n⟩ _
      have hm : φ true m ∈ ⨆ b, LinearMap.range (φ b) :=
        Submodule.mem_iSup_of_mem true ⟨m, rfl⟩
      have hn : φ false n ∈ ⨆ b, LinearMap.range (φ b) :=
        Submodule.mem_iSup_of_mem false ⟨n, rfl⟩
      have he : φ true m + φ false n = (m, n) := by
        with_unfolding_all
          change (m, 0) + (0, n) = (m, n)
          simp
      rw [← he]
      exact Submodule.add_mem _ hm hn) (by
          intro b
          cases b <;> dsimp [W]
          · exact hN
          · exact hM)
    have hbundle : typeOne q (FiniteHopfModuleCat.of (k := ℂ) (H := UqSl2 q) (M × N)) :=
      (TypeOne.of q (M × N) hp).property
    exact (typeOne q).prop_of_iso (FiniteHopfModuleCat.biprodIsoProd M N).symm hbundle

instance : (typeOne q).IsClosedUnderFiniteProducts := by
  let := hasFiniteProducts_of_has_binary_and_terminal
    (C := FiniteHopfModuleCat ℂ (UqSl2 q))
  exact ObjectProperty.IsClosedUnderFiniteProducts.mk'

instance : Limits.HasFiniteProducts (TypeOne q) := by
  let := hasFiniteProducts_of_has_binary_and_terminal
    (C := FiniteHopfModuleCat ℂ (UqSl2 q))
  infer_instance

instance : Limits.HasFiniteBiproducts (TypeOne q) :=
  Limits.HasFiniteBiproducts.of_hasFiniteProducts

section Duals

attribute [local instance] rigidCategory pivotalCategory

instance : (typeOne q).IsClosedUnderRightDuals where
  prop_rightDual hV := hV.dual

instance : (typeOne q).IsClosedUnderLeftDuals :=
  ObjectProperty.isClosedUnderLeftDuals_of_pivotal (typeOne q)

namespace TypeOne

/-- The positive-K category is rigid with the ambient antipode and inverse-antipode duals. -/
abbrev rigidCategory : RigidCategory (TypeOne q) := inferInstance

/-- The inherited pivotal structure uses the ambient pivot K⁻¹. -/
abbrev pivotalCategory : PivotalCategory (TypeOne q) := inferInstance

/-- For q − q⁻¹ ≠ 0 the positive-K category is spherical. -/
abbrev sphericalCategory (hq : q - q⁻¹ ≠ 0) : SphericalCategory (TypeOne q) :=
  letI := UqSl2.sphericalCategory q hq
  inferInstance

end TypeOne

end Duals

end TauCeti.UqSl2
