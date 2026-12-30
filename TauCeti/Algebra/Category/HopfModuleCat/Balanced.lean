/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.BalancingElement
public import TauCeti.Algebra.Category.HopfModuleCat.Braided
public import TauCeti.CategoryTheory.Monoidal.Braided.Balanced.Subcategory

import TauCeti.Algebra.Bialgebra.Module.Triangular
import TauCeti.Algebra.Category.ModuleCat.FullSubcategory
import TauCeti.CategoryTheory.Monoidal.Subcategory.Braided
import TauCeti.CategoryTheory.Monoidal.Subcategory.Top

/-!
# The twist on all modules over a bialgebra with a balancing element

Let `H` be a bialgebra over a field `k` with an R-matrix `R`, and braid the category of all
`H`-modules by `R` (`TauCeti.HopfModuleCat.braidedCategory`). A balancing element of `R` is a
central unit `v` of `H` with `Δ(v) = (v ⊗ v) (R₂₁ R)⁻¹` (`TauCeti.RMatrix.BalancingElement`). The
action of `v⁻¹` on every module is a twist `θ` on this braided category. It is `H`-linear because
`v` is central, it is natural because morphisms of modules are `H`-linear, and the balancing axiom
`θ_{M ⊗ N} = β_{N,M} ∘ β_{M,N} ∘ (θ_M ⊗ θ_N)` is the identity
`Δ(v⁻¹) = (R₂₁ R) (v⁻¹ ⊗ v⁻¹)`, since the double braiding is the action of `R₂₁ R`. Note that the
twist is the action of `v⁻¹`, not of `v`.

If `H` is small in the universe of `k`, every twist arises in this way from exactly one balancing
element. A twist is a natural automorphism of the identity functor, so it is the action of a central
unit `z` of `H`, the value of the twist at `1` on the regular module, and the balancing axiom on the
tensor square of the regular module gives `Δ(z) = (R₂₁ R) (z ⊗ z)`. The balancing element is
`z⁻¹`. The argument uses only modules built from the regular module, so it is carried out for a
full monoidal subcategory that contains a copy of the regular module. The finite-dimensional modules
over a finite-dimensional `H` are treated in
`TauCeti.Algebra.Category.FiniteHopfModuleCat.Monoidal.Balanced`.

This follows the formalization of the equivalence between R-matrices and braidings in
`TauCeti.Algebra.Category.HopfModuleCat.RMatrixEquiv`
(`TauCeti.HopfModuleCat.rMatrixEquivBraidedCategoryFullSubcategory`,
`TauCeti.HopfModuleCat.rMatrixEquivBraidedCategory`): the same subcategories, the same use of a copy
of the regular module, and the same passage from the subcategory of all objects to the category.

Not all modules have duals, so there is no ribbon structure on this category; the twists here are
those of a balanced category.

## Main definitions

* `TauCeti.HopfModuleCat.balancedCategory b`: the balanced structure on `HopfModuleCat k H`, braided
  by an R-matrix `r`, whose twist is the action of the inverse of the balancing element `b`.
* `TauCeti.HopfModuleCat.balancingElementEquivBalancedCategoryFullSubcategory`: balancing elements
  of `r` are equivalent to balanced structures on a full monoidal subcategory of modules that
  contains the regular module.
* `TauCeti.HopfModuleCat.balancingElementEquivBalancedCategory`: for `H` small in the universe of
  `k`, balancing elements of `r` are equivalent to balanced structures on the category of all
  `H`-modules.

## Main statements

* `TauCeti.HopfModuleCat.balancedCategory_twist_hom_app_hom_apply`: the twist of
  `balancedCategory b` is `m ↦ v⁻¹ • m`.
* `TauCeti.HopfModuleCat.coe_balancingElementEquivBalancedCategory_symm_v_inv`: for `H` small in the
  universe of `k`, the inverse of the balancing element of a twist `θ` is `θ 1`, computed on a copy
  of the regular module.
* `TauCeti.HopfModuleCat.twist_hom_app_hom_apply`: for `H` small in the universe of `k`,
  every twist on all modules is the action of the inverse of its balancing element.

## References

* C. Kassel, *Quantum Groups*, Graduate Texts in Mathematics 155, Springer, 1995,
  Section XIV.6.
* P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, Mathematical Surveys and
  Monographs 205, AMS, 2015, Sections 8.10 and 8.11.
-/

public noncomputable section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace TauCeti.HopfModuleCat

open BialgebraModule

universe u v

variable {k : Type u} [Field k] {H : Type v} [Ring H] [Bialgebra k H] {r : RMatrix k H}

/-- Let `f` and `g` be the actions of elements `a` and `b` of `H` on modules `M` and `N`. Then
`f ⊗ g` is the action of `a ⊗ b` on `M ⊗ N`. -/
private theorem tensorEquiv_tensorMap_eq_tensorPairAction {M N : HopfModuleCat k H} {a b : H}
    {f : M →ₗ[H] M} {g : N →ₗ[H] N} (hf : ∀ m, f m = a • m) (hg : ∀ n, g n = b • n)
    (x : Tensor k H M N) :
    tensorEquiv k H M N (tensorMap k H f g x) =
      tensorPairAction k M N (a ⊗ₜ[k] b) (tensorEquiv k H M N x) := by
  have hf' : f.restrictScalars k = Algebra.lsmul k k M a :=
    LinearMap.ext fun m => by rw [LinearMap.restrictScalars_apply, hf, Algebra.lsmul_coe]
  have hg' : g.restrictScalars k = Algebra.lsmul k k N b :=
    LinearMap.ext fun n => by rw [LinearMap.restrictScalars_apply, hg, Algebra.lsmul_coe]
  rw [tensorEquiv_tensorMap, hf', hg', tensorPairAction_tmul_eq_map]

/-- The balanced structure on all modules over a bialgebra `H`, braided by an R-matrix `r`, defined
by a balancing element `v` of `r`: the twist of a module is the action of `v⁻¹`. Not an instance, as
it depends on the choice of `r` and of `v`. -/
@[instance_reducible]
def balancedCategory (b : r.BalancingElement) :
    @BalancedCategory (HopfModuleCat k H) _ _ (braidedCategory r) :=
  letI := braidedCategory r
  have hc : (↑b.v⁻¹ : H) ∈ Set.center H := Set.units_inv_mem_center b.v_mem_center
  { twist := NatIso.ofComponents
      (fun M =>
        { hom := ofHom (Module.End.smulLeft (↑b.v⁻¹ : H) hc)
          inv := ofHom (Module.End.smulLeft (b.v : H) b.v_mem_center)
          hom_inv_id := by ext m; simp [smul_smul]
          inv_hom_id := by ext m; simp [smul_smul] })
      (fun f => by ext m; simp)
    twist_tensor M N := by
      refine hom_ext (LinearMap.ext fun x => (tensorEquiv k H M N).injective ?_)
      -- The double braiding after `θ_M ⊗ θ_N` is the action of `(R₂₁ R) (v⁻¹ ⊗ v⁻¹) = Δ(v⁻¹)`.
      rw [hom_comp, hom_comp, LinearMap.comp_apply, LinearMap.comp_apply,
        braidedCategory_braiding_hom_hom, braidedCategory_braiding_hom_hom,
        LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap,
        BialgebraModule.tensorEquiv_braiding_braiding, tensorHom_hom,
        tensorEquiv_tensorMap_eq_tensorPairAction (a := ↑b.v⁻¹) (b := ↑b.v⁻¹) (fun _ => rfl)
          (fun _ => rfl),
        ← mul_apply_eq_comp, ← map_mul, ← b.comul_v_inv, ← tensorAction_apply, ← tensorEquiv_smul]
      -- The twist of `M ⊗ N` is by definition the action of `v⁻¹`.
      rfl }

/-- The twist of `balancedCategory b` is the action of the inverse of the balancing element.

The component is stated as a linear endomorphism of `M` rather than of `(𝟭 _).obj M`, which is the
form `simp` brings it to. -/
@[simp]
theorem balancedCategory_twist_hom_app_hom_apply (b : r.BalancingElement) (M : HopfModuleCat k H)
    (m : M) :
    ModuleCat.Hom.hom (A := M) (B := M) ((balancedCategory b).twist.hom.app M) m =
      (↑b.v⁻¹ : H) • m :=
  (rfl)

/-- The inverse twist of `balancedCategory b` is the action of the balancing element.

The component is stated as a linear endomorphism of `M` rather than of `(𝟭 _).obj M`, which is the
form `simp` brings it to. -/
@[simp]
theorem balancedCategory_twist_inv_app_hom_apply (b : r.BalancingElement) (M : HopfModuleCat k H)
    (m : M) :
    ModuleCat.Hom.hom (A := M) (B := M) ((balancedCategory b).twist.inv.app M) m = (b.v : H) • m :=
  (rfl)

section FullSubcategory

variable {P : ObjectProperty (HopfModuleCat k H)} [P.IsMonoidal] {A : P.FullSubcategory}
  (e : H ≃ₗ[H] A.obj)
  (T : @BalancedCategory P.FullSubcategory _ _
    (@ObjectProperty.fullBraidedSubcategory _ _ _ P _ (braidedCategory r)))

/-- Let `θ` be a twist on a full monoidal subcategory of modules that contains a copy `A` of the
regular module, braided by `r`, and let `z` be the value of `θ` at `1` on `A`. Then
`Δ(z) = (R₂₁ R) (z ⊗ z)`. -/
private theorem comul_symm_twist_hom_app :
    Coalgebra.comul (R := k) (e.symm ((T.twist.hom.app A).hom.hom (e 1))) =
      (r.monodromy : H ⊗[k] H) *
        e.symm ((T.twist.hom.app A).hom.hom (e 1)) ⊗ₜ[k]
          e.symm ((T.twist.hom.app A).hom.hom (e 1)) := by
  -- The twist is the action of `z` on every object.
  have hz (M : P.FullSubcategory) (m : M.obj) : (T.twist.hom.app M).hom.hom m =
      e.symm ((T.twist.hom.app A).hom.hom (e 1)) • m :=
    ModuleCat.fullSubcategory_natTrans_id_app_hom_hom_apply e T.twist.hom M m
  -- The balancing axiom on `A ⊗ A`, evaluated at `e 1 ⊗ e 1`. The module underlying `A ⊗ A` is by
  -- definition `Tensor k H A.obj A.obj` (`HopfModuleCat.tensorObj_def`), and a composite of
  -- morphisms is applied one map at a time.
  have h := congrArg (fun φ => tensorEquiv k H A.obj A.obj (φ.hom.hom (tmul k H (e 1) (e 1))))
    (T.twist_tensor A A)
  simp only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.tensorHom_def,
    ObjectProperty.homMk_hom, HopfModuleCat.hom_comp, tensorHom_hom, LinearMap.comp_apply,
    ObjectProperty.fullBraidedSubcategory_braiding_hom_hom] at h
  rw [braidedCategory_braiding_hom_hom, LinearEquiv.coe_toLinearMap,
    BialgebraModule.tensorEquiv_braiding_braiding,
    tensorEquiv_tensorMap_eq_tensorPairAction (hz A) (hz A), ← mul_apply_eq_comp, ← map_mul,
    hz (A ⊗ A), tensorEquiv_smul, tensorAction_apply] at h
  simp only [tensorEquiv_tmul, tensorPairAction_map_one_tmul_map_one] at h
  exact (TensorProduct.congr (e.restrictScalars k) (e.restrictScalars k)).injective h

/-- The balancing element of a twist `θ` on a full monoidal subcategory of modules containing a copy
`A` of the regular module: the inverse of the value of `θ` at `1` on `A`. -/
private def balancingElementOfFullSubcategory : r.BalancingElement where
  v := ⟨e.symm ((T.twist.inv.app A).hom.hom (e 1)), e.symm ((T.twist.hom.app A).hom.hom (e 1)),
    ModuleCat.fullSubcategory_natIso_id_inv_app_mul_hom_app e T.twist,
    ModuleCat.fullSubcategory_natIso_id_hom_app_mul_inv_app e T.twist⟩
  v_mem_center := ModuleCat.fullSubcategory_natTrans_id_app_mem_center e T.twist.inv
  comul_v := (r.comul_inv_eq_monodromy_mul_tmul_iff _).1 (comul_symm_twist_hom_app e T)

/-- The balancing element `balancingElementOfFullSubcategory e T` is the value of the inverse twist
at `1`. -/
private theorem coe_balancingElementOfFullSubcategory_v :
    ((balancingElementOfFullSubcategory e T).v : H) =
      e.symm ((T.twist.inv.app A).hom.hom (e 1)) :=
  (rfl)

/-- The inverse of the balancing element `balancingElementOfFullSubcategory e T` is the value of
the twist at `1`. -/
private theorem coe_balancingElementOfFullSubcategory_v_inv :
    (↑(balancingElementOfFullSubcategory e T).v⁻¹ : H) =
      e.symm ((T.twist.hom.app A).hom.hom (e 1)) :=
  (rfl)

variable (r) in
/-- Balancing elements of an R-matrix `r` of a bialgebra `H` are equivalent to balanced structures
on a full monoidal subcategory of modules, braided by `r`, that contains a copy `A` of the regular
module. A balancing element `v` corresponds to the twist `m ↦ v⁻¹ • m`, and a twist `θ` to the
inverse of `θ 1`. -/
def balancingElementEquivBalancedCategoryFullSubcategory :
    r.BalancingElement ≃ @BalancedCategory P.FullSubcategory _ _
      (@ObjectProperty.fullBraidedSubcategory _ _ _ P _ (braidedCategory r)) where
  toFun b :=
    letI := braidedCategory r
    letI := balancedCategory b
    P.fullBalancedSubcategory
  invFun := balancingElementOfFullSubcategory e
  left_inv b := by
    let := braidedCategory r
    let := balancedCategory b
    refine RMatrix.BalancingElement.ext (Units.ext ?_)
    rw [coe_balancingElementOfFullSubcategory_v, ObjectProperty.twist_inv_app_hom]
    simp only [Functor.id_obj, balancedCategory_twist_inv_app_hom_apply, map_smul,
      e.symm_apply_apply, smul_eq_mul, mul_one]
  right_inv T := by
    let := braidedCategory r
    let := balancedCategory (balancingElementOfFullSubcategory e T)
    refine BalancedCategory.ext (Iso.ext (NatTrans.ext (funext fun M =>
      ObjectProperty.hom_ext _ (hom_ext (LinearMap.ext fun m => ?_)))))
    rw [ObjectProperty.twist_hom_app_hom]
    simp only [Functor.id_obj, balancedCategory_twist_hom_app_hom_apply,
      coe_balancingElementOfFullSubcategory_v_inv]
    exact (ModuleCat.fullSubcategory_natTrans_id_app_hom_hom_apply e T.twist.hom M m).symm

/-- The balanced structure of a balancing element `b` under
`balancingElementEquivBalancedCategoryFullSubcategory` is the restriction of
`balancedCategory b`. -/
@[simp]
theorem balancingElementEquivBalancedCategoryFullSubcategory_apply (b : r.BalancingElement) :
    balancingElementEquivBalancedCategoryFullSubcategory r e b =
      letI := braidedCategory r
      letI := balancedCategory b
      P.fullBalancedSubcategory := (rfl)

/-- The inverse of `balancingElementEquivBalancedCategoryFullSubcategory` is
`balancingElementOfFullSubcategory`. -/
private theorem balancingElementEquivBalancedCategoryFullSubcategory_symm_apply :
    (balancingElementEquivBalancedCategoryFullSubcategory r e).symm T =
      balancingElementOfFullSubcategory e T :=
  (rfl)

/-- The balancing element of a twist `θ` on a full monoidal subcategory of modules is the value of
`θ⁻¹` at `1`, computed on any copy `A'` of the regular module in the subcategory. -/
theorem coe_balancingElementEquivBalancedCategoryFullSubcategory_symm_v {A' : P.FullSubcategory}
    (e' : H ≃ₗ[H] A'.obj) :
    (((balancingElementEquivBalancedCategoryFullSubcategory r e).symm T).v : H) =
      e'.symm ((T.twist.inv.app A').hom.hom (e' 1)) := by
  rw [balancingElementEquivBalancedCategoryFullSubcategory_symm_apply,
    coe_balancingElementOfFullSubcategory_v,
    ModuleCat.symm_fullSubcategory_natTrans_id_app_hom_hom_apply_one e T.twist.inv e']

/-- The inverse of the balancing element of a twist `θ` on a full monoidal subcategory of modules is
the value of `θ` at `1`, computed on any copy `A'` of the regular module in the subcategory. -/
theorem coe_balancingElementEquivBalancedCategoryFullSubcategory_symm_v_inv
    {A' : P.FullSubcategory} (e' : H ≃ₗ[H] A'.obj) :
    (↑((balancingElementEquivBalancedCategoryFullSubcategory r e).symm T).v⁻¹ : H) =
      e'.symm ((T.twist.hom.app A').hom.hom (e' 1)) := by
  rw [balancingElementEquivBalancedCategoryFullSubcategory_symm_apply,
    coe_balancingElementOfFullSubcategory_v_inv,
    ModuleCat.symm_fullSubcategory_natTrans_id_app_hom_hom_apply_one e T.twist.hom e']

/-- Every twist on a full monoidal subcategory of modules that contains a copy of the regular module
is the action of the inverse of its balancing element. -/
theorem fullSubcategory_twist_hom_app_hom_hom_apply (M : P.FullSubcategory) (m : M.obj) :
    (T.twist.hom.app M).hom.hom m =
      (↑((balancingElementEquivBalancedCategoryFullSubcategory r e).symm T).v⁻¹ : H) • m := by
  rw [coe_balancingElementEquivBalancedCategoryFullSubcategory_symm_v_inv e T e]
  exact ModuleCat.fullSubcategory_natTrans_id_app_hom_hom_apply e T.twist.hom M m

/-- The inverse of every twist on a full monoidal subcategory of modules that contains a copy of the
regular module is the action of its balancing element. -/
theorem fullSubcategory_twist_inv_app_hom_hom_apply (M : P.FullSubcategory) (m : M.obj) :
    (T.twist.inv.app M).hom.hom m =
      (((balancingElementEquivBalancedCategoryFullSubcategory r e).symm T).v : H) • m := by
  rw [coe_balancingElementEquivBalancedCategoryFullSubcategory_symm_v e T e]
  exact ModuleCat.fullSubcategory_natTrans_id_app_hom_hom_apply e T.twist.inv M m

end FullSubcategory

/-! ### All modules -/

section All

variable [Small.{u} H]

variable (r) in
/-- For a bialgebra `H` that is small in the universe of `k`, balancing elements of an R-matrix `r`
of `H` are equivalent to balanced structures on the category of all `H`-modules, braided by `r`. The
balancing element `v` corresponds to `balancedCategory v`, with twist `m ↦ v⁻¹ • m`, and a twist `θ`
to the inverse of the value of `θ` at `1`, computed on a copy of the regular module. -/
def balancingElementEquivBalancedCategory :
    r.BalancingElement ≃ @BalancedCategory (HopfModuleCat k H) _ _ (braidedCategory r) :=
  -- A copy of the regular module, as an object of the full subcategory of all modules.
  let A : (⊤ : ObjectProperty (HopfModuleCat k H)).FullSubcategory :=
    ⟨of (Shrink.{u} H), trivial⟩
  let E := balancingElementEquivBalancedCategoryFullSubcategory r (A := A)
    (Shrink.linearEquiv H H).symm
  { toFun := balancedCategory
    invFun T := E.symm (@ObjectProperty.fullBalancedSubcategory _ _ _ ⊤ _ (braidedCategory r) T)
    -- `E b` is by definition the restriction of `balancedCategory b` to all objects
    -- (`balancingElementEquivBalancedCategoryFullSubcategory_apply`).
    left_inv := E.symm_apply_apply
    right_inv T := by
      refine BalancedCategory.ext (Iso.ext (NatTrans.ext (funext fun M => ?_)))
      have h := congrArg (fun T' => (T'.twist.hom.app ⟨M, trivial⟩).hom) (E.apply_symm_apply
        (@ObjectProperty.fullBalancedSubcategory _ _ _ ⊤ _ (braidedCategory r) T))
      rwa [balancingElementEquivBalancedCategoryFullSubcategory_apply,
        ObjectProperty.twist_hom_app_hom, ObjectProperty.twist_hom_app_hom] at h }

/-- The balanced structure of a balancing element `b` under `balancingElementEquivBalancedCategory`
is `balancedCategory b`. -/
@[simp]
theorem balancingElementEquivBalancedCategory_apply (b : r.BalancingElement) :
    balancingElementEquivBalancedCategory r b = balancedCategory b := (rfl)

variable (T : @BalancedCategory (HopfModuleCat k H) _ _ (braidedCategory r))

/-- For `H` small in the universe of `k`, every twist on the category of all modules is the action
of the inverse of its balancing element. -/
theorem twist_hom_app_hom_apply (M : HopfModuleCat k H) (m : M) :
    (T.twist.hom.app M).hom m =
      (↑((balancingElementEquivBalancedCategory r).symm T).v⁻¹ : H) • m := by
  obtain ⟨b, rfl⟩ := (balancingElementEquivBalancedCategory r).surjective T
  rw [Equiv.symm_apply_apply, balancingElementEquivBalancedCategory_apply]
  exact balancedCategory_twist_hom_app_hom_apply b M m

/-- For `H` small in the universe of `k`, the inverse of every twist on the category of all modules
is the action of its balancing element. -/
theorem twist_inv_app_hom_apply (M : HopfModuleCat k H) (m : M) :
    (T.twist.inv.app M).hom m =
      (((balancingElementEquivBalancedCategory r).symm T).v : H) • m := by
  obtain ⟨b, rfl⟩ := (balancingElementEquivBalancedCategory r).surjective T
  rw [Equiv.symm_apply_apply, balancingElementEquivBalancedCategory_apply]
  exact balancedCategory_twist_inv_app_hom_apply b M m

/-- For `H` small in the universe of `k`, the balancing element of a twist `θ` on all modules is the
value of `θ⁻¹` at `1`, computed on any copy of the regular module. -/
theorem coe_balancingElementEquivBalancedCategory_symm_v {A : HopfModuleCat k H} (e : H ≃ₗ[H] A) :
    (((balancingElementEquivBalancedCategory r).symm T).v : H) =
      e.symm ((T.twist.inv.app A).hom (e 1)) := by
  rw [twist_inv_app_hom_apply, map_smul, e.symm_apply_apply, smul_eq_mul, mul_one]

/-- For `H` small in the universe of `k`, the inverse of the balancing element of a twist `θ` on all
modules is the value of `θ` at `1`, computed on any copy of the regular module. -/
theorem coe_balancingElementEquivBalancedCategory_symm_v_inv {A : HopfModuleCat k H}
    (e : H ≃ₗ[H] A) :
    (↑((balancingElementEquivBalancedCategory r).symm T).v⁻¹ : H) =
      e.symm ((T.twist.hom.app A).hom (e 1)) := by
  rw [twist_hom_app_hom_apply, map_smul, e.symm_apply_apply, smul_eq_mul, mul_one]

end All

end TauCeti.HopfModuleCat
