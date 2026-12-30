/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FiniteHopfModuleCat.Monoidal.Braided
public import TauCeti.Algebra.Category.HopfModuleCat.Balanced

/-!
# The twist on finite-dimensional modules over a bialgebra with a balancing element

Let `H` be a bialgebra over a field `k` with an R-matrix `R`, and braid the category of
finite-dimensional `H`-modules by `R` (`TauCeti.FiniteHopfModuleCat.braidedCategory`). A balancing
element `v` of `R` (`TauCeti.RMatrix.BalancingElement`) defines a twist on this braided category,
the action of `v⁻¹` on every module: the restriction of the twist on all modules
(`TauCeti.HopfModuleCat.balancedCategory`) to the full monoidal subcategory of finite-dimensional
modules.

If `H` is finite-dimensional, the regular module is an object of this category, and every twist is
the action of `v⁻¹` for exactly one balancing element `v`: the inverse of the value of the twist at
`1` on the regular module. Over an infinite-dimensional bialgebra the regular module is not an
object of the category, and only the construction of a twist from a balancing element is available.

This follows the formalization of the equivalence between R-matrices and braidings on
finite-dimensional modules, `TauCeti.FiniteHopfModuleCat.rMatrixEquivBraidedCategory`, and it is the
case of finite-dimensional modules of
`TauCeti.HopfModuleCat.balancingElementEquivBalancedCategoryFullSubcategory`.

## Main definitions

* `TauCeti.FiniteHopfModuleCat.balancedCategory b`: the balanced structure on
  `FiniteHopfModuleCat k H`, braided by an R-matrix `r`, whose twist is the action of the inverse of
  the balancing element `b`.
* `TauCeti.FiniteHopfModuleCat.balancingElementEquivBalancedCategory`: for finite-dimensional `H`,
  balancing elements of `r` are equivalent to balanced structures on `FiniteHopfModuleCat k H`.

## Main statements

* `TauCeti.FiniteHopfModuleCat.balancedCategory_twist_hom_app_hom_hom_apply`: the twist of
  `balancedCategory b` is `m ↦ v⁻¹ • m`.
* `TauCeti.FiniteHopfModuleCat.coe_balancingElementEquivBalancedCategory_symm_v_inv`: for
  finite-dimensional `H`, the inverse of the balancing element of a twist `θ` is the value of `θ` at
  `1`, computed on a copy of the regular module.
* `TauCeti.FiniteHopfModuleCat.twist_hom_app_hom_hom_apply`: for finite-dimensional `H`, every twist
  is the action of the inverse of its balancing element.

## References

* C. Kassel, *Quantum Groups*, Graduate Texts in Mathematics 155, Springer, 1995,
  Section XIV.6.
* P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, Mathematical Surveys and
  Monographs 205, AMS, 2015, Sections 8.10 and 8.11.
-/

public noncomputable section

open CategoryTheory MonoidalCategory

namespace TauCeti.FiniteHopfModuleCat

universe u v

variable {k : Type u} [Field k] {H : Type v} [Ring H] [Bialgebra k H] {r : RMatrix k H}

/-- The balanced structure on finite-dimensional modules over a bialgebra `H`, braided by an
R-matrix `r`, defined by a balancing element `v` of `r`: the twist of a module is the action of
`v⁻¹`. It is the restriction of `HopfModuleCat.balancedCategory b` to the full monoidal subcategory
of finite-dimensional modules. Not an instance, as it depends on the choice of `r` and of `v`. -/
@[instance_reducible]
def balancedCategory (b : r.BalancingElement) :
    @BalancedCategory (FiniteHopfModuleCat k H) _ _ (braidedCategory r) :=
  letI := HopfModuleCat.braidedCategory r
  letI := HopfModuleCat.balancedCategory b
  ObjectProperty.fullBalancedSubcategory (HopfModuleCat.isFinite k H)

/-- `balancedCategory b` is the restriction of `HopfModuleCat.balancedCategory b` to the full
monoidal subcategory of finite-dimensional modules. -/
theorem balancedCategory_def (b : r.BalancingElement) :
    balancedCategory b =
      letI := HopfModuleCat.braidedCategory r
      letI := HopfModuleCat.balancedCategory b
      ObjectProperty.fullBalancedSubcategory (HopfModuleCat.isFinite k H) :=
  (rfl)

/-- The twist of `balancedCategory b` is the action of the inverse of the balancing element.

The component is stated as a linear endomorphism of `M` rather than of `(𝟭 _).obj M`, which is the
form `simp` brings it to. -/
@[simp]
theorem balancedCategory_twist_hom_app_hom_hom_apply (b : r.BalancingElement)
    (M : FiniteHopfModuleCat k H) (m : M) :
    ModuleCat.Hom.hom (A := M.obj) (B := M.obj)
        (InducedCategory.Hom.hom (X := M) (Y := M) ((balancedCategory b).twist.hom.app M)) m =
      (↑b.v⁻¹ : H) • m := by
  let := HopfModuleCat.braidedCategory r
  let := HopfModuleCat.balancedCategory b
  rw [balancedCategory_def, ObjectProperty.twist_hom_app_hom,
    HopfModuleCat.balancedCategory_twist_hom_app_hom_apply]

/-- The inverse twist of `balancedCategory b` is the action of the balancing element.

The component is stated as a linear endomorphism of `M` rather than of `(𝟭 _).obj M`, which is the
form `simp` brings it to. -/
@[simp]
theorem balancedCategory_twist_inv_app_hom_hom_apply (b : r.BalancingElement)
    (M : FiniteHopfModuleCat k H) (m : M) :
    ModuleCat.Hom.hom (A := M.obj) (B := M.obj)
        (InducedCategory.Hom.hom (X := M) (Y := M) ((balancedCategory b).twist.inv.app M)) m =
      (b.v : H) • m := by
  let := HopfModuleCat.braidedCategory r
  let := HopfModuleCat.balancedCategory b
  rw [balancedCategory_def, ObjectProperty.twist_inv_app_hom,
    HopfModuleCat.balancedCategory_twist_inv_app_hom_apply]

/-! ### Finite-dimensional bialgebras -/

section Finite

variable [Module.Finite k H]

variable (r) in
/-- Balancing elements of an R-matrix `r` of a finite-dimensional bialgebra `H` are equivalent to
balanced structures on the category of finite-dimensional `H`-modules, braided by `r`. The balancing
element `v` corresponds to `balancedCategory v`, with twist `m ↦ v⁻¹ • m`, and a twist `θ` to the
inverse of the value of `θ` at `1`, computed on the regular module. -/
def balancingElementEquivBalancedCategory :
    r.BalancingElement ≃ @BalancedCategory (FiniteHopfModuleCat k H) _ _ (braidedCategory r) :=
  HopfModuleCat.balancingElementEquivBalancedCategoryFullSubcategory r
    (P := HopfModuleCat.isFinite k H) (A := ofShrink k H H) (ofShrinkEquiv k H H).symm

/-! By definition, `balancingElementEquivBalancedCategory r` is
`HopfModuleCat.balancingElementEquivBalancedCategoryFullSubcategory r` for the full monoidal
subcategory of finite-dimensional modules and the regular module `ofShrink k H H`, and
`braidedCategory r` is the restriction of `HopfModuleCat.braidedCategory r` to it. So each lemma
below is the corresponding lemma for full monoidal subcategories. -/

/-- The balanced structure of a balancing element `b` under `balancingElementEquivBalancedCategory`
is `balancedCategory b`. -/
@[simp]
theorem balancingElementEquivBalancedCategory_apply (b : r.BalancingElement) :
    balancingElementEquivBalancedCategory r b = balancedCategory b := by
  rw [balancedCategory_def]
  exact HopfModuleCat.balancingElementEquivBalancedCategoryFullSubcategory_apply _ b

variable (T : @BalancedCategory (FiniteHopfModuleCat k H) _ _ (braidedCategory r))

/-- The balancing element of a twist `θ` on finite-dimensional modules is the value of `θ⁻¹` at `1`,
computed on any copy of the regular module. -/
theorem coe_balancingElementEquivBalancedCategory_symm_v {A : FiniteHopfModuleCat k H}
    (e : H ≃ₗ[H] A) :
    (((balancingElementEquivBalancedCategory r).symm T).v : H) =
      e.symm ((T.twist.inv.app A).hom.hom (e 1)) :=
  HopfModuleCat.coe_balancingElementEquivBalancedCategoryFullSubcategory_symm_v _ T e

/-- The inverse of the balancing element of a twist `θ` on finite-dimensional modules is the value
of `θ` at `1`, computed on any copy of the regular module. -/
theorem coe_balancingElementEquivBalancedCategory_symm_v_inv {A : FiniteHopfModuleCat k H}
    (e : H ≃ₗ[H] A) :
    (↑((balancingElementEquivBalancedCategory r).symm T).v⁻¹ : H) =
      e.symm ((T.twist.hom.app A).hom.hom (e 1)) :=
  HopfModuleCat.coe_balancingElementEquivBalancedCategoryFullSubcategory_symm_v_inv _ T e

/-- Every twist on the category of finite-dimensional modules over a finite-dimensional bialgebra is
the action of the inverse of its balancing element. -/
theorem twist_hom_app_hom_hom_apply (M : FiniteHopfModuleCat k H) (m : M) :
    (T.twist.hom.app M).hom.hom m =
      (↑((balancingElementEquivBalancedCategory r).symm T).v⁻¹ : H) • m :=
  HopfModuleCat.fullSubcategory_twist_hom_app_hom_hom_apply _ T M m

/-- The inverse of every twist on the category of finite-dimensional modules over a
finite-dimensional bialgebra is the action of its balancing element. -/
theorem twist_inv_app_hom_hom_apply (M : FiniteHopfModuleCat k H) (m : M) :
    (T.twist.inv.app M).hom.hom m =
      (((balancingElementEquivBalancedCategory r).symm T).v : H) • m :=
  HopfModuleCat.fullSubcategory_twist_inv_app_hom_hom_apply _ T M m

end Finite

end TauCeti.FiniteHopfModuleCat
