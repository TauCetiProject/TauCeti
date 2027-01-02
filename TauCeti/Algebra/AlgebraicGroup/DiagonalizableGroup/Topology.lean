/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Units
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Basic
public import TauCeti.Topology.Algebra.PointTopology.Basic
import TauCeti.Algebra.AlgebraicGroup.CharacterValue

/-!
# The point topology on a diagonalizable group

Let `A` be a commutative `R`-algebra with a topology. The points of the diagonalizable group `D(G)`
with values in `A` are the homomorphisms `G →* Aˣ` (`TauCeti.DiagonalizableGroup.pointsMulEquiv`).
This file shows that the value of a point at an element of `G` depends continuously on the point,
for the point topology and the units topology. If `A` is a topological semiring, then a map to the
points is continuous exactly when its values at all elements of `G` are, and the points of
`D(ℤ) = 𝔾ₘ` are `Aˣ` as a topological group. If `G` is free abelian and `A` is a topological
semiring, the values on a basis of `G` describe the topology completely
(`TauCeti.SplitTorus.isHomeomorph_pointsMulEquiv_trans_charEquiv`).

## Main definitions

* `TauCeti.DiagonalizableGroup.unitsContinuousMulEquiv`: the points of `D(ℤ)` are the units, as a
  topological group.

## Main results

* `TauCeti.DiagonalizableGroup.continuous_pointsMulEquiv_apply`: the value of a point at a character
  depends continuously on the point.
* `TauCeti.DiagonalizableGroup.continuous_iff_pointsMulEquiv`: continuity of a map to the points can
  be tested on characters.
-/

public section

open WithConv TauCeti.PointTopology

namespace TauCeti.DiagonalizableGroup

variable {R A G : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A] [TopologicalSpace A]
  [Group G]

/-- The value of a point of a diagonalizable group `D(G)` at a character `g` of the group depends
continuously on the point, for the point topology and the units topology. -/
@[fun_prop]
theorem continuous_pointsMulEquiv_apply (g : G) :
    Continuous fun x : WithConv (MonoidAlgebra R G →ₐ[R] A) ↦ pointsMulEquiv x g :=
  (GroupLike.continuous_characterValue (A := A) (⟨.single g 1,
    MonoidAlgebra.isGroupLikeElem_single_one _⟩ : GroupLike R (MonoidAlgebra R G))).congr
      fun x ↦ Units.ext (by simp)

/-- **Continuity of a family of points of a diagonalizable group** can be tested on characters: a
map to the points of `D(G)` is continuous exactly when its value at every `g : G` is continuous as
a map to the units. -/
theorem continuous_iff_pointsMulEquiv [ContinuousAdd A] [ContinuousConstSMul R A] {X : Type*}
    [TopologicalSpace X] {f : X → WithConv (MonoidAlgebra R G →ₐ[R] A)} :
    Continuous f ↔ ∀ g, Continuous fun x ↦ pointsMulEquiv (f x) g := by
  refine ⟨fun hf g ↦ (continuous_pointsMulEquiv_apply g).comp hf, fun hf ↦
    continuous_withConv_iff.2 fun a ↦ ?_⟩
  induction a using MonoidAlgebra.induction_on with
  | of g => exact (Units.continuous_val.comp (hf g)).congr fun x ↦ by simp
  | add a b ha hb => simpa only [map_add] using! ha.add hb
  | smul r a ha => simpa only [map_smul] using! ha.const_smul r

variable (R A) in
/-- **The points of `D(ℤ) = 𝔾ₘ`** are the units, as a topological group. A point goes to its value
at the generator `1` of the character group `ℤ`. For the presentation of `𝔾ₘ` by Laurent polynomials
this is `TauCeti.MultiplicativeGroup.pointsContinuousMulEquiv`. -/
noncomputable def unitsContinuousMulEquiv [IsTopologicalSemiring A] :
    WithConv (MonoidAlgebra R (Multiplicative ℤ) →ₐ[R] A) ≃ₜ* Aˣ where
  toMulEquiv := pointsMulEquiv.trans (zpowersMulHom Aˣ).symm
  continuous_toFun := (continuous_pointsMulEquiv_apply (.ofAdd 1)).congr fun x ↦ by simp
  continuous_invFun := continuous_iff_pointsMulEquiv.2 fun n ↦
    (continuous_zpow n.toAdd).congr fun u ↦ by simp

/-- The unit of a point of `D(ℤ)` is the value of its character at the generator. -/
theorem unitsContinuousMulEquiv_apply [IsTopologicalSemiring A]
    (x : WithConv (MonoidAlgebra R (Multiplicative ℤ) →ₐ[R] A)) :
    unitsContinuousMulEquiv R A x = pointsMulEquiv x (.ofAdd 1) := by
  rw [unitsContinuousMulEquiv, ContinuousMulEquiv.coe_mk, MulEquiv.trans_apply,
    zpowersMulHom_symm_apply]

/-- The unit of a point of `D(ℤ)` is its value on the generator of `R[ℤ]`. -/
@[simp]
theorem coe_unitsContinuousMulEquiv_apply [IsTopologicalSemiring A]
    (x : WithConv (MonoidAlgebra R (Multiplicative ℤ) →ₐ[R] A)) :
    (unitsContinuousMulEquiv R A x : A) = x.ofConv (MonoidAlgebra.single (.ofAdd 1) 1) := by
  rw [unitsContinuousMulEquiv_apply, pointsMulEquiv_apply, charOfPoint_apply_coe]

/-- The character of the point of `D(ℤ)` with unit `u` is `n ↦ u ^ n`. -/
theorem pointsMulEquiv_unitsContinuousMulEquiv_symm_apply [IsTopologicalSemiring A] (u : Aˣ) :
    pointsMulEquiv ((unitsContinuousMulEquiv R A).symm u) = zpowersHom Aˣ u :=
  MonoidHom.ext_mint <| by
    rw [← unitsContinuousMulEquiv_apply, ContinuousMulEquiv.apply_symm_apply, zpowersHom_apply,
      toAdd_ofAdd, zpow_one]

/-- The point of `D(ℤ)` with unit `u` takes the value `u ^ n` at `n`. -/
@[simp]
theorem unitsContinuousMulEquiv_symm_apply_ofConv_single [IsTopologicalSemiring A] (u : Aˣ)
    (n : Multiplicative ℤ) : ((unitsContinuousMulEquiv R A).symm u).ofConv
      (MonoidAlgebra.single n 1) = (u ^ n.toAdd : Aˣ) := by
  rw [← charOfPoint_apply_coe, ← pointsMulEquiv_apply,
    pointsMulEquiv_unitsContinuousMulEquiv_symm_apply, zpowersHom_apply]

end TauCeti.DiagonalizableGroup
