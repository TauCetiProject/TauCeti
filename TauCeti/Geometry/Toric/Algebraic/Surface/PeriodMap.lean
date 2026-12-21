/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import TauCeti.LinearAlgebra.Basis.DiagonalTorus.ImagePoints
import TauCeti.GroupTheory.Divisible.Extension
import TauCeti.GroupTheory.QuotientGroup.Basic
import TauCeti.Algebra.Group.PowMonoidHom
public import TauCeti.LinearAlgebra.BilinearMap.Multilinear
public import TauCeti.Algebra.Category.ModuleCat.Ext.QuotientRange
public import TauCeti.Algebra.Homology.Ext.Basic
import TauCeti.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.Group.Hom.Instances
import TauCeti.Algebra.Group.Hom.Instances
import TauCeti.Algebra.Group.Subgroup.Ker
public import TauCeti.LinearAlgebra.FreeModule.Smith.HomCokernel
public import TauCeti.Geometry.Toric.Algebraic.Surface.RayCycle

import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# The toric period map and rational orbits

Let `u : RayCycle ω n ι` be a ray cycle in a rank-two lattice `N` with orientation `ω`, and let
`j : κ → ι` assign to each of finitely many interior blow-up centres its boundary component.
Writing `V = Fintype.linearCombination ℤ (u ∘ j) : (κ → ℤ) →ₗ[ℤ] N`, this file defines the
period map `TauCeti.SplitTorus.periodMap` using the signed inverse convention
`t ↦ (x ↦ ∏ i, (-(t i)⁻¹) ^ (x i))`. Every nonempty fibre is a torsor for `T_V(A)`.
The point-level torus action on `(κ → Aˣ)` preserves the period (`periodMap_torusActionPoints_mul`),
and the orbits in each nonempty period fibre are classified by `coker(T(A) → T_V(A))`.
We describe this cokernel using `Ext¹` and Smith normal form, show it vanishes over algebraically
closed fields and for torsion-free quotients, and trivialize it over finite field extensions.

Here `T(A) = Hom(Dual ℤ N, Aˣ)` (written `Multiplicative (Dual ℤ N) →* Aˣ`)
and `T_V(A) = Hom(range V, Aˣ)`.

## References

* M. Gross, P. Hacking, and S. Keel, *Moduli of surfaces with an anti-canonical cycle*,
  Compositio Math. 151 (2015), Proposition 2.9 and Corollary 2.10.
* R. Friedman, *On the geometry of anticanonical pairs*, arXiv:1502.02560, Theorem 3.17.
-/

public section
open CategoryTheory CategoryTheory.Abelian Module
open scoped BigOperators
namespace TauCeti.SplitTorus

variable {N : Type*} [AddCommGroup N] {κ : Type*} [Fintype κ] (v : κ → N)
  {A : Type*} [CommRing A]

/-- The sign character `x ↦ ∏ i, (-1 : Aˣ) ^ (x i)` on `ker V`. -/
noncomputable def signChar :
    Multiplicative (LinearMap.ker (Fintype.linearCombination ℤ v)) →* Aˣ :=
  periodHom v (fun _ ↦ (-1 : Aˣ))
/-- Evaluation of the sign character on a relation of the vectors. -/
@[simp] theorem signChar_apply
    (x : Multiplicative (LinearMap.ker (Fintype.linearCombination ℤ v))) :
    signChar v (A := A) x = ∏ i : κ, (-1 : Aˣ) ^ (x.toAdd.val i) :=
  periodHom_apply v _ x

/-- The **period map** `t ↦ (x ↦ ∏ i, (-(t i)⁻¹) ^ (x i))`. -/
noncomputable def periodMap (t : κ → Aˣ) :
    Multiplicative (LinearMap.ker (Fintype.linearCombination ℤ v)) →* Aˣ :=
  periodHom v (fun i ↦ -(t i)⁻¹)
/-- Evaluation of `periodMap`. -/
@[simp] theorem periodMap_apply (t : κ → Aˣ)
    (x : Multiplicative (LinearMap.ker (Fintype.linearCombination ℤ v))) :
    periodMap v t x = ∏ i : κ, (-(t i)⁻¹) ^ (x.toAdd.val i) :=
  periodHom_apply v _ x

/-- The period map is a translation of `t ↦ (periodHom t)⁻¹` by `signChar`. -/
theorem periodMap_eq_signChar_mul_inv (t : κ → Aˣ) :
    periodMap v t = signChar v * (periodHom v t)⁻¹ := by
  have ht : (fun i ↦ -(t i)⁻¹) = (fun _ ↦ (-1 : Aˣ)) * t⁻¹ := by
    funext i
    apply Units.ext
    simp
  rw [periodMap, ht, map_mul, map_inv, signChar]

/-- Translating a tuple by an image-group point preserves its period. -/
@[simp] theorem periodMap_imagePointsMap_mul
    (s : Multiplicative (LinearMap.range (Fintype.linearCombination ℤ v)) →* Aˣ)
    (t : κ → Aˣ) : periodMap v (imagePointsMap v s * t) = periodMap v t := by
  simp only [periodMap_eq_signChar_mul_inv, map_mul, periodHom_imagePointsMap]
  rw [one_mul (periodHom v t)]

/-- Two centre tuples have the same period iff they differ by a unique element of `T_V(A)`. -/
theorem periodMap_eq_iff_existsUnique_imagePointsMap {t₁ t₂ : κ → Aˣ} :
    periodMap v t₁ = periodMap v t₂ ↔ ∃! s, imagePointsMap v s * t₁ = t₂ := by
  have h1 : periodMap v t₁ = periodMap v t₂ ↔
      t₂ / t₁ ∈ (periodHom v (A := A)).ker := by
    rw [periodMap_eq_signChar_mul_inv, periodMap_eq_signChar_mul_inv, mul_right_inj,
      MonoidHom.div_mem_ker_iff]
    exact ⟨fun h ↦ (inv_injective h).symm, fun h ↦ congrArg Inv.inv h.symm⟩
  rw [h1, ker_periodHom_eq_range_imagePointsMap, MonoidHom.mem_range, div_eq_mul_inv]
  exact ⟨fun ⟨s, hs⟩ ↦ ⟨s, by dsimp only; rw [hs, inv_mul_cancel_right], fun _ hs' ↦
      imagePointsMap_injective v (by dsimp only at hs'; rw [hs, ← hs', mul_inv_cancel_right])⟩,
    fun ⟨s, hs, _⟩ ↦ ⟨s, by dsimp only at hs; rw [← hs, mul_inv_cancel_right]⟩⟩
/-- When the image of the combination map is torsion-free, every character of its kernel is
a period. -/
theorem periodMap_surjective
    [Module.IsTorsionFree ℤ (LinearMap.range (Fintype.linearCombination ℤ v))] :
    Function.Surjective (periodMap v (A := A)) := fun χ ↦ by
  obtain ⟨t, ht⟩ := periodHom_surjective v (A := A) (signChar v * χ⁻¹)
  refine ⟨t, ?_⟩
  rw [periodMap_eq_signChar_mul_inv, ht, mul_inv_rev (signChar v) χ⁻¹, inv_inv χ]
  exact mul_inv_cancel_comm_assoc (signChar v) χ

end TauCeti.SplitTorus

namespace TauCeti.Toric.RayCycle
open TauCeti.SplitTorus

universe w
section TorusActionPoints
variable {N : Type*} [AddCommGroup N] {ω : N [⋀^Fin 2]→ₗ[ℤ] ℤ} {n : ℕ} [NeZero n] {ι : Type*}
  [AddTorsor (ZMod n) ι] (u : RayCycle ω n ι) (hN : Module.finrank ℤ N = 2)
  {κ : Type*} (j : κ → ι) {A : Type*} [CommRing A]
/-- The point-level torus action `T(A) →* (κ → Aˣ)`, `τ ↦ (i ↦ τ (m_{j(i)}))`. -/
noncomputable def torusActionPoints : (Multiplicative (Module.Dual ℤ N) →* Aˣ) →* (κ → Aˣ) :=
  { toFun := fun τ i ↦ τ (Multiplicative.ofAdd (u.positiveCharacter (j i)))
    map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
/-- Evaluation of `torusActionPoints`. -/
@[simp] theorem torusActionPoints_apply (τ : Multiplicative (Module.Dual ℤ N) →* Aˣ) (i : κ) :
    u.torusActionPoints j τ i = τ (Multiplicative.ofAdd (u.positiveCharacter (j i))) := (rfl)
variable [Fintype κ]

/-- The restriction map `T(A) →* T_V(A)` sending `τ` to `v ↦ τ (ω(v, -))`. -/
noncomputable def torusToImagePoints :
    (Multiplicative (Module.Dual ℤ N) →* Aˣ) →*
      (Multiplicative (LinearMap.range (Fintype.linearCombination ℤ (u ∘ j))) →* Aˣ) :=
  { toFun := fun τ ↦ τ.comp (ω.toMultilinearMap.toBilinMap ∘ₗ
      (LinearMap.range (Fintype.linearCombination ℤ
        (u ∘ j))).subtype).toAddMonoidHom.toMultiplicative
    map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
/-- The restricted torus point evaluates the character on the determinant dual of the input. -/
@[simp] theorem torusToImagePoints_apply (τ : Multiplicative (Module.Dual ℤ N) →* Aˣ)
    (v : Multiplicative (LinearMap.range (Fintype.linearCombination ℤ (u ∘ j)))) :
    u.torusToImagePoints j τ v =
      τ (Multiplicative.ofAdd (ω.toMultilinearMap.toBilinMap v.toAdd.val)) := (rfl)

/-- The action `T(A) →* (κ → Aˣ)` factors as `T(A) →* T_V(A) ↪ (κ → Aˣ)`. -/
theorem imagePointsMap_comp_torusToImagePoints :
    (imagePointsMap (u ∘ j) (A := A)).comp (u.torusToImagePoints j) = u.torusActionPoints j := by
  ext τ i
  rw [MonoidHom.comp_apply, imagePointsMap_apply, torusToImagePoints_apply,
    torusActionPoints_apply, toAdd_ofAdd]
  congr 2
  ext w; simp

/-- Evaluating a restricted torus point gives its action on the chosen rays. -/
@[simp] theorem imagePointsMap_torusToImagePoints (τ : Multiplicative (Module.Dual ℤ N) →* Aˣ) :
    imagePointsMap (u ∘ j) (u.torusToImagePoints j τ) = u.torusActionPoints j τ :=
  DFunLike.congr_fun (u.imagePointsMap_comp_torusToImagePoints j) τ

-- Both quotients use the coset relation of the same subgroup, written with different type tags.
private def multiplicativeQuotientEquiv (P : Submodule ℤ N) :
    Multiplicative (N ⧸ P) ≃* (Multiplicative N ⧸ P.toAddSubgroup.toSubgroup) :=
  MulEquiv.refl _

private theorem multiplicativeQuotientEquiv_mk (P : Submodule ℤ N) (x : N) :
    multiplicativeQuotientEquiv P (Multiplicative.ofAdd (Submodule.Quotient.mk x)) =
      QuotientGroup.mk (Multiplicative.ofAdd x) := (rfl)

private theorem multiplicativeQuotientEquiv_symm_mk (P : Submodule ℤ N) (x : N) :
    (multiplicativeQuotientEquiv P).symm (QuotientGroup.mk (Multiplicative.ofAdd x)) =
      Multiplicative.ofAdd (Submodule.Quotient.mk x) :=
  (multiplicativeQuotientEquiv P).symm_apply_eq.mpr (multiplicativeQuotientEquiv_mk P x).symm

variable [Module.Free ℤ N]
/-- Restrict torus characters by first precomposing with determinant duality and
then restricting to the lattice generated by the chosen rays. -/
theorem torusToImagePoints_eq_comp :
    u.torusToImagePoints j (A := A) =
      (MonoidHom.compHom' (LinearMap.range
        (Fintype.linearCombination ℤ (u ∘ j))).subtype.toAddMonoidHom.toMultiplicative).comp
        (MonoidHom.compHom' (u.detDualEquiv hN).toAddEquiv.toMultiplicative.toMonoidHom) := by
  refine MonoidHom.ext fun τ ↦ MonoidHom.ext fun v ↦ ?_
  rw [torusToImagePoints_apply, ← u.detDualEquiv_toLinearMap hN, MonoidHom.comp_apply,
    MonoidHom.compHom'_apply_apply, MonoidHom.compHom'_apply_apply,
    AddMonoidHom.coe_toMultiplicative]
  rw [MulEquiv.coe_toMonoidHom, Function.comp_apply, Function.comp_apply]
  apply congrArg τ
  -- Multiplicative evaluation applies the additive equivalence to the underlying lattice vector.
  change Multiplicative.ofAdd ((u.detDualEquiv hN).toAddEquiv v.toAdd.val) =
    Multiplicative.ofAdd ((u.detDualEquiv hN).toAddEquiv (Multiplicative.ofAdd v.toAdd.val).toAdd)
  rw [toAdd_ofAdd]

private theorem torusToImagePoints_eq_domRestrictHom
    (τ : Multiplicative (Module.Dual ℤ N) →* Aˣ) :
    let S := (LinearMap.range (Fintype.linearCombination ℤ (u ∘ j))).toAddSubgroup.toSubgroup
    let d := (u.detDualEquiv hN).toAddEquiv.toMultiplicative
    u.torusToImagePoints j τ = MonoidHom.domRestrictHom S Aˣ (d.symm.monoidHomCongrLeft τ) := by
  intro S d
  refine MonoidHom.ext fun x ↦ ?_
  rw [u.torusToImagePoints_eq_comp hN, MonoidHom.comp_apply,
    MonoidHom.compHom'_apply_apply, MonoidHom.compHom'_apply_apply,
    MonoidHom.domRestrictHom_apply, MulEquiv.monoidHomCongrLeft_apply,
    MulEquiv.symm_symm]
  -- The inclusion of the subgroup of the multiplicative lattice is the tagged inclusion.
  rfl

private theorem mem_ker_torusActionPoints_iff (τ : Multiplicative (Module.Dual ℤ N) →* Aˣ) :
    let S := (LinearMap.range (Fintype.linearCombination ℤ (u ∘ j))).toAddSubgroup.toSubgroup
    let d := (u.detDualEquiv hN).toAddEquiv.toMultiplicative
    τ ∈ (u.torusActionPoints j (A := A)).ker ↔
      d.symm.monoidHomCongrLeft τ ∈ (MonoidHom.domRestrictHom S Aˣ).ker := by
  intro S d
  have heq : u.torusToImagePoints j τ =
      MonoidHom.domRestrictHom S Aˣ (d.symm.monoidHomCongrLeft τ) :=
    u.torusToImagePoints_eq_domRestrictHom hN j τ
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker, ← heq, ← u.imagePointsMap_comp_torusToImagePoints j,
    MonoidHom.comp_apply]
  exact map_eq_one_iff _ (imagePointsMap_injective (u ∘ j))

/-- The stabilizer `ker (torusActionPoints)` is identified with `Hom(N ⧸ range V, Aˣ)`. -/
noncomputable def kerTorusActionPointsEquiv :
    (u.torusActionPoints j (A := A)).ker ≃*
      (Multiplicative (N ⧸ LinearMap.range (Fintype.linearCombination ℤ (u ∘ j))) →* Aˣ) :=
  let P := LinearMap.range (Fintype.linearCombination ℤ (u ∘ j))
  let S := P.toAddSubgroup.toSubgroup
  let d := (u.detDualEquiv hN).toAddEquiv.toMultiplicative
  let e : (Multiplicative (Module.Dual ℤ N) →* Aˣ) ≃* (Multiplicative N →* Aˣ) :=
    d.symm.monoidHomCongrLeft
  let e' : (u.torusActionPoints j (A := A)).ker ≃* (MonoidHom.domRestrictHom S Aˣ).ker :=
    { e.toEquiv.subtypeEquiv (u.mem_ker_torusActionPoints_iff hN j) with
      map_mul' := fun x y ↦ Subtype.ext (e.map_mul x.val y.val) }
  (e'.trans (MonoidHom.domRestrictHomKerEquiv Aˣ S)).trans
    (multiplicativeQuotientEquiv P).symm.monoidHomCongrLeft

-- The forward quotient lift evaluates on representatives by applying determinant duality.
@[simp] theorem kerTorusActionPointsEquiv_apply_mk
    (τ : (u.torusActionPoints j (A := A)).ker) (x : N) :
    u.kerTorusActionPointsEquiv hN j τ (Multiplicative.ofAdd (Submodule.Quotient.mk x)) =
      τ.val (Multiplicative.ofAdd (u.detDualEquiv hN x)) := by
  let P := LinearMap.range (Fintype.linearCombination ℤ (u ∘ j))
  let S := P.toAddSubgroup.toSubgroup
  let d := (u.detDualEquiv hN).toAddEquiv.toMultiplicative
  let τ' : (MonoidHom.domRestrictHom S Aˣ).ker :=
    ⟨d.symm.monoidHomCongrLeft τ.val, (u.mem_ker_torusActionPoints_iff hN j τ.val).mp τ.property⟩
  simp only [kerTorusActionPointsEquiv, MulEquiv.trans_apply, MulEquiv.monoidHomCongrLeft_apply,
    MulEquiv.symm_symm, MonoidHom.comp_apply]
  -- Identify the subtype component and expose the representative passed to the quotient lift.
  change MonoidHom.domRestrictHomKerEquiv Aˣ S τ'
    (multiplicativeQuotientEquiv P (Multiplicative.ofAdd (Submodule.Quotient.mk x))) = _
  rw [multiplicativeQuotientEquiv_mk, MonoidHom.domRestrictHomKerEquiv_apply_coe]
  change d.symm.monoidHomCongrLeft τ.val (Multiplicative.ofAdd x) = _
  rw [MulEquiv.monoidHomCongrLeft_apply, MulEquiv.symm_symm, MonoidHom.comp_apply]
  rfl

-- The inverse lift precomposes with inverse determinant duality and the quotient map.
@[simp] theorem kerTorusActionPointsEquiv_symm_apply
    (ψ : Multiplicative (N ⧸ LinearMap.range (Fintype.linearCombination ℤ (u ∘ j))) →* Aˣ)
    (x : Module.Dual ℤ N) :
    ((u.kerTorusActionPointsEquiv hN j).symm ψ).val (Multiplicative.ofAdd x) =
      ψ (Multiplicative.ofAdd (Submodule.Quotient.mk ((u.detDualEquiv hN).symm x))) := by
  simp only [kerTorusActionPointsEquiv, MulEquiv.symm_trans_apply,
    MulEquiv.symm_monoidHomCongrLeft, MulEquiv.symm_symm]
  let d := (u.detDualEquiv hN).toAddEquiv.toMultiplicative
  let P := LinearMap.range (Fintype.linearCombination ℤ (u ∘ j))
  let S := P.toAddSubgroup.toSubgroup
  -- Forget the subgroup proof, then evaluate the precomposition at the transported vector.
  change ((MonoidHom.domRestrictHomKerEquiv Aˣ S).symm
    ((multiplicativeQuotientEquiv P).monoidHomCongrLeft ψ)).val
      (d.symm (Multiplicative.ofAdd x)) = _
  rw [MonoidHom.domRestrictHomKerEquiv_symm_coe_apply, MulEquiv.monoidHomCongrLeft_apply,
    MonoidHom.comp_apply]
  -- The quotient map takes the multiplicative tag of the inverse dual vector.
  change ψ ((multiplicativeQuotientEquiv P).symm
      (QuotientGroup.mk (Multiplicative.ofAdd ((u.detDualEquiv hN).symm x)))) = _
  rw [multiplicativeQuotientEquiv_symm_mk]

omit [Module.Free ℤ N] in
/-- The period map is invariant under the torus action `T(A)`. -/
@[simp] theorem periodMap_torusActionPoints_mul (τ : Multiplicative (Module.Dual ℤ N) →* Aˣ)
    (t : κ → Aˣ) : periodMap (u ∘ j) (u.torusActionPoints j τ * t) = periodMap (u ∘ j) t := by
  rw [← imagePointsMap_torusToImagePoints]
  exact periodMap_imagePointsMap_mul _ _ _
end TorusActionPoints
-- Specialize the commutative-group instance before elaborating the nested Hom quotients.
local instance {G H : Type*} [Group G] [CommGroup H] (S : Subgroup (G →* H)) :
    S.Normal := Subgroup.normal_of_isMulCommutative S

local instance {G H : Type*} [Group G] [CommGroup H] (S : AddSubgroup (Additive (G →* H))) :
    S.Normal := AddSubgroup.normal_of_isAddCommutative S

section RationalOrbits
variable {N : Type*} [AddCommGroup N] {ω : N [⋀^Fin 2]→ₗ[ℤ] ℤ} {n : ℕ} [NeZero n] {ι : Type*}
  [AddTorsor (ZMod n) ι] (u : RayCycle ω n ι) (hN : Module.finrank ℤ N = 2)
  {κ : Type*} [Fintype κ] (j : κ → ι)

/-- The rational-orbit cokernel `coker(T(A) → T_V(A))`, classifying the `T(A)`-orbits inside each
nonempty fibre of `periodMap`. -/
abbrev rationalOrbitCokernel (A : Type*) [CommRing A] :=
  (Multiplicative (LinearMap.range (Fintype.linearCombination ℤ (u ∘ j))) →* Aˣ) ⧸
    (u.torusToImagePoints j (A := A)).range

private noncomputable def rationalOrbitCokernelEquivSubtype [Module.Free ℤ N]
    (A : Type*) [CommRing A] :
    u.rationalOrbitCokernel j A ≃*
      ((Multiplicative (LinearMap.range (Fintype.linearCombination ℤ (u ∘ j))) →* Aˣ) ⧸
        (MonoidHom.compHom' (LinearMap.range
          (Fintype.linearCombination ℤ (u ∘ j))).subtype.toAddMonoidHom.toMultiplicative :
          (Multiplicative N →* Aˣ) →* _).range) :=
  QuotientGroup.quotientMulEquivOfEq <| by
    let d := (u.detDualEquiv hN).toAddEquiv.toMultiplicative
    rw [u.torusToImagePoints_eq_comp hN, MonoidHom.range_comp_of_surjective _ _
      (MonoidHom.compHom'_bijective d.bijective).surjective]
/-- The unique obstruction class in `rationalOrbitCokernel` separating two same-period tuples. -/
noncomputable def orbitObstruction {A : Type*} [CommRing A] {t₁ t₂ : κ → Aˣ}
    (h : periodMap (u ∘ j) t₁ = periodMap (u ∘ j) t₂) : u.rationalOrbitCokernel j A :=
  QuotientGroup.mk ((periodMap_eq_iff_existsUnique_imagePointsMap (u ∘ j)).mp h).choose
private theorem orbitObstruction_spec {A : Type*} [CommRing A] {t₁ t₂ : κ → Aˣ}
    (h : periodMap (u ∘ j) t₁ = periodMap (u ∘ j) t₂) :
    let s := ((periodMap_eq_iff_existsUnique_imagePointsMap (u ∘ j)).mp h).choose
    imagePointsMap (u ∘ j) s * t₁ = t₂ ∧ u.orbitObstruction j h = QuotientGroup.mk s :=
  ⟨((periodMap_eq_iff_existsUnique_imagePointsMap (u ∘ j)).mp h).choose_spec.1, rfl⟩

/-- A displacement between two tuples represents their orbit obstruction. -/
theorem orbitObstruction_eq_mk_of_mul_eq {A : Type*} [CommRing A] {t₁ t₂ : κ → Aˣ}
    (h : periodMap (u ∘ j) t₁ = periodMap (u ∘ j) t₂)
    {s : Multiplicative (LinearMap.range (Fintype.linearCombination ℤ (u ∘ j))) →* Aˣ}
    (hs : imagePointsMap (u ∘ j) s * t₁ = t₂) :
    u.orbitObstruction j h = QuotientGroup.mk s := by
  obtain ⟨hmul, hmk⟩ := u.orbitObstruction_spec j h
  have heq := imagePointsMap_injective (u ∘ j) (mul_right_cancel (hmul.trans hs.symm))
  rw [hmk, heq]

/-- Two same-period tuples lie in the same `T(A)`-orbit iff their obstruction class is trivial. -/
theorem orbitObstruction_eq_one_iff {A : Type*} [CommRing A] {t₁ t₂ : κ → Aˣ}
    (h : periodMap (u ∘ j) t₁ = periodMap (u ∘ j) t₂) :
    u.orbitObstruction j h = 1 ↔ ∃ τ, u.torusActionPoints j τ * t₁ = t₂ := by
  constructor
  · obtain ⟨hmul, hmk⟩ := u.orbitObstruction_spec j h
    rw [hmk, QuotientGroup.eq_one_iff, MonoidHom.mem_range]
    rintro ⟨τ, hτ⟩
    exact ⟨τ, by rwa [← imagePointsMap_torusToImagePoints, hτ]⟩
  · rintro ⟨τ, hτ⟩
    rw [u.orbitObstruction_eq_mk_of_mul_eq j h (s := u.torusToImagePoints j τ) (by
      simpa only [imagePointsMap_torusToImagePoints] using hτ), QuotientGroup.eq_one_iff]
    exact ⟨τ, rfl⟩

/-- Cocycle identity for the orbit obstruction. -/
theorem orbitObstruction_trans {A : Type*} [CommRing A] {t₁ t₂ t₃ : κ → Aˣ}
    (h₁₂ : periodMap (u ∘ j) t₁ = periodMap (u ∘ j) t₂)
    (h₂₃ : periodMap (u ∘ j) t₂ = periodMap (u ∘ j) t₃) :
    u.orbitObstruction j (h₁₂.trans h₂₃) =
      u.orbitObstruction j h₁₂ * u.orbitObstruction j h₂₃ := by
  obtain ⟨h₁, hm₁⟩ := u.orbitObstruction_spec j h₁₂
  obtain ⟨h₂, hm₂⟩ := u.orbitObstruction_spec j h₂₃
  rw [hm₁, hm₂, ← QuotientGroup.mk_mul]
  apply u.orbitObstruction_eq_mk_of_mul_eq
  rw [map_mul, mul_comm (imagePointsMap (u ∘ j) _), mul_assoc, h₁, h₂]

/-- Every class in `rationalOrbitCokernel` is realized as an obstruction starting from `t₁`. -/
theorem orbitObstruction_surjective {A : Type*} [CommRing A] (t₁ : κ → Aˣ)
    (c : u.rationalOrbitCokernel j A) :
    ∃ (t₂ : κ → Aˣ) (h : periodMap (u ∘ j) t₁ = periodMap (u ∘ j) t₂),
      u.orbitObstruction j h = c := by
  obtain ⟨s, rfl⟩ := QuotientGroup.mk_surjective c
  have ht := (periodMap_imagePointsMap_mul (u ∘ j) s t₁).symm
  exact ⟨imagePointsMap (u ∘ j) s * t₁, ht, u.orbitObstruction_eq_mk_of_mul_eq j ht rfl⟩
/-- Every nonempty period fibre is a single `T(A)`-orbit iff `rationalOrbitCokernel` is trivial. -/
theorem subsingleton_rationalOrbitCokernel_iff {A : Type*} [CommRing A] :
    Subsingleton (u.rationalOrbitCokernel j A) ↔
      ∀ t₁ t₂ : κ → Aˣ, periodMap (u ∘ j) t₁ = periodMap (u ∘ j) t₂ →
        ∃ τ, u.torusActionPoints j τ * t₁ = t₂ := by
  refine ⟨fun _ t₁ t₂ h ↦ (u.orbitObstruction_eq_one_iff j h).mp (Subsingleton.elim _ _),
    fun h ↦ ⟨fun a b ↦ ?_⟩⟩
  obtain ⟨t₂, ht, hobs⟩ := u.orbitObstruction_surjective j 1 (a * b⁻¹)
  exact eq_of_mul_inv_eq_one (hobs ▸ (u.orbitObstruction_eq_one_iff j ht).mpr (h 1 t₂ ht))
private noncomputable def rationalOrbitCokernelEquivLinearQuotient {N : Type w} [AddCommGroup N]
    {ω : N [⋀^Fin 2]→ₗ[ℤ] ℤ} {ι : Type*} [AddTorsor (ZMod n) ι] [Module.Free ℤ N]
    (u : RayCycle ω n ι) (hN : Module.finrank ℤ N = 2) {κ : Type*} [Fintype κ] (j : κ → ι)
    (A : Type w) [CommRing A] :
    let S := LinearMap.range (Fintype.linearCombination ℤ (u ∘ j))
    Additive (u.rationalOrbitCokernel j A) ≃+
      ((S →ₗ[ℤ] Additive Aˣ) ⧸ LinearMap.range (S.subtype.lcomp ℤ (Additive Aˣ))) :=
  let S := LinearMap.range (Fintype.linearCombination ℤ (u ∘ j))
  let eL (M : Type w) [AddCommGroup M] :
      Additive (Multiplicative M →* Aˣ) ≃+ (M →ₗ[ℤ] Additive Aˣ) :=
    AddMonoidHom.toMultiplicativeLeftAddEquiv.symm.trans (addMonoidHomLequivInt ℤ).toAddEquiv
  let res : (Multiplicative N →* Aˣ) →* Multiplicative S →* Aˣ :=
    MonoidHom.compHom' S.subtype.toAddMonoidHom.toMultiplicative
  (u.rationalOrbitCokernelEquivSubtype hN j A).toAdditive.trans
    (QuotientAddGroup.congr res.range.toAddSubgroup
      (LinearMap.range (S.subtype.lcomp ℤ (Additive Aˣ))).toAddSubgroup (eL S) (by
      ext g
      constructor
      · rintro ⟨_, ⟨τ, rfl⟩, rfl⟩
        exact ⟨eL N (Additive.ofMul τ), rfl⟩
      · rintro ⟨τ, rfl⟩
        exact ⟨_, ⟨Additive.toMul ((eL N).symm τ), rfl⟩, rfl⟩))

private theorem rationalOrbitCokernelEquivLinearQuotient_mk {N : Type w} [AddCommGroup N]
    {ω : N [⋀^Fin 2]→ₗ[ℤ] ℤ} {ι : Type*} [AddTorsor (ZMod n) ι] [Module.Free ℤ N]
    (u : RayCycle ω n ι) (hN : Module.finrank ℤ N = 2) {κ : Type*} [Fintype κ] (j : κ → ι)
    (A : Type w) [CommRing A]
    (s : Multiplicative (LinearMap.range (Fintype.linearCombination ℤ (u ∘ j))) →* Aˣ) :
    u.rationalOrbitCokernelEquivLinearQuotient hN j A (Additive.ofMul (QuotientGroup.mk s)) =
      Submodule.Quotient.mk s.toAdditiveRight.toIntLinearMap := by
  -- The additive quotient and submodule quotient use the same class of the linearized character.
  rfl

/-- Identification of the rational-orbit cokernel with `Ext¹_ℤ(N ⧸ range V, Additive Aˣ)`
for `N` and `A` in the same universe `w`. -/
noncomputable def rationalOrbitCokernelEquivExt {N : Type w} [AddCommGroup N]
    {ω : N [⋀^Fin 2]→ₗ[ℤ] ℤ} {ι : Type*} [AddTorsor (ZMod n) ι] [Module.Free ℤ N]
    (u : RayCycle ω n ι) (hN : Module.finrank ℤ N = 2) {κ : Type*} [Fintype κ] (j : κ → ι)
    (A : Type w) [CommRing A] :
    Additive (u.rationalOrbitCokernel j A) ≃ₗ[ℤ]
      Ext.{w} (ModuleCat.of ℤ (N ⧸ LinearMap.range (Fintype.linearCombination ℤ (u ∘ j))))
        (ModuleCat.of ℤ (Additive Aˣ)) 1 :=
  let S := LinearMap.range (Fintype.linearCombination ℤ (u ∘ j))
  let eAll : Additive (u.rationalOrbitCokernel j A) ≃+
      Ext.{w} (ModuleCat.of ℤ (N ⧸ S)) (ModuleCat.of ℤ (Additive Aˣ)) 1 :=
    let eExt := (LinearMap.extOneQuotientRangeEquiv (R := ℤ) S.subtype_injective
      (Additive Aˣ)).symm
    (u.rationalOrbitCokernelEquivLinearQuotient hN j A).trans
      ((AddEquiv.mk' eExt.toEquiv eExt.map_add').trans
        (TauCeti.extAddEquivOfIso
          (Submodule.quotEquivOfEq _ _ (Submodule.range_subtype S)).toModuleIso
          (Iso.refl (ModuleCat.of ℤ (Additive Aˣ))) 1))
  eAll.toIntLinearEquiv
/-- A representative maps to the class of the presentation pushed out by its linear character. -/
@[simp] theorem rationalOrbitCokernelEquivExt_mk {N : Type w} [AddCommGroup N]
    {ω : N [⋀^Fin 2]→ₗ[ℤ] ℤ} {ι : Type*} [AddTorsor (ZMod n) ι] [Module.Free ℤ N]
    (u : RayCycle ω n ι) (hN : Module.finrank ℤ N = 2) {κ : Type*} [Fintype κ] (j : κ → ι)
    (A : Type w) [CommRing A]
    (s : Multiplicative (LinearMap.range (Fintype.linearCombination ℤ (u ∘ j))) →* Aˣ) :
    let S := LinearMap.range (Fintype.linearCombination ℤ (u ∘ j))
    u.rationalOrbitCokernelEquivExt hN j A (Additive.ofMul (QuotientGroup.mk s)) =
      TauCeti.extAddEquivOfIso
        (Submodule.quotEquivOfEq _ _ (Submodule.range_subtype S)).toModuleIso
        (Iso.refl (ModuleCat.of ℤ (Additive Aˣ))) 1
        ((LinearMap.extOneQuotientRangeEquiv (R := ℤ) S.subtype_injective (Additive Aˣ)).symm
          (Submodule.Quotient.mk s.toAdditiveRight.toIntLinearMap)) := by
  simp only [rationalOrbitCokernelEquivExt, AddEquiv.coe_toIntLinearEquiv, AddEquiv.trans_apply,
    rationalOrbitCokernelEquivLinearQuotient_mk, AddEquiv.mk', AddEquiv.coe_mk,
    LinearEquiv.coe_toEquiv]

variable [Module.Free ℤ N]
/-- The nonunit diagonal entries of a Smith normal form of the lattice generated by
the chosen rays give the power quotients in the rational-orbit cokernel. -/
noncomputable def rationalOrbitCokernelEquivPi {ι' : Type*} {r : ℕ}
    (snf : Basis.SmithNormalForm
      (LinearMap.range (Fintype.linearCombination ℤ (u ∘ j))) ι' r)
    (A : Type*) [CommRing A] :
    u.rationalOrbitCokernel j A ≃*
      ∀ i : {i : Fin r // 1 < (snf.a i).natAbs},
        Aˣ ⧸ (powMonoidHom (snf.a i.val).natAbs : Aˣ →* Aˣ).range :=
  (u.rationalOrbitCokernelEquivSubtype hN j A).trans (snf.mulHomCokernelEquiv Aˣ)

/-- The Smith coordinate of an obstruction representative is its value on the corresponding
basis vector, modulo the associated power subgroup. -/
@[simp] theorem rationalOrbitCokernelEquivPi_mk_apply {ι' : Type*} {r : ℕ}
    (snf : Basis.SmithNormalForm
      (LinearMap.range (Fintype.linearCombination ℤ (u ∘ j))) ι' r)
    (A : Type*) [CommRing A]
    (s : Multiplicative (LinearMap.range (Fintype.linearCombination ℤ (u ∘ j))) →* Aˣ)
    (i : {i : Fin r // 1 < (snf.a i).natAbs}) :
    u.rationalOrbitCokernelEquivPi hN j snf A (QuotientGroup.mk s) i =
      QuotientGroup.mk (s (Multiplicative.ofAdd (snf.bN i.val))) := by
  rw [rationalOrbitCokernelEquivPi, MulEquiv.trans_apply, rationalOrbitCokernelEquivSubtype,
    QuotientGroup.quotientMulEquivOfEq_mk, Basis.SmithNormalForm.mulHomCokernelEquiv_mk_apply]

include hN
/-- Over a commutative ring with divisible unit group, the rational-orbit cokernel vanishes. -/
theorem subsingleton_rationalOrbitCokernel_of_isRootableBy (A : Type*) [CommRing A]
    [IsRootableBy Aˣ ℕ] : Subsingleton (u.rationalOrbitCokernel j A) := by
  let S := LinearMap.range (Fintype.linearCombination ℤ (u ∘ j))
  apply (u.rationalOrbitCokernelEquivSubtype hN j A).toEquiv.subsingleton_congr.mpr
  apply QuotientGroup.subsingleton_iff.mpr
  apply MonoidHom.range_eq_top.mpr
  intro χ
  exact MonoidHom.exists_comp_eq_of_injective_of_isRootableBy
    (f := S.subtype.toAddMonoidHom.toMultiplicative) S.subtype_injective χ

/-- When `N ⧸ range V` is torsion-free, the rational-orbit cokernel vanishes over every
commutative ring `A`. -/
theorem subsingleton_rationalOrbitCokernel_of_isTorsionFree_quotient
    [Module.IsTorsionFree ℤ (N ⧸ LinearMap.range (Fintype.linearCombination ℤ (u ∘ j)))]
    (A : Type*) [CommRing A] :
    Subsingleton (u.rationalOrbitCokernel j A) := by
  have : Module.Finite ℤ N := Module.finite_of_finrank_eq_succ hN
  obtain ⟨_, snf⟩ :=
    (LinearMap.range (Fintype.linearCombination ℤ (u ∘ j))).smithNormalForm (Module.finBasis ℤ N)
  exact (u.rationalOrbitCokernelEquivSubtype hN j A).toEquiv.subsingleton_congr.mpr
    (snf.subsingleton_mulHomCokernel_of_isTorsionFree_quotient (G := Aˣ))
/-- Any two same-period `k`-points share a `T(L)`-orbit over a finite extension `L / k`. -/
theorem exists_sameTorusOrbit_finiteExtension {k : Type*} [Field k] {t₁ t₂ : κ → kˣ}
    (h : periodMap (u ∘ j) t₁ = periodMap (u ∘ j) t₂) :
    ∃ (L : IntermediateField k (AlgebraicClosure k)) (_ : FiniteDimensional k L)
      (τ : Multiplicative (Module.Dual ℤ N) →* Lˣ),
      u.torusActionPoints j τ * (fun i ↦ Units.map (algebraMap k L).toMonoidHom (t₁ i)) =
        fun i ↦ Units.map (algebraMap k L).toMonoidHom (t₂ i) := by
  have : Module.Finite ℤ N := Module.finite_of_finrank_eq_succ hN
  let S := LinearMap.range (Fintype.linearCombination ℤ (u ∘ j))
  obtain ⟨m, snf⟩ := S.smithNormalForm (Module.finBasis ℤ N)
  obtain ⟨s, hs, _⟩ := (periodMap_eq_iff_existsUnique_imagePointsMap (u ∘ j)).mp h
  let d : Fin m → ℕ := fun i ↦ (snf.a i).natAbs
  have hdpos (i : Fin m) : 0 < d i := Int.natAbs_pos.mpr (snf.a_ne_zero i)
  choose y hy using fun i : Fin m ↦ IsAlgClosed.exists_pow_nat_eq
    (algebraMap k (AlgebraicClosure k) (s (Multiplicative.ofAdd (snf.bN i)))) (hdpos i)
  let L : IntermediateField k (AlgebraicClosure k) := IntermediateField.adjoin k (Set.range y)
  have : FiniteDimensional k L :=
    IntermediateField.finiteDimensional_adjoin fun x _ ↦ Algebra.IsIntegral.isIntegral x
  let sL : Multiplicative S →* Lˣ := (Units.map (algebraMap k L).toMonoidHom).comp s
  have h1 : u.rationalOrbitCokernelEquivPi hN j snf L (QuotientGroup.mk sL) = 1 :=
    funext fun ⟨i, _⟩ ↦ by
      rw [rationalOrbitCokernelEquivPi_mk_apply, Pi.one_apply,
        powMonoidHom_range_mk_eq_one_iff_exists_pow]
      exact ⟨⟨y i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩, Subtype.ext (hy i)⟩
  obtain ⟨τ, hτ⟩ := (QuotientGroup.eq_one_iff sL).mp
    ((u.rationalOrbitCokernelEquivPi hN j snf L).injective (h1.trans (map_one _).symm))
  have hact : u.torusActionPoints j τ = imagePointsMap (u ∘ j) sL := by
    rw [← u.imagePointsMap_torusToImagePoints j τ, hτ]
  refine ⟨L, inferInstance, τ, funext fun i ↦ ?_⟩
  rw [hact, Pi.mul_apply, imagePointsMap_apply]
  have hsi := congrFun hs i
  rw [Pi.mul_apply, imagePointsMap_apply] at hsi
  exact (map_mul (Units.map (algebraMap k L).toMonoidHom) _ _).symm.trans
    (congrArg (Units.map (algebraMap k L).toMonoidHom) hsi)

end RationalOrbits
end TauCeti.Toric.RayCycle
