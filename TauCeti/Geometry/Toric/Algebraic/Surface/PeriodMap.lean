/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import TauCeti.Algebra.Category.ModuleCat.Ext.QuotientRange
public import TauCeti.Algebra.Module.Submodule.SmithNormalForm
public import TauCeti.Geometry.Toric.Algebraic.Examples.Hirzebruch
public import TauCeti.Geometry.Toric.Algebraic.Examples.ProjectivePlane
public import TauCeti.LinearAlgebra.Alternating.TopDegree

import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.Polynomial.Basic
import TauCeti.Data.ZMod.FinEquiv
import TauCeti.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The toric period map and rational orbits

Let `u : RayCycle ω n ι` be a ray cycle in a rank-two lattice `N` with orientation `ω`, and let
`j : κ → ι` assign to each of finitely many interior blow-up centres its boundary component.
Writing `V = Fintype.linearCombination ℤ (u ∘ j) : (κ → ℤ) →ₗ[ℤ] N`, this file develops the
point-level torus action on `(κ → Aˣ)`, the period map `t ↦ (x ↦ ∏ i, (-(t i)⁻¹) ^ (x i))` into
`Hom(ker V, Aˣ)`, and the rational-orbit cokernel `coker(T(A) → T_V(A))`, together with its
`Ext¹` and Smith normal form descriptions, vanishing over algebraically closed fields and for
torsion-free quotients, finite-extension trivialization, and checks on `ℙ²`, `F₀`, and `F₂`.

## References

* M. Gross, P. Hacking, and S. Keel, *Moduli of surfaces with an anti-canonical cycle*,
  Compositio Math. 151 (2015), Proposition 2.9 and Corollary 2.10.
* R. Friedman, *On the geometry of anticanonical pairs*, arXiv:1502.02560, Theorem 3.17.
-/

public section
open CategoryTheory CategoryTheory.Abelian Module
open scoped BigOperators
namespace TauCeti.Toric.RayCycle
section CharacterMaps
variable {N : Type*} [AddCommGroup N] {ω : N [⋀^Fin 2]→ₗ[ℤ] ℤ} {n : ℕ} [NeZero n] {ι : Type*}
  [AddTorsor (ZMod n) ι] [Module.Free ℤ N]

/-- The orientation duality `N ≃ₗ[ℤ] Dual ℤ N`, `v ↦ (w ↦ ω ![v, w])`. -/
noncomputable def detDualEquiv (u : RayCycle ω n ι) (hN : Module.finrank ℤ N = 2) :
    N ≃ₗ[ℤ] Module.Dual ℤ N :=
  let i₀ : ι := Classical.choice inferInstance
  ω.dualEquivOfIsUnit hN (x := u i₀) (y := u ((1 : ZMod n) +ᵥ i₀)) (by simp [u.det_succ])
/-- Evaluation of `detDualEquiv`. -/
@[simp] theorem detDualEquiv_apply_apply (u : RayCycle ω n ι) (hN : Module.finrank ℤ N = 2)
    (v w : N) : u.detDualEquiv hN v w = ω ![v, w] :=
  AlternatingMap.dualEquivOfIsUnit_apply_apply _ _ _ v w
/-- The positive character `m_c = ω(u_c, -) ∈ Dual ℤ N` attached to boundary component `c`. -/
noncomputable def positiveCharacter (u : RayCycle ω n ι) (hN : Module.finrank ℤ N = 2) (c : ι) :
    Module.Dual ℤ N := u.detDualEquiv hN (u c)
/-- Evaluation of the positive character `m_c`. -/
@[simp] theorem positiveCharacter_apply (u : RayCycle ω n ι) (hN : Module.finrank ℤ N = 2) (c : ι)
    (w : N) : u.positiveCharacter hN c w = ω ![u c, w] := u.detDualEquiv_apply_apply hN (u c) w

end CharacterMaps
section PeriodMap
variable {N : Type*} [AddCommGroup N] {ω : N [⋀^Fin 2]→ₗ[ℤ] ℤ} {n : ℕ} [NeZero n] {ι : Type*}
  [AddTorsor (ZMod n) ι] (u : RayCycle ω n ι) {κ : Type*} [Fintype κ] (j : κ → ι)
  {A : Type*} [CommRing A]

private theorem mem_range_linearCombination (i : κ) :
    u (j i) ∈ LinearMap.range (Fintype.linearCombination ℤ (u ∘ j)) := by
  classical exact ⟨Pi.single i 1, by simp [Fintype.linearCombination_apply]⟩
/-- The inclusion `T_V(A) ↪ (κ → Aˣ)` sending `s` to `i ↦ s (u_{j(i)})`. -/
noncomputable def imagePointsMap :
    (Multiplicative (LinearMap.range (Fintype.linearCombination ℤ (u ∘ j))) →* Aˣ) →* (κ → Aˣ) :=
  { toFun := fun s i ↦ s (Multiplicative.ofAdd ⟨u (j i), u.mem_range_linearCombination j i⟩)
    map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
/-- `imagePointsMap` is injective. -/
theorem imagePointsMap_injective : Function.Injective (u.imagePointsMap j (A := A)) := by
  classical
  refine (injective_iff_map_eq_one _).mpr fun s hs ↦ MonoidHom.ext fun x ↦ ?_
  obtain ⟨⟨v, y, hy⟩, rfl⟩ := Multiplicative.ofAdd.surjective x
  have hsum : (⟨v, ⟨y, hy⟩⟩ : LinearMap.range (Fintype.linearCombination ℤ (u ∘ j))) =
      ∑ i : κ, y i • ⟨u (j i), u.mem_range_linearCombination j i⟩ :=
    Subtype.ext (by simpa [Fintype.linearCombination_apply] using hy.symm)
  rw [hsum, ofAdd_sum, map_prod]
  exact Finset.prod_eq_one fun i _ ↦ by
    rw [ofAdd_zsmul, map_zpow, show s (Multiplicative.ofAdd
      ⟨u (j i), u.mem_range_linearCombination j i⟩) = 1 from congrFun hs i, one_zpow]

/-- The homomorphism `(κ → Aˣ) →* (Multiplicative (ker V) →* Aˣ)`. -/
noncomputable def periodHom :
    (κ → Aˣ) →* (Multiplicative (LinearMap.ker (Fintype.linearCombination ℤ (u ∘ j))) →* Aˣ) where
  toFun t :=
    { toFun := fun x ↦ ∏ i : κ, (t i) ^ (x.toAdd.val i), map_one' := by simp
      map_mul' := fun _ _ ↦ by
        rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i _ ↦ zpow_add (t i) _ _ }
  map_one' := MonoidHom.ext fun _ ↦ by simp
  map_mul' _ _ := MonoidHom.ext fun _ ↦ by simp [mul_zpow, Finset.prod_mul_distrib]
/-- The sign character `x ↦ ∏ i, (-1 : Aˣ) ^ (x i)` on `ker V`. -/
noncomputable def signChar :
    Multiplicative (LinearMap.ker (Fintype.linearCombination ℤ (u ∘ j))) →* Aˣ :=
  u.periodHom j (fun _ ↦ (-1 : Aˣ))
/-- The **period map** `t ↦ (x ↦ ∏ i, (-(t i)⁻¹) ^ (x i))`. -/
noncomputable def periodMap (t : κ → Aˣ) :
    Multiplicative (LinearMap.ker (Fintype.linearCombination ℤ (u ∘ j))) →* Aˣ :=
  u.periodHom j (fun i ↦ -(t i)⁻¹)
/-- Evaluation of `periodMap`. -/
@[simp] theorem periodMap_apply (t : κ → Aˣ)
    (x : Multiplicative (LinearMap.ker (Fintype.linearCombination ℤ (u ∘ j)))) :
    u.periodMap j t x = ∏ i : κ, (-(t i)⁻¹) ^ (x.toAdd.val i) := (rfl)

/-- The period map is a translation of `t ↦ (periodHom t)⁻¹` by `signChar`. -/
theorem periodMap_eq_signChar_mul_inv (t : κ → Aˣ) :
    u.periodMap j t = u.signChar j * (u.periodHom j t)⁻¹ := MonoidHom.ext fun x ↦ by
  change (∏ i, (-(t i)⁻¹) ^ (x.toAdd.val i)) =
    (∏ i, (-1 : Aˣ) ^ (x.toAdd.val i)) * (∏ i, (t i) ^ (x.toAdd.val i))⁻¹
  rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [← inv_zpow, ← mul_zpow]; exact congrArg (· ^ (x.toAdd.val i)) (by ext; simp)

/-- The kernel of `periodHom` is the image of `T_V(A) ↪ (κ → Aˣ)`. -/
theorem ker_periodHom_eq_range_imagePointsMap :
    (u.periodHom j (A := A)).ker = (u.imagePointsMap j (A := A)).range := by
  classical
  let V := Fintype.linearCombination ℤ (u ∘ j)
  ext t; refine ⟨fun ht ↦ ?_, fun ⟨s, hs⟩ ↦ hs ▸ MonoidHom.ext fun x ↦ ?_⟩
  · let φ : (κ → ℤ) →+ Additive Aˣ :=
      { toFun := fun x ↦ Additive.ofMul (∏ i : κ, (t i) ^ (x i))
        map_zero' := by simp
        map_add' := fun _ _ ↦ Additive.toMul.injective (by
          simp [zpow_add, Finset.prod_mul_distrib]) }
    have hker : V.rangeRestrict.toAddMonoidHom.ker ≤ φ.ker := fun x hx ↦
      Additive.toMul.injective (congrArg (· (Multiplicative.ofAdd ⟨x, congrArg Subtype.val hx⟩)) ht)
    let eQ := QuotientAddGroup.quotientKerEquivOfSurjective V.rangeRestrict.toAddMonoidHom
      V.surjective_rangeRestrict
    let ψ := (QuotientAddGroup.lift _ φ hker).comp eQ.symm.toAddMonoidHom
    refine ⟨ψ.toMultiplicative, funext fun i ↦ ?_⟩
    have hpre : eQ (QuotientAddGroup.mk (Pi.single i 1)) =
        ⟨u (j i), u.mem_range_linearCombination j i⟩ := Subtype.ext (by
      change V (Pi.single i 1) = u (j i); simp [V, Fintype.linearCombination_apply])
    change Additive.toMul (ψ ⟨u (j i), u.mem_range_linearCombination j i⟩) = t i
    rw [← hpre]; change Additive.toMul (QuotientAddGroup.lift _ φ hker (eQ.symm (eQ _))) = t i
    rw [eQ.symm_apply_apply]; simp [φ, Pi.single_apply]
  · change ∏ i : κ, s (Multiplicative.ofAdd ⟨u (j i), u.mem_range_linearCombination j i⟩) ^
      (x.toAdd.val i) = 1
    have h0 : (∑ i : κ, x.toAdd.val i •
        (⟨u (j i), u.mem_range_linearCombination j i⟩ : LinearMap.range V)) = 0 := Subtype.ext (by
      rw [Submodule.coe_sum]; simp only [SetLike.val_smul]
      exact (Fintype.linearCombination_apply ℤ (u ∘ j) x.toAdd.val).symm.trans x.toAdd.property)
    rw [show (1 : Aˣ) = s (Multiplicative.ofAdd 0) by simp, ← h0, ofAdd_sum, map_prod]
    exact Finset.prod_congr rfl fun _ _ ↦ by rw [ofAdd_zsmul, map_zpow]
/-- Two centre tuples have the same period iff they differ by a unique element of `T_V(A)`. -/
theorem periodMap_eq_iff_existsUnique_imagePointsMap {t₁ t₂ : κ → Aˣ} :
    u.periodMap j t₁ = u.periodMap j t₂ ↔ ∃! s, u.imagePointsMap j s * t₁ = t₂ := by
  have h1 : u.periodMap j t₁ = u.periodMap j t₂ ↔ u.periodHom j (t₂ * t₁⁻¹) = 1 := by
    rw [periodMap_eq_signChar_mul_inv, periodMap_eq_signChar_mul_inv, mul_right_inj]
    refine ⟨fun h ↦ MonoidHom.ext fun x ↦ ?_, fun h ↦ MonoidHom.ext fun x ↦ ?_⟩
    · have hx : (u.periodHom j t₁ x)⁻¹ = (u.periodHom j t₂ x)⁻¹ := congrArg (· x) h
      rw [map_mul, map_inv, MonoidHom.mul_apply, MonoidHom.inv_apply, MonoidHom.one_apply,
        inv_inj.mp hx, mul_inv_cancel]
    · have hx := congrArg (· x) h
      rw [map_mul, map_inv, MonoidHom.mul_apply, MonoidHom.inv_apply, MonoidHom.one_apply,
        mul_inv_eq_one] at hx
      change (u.periodHom j t₁ x)⁻¹ = (u.periodHom j t₂ x)⁻¹; rw [hx]
  rw [h1, ← MonoidHom.mem_ker, ker_periodHom_eq_range_imagePointsMap, MonoidHom.mem_range]
  exact ⟨fun ⟨s, hs⟩ ↦ ⟨s, by dsimp only; rw [hs, inv_mul_cancel_right], fun _ hs' ↦
      u.imagePointsMap_injective j (by dsimp only at hs'; rw [hs, ← hs', mul_inv_cancel_right])⟩,
    fun ⟨s, hs, _⟩ ↦ ⟨s, by dsimp only at hs; rw [← hs, mul_inv_cancel_right]⟩⟩
end PeriodMap
section TorusActionPoints
variable {N : Type*} [AddCommGroup N] {ω : N [⋀^Fin 2]→ₗ[ℤ] ℤ} {n : ℕ} [NeZero n] {ι : Type*}
  [AddTorsor (ZMod n) ι] [Module.Free ℤ N] (u : RayCycle ω n ι) (hN : Module.finrank ℤ N = 2)
  {κ : Type*} (j : κ → ι) {A : Type*} [CommRing A]
/-- The point-level torus action `T(A) →* (κ → Aˣ)`, `τ ↦ (i ↦ τ (m_{j(i)}))`. -/
noncomputable def torusActionPoints : (Multiplicative (Module.Dual ℤ N) →* Aˣ) →* (κ → Aˣ) :=
  { toFun := fun τ i ↦ τ (Multiplicative.ofAdd (u.positiveCharacter hN (j i)))
    map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
/-- Evaluation of `torusActionPoints`. -/
@[simp] theorem torusActionPoints_apply (τ : Multiplicative (Module.Dual ℤ N) →* Aˣ) (i : κ) :
    u.torusActionPoints hN j τ i = τ (Multiplicative.ofAdd (u.positiveCharacter hN (j i))) := (rfl)
variable [Fintype κ]

/-- The restriction map `T(A) →* T_V(A)` sending `τ` to `v ↦ τ (ω(v, -))`. -/
noncomputable def torusToImagePoints :
    (Multiplicative (Module.Dual ℤ N) →* Aˣ) →*
      (Multiplicative (LinearMap.range (Fintype.linearCombination ℤ (u ∘ j))) →* Aˣ) :=
  { toFun := fun τ ↦ τ.comp ((u.detDualEquiv hN).toLinearMap ∘ₗ
      (LinearMap.range (Fintype.linearCombination ℤ
        (u ∘ j))).subtype).toAddMonoidHom.toMultiplicative
    map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
/-- The action `T(A) →* (κ → Aˣ)` factors as `T(A) →* T_V(A) ↪ (κ → Aˣ)`. -/
theorem imagePointsMap_comp_torusToImagePoints :
    (u.imagePointsMap j (A := A)).comp (u.torusToImagePoints hN j) = u.torusActionPoints hN j := by
  ext τ i; rfl
/-- The stabilizer `ker (torusActionPoints)` is identified with `Hom(N ⧸ range V, Aˣ)`. -/
noncomputable def kerTorusActionPointsEquiv :
    (u.torusActionPoints hN j (A := A)).ker ≃*
      (Multiplicative (N ⧸ LinearMap.range (Fintype.linearCombination ℤ (u ∘ j))) →* Aˣ) where
  toFun τ := (QuotientAddGroup.lift
    (LinearMap.range (Fintype.linearCombination ℤ (u ∘ j))).toAddSubgroup
    (τ.val.toAdditive.comp (u.detDualEquiv hN).toAddMonoidHom) fun _ ⟨x, hx⟩ ↦
      Additive.toMul.injective <| by
        rw [← hx]; change τ.val (Multiplicative.ofAdd
          (u.detDualEquiv hN (Fintype.linearCombination ℤ (u ∘ j) x))) = 1
        rw [Fintype.linearCombination_apply, map_sum, ofAdd_sum, map_prod]
        exact Finset.prod_eq_one fun i _ ↦ by
          rw [map_zsmul, ofAdd_zsmul, map_zpow]; dsimp only [Function.comp_apply]
          rw [show τ.val (Multiplicative.ofAdd (u.detDualEquiv hN (u (j i)))) = 1 from
            congrFun τ.property i, one_zpow]).toMultiplicative
  map_mul' _ _ := MonoidHom.ext fun q ↦ by
    obtain ⟨q, rfl⟩ := Multiplicative.ofAdd.surjective q
    obtain ⟨_, rfl⟩ := QuotientAddGroup.mk_surjective q; rfl
  invFun ψ := ⟨ψ.comp ((LinearMap.range (Fintype.linearCombination ℤ (u ∘ j))).mkQ ∘ₗ
      (u.detDualEquiv hN).symm.toLinearMap).toAddMonoidHom.toMultiplicative, funext fun i ↦ by
      change ψ (Multiplicative.ofAdd (Submodule.Quotient.mk
        ((u.detDualEquiv hN).symm (u.detDualEquiv hN (u (j i)))))) = 1
      rw [LinearEquiv.symm_apply_apply,
        (Submodule.Quotient.mk_eq_zero _).mpr (u.mem_range_linearCombination j i),
        ofAdd_zero, map_one]⟩
  left_inv τ := Subtype.ext <| MonoidHom.ext fun m ↦ by
    obtain ⟨m, rfl⟩ := Multiplicative.ofAdd.surjective m
    change τ.val (Multiplicative.ofAdd (u.detDualEquiv hN ((u.detDualEquiv hN).symm m))) = _
    rw [LinearEquiv.apply_symm_apply]
  right_inv ψ := MonoidHom.ext fun q ↦ by
    obtain ⟨q, rfl⟩ := Multiplicative.ofAdd.surjective q
    obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective q
    change ψ (Multiplicative.ofAdd (Submodule.Quotient.mk
      ((u.detDualEquiv hN).symm (u.detDualEquiv hN v)))) =
      ψ (Multiplicative.ofAdd (Submodule.Quotient.mk v)); rw [LinearEquiv.symm_apply_apply]
include hN in
/-- `periodHom` is surjective because `range V` is free over `ℤ`. -/
theorem periodHom_surjective : Function.Surjective (u.periodHom j (A := A)) := by
  classical
  have : Module.Finite ℤ N := Module.finite_of_finrank_eq_succ hN
  let V := Fintype.linearCombination ℤ (u ∘ j)
  obtain ⟨_, snf⟩ := (LinearMap.range V).smithNormalForm (Module.finBasis ℤ N)
  have : Module.Free ℤ (LinearMap.range V) := Module.Free.of_basis snf.bN
  obtain ⟨s, hs⟩ := Module.projective_lifting_property V.rangeRestrict LinearMap.id
    V.surjective_rangeRestrict
  let r : (κ → ℤ) →ₗ[ℤ] LinearMap.ker V :=
    ⟨⟨fun x ↦ ⟨x - s (V.rangeRestrict x), LinearMap.mem_ker.mpr <| by
        rw [map_sub]; exact sub_eq_zero.mpr (congrArg (fun f : LinearMap.range V →ₗ[ℤ]
          LinearMap.range V ↦ (f (V.rangeRestrict x)).val) hs).symm⟩,
      fun _ _ ↦ Subtype.ext (by simp [map_add]; abel)⟩,
      fun c x ↦ Subtype.ext (by
        change c • x - s (V.rangeRestrict (c • x)) = c • (x - s (V.rangeRestrict x))
        rw [map_smul, map_smul, smul_sub])⟩
  intro χ
  refine ⟨fun i ↦ χ (Multiplicative.ofAdd (r (Pi.single i 1))), MonoidHom.ext fun x ↦ ?_⟩
  have hrx : r x.toAdd.val = x.toAdd := Subtype.ext <| by
    change x.toAdd.val - s (V.rangeRestrict x.toAdd.val) = x.toAdd.val
    rw [show V.rangeRestrict x.toAdd.val = 0 from Subtype.ext x.toAdd.property, map_zero, sub_zero]
  have hx : x.toAdd.val = ∑ i : κ, x.toAdd.val i • Pi.single i 1 := by ext i; simp [Pi.single_apply]
  change ∏ i : κ, χ (Multiplicative.ofAdd (r (Pi.single i 1))) ^ (x.toAdd.val i) = χ x
  rw [show ∏ i : κ, χ (Multiplicative.ofAdd (r (Pi.single i 1))) ^ (x.toAdd.val i) =
    χ (Multiplicative.ofAdd (∑ i : κ, x.toAdd.val i • r (Pi.single i 1))) by
      rw [ofAdd_sum, map_prod]; exact Finset.prod_congr rfl fun _ _ ↦ by
        rw [ofAdd_zsmul, map_zpow]]
  rw [show ∑ i : κ, x.toAdd.val i • r (Pi.single i 1) = x.toAdd by
    conv_rhs => rw [← hrx, hx, map_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ (map_smul r _ _).symm]; rfl
include hN in
/-- `periodMap` is surjective: every character `ker V →* Aˣ` is the period of some `t : κ → Aˣ`. -/
theorem periodMap_surjective : Function.Surjective (u.periodMap j (A := A)) := fun χ ↦ by
  obtain ⟨t, ht⟩ := u.periodHom_surjective hN j (A := A) (u.signChar j * χ⁻¹)
  exact ⟨t, MonoidHom.ext fun x ↦ by
    rw [periodMap_eq_signChar_mul_inv, ht]
    change u.signChar j x * (u.signChar j x * (χ x)⁻¹)⁻¹ = χ x
    rw [mul_inv_rev, inv_inv, mul_comm (χ x), ← mul_assoc, mul_inv_cancel, one_mul]⟩
/-- The period map is invariant under the torus action `T(A)`. -/
@[simp] theorem periodMap_torusActionPoints_mul (τ : Multiplicative (Module.Dual ℤ N) →* Aˣ)
    (t : κ → Aˣ) : u.periodMap j (u.torusActionPoints hN j τ * t) = u.periodMap j t := by
  have heq : u.imagePointsMap j (u.torusToImagePoints hN j τ) = u.torusActionPoints hN j τ := by
    rw [← MonoidHom.comp_apply, imagePointsMap_comp_torusToImagePoints]
  exact ((u.periodMap_eq_iff_existsUnique_imagePointsMap j).mpr
    ⟨u.torusToImagePoints hN j τ, by dsimp only; rw [heq], fun _ hs ↦
      u.imagePointsMap_injective j (mul_right_cancel (hs.trans (by rw [heq])))⟩).symm
end TorusActionPoints
section RationalOrbits
variable {N : Type*} [AddCommGroup N] {ω : N [⋀^Fin 2]→ₗ[ℤ] ℤ} {n : ℕ} [NeZero n] {ι : Type*}
  [AddTorsor (ZMod n) ι] [Module.Free ℤ N] (u : RayCycle ω n ι) (hN : Module.finrank ℤ N = 2)
  {κ : Type*} [Fintype κ] (j : κ → ι)

private theorem normal_range_mulHom {G M A : Type*} [Group G] [AddCommGroup M] [CommRing A]
    (f : G →* (Multiplicative M →* Aˣ)) : f.range.Normal :=
  ⟨fun a ha g ↦ by rwa [show g * a * g⁻¹ = a from MonoidHom.ext fun x ↦ by
    change g x * a x * (g x)⁻¹ = a x; rw [mul_comm (g x), mul_inv_cancel_right]]⟩
private noncomputable def extCastQuotient {N M : Type} [AddCommGroup N] [AddCommGroup M]
    {S T : Submodule ℤ N} (h : S = T) :
    Ext.{0} (ModuleCat.of ℤ (N ⧸ S)) (ModuleCat.of ℤ M) 1 ≃+
      Ext.{0} (ModuleCat.of ℤ (N ⧸ T)) (ModuleCat.of ℤ M) 1 := by subst h; exact AddEquiv.refl _
/-- The rational-orbit cokernel `coker(T(A) → T_V(A))`, classifying the `T(A)`-orbits inside each
fibre of `periodMap`. -/
abbrev rationalOrbitCokernel (A : Type*) [CommRing A] :=
  (Multiplicative (LinearMap.range (Fintype.linearCombination ℤ (u ∘ j))) →* Aˣ) ⧸
    (u.torusToImagePoints hN j (A := A)).range
private noncomputable def rationalOrbitCokernelEquivSubtype (A : Type*) [CommRing A] :
    u.rationalOrbitCokernel hN j A ≃*
      ((Multiplicative (LinearMap.range (Fintype.linearCombination ℤ (u ∘ j))) →* Aˣ) ⧸
        (MonoidHom.compHom' (LinearMap.range
          (Fintype.linearCombination ℤ (u ∘ j))).subtype.toAddMonoidHom.toMultiplicative :
          (Multiplicative N →* Aˣ) →* _).range) :=
  letI := normal_range_mulHom (u.torusToImagePoints hN j (A := A))
  letI := normal_range_mulHom (MonoidHom.compHom' (LinearMap.range
    (Fintype.linearCombination ℤ (u ∘ j))).subtype.toAddMonoidHom.toMultiplicative :
    (Multiplicative N →* Aˣ) →* _)
  QuotientGroup.quotientMulEquivOfEq <| by
    ext φ
    exact ⟨fun ⟨τ, hτ⟩ ↦ hτ ▸ ⟨τ.comp (u.detDualEquiv hN).toAddMonoidHom.toMultiplicative, rfl⟩,
      fun ⟨ψ, hψ⟩ ↦ hψ ▸ ⟨ψ.comp (u.detDualEquiv hN).symm.toAddMonoidHom.toMultiplicative,
        MonoidHom.ext fun x ↦ by
          obtain ⟨⟨v, _⟩, rfl⟩ := Multiplicative.ofAdd.surjective x
          change ψ (Multiplicative.ofAdd ((u.detDualEquiv hN).symm (u.detDualEquiv hN v))) =
            ψ (Multiplicative.ofAdd v); rw [LinearEquiv.symm_apply_apply]⟩⟩
/-- The unique obstruction class in `rationalOrbitCokernel` separating two same-period tuples. -/
noncomputable def orbitObstruction {A : Type*} [CommRing A] {t₁ t₂ : κ → Aˣ}
    (h : u.periodMap j t₁ = u.periodMap j t₂) : u.rationalOrbitCokernel hN j A :=
  QuotientGroup.mk ((u.periodMap_eq_iff_existsUnique_imagePointsMap j).mp h).choose
/-- Two same-period tuples lie in the same `T(A)`-orbit iff their obstruction class is trivial. -/
theorem orbitObstruction_eq_one_iff {A : Type*} [CommRing A] {t₁ t₂ : κ → Aˣ}
    (h : u.periodMap j t₁ = u.periodMap j t₂) :
    u.orbitObstruction hN j h = 1 ↔ ∃ τ, u.torusActionPoints hN j τ * t₁ = t₂ := by
  have := normal_range_mulHom (u.torusToImagePoints hN j (A := A))
  set hspec := ((u.periodMap_eq_iff_existsUnique_imagePointsMap j).mp h).choose_spec
  rw [orbitObstruction, QuotientGroup.eq_one_iff, MonoidHom.mem_range]
  exact ⟨fun ⟨τ, hτ⟩ ↦ ⟨τ, by
      rw [← u.imagePointsMap_comp_torusToImagePoints hN j, MonoidHom.comp_apply, hτ]
      exact hspec.1⟩,
    fun ⟨τ, hτ⟩ ↦ ⟨τ, hspec.2 _ (by
      dsimp only; rw [← MonoidHom.comp_apply, u.imagePointsMap_comp_torusToImagePoints hN j]
      exact hτ)⟩⟩

/-- Cocycle identity for the orbit obstruction. -/
theorem orbitObstruction_trans {A : Type*} [CommRing A] {t₁ t₂ t₃ : κ → Aˣ}
    (h₁₂ : u.periodMap j t₁ = u.periodMap j t₂) (h₂₃ : u.periodMap j t₂ = u.periodMap j t₃) :
    u.orbitObstruction hN j (h₁₂.trans h₂₃) =
      u.orbitObstruction hN j h₁₂ * u.orbitObstruction hN j h₂₃ := by
  have h1 := ((u.periodMap_eq_iff_existsUnique_imagePointsMap j).mp h₁₂).choose_spec.1
  have h2 := ((u.periodMap_eq_iff_existsUnique_imagePointsMap j).mp h₂₃).choose_spec.1
  have h13 := ((u.periodMap_eq_iff_existsUnique_imagePointsMap j).mp (h₁₂.trans h₂₃)).choose_spec.2
  rw [orbitObstruction, orbitObstruction, orbitObstruction, ← QuotientGroup.mk_mul]
  exact congrArg QuotientGroup.mk (h13 _ (by
    dsimp only; rw [map_mul, mul_comm (u.imagePointsMap j _), mul_assoc, h1, h2])).symm
/-- Every class in `rationalOrbitCokernel` is realized as an obstruction starting from `t₁`. -/
theorem orbitObstruction_surjective {A : Type*} [CommRing A] (t₁ : κ → Aˣ)
    (c : u.rationalOrbitCokernel hN j A) :
    ∃ (t₂ : κ → Aˣ) (h : u.periodMap j t₁ = u.periodMap j t₂), u.orbitObstruction hN j h = c := by
  obtain ⟨s, rfl⟩ := QuotientGroup.mk_surjective c
  have ht : u.periodMap j t₁ = u.periodMap j (u.imagePointsMap j s * t₁) :=
    (u.periodMap_eq_iff_existsUnique_imagePointsMap j).mpr
      ⟨s, rfl, fun _ hs' ↦ u.imagePointsMap_injective j (mul_right_cancel hs')⟩
  exact ⟨u.imagePointsMap j s * t₁, ht, congrArg QuotientGroup.mk
    (((u.periodMap_eq_iff_existsUnique_imagePointsMap j).mp ht).choose_spec.2 s rfl).symm⟩
/-- Every period fibre is a single `T(A)`-orbit iff `rationalOrbitCokernel` is trivial. -/
theorem subsingleton_rationalOrbitCokernel_iff {A : Type*} [CommRing A] :
    Subsingleton (u.rationalOrbitCokernel hN j A) ↔
      ∀ t₁ t₂ : κ → Aˣ, u.periodMap j t₁ = u.periodMap j t₂ →
        ∃ τ, u.torusActionPoints hN j τ * t₁ = t₂ := by
  refine ⟨fun _ t₁ t₂ h ↦ (u.orbitObstruction_eq_one_iff hN j h).mp (Subsingleton.elim _ _),
    fun h ↦ ⟨fun a b ↦ ?_⟩⟩
  obtain ⟨t₂, ht, hobs⟩ := u.orbitObstruction_surjective hN j 1 (a * b⁻¹)
  exact eq_of_mul_inv_eq_one (hobs ▸ (u.orbitObstruction_eq_one_iff hN j ht).mpr (h 1 t₂ ht))
/-- Identification of the rational-orbit cokernel with `Ext¹_ℤ(N ⧸ range V, Additive Aˣ)`
(for `N, A : Type`, matching `ModuleCat.{0} ℤ` in `QuotientRange`). -/
noncomputable def rationalOrbitCokernelEquivExt {N : Type} [AddCommGroup N]
    {ω : N [⋀^Fin 2]→ₗ[ℤ] ℤ} {ι : Type*} [AddTorsor (ZMod n) ι] [Module.Free ℤ N]
    (u : RayCycle ω n ι) (hN : Module.finrank ℤ N = 2) {κ : Type*} [Fintype κ] (j : κ → ι)
    (A : Type) [CommRing A] :
    Additive (u.rationalOrbitCokernel hN j A) ≃ₗ[ℤ]
      Ext.{0} (ModuleCat.of ℤ (N ⧸ LinearMap.range (Fintype.linearCombination ℤ (u ∘ j))))
        (ModuleCat.of ℤ (Additive Aˣ)) 1 :=
  letI := normal_range_mulHom (u.torusToImagePoints hN j (A := A))
  letI : (u.torusToImagePoints hN j (A := A)).range.toAddSubgroup.Normal :=
    ⟨fun a ha g ↦ by rwa [show g + a + -g = a from Additive.toMul.injective (MonoidHom.ext fun x ↦
      by change g.toMul x * a.toMul x * (g.toMul x)⁻¹ = a.toMul x; rw [mul_comm (g.toMul x),
        mul_inv_cancel_right])]⟩
  let S := LinearMap.range (Fintype.linearCombination ℤ (u ∘ j))
  let Q := (S →ₗ[ℤ] Additive Aˣ) ⧸ LinearMap.range (S.subtype.lcomp ℤ (Additive Aˣ))
  let toM {M : Type} [AddCommGroup M] (φ : M →ₗ[ℤ] Additive Aˣ) : Multiplicative M →* Aˣ :=
    ⟨⟨fun x ↦ Additive.toMul (φ x.toAdd), by simp⟩, fun _ _ ↦ by simp⟩
  let toL (φ : Multiplicative S →* Aˣ) : S →ₗ[ℤ] Additive Aˣ :=
    ⟨⟨fun x ↦ Additive.ofMul (φ (Multiplicative.ofAdd x)), fun _ _ ↦ by simp⟩, fun _ _ ↦ by simp⟩
  let e : Additive (u.rationalOrbitCokernel hN j A) ≃ₗ[ℤ] Q := LinearEquiv.ofLinearMap
    (QuotientAddGroup.lift (u.torusToImagePoints hN j (A := A)).range.toAddSubgroup
    { toFun := fun φ ↦ Submodule.Quotient.mk (toL (Additive.toMul φ)), map_zero' := rfl
      map_add' := fun _ _ ↦ rfl } fun φ ⟨τ, hτ⟩ ↦ by
        change Submodule.Quotient.mk (toL (Additive.toMul φ)) = 0
        rw [← hτ, Submodule.Quotient.mk_eq_zero]
        exact ⟨τ.toAdditive.toIntLinearMap.comp (u.detDualEquiv hN).toLinearMap,
          LinearMap.ext fun _ ↦ rfl⟩).toIntLinearMap
    (Submodule.liftQ _ { toFun := fun φ ↦ Additive.ofMul (QuotientGroup.mk (toM φ))
                         map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      fun _ ⟨ψ, hψ⟩ ↦ by
        rw [← hψ]; change (QuotientGroup.mk (toM _) : u.rationalOrbitCokernel hN j A) = 1
        rw [QuotientGroup.eq_one_iff]
        exact ⟨toM (ψ.comp (u.detDualEquiv hN).symm.toLinearMap), MonoidHom.ext fun x ↦ by
          obtain ⟨⟨v, _⟩, rfl⟩ := Multiplicative.ofAdd.surjective x
          change Additive.toMul (ψ ((u.detDualEquiv hN).symm (u.detDualEquiv hN v))) =
            Additive.toMul (ψ v); rw [LinearEquiv.symm_apply_apply]⟩)
    (LinearMap.ext fun q ↦ by obtain ⟨_, rfl⟩ := Submodule.Quotient.mk_surjective _ q; rfl)
    (LinearMap.ext fun q ↦ by obtain ⟨_, rfl⟩ := QuotientGroup.mk_surjective q.toMul; rfl)
  let eAll : Additive (u.rationalOrbitCokernel hN j A) ≃+
      Ext.{0} (ModuleCat.of ℤ (N ⧸ S)) (ModuleCat.of ℤ (Additive Aˣ)) 1 :=
    let eExt := (LinearMap.extOneQuotientRangeModuleEquiv (R := ℤ) S.subtype_injective
      (Additive Aˣ)).symm
    e.toAddEquiv.trans ((AddEquiv.mk' eExt.toEquiv eExt.map_add').trans
      (extCastQuotient (Submodule.range_subtype S)))
  { toEquiv := eAll.toEquiv, map_add' := eAll.map_add'
    map_smul' := fun r x ↦ by exact map_zsmul eAll r x }

/-- **Smith normal form description of the rational-orbit cokernel:**
`rationalOrbitCokernel ≃* ∏_i Aˣ ⧸ (Aˣ)^{d i}` over the elementary divisors `d i > 1`. -/
theorem exists_rationalOrbitCokernelEquivPi {A : Type*} [CommRing A] :
    ∃ (r : ℕ) (d : Fin r → ℕ), (∀ i, 1 < d i) ∧
      Nonempty (u.rationalOrbitCokernel hN j A ≃*
        ∀ i : Fin r, Aˣ ⧸ (powMonoidHom (d i) : Aˣ →* Aˣ).range) := by
  have : Module.Finite ℤ N := Module.finite_of_finrank_eq_succ hN
  obtain ⟨m, snf⟩ :=
    (LinearMap.range (Fintype.linearCombination ℤ (u ∘ j))).smithNormalForm (Module.finBasis ℤ N)
  let I := {i : Fin m // 1 < (snf.a i).natAbs}; let eI := (Fintype.equivFin I).symm
  let ePi : (∀ i : I, Aˣ ⧸ (powMonoidHom (snf.a i.val).natAbs : Aˣ →* Aˣ).range) ≃*
      (∀ i : Fin (Fintype.card I),
        Aˣ ⧸ (powMonoidHom (snf.a (eI i).val).natAbs : Aˣ →* Aˣ).range) :=
    { toEquiv := Equiv.piCongrLeft' (fun i : I ↦
        Aˣ ⧸ (powMonoidHom (snf.a i.val).natAbs : Aˣ →* Aˣ).range) eI.symm
      map_mul' := fun _ _ ↦ rfl }
  exact ⟨Fintype.card I, fun i ↦ (snf.a (eI i).val).natAbs, fun i ↦ (eI i).property,
    ⟨((u.rationalOrbitCokernelEquivSubtype hN j A).trans (snf.mulHomCokernelEquiv Aˣ)).trans ePi⟩⟩
/-- Over any algebraically closed field (of arbitrary characteristic), the rational-orbit cokernel
vanishes because `kˣ` is divisible. -/
theorem subsingleton_rationalOrbitCokernel_of_isAlgClosed (k : Type*) [Field k] [IsAlgClosed k] :
    Subsingleton (u.rationalOrbitCokernel hN j k) := by
  have : Module.Finite ℤ N := Module.finite_of_finrank_eq_succ hN
  obtain ⟨_, snf⟩ :=
    (LinearMap.range (Fintype.linearCombination ℤ (u ∘ j))).smithNormalForm (Module.finBasis ℤ N)
  exact (u.rationalOrbitCokernelEquivSubtype hN j k).toEquiv.subsingleton_congr.mpr
    (snf.subsingleton_mulHomCokernel_of_surjective_pow fun i hi a ↦ by
      have hpos : 0 < (snf.a i).natAbs := by omega
      obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (a : k) hpos
      exact ⟨Units.mk0 b fun h ↦ a.ne_zero (by rw [← hb, h, zero_pow hpos.ne']), Units.ext hb⟩)
/-- When `N ⧸ range V` is torsion-free, the rational-orbit cokernel vanishes over every ring `A`. -/
theorem subsingleton_rationalOrbitCokernel_of_isTorsionFree_quotient
    [Module.IsTorsionFree ℤ (N ⧸ LinearMap.range (Fintype.linearCombination ℤ (u ∘ j)))]
    (A : Type*) [CommRing A] :
    Subsingleton (u.rationalOrbitCokernel hN j A) := by
  have : Module.Finite ℤ N := Module.finite_of_finrank_eq_succ hN
  obtain ⟨_, snf⟩ :=
    (LinearMap.range (Fintype.linearCombination ℤ (u ∘ j))).smithNormalForm (Module.finBasis ℤ N)
  exact (u.rationalOrbitCokernelEquivSubtype hN j A).toEquiv.subsingleton_congr.mpr
    (snf.subsingleton_mulHomCokernel_of_isTorsionFree_quotient (G := Aˣ))
/-- Any two same-period `k`-points share a `T(L)`-orbit over a finite extension `L / k`. -/
theorem exists_sameTorusOrbit_finiteExtension {k : Type*} [Field k] {t₁ t₂ : κ → kˣ}
    (h : u.periodMap j t₁ = u.periodMap j t₂) :
    ∃ (L : IntermediateField k (AlgebraicClosure k)) (_ : FiniteDimensional k L)
      (τ : Multiplicative (Module.Dual ℤ N) →* Lˣ),
      u.torusActionPoints hN j τ * (fun i ↦ Units.map (algebraMap k L).toMonoidHom (t₁ i)) =
        fun i ↦ Units.map (algebraMap k L).toMonoidHom (t₂ i) := by
  have : Module.Finite ℤ N := Module.finite_of_finrank_eq_succ hN
  let S := LinearMap.range (Fintype.linearCombination ℤ (u ∘ j))
  obtain ⟨m, snf⟩ := S.smithNormalForm (Module.finBasis ℤ N)
  obtain ⟨s, hs, _⟩ := (u.periodMap_eq_iff_existsUnique_imagePointsMap j).mp h
  let d : Fin m → ℕ := fun i ↦ (snf.a i).natAbs
  have hdpos (i : Fin m) : 0 < d i := Int.natAbs_pos.mpr (snf.a_ne_zero i)
  choose y hy using fun i : Fin m ↦ IsAlgClosed.exists_pow_nat_eq
    (algebraMap k (AlgebraicClosure k) (s (Multiplicative.ofAdd (snf.bN i)))) (hdpos i)
  let L : IntermediateField k (AlgebraicClosure k) := IntermediateField.adjoin k (Set.range y)
  have : FiniteDimensional k L := IntermediateField.finiteDimensional_adjoin fun _ ⟨i, hi⟩ ↦
    hi ▸ ⟨Polynomial.X ^ d i - Polynomial.C (s (Multiplicative.ofAdd (snf.bN i)) : k),
      Polynomial.monic_X_pow_sub_C _ (hdpos i).ne', by simp [hy i]⟩
  let sL : Multiplicative S →* Lˣ := (Units.map (algebraMap k L).toMonoidHom).comp s
  have h1 : snf.mulHomCokernelEquiv Lˣ (QuotientGroup.mk sL) = 1 := funext fun ⟨i, _⟩ ↦ by
    rw [Basis.SmithNormalForm.mulHomCokernelEquiv_mk_apply, Pi.one_apply, QuotientGroup.eq_one_iff]
    exact ⟨Units.mk0 ⟨y i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩ fun h0 ↦
      (s (Multiplicative.ofAdd (snf.bN i))).ne_zero
        ((injective_iff_map_eq_zero _).mp (algebraMap k (AlgebraicClosure k)).injective _
          (by rw [← hy i, show y i = 0 from congrArg Subtype.val h0, zero_pow (hdpos i).ne'])),
      Units.ext (Subtype.ext (hy i))⟩
  have := normal_range_mulHom (MonoidHom.compHom' (S.subtype.toAddMonoidHom.toMultiplicative) :
    (Multiplicative N →* Lˣ) →* _)
  obtain ⟨ψ, hψ⟩ := (QuotientGroup.eq_one_iff sL).mp
    ((snf.mulHomCokernelEquiv Lˣ).injective (h1.trans (map_one _).symm))
  refine ⟨L, inferInstance, ψ.comp (u.detDualEquiv hN).symm.toAddMonoidHom.toMultiplicative,
    funext fun i ↦ ?_⟩
  change ψ (Multiplicative.ofAdd ((u.detDualEquiv hN).symm (u.detDualEquiv hN (u (j i))))) *
    Units.map (algebraMap k L).toMonoidHom (t₁ i) = _
  rw [LinearEquiv.symm_apply_apply,
    show ψ (Multiplicative.ofAdd (u (j i))) = sL (Multiplicative.ofAdd
      ⟨u (j i), u.mem_range_linearCombination j i⟩) from
      congrFun (congrArg DFunLike.coe hψ)
        (Multiplicative.ofAdd ⟨u (j i), u.mem_range_linearCombination j i⟩)]
  exact (map_mul (Units.map (algebraMap k L).toMonoidHom) _ _).symm.trans
    (congrArg (Units.map (algebraMap k L).toMonoidHom) (congrFun hs i))
end RationalOrbits
section Checks
/-- On `ℙ²` with one centre on each side, `(1, 1, 1) ∈ ker V` has period `-(t₀ t₁ t₂)⁻¹`,
and the rational-orbit cokernel is trivial over every commutative ring `A`. -/
theorem projectivePlane_three_centers_periodMap_check {A : Type*} [CommRing A] (t : ZMod 3 → Aˣ) :
    let x : ZMod 3 → ℤ := fun _ ↦ 1
    let V := Fintype.linearCombination ℤ (projectivePlane ∘ (id : ZMod 3 → ZMod 3))
    ∃ hx : x ∈ LinearMap.ker V,
      projectivePlane.periodMap id t (Multiplicative.ofAdd ⟨x, hx⟩) = -(t 0 * t 1 * t 2)⁻¹ ∧
        Subsingleton (projectivePlane.rationalOrbitCokernel (Module.finrank_fin_fun ℤ) id A) := by
  intro x V
  have hx : x ∈ LinearMap.ker V := by
    rw [LinearMap.mem_ker, Fintype.linearCombination_apply]
    ext i; rw [Finset.sum_apply, ← (ZMod.finEquiv 3).sum_comp]
    fin_cases i <;> simp [Fin.sum_univ_three, x]
  have hrange : LinearMap.range V = ⊤ :=
    eq_top_iff.mpr fun v _ ↦ ⟨fun i ↦ if i = 0 then v 0 else if i = 1 then v 1 else 0, by
      ext i; rw [Fintype.linearCombination_apply, Finset.sum_apply, ← (ZMod.finEquiv 3).sum_comp]
      fin_cases i <;> simp [Fin.sum_univ_three, show (1 : ZMod 3) ≠ 0 by decide,
        show (2 : ZMod 3) ≠ 0 by decide, show (2 : ZMod 3) ≠ 1 by decide]⟩
  have : Module.IsTorsionFree ℤ ((Fin 2 → ℤ) ⧸ LinearMap.range V) := by rw [hrange]; infer_instance
  refine ⟨hx, ?_, projectivePlane.subsingleton_rationalOrbitCokernel_of_isTorsionFree_quotient
      (Module.finrank_fin_fun ℤ) id A⟩
  rw [periodMap_apply, ← (ZMod.finEquiv 3).prod_comp]
  simp only [Fin.prod_univ_three, x, zpow_one, toAdd_ofAdd]; ext; simp [mul_assoc, mul_comm]
/-- On `ℙ¹ × ℙ¹ = F₀` with opposite centres, `(1, 1) ∈ ker V` has period `(t₀ t₁)⁻¹`; over `ℚ`,
`(1, 1)` and `(1, 2)` have distinct periods `1` and `2⁻¹`. -/
theorem hirzebruch_zero_opposite_centers_periodMap_check :
    let j : Fin 2 → ZMod 4 := ![0, 2]; let x : Fin 2 → ℤ := ![1, 1]
    ∃ hx : x ∈ LinearMap.ker (Fintype.linearCombination ℤ (hirzebruch 0 ∘ j)),
      (∀ (A : Type) [CommRing A] (t : Fin 2 → Aˣ),
        (hirzebruch 0).periodMap j t (Multiplicative.ofAdd ⟨x, hx⟩) = (t 0 * t 1)⁻¹) ∧
        (hirzebruch 0).periodMap j (![1, 1] : Fin 2 → ℚˣ) (Multiplicative.ofAdd ⟨x, hx⟩) = 1 ∧
        (hirzebruch 0).periodMap j (![1, Units.mk0 (2 : ℚ) two_ne_zero] : Fin 2 → ℚˣ)
          (Multiplicative.ofAdd ⟨x, hx⟩) = (Units.mk0 (2 : ℚ) two_ne_zero)⁻¹ := by
  intro j x
  have hx : x ∈ LinearMap.ker (Fintype.linearCombination ℤ (hirzebruch 0 ∘ j)) := by
    rw [LinearMap.mem_ker, Fintype.linearCombination_apply, Fin.sum_univ_two]
    ext i; fin_cases i <;> simp [j, x]
  have hf (A : Type) [CommRing A] (t : Fin 2 → Aˣ) :
      (hirzebruch 0).periodMap j t (Multiplicative.ofAdd ⟨x, hx⟩) = (t 0 * t 1)⁻¹ := by
    rw [periodMap_apply, Fin.prod_univ_two]; ext; simp [x, mul_comm]
  exact ⟨hx, hf, by simpa using hf ℚ ![1, 1], by simpa using hf ℚ ![1, Units.mk0 2 two_ne_zero]⟩

private noncomputable def realSignChar : ℝˣ →* Multiplicative (ZMod 2) where
  toFun r := if (0 : ℝ) < r then 1 else Multiplicative.ofAdd 1
  map_one' := by simp
  map_mul' a b := by
    rcases lt_or_gt_of_ne a.ne_zero with ha | ha <;>
      rcases lt_or_gt_of_ne b.ne_zero with hb | hb
    · simp only [Units.val_mul, not_lt.mpr ha.le, not_lt.mpr hb.le, mul_pos_of_neg_of_neg ha hb,
        ite_true, ite_false]; decide
    · simp [not_lt.mpr ha.le, hb, not_lt.mpr (mul_neg_of_neg_of_pos ha hb).le]
    · simp [ha, not_lt.mpr hb.le, not_lt.mpr (mul_neg_of_pos_of_neg ha hb).le]
    · simp [ha, hb, mul_pos ha hb]

private theorem hirzebruchNegTwo_signChar_spec
    (hper : (hirzebruch (-2)).periodMap (![0, 2] : Fin 2 → ZMod 4) (![1, 1] : Fin 2 → ℝˣ) =
      (hirzebruch (-2)).periodMap (![0, 2] : Fin 2 → ZMod 4) (![1, -1] : Fin 2 → ℝˣ)) :
    let u := hirzebruch (-2); let j : Fin 2 → ZMod 4 := ![0, 2]
    let hN : Module.finrank ℤ (Fin 2 → ℤ) = 2 := Module.finrank_fin_fun ℤ
    ∃ χ : (Multiplicative (LinearMap.range (Fintype.linearCombination ℤ (u ∘ j))) →* ℝˣ) →*
        Multiplicative (ZMod 2),
      Function.Surjective χ ∧ χ.ker = (u.torusToImagePoints hN j (A := ℝ)).range ∧
        ∀ s, χ s = realSignChar (u.imagePointsMap j s 0 * u.imagePointsMap j s 1) := by
  intro u j hN
  let χ : (Multiplicative (LinearMap.range (Fintype.linearCombination ℤ (u ∘ j))) →* ℝˣ) →*
      Multiplicative (ZMod 2) :=
    ⟨⟨fun s ↦ realSignChar (u.imagePointsMap j s 0 * u.imagePointsMap j s 1), by simp⟩,
      fun _ _ ↦ by rw [← map_mul]; exact congrArg realSignChar (mul_mul_mul_comm ..)⟩
  have hsum : u.positiveCharacter hN (j 0) + u.positiveCharacter hN (j 1) =
      (-2 : ℤ) • LinearMap.proj 0 := LinearMap.ext fun w ↦ by
    simp [u, j, Matrix.detRowAlternating_fin_two]; ring
  have hsurj : Function.Surjective χ := fun z ↦ by
    obtain ⟨z, rfl⟩ := Multiplicative.ofAdd.surjective z; fin_cases z
    · exact ⟨1, by simp [χ]; rfl⟩
    · obtain ⟨s, hs, _⟩ := (u.periodMap_eq_iff_existsUnique_imagePointsMap j).mp hper
      exact ⟨s, by
        change realSignChar (u.imagePointsMap j s 0 * u.imagePointsMap j s 1) = _
        rw [show u.imagePointsMap j s 0 = 1 by simpa using congrFun hs 0,
          show u.imagePointsMap j s 1 = -1 by simpa using congrFun hs 1, one_mul]
        exact ite_eq_right (by norm_num : ¬ (0 : ℝ) < -1)⟩
  have hker : χ.ker = (u.torusToImagePoints hN j (A := ℝ)).range := by
    ext s; simp only [MonoidHom.mem_ker, MonoidHom.mem_range, χ, MonoidHom.coe_mk, OneHom.coe_mk]
    refine ⟨fun hs ↦ ?_, fun ⟨τ, hτ⟩ ↦ ?_⟩
    · have hp : (0 : ℝ) < (u.imagePointsMap j s 0 * u.imagePointsMap j s 1 : ℝˣ) := by_contra
        fun h ↦ (by decide : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1) ((ite_eq_right h).symm.trans hs)
      let a : ℝˣ := Units.mk0 (Real.sqrt (u.imagePointsMap j s 0 * u.imagePointsMap j s 1))
        (Real.sqrt_ne_zero'.mpr hp)
      let b : ℝˣ := u.imagePointsMap j s 0
      let τ : Multiplicative (Module.Dual ℤ (Fin 2 → ℤ)) →* ℝˣ :=
        ⟨⟨fun φ ↦ a⁻¹ ^ (φ.toAdd ![1, 0]) * b ^ (φ.toAdd ![0, 1]), by simp⟩, fun _ _ ↦ by
          dsimp only; rw [toAdd_mul, LinearMap.add_apply, LinearMap.add_apply, zpow_add, zpow_add,
            mul_mul_mul_comm]⟩
      have hsq : a ^ (2 : ℤ) = u.imagePointsMap j s 0 * u.imagePointsMap j s 1 := by
        exact_mod_cast Units.ext (Real.sq_sqrt hp.le)
      refine ⟨τ, u.imagePointsMap_injective j (funext fun i ↦ ?_)⟩
      rw [← MonoidHom.comp_apply, u.imagePointsMap_comp_torusToImagePoints hN j]
      fin_cases i <;> simp [τ, u, j, b, Matrix.detRowAlternating_fin_two, zpow_neg, hsq]
    · rw [← hτ, show u.imagePointsMap j (u.torusToImagePoints hN j τ) 0 *
          u.imagePointsMap j (u.torusToImagePoints hN j τ) 1 =
          ((τ (Multiplicative.ofAdd (LinearMap.proj 0)))⁻¹) ^ (2 : ℤ) by
        rw [← MonoidHom.comp_apply, u.imagePointsMap_comp_torusToImagePoints hN j,
          torusActionPoints_apply, torusActionPoints_apply, ← map_mul, ← ofAdd_add,
          hsum, ofAdd_zsmul, map_zpow, inv_zpow, zpow_neg]]
      have hpos : (0 : ℝ) < (τ (Multiplicative.ofAdd (LinearMap.proj 0))) ^ 2 :=
        sq_pos_of_ne_zero (τ (Multiplicative.ofAdd (LinearMap.proj 0))).ne_zero
      exact ite_eq_left (by simpa using hpos)
  exact ⟨χ, hsurj, hker, fun _ ↦ rfl⟩

/-- On `F_2` (`hirzebruch (-2)`) with opposite centres `0` and `2`, `ker V` is trivial, `(1, 1)`
and `(1, -1)` share the same period and lie in one `T(ℂ)`-orbit but distinct `T(ℝ)`-orbits, and
the `ℝ`-orbit cokernel has order `2`. -/
theorem hirzebruch_negTwo_rational_vs_complex_orbits_check :
    let u := hirzebruch (-2); let j : Fin 2 → ZMod 4 := ![0, 2]
    let hN : Module.finrank ℤ (Fin 2 → ℤ) = 2 := Module.finrank_fin_fun ℤ
    Subsingleton (LinearMap.ker (Fintype.linearCombination ℤ (u ∘ j))) ∧
      u.periodMap j (![1, 1] : Fin 2 → ℝˣ) = u.periodMap j (![1, -1] : Fin 2 → ℝˣ) ∧
      (∃ τ : Multiplicative (Module.Dual ℤ (Fin 2 → ℤ)) →* ℂˣ,
        u.torusActionPoints hN j τ * (![1, 1] : Fin 2 → ℂˣ) = ![1, -1]) ∧
      (¬ ∃ τ : Multiplicative (Module.Dual ℤ (Fin 2 → ℤ)) →* ℝˣ,
        u.torusActionPoints hN j τ * (![1, 1] : Fin 2 → ℝˣ) = ![1, -1]) ∧
      Nat.card (u.rationalOrbitCokernel hN j ℝ) = 2 := by
  intro u j hN
  have hker : Subsingleton (LinearMap.ker (Fintype.linearCombination ℤ (u ∘ j))) :=
    ⟨fun a b ↦ Subtype.ext (funext fun i ↦ by
      have h0 (x : LinearMap.ker (Fintype.linearCombination ℤ (u ∘ j))) : x.val = 0 := by
        have hx := x.property
        rw [LinearMap.mem_ker, Fintype.linearCombination_apply, Fin.sum_univ_two] at hx
        have e0 := congrFun hx 0; have e1 := congrFun hx 1
        simp [u, j] at e0 e1; ext k; fin_cases k <;> dsimp <;> omega
      exact congrFun ((h0 a).trans (h0 b).symm) i)⟩
  have hper : u.periodMap j (![1, 1] : Fin 2 → ℝˣ) = u.periodMap j (![1, -1] : Fin 2 → ℝˣ) :=
    MonoidHom.ext fun x ↦ by
      simp [show x = 1 from Multiplicative.toAdd.injective (Subsingleton.elim _ _)]
  have hcomplex : ∃ τ : Multiplicative (Module.Dual ℤ (Fin 2 → ℤ)) →* ℂˣ,
      u.torusActionPoints hN j τ * (![1, 1] : Fin 2 → ℂˣ) = ![1, -1] := by
    let τ : Multiplicative (Module.Dual ℤ (Fin 2 → ℤ)) →* ℂˣ :=
      { toFun := fun φ ↦ (Units.mk0 Complex.I Complex.I_ne_zero) ^ (φ.toAdd ![1, 0])
        map_one' := by simp, map_mul' := fun _ _ ↦ by simp [zpow_add] }
    refine ⟨τ, funext fun i ↦ ?_⟩; fin_cases i
    · change τ (Multiplicative.ofAdd (u.positiveCharacter hN 0)) * 1 = 1
      rw [mul_one]; simp [τ, u, Matrix.detRowAlternating_fin_two]
    · change τ (Multiplicative.ofAdd (u.positiveCharacter hN 2)) * 1 = -1
      ext; simp [τ, u, Matrix.detRowAlternating_fin_two]
  obtain ⟨χ, hsurj, hχker, hχ⟩ := hirzebruchNegTwo_signChar_spec hper
  have hreal : ¬ ∃ τ : Multiplicative (Module.Dual ℤ (Fin 2 → ℤ)) →* ℝˣ,
      u.torusActionPoints hN j τ * (![1, 1] : Fin 2 → ℝˣ) = ![1, -1] := by
    rintro ⟨τ, hτ⟩
    have hmem : u.torusToImagePoints hN j τ ∈ χ.ker := hχker.symm ▸ ⟨τ, rfl⟩
    have h0 : u.imagePointsMap j (u.torusToImagePoints hN j τ) 0 = 1 := by
      rw [← MonoidHom.comp_apply, u.imagePointsMap_comp_torusToImagePoints hN j]
      simpa using congrFun hτ 0
    have h1 : u.imagePointsMap j (u.torusToImagePoints hN j τ) 1 = -1 := by
      rw [← MonoidHom.comp_apply, u.imagePointsMap_comp_torusToImagePoints hN j]
      simpa using congrFun hτ 1
    have hbad : χ (u.torusToImagePoints hN j τ) = Multiplicative.ofAdd 1 := by
      rw [hχ]; change realSignChar (u.imagePointsMap j (u.torusToImagePoints hN j τ) 0 *
        u.imagePointsMap j (u.torusToImagePoints hN j τ) 1) = Multiplicative.ofAdd 1
      rw [h0, h1, one_mul]; exact ite_eq_right (by norm_num : ¬ (0 : ℝ) < -1)
    exact (by decide : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1) (hbad.symm.trans hmem)
  have := normal_range_mulHom (u.torusToImagePoints hN j (A := ℝ))
  have hcard : Nat.card (u.rationalOrbitCokernel hN j ℝ) = 2 := by
    rw [Nat.card_congr ((QuotientGroup.quotientMulEquivOfEq hχker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective χ hsurj)).toEquiv]
    simp [Nat.card_eq_fintype_card]
  exact ⟨hker, hper, hcomplex, hreal, hcard⟩
end Checks
end TauCeti.Toric.RayCycle
