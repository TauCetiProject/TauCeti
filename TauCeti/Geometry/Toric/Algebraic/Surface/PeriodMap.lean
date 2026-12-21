/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.GroupTheory.Divisible
public import TauCeti.LinearAlgebra.BilinearMap.Multilinear
public import TauCeti.Algebra.Category.ModuleCat.Ext.QuotientRange
public import TauCeti.Algebra.Homology.Ext.Basic
import TauCeti.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.Group.Hom.Instances
import TauCeti.Algebra.Group.Hom.Instances
import TauCeti.Algebra.Group.Subgroup.Ker
import TauCeti.LinearAlgebra.Basis.DiagonalTorus.Basic
import TauCeti.LinearAlgebra.Submodule.Primitive
public import TauCeti.LinearAlgebra.FreeModule.Smith.HomCokernel
public import TauCeti.Geometry.Toric.Algebraic.Surface.RayCycle

import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# The toric period map and rational orbits

Let `u : RayCycle ω n ι` be a ray cycle in a rank-two lattice `N` with orientation `ω`, and let
`j : κ → ι` assign to each of finitely many interior blow-up centres its boundary component.
Writing `V = Fintype.linearCombination ℤ (u ∘ j) : (κ → ℤ) →ₗ[ℤ] N`, this file develops the
point-level torus action on `(κ → Aˣ)`, the period map `t ↦ (x ↦ ∏ i, (-(t i)⁻¹) ^ (x i))` into
`Hom(ker V, Aˣ)`, and the rational-orbit cokernel `coker(T(A) → T_V(A))`, together with its
`Ext¹` and Smith normal form descriptions, vanishing over algebraically closed fields and for
torsion-free quotients, and finite-extension trivialization.

## References

* M. Gross, P. Hacking, and S. Keel, *Moduli of surfaces with an anti-canonical cycle*,
  Compositio Math. 151 (2015), Proposition 2.9 and Corollary 2.10.
* R. Friedman, *On the geometry of anticanonical pairs*, arXiv:1502.02560, Theorem 3.17.
-/

public section
open CategoryTheory CategoryTheory.Abelian Module
open scoped BigOperators
/-- A character sends a finite integral combination to the product of the corresponding powers. -/
theorem MonoidHom.map_ofAdd_sum_zsmul {M G κ : Type*} [AddCommGroup M] [CommGroup G]
    [Fintype κ] (χ : Multiplicative M →* G) (x : κ → ℤ) (v : κ → M) :
    χ (Multiplicative.ofAdd (∑ i, x i • v i)) =
      ∏ i, χ (Multiplicative.ofAdd (v i)) ^ x i := by
  rw [ofAdd_sum, map_prod]
  exact Finset.prod_congr rfl fun _ _ ↦ by rw [ofAdd_zsmul, map_zpow]

namespace TauCeti.SplitTorus

variable {N : Type*} [AddCommGroup N] {κ : Type*} [Fintype κ] (v : κ → N)
  {A : Type*} [CommRing A]

/-- Each vector belongs to the range of the combination map. -/
theorem mem_range_linearCombination (i : κ) :
    v i ∈ LinearMap.range (Fintype.linearCombination ℤ v) := by
  rw [Fintype.range_linearCombination]
  exact Submodule.subset_span (Set.mem_range_self i)
/-- The inclusion `T_V(A) ↪ (κ → Aˣ)` sending `s` to `i ↦ s (v_i)`. -/
noncomputable def imagePointsMap :
    (Multiplicative (LinearMap.range (Fintype.linearCombination ℤ v)) →* Aˣ) →* (κ → Aˣ) :=
  { toFun := fun s i ↦ s (Multiplicative.ofAdd ⟨v i, mem_range_linearCombination v i⟩)
    map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
/-- The inclusion into point tuples evaluates the character at the chosen vector. -/
@[simp] theorem imagePointsMap_apply
    (s : Multiplicative (LinearMap.range (Fintype.linearCombination ℤ v)) →* Aˣ)
    (i : κ) :
    imagePointsMap v s i =
      s (Multiplicative.ofAdd ⟨v i, mem_range_linearCombination v i⟩) := (rfl)

/-- `imagePointsMap` is injective. -/
theorem imagePointsMap_injective : Function.Injective (imagePointsMap v (A := A)) := by
  classical
  refine (injective_iff_map_eq_one _).mpr fun s hs ↦ MonoidHom.ext fun x ↦ ?_
  obtain ⟨⟨z, y, hy⟩, rfl⟩ := Multiplicative.ofAdd.surjective x
  have hsum : (⟨z, ⟨y, hy⟩⟩ : LinearMap.range (Fintype.linearCombination ℤ v)) =
      ∑ i : κ, y i • ⟨v i, mem_range_linearCombination v i⟩ :=
    Subtype.ext (by simpa [Fintype.linearCombination_apply] using hy.symm)
  rw [hsum, MonoidHom.map_ofAdd_sum_zsmul]
  exact Finset.prod_eq_one fun i _ ↦ by
    rw [← imagePointsMap_apply, hs, Pi.one_apply, one_zpow]

/-- The homomorphism `t ↦ (x ↦ ∏ i, t i ^ x i)` on `ker V`.
The period map precomposes this homomorphism with `t ↦ -t⁻¹`. -/
noncomputable def periodHom :
    (κ → Aˣ) →* (Multiplicative (LinearMap.ker (Fintype.linearCombination ℤ v)) →* Aˣ) where
  toFun t :=
    { toFun := fun x ↦ torusCharacter t x.toAdd.val
      map_one' := torusCharacter_zero t
      map_mul' := fun x y ↦ torusCharacter_add t x.toAdd.val y.toAdd.val }
  map_one' := MonoidHom.ext fun x ↦ torusCharacter_one x.toAdd.val
  map_mul' t s := MonoidHom.ext fun x ↦ torusCharacter_mul t s x.toAdd.val
/-- Evaluation of the period homomorphism on a relation of the vectors. -/
@[simp] theorem periodHom_apply (t : κ → Aˣ)
    (x : Multiplicative (LinearMap.ker (Fintype.linearCombination ℤ v))) :
    periodHom v t x = ∏ i : κ, t i ^ (x.toAdd.val i) :=
  torusCharacter_def _ _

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
  torusCharacter_def _ _

/-- The period map is a translation of `t ↦ (periodHom t)⁻¹` by `signChar`. -/
theorem periodMap_eq_signChar_mul_inv (t : κ → Aˣ) :
    periodMap v t = signChar v * (periodHom v t)⁻¹ := by
  have ht : (fun i ↦ -(t i)⁻¹) = (fun _ ↦ (-1 : Aˣ)) * t⁻¹ := by
    funext i
    apply Units.ext
    simp
  rw [periodMap, ht, map_mul, map_inv, signChar]

/-- The kernel of `periodHom` is the image of `T_V(A) ↪ (κ → Aˣ)`. -/
theorem ker_periodHom_eq_range_imagePointsMap :
    (periodHom v (A := A)).ker = (imagePointsMap v (A := A)).range := by
  classical
  let V := Fintype.linearCombination ℤ v
  ext t; refine ⟨fun ht ↦ ?_, fun ⟨s, hs⟩ ↦ hs ▸ MonoidHom.ext fun x ↦ ?_⟩
  · let φ : (κ → ℤ) →+ Additive Aˣ :=
      { toFun := fun x ↦ Additive.ofMul (torusCharacter t x)
        map_zero' := by simp
        map_add' := fun _ _ ↦ by simp [torusCharacter_add] }
    have hker : V.rangeRestrict.toAddMonoidHom.ker ≤ φ.ker := fun x hx ↦
      Additive.toMul.injective (congrArg (· (Multiplicative.ofAdd ⟨x, congrArg Subtype.val hx⟩)) ht)
    let ψ := V.rangeRestrict.toAddMonoidHom.liftOfSurjective V.surjective_rangeRestrict ⟨φ, hker⟩
    refine ⟨ψ.toMultiplicative, funext fun i ↦ ?_⟩
    have hpre : V.rangeRestrict.toAddMonoidHom (Pi.single i 1) =
        ⟨v i, mem_range_linearCombination v i⟩ := Subtype.ext (by
      simp [V, Fintype.linearCombination_apply])
    refine (imagePointsMap_apply v ψ.toMultiplicative i).trans ?_
    rw [← hpre]
    refine (AddMonoidHom.toMultiplicative_apply_apply ψ _).trans ?_
    rw [toAdd_ofAdd]
    rw [show ψ _ = φ (Pi.single i 1) from
      AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _]
    simp [φ]
    rfl
  · simp only [periodHom_apply, imagePointsMap_apply, MonoidHom.one_apply]
    have h0 : (∑ i : κ, x.toAdd.val i •
        (⟨v i, mem_range_linearCombination v i⟩ : LinearMap.range V)) = 0 := Subtype.ext (by
      rw [Submodule.coe_sum]; simp only [SetLike.val_smul]
      exact (Fintype.linearCombination_apply ℤ v x.toAdd.val).symm.trans x.toAdd.property)
    rw [show (1 : Aˣ) = s (Multiplicative.ofAdd 0) by simp, ← h0,
      MonoidHom.map_ofAdd_sum_zsmul]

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
/-- When `N` is torsion-free every character of `ker V` is `periodHom v t` for some `t`. -/
theorem periodHom_surjective [Module.IsTorsionFree ℤ N] :
    Function.Surjective (periodHom v (A := A)) := by
  classical
  let V := Fintype.linearCombination ℤ v
  obtain ⟨Q, hQ⟩ := V.ker.exists_isCompl_iff_isTorsionFree_quotient.mpr inferInstance
  let r := V.ker.projectionOnto Q hQ
  intro χ
  refine ⟨fun i ↦ χ (Multiplicative.ofAdd (r (Pi.single i 1))), MonoidHom.ext fun x ↦ ?_⟩
  have hrx : r x.toAdd.val = x.toAdd := Submodule.projectionOnto_apply_left hQ x.toAdd
  have hx := pi_eq_sum_univ' x.toAdd.val
  rw [periodHom_apply, ← χ.map_ofAdd_sum_zsmul x.toAdd.val (fun i ↦ r (Pi.single i 1))]
  rw [show ∑ i : κ, x.toAdd.val i • r (Pi.single i 1) = x.toAdd by
    conv_rhs => rw [← hrx, hx, map_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ (map_smul r _ _).symm]; rfl
/-- `periodMap` is surjective: every character `ker V →* Aˣ` is the period of some `t : κ → Aˣ`. -/
theorem periodMap_surjective [Module.IsTorsionFree ℤ N] :
    Function.Surjective (periodMap v (A := A)) := fun χ ↦ by
  obtain ⟨t, ht⟩ := periodHom_surjective v (A := A) (signChar v * χ⁻¹)
  refine ⟨t, ?_⟩
  rw [periodMap_eq_signChar_mul_inv, ht]
  rw [mul_inv_rev (signChar v) χ⁻¹, inv_inv χ,
    mul_comm χ (signChar v)⁻¹, ← mul_assoc,
    mul_inv_cancel (signChar v (A := A)), one_mul]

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

variable [Module.Free ℤ N]
/-- Restrict torus characters by first precomposing with determinant duality and
then restricting to the lattice generated by the chosen rays. -/
theorem torusToImagePoints_eq_comp :
    u.torusToImagePoints j (A := A) =
      (MonoidHom.compHom' (LinearMap.range
        (Fintype.linearCombination ℤ (u ∘ j))).subtype.toAddMonoidHom.toMultiplicative).comp
        (MonoidHom.compHom' (u.detDualEquiv hN).toAddEquiv.toMultiplicative.toMonoidHom) := by
  refine MonoidHom.ext fun τ ↦ MonoidHom.ext fun v ↦ ?_
  rw [torusToImagePoints_apply, ← u.detDualEquiv_toLinearMap hN]
  rfl

/-- The stabilizer `ker (torusActionPoints)` is identified with `Hom(N ⧸ range V, Aˣ)`. -/
noncomputable def kerTorusActionPointsEquiv :
    (u.torusActionPoints j (A := A)).ker ≃*
      (Multiplicative (N ⧸ LinearMap.range (Fintype.linearCombination ℤ (u ∘ j))) →* Aˣ) :=
  let S := (LinearMap.range (Fintype.linearCombination ℤ (u ∘ j))).toAddSubgroup.toSubgroup
  let d := (u.detDualEquiv hN).toAddEquiv.toMultiplicative
  let e : (Multiplicative (Module.Dual ℤ N) →* Aˣ) ≃* (Multiplicative N →* Aˣ) :=
    d.symm.monoidHomCongrLeft
  let hmem : ∀ τ, τ ∈ (u.torusActionPoints j (A := A)).ker ↔
      e τ ∈ (MonoidHom.domRestrictHom S Aˣ).ker := fun τ ↦ by
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker, ← u.imagePointsMap_comp_torusToImagePoints j,
      MonoidHom.comp_apply, ← map_one (imagePointsMap (u ∘ j) (A := A)),
      (imagePointsMap_injective (u ∘ j)).eq_iff]
    rw [u.torusToImagePoints_eq_comp hN, MonoidHom.comp_apply]
    exact Iff.rfl
  let e' : (u.torusActionPoints j (A := A)).ker ≃* (MonoidHom.domRestrictHom S Aˣ).ker :=
    { e.toEquiv.subtypeEquiv hmem with map_mul' := fun x y ↦ Subtype.ext (e.map_mul x.val y.val) }
  e'.trans (MonoidHom.domRestrictHomKerEquiv Aˣ S)

@[simp] theorem kerTorusActionPointsEquiv_apply_mk
    (τ : (u.torusActionPoints j (A := A)).ker) (x : N) :
    u.kerTorusActionPointsEquiv hN j τ (Multiplicative.ofAdd (Submodule.Quotient.mk x)) =
      τ.val (Multiplicative.ofAdd (u.detDualEquiv hN x)) := (rfl)

@[simp] theorem kerTorusActionPointsEquiv_symm_apply
    (ψ : Multiplicative (N ⧸ LinearMap.range (Fintype.linearCombination ℤ (u ∘ j))) →* Aˣ)
    (x : Module.Dual ℤ N) :
    ((u.kerTorusActionPointsEquiv hN j).symm ψ).val (Multiplicative.ofAdd x) =
      ψ (Multiplicative.ofAdd (Submodule.Quotient.mk ((u.detDualEquiv hN).symm x))) := (rfl)

omit [Module.Free ℤ N] in
/-- The period map is invariant under the torus action `T(A)`. -/
@[simp] theorem periodMap_torusActionPoints_mul (τ : Multiplicative (Module.Dual ℤ N) →* Aˣ)
    (t : κ → Aˣ) : periodMap (u ∘ j) (u.torusActionPoints j τ * t) = periodMap (u ∘ j) t := by
  exact ((periodMap_eq_iff_existsUnique_imagePointsMap (u ∘ j)).mpr
    ⟨u.torusToImagePoints j τ, by dsimp only; rw [imagePointsMap_torusToImagePoints], fun _ hs ↦
      imagePointsMap_injective (u ∘ j)
        (mul_right_cancel (hs.trans (by rw [imagePointsMap_torusToImagePoints])))⟩).symm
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
fibre of `periodMap`. -/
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
/-- A displacement between two tuples represents their orbit obstruction. -/
theorem orbitObstruction_eq_mk_of_mul_eq {A : Type*} [CommRing A] {t₁ t₂ : κ → Aˣ}
    (h : periodMap (u ∘ j) t₁ = periodMap (u ∘ j) t₂)
    {s : Multiplicative (LinearMap.range (Fintype.linearCombination ℤ (u ∘ j))) →* Aˣ}
    (hs : imagePointsMap (u ∘ j) s * t₁ = t₂) :
    u.orbitObstruction j h = QuotientGroup.mk s :=
  congrArg QuotientGroup.mk
    (((periodMap_eq_iff_existsUnique_imagePointsMap (u ∘ j)).mp h).choose_spec.2 s hs).symm

/-- Two same-period tuples lie in the same `T(A)`-orbit iff their obstruction class is trivial. -/
theorem orbitObstruction_eq_one_iff {A : Type*} [CommRing A] {t₁ t₂ : κ → Aˣ}
    (h : periodMap (u ∘ j) t₁ = periodMap (u ∘ j) t₂) :
    u.orbitObstruction j h = 1 ↔ ∃ τ, u.torusActionPoints j τ * t₁ = t₂ := by
  set hspec := ((periodMap_eq_iff_existsUnique_imagePointsMap (u ∘ j)).mp h).choose_spec
  rw [orbitObstruction, QuotientGroup.eq_one_iff, MonoidHom.mem_range]
  exact ⟨fun ⟨τ, hτ⟩ ↦ ⟨τ, by
      rw [← u.imagePointsMap_comp_torusToImagePoints j, MonoidHom.comp_apply, hτ]
      exact hspec.1⟩,
    fun ⟨τ, hτ⟩ ↦ ⟨τ, hspec.2 _ (by
      dsimp only; rw [← MonoidHom.comp_apply, u.imagePointsMap_comp_torusToImagePoints j]
      exact hτ)⟩⟩

/-- Cocycle identity for the orbit obstruction. -/
theorem orbitObstruction_trans {A : Type*} [CommRing A] {t₁ t₂ t₃ : κ → Aˣ}
    (h₁₂ : periodMap (u ∘ j) t₁ = periodMap (u ∘ j) t₂)
    (h₂₃ : periodMap (u ∘ j) t₂ = periodMap (u ∘ j) t₃) :
    u.orbitObstruction j (h₁₂.trans h₂₃) =
      u.orbitObstruction j h₁₂ * u.orbitObstruction j h₂₃ := by
  have h1 := ((periodMap_eq_iff_existsUnique_imagePointsMap (u ∘ j)).mp h₁₂).choose_spec.1
  have h2 := ((periodMap_eq_iff_existsUnique_imagePointsMap (u ∘ j)).mp h₂₃).choose_spec.1
  have h13 :=
    ((periodMap_eq_iff_existsUnique_imagePointsMap (u ∘ j)).mp (h₁₂.trans h₂₃)).choose_spec.2
  rw [orbitObstruction, orbitObstruction, orbitObstruction, ← QuotientGroup.mk_mul]
  exact congrArg QuotientGroup.mk (h13 _ (by
    dsimp only; rw [map_mul, mul_comm (imagePointsMap (u ∘ j) _), mul_assoc, h1, h2])).symm
/-- Every class in `rationalOrbitCokernel` is realized as an obstruction starting from `t₁`. -/
theorem orbitObstruction_surjective {A : Type*} [CommRing A] (t₁ : κ → Aˣ)
    (c : u.rationalOrbitCokernel j A) :
    ∃ (t₂ : κ → Aˣ) (h : periodMap (u ∘ j) t₁ = periodMap (u ∘ j) t₂),
      u.orbitObstruction j h = c := by
  obtain ⟨s, rfl⟩ := QuotientGroup.mk_surjective c
  have ht : periodMap (u ∘ j) t₁ = periodMap (u ∘ j) (imagePointsMap (u ∘ j) s * t₁) :=
    (periodMap_eq_iff_existsUnique_imagePointsMap (u ∘ j)).mpr
      ⟨s, rfl, fun _ hs' ↦ imagePointsMap_injective (u ∘ j) (mul_right_cancel hs')⟩
  exact ⟨imagePointsMap (u ∘ j) s * t₁, ht, u.orbitObstruction_eq_mk_of_mul_eq j ht rfl⟩
/-- Every period fibre is a single `T(A)`-orbit iff `rationalOrbitCokernel` is trivial. -/
theorem subsingleton_rationalOrbitCokernel_iff {A : Type*} [CommRing A] :
    Subsingleton (u.rationalOrbitCokernel j A) ↔
      ∀ t₁ t₂ : κ → Aˣ, periodMap (u ∘ j) t₁ = periodMap (u ∘ j) t₂ →
        ∃ τ, u.torusActionPoints j τ * t₁ = t₂ := by
  refine ⟨fun _ t₁ t₂ h ↦ (u.orbitObstruction_eq_one_iff j h).mp (Subsingleton.elim _ _),
    fun h ↦ ⟨fun a b ↦ ?_⟩⟩
  obtain ⟨t₂, ht, hobs⟩ := u.orbitObstruction_surjective j 1 (a * b⁻¹)
  exact eq_of_mul_inv_eq_one (hobs ▸ (u.orbitObstruction_eq_one_iff j ht).mpr (h 1 t₂ ht))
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
  let Q := (S →ₗ[ℤ] Additive Aˣ) ⧸ LinearMap.range (S.subtype.lcomp ℤ (Additive Aˣ))
  let eL (M : Type w) [AddCommGroup M] :
      Additive (Multiplicative M →* Aˣ) ≃+ (M →ₗ[ℤ] Additive Aˣ) :=
    AddMonoidHom.toMultiplicativeLeftAddEquiv.symm.trans (addMonoidHomLequivInt ℤ).toAddEquiv
  let res : (Multiplicative N →* Aˣ) →* Multiplicative S →* Aˣ :=
    MonoidHom.compHom' S.subtype.toAddMonoidHom.toMultiplicative
  let e : Additive (u.rationalOrbitCokernel j A) ≃+ Q :=
    (u.rationalOrbitCokernelEquivSubtype hN j A).toAdditive.trans
      (QuotientAddGroup.congr res.range.toAddSubgroup
        (LinearMap.range (S.subtype.lcomp ℤ (Additive Aˣ))).toAddSubgroup (eL S) (by
        ext g
        constructor
        · rintro ⟨_, ⟨τ, rfl⟩, rfl⟩
          exact ⟨eL N (Additive.ofMul τ), rfl⟩
        · rintro ⟨τ, rfl⟩
          exact ⟨_, ⟨Additive.toMul ((eL N).symm τ), rfl⟩, rfl⟩))
  let eAll : Additive (u.rationalOrbitCokernel j A) ≃+
      Ext.{w} (ModuleCat.of ℤ (N ⧸ S)) (ModuleCat.of ℤ (Additive Aˣ)) 1 :=
    let eExt := (LinearMap.extOneQuotientRangeEquiv (R := ℤ) S.subtype_injective
      (Additive Aˣ)).symm
    e.trans ((AddEquiv.mk' eExt.toEquiv eExt.map_add').trans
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
  rfl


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
  have : Module.Finite ℤ N := Module.finite_of_finrank_eq_succ hN
  obtain ⟨_, snf⟩ :=
    (LinearMap.range (Fintype.linearCombination ℤ (u ∘ j))).smithNormalForm (Module.finBasis ℤ N)
  exact (u.rationalOrbitCokernelEquivSubtype hN j A).toEquiv.subsingleton_congr.mpr
    (snf.subsingleton_mulHomCokernel_of_surjective_pow fun i hi ↦
      IsRootableBy.surjective_pow Aˣ ℕ (by omega))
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
  have h1 : snf.mulHomCokernelEquiv Lˣ (QuotientGroup.mk sL) = 1 := funext fun ⟨i, _⟩ ↦ by
    rw [Basis.SmithNormalForm.mulHomCokernelEquiv_mk_apply, Pi.one_apply, QuotientGroup.eq_one_iff]
    exact ⟨Units.mk0 ⟨y i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩ fun h0 ↦
      (s (Multiplicative.ofAdd (snf.bN i))).ne_zero
        ((injective_iff_map_eq_zero _).mp (algebraMap k (AlgebraicClosure k)).injective _
          (by rw [← hy i, show y i = 0 from congrArg Subtype.val h0, zero_pow (hdpos i).ne'])),
      Units.ext (Subtype.ext (hy i))⟩
  obtain ⟨ψ, hψ⟩ := (QuotientGroup.eq_one_iff sL).mp
    ((snf.mulHomCokernelEquiv Lˣ).injective (h1.trans (map_one _).symm))
  let τ := ψ.comp (u.detDualEquiv hN).symm.toAddMonoidHom.toMultiplicative
  have hτ : u.torusToImagePoints j τ = sL := by
    refine Eq.trans ?_ hψ
    rw [u.torusToImagePoints_eq_comp hN, MonoidHom.comp_apply]
    refine MonoidHom.ext fun v ↦ ?_
    change ψ (Multiplicative.ofAdd ((u.detDualEquiv hN).symm
      (u.detDualEquiv hN v.toAdd.val))) = ψ (Multiplicative.ofAdd v.toAdd.val)
    rw [LinearEquiv.symm_apply_apply]
  have hact : u.torusActionPoints j τ = imagePointsMap (u ∘ j) sL := by
    rw [← u.imagePointsMap_comp_torusToImagePoints j, MonoidHom.comp_apply, hτ]
  refine ⟨L, inferInstance, τ, funext fun i ↦ ?_⟩
  rw [hact, Pi.mul_apply, imagePointsMap_apply]
  have hsi := congrFun hs i
  rw [Pi.mul_apply, imagePointsMap_apply] at hsi
  exact (map_mul (Units.map (algebraMap k L).toMonoidHom) _ _).symm.trans
    (congrArg (Units.map (algebraMap k L).toMonoidHom) hsi)

end RationalOrbits
end TauCeti.Toric.RayCycle
