/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.SquareZeroCycle.Rotation
public import TauCeti.LinearAlgebra.IntegralLattice.SquareZeroCycle.Stabilizer
public import TauCeti.LinearAlgebra.IntegralLattice.SquareZeroCycle.Translation.Basic

/-!
# The translation group of a square-zero cycle

Let `C : SquareZeroCycle L n` have components `D_i`, null class `δ = ∑ i, D_i`, cycle lattice
`M = ∑ ℤ D_i`, cycle orthogonal `K = M^⊥`, isotropic quotient `E = δ^⊥ / ℤδ`, projected cycle
`Mbar = M / ℤδ ⊆ E`, and `R = K / ℤδ ⊆ E`. The translation group `𝒯` consists of the
isometries rotating the components that move every vector of `K` by a multiple of `δ`. When
`L` is nondegenerate, these are the rotations acting trivially on `R`, and each `g ∈ 𝒯` has a
translation functional `Λ(g) ∈ R^*` with `g(κ) = κ + Λ(g)(κbar) δ` on `K`.

For nondegenerate `L`, the pair `(Λ(g), rot(g))` determines `g`, so `𝒯` is abelian. Every
functional on `R` is a translation functional when `L` is unimodular and `E` is even.

The remaining results assume that `L` is nondegenerate, that `δ` has a partner `e` with
`e · δ = 1`, and that `E` is even. Under these hypotheses, the possible pairs are exactly the
values of `w ↦ (-(w · -)|_R, c(w))` on `E`, where `c` is the weighted pairing. Since the
kernel of this map is `Mbar`, the translation group is isomorphic to `E / Mbar ≅ δ^⊥ / M`. The
translations fixing every component have functionals exactly `b(R)`, where
`b(η)(κ) = -(η · κ)`. The isometries rotating the components and fixing `K` pointwise are the
translations with `Λ(g) = 0`, and they form a group whose order is the saturation index `s`.

These are the lattice statements behind the translations of the periods of a cycle pair with
`D² = 0` by functionals `λ ∈ R^*`: by
`SquareZeroCycle.map_carrierEquiv_eq_add_translationHom_smul`, precomposing a homomorphism
`a` on `K` with `g ∈ 𝒯` sends `a` to `κ ↦ a(κ) + Λ(g)(κbar) • a(δ)`.

## Main definitions

* `SquareZeroCycle.translationSubgroup`: the subgroup `𝒯` of rotations moving every vector of
  `K` by a multiple of `δ`; for nondegenerate `L`, the rotations acting trivially on `R`.
* `SquareZeroCycle.translationHom`: the translation functional `Λ : 𝒯 → R^*`, for
  nondegenerate `L`.
* `SquareZeroCycle.translationSubgroupEquiv`: the isomorphism `𝒯 ≅ δ^⊥ / M` when `L` is
  nondegenerate, `δ` has a partner `e` with `e · δ = 1`, and `E` is even, sending `g` to the
  class of the displacement `g(e) - e` of any such `e`.

## Main statements

All of these assume that `L` is nondegenerate.

* `SquareZeroCycle.translationHom_prod_rotationHom_injective`: `g ↦ (Λ(g), rot(g))` is
  injective, so `𝒯` is abelian.
* `SquareZeroCycle.exists_translationHom_eq_and_rotationHom_eq_iff`: when `δ` has a partner
  `e` with `e · δ = 1` and `E` is even, its image is the image of `E` under
  `w ↦ (-(w · -)|_R, c(w))`.
* `SquareZeroCycle.translationHom_surjective`: `Λ(𝒯) = R^*` for unimodular `L` with `E` even.
* `SquareZeroCycle.exists_translationHom_eq_and_rotationHom_eq_one_iff`: when `δ` has a partner
  `e` with `e · δ = 1` and `E` is even, the translations fixing every component have
  functionals `b(R)`.
* `SquareZeroCycle.natCard_ker_cycleOrthogonalRestrictHom`: when `δ` has a partner `e` with
  `e · δ = 1` and `E` is even, the isometries rotating the components and fixing `K` pointwise
  form a group of order `s`.

## References

* E. Looijenga, *Rational surfaces with an anti-canonical cycle*, Ann. of Math. 114 (1981).
* R. Friedman, *On the geometry of anticanonical pairs*, arXiv:1502.02560.
-/

public section

open Submodule

namespace TauCeti.IntegralLattice.SquareZeroCycle

variable {V : Type*} [AddCommGroup V] [Module ℚ V] {L : IntegralLattice V}
  {n : ℕ} [NeZero n] (C : SquareZeroCycle L n)

local notation "E" => L.isotropicQuotient C.nullClass
local notation "P" => L.integralForm.orthogonal (ℤ ∙ C.nullClass)

/-! ## The translation subgroup -/

/-- The translation group `𝒯`: isometries rotating the components that move every vector of
the cycle orthogonal `K` by a multiple of the null class. For nondegenerate `L` these are the
rotations acting trivially on `R = K / ℤδ`, by
`mem_translationSubgroup_iff_forall_cycleOrthogonalProj_eq`. -/
def translationSubgroup : Subgroup C.rotationStabilizer where
  carrier := {g | ∀ x ∈ C.cycleOrthogonal, g.val.carrierEquiv x - x ∈ ℤ ∙ C.nullClass}
  one_mem' x _ := by
    rw [OneMemClass.coe_one, Isometry.carrierEquiv_one_apply, sub_self]
    exact zero_mem _
  mul_mem' {g h} hg hh x hx := by
    rw [Subgroup.coe_mul, Isometry.carrierEquiv_mul_apply, ← sub_add_sub_cancel _
      (h.val.carrierEquiv x)]
    exact add_mem (hg _ (C.carrierEquiv_mem_cycleOrthogonal h hx)) (hh x hx)
  inv_mem' {g} hg x hx := by
    have hy := hg _ (C.carrierEquiv_mem_cycleOrthogonal g⁻¹ hx)
    rw [InvMemClass.coe_inv, Isometry.carrierEquiv_inv] at hy ⊢
    rw [LinearEquiv.apply_symm_apply] at hy
    rw [← neg_sub]
    exact neg_mem hy

/-- Membership in the translation group: every vector of `K` moves by a multiple of `δ`. -/
@[simp]
theorem mem_translationSubgroup_iff (g : C.rotationStabilizer) :
    g ∈ C.translationSubgroup ↔
      ∀ x ∈ C.cycleOrthogonal, g.val.carrierEquiv x - x ∈ ℤ ∙ C.nullClass :=
  Iff.rfl

/-- The isometries rotating the components and fixing `K` pointwise are translations. -/
theorem ker_cycleOrthogonalRestrictHom_le_translationSubgroup :
    C.cycleOrthogonalRestrictHom.ker ≤ C.translationSubgroup := by
  intro g hg x hx
  rw [(C.mem_ker_cycleOrthogonalRestrictHom_iff g).mp hg x hx, sub_self]
  exact zero_mem _

/-! ## The translation functional -/

/-- The coefficient `a(κ)` of the displacement `g κ - κ = a(κ) δ` of a translation. -/
private noncomputable def displacementCoeff (g : C.translationSubgroup) :
    C.cycleOrthogonal →ₗ[ℤ] ℤ :=
  (LinearEquiv.toSpanNonzeroSingleton ℤ L C.nullClass C.nullClass_ne_zero).symm.toLinearMap ∘ₗ
    LinearMap.codRestrict (ℤ ∙ C.nullClass)
      ((g.val.val.carrierEquiv.toLinearMap - LinearMap.id) ∘ₗ C.cycleOrthogonal.subtype)
      fun x ↦ by
        simpa only [LinearMap.comp_apply, LinearMap.sub_apply, LinearEquiv.coe_toLinearMap,
          LinearMap.id_apply, Submodule.coe_subtype] using g.property x x.property

private theorem displacementCoeff_smul (g : C.translationSubgroup) (x : C.cycleOrthogonal) :
    C.displacementCoeff g x • C.nullClass = g.val.val.carrierEquiv x - x := by
  simp only [displacementCoeff, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.toSpanNonzeroSingleton_symm_apply_smul, LinearMap.codRestrict_apply,
    LinearMap.sub_apply, LinearMap.id_apply, Submodule.coe_subtype]

/-- Two functionals on `R` agree once they translate `K` along `δ` in the same way. -/
private theorem dual_ext_of_smul_nullClass {f f' : Module.Dual ℤ C.isotropicQuotientOrthogonal}
    (h : ∀ x : C.cycleOrthogonal, f (C.cycleOrthogonalProj x) • C.nullClass =
      f' (C.cycleOrthogonalProj x) • C.nullClass) : f = f' := by
  ext y
  obtain ⟨x, rfl⟩ := C.cycleOrthogonalProj_surjective y
  exact C.isPrimitive_nullClass.zsmul_left_injective (h x)

variable [L.IsNondegenerate]

private theorem ker_cycleOrthogonalProj_le_ker_displacementCoeff (g : C.translationSubgroup) :
    LinearMap.ker C.cycleOrthogonalProj ≤ LinearMap.ker (C.displacementCoeff g) := by
  intro x hx
  obtain ⟨a, ha⟩ := mem_span_singleton.mp
    ((C.cycleOrthogonalProj_eq_zero_iff x).mp (LinearMap.mem_ker.mp hx))
  rw [LinearMap.mem_ker]
  apply C.isPrimitive_nullClass.zsmul_left_injective
  simp only [C.displacementCoeff_smul, ← ha, map_zsmul,
    C.carrierEquiv_nullClass_of_mem_rotationStabilizer, sub_self, zero_smul]

/-- The translation functional before bundling. -/
private noncomputable def translationFun (g : C.translationSubgroup) :
    Module.Dual ℤ C.isotropicQuotientOrthogonal :=
  C.cycleOrthogonalProj.liftOfSurjective C.cycleOrthogonalProj_surjective
    ⟨C.displacementCoeff g, C.ker_cycleOrthogonalProj_le_ker_displacementCoeff g⟩

private theorem carrierEquiv_eq_add_translationFun_smul (g : C.translationSubgroup)
    (x : C.cycleOrthogonal) :
    g.val.val.carrierEquiv x = x + C.translationFun g (C.cycleOrthogonalProj x) • C.nullClass := by
  unfold translationFun
  rw [LinearMap.equivOfSurjective_apply, C.displacementCoeff_smul, add_sub_cancel]

/-- The translation functional `Λ : 𝒯 → R^*`, defined by `g(κ) = κ + Λ(g)(κbar) δ` on `K`. -/
noncomputable def translationHom :
    C.translationSubgroup →* Multiplicative (Module.Dual ℤ C.isotropicQuotientOrthogonal) where
  toFun g := .ofAdd (C.translationFun g)
  map_one' := by
    rw [← ofAdd_zero]
    congr 1
    refine C.dual_ext_of_smul_nullClass fun x ↦ ?_
    have h := C.carrierEquiv_eq_add_translationFun_smul 1 x
    rw [OneMemClass.coe_one, OneMemClass.coe_one, Isometry.carrierEquiv_one_apply,
      left_eq_add] at h
    rw [h, LinearMap.zero_apply, zero_smul]
  map_mul' g h := by
    rw [← ofAdd_add]
    congr 1
    refine C.dual_ext_of_smul_nullClass fun x ↦ ?_
    have hgh := C.carrierEquiv_eq_add_translationFun_smul (g * h) x
    rw [Subgroup.coe_mul, Subgroup.coe_mul, Isometry.carrierEquiv_mul_apply,
      C.carrierEquiv_eq_add_translationFun_smul h x, map_add, map_zsmul,
      C.carrierEquiv_nullClass_of_mem_rotationStabilizer,
      C.carrierEquiv_eq_add_translationFun_smul g x, add_assoc, add_right_inj] at hgh
    rw [← hgh, LinearMap.add_apply, add_smul]

/-- A translation moves each `κ ∈ K` by `Λ(g)(κbar) δ`. -/
theorem carrierEquiv_eq_add_translationHom_smul (g : C.translationSubgroup) {x : L}
    (hx : x ∈ C.cycleOrthogonal) :
    g.val.val.carrierEquiv x =
      x + (C.translationHom g).toAdd (C.cycleOrthogonalProj ⟨x, hx⟩) • C.nullClass :=
  C.carrierEquiv_eq_add_translationFun_smul g ⟨x, hx⟩

/-- The translation functional is the unique functional describing the action on `K`. -/
theorem translationHom_eq_ofAdd_iff (g : C.translationSubgroup)
    (f : Module.Dual ℤ C.isotropicQuotientOrthogonal) :
    C.translationHom g = .ofAdd f ↔ ∀ x (hx : x ∈ C.cycleOrthogonal),
      g.val.val.carrierEquiv x = x + f (C.cycleOrthogonalProj ⟨x, hx⟩) • C.nullClass := by
  refine ⟨fun h x hx ↦ by rw [C.carrierEquiv_eq_add_translationHom_smul g hx, h, toAdd_ofAdd],
    fun h ↦ ?_⟩
  rw [← ofAdd_toAdd (C.translationHom g)]
  congr 1
  refine C.dual_ext_of_smul_nullClass fun x ↦ ?_
  rw [← add_right_inj (x : L), ← C.carrierEquiv_eq_add_translationHom_smul g x.property,
    ← h x x.property]

/-- For nondegenerate `L`, the translations are the rotations acting trivially on
`R = K / ℤδ`. -/
theorem mem_translationSubgroup_iff_forall_cycleOrthogonalProj_eq (g : C.rotationStabilizer) :
    g ∈ C.translationSubgroup ↔ ∀ x : C.cycleOrthogonal,
      C.cycleOrthogonalProj
          ⟨g.val.carrierEquiv x, C.carrierEquiv_mem_cycleOrthogonal g x.property⟩ =
        C.cycleOrthogonalProj x := by
  refine ⟨fun hg x ↦ ?_, fun hg x hx ↦ ?_⟩
  · rw [← sub_eq_zero, ← map_sub, C.cycleOrthogonalProj_eq_zero_iff, Submodule.coe_sub]
    exact hg x x.property
  · have h := hg ⟨x, hx⟩
    rwa [← sub_eq_zero, ← map_sub, C.cycleOrthogonalProj_eq_zero_iff, Submodule.coe_sub] at h

/-- A homomorphism `a` on `K` satisfies `a(g κ) = a(κ) + Λ(g)(κbar) • a(δ)`. -/
theorem map_carrierEquiv_eq_add_translationHom_smul {A : Type*} [AddCommGroup A]
    (a : C.cycleOrthogonal →+ A) (g : C.translationSubgroup) (x : C.cycleOrthogonal) :
    a ⟨g.val.val.carrierEquiv x, C.carrierEquiv_mem_cycleOrthogonal g x.property⟩ =
      a x + (C.translationHom g).toAdd (C.cycleOrthogonalProj x) •
        a ⟨C.nullClass, C.nullClass_mem_cycleOrthogonal⟩ := by
  rw [← map_zsmul, ← map_add]
  congr 1
  apply Subtype.ext
  rw [Submodule.coe_add, Submodule.coe_smul]
  exact C.carrierEquiv_eq_add_translationHom_smul g x.property

/-- The translations with zero translation functional are the rotations fixing `K`
pointwise. -/
theorem ker_translationHom :
    C.translationHom.ker = C.cycleOrthogonalRestrictHom.ker.subgroupOf C.translationSubgroup := by
  ext g
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, C.mem_ker_cycleOrthogonalRestrictHom_iff,
    ← ofAdd_zero, C.translationHom_eq_ofAdd_iff]
  simp only [LinearMap.zero_apply, zero_smul, add_zero]

/-! ## Translation and rotation determine a translation -/

/-- `g ↦ (Λ(g), rot(g))` is injective on the translation group. -/
theorem translationHom_prod_rotationHom_injective :
    Function.Injective
      (C.translationHom.prod (C.rotationHom.comp C.translationSubgroup.subtype)) := by
  refine (injective_iff_map_eq_one _).mpr fun g hg ↦ ?_
  rw [MonoidHom.prod_apply, Prod.mk_eq_one, MonoidHom.comp_apply, Subgroup.subtype_apply] at hg
  have hk : g.val ∈ C.cycleOrthogonalRestrictHom.ker :=
    Subgroup.mem_subgroupOf.mp (C.ker_translationHom ▸ MonoidHom.mem_ker.mpr hg.1)
  apply Subtype.ext
  apply C.cycleOrthogonalRestrictHom_prod_rotationHom_injective
  rw [OneMemClass.coe_one, map_one, MonoidHom.prod_apply, MonoidHom.mem_ker.mp hk, hg.2,
    Prod.mk_one_one]

/-- The translation group is abelian. -/
instance isMulCommutative_translationSubgroup : IsMulCommutative C.translationSubgroup :=
  .of_comm fun g h ↦ C.translationHom_prod_rotationHom_injective (by
    rw [map_mul, map_mul, mul_comm])

/-! ## The image of translation and rotation -/

/-- The possible translation functionals and rotations of translations are exactly the values
of `w ↦ (-(w · -)|_R, c(w))` on `E`, when `δ` has a partner `e` with `e · δ = 1` and `E` is
even. -/
theorem exists_translationHom_eq_and_rotationHom_eq_iff (hS : Nonempty C.Splitting)
    (hE : (E).IsEven) (f : Module.Dual ℤ C.isotropicQuotientOrthogonal) (k : ZMod n) :
    (∃ g : C.translationSubgroup,
      C.translationHom g = .ofAdd f ∧ C.rotationHom g = .ofAdd k) ↔
      ∃ w : E, C.negPairingOnOrthogonalProdWeightedPairing w = (f, k) := by
  obtain ⟨S⟩ := hS
  constructor
  · rintro ⟨g, hf, hk⟩
    have hfix := (C.translationHom_eq_ofAdd_iff g f).mp hf
    exact ⟨_,
      C.negPairingOnOrthogonalProdWeightedPairing_isotropicQuotientMap_carrierEquiv_sub_of_one
        g.val.val ((C.rotationHom_eq_ofAdd_iff g k).mp hk) f hfix S.e S.integralForm_e_nullClass⟩
  · rintro ⟨w, hw⟩
    rw [negPairingOnOrthogonalProdWeightedPairing_apply, Prod.mk.injEq] at hw
    obtain ⟨t, hrot, htr⟩ := S.exists_eichlerTransvection_mul_cyclicShiftHom w
      (((E).even_integralNorm_iff w).mpr (hE.exists_norm_eq_two_mul w))
    have hfix (x : L) (hx : x ∈ C.cycleOrthogonal) :
        (eichlerTransvection C.integralNorm_nullClass t *
          S.cyclicShiftHom (.ofAdd (C.weightedPairing w))).carrierEquiv x =
            x + f (C.cycleOrthogonalProj ⟨x, hx⟩) • C.nullClass := by
      rw [htr ⟨x, C.nullOrthogonal_def ▸ C.cycleOrthogonal_le_nullOrthogonal hx⟩ hx, ← hw.1,
        negPairingOnOrthogonal_apply, coe_cycleOrthogonalProj, neg_smul, sub_eq_add_neg]
    let g : C.rotationStabilizer := C.mkRotation _ _ hrot
    refine ⟨⟨g, fun x hx ↦ ?_⟩, (C.translationHom_eq_ofAdd_iff _ f).mpr fun x hx ↦ ?_, ?_⟩
    · rw [coe_mkRotation, hfix x hx, add_sub_cancel_left]
      exact Submodule.smul_mem _ _ (mem_span_singleton_self _)
    · rw [coe_mkRotation]
      exact hfix x hx
    · rw [← hw.2]
      exact C.rotationHom_mkRotation _ _ hrot

/-- Every functional on `R` is the translation functional of an isometry rotating the cycle,
when `L` is unimodular and `E` is even: `Λ(𝒯) = R^*`. -/
theorem translationHom_surjective (hL : L.IsUnimodular) (hE : (E).IsEven) :
    Function.Surjective C.translationHom := by
  intro f
  obtain ⟨w, hw⟩ := C.negPairingOnOrthogonal_surjective
    (L.isUnimodular_isotropicQuotient hL C.integralForm_nullClass_self) f.toAdd
  obtain ⟨g, hg, -⟩ := (C.exists_translationHom_eq_and_rotationHom_eq_iff
    (C.exists_splitting hL) hE f.toAdd (C.weightedPairing w)).mpr ⟨w, by
      rw [negPairingOnOrthogonalProdWeightedPairing_apply, hw]⟩
  exact ⟨g, hg⟩

/-- The translations fixing every component are those whose translation functional lies in the
image of `b : R → R^*`, `b(η)(κ) = -(η · κ)`, when `δ` has a partner `e` with `e · δ = 1` and
`E` is even. -/
theorem exists_translationHom_eq_and_rotationHom_eq_one_iff (hS : Nonempty C.Splitting)
    (hE : (E).IsEven) (f : Module.Dual ℤ C.isotropicQuotientOrthogonal) :
    (∃ g : C.translationSubgroup, C.translationHom g = .ofAdd f ∧ C.rotationHom g = 1) ↔
      f ∈ LinearMap.range C.negToDual := by
  rw [← ofAdd_zero, C.exists_translationHom_eq_and_rotationHom_eq_iff hS hE]
  simp only [negPairingOnOrthogonalProdWeightedPairing_apply, Prod.mk.injEq]
  constructor
  · rintro ⟨w, rfl, hw⟩
    obtain ⟨u, hu, hwu⟩ :=
      C.exists_mem_isotropicQuotientCycle_sub_mem_isotropicQuotientOrthogonal hw
    have hu0 : C.negPairingOnOrthogonal u = 0 := by
      rw [← LinearMap.mem_ker, C.ker_negPairingOnOrthogonal]
      exact C.isotropicQuotientCycle_le_isotropicQuotientSaturation hu
    refine ⟨⟨w - u, hwu⟩, ?_⟩
    rw [← negPairingOnOrthogonal_coe, map_sub, hu0, sub_zero]
  · rintro ⟨η, rfl⟩
    exact ⟨η, negPairingOnOrthogonal_coe C η,
      LinearMap.mem_ker.mp (C.isotropicQuotientOrthogonal_le_ker_weightedPairing η.property)⟩

/-! ## The translation group as `δ^⊥ / M` -/

/-- The pair `(Λ(g), rot(g))` as a value of `w ↦ (-(w · -)|_R, c(w))`. -/
private noncomputable def translationToRange (hS : Nonempty C.Splitting) (hE : (E).IsEven) :
    C.translationSubgroup →*
      Multiplicative (LinearMap.range C.negPairingOnOrthogonalProdWeightedPairing) where
  toFun g := .ofAdd ⟨((C.translationHom g).toAdd, (C.rotationHom g).toAdd),
    LinearMap.mem_range.mpr ((C.exists_translationHom_eq_and_rotationHom_eq_iff hS hE _ _).mp
      ⟨g, (ofAdd_toAdd _).symm, (ofAdd_toAdd _).symm⟩)⟩
  map_one' := by
    rw [← ofAdd_zero]
    congr 1
    apply Subtype.ext
    simp
  map_mul' g h := by
    rw [← ofAdd_add]
    congr 1
    apply Subtype.ext
    simp

private theorem coe_toAdd_translationToRange (hS : Nonempty C.Splitting) (hE : (E).IsEven)
    (g : C.translationSubgroup) :
    ((C.translationToRange hS hE g).toAdd : Module.Dual ℤ C.isotropicQuotientOrthogonal × ZMod n) =
      ((C.translationHom g).toAdd, (C.rotationHom g).toAdd) :=
  (rfl)

private theorem translationToRange_bijective (hS : Nonempty C.Splitting) (hE : (E).IsEven) :
    Function.Bijective (C.translationToRange hS hE) := by
  refine ⟨fun g h hgh ↦ C.translationHom_prod_rotationHom_injective ?_, fun y ↦ ?_⟩
  · have h' := congrArg (fun y ↦ y.toAdd.val) hgh
    simp only [coe_toAdd_translationToRange, Prod.mk.injEq] at h'
    exact Prod.ext (Multiplicative.toAdd.injective h'.1) (Multiplicative.toAdd.injective h'.2)
  · obtain ⟨g, hf, hk⟩ := (C.exists_translationHom_eq_and_rotationHom_eq_iff hS hE
      y.toAdd.val.1 y.toAdd.val.2).mpr (LinearMap.mem_range.mp y.toAdd.property)
    refine ⟨g, Multiplicative.toAdd.injective (Subtype.ext ?_)⟩
    rw [coe_toAdd_translationToRange, hf, hk, toAdd_ofAdd, toAdd_ofAdd]

omit [L.IsNondegenerate] in
private theorem map_submoduleOf_eq_ker_negPairingOnOrthogonalProdWeightedPairing :
    (C.spanSubmodule.submoduleOf P).map (L.isotropicQuotientMap C.nullClass) =
      LinearMap.ker C.negPairingOnOrthogonalProdWeightedPairing :=
  C.isotropicQuotientCycle_eq_map.symm.trans C.ker_negPairingOnOrthogonalProdWeightedPairing.symm

/-- The linear equivalence `δ^⊥ / M ≃ E / Mbar ≃ image of w ↦ (-(w · -)|_R, c(w))`. -/
private noncomputable def quotientEquivRange :
    (P ⧸ C.spanSubmodule.submoduleOf P) ≃ₗ[ℤ]
      LinearMap.range C.negPairingOnOrthogonalProdWeightedPairing :=
  (L.isotropicQuotientQuotEquiv C.isPrimitive_nullClass C.spanSubmodule
    C.nullClass_mem_spanSubmodule).trans
    ((Submodule.quotEquivOfEq _ _
      C.map_submoduleOf_eq_ker_negPairingOnOrthogonalProdWeightedPairing).trans
      C.negPairingOnOrthogonalProdWeightedPairing.quotKerEquivRange)

private theorem coe_quotientEquivRange_mk (x : P) :
    (C.quotientEquivRange (Submodule.Quotient.mk x) : Module.Dual ℤ _ × ZMod n) =
      C.negPairingOnOrthogonalProdWeightedPairing (L.isotropicQuotientMap C.nullClass x) := by
  unfold quotientEquivRange
  simp only [LinearEquiv.trans_apply, isotropicQuotientQuotEquiv_mk]
  rw [Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivRange_apply_mk]

/-- The translation group is isomorphic to `δ^⊥ / M`, when `δ` has a partner `e` with
`e · δ = 1` and `E` is even. The class of `g` is the displacement `g(e) - e` of any vector `e`
with `e · δ = 1`, by `translationSubgroupEquiv_apply`. -/
noncomputable def translationSubgroupEquiv (hS : Nonempty C.Splitting) (hE : (E).IsEven) :
    C.translationSubgroup ≃* Multiplicative (P ⧸ C.spanSubmodule.submoduleOf P) :=
  (MulEquiv.ofBijective _ (C.translationToRange_bijective hS hE)).trans
    (AddEquiv.toMultiplicative C.quotientEquivRange.symm.toAddEquiv)

/-- The isomorphism `𝒯 ≅ δ^⊥ / M` sends `g` to the class of `g(e) - e` for any `e` with
`e · δ = 1`. -/
theorem translationSubgroupEquiv_apply (hS : Nonempty C.Splitting) (hE : (E).IsEven)
    (g : C.translationSubgroup) (e : L) (he : L.integralForm e C.nullClass = 1) :
    (C.translationSubgroupEquiv hS hE g).toAdd = Submodule.Quotient.mk
      ⟨g.val.val.carrierEquiv e - e, g.val.val.carrierEquiv_sub_mem_orthogonal_of_fixed
        (C.carrierEquiv_nullClass_of_mem_rotationStabilizer g) e⟩ := by
  have hfix := (C.translationHom_eq_ofAdd_iff g _).mp (ofAdd_toAdd (C.translationHom g)).symm
  have hrot := (C.rotationHom_eq_ofAdd_iff g _).mp (ofAdd_toAdd (C.rotationHom g)).symm
  unfold translationSubgroupEquiv
  rw [MulEquiv.trans_apply, MulEquiv.ofBijective_apply,
    AddEquiv.toMultiplicative_apply_apply, toAdd_ofAdd, LinearEquiv.coe_toAddEquiv]
  refine C.quotientEquivRange.symm_apply_eq.mpr (Subtype.ext ?_)
  rw [coe_quotientEquivRange_mk, coe_toAdd_translationToRange,
    C.negPairingOnOrthogonalProdWeightedPairing_isotropicQuotientMap_carrierEquiv_sub_of_one
      g.val.val hrot _ hfix e he]

/-- The isometries rotating the components and fixing `K` pointwise form a cyclic group whose
order is the saturation index `s`, when `δ` has a partner `e` with `e · δ = 1` and `E` is
even. -/
theorem natCard_ker_cycleOrthogonalRestrictHom (hS : Nonempty C.Splitting) (hE : (E).IsEven) :
    Nat.card C.cycleOrthogonalRestrictHom.ker = C.saturationIndex := by
  rw [← C.natCard_map_isotropicQuotientSaturation_weightedPairing]
  refine Nat.card_congr ((Equiv.ofInjective _
    C.rotationHom_comp_ker_cycleOrthogonalRestrictHom_subtype_injective).trans
      (Equiv.subtypeEquiv Multiplicative.toAdd fun k ↦ ?_))
  rw [Set.mem_range, Submodule.mem_map, ← C.ker_negPairingOnOrthogonal]
  constructor
  · rintro ⟨g, rfl⟩
    have hT := C.ker_cycleOrthogonalRestrictHom_le_translationSubgroup g.property
    obtain ⟨w, hw⟩ := (C.exists_translationHom_eq_and_rotationHom_eq_iff hS hE 0
      (C.rotationHom g).toAdd).mp ⟨⟨g, hT⟩,
        MonoidHom.mem_ker.mp (C.ker_translationHom ▸ Subgroup.mem_subgroupOf.mpr g.property),
        (ofAdd_toAdd _).symm⟩
    rw [negPairingOnOrthogonalProdWeightedPairing_apply, Prod.mk.injEq] at hw
    exact ⟨w, LinearMap.mem_ker.mpr hw.1, hw.2⟩
  · rintro ⟨w, hw, hk⟩
    obtain ⟨g, hg, hrot⟩ := (C.exists_translationHom_eq_and_rotationHom_eq_iff hS hE 0
      k.toAdd).mpr ⟨w, by
        rw [negPairingOnOrthogonalProdWeightedPairing_apply, LinearMap.mem_ker.mp hw, hk]⟩
    have hker : g.val ∈ C.cycleOrthogonalRestrictHom.ker :=
      Subgroup.mem_subgroupOf.mp (C.ker_translationHom ▸ MonoidHom.mem_ker.mpr hg)
    exact ⟨⟨g.val, hker⟩, by rw [MonoidHom.comp_apply, Subgroup.subtype_apply, hrot, ofAdd_toAdd]⟩

end TauCeti.IntegralLattice.SquareZeroCycle
