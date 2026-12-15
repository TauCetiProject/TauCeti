/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Coefficients
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Linear.Basic

/-!
# The canonical class of local homology with coefficients in the dual orientation line

Let `F` be a finite-dimensional real normed space of dimension `m`, with integral orientation line
`o_F = H_m(F, F ∖ {0}; ℤ)` (`TauCeti.orientationModule`), and let `k` be a commutative ring. The
local homology of `F` at the origin with coefficients in the dual `(k ⊗ o_F)^∨` of the scalar
extension of `o_F` has a **canonical generator**, the class `[F] = z ⊗ z^∨` of a local orientation
`z` paired with its dual, and so is canonically a copy of `k`
(`TauCeti.dualOrientationEquivSelf`, sending `[F]` to `1`). Reversing `z` reverses both factors, so
`[F]` does not depend on `z`. For the obstruction space `E_B` of an implicit atlas this is the
generator `[E_B]` of the cohomology of the obstruction complex (Pardon, Section 4.2).

The construction goes through orientations, which select a local homology isomorphism
`H_m(F, F ∖ {0}; R) ≅ R` for every coefficient object `R` at once
(`Orientation.localHomologyIso`); the opposite orientation selects the opposite isomorphism, and
with integral coefficients it sends the local orientation selected by the orientation to `1`.

* **The trivialization of the scalar extension**
  (`Orientation.baseChangeOrientationModuleEquiv`). With integral coefficients the isomorphism of
  `ω` identifies `o_F` with `ℤ`, and so `k ⊗ o_F` with `k`. In positive dimension it is, as a
  functional, the dual `z^∨` of the local orientation `z` selected by `ω`, which the integral
  isomorphism sends to `1` (`Orientation.localHomologyIso_inv_one`); in dimension `0` it is the
  dual of the point class, negated for the negative orientation. The opposite orientation gives
  the opposite functional (`Orientation.baseChangeOrientationModuleEquiv_neg`).
* **The canonical class** (`TauCeti.dualOrientationClass`). The class of `z^∨` under the
  isomorphism of `ω` with coefficients `(k ⊗ o_F)^∨` does not depend on `ω`
  (`TauCeti.dualOrientationClass_eq`): reversing `ω` negates both the isomorphism and `z^∨`. The
  local homology is free of rank one on it (`TauCeti.dualOrientationEquivSelf`,
  `TauCeti.dualOrientationEquivSelf_dualOrientationClass`). The class is defined in every dimension,
  including `m = 0`, where it is the class of the point with coefficient the dual of the point
  class of `o_F`.
* **Orientation lines and local homology**
  (`TauCeti.baseChangeOrientationModuleLocalHomologyEquiv`). The scalar extension `k ⊗ o_F` is
  identified with `H_m(F, F ∖ {0}; k)` through the trivialization and the local homology
  isomorphism selected by any orientation of `F`
  (`TauCeti.baseChangeOrientationModuleLocalHomologyEquiv_eq`).
* **A characterization of the canonical class**
  (`TauCeti.singularHomologyCoefficientMap_toSpanSingleton_eq_dualOrientationClass`). For a class
  `Z` of `H_m(F, F ∖ {0}; k)` and a functional `v` on `k ⊗ o_F` with value `1` at the element
  corresponding to `Z`, the coefficient map `1 ↦ v` sends `Z` to `[F]`. Its proof uses that the
  local homology isomorphisms selected by orientations are natural in the coefficients
  (`Orientation.localHomologyIso_hom_coefficient_naturality`).

The class is the ordered orientation pairing `o_F ⊗ o_F^∨ → k` read on local homology. An
orientation-reversing linear automorphism of `F` acts by `-1` on the pair `(F, F ∖ {0})` and by
`-1` on the dual coefficient, which is why the class needs no averaging over a group acting on
`F`; its naturality under linear isomorphisms is not stated here.

## Main definitions

* `Orientation.baseChangeOrientationModuleEquiv`: the trivialization `k ⊗ o_F ≃ k` selected by an
  orientation.
* `TauCeti.dualOrientationClass`: the canonical class `[F]`.
* `TauCeti.dualOrientationEquivSelf`: the identification of the local homology with coefficients in
  `(k ⊗ o_F)^∨` with `k`, sending `[F]` to `1`.
* `TauCeti.baseChangeOrientationModuleLocalHomologyEquiv`: the identification
  `k ⊗ o_F ≃ H_m(F, F ∖ {0}; k)`.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, Section 4.1 (orientation lines)
  and Definition 4.2.4 (the obstruction complex and its generator).
* A. Hatcher, *Algebraic Topology*, Section 3.3 (local orientations).
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory Module TauCeti
open scoped TensorProduct

universe w

namespace Orientation

variable {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-! ### The trivialization of the scalar extension of the orientation line -/

variable (k : Type w) [CommRing k]

/-- **The trivialization of `k ⊗ o_F` selected by an orientation.** The integral local homology
isomorphism of `ω` identifies the orientation line `o_F` with `ℤ`, hence `k ⊗ o_F` with `k`. When
`finrank ℝ F = n + 1`, as a functional on `k ⊗ o_F` it is the dual `z^∨` of the local orientation
`z` selected by `ω`, since the integral isomorphism sends `z` to `1`
(`Orientation.localHomologyIso_inv_one`). When `finrank ℝ F = 0` it is the dual of the point
class, negated for the negative orientation (`Orientation.localHomologyIso_positiveOrientation`,
`Orientation.localHomologyIso_neg_hom`). -/
def baseChangeOrientationModuleEquiv (ω : Orientation ℝ F (Fin (finrank ℝ F))) :
    k ⊗[ℤ] orientationModule F ≃ₗ[k] k :=
  LinearEquiv.baseChange ℤ k _ _
      ((localHomologyIso (ModuleCat.of ℤ (ULift.{w} ℤ)) ω rfl).toLinearEquiv ≪≫ₗ
        ULift.moduleEquiv) ≪≫ₗ
    TensorProduct.AlgebraTensorModule.rid ℤ k k

/-- The trivialization of `ω` sends `a ⊗ x` to `a` times the integer that the integral isomorphism
of `ω` assigns to `x`. -/
@[simp]
theorem baseChangeOrientationModuleEquiv_tmul (ω : Orientation ℝ F (Fin (finrank ℝ F))) (a : k)
    (x : orientationModule F) :
    baseChangeOrientationModuleEquiv k ω (a ⊗ₜ x) =
      ((localHomologyIso (ModuleCat.of ℤ (ULift.{w} ℤ)) ω rfl).hom x).down • a := by
  simp [baseChangeOrientationModuleEquiv, Iso.toLinearEquiv]

/-- The opposite orientation gives the opposite trivialization. -/
theorem baseChangeOrientationModuleEquiv_neg (ω : Orientation ℝ F (Fin (finrank ℝ F))) :
    (baseChangeOrientationModuleEquiv k (-ω)).toLinearMap =
      -(baseChangeOrientationModuleEquiv k ω).toLinearMap := by
  refine TensorProduct.AlgebraTensorModule.ext fun a x ↦ ?_
  simp only [LinearEquiv.coe_toLinearMap, LinearMap.neg_apply,
    baseChangeOrientationModuleEquiv_tmul, localHomologyIso_neg_hom]
  simp only [ModuleCat.hom_neg, LinearMap.neg_apply, ULift.neg_down, neg_smul]

end Orientation

namespace TauCeti

open Orientation

variable (k : Type w) [CommRing k] (F : Type w) [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]

/-- The dual `(k ⊗ o_F)^∨` of the scalar extension of the orientation line of `F`, as a
coefficient module over `k`. -/
abbrev dualOrientationModule : ModuleCat.{w} k :=
  ModuleCat.of k (Dual k (k ⊗[ℤ] orientationModule F))

/-- The orientation of `F` with which `TauCeti.dualOrientationClass` is computed; by
`TauCeti.dualOrientationClass_eq` every orientation gives the same class. -/
private def refOrientation : Orientation ℝ F (Fin (finrank ℝ F)) :=
  (Module.finBasis ℝ F).orientation

/-- **The canonical class of local homology with coefficients in the dual orientation line.**
The class `[F] ∈ H_m(F, F ∖ {0}; (k ⊗ o_F)^∨)`, `m = dim F`, of the dual `z^∨` of a local
orientation `z`: the preimage of the trivialization of `k ⊗ o_F` selected by an orientation `ω`
under the local homology isomorphism selected by `ω`. It does not depend on `ω`
(`TauCeti.dualOrientationClass_eq`). -/
def dualOrientationClass :
    ((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of F))).singularHomology (dualOrientationModule k F)
      (finrank ℝ F) : ModuleCat.{w} k) :=
  (localHomologyIso (dualOrientationModule k F) (refOrientation F) rfl).inv
    (baseChangeOrientationModuleEquiv k (refOrientation F)).toLinearMap

/-- **The canonical class does not depend on the orientation.** For every orientation `ω` of `F`,
the class `[F]` is the preimage of the trivialization of `k ⊗ o_F` selected by `ω` under the local
homology isomorphism selected by `ω`: reversing `ω` negates both. -/
theorem dualOrientationClass_eq (ω : Orientation ℝ F (Fin (finrank ℝ F))) :
    dualOrientationClass k F =
      (localHomologyIso (dualOrientationModule k F) ω rfl).inv
        (baseChangeOrientationModuleEquiv k ω).toLinearMap := by
  have hcard : Nat.card (Fin (finrank ℝ F)) = finrank ℝ F := Nat.card_fin _
  rw [dualOrientationClass]
  rcases ω.eq_or_eq_neg (refOrientation F) hcard with rfl | rfl
  · rfl
  · rw [baseChangeOrientationModuleEquiv_neg, localHomologyIso_neg_inv]
    simp only [ModuleCat.hom_neg, LinearMap.neg_apply, map_neg, neg_neg]

/-- **The local homology with coefficients in the dual orientation line is a copy of `k`.** The
local homology isomorphism of an orientation `ω` followed by evaluation at the preimage of `1`
under the trivialization of `k ⊗ o_F` selected by `ω`; it sends the canonical class to `1`
(`TauCeti.dualOrientationEquivSelf_dualOrientationClass`), so it does not depend on `ω`. -/
def dualOrientationEquivSelf :
    ((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of F))).singularHomology (dualOrientationModule k F)
      (finrank ℝ F) : ModuleCat.{w} k) ≃ₗ[k] k :=
  (localHomologyIso (dualOrientationModule k F) (refOrientation F) rfl).toLinearEquiv ≪≫ₗ
    (baseChangeOrientationModuleEquiv k (refOrientation F)).symm.dualMap ≪≫ₗ
      LinearMap.ringLmapEquivSelf k k k

/-- The identification with `k` sends a class to the value of its image under the local homology
isomorphism of any orientation `ω` at the preimage of `1` under the trivialization of `ω`. -/
theorem dualOrientationEquivSelf_apply (ω : Orientation ℝ F (Fin (finrank ℝ F)))
    (x : ((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of F))).singularHomology
      (dualOrientationModule k F) (finrank ℝ F) : ModuleCat.{w} k)) :
    dualOrientationEquivSelf k F x =
      (localHomologyIso (dualOrientationModule k F) ω rfl).hom x
        ((baseChangeOrientationModuleEquiv k ω).symm 1) := by
  -- The case of the reference orientation, by unfolding the composite.
  have href : dualOrientationEquivSelf k F x =
      (localHomologyIso (dualOrientationModule k F) (refOrientation F) rfl).hom x
        ((baseChangeOrientationModuleEquiv k (refOrientation F)).symm 1) := by
    simp [dualOrientationEquivSelf, Iso.toLinearEquiv]
  have hcard : Nat.card (Fin (finrank ℝ F)) = finrank ℝ F := Nat.card_fin _
  rcases ω.eq_or_eq_neg (refOrientation F) hcard with rfl | rfl
  · exact href
  · -- The preimage of `1` under the opposite trivialization is the opposite element.
    have h : (baseChangeOrientationModuleEquiv k (-refOrientation F)).symm 1 =
        -(baseChangeOrientationModuleEquiv k (refOrientation F)).symm 1 := by
      rw [LinearEquiv.symm_apply_eq, map_neg, ← LinearEquiv.coe_toLinearMap,
        baseChangeOrientationModuleEquiv_neg, LinearMap.neg_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.apply_symm_apply, neg_neg]
    rw [href, h, localHomologyIso_neg_hom]
    simp only [ModuleCat.hom_neg, LinearMap.neg_apply, map_neg, neg_neg]

/-- **The canonical class goes to `1`.** -/
@[simp]
theorem dualOrientationEquivSelf_dualOrientationClass :
    dualOrientationEquivSelf k F (dualOrientationClass k F) = 1 := by
  rw [dualOrientationEquivSelf_apply k F (refOrientation F), dualOrientationClass,
    Iso.inv_hom_id_apply]
  exact LinearEquiv.apply_symm_apply _ 1

/-- The canonical class is the preimage of `1` under the identification with `k`. -/
@[simp]
theorem dualOrientationEquivSelf_symm_one :
    (dualOrientationEquivSelf k F).symm 1 = dualOrientationClass k F := by
  rw [LinearEquiv.symm_apply_eq, dualOrientationEquivSelf_dualOrientationClass]

/-- Every class is its value under the identification with `k` times the canonical class. -/
theorem eq_dualOrientationEquivSelf_smul_dualOrientationClass
    (x : ((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of F))).singularHomology
      (dualOrientationModule k F) (finrank ℝ F) : ModuleCat.{w} k)) :
    x = dualOrientationEquivSelf k F x • dualOrientationClass k F := by
  rw [← dualOrientationEquivSelf_symm_one, ← map_smul, smul_eq_mul, mul_one,
    LinearEquiv.symm_apply_apply]

/-! ### Orientation lines and local homology -/

/-- **The scalar extension of the orientation line is the local homology with coefficients `k`**:
`k ⊗ o_F ≃ H_m(F, F ∖ 0; k)`, `m = dim F`. It is the trivialization of `k ⊗ o_F` selected by an
orientation `ω` of `F` followed by the inverse of the local homology isomorphism selected by `ω`; it
does not depend on `ω` (`TauCeti.baseChangeOrientationModuleLocalHomologyEquiv_eq`), since reversing
`ω` negates both. -/
def baseChangeOrientationModuleLocalHomologyEquiv :
    k ⊗[ℤ] orientationModule F ≃ₗ[k]
      ((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of F))).singularHomology (𝟙_ (ModuleCat.{w} k))
        (finrank ℝ F) : ModuleCat.{w} k) :=
  (baseChangeOrientationModuleEquiv k (refOrientation F)).trans
    (localHomologyIso (𝟙_ (ModuleCat.{w} k)) (refOrientation F) rfl).toLinearEquiv.symm

/-- The identification `k ⊗ o_F ≃ H_m(F, F ∖ 0; k)` through any orientation `ω` of `F`. -/
theorem baseChangeOrientationModuleLocalHomologyEquiv_eq
    (ω : Orientation ℝ F (Fin (finrank ℝ F))) :
    baseChangeOrientationModuleLocalHomologyEquiv k F =
      (baseChangeOrientationModuleEquiv k ω).trans
        (localHomologyIso (𝟙_ (ModuleCat.{w} k)) ω rfl).toLinearEquiv.symm := by
  have hcard : Nat.card (Fin (finrank ℝ F)) = finrank ℝ F := Nat.card_fin _
  rcases ω.eq_or_eq_neg (refOrientation F) hcard with rfl | rfl
  · rfl
  · refine LinearEquiv.ext fun x ↦ ?_
    have hneg := LinearMap.congr_fun (baseChangeOrientationModuleEquiv_neg k (refOrientation F)) x
    simp only [LinearEquiv.coe_toLinearMap, LinearMap.neg_apply] at hneg
    simp only [baseChangeOrientationModuleLocalHomologyEquiv, LinearEquiv.trans_apply, hneg]
    simp [Iso.toLinearEquiv, localHomologyIso_neg_inv]

/-- Through an orientation `ω`, the identification `k ⊗ o_F ≃ H_m(F, F ∖ 0; k)` sends the preimage
of `a` under the trivialization selected by `ω` to the class corresponding to `a` under the local
homology isomorphism selected by `ω`. -/
theorem baseChangeOrientationModuleLocalHomologyEquiv_baseChangeOrientationModuleEquiv_symm_apply
    (ω : Orientation ℝ F (Fin (finrank ℝ F))) (a : k) :
    baseChangeOrientationModuleLocalHomologyEquiv k F
        ((baseChangeOrientationModuleEquiv k ω).symm a) =
      (localHomologyIso (𝟙_ (ModuleCat.{w} k)) ω rfl).inv a := by
  rw [baseChangeOrientationModuleLocalHomologyEquiv_eq k F ω, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply, Iso.toLinearEquiv_symm, Iso.toLinearEquiv_apply, Iso.symm_hom]

variable {F} in
/-- **A characterization of the canonical class.** Let `Z` be a class of `H_m(F, F ∖ 0; k)`,
`m = dim F`, and `v` a functional on `k ⊗ o_F` taking the value `1` at the element corresponding to
`Z` (`TauCeti.baseChangeOrientationModuleLocalHomologyEquiv`). Then the image of `Z` under the
coefficient map `k ⟶ (k ⊗ o_F)^∨`, `1 ↦ v`, is the canonical class `[F]`. -/
theorem singularHomologyCoefficientMap_toSpanSingleton_eq_dualOrientationClass
    (Z : (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of F))).singularHomology (C := ModuleCat.{w} k)
      (𝟙_ _) (finrank ℝ F))
    (v : Dual k (k ⊗[ℤ] orientationModule F))
    (hv : v ((baseChangeOrientationModuleLocalHomologyEquiv k F).symm Z) = 1) :
    (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of F))).singularHomologyCoefficientMap
        (ModuleCat.ofHom (LinearMap.toSpanSingleton k _ v) :
          𝟙_ (ModuleCat.{w} k) ⟶ dualOrientationModule k F) (finrank ℝ F) Z =
      dualOrientationClass k F := by
  set ω := (Module.finBasis ℝ F).orientation
  set triv := baseChangeOrientationModuleEquiv k ω
  set a : k := (localHomologyIso (𝟙_ (ModuleCat.{w} k)) ω rfl).hom Z
  have hZ : Z = (localHomologyIso (𝟙_ (ModuleCat.{w} k)) ω rfl).inv a :=
    (Iso.hom_inv_id_apply _ Z).symm
  have hτ : (baseChangeOrientationModuleLocalHomologyEquiv k F).symm Z = triv.symm a := by
    rw [LinearEquiv.symm_apply_eq,
      baseChangeOrientationModuleLocalHomologyEquiv_baseChangeOrientationModuleEquiv_symm_apply k F
        ω, ← hZ]
  rw [hτ] at hv
  -- The functional `a • v` is the trivialization selected by `ω`.
  have hav : a • v = triv.toLinearMap := by
    have h1 (t : k) : triv.symm t = t • triv.symm 1 := by rw [← map_smul, smul_eq_mul, mul_one]
    rw [h1, map_smul, smul_eq_mul] at hv
    refine LinearMap.ext fun x ↦ ?_
    obtain ⟨t, rfl⟩ := triv.symm.surjective x
    simp only [LinearMap.smul_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
    rw [h1, map_smul, smul_eq_mul, smul_eq_mul, mul_left_comm, hv, mul_one]
  set c : 𝟙_ (ModuleCat.{w} k) ⟶ dualOrientationModule k F :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton k _ v)
  have key : ConcreteCategory.hom (localHomologyIso (dualOrientationModule k F) ω rfl).hom
      (ConcreteCategory.hom
        ((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of F))).singularHomologyCoefficientMap c
          (finrank ℝ F)) Z) = triv.toLinearMap := by
    rw [← ConcreteCategory.comp_apply, localHomologyIso_hom_coefficient_naturality,
      ConcreteCategory.comp_apply]
    -- The source of the coefficient map is `𝟙_ (ModuleCat k)`, which is `ModuleCat.of k k` by
    -- definition, so `hav` closes the goal up to unfolding.
    exact hav
  rw [dualOrientationClass_eq k F ω, ← key, Iso.hom_inv_id_apply]

end TauCeti
