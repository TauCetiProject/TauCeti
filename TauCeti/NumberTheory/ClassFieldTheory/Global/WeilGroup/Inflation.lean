/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.WeilGroup.IdentityComponent
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Descent
import TauCeti.Topology.Algebra.Group.NoSmallSubgroups.GeneralLinearGroup
import TauCeti.Topology.Algebra.Group.NoSmallSubgroups.IdentityComponent

/-!
# Representations of the global Weil group with finite image

Let `K` be a number field. Composition with the homomorphism `W_K → Gal(Kˢ/K)` turns continuous
homomorphisms from the absolute Galois group into continuous homomorphisms from the global Weil
group. This inflation is injective, and it does not change the image. This file determines which
homomorphisms are inflated from the absolute Galois group: they are those that are trivial on the
identity component of `W_K`, since the absolute Galois group is the quotient by it.

In particular, for a `T₁` target, the continuous homomorphisms with finite image are the same for
both groups. For `GLₙ(ℂ)`, and for every other group without small subgroups, a continuous
homomorphism from `W_K` is inflated from the absolute Galois group exactly when its image is finite:
the norm quasicharacters `‖·‖ ^ s` with `s ≠ 0` are not inflated. If the target is totally
disconnected, for instance `GLₙ(ℚ_ℓ)`, then every continuous homomorphism from `W_K` is inflated.

## Main definitions

* `TauCeti.ClassFieldTheory.globalWeilInflationEquiv K H`: inflation, as an equivalence between the
  continuous homomorphisms from `Gal(Kˢ/K)` to `H` and those from `W_K` that are trivial on the
  identity component.
* `TauCeti.ClassFieldTheory.globalWeilFiniteImageEquiv K H`: inflation, as an equivalence between
  the continuous homomorphisms with finite image to a `T₁` monoid `H`.
* `TauCeti.ClassFieldTheory.globalWeilTotallyDisconnectedEquiv K H`: inflation, as an equivalence
  between all continuous homomorphisms, for a totally disconnected target.

## Main results

* `TauCeti.ClassFieldTheory.exists_comp_globalWeilToAbsolute_eq_iff_finite_range`: into a group
  without small subgroups, the inflated homomorphisms are those with finite image.
* `TauCeti.ClassFieldTheory.exists_comp_globalWeilToAbsolute_eq_iff_finite_range_generalLinearGroup`:
  the case of the complex representations of `W_K`.
* `TauCeti.ClassFieldTheory.exists_comp_globalWeilToAbsolute_eq_globalWeilNormPow_iff`: the norm
  quasicharacter `‖·‖ ^ s` is inflated only for `s = 0`.

## References

* E. Artin, J. Tate, *Class Field Theory*, Chapter XV.
* J. Tate, *Number theoretic background*, in *Automorphic Forms, Representations and L-functions*,
  Proc. Sympos. Pure Math. 33, Part 2, Section 2.
-/

public section

noncomputable section

namespace TauCeti.ClassFieldTheory

variable (K : Type) [Field K] [NumberField K] (H : Type*) [Monoid H] [TopologicalSpace H]

/-- Inflation does not change the image, because `W_K → Gal(Kˢ/K)` is surjective. -/
theorem range_comp_globalWeilToAbsolute {H : Type*} [Monoid H] [TopologicalSpace H]
    (ψ : AbsoluteGaloisGroup K →ₜ* H) :
    Set.range (ψ.comp (globalWeilToAbsolute K)) = Set.range ψ := by
  rw [ContinuousMonoidHom.coe_comp, (globalWeilToAbsolute_surjective K).range_comp]

/-- **Inflation from the absolute Galois group to the global Weil group.** Composition with
`W_K → Gal(Kˢ/K)` identifies the continuous homomorphisms from the absolute Galois group with the
continuous homomorphisms from `W_K` that are trivial on the identity component. -/
def globalWeilInflationEquiv :
    (AbsoluteGaloisGroup K →ₜ* H) ≃ {φ : GlobalWeilGroup K →ₜ* H //
      Subgroup.connectedComponentOfOne (GlobalWeilGroup K) ≤ (φ : GlobalWeilGroup K →* H).ker} :=
  (ContinuousMonoidHom.homEquivOfIsQuotientMap (globalWeilToAbsolute K)
    (isOpenQuotientMap_globalWeilToAbsolute K).isQuotientMap).trans <|
      Equiv.subtypeEquivRight fun _ ↦ by rw [ker_globalWeilToAbsolute]

variable {H}

/-- Inflation is composition with `W_K → Gal(Kˢ/K)`. -/
@[simp]
theorem coe_globalWeilInflationEquiv_apply (ψ : AbsoluteGaloisGroup K →ₜ* H) :
    (globalWeilInflationEquiv K H ψ : GlobalWeilGroup K →ₜ* H) =
      ψ.comp (globalWeilToAbsolute K) := by
  rw [globalWeilInflationEquiv, Equiv.trans_apply, Equiv.subtypeEquivRight_apply_coe,
    ContinuousMonoidHom.homEquivOfIsQuotientMap_apply_coe]

variable {K}

/-- The homomorphism from the absolute Galois group that corresponds to `φ : W_K → H` has the value
`φ w` at the image of `w`. -/
@[simp]
theorem globalWeilInflationEquiv_symm_apply_globalWeilToAbsolute
    (φ : {φ : GlobalWeilGroup K →ₜ* H //
      Subgroup.connectedComponentOfOne (GlobalWeilGroup K) ≤ (φ : GlobalWeilGroup K →* H).ker})
    (w : GlobalWeilGroup K) :
    (globalWeilInflationEquiv K H).symm φ (globalWeilToAbsolute K w) = (φ : _ →ₜ* H) w := by
  have h := coe_globalWeilInflationEquiv_apply K ((globalWeilInflationEquiv K H).symm φ)
  rw [Equiv.apply_symm_apply] at h
  exact (DFunLike.congr_fun h w).symm

/-- A continuous homomorphism from the global Weil group is inflated from the absolute Galois group
exactly when it is trivial on the identity component. -/
theorem exists_comp_globalWeilToAbsolute_eq_iff {φ : GlobalWeilGroup K →ₜ* H} :
    (∃ ψ : AbsoluteGaloisGroup K →ₜ* H, ψ.comp (globalWeilToAbsolute K) = φ) ↔
      Subgroup.connectedComponentOfOne (GlobalWeilGroup K) ≤ (φ : GlobalWeilGroup K →* H).ker := by
  refine ⟨?_, fun h ↦ ⟨(globalWeilInflationEquiv K H).symm ⟨φ, h⟩, ContinuousMonoidHom.ext fun w ↦
    globalWeilInflationEquiv_symm_apply_globalWeilToAbsolute ⟨φ, h⟩ w⟩⟩
  rintro ⟨ψ, rfl⟩
  rw [← coe_globalWeilInflationEquiv_apply]
  exact (globalWeilInflationEquiv K H ψ).property

/-! ### Homomorphisms with finite image -/

variable (K H) in
/-- **Continuous homomorphisms with finite image from the absolute Galois group and from the global
Weil group to a** `T₁` **monoid** `H` **are the same**: composition with `W_K → Gal(Kˢ/K)` is a
bijection between them. -/
def globalWeilFiniteImageEquiv [T1Space H] :
    {ψ : AbsoluteGaloisGroup K →ₜ* H // (Set.range ψ).Finite} ≃
      {φ : GlobalWeilGroup K →ₜ* H // (Set.range φ).Finite} :=
  ((globalWeilInflationEquiv K H).subtypeEquiv fun ψ ↦ by
    rw [coe_globalWeilInflationEquiv_apply, range_comp_globalWeilToAbsolute]).trans <|
    Equiv.subtypeSubtypeEquivSubtype fun {φ} ↦ φ.connectedComponentOfOne_le_ker_of_finite_range

/-- The equivalence between homomorphisms with finite image is composition with
`W_K → Gal(Kˢ/K)`. -/
@[simp]
theorem coe_globalWeilFiniteImageEquiv_apply [T1Space H]
    (ψ : {ψ : AbsoluteGaloisGroup K →ₜ* H // (Set.range ψ).Finite}) :
    (globalWeilFiniteImageEquiv K H ψ : GlobalWeilGroup K →ₜ* H) =
      (ψ : AbsoluteGaloisGroup K →ₜ* H).comp (globalWeilToAbsolute K) := by
  rw [globalWeilFiniteImageEquiv, Equiv.trans_apply, Equiv.subtypeSubtypeEquivSubtype_apply_coe,
    Equiv.subtypeEquiv_apply, coe_globalWeilInflationEquiv_apply]

/-- The homomorphism from the absolute Galois group that corresponds to a homomorphism `φ` from
`W_K` with finite image has the value `φ w` at the image of `w`. -/
@[simp]
theorem globalWeilFiniteImageEquiv_symm_apply_globalWeilToAbsolute [T1Space H]
    (φ : {φ : GlobalWeilGroup K →ₜ* H // (Set.range φ).Finite}) (w : GlobalWeilGroup K) :
    ((globalWeilFiniteImageEquiv K H).symm φ : AbsoluteGaloisGroup K →ₜ* H)
      (globalWeilToAbsolute K w) = (φ : GlobalWeilGroup K →ₜ* H) w := by
  obtain ⟨ψ, rfl⟩ := (globalWeilFiniteImageEquiv K H).surjective φ
  simp

/-- **Into a group without small subgroups, the homomorphisms inflated from the absolute Galois
group are those with finite image.** -/
theorem exists_comp_globalWeilToAbsolute_eq_iff_finite_range {H : Type*} [Group H]
    [TopologicalSpace H] (hH : HasNoSmallSubgroups H) {φ : GlobalWeilGroup K →ₜ* H} :
    (∃ ψ : AbsoluteGaloisGroup K →ₜ* H, ψ.comp (globalWeilToAbsolute K) = φ) ↔
      (Set.range φ).Finite := by
  have := (globalWeilToAbsoluteEquiv K).symm.toHomeomorph.compactSpace
  exact exists_comp_globalWeilToAbsolute_eq_iff.trans
    (φ.finite_range_iff_connectedComponentOfOne_le_ker hH).symm

/-- **The complex representations of the global Weil group that come from the absolute Galois group
are those with finite image.** -/
theorem exists_comp_globalWeilToAbsolute_eq_iff_finite_range_generalLinearGroup {n : Type*}
    [Fintype n] [DecidableEq n] {φ : GlobalWeilGroup K →ₜ* Matrix.GeneralLinearGroup n ℂ} :
    (∃ ψ : AbsoluteGaloisGroup K →ₜ* Matrix.GeneralLinearGroup n ℂ,
      ψ.comp (globalWeilToAbsolute K) = φ) ↔ (Set.range φ).Finite :=
  exists_comp_globalWeilToAbsolute_eq_iff_finite_range (hasNoSmallSubgroups_generalLinearGroup n ℂ)

/-- The norm quasicharacter `‖·‖ ^ s` of the global Weil group is inflated from the absolute Galois
group only for `s = 0`, when it is trivial. -/
theorem exists_comp_globalWeilToAbsolute_eq_globalWeilNormPow_iff {s : ℂ} :
    (∃ ψ : AbsoluteGaloisGroup K →ₜ* ℂˣ, ψ.comp (globalWeilToAbsolute K) = globalWeilNormPow K s) ↔
      s = 0 :=
  (exists_comp_globalWeilToAbsolute_eq_iff_finite_range (hasNoSmallSubgroups_units ℂ)).trans
    finite_range_globalWeilNormPow_iff

/-! ### Homomorphisms to totally disconnected groups -/

variable (K H) in
/-- **Every continuous homomorphism from the global Weil group to a totally disconnected group is
inflated from the absolute Galois group**: composition with `W_K → Gal(Kˢ/K)` is a bijection between
the continuous homomorphisms to `H`. -/
def globalWeilTotallyDisconnectedEquiv [TotallyDisconnectedSpace H] :
    (AbsoluteGaloisGroup K →ₜ* H) ≃ (GlobalWeilGroup K →ₜ* H) :=
  (globalWeilInflationEquiv K H).trans <|
    Equiv.subtypeUnivEquiv fun φ ↦
      φ.connectedComponentOfOne_le_ker (isTotallyDisconnected_of_totallyDisconnectedSpace _)

/-- The equivalence for a totally disconnected target is composition with `W_K → Gal(Kˢ/K)`. -/
@[simp]
theorem globalWeilTotallyDisconnectedEquiv_apply [TotallyDisconnectedSpace H]
    (ψ : AbsoluteGaloisGroup K →ₜ* H) :
    globalWeilTotallyDisconnectedEquiv K H ψ = ψ.comp (globalWeilToAbsolute K) := by
  rw [globalWeilTotallyDisconnectedEquiv, Equiv.trans_apply, Equiv.subtypeUnivEquiv_apply,
    coe_globalWeilInflationEquiv_apply]

/-- For a totally disconnected target, the homomorphism from the absolute Galois group that
corresponds to `φ : W_K → H` has the value `φ w` at the image of `w`. -/
@[simp]
theorem globalWeilTotallyDisconnectedEquiv_symm_apply_globalWeilToAbsolute
    [TotallyDisconnectedSpace H] (φ : GlobalWeilGroup K →ₜ* H) (w : GlobalWeilGroup K) :
    (globalWeilTotallyDisconnectedEquiv K H).symm φ (globalWeilToAbsolute K w) = φ w := by
  obtain ⟨ψ, rfl⟩ := (globalWeilTotallyDisconnectedEquiv K H).surjective φ
  rw [Equiv.symm_apply_apply, globalWeilTotallyDisconnectedEquiv_apply,
    ContinuousMonoidHom.coe_comp, Function.comp_apply]

end TauCeti.ClassFieldTheory
