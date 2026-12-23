/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.NumberTheory.ClassFieldTheory.Local.NormCharacter.Basic
public import TauCeti.NumberTheory.ClassFieldTheory.Local.NormCharacter
import TauCeti.NumberTheory.LocalField.Norm.Etale
import TauCeti.RingTheory.Artinian.EquivPi
import TauCeti.NumberTheory.LocalField.Topology
import Mathlib.Topology.Metrizable.Urysohn
/-! # The continuous norm character of a quadratic étale algebra

Over a nonarchimedean local field, `localNormCharacter` has kernel the norm group.
To compute its index for a base in any universe, transport the field case to a small
copy of the base and apply `index_normGroup_eq_two`. The split norm is surjective.
See Milne, *Class Field Theory*, III, Theorem 3.1. -/
public noncomputable section
namespace TauCeti.ClassFieldTheory
section NormIndex
open Module Algebra.IsQuadraticExtension
variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
/-- A separable quadratic extension of a nonarchimedean local field has norm index two. -/
theorem index_normGroup_eq_two_of_isQuadraticExtension_of_isSeparable
    (L : Type*) [Field L] [Algebra K L] [Algebra.IsQuadraticExtension K L]
    [Algebra.IsSeparable K L] : (normGroup K L).index = 2 := by
  -- Apply local reciprocity to a small copy of K, viewed as a degree-one extension.
  obtain ⟨_, hf⟩ := TopologicalSpace.exists_embedding_l_infty K
  obtain ⟨S, ⟨r⟩⟩ := (small_of_injective hf.injective : Small.{0} K).equiv_small
  let := r.symm.field
  let e : S ≃+* K := r.symm.ringEquiv
  let := e.symm.toRingHom.toAlgebra
  have : Module.Finite K S := Module.Finite.of_surjective (Algebra.linearMap K S) e.symm.surjective
  let := algebraicExtensionValuativeRel K S
  let := algebraicExtensionNormedFieldTopology K S
  have := finiteExtension_isNonarchimedeanLocalField K S
  let := ((algebraMap K L).comp e.toRingHom).toAlgebra
  have : Algebra.IsQuadraticExtension S L :=
    ⟨(Algebra.finrank_eq_of_equiv_equiv e (RingEquiv.refl L) rfl).trans (finrank_eq_two K L)⟩
  have := (Algebra.IsSeparable.iff_of_equiv_equiv e (RingEquiv.refl L) rfl).mpr inferInstance
  rw [← Subgroup.index_comap_of_surjective (normGroup K L) (f := Units.map (e : S →* K))
    (Units.mapEquiv e.toMulEquiv).surjective, ← e.normGroup_eq_comap_of_equiv_equiv
    (RingEquiv.refl L) rfl, index_normGroup_eq_two]
variable (A : Type*) [CommRing A] [Algebra K A] [Algebra.Etale K A]
  (hr : finrank K A = 2)
include hr
/-- Over a nonarchimedean local field, a quadratic étale algebra has norm index two
in the field case and one in the split case. -/
theorem index_normGroup_of_etale_of_finrank_eq_two [Decidable (IsField A)] :
    (normGroup K A).index = if IsField A then 2 else 1 := by
  split
  next hf =>
    let := hf.toField
    have : Algebra.IsQuadraticExtension K A := ⟨hr⟩
    have : Algebra.IsSeparable K A := Algebra.FormallyUnramified.isSeparable K A
    exact index_normGroup_eq_two_of_isQuadraticExtension_of_isSeparable K A
  next hf =>
    have := Algebra.FormallyUnramified.isReduced_of_field K A
    have hs := Algebra.isField_or_nonempty_algEquiv_prod_of_isReduced_of_finrank_eq_two K A hr
    obtain ⟨e⟩ := hs.resolve_left hf
    rw [e.normGroup_eq, normGroup_def, range_normUnits_prod_self, Subgroup.index_top]
/-- Over a nonarchimedean local field the norm index of a quadratic étale algebra divides two. -/
theorem index_normGroup_dvd_two_of_etale_of_finrank_eq_two : (normGroup K A).index ∣ 2 := by
  classical
  rw [index_normGroup_of_etale_of_finrank_eq_two K A hr]
  split <;> simp
end NormIndex
variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] (A : Type*) [CommRing A] [Algebra K A] [Algebra.Etale K A]
  (hr : Module.finrank K A = 2)
/-- The continuous sign of a quadratic étale algebra over a nonarchimedean local field. -/
def localNormCharacter : Kˣ →ₜ* ℤˣ :=
  have := Module.nontrivial_of_finrank_eq_succ hr
  normCharacterContinuous K A (index_normGroup_dvd_two_of_etale_of_finrank_eq_two K A hr)
    (isOpen_normGroup_of_etale K A)
@[simp] theorem coe_localNormCharacter :
    (localNormCharacter K A hr : Kˣ →* ℤˣ) = normCharacter K A := (rfl)
@[simp] theorem localNormCharacter_apply (a : Kˣ) :
    localNormCharacter K A hr a = normCharacter K A a := (rfl)
/-- The continuous quadratic sign has the norm group as its kernel. -/
theorem ker_localNormCharacter :
    (localNormCharacter K A hr : Kˣ →* ℤˣ).ker = normGroup K A := by
  rw [coe_localNormCharacter, normGroup_def]
  apply ker_normCharacter
  rw [← normGroup_def]
  exact index_normGroup_dvd_two_of_etale_of_finrank_eq_two K A hr
end TauCeti.ClassFieldTheory
