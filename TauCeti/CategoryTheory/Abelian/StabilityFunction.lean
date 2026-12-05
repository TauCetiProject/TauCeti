/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.GrothendieckGroup.Abelian
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.SpecialFunctions.Complex.Arg

/-!
# Stability functions on abelian categories

A `CategoryTheory.StabilityFunction` is a central charge on `TauCeti.AbelianK0` taking
nonzero objects into the semi-closed upper half-plane. Semistability is defined by comparing
the phase of an object with those of its nonzero subobjects, as in Bridgeland,
*Stability conditions on triangulated categories*, Definitions 2.1 and 2.2.
The short exact sequence relation in `TauCeti.AbelianK0.of_shortExact` gives the phase
see-saw and hence `CategoryTheory.StabilityFunction.isSemistable_iff_quotients`.
-/

public section

open TauCeti

namespace CategoryTheory

open Limits

universe w v u

/-- A central charge on `AbelianK0 C` sending each nonzero object into the open upper
half-plane or onto the negative real axis, expressed by positivity of `Complex.arg`. -/
structure StabilityFunction (C : Type u) [Category.{v} C] [Abelian C] [EssentiallySmall.{w} C] where
  /-- The additive central charge on the abelian Grothendieck group. -/
  centralCharge : AbelianK0 C →+ ℂ
  /-- The image of each nonzero object lies in the semi-closed upper half-plane. -/
  arg_pos (X : C) : ¬ IsZero X → 0 < (centralCharge (AbelianK0.of X)).arg

namespace StabilityFunction

variable {C : Type u} [Category.{v} C] [Abelian C] [EssentiallySmall.{w} C]

/-- The phase of an object is the argument of its central charge divided by `π`. -/
noncomputable def phase (Z : StabilityFunction C) (X : C) : ℝ :=
  (Z.centralCharge (AbelianK0.of X)).arg / Real.pi

/-- Evaluating `phase` gives the normalized argument of the central charge on `[X]`. -/
@[simp] theorem phase_apply (Z : StabilityFunction C) (X : C) :
    Z.phase X = (Z.centralCharge (AbelianK0.of X)).arg / Real.pi := (rfl)

/-- The phase of a nonzero object belongs to `(0, 1]`. -/
theorem phase_mem_Ioc (Z : StabilityFunction C) {X : C} (hX : ¬ IsZero X) :
    Z.phase X ∈ Set.Ioc (0 : ℝ) 1 := by
  exact ⟨div_pos (Z.arg_pos X hX) Real.pi_pos,
    (div_le_one₀ Real.pi_pos).2 (Complex.arg_le_pi _)⟩

/-- For nonzero objects, phase order is determined by the oriented determinant of their
central charges. -/
theorem phase_le_iff_determinant (Z : StabilityFunction C) {A B : C}
    (hA : ¬ IsZero A) (hB : ¬ IsZero B) :
    Z.phase A ≤ Z.phase B ↔
      0 ≤ (Z.centralCharge (AbelianK0.of A)).re * (Z.centralCharge (AbelianK0.of B)).im -
        (Z.centralCharge (AbelianK0.of A)).im * (Z.centralCharge (AbelianK0.of B)).re := by
  let z (X : C) : ℂ := Z.centralCharge (AbelianK0.of X)
  have ha : 0 < (z A).arg := Z.arg_pos A hA
  have hb : 0 < (z B).arg := Z.arg_pos B hB
  have ha₀ : z A ≠ 0 := fun h => ha.ne' (h ▸ Complex.arg_zero)
  have hb₀ : z B ≠ 0 := fun h => hb.ne' (h ▸ Complex.arg_zero)
  have hab : (z B).arg - (z A).arg ∈ Set.Ioc (-Real.pi) Real.pi :=
    ⟨by linarith [Complex.arg_le_pi (z A)], by linarith [Complex.arg_le_pi (z B)]⟩
  rw [phase_apply, phase_apply, div_le_div_iff_of_pos_right Real.pi_pos]
  exact Complex.arg_le_arg_iff_of_sub_mem_Ioc ha₀ hb₀ hab

/-- A zero object has phase zero under the total definition of `phase`. -/
theorem phase_eq_zero_of_isZero (Z : StabilityFunction C) {X : C} (hX : IsZero X) :
    Z.phase X = 0 := by
  simp only [phase_apply, AbelianK0.of_eq_zero_of_isZero hX, map_zero, Complex.arg_zero, zero_div]

/-- Isomorphic objects have equal `phase`. -/
theorem phase_eq_of_iso (Z : StabilityFunction C) {X Y : C} (e : X ≅ Y) :
    Z.phase X = Z.phase Y := by
  simp only [phase_apply, AbelianK0.of_congr e]

/-- A nonzero object is semistable if every monomorphism into it from a nonzero
object has source of phase at most its own. -/
structure IsSemistable (Z : StabilityFunction C) (X : C) : Prop where
  /-- A semistable object is nonzero. -/
  not_isZero : ¬ IsZero X
  /-- No nonzero subobject has larger phase. -/
  phase_le_of_mono ⦃Y : C⦄ (i : Y ⟶ X) [Mono i] (hY : ¬ IsZero Y) : Z.phase Y ≤ Z.phase X

/-- The predicate `IsSemistable` is invariant under isomorphism of objects. -/
theorem isSemistable_iff_of_iso (Z : StabilityFunction C) {X Y : C} (e : X ≅ Y) :
    Z.IsSemistable X ↔ Z.IsSemistable Y := by
  have transport {A B : C} (i : A ≅ B) (hA : Z.IsSemistable A) : Z.IsSemistable B := by
    refine ⟨fun hB => hA.not_isZero (hB.of_iso i), fun W m _ hW => ?_⟩
    rw [← Z.phase_eq_of_iso i]
    exact hA.phase_le_of_mono (m ≫ i.inv) hW
  exact ⟨transport e, transport e.symm⟩

/-- In a short exact sequence with nonzero quotient, the subobject has phase at most that of
the middle term if and only if the middle term has phase at most that of the quotient. -/
theorem phase_le_phase_iff_of_shortExact (Z : StabilityFunction C) {S : ShortComplex C}
    (hS : S.ShortExact) (h₃ : ¬ IsZero S.X₃) :
    Z.phase S.X₁ ≤ Z.phase S.X₂ ↔ Z.phase S.X₂ ≤ Z.phase S.X₃ := by
  have : Epi S.g := hS.epi_g
  have h₂ : ¬ IsZero S.X₂ := fun h => h₃ (IsZero.of_epi S.g h)
  have hK : (AbelianK0.of S.X₂ : AbelianK0 C) = AbelianK0.of S.X₁ + AbelianK0.of S.X₃ :=
    AbelianK0.of_shortExact hS
  by_cases h₁ : IsZero S.X₁
  · have heq : Z.phase S.X₂ = Z.phase S.X₃ := by
      simp only [phase_apply, hK, AbelianK0.of_eq_zero_of_isZero h₁, zero_add]
    rw [Z.phase_eq_zero_of_isZero h₁, heq]
    exact iff_of_true (Z.phase_mem_Ioc h₃).1.le le_rfl
  let z (X : C) : ℂ := Z.centralCharge (AbelianK0.of X)
  have hadd : z S.X₂ = z S.X₁ + z S.X₃ := by
    simp only [z, hK, map_add]
  have hcompare₁ : Z.phase S.X₁ ≤ Z.phase S.X₂ ↔
      0 ≤ (z S.X₁).re * (z S.X₂).im - (z S.X₁).im * (z S.X₂).re :=
    Z.phase_le_iff_determinant h₁ h₂
  have hcompare₂ : Z.phase S.X₂ ≤ Z.phase S.X₃ ↔
      0 ≤ (z S.X₂).re * (z S.X₃).im - (z S.X₂).im * (z S.X₃).re :=
    Z.phase_le_iff_determinant h₂ h₃
  have hdet : (z S.X₁).re * (z S.X₂).im - (z S.X₁).im * (z S.X₂).re =
      (z S.X₂).re * (z S.X₃).im - (z S.X₂).im * (z S.X₃).re := by
    rw [hadd]
    simp only [Complex.add_re, Complex.add_im]
    ring
  rw [hcompare₁, hcompare₂, hdet]

/-- A nonzero object is semistable if and only if every epimorphism to a nonzero object
has target of phase at least its own. -/
theorem isSemistable_iff_quotients (Z : StabilityFunction C) (X : C) :
    Z.IsSemistable X ↔
      ¬ IsZero X ∧ ∀ ⦃Q : C⦄ (p : X ⟶ Q) [Epi p], ¬ IsZero Q → Z.phase X ≤ Z.phase Q := by
  constructor
  · intro h
    refine ⟨h.not_isZero, fun Q p _ hQ => ?_⟩
    have hS : (ShortComplex.mk (kernel.ι p) p (kernel.condition p)).ShortExact :=
      { exact := ShortComplex.exact_kernel p }
    have hker : Z.phase (kernel p) ≤ Z.phase X := by
      by_cases hk : IsZero (kernel p)
      · rw [Z.phase_eq_zero_of_isZero hk]
        exact (Z.phase_mem_Ioc h.not_isZero).1.le
      · exact h.phase_le_of_mono (kernel.ι p) hk
    exact (Z.phase_le_phase_iff_of_shortExact hS hQ).mp hker
  · rintro ⟨hX, hquot⟩
    refine ⟨hX, fun Y i _ _ => ?_⟩
    by_cases hc : IsZero (cokernel i)
    · have hK : (AbelianK0.of X : AbelianK0 C) = AbelianK0.of Y :=
        (AbelianK0.of_eq_add_of_cokernel i).trans (by
          rw [AbelianK0.of_eq_zero_of_isZero hc, add_zero])
      simp only [phase_apply, hK, le_refl]
    · have hS : (ShortComplex.mk i (cokernel.π i) (cokernel.condition i)).ShortExact :=
        { exact := ShortComplex.exact_cokernel i }
      exact (Z.phase_le_phase_iff_of_shortExact hS hc).mpr (hquot (cokernel.π i) hc)

end StabilityFunction

end CategoryTheory
