/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.GrothendieckGroup.Abelian
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Mathlib.CategoryTheory.Simple
public import TauCeti.CategoryTheory.ObjectProperty.Extensions
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.Analysis.SpecialFunctions.Complex.Arg

/-!
# Stability functions on abelian categories

A `CategoryTheory.StabilityFunction` is a central charge on `TauCeti.AbelianK0` taking
nonzero objects into the semi-closed upper half-plane. Semistability is defined by comparing
the phase of an object with those of its nonzero subobjects, as in Bridgeland,
*Stability conditions on triangulated categories*, Definitions 2.1 and 2.2.
The short exact sequence relation in `TauCeti.AbelianK0.of_shortExact` gives the phase
see-saw and hence `CategoryTheory.StabilityFunction.isSemistable_iff_quotients`.

A nonzero morphism between semistable objects does not decrease the phase
(`CategoryTheory.StabilityFunction.IsSemistable.phase_le_of_ne_zero`). The semistable objects of
phase `φ` together with the zero objects form the object property
`CategoryTheory.StabilityFunction.slice`, which is closed under extensions, kernels and cokernels,
so its full subcategory is abelian. These are the remarks following Bridgeland's Definition 2.2;
the phases of a stability function lie in `(0, 1]`, so the slices of other phases contain only the
zero objects.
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

/-- The central charge of an object vanishes exactly when the object is zero. -/
@[simp]
theorem centralCharge_eq_zero_iff (Z : StabilityFunction C) {X : C} :
    Z.centralCharge (AbelianK0.of X) = 0 ↔ IsZero X :=
  ⟨fun h => not_not.1 fun hX => (Z.arg_pos X hX).ne' (by rw [h, Complex.arg_zero]),
    fun h => by rw [AbelianK0.of_eq_zero_of_isZero h, map_zero]⟩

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

/-- Every object, zero or not, has nonnegative phase. -/
theorem phase_nonneg (Z : StabilityFunction C) (X : C) : 0 ≤ Z.phase X := by
  by_cases hX : IsZero X
  · exact (Z.phase_eq_zero_of_isZero hX).ge
  · exact (Z.phase_mem_Ioc hX).1.le

/-- An object of larger phase than some object is nonzero. -/
theorem not_isZero_of_phase_lt (Z : StabilityFunction C) {X Y : C} (h : Z.phase Y < Z.phase X) :
    ¬ IsZero X :=
  fun hX ↦ ((Z.phase_nonneg Y).trans_lt h).ne' (Z.phase_eq_zero_of_isZero hX)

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

/-- Semistability is invariant under isomorphism. -/
instance (Z : StabilityFunction C) : ObjectProperty.IsClosedUnderIsomorphisms Z.IsSemistable :=
  ⟨fun e h => (Z.isSemistable_iff_of_iso e).1 h⟩

/-- A simple object is semistable. -/
theorem isSemistable_of_simple (Z : StabilityFunction C) (X : C) [Simple X] :
    Z.IsSemistable X where
  not_isZero := Simple.not_isZero X
  phase_le_of_mono Y i _ hY := by
    have : IsIso i := isIso_of_mono_of_ne_zero fun h => hY (IsZero.of_mono_eq_zero i h)
    exact (Z.phase_eq_of_iso (asIso i)).le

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

/-- In a short exact sequence with nonzero outer terms, the subobject has phase strictly less than
that of the middle term if and only if the middle term has phase strictly less than that of the
quotient. -/
theorem phase_lt_phase_iff_of_shortExact (Z : StabilityFunction C) {S : ShortComplex C}
    (hS : S.ShortExact) (h₁ : ¬ IsZero S.X₁) (h₃ : ¬ IsZero S.X₃) :
    Z.phase S.X₁ < Z.phase S.X₂ ↔ Z.phase S.X₂ < Z.phase S.X₃ := by
  have : Epi S.g := hS.epi_g
  have h₂ : ¬ IsZero S.X₂ := fun h => h₃ (IsZero.of_epi S.g h)
  let z (X : C) : ℂ := Z.centralCharge (AbelianK0.of X)
  have hadd : z S.X₂ = z S.X₁ + z S.X₃ := by
    simp only [z, AbelianK0.of_shortExact hS, map_add]
  rw [← not_le, ← not_le, Z.phase_le_iff_determinant h₂ h₁, Z.phase_le_iff_determinant h₃ h₂]
  have hdet : (z S.X₂).re * (z S.X₁).im - (z S.X₂).im * (z S.X₁).re =
      (z S.X₃).re * (z S.X₂).im - (z S.X₃).im * (z S.X₂).re := by
    rw [hadd]
    simp only [Complex.add_re, Complex.add_im]
    ring
  rw [hdet]

/-- In a short exact sequence with nonzero outer terms, the subobject and the middle term have
the same phase if and only if the middle term and the quotient do. -/
theorem phase_eq_phase_iff_of_shortExact (Z : StabilityFunction C) {S : ShortComplex C}
    (hS : S.ShortExact) (h₁ : ¬ IsZero S.X₁) (h₃ : ¬ IsZero S.X₃) :
    Z.phase S.X₁ = Z.phase S.X₂ ↔ Z.phase S.X₂ = Z.phase S.X₃ := by
  have hle := Z.phase_le_phase_iff_of_shortExact hS h₃
  have hlt := Z.phase_lt_phase_iff_of_shortExact hS h₁ h₃
  constructor <;> intro h
  · exact le_antisymm (hle.1 h.le) (not_lt.1 fun h' => (hlt.2 h').ne h)
  · exact le_antisymm (hle.2 h.le) (not_lt.1 fun h' => (hlt.1 h').ne h)

/-- In a short exact sequence whose quotient is zero, the middle term has the phase of the
subobject. -/
theorem phase_X₂_eq_phase_X₁_of_isZero_X₃ (Z : StabilityFunction C) {S : ShortComplex C}
    (hS : S.ShortExact) (h₃ : IsZero S.X₃) : Z.phase S.X₂ = Z.phase S.X₁ := by
  have : IsIso S.f := hS.isIso_f_iff.2 h₃
  exact (Z.phase_eq_of_iso (asIso S.f)).symm

/-- In a short exact sequence whose subobject is zero, the middle term has the phase of the
quotient. -/
theorem phase_X₂_eq_phase_X₃_of_isZero_X₁ (Z : StabilityFunction C) {S : ShortComplex C}
    (hS : S.ShortExact) (h₁ : IsZero S.X₁) : Z.phase S.X₂ = Z.phase S.X₃ := by
  have : IsIso S.g := hS.isIso_g_iff.2 h₁
  exact Z.phase_eq_of_iso (asIso S.g)

/-- The quotient of `Y` by a subobject `X` of larger phase than `Y` is nonzero. -/
theorem not_isZero_cokernel_of_phase_lt (Z : StabilityFunction C) {X Y : C} (i : X ⟶ Y) [Mono i]
    (h : Z.phase Y < Z.phase X) : ¬ IsZero (cokernel i) :=
  -- The terms of `ShortComplex.cokernelSequence i` are `X`, `Y` and `cokernel i`, by definition.
  mt (Z.phase_X₂_eq_phase_X₁_of_isZero_X₃ (cokernelSequence_shortExact i)) h.ne

/-- The quotient of `Y` by a subobject `X` of larger phase than `Y` has smaller phase than `Y`. -/
theorem phase_cokernel_lt (Z : StabilityFunction C) {X Y : C} (i : X ⟶ Y) [Mono i]
    (h : Z.phase Y < Z.phase X) : Z.phase (cokernel i) < Z.phase Y :=
  -- The terms of `ShortComplex.cokernelSequence i` are `X`, `Y` and `cokernel i`, by definition.
  (lt_iff_lt_of_le_iff_le (Z.phase_le_phase_iff_of_shortExact (cokernelSequence_shortExact i)
    (Z.not_isZero_cokernel_of_phase_lt i h))).1 h

/-- A nonzero middle term of a short exact sequence has phase at most `φ` when each nonzero outer
term does. -/
theorem phase_le_of_shortExact (Z : StabilityFunction C) {S : ShortComplex C}
    (hS : S.ShortExact) (h₂ : ¬ IsZero S.X₂) {φ : ℝ}
    (h₁ : ¬ IsZero S.X₁ → Z.phase S.X₁ ≤ φ) (h₃ : ¬ IsZero S.X₃ → Z.phase S.X₃ ≤ φ) :
    Z.phase S.X₂ ≤ φ := by
  by_cases hz₃ : IsZero S.X₃
  · rw [Z.phase_X₂_eq_phase_X₁_of_isZero_X₃ hS hz₃]
    exact h₁ fun hz₁ => h₂ (hS.exact.isZero_X₂ (hz₁.eq_of_src _ _) (hz₃.eq_of_tgt _ _))
  by_cases hz₁ : IsZero S.X₁
  · rw [Z.phase_X₂_eq_phase_X₃_of_isZero_X₁ hS hz₁]
    exact h₃ hz₃
  by_contra! hlt
  exact hlt.not_ge (((Z.phase_le_phase_iff_of_shortExact hS hz₃).1
    ((h₁ hz₁).trans hlt.le)).trans (h₃ hz₃))

/-- A nonzero middle term of a short exact sequence has phase at least `φ` when each nonzero outer
term does. -/
theorem le_phase_of_shortExact (Z : StabilityFunction C) {S : ShortComplex C}
    (hS : S.ShortExact) (h₂ : ¬ IsZero S.X₂) {φ : ℝ}
    (h₁ : ¬ IsZero S.X₁ → φ ≤ Z.phase S.X₁) (h₃ : ¬ IsZero S.X₃ → φ ≤ Z.phase S.X₃) :
    φ ≤ Z.phase S.X₂ := by
  by_cases hz₃ : IsZero S.X₃
  · rw [Z.phase_X₂_eq_phase_X₁_of_isZero_X₃ hS hz₃]
    exact h₁ fun hz₁ => h₂ (hS.exact.isZero_X₂ (hz₁.eq_of_src _ _) (hz₃.eq_of_tgt _ _))
  by_cases hz₁ : IsZero S.X₁
  · rw [Z.phase_X₂_eq_phase_X₃_of_isZero_X₁ hS hz₁]
    exact h₃ hz₃
  by_contra! hlt
  have : Z.phase S.X₂ < Z.phase S.X₃ := hlt.trans_le (h₃ hz₃)
  have := (Z.phase_lt_phase_iff_of_shortExact hS hz₁ hz₃).2 this
  linarith [h₁ hz₁]

/-- A nonzero morphism between semistable objects does not decrease the phase. -/
theorem IsSemistable.phase_le_of_ne_zero {Z : StabilityFunction C} {X Y : C}
    (hX : Z.IsSemistable X) (hY : Z.IsSemistable Y) {f : X ⟶ Y} (hf : f ≠ 0) :
    Z.phase X ≤ Z.phase Y := by
  have hI : ¬ IsZero (Abelian.coimage f) := fun h => hf (by
    rw [← Abelian.coimage.fac f, h.eq_of_src (Abelian.factorThruCoimage f) 0, comp_zero])
  exact ((Z.isSemistable_iff_quotients X).1 hX).2 (Abelian.coimage.π f) hI |>.trans
    (hY.phase_le_of_mono (Abelian.factorThruCoimage f) hI)

/-- There are no nonzero morphisms from a semistable object to a semistable object of strictly
smaller phase. -/
theorem IsSemistable.hom_eq_zero_of_phase_lt {Z : StabilityFunction C} {X Y : C}
    (hX : Z.IsSemistable X) (hY : Z.IsSemistable Y) (h : Z.phase Y < Z.phase X) (f : X ⟶ Y) :
    f = 0 := by
  by_contra hf
  exact h.not_ge (hX.phase_le_of_ne_zero hY hf)

/-- The slice of phase `φ`: the semistable objects of phase `φ`, together with the zero objects.
It is closed under extensions, kernels and cokernels, so its full subcategory is abelian. -/
def slice (Z : StabilityFunction C) (φ : ℝ) : ObjectProperty C :=
  fun X => IsZero X ∨ Z.IsSemistable X ∧ Z.phase X = φ

variable {Z : StabilityFunction C} {φ : ℝ}

/-- An object lies in the slice of phase `φ` when it is zero or semistable of phase `φ`. -/
theorem slice_iff {X : C} : Z.slice φ X ↔ IsZero X ∨ Z.IsSemistable X ∧ Z.phase X = φ :=
  Iff.rfl

/-- A nonzero object lies in the slice of phase `φ` exactly when it is semistable of phase `φ`. -/
theorem slice_iff_of_not_isZero {X : C} (hX : ¬ IsZero X) :
    Z.slice φ X ↔ Z.IsSemistable X ∧ Z.phase X = φ :=
  or_iff_right hX

/-- A semistable object lies in the slice of its own phase. -/
theorem IsSemistable.slice_phase {X : C} (hX : Z.IsSemistable X) : Z.slice (Z.phase X) X :=
  Or.inr ⟨hX, rfl⟩

instance : (Z.slice φ).ContainsZero :=
  ⟨⟨_, isZero_zero C, Or.inl (isZero_zero C)⟩⟩

/-- A nonzero subobject of an object of the slice of phase `φ` has phase at most `φ`. -/
private theorem phase_le_of_mono_of_slice {X Y : C} (hX : Z.slice φ X) (i : Y ⟶ X) [Mono i]
    (hY : ¬ IsZero Y) : Z.phase Y ≤ φ := by
  obtain ⟨hs, rfl⟩ := (slice_iff_of_not_isZero fun h => hY (h.of_mono i)).1 hX
  exact hs.phase_le_of_mono i hY

/-- A nonzero quotient of an object of the slice of phase `φ` has phase at least `φ`. -/
private theorem le_phase_of_epi_of_slice {X Y : C} (hX : Z.slice φ X) (p : X ⟶ Y) [Epi p]
    (hY : ¬ IsZero Y) : φ ≤ Z.phase Y := by
  obtain ⟨hs, rfl⟩ := (slice_iff_of_not_isZero fun h => hY (h.of_epi p)).1 hX
  exact ((Z.isSemistable_iff_quotients X).1 hs).2 p hY

instance : (Z.slice φ).IsClosedUnderExtensions where
  prop_X₂_of_shortExact {S} hS h₁ h₃ := by
    have := hS.mono_f
    have := hS.epi_g
    by_cases h₂ : IsZero S.X₂
    · exact Or.inl h₂
    have hφ : Z.phase S.X₂ = φ := le_antisymm
      (Z.phase_le_of_shortExact hS h₂ (phase_le_of_mono_of_slice h₁ (𝟙 _))
        (phase_le_of_mono_of_slice h₃ (𝟙 _)))
      (Z.le_phase_of_shortExact hS h₂ (le_phase_of_epi_of_slice h₁ (𝟙 _))
        (le_phase_of_epi_of_slice h₃ (𝟙 _)))
    refine Or.inr ⟨⟨h₂, fun Y i _ hY => hφ ▸ ?_⟩, hφ⟩
    -- The subobject `Y` is an extension of a subobject of `S.X₃` by a subobject of `S.X₁`.
    let k : kernel (i ≫ S.g) ⟶ S.X₁ := hS.exact.lift (kernel.ι _ ≫ i) (by simp)
    have : Mono k := mono_of_mono_fac (hS.exact.lift_f _ _)
    have hT : (ShortComplex.mk _ _ (cokernel.condition (kernel.ι (i ≫ S.g)))).ShortExact :=
      { exact := ShortComplex.exact_cokernel _ }
    exact Z.phase_le_of_shortExact hT hY
      (phase_le_of_mono_of_slice h₁ k)
      (phase_le_of_mono_of_slice h₃ (Abelian.factorThruCoimage (i ≫ S.g)))

instance : (Z.slice φ).IsClosedUnderIsomorphisms :=
  (Z.slice φ).isClosedUnderIsomorphisms_of_isClosedUnderExtensions

/-- The kernel of a morphism between objects of the slice of phase `φ` lies in that slice. -/
private theorem slice_kernel {X Y : C} (f : X ⟶ Y) (hX : Z.slice φ X) (hY : Z.slice φ Y) :
    Z.slice φ (kernel f) := by
  by_cases hK : IsZero (kernel f)
  · exact Or.inl hK
  obtain ⟨hs, rfl⟩ := (slice_iff_of_not_isZero fun h => hK (h.of_mono (kernel.ι f))).1 hX
  have hS : (ShortComplex.mk _ _ (cokernel.condition (kernel.ι f))).ShortExact :=
    { exact := ShortComplex.exact_cokernel _ }
  have hφ : Z.phase (kernel f) = Z.phase X := by
    by_cases hI : IsZero (Abelian.coimage f)
    · exact (Z.phase_X₂_eq_phase_X₁_of_isZero_X₃ hS hI).symm
    · exact (Z.phase_eq_phase_iff_of_shortExact hS hK hI).2 (le_antisymm
        (le_phase_of_epi_of_slice hX (Abelian.coimage.π f) hI)
        (phase_le_of_mono_of_slice hY (Abelian.factorThruCoimage f) hI))
  exact Or.inr ⟨⟨hK, fun W i _ hW => hφ ▸ hs.phase_le_of_mono (i ≫ kernel.ι f) hW⟩, hφ⟩

/-- The cokernel of a morphism between objects of the slice of phase `φ` lies in that slice. -/
private theorem slice_cokernel {X Y : C} (f : X ⟶ Y) (hX : Z.slice φ X) (hY : Z.slice φ Y) :
    Z.slice φ (cokernel f) := by
  by_cases hQ : IsZero (cokernel f)
  · exact Or.inl hQ
  obtain ⟨hs, rfl⟩ := (slice_iff_of_not_isZero fun h => hQ (h.of_epi (cokernel.π f))).1 hY
  have hS : (ShortComplex.mk _ _ (kernel.condition (cokernel.π f))).ShortExact :=
    { exact := ShortComplex.exact_kernel _ }
  have hφ : Z.phase (cokernel f) = Z.phase Y := by
    by_cases hI : IsZero (Abelian.image f)
    · exact (Z.phase_X₂_eq_phase_X₃_of_isZero_X₁ hS hI).symm
    · exact ((Z.phase_eq_phase_iff_of_shortExact hS hI hQ).1 (le_antisymm
        (phase_le_of_mono_of_slice hY (Abelian.image.ι f) hI)
        (le_phase_of_epi_of_slice hX (Abelian.factorThruImage f) hI))).symm
  refine Or.inr ⟨(Z.isSemistable_iff_quotients _).2 ⟨hQ, fun W p _ hW => hφ ▸ ?_⟩, hφ⟩
  exact ((Z.isSemistable_iff_quotients Y).1 hs).2 (cokernel.π f ≫ p) hW

instance : (Z.slice φ).IsClosedUnderKernels where
  kernels_le := by
    rintro _ ⟨f, k, hk, hX, hY⟩
    exact (Z.slice φ).prop_of_iso
      (IsLimit.conePointUniqueUpToIso (kernelIsKernel f) hk) (slice_kernel f hX hY)

instance : (Z.slice φ).IsClosedUnderCokernels where
  cokernels_le := by
    rintro _ ⟨f, k, hk, hX, hY⟩
    exact (Z.slice φ).prop_of_iso
      (IsColimit.coconePointUniqueUpToIso (cokernelIsCokernel f) hk) (slice_cokernel f hX hY)

-- The closure instances above let Mathlib's `ObjectProperty` instance make the full subcategory
-- of semistable objects of phase `φ` and zero objects abelian.
example : Abelian (Z.slice φ).FullSubcategory := inferInstance

end StabilityFunction

end CategoryTheory
