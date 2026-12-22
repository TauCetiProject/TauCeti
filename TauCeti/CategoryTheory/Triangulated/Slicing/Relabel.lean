/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Circle.RotationNumber.TranslationNumber
public import TauCeti.CategoryTheory.Triangulated.Slicing.Phases

/-!
# Relabelling the phases of a slicing

An invertible lift `f` of a degree one circle map (a unit of Mathlib's `CircleDeg1Lift`) is an
increasing bijection of `ℝ` with `f (φ + 1) = f φ + 1`. It acts on the slicings of a pretriangulated
category by relabelling phases: the slice of `f • s` of phase `f φ` is the slice of `s` of phase
`φ`, so `(f • s).P φ = s.P (f⁻¹ φ)`. The inverse makes this a left action. Every Harder–Narasimhan
filtration for `s` is one for `f • s` once its phases are moved along `f`.

## Main definitions

* The instance `MulAction CircleDeg1Liftˣ (Slicing C)`: the action by relabelling phases.

## Main results

* `TauCeti.Slicing.P_smul`, `TauCeti.Slicing.P_smul_apply_apply`: `(f • s).P φ = s.P (f⁻¹ φ)` and
  `(f • s).P (f φ) = s.P φ`.
* `TauCeti.Slicing.phiPlus_smul`, `TauCeti.Slicing.phiMinus_smul`: for nonzero `E`, the extreme
  phases of `E` for `f • s` are the images under `f` of those for `s`.

## References

* Tom Bridgeland, *Stability conditions on triangulated categories*, Ann. of Math. 166 (2007),
  Lemma 8.2.
* Arend Bayer, *A short proof of the deformation property of Bridgeland stability conditions*,
  Math. Ann. 375 (2019), Proposition 2.3.
* `derived-alg-geo-lean`, https://github.com/chris-dare-dev/derived-alg-geo-lean, at commit
  `0f72cbc2`, file `GLTilde/Action/Slicing.lean` of the folder
  `DerivedAlgGeo/CategoryTheory/Triangulated/StabilityCondition/Symmetry/` (MIT licence), whose
  `relabel` is the counterpart of the action here, and file `GLTilde/Action/Continuous.lean` of the
  same folder, whose `relabel_phiPlus` and `relabel_phiMinus` are the counterparts of
  `phiPlus_smul` and `phiMinus_smul`.
-/

public section

namespace TauCeti

open CategoryTheory Limits Pretriangulated

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

namespace Slicing

/-- An invertible lift `f` acts on slicings by relabelling phases: `(f • s).P φ = s.P (f⁻¹ φ)`. -/
instance : SMul CircleDeg1Liftˣ (Slicing C) where
  smul f s :=
    { P φ := s.P ((f⁻¹ : CircleDeg1Liftˣ) φ)
      isClosedUnderIsomorphisms _ := s.isClosedUnderIsomorphisms _
      containsZero _ := s.containsZero _
      shift_iff φ X := by rw [CircleDeg1Lift.map_add_one, s.shift_iff]
      hom_eq_zero _ _ h _ _ hA hB g :=
        s.hom_eq_zero ((CircleDeg1Lift.toOrderIso f⁻¹).strictMono h) hA hB g
      nonempty_hnFiltration E := (s.nonempty_hnFiltration E).map fun F ↦
        F.mapPhase f ((CircleDeg1Lift.toOrderIso f).strictMono.strictMonoOn _) fun i ↦ by
          rw [CircleDeg1Lift.units_inv_apply_apply]
          exact F.mem_factor i }

variable (f : CircleDeg1Liftˣ) (s : Slicing C) {E : C}

/-- The slice of `f • s` of phase `φ` is the slice of `s` of phase `f⁻¹ φ`. -/
@[simp]
lemma P_smul (φ : ℝ) : (f • s).P φ = s.P ((f⁻¹ : CircleDeg1Liftˣ) φ) :=
  -- the field `P` of the instance above
  (rfl)

/-- The slice of `f • s` of phase `f φ` is the slice of `s` of phase `φ`. -/
lemma P_smul_apply_apply (φ : ℝ) : (f • s).P (f φ) = s.P φ := by
  rw [P_smul, CircleDeg1Lift.units_inv_apply_apply]

/-- Relabelling phases is a left action of the invertible lifts on slicings. -/
instance : MulAction CircleDeg1Liftˣ (Slicing C) where
  one_smul s := Slicing.ext (funext fun φ ↦ by
    rw [P_smul, inv_one, Units.val_one, CircleDeg1Lift.coe_one, id])
  mul_smul f g s := Slicing.ext (funext fun φ ↦ by
    rw [P_smul, P_smul, P_smul, mul_inv_rev, Units.val_mul, CircleDeg1Lift.mul_apply])

/-- For nonzero `E`, `φ⁺(E)` for `f • s` is the image under `f` of `φ⁺(E)` for `s`. -/
theorem phiPlus_smul (hE : ¬ IsZero E) : (f • s).phiPlus E = f (s.phiPlus E) := by
  obtain ⟨A, g, hA, hg⟩ := (s.isGreatest_phiPlus hE).1
  refine ((f • s).isGreatest_phiPlus hE).unique
    ⟨⟨A, g, by rwa [P_smul_apply_apply], hg⟩, fun φ ⟨B, k, hB, hk⟩ ↦ ?_⟩
  rw [P_smul] at hB
  simpa only [CircleDeg1Lift.units_apply_inv_apply] using
    (f : CircleDeg1Lift).monotone (s.le_phiPlus_of_hom_ne_zero hB hk)

/-- For nonzero `E`, `φ⁻(E)` for `f • s` is the image under `f` of `φ⁻(E)` for `s`. -/
theorem phiMinus_smul (hE : ¬ IsZero E) : (f • s).phiMinus E = f (s.phiMinus E) := by
  obtain ⟨B, g, hB, hg⟩ := (s.isLeast_phiMinus hE).1
  refine ((f • s).isLeast_phiMinus hE).unique
    ⟨⟨B, g, by rwa [P_smul_apply_apply], hg⟩, fun φ ⟨A, k, hA, hk⟩ ↦ ?_⟩
  rw [P_smul] at hA
  simpa only [CircleDeg1Lift.units_apply_inv_apply] using
    (f : CircleDeg1Lift).monotone (s.phiMinus_le_of_hom_ne_zero hA hk)

end Slicing

end TauCeti
