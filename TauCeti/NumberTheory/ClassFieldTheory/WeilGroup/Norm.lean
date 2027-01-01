/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Subring.Units
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Abelianization
public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.ArtinMap
public import TauCeti.NumberTheory.GaloisRepresentation.Unramified.WeilCharacter
public import TauCeti.NumberTheory.LocalField.NormalizedValuation

/-!
# The positive norm of a nonarchimedean Weil group

For a nonarchimedean local field `K` with residue field of cardinality `q`, the Weil norm
is `w ↦ q ^ deg(w)`, with the arithmetic normalization of `weilDegree`. It is a continuous
homomorphism into the positive real units and its kernel is inertia. On the abelianized
Weil group it is given by the same formula in terms of the abelianized degree. The logarithm of the
norm is the unramified character with value `log q` at Frobenius lifts, also with values in an
`ℝ`-algebra.

Arithmetic Frobenius has degree one and norm `q`. Since the local Artin map `weilArtinMap K`
is arithmetic, the norm of the Artin symbol of `x ∈ Kˣ` is `|x|_K⁻¹`, the inverse of the
normalized absolute value: a uniformizer, of absolute value `q⁻¹`, goes to an element of norm `q`.
The norm `w ↦ |Art⁻¹(w)|_K` is therefore the inverse of the Weil norm, not the Weil norm itself.
See Gross and Reeder, *Arithmetic invariants of discrete Langlands parameters*, §2, and
Haines, *The stable Bernstein center and test functions for Shimura varieties*, §4.
-/

public section

noncomputable section

open _root_.ValuativeRel

open scoped NNRat

namespace TauCeti.ClassFieldTheory

section Norm

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- The positive Weil norm `w ↦ q ^ deg(w)` for arithmetic degree. -/
def weilAbsNorm : WeilGroup K →ₜ* Units.posSubgroup ℝ :=
  GaloisRep.weilUnramifiedCharacter K
    ⟨Units.mk0 (Nat.card 𝓀[K] : ℝ) (natCard_residueField_pos (K := K)).ne',
      (Units.mem_posSubgroup _).2 (natCard_residueField_pos (K := K))⟩

/-- The norm is the residue-field cardinality raised to the arithmetic degree. -/
@[simp]
theorem coe_weilAbsNorm (w : WeilGroup K) :
    ((weilAbsNorm K w : ℝˣ) : ℝ) = (Nat.card 𝓀[K] : ℝ) ^ (weilDegree K w).toAdd := by
  simp [weilAbsNorm, Units.val_zpow_eq_zpow_val]

/-- **The logarithm of the Weil norm** with values in the additive group of an `ℝ`-algebra `E` is
the unramified character with value `log q` at Frobenius lifts. -/
theorem weilUnramifiedCharacter_log_natCard_apply (E : Type*) [Ring E] [Algebra ℝ E]
    [TopologicalSpace E] (w : WeilGroup K) :
    GaloisRep.weilUnramifiedCharacter K
        (Multiplicative.ofAdd (algebraMap ℝ E (Real.log (Nat.card 𝓀[K])))) w =
      Multiplicative.ofAdd (algebraMap ℝ E (Real.log (weilAbsNorm K w : ℝˣ))) := by
  rw [GaloisRep.weilUnramifiedCharacter_apply, coe_weilAbsNorm, Real.log_zpow, ← zsmul_eq_mul,
    map_zsmul, ofAdd_zsmul]

/-- The norm separates the integer degrees of Weil elements. -/
theorem weilAbsNorm_eq_iff (w v : WeilGroup K) :
    weilAbsNorm K w = weilAbsNorm K v ↔ weilDegree K w = weilDegree K v := by
  rw [← Subtype.coe_inj, ← Units.val_inj, coe_weilAbsNorm, coe_weilAbsNorm]
  exact (zpow_right_strictMono₀ (one_lt_natCard_residueField (K := K))).injective.eq_iff.trans
    Multiplicative.toAdd.injective.eq_iff

/-- The kernel of the Weil norm is precisely inertia. -/
theorem ker_weilAbsNorm :
    (weilAbsNorm K).ker = (inertiaSubgroup K).comap (weilToAbsolute K) := by
  rw [← ker_weilDegree]
  ext w
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker]
  rw [ContinuousMonoidHom.coe_toMonoidHom, MonoidHom.coe_ofClass,
    ← map_one (weilAbsNorm K), weilAbsNorm_eq_iff, map_one]

/-- The positive Weil norm is trivial on the image of inertia. -/
@[simp]
theorem weilAbsNorm_inertiaToWeil (σ : inertiaSubgroup K) :
    weilAbsNorm K (inertiaToWeil K σ) = 1 :=
  MonoidHom.mem_ker.1 ((ker_weilAbsNorm K).ge (by simp))

/-- An arithmetic Frobenius lift has norm `q`. -/
theorem coe_weilAbsNorm_of_isArithFrobeniusLift {w : WeilGroup K}
    (hw : IsArithFrobeniusLift K (weilToAbsolute K w)) :
    ((weilAbsNorm K w : ℝˣ) : ℝ) = Nat.card 𝓀[K] := by
  rw [coe_weilAbsNorm, weilDegree_eq_ofAdd_one_iff.2 hw]
  simp

/-- The inverse of an arithmetic Frobenius lift has norm `q⁻¹`. -/
theorem coe_weilAbsNorm_inv_of_isArithFrobeniusLift {w : WeilGroup K}
    (hw : IsArithFrobeniusLift K (weilToAbsolute K w)) :
    ((weilAbsNorm K w⁻¹ : ℝˣ) : ℝ) = (Nat.card 𝓀[K] : ℝ)⁻¹ := by
  rw [map_inv, Subgroup.coe_inv, Units.val_inv_eq_inv_val,
    coe_weilAbsNorm_of_isArithFrobeniusLift K hw]

/-- The possible values of the Weil norm are exactly the integer powers of `q`. -/
theorem range_coe_weilAbsNorm :
    Set.range (fun w : WeilGroup K ↦ ((weilAbsNorm K w : ℝˣ) : ℝ)) =
      Set.range (fun n : ℤ ↦ (Nat.card 𝓀[K] : ℝ) ^ n) := by
  simp only [coe_weilAbsNorm]
  exact (Multiplicative.toAdd.surjective.comp (surjective_weilDegree K)).range_comp
    (fun n : ℤ ↦ (Nat.card 𝓀[K] : ℝ) ^ n)

/-- The Weil norm descends to the topological abelianization. -/
def weilAbsNormAbelianization :
    TopologicalAbelianization (WeilGroup K) →ₜ* Units.posSubgroup ℝ :=
  TopologicalAbelianization.lift (weilAbsNorm K)

/-- The descended norm agrees with the Weil norm on representatives. -/
@[simp]
theorem weilAbsNormAbelianization_mk (w : WeilGroup K) :
    weilAbsNormAbelianization K (w : TopologicalAbelianization (WeilGroup K)) =
      weilAbsNorm K w :=
  TopologicalAbelianization.lift_mk _ _

/-- The descended norm is determined by the abelianized degree. -/
@[simp]
theorem coe_weilAbsNormAbelianization (w : TopologicalAbelianization (WeilGroup K)) :
    ((weilAbsNormAbelianization K w : ℝˣ) : ℝ) =
      (Nat.card 𝓀[K] : ℝ) ^ (weilDegreeAbelianization K w).toAdd := by
  induction w using QuotientGroup.induction_on with
  | H w => simp

end Norm

section ArtinMap

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- **The Weil norm of an Artin symbol is the inverse absolute value**: `‖Art(x)‖ = |x|_K⁻¹` for
every `x ∈ Kˣ`, in every characteristic. As `localWeilArtinEquiv K x` is `weilArtinMap K x`
(`localWeilArtinEquiv_apply`), the same formula holds for it. -/
theorem coe_weilAbsNormAbelianization_weilArtinMap (x : Kˣ) :
    ((weilAbsNormAbelianization K (weilArtinMap K x) : ℝˣ) : ℝ) =
      ((normalizedAbsoluteValue K (x : K) : ℚ≥0) : ℝ)⁻¹ := by
  rw [coe_weilAbsNormAbelianization, weilDegreeAbelianization_weilArtinMap,
    coe_normalizedAbsoluteValue_eq_zpow, zpow_neg, inv_inv]

end ArtinMap

end TauCeti.ClassFieldTheory
