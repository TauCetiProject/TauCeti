/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Torus.Basic
import TauCeti.Analysis.Fourier.Torus.Uniqueness
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Peetre

/-!
# The periodic Bessel-potential space as a Banach space

On the torus `𝕋ᵈ = UnitAddTorus d`, `TauCeti.UnitAddTorus.MemSobolev s p c` says that the formal
Fourier series `c : ℤᵈ → ℂ` lies in `H^{s,p}(𝕋ᵈ)`: the Bessel potential `J^s c`, with the
coefficients `(1 + ‖n‖²)^{s/2} c(n)`, is the Fourier series of a function in `Lᵖ(𝕋ᵈ)`. This file
bundles these series into the **periodic Bessel-potential space**
`TauCeti.UnitAddTorus.BesselPotentialSpace d s p`, normed by `‖c‖ = ‖J^s c‖_p`.

A function in `Lᵖ(𝕋ᵈ)`, `1 ≤ p ≤ ∞`, is determined by its Fourier coefficients, and the Bessel
weights `(1 + ‖n‖²)^{s/2}` do not vanish, so `J^s` is an isometric isomorphism of `H^{s,p}(𝕋ᵈ)`
onto `Lᵖ(𝕋ᵈ)` (`TauCeti.UnitAddTorus.BesselPotentialSpace.toLpₗᵢ`). In particular `H^{s,p}(𝕋ᵈ)`
is a Banach space.

## Implementation notes

As in Mathlib's `BesselPotentialSpace` on a vector space, both the series `c` and the function
`J^s c` are fields of the structure. Either one determines the other
(`TauCeti.UnitAddTorus.BesselPotentialSpace.ext`,
`TauCeti.UnitAddTorus.BesselPotentialSpace.toLp_injective`), and storing both avoids choosing the
function.

As in `TauCeti.UnitAddTorus.MemSobolev`, `Lᵖ(𝕋ᵈ)` is taken for the product of the Haar probability
measures on the circle factors.

## Main declarations

* `TauCeti.UnitAddTorus.BesselPotentialSpace`: the periodic Bessel-potential space `H^{s,p}(𝕋ᵈ)`,
  with the coefficients `coeff` and the function `toLp = J^s c`.
* `TauCeti.UnitAddTorus.MemSobolev.toBesselPotentialSpace`: the element of `H^{s,p}(𝕋ᵈ)` given by
  the predicate `TauCeti.UnitAddTorus.MemSobolev`.
* `TauCeti.UnitAddTorus.BesselPotentialSpace.toLpₗᵢ`: the isometry `J^s : H^{s,p}(𝕋ᵈ) ≃ Lᵖ(𝕋ᵈ)`,
  and completeness.
* `TauCeti.UnitAddTorus.BesselPotentialSpace.coeffCLM`: each Fourier coefficient is a continuous
  linear functional on `H^{s,p}(𝕋ᵈ)`.
* `TauCeti.UnitAddTorus.BesselPotentialSpace.hasSum_sq_mul_norm_sq_coeff`: Parseval's identity for
  the norm of `H^{s,2}(𝕋ᵈ)`.

The continuous inclusions `B^s_{p,1}(𝕋ᵈ) ⊆ H^{s,p}(𝕋ᵈ) ⊆ B^s_{p,∞}(𝕋ᵈ)` and
`H^{s,p}(𝕋ᵈ) ⊆ H^{s',p}(𝕋ᵈ)` for `s' ≤ s` are in `TauCeti.Analysis.Sobolev.Torus.Besov`.

## References

* H.-J. Schmeisser and H. Triebel, *Topics in Fourier Analysis and Function Spaces*, Wiley, 1987,
  Chapter 3 (the periodic Besov and Bessel-potential spaces).
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace TauCeti.UnitAddTorus

open _root_.UnitAddTorus

variable {d : Type*} [Fintype d]

-- `H^{s,p}(𝕋ᵈ)` is built on `Lᵖ` for the product of the Haar probability measures on the circle
-- factors, given by this instance.
attribute [local instance 2000] instMeasureSpaceUnitAddCircle

variable (d) in
/-- The **periodic Bessel-potential space** `H^{s,p}(𝕋ᵈ)`: the formal Fourier series
`c : ℤᵈ → ℂ` for which `J^s c`, with the coefficients `(1 + ‖n‖²)^{s/2} c(n)`, is the Fourier
series of a function in `Lᵖ(𝕋ᵈ)`. It is a Banach space with `‖c‖ = ‖J^s c‖_p`. -/
structure BesselPotentialSpace (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] where
  /-- The Fourier coefficients of an element of the periodic Bessel-potential space. -/
  coeff : (d → ℤ) → ℂ
  /-- The Bessel potential of order `s` of the element, a function in `Lᵖ(𝕋ᵈ)`. -/
  toLp : Lp ℂ p (volume : Measure (UnitAddTorus d))
  /-- The function `toLp` has the Fourier coefficients of the Bessel potential of order `s`. -/
  mFourierCoeff_toLp (n : d → ℤ) :
    mFourierCoeff toLp n = (((1 + ‖latticePoint n‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) * coeff n

variable {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The element of `H^{s,p}(𝕋ᵈ)` given by a formal Fourier series satisfying
`TauCeti.UnitAddTorus.MemSobolev`. -/
def MemSobolev.toBesselPotentialSpace {c : (d → ℤ) → ℂ} (hc : MemSobolev s p c) :
    BesselPotentialSpace d s p :=
  ⟨c, (memSobolev_def.1 hc).choose, (memSobolev_def.1 hc).choose_spec⟩

@[simp]
theorem MemSobolev.coeff_toBesselPotentialSpace {c : (d → ℤ) → ℂ} (hc : MemSobolev s p c) :
    hc.toBesselPotentialSpace.coeff = c := (rfl)

namespace BesselPotentialSpace

attribute [simp] mFourierCoeff_toLp

/-- The coefficients of an element of `H^{s,p}(𝕋ᵈ)` satisfy the predicate
`TauCeti.UnitAddTorus.MemSobolev`. -/
theorem memSobolev_coeff (u : BesselPotentialSpace d s p) : MemSobolev s p u.coeff :=
  memSobolev_def.2 ⟨u.toLp, u.mFourierCoeff_toLp⟩

/-- An element of `H^{s,p}(𝕋ᵈ)` is determined by its Fourier coefficients. -/
@[ext]
theorem ext {u v : BesselPotentialSpace d s p} (h : u.coeff = v.coeff) : u = v := by
  have hLp : u.toLp = v.toLp := eq_of_mFourierCoeff_eq <| funext fun n ↦ by simp [h]
  cases u
  cases v
  congr

theorem coeff_injective : Function.Injective (coeff : BesselPotentialSpace d s p → _) :=
  fun _ _ ↦ ext

/-- Multiplying a coefficient by the Bessel weights of orders `s` and `-s` leaves it unchanged. -/
private theorem rpow_neg_mul_rpow_mul (s : ℝ) (n : d → ℤ) (z : ℂ) :
    (((1 + ‖latticePoint n‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ) *
      ((((1 + ‖latticePoint n‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) * z) = z := by
  rw [← mul_assoc, ← Complex.ofReal_mul, one_add_norm_sq_rpow_neg_mul_rpow, Complex.ofReal_one,
    one_mul]

/-- The Fourier coefficients of an element of `H^{s,p}(𝕋ᵈ)` recovered from its Bessel potential. -/
theorem coeff_eq (u : BesselPotentialSpace d s p) (n : d → ℤ) :
    u.coeff n = (((1 + ‖latticePoint n‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ) * mFourierCoeff u.toLp n := by
  rw [mFourierCoeff_toLp, rpow_neg_mul_rpow_mul]

/-- An element of `H^{s,p}(𝕋ᵈ)` is determined by its Bessel potential in `Lᵖ(𝕋ᵈ)`. -/
theorem toLp_injective : Function.Injective (toLp : BesselPotentialSpace d s p → _) :=
  fun u v h ↦ ext <| funext fun n ↦ by rw [coeff_eq, coeff_eq, h]

variable (s) in
/-- The element `J^{-s} f` of `H^{s,p}(𝕋ᵈ)` given by a function `f ∈ Lᵖ(𝕋ᵈ)`. -/
def ofLp (f : Lp ℂ p (volume : Measure (UnitAddTorus d))) : BesselPotentialSpace d s p where
  coeff n := (((1 + ‖latticePoint n‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ) * mFourierCoeff f n
  toLp := f
  mFourierCoeff_toLp n := by rw [mul_left_comm, rpow_neg_mul_rpow_mul]

@[simp]
theorem toLp_ofLp (f : Lp ℂ p (volume : Measure (UnitAddTorus d))) : (ofLp s f).toLp = f := (rfl)

@[simp]
theorem coeff_ofLp (f : Lp ℂ p (volume : Measure (UnitAddTorus d))) (n : d → ℤ) :
    (ofLp s f).coeff n =
      (((1 + ‖latticePoint n‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ) * mFourierCoeff f n := (rfl)

@[simp]
theorem ofLp_toLp (u : BesselPotentialSpace d s p) : ofLp s u.toLp = u :=
  toLp_injective (toLp_ofLp _)

/-! ### The linear structure -/

instance : Zero (BesselPotentialSpace d s p) where
  zero := ⟨0, 0, fun n ↦ by
    rw [← mFourierCoeffCLM_apply, map_zero]
    simp⟩

instance : Add (BesselPotentialSpace d s p) where
  add u v := ⟨u.coeff + v.coeff, u.toLp + v.toLp, fun n ↦ by
    rw [← mFourierCoeffCLM_apply, map_add]
    simp [mul_add]⟩

instance : Neg (BesselPotentialSpace d s p) where
  neg u := ⟨-u.coeff, -u.toLp, fun n ↦ by
    rw [← mFourierCoeffCLM_apply, map_neg]
    simp⟩

instance : Sub (BesselPotentialSpace d s p) where
  sub u v := ⟨u.coeff - v.coeff, u.toLp - v.toLp, fun n ↦ by
    rw [← mFourierCoeffCLM_apply, map_sub]
    simp [mul_sub]⟩

instance : SMul ℂ (BesselPotentialSpace d s p) where
  smul a u := ⟨a • u.coeff, a • u.toLp, fun n ↦ by
    rw [← mFourierCoeffCLM_apply, map_smul]
    simp [mul_left_comm]⟩

instance : SMul ℕ (BesselPotentialSpace d s p) where
  smul n u := (n : ℂ) • u

instance : SMul ℤ (BesselPotentialSpace d s p) where
  smul n u := (n : ℂ) • u

@[simp]
theorem coeff_zero : (0 : BesselPotentialSpace d s p).coeff = 0 := (rfl)

@[simp]
theorem coeff_add (u v : BesselPotentialSpace d s p) : (u + v).coeff = u.coeff + v.coeff := (rfl)

@[simp]
theorem coeff_neg (u : BesselPotentialSpace d s p) : (-u).coeff = -u.coeff := (rfl)

@[simp]
theorem coeff_sub (u v : BesselPotentialSpace d s p) : (u - v).coeff = u.coeff - v.coeff := (rfl)

@[simp]
theorem coeff_smul (a : ℂ) (u : BesselPotentialSpace d s p) : (a • u).coeff = a • u.coeff := (rfl)

@[simp]
theorem coeff_nsmul (n : ℕ) (u : BesselPotentialSpace d s p) : (n • u).coeff = n • u.coeff :=
  Nat.cast_smul_eq_nsmul ℂ n u.coeff

@[simp]
theorem coeff_zsmul (n : ℤ) (u : BesselPotentialSpace d s p) : (n • u).coeff = n • u.coeff :=
  Int.cast_smul_eq_zsmul ℂ n u.coeff

@[simp]
theorem toLp_zero : (0 : BesselPotentialSpace d s p).toLp = 0 := (rfl)

@[simp]
theorem toLp_add (u v : BesselPotentialSpace d s p) : (u + v).toLp = u.toLp + v.toLp := (rfl)

@[simp]
theorem toLp_neg (u : BesselPotentialSpace d s p) : (-u).toLp = -u.toLp := (rfl)

@[simp]
theorem toLp_sub (u v : BesselPotentialSpace d s p) : (u - v).toLp = u.toLp - v.toLp := (rfl)

@[simp]
theorem toLp_smul (a : ℂ) (u : BesselPotentialSpace d s p) : (a • u).toLp = a • u.toLp := (rfl)

instance : AddCommGroup (BesselPotentialSpace d s p) :=
  fast_instance% coeff_injective.addCommGroup _ coeff_zero coeff_add coeff_neg coeff_sub
    (fun u n ↦ coeff_nsmul n u) fun u n ↦ coeff_zsmul n u

instance : Module ℂ (BesselPotentialSpace d s p) :=
  fast_instance% coeff_injective.module ℂ
    (⟨⟨coeff, coeff_zero⟩, coeff_add⟩ : BesselPotentialSpace d s p →+ ((d → ℤ) → ℂ)) coeff_smul

variable (d s p) in
/-- The Fourier coefficients of an element of `H^{s,p}(𝕋ᵈ)`, as a linear map. -/
def coeffₗ : BesselPotentialSpace d s p →ₗ[ℂ] (d → ℤ) → ℂ where
  toFun := coeff
  map_add' := coeff_add
  map_smul' := coeff_smul

@[simp]
theorem coeffₗ_apply (u : BesselPotentialSpace d s p) : coeffₗ d s p u = u.coeff := (rfl)

/-- The Fourier coefficients of a finite sum are the sums of the Fourier coefficients. -/
@[simp]
theorem coeff_sum {ι : Type*} (t : Finset ι) (u : ι → BesselPotentialSpace d s p) :
    (∑ i ∈ t, u i).coeff = ∑ i ∈ t, (u i).coeff :=
  map_sum (coeffₗ d s p) u t

variable (d s p) in
/-- The Bessel potential `J^s : H^{s,p}(𝕋ᵈ) → Lᵖ(𝕋ᵈ)`, as a linear map. The isometric isomorphism is
`TauCeti.UnitAddTorus.BesselPotentialSpace.toLpₗᵢ`. -/
def toLpₗ : BesselPotentialSpace d s p →ₗ[ℂ] Lp ℂ p (volume : Measure (UnitAddTorus d)) where
  toFun := toLp
  map_add' := toLp_add
  map_smul' := toLp_smul

@[simp]
theorem toLpₗ_apply (u : BesselPotentialSpace d s p) : toLpₗ d s p u = u.toLp := (rfl)

/-! ### The norm -/

instance : NormedAddCommGroup (BesselPotentialSpace d s p) :=
  fast_instance% NormedAddCommGroup.induced _ _ (toLpₗ d s p) (by exact toLp_injective)

/-- The norm of `u ∈ H^{s,p}(𝕋ᵈ)` is the `Lᵖ(𝕋ᵈ)` norm of its Bessel potential `J^s u`. -/
@[simp]
theorem norm_toLp (u : BesselPotentialSpace d s p) : ‖u.toLp‖ = ‖u‖ := (rfl)

instance : NormedSpace ℂ (BesselPotentialSpace d s p) where
  norm_smul_le a u := by simp [← norm_toLp, norm_smul]

variable (d s p) in
/-- **The Bessel potential `J^s : H^{s,p}(𝕋ᵈ) → Lᵖ(𝕋ᵈ)`**, as an isometric isomorphism with
inverse `TauCeti.UnitAddTorus.BesselPotentialSpace.ofLp`. -/
def toLpₗᵢ : BesselPotentialSpace d s p ≃ₗᵢ[ℂ] Lp ℂ p (volume : Measure (UnitAddTorus d)) where
  toLinearMap := toLpₗ d s p
  invFun := ofLp s
  left_inv := ofLp_toLp
  right_inv := toLp_ofLp (s := s)
  norm_map' := norm_toLp

@[simp]
theorem toLpₗᵢ_apply (u : BesselPotentialSpace d s p) : toLpₗᵢ d s p u = u.toLp := (rfl)

@[simp]
theorem toLpₗᵢ_symm_apply (f : Lp ℂ p (volume : Measure (UnitAddTorus d))) :
    (toLpₗᵢ d s p).symm f = ofLp s f := (rfl)

/-- **Completeness.** The periodic Bessel-potential space `H^{s,p}(𝕋ᵈ)` is a Banach space. -/
instance : CompleteSpace (BesselPotentialSpace d s p) :=
  (toLpₗᵢ d s p).toIsometryEquiv.completeSpace

/-- The `n`-th Fourier coefficient of `u ∈ H^{s,p}(𝕋ᵈ)` is at most `(1 + ‖n‖²)^{-s/2} ‖u‖`. -/
theorem norm_coeff_le (u : BesselPotentialSpace d s p) (n : d → ℤ) :
    ‖u.coeff n‖ ≤ (1 + ‖latticePoint n‖ ^ 2) ^ (-s / 2) * ‖u‖ := by
  rw [coeff_eq, norm_mul, Complex.norm_of_nonneg (by positivity), ← norm_toLp]
  gcongr
  exact norm_mFourierCoeff_le_norm _ n

variable (s p) in
/-- The `n`-th Fourier coefficient on `H^{s,p}(𝕋ᵈ)`, as a continuous linear functional. -/
def coeffCLM (n : d → ℤ) : BesselPotentialSpace d s p →L[ℂ] ℂ :=
  LinearMap.mkContinuous ((LinearMap.proj n).comp (coeffₗ d s p))
    ((1 + ‖latticePoint n‖ ^ 2) ^ (-s / 2)) fun u ↦ norm_coeff_le u n

@[simp]
theorem coeffCLM_apply (n : d → ℤ) (u : BesselPotentialSpace d s p) :
    coeffCLM s p n u = u.coeff n := (rfl)

/-- **Parseval's identity for the norm of `H^{s,2}(𝕋ᵈ)`**:
`‖u‖² = ∑ₙ ((1 + ‖n‖²)^{s/2})² ‖u(n)‖²`. -/
theorem hasSum_sq_mul_norm_sq_coeff (u : BesselPotentialSpace d s 2) :
    HasSum (fun n ↦ ((1 + ‖latticePoint n‖ ^ 2) ^ (s / 2)) ^ 2 * ‖u.coeff n‖ ^ 2) (‖u‖ ^ 2) := by
  rw [← norm_toLp]
  exact hasSum_sq_mul_norm_sq_of_mFourierCoeff_eq u.mFourierCoeff_toLp

end BesselPotentialSpace

end TauCeti.UnitAddTorus
