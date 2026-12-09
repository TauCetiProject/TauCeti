/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.AppellHumbert.Translation
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.ReducedSigma
import TauCeti.Analysis.Complex.AppellHumbert.Deriv
import TauCeti.Analysis.SpecialFunctions.Elliptic.Torsion

/-!
# The theta function of a lattice at a point of order two

Let `Λ` be the lattice of a period pair `L`, of covolume `A`, with reduced sigma function `σ`
(`PeriodPair.reducedSigma`), Hermitian form `H (z, u) = z ū / A`, sign `ε` (`ZLattice.sigmaSign`,
`1` exactly on `2Λ`) and Weierstrass function `℘`. This file defines the objects attached to
`(Λ, t, a₁)` in the theory of the theta functions of elliptic curves with complex multiplication.
They are defined for an arbitrary point `t ∈ ℂ` and parameter `a₁ ∈ ℂ`, with the hypotheses
`t ∉ Λ` and `2 t ∈ Λ` assumed result by result; they are intended for later specialisation to
normalised pointed lattices (`PeriodPair.IsNormalizedPointed`), where `t` is a point of order two
(`t ∉ Λ`, `2 t ∈ Λ`).

* The **multiplier** `χ (l) = ε (l) exp (2πi Im (conj(l) t) / A)` on `Λ`
  (`PeriodPair.pointedMultiplier`), an Appell–Humbert multiplier for `H`
  (`PeriodPair.isAppellHumbertMultiplier_pointedMultiplier`), with its Appell–Humbert datum
  `(H, χ)` (`PeriodPair.pointedData`). The **sections of degree `m`** are the theta functions of
  degree `m` for `χ`, that is, `(m • L.pointedData t).thetaSpace`.
* The **theta function** `θ (z) = exp (-(π / A) conj(t) z) σ (z + t) / σ (t)`
  (`PeriodPair.pointedTheta`), the twisted translate `T_t σ` of `σ` by `t` scaled by the inverse of
  its value at `0` (`PeriodPair.pointedTheta_eq_smul_twistedTranslate`). For `t ∉ Λ` this
  normalises it to `θ (0) = 1`; for `t ∈ Λ`, where `σ (t) = 0`, it is the zero function.
* The **coordinates** `x (z) = ℘ (z + t) - ℘ (t)` and `y (z) = (℘' (z + t) - a₁ x (z)) / 2`
  (`PeriodPair.pointedX`, `PeriodPair.pointedY`), the entire function
  `G = σ (σ' θ - σ (θ' + (a₁ / 2) θ))` (`PeriodPair.pointedG`), and the **monomials**
  `θ ^ a σ ^ (2 b) G ^ c` of degree `a + 2 b + 3 c` (`PeriodPair.pointedMonomial`).

For a normalised pointed lattice, `x` and `y` are coordinates on the model `y² + a₁ x y = x³ + x`
with origin at the image of `t`, and `G = y θ³`; these identities are not proved in this file.

## Main results

* `PeriodPair.pointedData_eq_add`: `(H, χ)` is `(H, ε)` twisted by the character
  `exp (2πi E (t, ·))`, so translation by `t` carries the theta functions for `ε`, among them `σ`
  (`PeriodPair.reducedSigma_mem_thetaSpace_sigmaSignData`), to those for `χ`.
* `PeriodPair.pointedTheta_mem_thetaSpace`: `θ` is a section of degree one.
* `PeriodPair.twistedTranslate_pointedTheta`: `T_l θ = χ (l) θ` for `l ∈ Λ`.
* `PeriodPair.pointedTheta_zero`: `θ (0) = 1` for `t ∉ Λ`.
* `PeriodPair.pointedTheta_neg`: `θ` is even when `2 t ∈ Λ`.
* `PeriodPair.pointedTheta_eq_zero_iff`, `PeriodPair.analyticOrderAt_pointedTheta`: for `t ∉ Λ`,
  the zeros of `θ` are the `z` with `z + t ∈ Λ` (the points of `t + Λ` when `2 t ∈ Λ`), and they
  are simple.
* `PeriodPair.pointedG_mem_thetaSpace`, `PeriodPair.pointedMonomial_mem_thetaSpace`: when
  `2 t ∈ Λ`, `G` is a section of degree three and `θ ^ a σ ^ (2 b) G ^ c` one of degree
  `a + 2 b + 3 c`.

## References

* A. Weil, *Elliptic Functions according to Eisenstein and Kronecker*, Springer, 1976.
* J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, GTM 151, Springer,
  1994, Chapter I.
* The definitions follow `New.CMLattice.θ`, `New.CMLattice.translatedX`,
  `New.CMLattice.translatedY`, `New.CMLattice.translatedYThetaCube`, `New.CMLattice.multiplier`,
  `New.CMLattice.sections` and `New.CMLattice.monomialSection`, and the results on `θ` and the
  monomials the statements `New.CMLattice.theta_mem`, `New.CMLattice.theta_zero`,
  `New.CMLattice.theta_neg`, `New.CMLattice.theta_eq_zero_iff`,
  `New.CMLattice.twistedTranslate_theta_of_mem` and `New.CMLattice.monomialSection_mem`, of the
  files `src/Lib/CM/Sigma/Basic.lean` and `src/Lib/CM/Sigma/ThetaSections.lean` of grh-lean
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC).
-/

public section

noncomputable section

open Complex TauCeti
open scoped Real ComplexConjugate

namespace PeriodPair

variable (L : PeriodPair) (t a₁ : ℂ)

/-! ### The multiplier and the sections -/

/-- The **multiplier** `χ (l) = ε (l) exp (2πi Im (conj(l) t) / A)` on the lattice `Λ` of `L`,
for a point `t ∈ ℂ`, where `ε` is the sign of `Λ` and `A` its covolume. It is an Appell–Humbert
multiplier (`PeriodPair.isAppellHumbertMultiplier_pointedMultiplier`), the multiplier of the theta
function `θ` of `(Λ, t)` (`PeriodPair.twistedTranslate_pointedTheta`). -/
def pointedMultiplier (l : L.lattice) : Circle :=
  ZLattice.sigmaSign L.lattice l *
    Circle.exp (2 * π * ((conj (l : ℂ) * t).im / ZLattice.covolume L.lattice))

/-- The defining formula of the multiplier. -/
theorem pointedMultiplier_def (l : L.lattice) :
    L.pointedMultiplier t l = ZLattice.sigmaSign L.lattice l *
      Circle.exp (2 * π * ((conj (l : ℂ) * t).im / ZLattice.covolume L.lattice)) := (rfl)

/-- The multiplier is the sign `ε` times the character `exp (2πi E (t, ·))` of the Riemann form
`E (u, v) = Im (u conj(v)) / A` of the lattice. -/
theorem pointedMultiplier_eq_mul_riemannChar (l : L.lattice) :
    L.pointedMultiplier t l =
      ZLattice.sigmaSign L.lattice l * (ZLattice.sigmaSignData L.lattice).riemannChar t l := by
  rw [pointedMultiplier_def, AppellHumbertData.riemannChar_apply,
    ZLattice.riemannForm_sigmaSignData_apply, mul_comm (conj (l : ℂ))]

/-- **The multiplier is an Appell–Humbert multiplier**:
`χ (l + m) = (-1) ^ E (l, m) χ (l) χ (m)` for `l, m ∈ Λ`. -/
theorem isAppellHumbertMultiplier_pointedMultiplier :
    ZLattice.IsAppellHumbertMultiplier L.lattice (L.pointedMultiplier t) := by
  -- `ε` is an Appell–Humbert multiplier and `exp (2πi E (t, ·))` is a character.
  intro l m n hn
  simp only [pointedMultiplier_eq_mul_riemannChar, AddChar.map_add_eq_mul, Circle.coe_mul,
    ZLattice.isAppellHumbertMultiplier_sigmaSign L.lattice l m n hn]
  ring

/-- The Appell–Humbert datum `(H, χ)` of the lattice of `L` and the multiplier
`χ = PeriodPair.pointedMultiplier L t`. Its theta functions of degree `m`,
`(m • L.pointedData t).thetaSpace`, are the **sections of degree `m`** of `(Λ, t)`. -/
def pointedData : AppellHumbertData L.lattice :=
  ZLattice.appellHumbertData L.lattice (L.pointedMultiplier t)
    (L.isAppellHumbertMultiplier_pointedMultiplier t)

/-- The datum of the multiplier is the Appell–Humbert datum of the lattice for `χ`. -/
theorem pointedData_def : L.pointedData t = ZLattice.appellHumbertData L.lattice
    (L.pointedMultiplier t) (L.isAppellHumbertMultiplier_pointedMultiplier t) := (rfl)

/-- The semicharacter of the datum `(H, χ)` is the multiplier `χ`. -/
@[simp]
theorem semichar_pointedData : (L.pointedData t).semichar = L.pointedMultiplier t := by
  rw [pointedData_def, ZLattice.semichar_appellHumbertData]

/-- The form of the datum `(H, χ)` is `B (l, z) = (π / A) conj(l) z`. -/
@[simp]
theorem form_pointedData_apply (l z : ℂ) :
    (L.pointedData t).form l z = π / ZLattice.covolume L.lattice * (conj l * z) := by
  rw [pointedData_def, ZLattice.form_appellHumbertData_apply]

/-- **The datum `(H, χ)` is the datum `(H, ε)` twisted by `exp (2πi E (t, ·))`**, the datum to
which translation by `t` carries the theta functions for `ε`
(`TauCeti.AppellHumbertData.twistedTranslate_mem_thetaSpace`). -/
theorem pointedData_eq_add : L.pointedData t = ZLattice.sigmaSignData L.lattice +
    AppellHumbertData.ofAddChar ((ZLattice.sigmaSignData L.lattice).riemannChar t) := by
  ext l : 3
  · simp
  · simp [pointedMultiplier_eq_mul_riemannChar]

/-- The data `(H, χ)` and `(H, ε)` have the same form `B (l, z) = (π / A) conj(l) z`. -/
theorem form_pointedData : (L.pointedData t).form = (ZLattice.sigmaSignData L.lattice).form := by
  simp [pointedData_eq_add]

variable {L t} in
/-- **For `2 t ∈ Λ`, `2 (H, χ) = 2 (H, ε)`**, so the sections of even degree `2 b` are the theta
functions of degree `2 b` for `ε`. -/
theorem two_nsmul_pointedData (h2t : 2 * t ∈ L.lattice) :
    2 • L.pointedData t = 2 • ZLattice.sigmaSignData L.lattice := by
  -- The character `exp (2πi E (t, ·))` has order two on `Λ`, as `E (2 t, l)` is an integer.
  have hψ : (ZLattice.sigmaSignData L.lattice).riemannChar t ^ 2 = 1 := by
    rw [sq, ← AppellHumbertData.riemannChar_add, ← two_mul,
      AppellHumbertData.riemannChar_eq_one_iff]
    exact AppellHumbertData.le_dualSubmodule _ h2t
  ext l : 2
  · simp [form_pointedData]
  · simp only [AppellHumbertData.semichar_nsmul, semichar_pointedData, Pi.pow_apply,
      pointedMultiplier_eq_mul_riemannChar, mul_pow, ZLattice.semichar_sigmaSignData]
    rw [← _root_.pow_apply, hψ, _root_.one_apply, mul_one]

/-- **The sections of degree `m`**: the entire `f` with
`f (z + l) = χ (l) ^ m exp (m π (z conj(l) + |l|² / 2) / A) f (z)` for `l ∈ Λ`. -/
theorem mem_thetaSpace_nsmul_pointedData_iff (m : ℕ) {f : ℂ → ℂ} :
    f ∈ (m • L.pointedData t).thetaSpace ↔ Differentiable ℂ f ∧ ∀ (l : L.lattice) (z : ℂ),
      f (z + l) = L.pointedMultiplier t l ^ m *
        exp (m * π * (z * conj (l : ℂ) + ‖(l : ℂ)‖ ^ 2 / 2) / ZLattice.covolume L.lattice) * f z :=
  ZLattice.mem_thetaSpace_nsmul_appellHumbertData_iff _ m

/-! ### The theta function -/

/-- The **theta function** `θ (z) = exp (-(π / A) conj(t) z) σ (z + t) / σ (t)` of the lattice of
`L` at the point `t`, where `σ` is the reduced sigma function and `A` the covolume. It is the
twisted translate `T_t σ` scaled by the inverse of its value at `0`
(`PeriodPair.pointedTheta_eq_smul_twistedTranslate`), and a section of degree one
(`PeriodPair.pointedTheta_mem_thetaSpace`). For `t ∉ Λ` it is normalised by `θ (0) = 1`
(`PeriodPair.pointedTheta_zero`); for `t ∈ Λ`, where `σ (t) = 0`, it is the zero function. -/
def pointedTheta (z : ℂ) : ℂ :=
  exp (-(π / ZLattice.covolume L.lattice * (conj t * z))) * L.reducedSigma (z + t) /
    L.reducedSigma t

/-- The defining formula of the theta function. -/
theorem pointedTheta_def (z : ℂ) : L.pointedTheta t z =
    exp (-(π / ZLattice.covolume L.lattice * (conj t * z))) * L.reducedSigma (z + t) /
      L.reducedSigma t := (rfl)

/-- **`θ` is the twisted translate of `σ` by `t` scaled by the inverse of its value at `0`**:
`θ = ((T_t σ) (0))⁻¹ • T_t σ`. -/
theorem pointedTheta_eq_smul_twistedTranslate :
    L.pointedTheta t =
      ((ZLattice.sigmaSignData L.lattice).twistedTranslate t L.reducedSigma 0)⁻¹ •
        (ZLattice.sigmaSignData L.lattice).twistedTranslate t L.reducedSigma := by
  ext z
  simp only [pointedTheta_def, Pi.smul_apply, AppellHumbertData.twistedTranslate_apply,
    ZLattice.form_sigmaSignData_apply, mul_zero, zero_add, smul_eq_mul, mul_inv, neg_add,
    exp_add]
  field_simp

/-- **`θ` is a section of degree one**: a theta function for the datum `(H, χ)`. -/
theorem pointedTheta_mem_thetaSpace : L.pointedTheta t ∈ (L.pointedData t).thetaSpace := by
  rw [pointedTheta_eq_smul_twistedTranslate, pointedData_eq_add]
  exact Submodule.smul_mem _ _ (AppellHumbertData.twistedTranslate_mem_thetaSpace
    L.reducedSigma_mem_thetaSpace_sigmaSignData t)

/-- The theta function is entire. -/
@[fun_prop]
theorem differentiable_pointedTheta : Differentiable ℂ (L.pointedTheta t) :=
  AppellHumbertData.differentiable_of_mem_thetaSpace (L.pointedTheta_mem_thetaSpace t)

/-- **The multiplier of `θ`**: `T_l θ = χ (l) θ` for `l ∈ Λ`. -/
theorem twistedTranslate_pointedTheta (l : L.lattice) :
    (L.pointedData t).twistedTranslate l (L.pointedTheta t) =
      (L.pointedMultiplier t l : ℂ) • L.pointedTheta t := by
  rw [AppellHumbertData.twistedTranslate_eq_smul_of_mem_thetaSpace
    (L.pointedTheta_mem_thetaSpace t), semichar_pointedData]

variable {L t}

/-- **`θ (0) = 1`** for `t ∉ Λ`. -/
@[simp]
theorem pointedTheta_zero (ht : t ∉ L.lattice) : L.pointedTheta t 0 = 1 := by
  have hσ : L.reducedSigma t ≠ 0 := by rwa [Ne, reducedSigma_eq_zero_iff]
  simp [pointedTheta_def, hσ]

/-- **`θ` is even** when `2 t ∈ Λ`. -/
@[simp]
theorem pointedTheta_neg (h2t : 2 * t ∈ L.lattice) (z : ℂ) :
    L.pointedTheta t (-z) = L.pointedTheta t z := by
  by_cases ht : t ∈ L.lattice
  · simp [pointedTheta_def, L.reducedSigma_eq_zero_iff.mpr ht]
  -- `σ` is odd, and its transformation law under the period `2 t` has the sign `ε (2 t) = -1`.
  -- Applied at `z - t`, the law relates `σ (z + t)` to `σ (z - t)`, and oddness relates
  -- `σ (z - t)` to `σ (-z + t)`; `hz₁`, `hz₂` and `hz₃` put the arguments in these shapes.
  have hz₁ : z - t + 2 * t = z + t := by ring
  have hz₂ : z - t + 2 * t / 2 = z := by ring
  have hz₃ : -z + t = -(z - t) := by ring
  have h := L.reducedSigma_add_coe_of_div_two_notMem (z - t) (l := ⟨2 * t, h2t⟩)
    (by rwa [mul_div_cancel_left₀ t two_ne_zero])
  rw [hz₁, hz₂] at h
  have he : exp (-(π / ZLattice.covolume L.lattice * (conj t * -z))) =
      exp (-(π / ZLattice.covolume L.lattice * (conj t * z))) *
        exp ((π / ZLattice.covolume L.lattice : ℝ) * conj (2 * t) * z) := by
    rw [← exp_add]
    congr 1
    simp only [map_mul, map_ofNat]
    push_cast
    ring
  rw [pointedTheta_def, pointedTheta_def, hz₃, reducedSigma_neg, h, he]
  ring

/-- **The zeros of `θ`**: for `t ∉ Λ`, `θ (z) = 0` exactly when `z + t ∈ Λ`; for a point `t` of
order two these are the points of `t + Λ`. -/
@[simp]
theorem pointedTheta_eq_zero_iff (ht : t ∉ L.lattice) {z : ℂ} :
    L.pointedTheta t z = 0 ↔ z + t ∈ L.lattice := by
  simp [pointedTheta_def, reducedSigma_eq_zero_iff, ht]

/-- **The zeros of `θ` are simple**: for `t ∉ Λ` and `z + t ∈ Λ`, `θ` has order one at `z`. -/
@[simp]
theorem analyticOrderAt_pointedTheta (ht : t ∉ L.lattice) {z : ℂ} (hz : z + t ∈ L.lattice) :
    analyticOrderAt (L.pointedTheta t) z = 1 := by
  have hσ : L.reducedSigma t ≠ 0 := by rwa [Ne, reducedSigma_eq_zero_iff]
  have he : AnalyticAt ℂ (fun w ↦
      exp (-(π / ZLattice.covolume L.lattice * (conj t * w))) / L.reducedSigma t) z := by
    fun_prop
  have hθ : L.pointedTheta t = (fun w ↦
      exp (-(π / ZLattice.covolume L.lattice * (conj t * w))) / L.reducedSigma t) *
        (L.reducedSigma ∘ (· + t)) := by
    ext w
    simp only [pointedTheta_def, Pi.mul_apply, Function.comp_apply]
    ring
  rw [hθ, analyticOrderAt_mul he (L.differentiable_reducedSigma.analyticAt _ |>.comp
      (by fun_prop)), he.analyticOrderAt_eq_zero.mpr (div_ne_zero (exp_ne_zero _) hσ), zero_add,
    analyticOrderAt_comp_of_deriv_ne_zero (by fun_prop) (by simp)]
  exact L.analyticOrderAt_reducedSigma_coe ⟨z + t, hz⟩

/-! ### The coordinates, the function `G` and the monomials -/

variable (L t)

/-- The **coordinate** `x (z) = ℘ (z + t) - ℘ (t)` of the lattice of `L` at the point `t`. -/
def pointedX (z : ℂ) : ℂ := ℘[L] (z + t) - ℘[L] t

/-- The defining formula of the coordinate `x`. -/
theorem pointedX_def (z : ℂ) : L.pointedX t z = ℘[L] (z + t) - ℘[L] t := (rfl)

/-- `x (0) = 0`. -/
@[simp]
theorem pointedX_zero : L.pointedX t 0 = 0 := by
  simp [pointedX_def]

/-- The **coordinate** `y (z) = (℘' (z + t) - a₁ x (z)) / 2` of the lattice of `L` at the point
`t`, for a parameter `a₁ ∈ ℂ`. -/
def pointedY (z : ℂ) : ℂ := (℘'[L] (z + t) - a₁ * L.pointedX t z) / 2

/-- The defining formula of the coordinate `y`. -/
theorem pointedY_def (z : ℂ) :
    L.pointedY t a₁ z = (℘'[L] (z + t) - a₁ * L.pointedX t z) / 2 := (rfl)

variable {t} in
/-- `y (0) = 0` when `2 t ∈ Λ`. -/
@[simp]
theorem pointedY_zero (h2t : 2 * t ∈ L.lattice) : L.pointedY t a₁ 0 = 0 := by
  simp [pointedY_def, (L.derivWeierstrassP_eq_zero_iff t).mpr h2t]

/-- The function `G = σ (σ' θ - σ (θ' + (a₁ / 2) θ))` of the lattice of `L` at the point `t`, for a
parameter `a₁ ∈ ℂ`, where `σ` is the reduced sigma function and `θ` the theta function. It is
entire (`PeriodPair.differentiable_pointedG`), and a section of degree three when `2 t ∈ Λ`
(`PeriodPair.pointedG_mem_thetaSpace`). -/
def pointedG (z : ℂ) : ℂ :=
  L.reducedSigma z * (deriv L.reducedSigma z * L.pointedTheta t z -
    L.reducedSigma z * (deriv (L.pointedTheta t) z + a₁ / 2 * L.pointedTheta t z))

/-- The defining formula of `G`. -/
theorem pointedG_def (z : ℂ) : L.pointedG t a₁ z =
    L.reducedSigma z * (deriv L.reducedSigma z * L.pointedTheta t z -
      L.reducedSigma z * (deriv (L.pointedTheta t) z + a₁ / 2 * L.pointedTheta t z)) := (rfl)

/-- `G` is entire. -/
@[fun_prop]
theorem differentiable_pointedG : Differentiable ℂ (L.pointedG t a₁) := by
  unfold pointedG
  fun_prop

/-- `G (0) = 0`. -/
@[simp]
theorem pointedG_zero : L.pointedG t a₁ 0 = 0 := by
  simp [pointedG_def]

variable {t} in
/-- **`G` is a section of degree three** when `2 t ∈ Λ`. -/
theorem pointedG_mem_thetaSpace (h2t : 2 * t ∈ L.lattice) :
    L.pointedG t a₁ ∈ (3 • L.pointedData t).thetaSpace := by
  -- The Wronskian `σ' θ - σ θ'` and `σ θ` are theta functions for `(H, ε) + (H, χ)`, so `G` is
  -- one for `(H, ε) + ((H, ε) + (H, χ))`; as `2 (H, ε) = 2 (H, χ)`, that datum is `3 (H, χ)`.
  have hσ := L.reducedSigma_mem_thetaSpace_sigmaSignData
  have hθ := L.pointedTheta_mem_thetaSpace t
  have hG := AppellHumbertData.mul_mem_thetaSpace_add hσ (Submodule.sub_mem _
    (AppellHumbertData.deriv_mul_sub_mul_deriv_mem_thetaSpace_add
      (fun _ ↦ by rw [form_pointedData]) hσ hθ)
    (Submodule.smul_mem _ (a₁ / 2) (AppellHumbertData.mul_mem_thetaSpace_add hσ hθ)))
  have hD : ZLattice.sigmaSignData L.lattice + (ZLattice.sigmaSignData L.lattice +
      L.pointedData t) = 3 • L.pointedData t := by
    rw [← add_assoc, ← two_nsmul, ← L.two_nsmul_pointedData h2t]
    abel
  rw [hD] at hG
  convert hG using 1
  ext z
  simp only [pointedG_def, Pi.mul_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The **monomial** `θ ^ a σ ^ (2 b) G ^ c` of the lattice of `L` at the point `t`, for a parameter
`a₁ ∈ ℂ`, of degree `a + 2 b + 3 c`: when `2 t ∈ Λ` it is a section of that degree
(`PeriodPair.pointedMonomial_mem_thetaSpace`). -/
def pointedMonomial (a b c : ℕ) : ℂ → ℂ :=
  L.pointedTheta t ^ a * L.reducedSigma ^ (2 * b) * L.pointedG t a₁ ^ c

/-- The defining formula of the monomials. -/
theorem pointedMonomial_def (a b c : ℕ) : L.pointedMonomial t a₁ a b c =
    L.pointedTheta t ^ a * L.reducedSigma ^ (2 * b) * L.pointedG t a₁ ^ c := (rfl)

/-- The monomials are entire. -/
@[fun_prop]
theorem differentiable_pointedMonomial (a b c : ℕ) :
    Differentiable ℂ (L.pointedMonomial t a₁ a b c) := by
  rw [pointedMonomial_def]
  fun_prop

variable {t} in
/-- **The monomial `θ ^ a σ ^ (2 b) G ^ c` is a section of degree `a + 2 b + 3 c`** when
`2 t ∈ Λ`. -/
theorem pointedMonomial_mem_thetaSpace (h2t : 2 * t ∈ L.lattice) (a b c : ℕ) :
    L.pointedMonomial t a₁ a b c ∈ ((a + 2 * b + 3 * c) • L.pointedData t).thetaSpace := by
  have h₁ := AppellHumbertData.pow_mem_thetaSpace_nsmul (L.pointedTheta_mem_thetaSpace t) a
  have h₂ := AppellHumbertData.pow_mem_thetaSpace_nsmul L.reducedSigma_mem_thetaSpace_sigmaSignData
    (2 * b)
  have h₃ := AppellHumbertData.pow_mem_thetaSpace_nsmul (L.pointedG_mem_thetaSpace a₁ h2t) c
  rw [mul_nsmul, ← L.two_nsmul_pointedData h2t, ← mul_nsmul] at h₂
  rw [← mul_nsmul] at h₃
  rw [pointedMonomial_def, add_nsmul, add_nsmul]
  exact AppellHumbertData.mul_mem_thetaSpace_add (AppellHumbertData.mul_mem_thetaSpace_add h₁ h₂)
    h₃

end PeriodPair
