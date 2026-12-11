/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Modular
public import Mathlib.NumberTheory.ModularForms.NormTrace
public import Mathlib.NumberTheory.ModularForms.QExpansion
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Gamma1.Fricke
public import TauCeti.Analysis.SpecialFunctions.Elliptic.TateUniformization
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import TauCeti.AlgebraicGeometry.EllipticCurve.VariableChange.SemidirectProduct
import TauCeti.Analysis.Complex.Periodic
import TauCeti.NumberTheory.Modular.ConjugateTranslation
import TauCeti.NumberTheory.ModularForms.Cusps.Basic
import TauCeti.NumberTheory.ModularForms.Fricke.Operator

/-!
# Checks for the complex uniformisation: normalizations, automorphisms and level structures

The lattice invariants of `Λ_z = ℤ z + ℤ` are `g₂(Λ_z) = (4 π⁴ / 3) E₄(z)` and
`g₃(Λ_z) = (8 π⁶ / 27) E₆(z)` (`UpperHalfPlane.g₂_periodPair`, `UpperHalfPlane.g₃_periodPair`), and
for `N ≥ 1`, `z ↦ (E_z, 1 / N)` identifies `Γ₁(N) \ ℍ` with the isomorphism classes of pairs
`(E, P)` of a complex elliptic curve and a point of exact order `N`
(`TauCeti.gamma1QuotientEquivExactOrder`). These checks evaluate both at the places where a wrong
constant or convention would show. The theta function of the Tate curve is checked against the
calibration of the Weil pairing at `N = 3` in
`TauCeti/Examples/AlgebraicGeometry/EllipticCurve/TateCurve/Theta.lean`.

The library proves the checks that hold at every `z`. The model of `E_z` adapted to `du` has
`c₄ = 16 π⁴ E₄(z)`, and the model adapted to `2 π i du` has `c₄ = E₄(z)` and discriminant `Δ(z)`,
with no powers of `π` (`UpperHalfPlane.weierstrassCurve_c₄_periodPair`,
`UpperHalfPlane.weierstrassCurve_c₄_two_pi_I_smul_periodPair`,
`UpperHalfPlane.weierstrassCurve_Δ_two_pi_I_smul_periodPair`). The constants `2 ζ(2m)` give
`1728 g₂³ / (g₂³ - 27 g₃²) = E₄³ / Δ = j` (`UpperHalfPlane.weierstrassCurve_j_periodPair`), and
the checks below make the constants and their cancellation explicit. The automorphism `-1` of
`E_z` fixes `1 / N` exactly for `N ≤ 2` (`UpperHalfPlane.neg_weierstrassPoint_inv_natCast_eq_iff`).
For `N ≥ 1` this matches `-I ∈ Γ₁(N)`, which holds exactly when `N ∣ 2`
(`CongruenceSubgroup.neg_one_mem_Gamma1_iff`).

## Main results

* **Without the constants `2 ζ(2m)` there is no pole** (`tendsto_unnormalized_j_atImInfty`). With
  `g₂ = 60 E₄` and `g₃ = 140 E₆`, `1728 g₂³ / (g₂³ - 27 g₃²)` tends to
  `1728 · 216000 / (216000 - 529200)` at the cusp, while `j` has a simple pole there
  (`TauCeti.ModularForm.orderTop_laurentQExpansion_j`).
* **An automorphism of order `3` at `N = 3`** (`coe_z₀`, `coe_γ₀`, `γ₀_mem_Gamma1`,
  `denom_γ₀_z₀`, `γ₀_smul_z₀`, `smul_pointedWeierstrassCurve_z₀`, `orderOf_variableChange_inv_ρ`).
  The point `z₀ = 1 / 2 + i √3 / 6 = (ρ + 2) / 3` is fixed by `γ₀ = (1, -1; 3, -2) ∈ Γ₁(3)`, with
  `3 z₀ - 2 = ρ`. So the change of variables `u = ρ⁻¹`, of order `3`, is an automorphism of
  `(E_{z₀}, 1 / 3)`, and the threshold `N ≥ 4` for pairs `(E, P)` with `P` of exact order `N` to
  have no automorphism besides the identity is sharp.
* **The constants `2 ζ(4) = π⁴ / 45` and `2 ζ(6) = 2 π⁶ / 945`** (`G_four_periodPair`,
  `G_six_periodPair`). They give `1728 g₂³ / (g₂³ - 27 g₃²) = 1728 · 64 / (27 · 4096) · E₄³ / Δ`
  (`lattice_j_eq_mul`), which is `E₄³ / Δ` (`lattice_j_eq`) since
  `1728 · 64 = 27 · 4096 = 110592` (`j_constant`).
* **The Fricke involution at `N = 5` and `z = i`** (`coe_frickeGL_smul_I`,
  `quotientPointedWeierstrassCurve_I`, `smul_quotientPointedWeierstrassCurve_I`). The quotient of
  `(E_i, 1 / 5)` by its marked point is marked by `-i / 5`, and `u ↦ i u` carries it to
  `(E_{i / 5}, 1 / 5)`, where `i / 5 = w₅ i`.
* **`⟨4⟩ ≠ ⟨2⟩` at `N = 7`** (`unitTwo_inv`, `gamma1QuotientFricke_unitTwo_smul`,
  `twoI_mem_fdo`, `unitFour_smul_ne_unitTwo_smul`). The Fricke involution carries `⟨2⟩` to
  `⟨2⁻¹⟩ = ⟨4⟩`, and `⟨4⟩` differs from `⟨2⟩` on `Γ₁(7) \ ℍ`, at the class of `2 i`, since
  `4 ≢ ±2` modulo `7`.
* **The cusp `0`** (`smul_mk_weierstrassPoint_div_S`,
  `complexTateVariableChange_smul_mk_weierstrassPoint_div`, `qParam_natCast_pow`,
  `S_mul_T_zpow_mul_S_inv_mem_Gamma1_iff`, `hasSum_qExpansion_translate_S`). For `γ = S` the
  marked point `(c z + d) / N` is `z / N`, which is the Tate point `q^{1/N} = e^(2π i z / N)`. The
  cusp `S ∞ = 0` of `Γ₁(N)` has width `N`, and at it a form `f` on `Γ₁(N)` is a series in
  `q^{1/N}`: `f ∣ S` is the sum of its `q`-expansion of period `N`.

## References

* [F. Diamond and J. Shurman, *A first course in modular forms*][diamondshurman2005],
  Theorem 1.5.1, §2.4 and §5.5.
* J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., Graduate Texts in Mathematics
  106, Springer, 2009, §VI.3 and §VI.5.
-/

public section

open Complex UpperHalfPlane ModularForm CongruenceSubgroup WeierstrassCurve Filter Topology

open scoped Real MatrixGroups Modular

namespace TauCeti.Examples.ComplexUniformization

/-! ### Without the constants `2 ζ(2m)` there is no pole -/

/-- **Without the constants `2 ζ(2m)` there is no pole**: with `g₂ = 60 E₄` and `g₃ = 140 E₆`,
`1728 g₂³ / (g₂³ - 27 g₃²)` tends to `1728 · 216000 / (216000 - 529200)` at the cusp. The correct
constants give `j = E₄³ / Δ` (`UpperHalfPlane.weierstrassCurve_j_periodPair`), whose Laurent
expansion starts in degree `-1` (`TauCeti.ModularForm.orderTop_laurentQExpansion_j`). -/
theorem tendsto_unnormalized_j_atImInfty :
    Tendsto (fun z : ℍ ↦
        1728 * (60 * E₄ z) ^ 3 / ((60 * E₄ z) ^ 3 - 27 * (140 * E₆ z) ^ 2)) atImInfty
      (𝓝 (1728 * 216000 / (216000 - 529200))) := by
  have h4 : Tendsto (fun z : ℍ ↦ 60 * E₄ z) atImInfty (𝓝 60) := by
    simpa using (EisensteinSeries.tendsto_E_atImInfty (k := 4)).const_mul (60 : ℂ)
  have h6 : Tendsto (fun z : ℍ ↦ 140 * E₆ z) atImInfty (𝓝 140) := by
    simpa using (EisensteinSeries.tendsto_E_atImInfty (k := 6)).const_mul (140 : ℂ)
  have e : (1728 : ℂ) * 60 ^ 3 / (60 ^ 3 - 27 * 140 ^ 2) = 1728 * 216000 / (216000 - 529200) := by
    norm_num
  rw [← e]
  exact ((h4.pow 3).const_mul 1728).div ((h4.pow 3).sub ((h6.pow 2).const_mul 27)) (by norm_num)

/-! ### An automorphism of order `3` at `N = 3` -/

/-- The point `z₀ = 1 / 2 + i √3 / 6` of the upper half-plane. -/
noncomputable def z₀ : ℍ := ⟨1 / 2 + √3 / 6 * I, by simp⟩

/-- The matrix `γ₀ = (1, -1; 3, -2)` of `SL(2, ℤ)`. -/
def γ₀ : SL(2, ℤ) := ⟨!![1, -1; 3, -2], by norm_num [Matrix.det_fin_two_of]⟩

/-- `z₀ = (ρ + 2) / 3`, as `ρ = -1 / 2 + i √3 / 2`. -/
theorem coe_z₀ : (z₀ : ℂ) = (ρ + 2) / 3 := by
  norm_num [Complex.ext_iff, z₀, ρ, div_div]

/-- The entries of `γ₀`. -/
theorem coe_γ₀ : (γ₀ : Matrix (Fin 2) (Fin 2) ℤ) = !![1, -1; 3, -2] :=
  (rfl)

/-- `γ₀ = (1, -1; 3, -2)` lies in `Γ₁(3)`. -/
theorem γ₀_mem_Gamma1 : γ₀ ∈ Gamma1 3 := by
  rw [Gamma1_mem]
  decide

/-- **The automorphy factor of `γ₀` at `z₀` is `ρ`**: `3 z₀ - 2 = ρ`. -/
theorem denom_γ₀_z₀ : denom γ₀ z₀ = ρ := by
  have h₁₀ : (γ₀ 1 0 : ℂ) = 3 := by simp [coe_γ₀]
  have h₁₁ : (γ₀ 1 1 : ℂ) = -2 := by simp [coe_γ₀]
  rw [ModularGroup.denom_apply, h₁₀, h₁₁, coe_z₀]
  ring

/-- **`z₀` is the fixed point of `γ₀`**: `γ₀ z₀ = (z₀ - 1) / ρ`, and `z₀ - 1 = ρ z₀` because
`3 z₀ = ρ + 2` and `ρ² + ρ + 1 = 0`. -/
theorem γ₀_smul_z₀ : γ₀ • z₀ = z₀ := by
  have hnum : (algebraMap ℤ ℝ (γ₀ 0 0) : ℂ) * z₀ + (algebraMap ℤ ℝ (γ₀ 0 1) : ℂ) = z₀ - 1 := by
    simp [coe_γ₀, sub_eq_add_neg]
  have hden : (algebraMap ℤ ℝ (γ₀ 1 0) : ℂ) * z₀ + (algebraMap ℤ ℝ (γ₀ 1 1) : ℂ) = ρ := by
    simpa [ModularGroup.denom_apply] using denom_γ₀_z₀
  ext1
  rw [coe_specialLinearGroup_apply, hnum, hden, div_eq_iff (ne_zero ρ), coe_z₀]
  linear_combination (-1 / 3 : ℂ) * ρ_sq

/-- **`(E_{z₀}, 1 / 3)` has the automorphism `u = ρ⁻¹`.** Since `γ₀ ∈ Γ₁(3)` fixes `z₀` with
automorphy factor `ρ`, the change of variables `u = ρ⁻¹`, multiplication by `ρ⁻¹` on
`ℂ / Λ_{z₀}`, carries `(E_{z₀}, 1 / 3)` to itself
(`UpperHalfPlane.smul_pointedWeierstrassCurve_of_mem_Gamma1`). -/
theorem smul_pointedWeierstrassCurve_z₀ :
    (⟨(Units.mk0 (ρ : ℂ) (ne_zero ρ))⁻¹, 0, 0, 0⟩ : VariableChange ℂ) •
        z₀.pointedWeierstrassCurve 3 = z₀.pointedWeierstrassCurve 3 := by
  have hC : (⟨(Units.mk0 (ρ : ℂ) (ne_zero ρ))⁻¹, 0, 0, 0⟩ : VariableChange ℂ) =
      ⟨(Units.mk0 _ (denom_ne_zero γ₀ z₀))⁻¹, 0, 0, 0⟩ :=
    congrArg (fun u : ℂˣ ↦ (⟨u⁻¹, 0, 0, 0⟩ : VariableChange ℂ)) (Units.ext denom_γ₀_z₀.symm)
  rw [hC, smul_pointedWeierstrassCurve_of_mem_Gamma1 γ₀_mem_Gamma1, γ₀_smul_z₀]

/-- **The automorphism `u = ρ⁻¹` has order `3`**: the changes of variables `(u, 0, 0, 0)` form a
copy of `ℂˣ` (`WeierstrassCurve.VariableChange.scaling`), in which `ρ` has order `3`, since
`ρ³ = 1` and `ρ ≠ 1`. -/
theorem orderOf_variableChange_inv_ρ :
    orderOf (⟨(Units.mk0 (ρ : ℂ) (ne_zero ρ))⁻¹, 0, 0, 0⟩ : VariableChange ℂ) = 3 := by
  have hρ3 : (ρ : ℂ) ^ 3 = 1 := by linear_combination ((ρ : ℂ) - 1) * ρ_sq
  have hρ1 : (ρ : ℂ) ≠ 1 := fun h ↦ ρ.im_pos.ne' (by rw [← coe_im, h, one_im])
  rw [← VariableChange.scaling_apply, orderOf_injective _
      (Function.LeftInverse.injective (g := VariableChange.scalingHom ℂ) fun _ ↦ by simp),
    orderOf_inv, ← orderOf_units, Units.val_mk0]
  exact orderOf_eq_prime hρ3 hρ1

/-! ### The constants `2 ζ(4)` and `2 ζ(6)` -/

/-- **`G₄(Λ_τ) = 2 ζ(4) E₄(τ)`, with `2 ζ(4) = π⁴ / 45`.** So `g₂ = 60 G₄ = (4 π⁴ / 3) E₄`. -/
theorem G_four_periodPair (τ : ℍ) : τ.periodPair.G 4 = π ^ 4 / 45 * E₄ τ := by
  rw [G_periodPair τ (by norm_num), Nat.cast_ofNat, riemannZeta_four]
  ring

/-- **`G₆(Λ_τ) = 2 ζ(6) E₆(τ)`, with `2 ζ(6) = 2 π⁶ / 945`.** So `g₃ = 140 G₆ = (8 π⁶ / 27) E₆`. -/
theorem G_six_periodPair (τ : ℍ) : τ.periodPair.G 6 = 2 * π ^ 6 / 945 * E₆ τ := by
  have h := g₃_periodPair τ
  rw [PeriodPair.g₃] at h
  linear_combination h / 140

/-- **`1728 · 64 = 27 · 4096 = 110592`.** -/
theorem j_constant : (1728 * 64 : ℕ) = 110592 ∧ (27 * 4096 : ℕ) = 110592 := by
  norm_num

/-- **The `j`-invariant of `E_τ`, with the constants made explicit.** Since
`g₂³ = (64 π¹² / 27) E₄³` and `g₂³ - 27 g₃² = (2 π)¹² Δ = 4096 π¹² Δ`,
`1728 g₂³ / (g₂³ - 27 g₃²) = 1728 · 64 / (27 · 4096) · E₄³ / Δ`. -/
theorem lattice_j_eq_mul (τ : ℍ) :
    1728 * τ.periodPair.g₂ ^ 3 / (τ.periodPair.g₂ ^ 3 - 27 * τ.periodPair.g₃ ^ 2) =
      1728 * 64 / (27 * 4096) * (E₄ τ ^ 3 / discriminant τ) := by
  rw [← PeriodPair.weierstrassCurve_Δ, weierstrassCurve_Δ_periodPair, g₂_periodPair]
  have hπ : (π : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  field_simp
  ring

/-- **The constants cancel**: `1728 g₂³ / (g₂³ - 27 g₃²) = E₄³ / Δ`, because
`1728 · 64 = 27 · 4096` (`j_constant`). Read through `PeriodPair.weierstrassCurve_j`, this is the
library's `UpperHalfPlane.weierstrassCurve_j_periodPair`. -/
theorem lattice_j_eq (τ : ℍ) :
    1728 * τ.periodPair.g₂ ^ 3 / (τ.periodPair.g₂ ^ 3 - 27 * τ.periodPair.g₃ ^ 2) =
      E₄ τ ^ 3 / discriminant τ := by
  have h : (1728 * 64 / (27 * 4096) : ℂ) = 1 := by
    rw [div_eq_one_iff_eq (by norm_num)]
    exact_mod_cast j_constant.1.trans j_constant.2.symm
  rw [lattice_j_eq_mul, h, one_mul]

/-! ### The Fricke involution at `N = 5` and `z = i` -/

/-- **`w₅ i = i / 5`**: the Fricke involution `w_N z = -1 / (N z)` sends `i` to `i / 5`. -/
theorem coe_frickeGL_smul_I : ((frickeGL ℝ 5 • UpperHalfPlane.I : ℍ) : ℂ) = Complex.I / 5 := by
  rw [coe_frickeGL_smul, UpperHalfPlane.coe_I, div_eq_div_iff (by simp) (by norm_num)]
  push_cast
  linear_combination (-5 : ℂ) * I_sq

/-- **The quotient of `(E_i, 1 / 5)` is marked by `-i / 5`**: it is the curve of `ℤ i + ℤ / 5`
with the point of `-i / 5`, the image of `ζ₅` under the marking. -/
theorem quotientPointedWeierstrassCurve_I :
    UpperHalfPlane.I.quotientPointedWeierstrassCurve 5 =
      ⟨(UpperHalfPlane.I.quotientPeriodPair 5).weierstrassCurve,
        (UpperHalfPlane.I.quotientPeriodPair 5).weierstrassPoint (-Complex.I / 5)⟩ := by
  rw [quotientPointedWeierstrassCurve_def, UpperHalfPlane.coe_I, Nat.cast_ofNat]

/-- **`W₅ (E_i, 1 / 5)` is `(E_{i / 5}, 1 / 5)`**: the change of variables `u = i`, which is
`u ↦ i u` on the uniformizing variable, carries the quotient of `(E_i, 1 / 5)` by its marked point,
marked by `-i / 5`, to `E_{w₅ i} = E_{i / 5}` (`coe_frickeGL_smul_I`) with the point `1 / 5`. -/
theorem smul_quotientPointedWeierstrassCurve_I :
    (⟨Units.mk0 Complex.I I_ne_zero, 0, 0, 0⟩ : VariableChange ℂ) •
        UpperHalfPlane.I.quotientPointedWeierstrassCurve 5 =
      (frickeGL ℝ 5 • UpperHalfPlane.I).pointedWeierstrassCurve 5 :=
  smul_quotientPointedWeierstrassCurve 5 _ (by simp [Complex.inv_I])

/-! ### Diamond operators at `N = 7` -/

/-- The unit `2` of `ℤ / 7ℤ`. -/
def unitTwo : (ZMod 7)ˣ := ZMod.unitOfCoprime 2 (by norm_num)

/-- The unit `4` of `ℤ / 7ℤ`. -/
def unitFour : (ZMod 7)ˣ := ZMod.unitOfCoprime 4 (by norm_num)

/-- `2⁻¹ = 4` modulo `7`, since `2 · 4 = 8 ≡ 1`. -/
theorem unitTwo_inv : unitTwo⁻¹ = unitFour :=
  inv_eq_of_mul_eq_one_right (Units.ext (by
    rw [Units.val_mul, unitTwo, unitFour, ZMod.coe_unitOfCoprime, ZMod.coe_unitOfCoprime,
      Units.val_one]
    decide))

/-- **The Fricke involution carries `⟨2⟩` to `⟨4⟩` at level `7`**: `w₇ ⟨2⟩ = ⟨2⁻¹⟩ w₇ = ⟨4⟩ w₇`
on `Γ₁(7) \ ℍ` (`TauCeti.gamma1QuotientFricke_smul`). -/
theorem gamma1QuotientFricke_unitTwo_smul (q : MulAction.orbitRel.Quotient (Gamma1 7) ℍ) :
    gamma1QuotientFricke 7 (unitTwo • q) = unitFour • gamma1QuotientFricke 7 q := by
  rw [gamma1QuotientFricke_smul, unitTwo_inv]

/-- The point `2 i` of the upper half-plane. -/
def twoI : ℍ := ⟨2 * Complex.I, by simp⟩

/-- `2 i` lies in the open fundamental domain, so only `±1` in `SL(2, ℤ)` fix it. -/
theorem twoI_mem_fdo : twoI ∈ 𝒟ᵒ := by
  refine ⟨?_, ?_⟩ <;> norm_num [twoI, Complex.normSq_apply, UpperHalfPlane.re]

/-- **`⟨4⟩ ≠ ⟨2⟩` on `Γ₁(7) \ ℍ`**, already at the class of `2 i`. For lifts `γ₂, γ₄ ∈ Γ₀(7)` of
`2` and `4`, if `γ₄ (2 i)` were in the `Γ₁(7)`-orbit of `γ₂ (2 i)`, an element of `Γ₀(7)` with
lower-right entry `4⁻¹ · 2 ≡ 4` would fix `2 i`. Only `±1` fix `2 i` (`twoI_mem_fdo`), and
`4 ≢ ±1` modulo `7`: equivalently, `4 ≢ ±2`. -/
theorem unitFour_smul_ne_unitTwo_smul :
    unitFour • (⟦twoI⟧ : MulAction.orbitRel.Quotient (Gamma1 7) ℍ) ≠ unitTwo • ⟦twoI⟧ := by
  obtain ⟨γ₄, hγ₄⟩ := Gamma0Map_toHomUnits_surjective (N := 7) unitFour
  obtain ⟨γ₂, hγ₂⟩ := Gamma0Map_toHomUnits_surjective (N := 7) unitTwo
  rw [← hγ₄, ← hγ₂, units_smul_gamma1Quotient_mk, units_smul_gamma1Quotient_mk]
  intro h
  obtain ⟨δ, hδ⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp (Quotient.exact h))
  let δ' : Gamma0 7 := ⟨δ, Gamma1_le_Gamma0 7 δ.property⟩
  have hfix : ((γ₄⁻¹ * δ' * γ₂ : Gamma0 7) : SL(2, ℤ)) • twoI = twoI := by
    rw [Subgroup.smul_def] at hδ
    rw [Subgroup.coe_mul, Subgroup.coe_mul, mul_smul, mul_smul,
      show ((δ' : Gamma0 7) : SL(2, ℤ)) = δ from rfl, hδ, Subgroup.coe_inv, inv_smul_smul]
  have hval : (Gamma0Map 7).toHomUnits (γ₄⁻¹ * δ' * γ₂) = unitFour⁻¹ * unitTwo := by
    rw [map_mul, map_mul, map_inv, (mem_Gamma1_iff_toHomUnits_eq_one δ').mp δ.property, mul_one,
      hγ₂, hγ₄]
  rcases ModularGroup.eq_one_or_neg_one_of_mem_fdo_mem_fdo twoI_mem_fdo
    (hfix.symm ▸ twoI_mem_fdo) with h1 | h1
  · rw [OneMemClass.coe_eq_one.mp h1, map_one, eq_comm, inv_mul_eq_one] at hval
    have hv := congrArg Units.val hval
    rw [unitTwo, unitFour, ZMod.coe_unitOfCoprime, ZMod.coe_unitOfCoprime] at hv
    revert hv
    decide
  · have hv := congrArg Units.val hval
    rw [MonoidHom.coe_toHomUnits, Gamma0Map_apply, h1, ← unitTwo_inv, inv_inv, Units.val_mul,
      unitTwo, ZMod.coe_unitOfCoprime] at hv
    simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_one,
      Matrix.neg_apply, Matrix.one_apply_eq] at hv
    revert hv
    decide

/-! ### The cusp `0`: the point `z / N` and the parameter `q^{1/N}` -/

/-- **For `γ = S` the marked point is `z / N`**: the bottom row of `S` is `(1, 0)`, so rescaling by
`(c z + d)⁻¹ = z⁻¹` carries `E_z` with the point of `(c z + d) / N = z / N` to `(E_{S z}, 1 / N)`
(`UpperHalfPlane.smul_mk_weierstrassPoint_denom_div`). -/
theorem smul_mk_weierstrassPoint_div_S (N : ℕ) (z : ℍ) :
    (⟨(Units.mk0 (z : ℂ) z.ne_zero)⁻¹, 0, 0, 0⟩ : VariableChange ℂ) •
        (⟨z.periodPair.weierstrassCurve, z.periodPair.weierstrassPoint (z / N)⟩ :
          PointedWeierstrassCurve ℂ) =
      (ModularGroup.S • z).pointedWeierstrassCurve N := by
  simpa only [ModularGroup.denom_S] using smul_mk_weierstrassPoint_denom_div N ModularGroup.S z

/-- **The point `z / N` is the Tate point `q^{1/N}`**: the change of variables to the complex Tate
curve at `q = e^(2π i z)` carries `E_z` with the point of `z / N` to the Tate curve with the class
of `q^{1/N} = e^(2π i z / N)`, an `N`-th root of `q` (`qParam_natCast_pow`). -/
theorem complexTateVariableChange_smul_mk_weierstrassPoint_div (N : ℕ) (z : ℍ) {q : ℂˣ}
    (hq : (q : ℂ) = cexp (2 * π * Complex.I * z)) :
    complexTateVariableChange •
        (⟨z.periodPair.weierstrassCurve, z.periodPair.weierstrassPoint (z / N)⟩ :
          PointedWeierstrassCurve ℂ) =
      ⟨complexTateCurve q, complexTateUniformization z hq
        (.ofMul ↑(Units.mk0 (Function.Periodic.qParam N z)
          (Function.Periodic.qParam_ne_zero _)))⟩ := by
  rw [complexTateVariableChange_smul_mk_weierstrassPoint z hq]
  simp only [Function.Periodic.qParam, mul_div_assoc, Complex.ofReal_natCast]

/-- `q^{1/N} = e^(2π i z / N)` is an `N`-th root of `q = e^(2π i z)`. -/
theorem qParam_natCast_pow (N : ℕ) [NeZero N] (z : ℂ) :
    Function.Periodic.qParam N z ^ N = cexp (2 * π * Complex.I * z) := by
  simpa [Function.Periodic.qParam] using
    TauCeti.Periodic.qParam_nat_mul_pow (h := 1) (NeZero.ne N) z

/-- **The cusp `0` of `Γ₁(N)` has width `N`**: the translation `S Tʲ S⁻¹ = [1, 0; -j, 1]` fixing
`S ∞ = 0` lies in `Γ₁(N)` exactly when `N ∣ j`. -/
theorem S_mul_T_zpow_mul_S_inv_mem_Gamma1_iff (N : ℕ) (j : ℤ) :
    ModularGroup.S * ModularGroup.T ^ j * ModularGroup.S⁻¹ ∈ Gamma1 N ↔ (N : ℤ) ∣ j := by
  rw [Gamma1_mem]
  simp only [Matrix.SpecialLinearGroup.coe_conj_T_zpow]
  simp [ModularGroup.coe_S, CharP.intCast_eq_zero_iff (ZMod N) N]

/-- **At the cusp `0` a form on `Γ₁(N)` is a series in `q^{1/N}`**: for `f ∈ M_k(Γ₁(N))`, `f ∣ S`
is the sum of its `q`-expansion of period `N`, a power series in `q^{1/N} = e^(2π i τ / N)`, as
`N` is a period of `S⁻¹ Γ₁(N) S` (`TauCeti.natCast_mem_strictPeriods_conjAct_of_Gamma_le`). -/
theorem hasSum_qExpansion_translate_S (N : ℕ) [NeZero N] {k : ℤ}
    (f : ModularForm ((Gamma1 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) k) (τ : ℍ) :
    HasSum (fun m ↦ (qExpansion (N : ℝ)
        (ModularForm.translate f (Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.S))).coeff m *
      Function.Periodic.qParam N τ ^ m) (((f : ℍ → ℂ) ∣[k] ModularGroup.S) τ) := by
  have hN := natCast_mem_strictPeriods_conjAct_of_Gamma_le
    (Subgroup.map_mono (f := Matrix.SpecialLinearGroup.mapGL ℝ) (Gamma_le_Gamma1 N))
    ModularGroup.S
  have hpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have : Fact (IsCusp OnePoint.infty _) := ⟨Subgroup.isCusp_of_mem_strictPeriods hpos hN⟩
  have h := ModularForm.hasSum_qExpansion (ModularForm.translate f _) hpos hN τ
  rw [ModularForm.coe_translate] at h
  rw [ModularForm.SL_slash]
  exact h

end TauCeti.Examples.ComplexUniformization
