/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Meromorphic.DifferenceEquation.ConnectionMatrix
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map

/-!
# Rational gauge equivalence and Birkhoff connection matrices

Fix `q : ℂˣ` with `‖(q : ℂ)‖ < 1`, and let `σ_q Y = A Y` and `σ_q Y = A' Y` be rational
`q`-difference systems that are regular singular at `0` and `∞`, with endpoint data `d` and `d'`
(`BirkhoffEndpointData`). A rational horizontal gauge `B`, that is `σ_q(B) A = A' B`, transports
`d` to endpoint data `d.gauge B hB` for `A'`, whose fundamental solutions are `B Yⱼ` and whose
Birkhoff connection matrix is that of `d` (`connectionMatrix_gauge`).

Conversely, suppose that the endpoint ratios are meromorphic over their endpoints, in the form
`Y'₀ = G₀ Y₀ D₀` and `Y'∞ = GInfty Y∞ DInfty` with `G₀` invertible over the meromorphic functions
on `ℂ`, `GInfty` invertible over those on `ℙ¹ \ {0}`, and `D₀, DInfty` elliptic. Then
`P' = DInfty⁻¹ P D₀` holds exactly when `G₀` and `GInfty` are the restrictions of one rational
horizontal gauge from `A` to `A'` (`connectionMatrix_eq_iff_exists_gauge`): they agree on `ℂˣ`
and glue to a rational matrix by `existsUnique_GL_ratFunc_of_restrict_eq`. When the two data have
the same local constant matrices, both endpoint ratios are automatically meromorphic, and equal
connection matrices characterize the data obtained from `d` by a rational gauge
(`connectionMatrix_eq_iff_exists_eq_gauge`).

Equal connection matrices alone do not give a rational gauge, so the meromorphy of the endpoint
ratios cannot be dropped: the constant systems `1` and `3` at `q = 1/2` have the same connection
matrix but are not rationally gauge equivalent
(`connectionMatrix_ofConstant_one_eq_three_and_not_exists_gauge_half`).

## References

* J. Sauloy, *Galois theory of fuchsian q-difference equations*, Ann. Sci. École Norm. Sup.
  **36** (2003), 925–968, §3.1.
-/

public noncomputable section

open Matrix (GeneralLinearGroup)
open Matrix.GeneralLinearGroup

namespace TauCeti.RiemannSurface.MeromorphicFunction

local notation "𝓜" => MeromorphicFunction ℂˣ
local notation "𝓜₀" => MeromorphicFunction ℂ
local notation "𝓜i" => MeromorphicFunction (OnePoint.complZero ℂ)
local notation "𝓔" q:max => MeromorphicFunction (ℂˣ ⧸ Subgroup.zpowers q)

variable {n : Type*} [Fintype n] [DecidableEq n]

namespace BirkhoffEndpointData

variable {q : ℂˣ} {A A' : GL n (RatFunc ℂ)}

/-! ### Transport of endpoint data along a rational gauge -/

/-- Transport endpoint data for `A` along a rational horizontal gauge `B` from `A` to `A'`,
`σ_q(B) A = A' B`: the local constant matrices are kept and the gauges become `B Fⱼ`. -/
def gauge (d : BirkhoffEndpointData q A) (B : GL n (RatFunc ℂ))
    (hB : GeneralLinearGroup.map (RatFunc.rescale q).toRingEquiv.toRingHom B * A = A' * B) :
    BirkhoffEndpointData q A' where
  C₀ := d.C₀
  F₀ := GeneralLinearGroup.map restrictRatFuncPlane.toRingHom B * d.F₀
  hF₀ := map_mul_mul_eq_mul_mul d.hF₀ (map_map_mul_map_eq_map_mul_map_of_semiconj _
    (fun r ↦ (rescalePlane_restrictRatFuncPlane q r).symm) hB)
  CInfty := d.CInfty
  FInfty := GeneralLinearGroup.map restrictRatFuncComplZero.toRingHom B * d.FInfty
  hFInfty := map_mul_mul_eq_mul_mul d.hFInfty (map_map_mul_map_eq_map_mul_map_of_semiconj _
    (fun r ↦ (rescaleComplZero_restrictRatFuncComplZero q r).symm) hB)

variable (d : BirkhoffEndpointData q A) (B : GL n (RatFunc ℂ))
  (hB : GeneralLinearGroup.map (RatFunc.rescale q).toRingEquiv.toRingHom B * A = A' * B)

@[simp] theorem gauge_C₀ : (d.gauge B hB).C₀ = d.C₀ := (rfl)

@[simp] theorem gauge_F₀ :
    (d.gauge B hB).F₀ = GeneralLinearGroup.map restrictRatFuncPlane.toRingHom B * d.F₀ := (rfl)

@[simp] theorem gauge_CInfty : (d.gauge B hB).CInfty = d.CInfty := (rfl)

@[simp] theorem gauge_FInfty :
    (d.gauge B hB).FInfty =
      GeneralLinearGroup.map restrictRatFuncComplZero.toRingHom B * d.FInfty := (rfl)

/-- Transport along the identity gauge leaves endpoint data unchanged. -/
@[simp] theorem gauge_one : d.gauge 1 (by rw [map_one, one_mul, mul_one]) = d :=
  ext_F (by rw [gauge_F₀, map_one, one_mul]) (by rw [gauge_FInfty, map_one, one_mul])

/-- Transport along `B` and then along `B'` is transport along `B' B`. -/
@[simp] theorem gauge_gauge {A'' : GL n (RatFunc ℂ)} (B' : GL n (RatFunc ℂ))
    (hB' : GeneralLinearGroup.map (RatFunc.rescale q).toRingEquiv.toRingHom B' * A' = A'' * B') :
    (d.gauge B hB).gauge B' hB' = d.gauge (B' * B) (map_mul_mul_eq_mul_mul hB hB') :=
  ext_F (by rw [gauge_F₀, gauge_F₀, gauge_F₀, map_mul, mul_assoc])
    (by rw [gauge_FInfty, gauge_FInfty, gauge_FInfty, map_mul, mul_assoc])

/-- On `ℂˣ`, the transported gauge at `0` is `B F₀`. -/
@[simp] theorem F₀Units_gauge :
    (d.gauge B hB).F₀Units = GeneralLinearGroup.map restrictRatFunc.toRingHom B * d.F₀Units := by
  rw [F₀Units_def, gauge_F₀, map_mul, F₀Units_def]
  simp only [AlgHom.toRingHom_eq_coe, map_restrictPlaneToUnits_map_restrictRatFuncPlane]

/-- On `ℂˣ`, the transported gauge at `∞` is `B FInfty`. -/
@[simp] theorem FInftyUnits_gauge :
    (d.gauge B hB).FInftyUnits =
      GeneralLinearGroup.map restrictRatFunc.toRingHom B * d.FInftyUnits := by
  rw [FInftyUnits_def, gauge_FInfty, map_mul, FInftyUnits_def]
  simp only [AlgHom.toRingHom_eq_coe, map_restrictComplZeroToUnits_map_restrictRatFuncComplZero]

/-- A rational gauge does not change the gluing matrix. -/
@[simp] theorem gluingMatrix_gauge : (d.gauge B hB).gluingMatrix = d.gluingMatrix := by
  rw [gluingMatrix_def, gluingMatrix_def, F₀Units_gauge, FInftyUnits_gauge, mul_inv_rev,
    mul_assoc, inv_mul_cancel_left]

/-- The zero endpoint solution of the transported data is `B Y₀`. -/
@[simp] theorem fundamentalSolutionZero_gauge (hq : ‖(q : ℂ)‖ < 1) :
    (d.gauge B hB).fundamentalSolutionZero hq =
      GeneralLinearGroup.map restrictRatFunc.toRingHom B * d.fundamentalSolutionZero hq := by
  rw [fundamentalSolutionZero_def, fundamentalSolutionZero_def, F₀Units_gauge, gauge_C₀,
    mul_assoc]

/-- The infinity endpoint solution of the transported data is `B YInfty`. -/
@[simp] theorem fundamentalSolutionInfty_gauge (hq : ‖(q : ℂ)‖ < 1) :
    (d.gauge B hB).fundamentalSolutionInfty hq =
      GeneralLinearGroup.map restrictRatFunc.toRingHom B * d.fundamentalSolutionInfty hq := by
  rw [fundamentalSolutionInfty_def, fundamentalSolutionInfty_def, FInftyUnits_gauge,
    gauge_CInfty, mul_assoc]

/-- A rational horizontal gauge preserves the Birkhoff connection matrix. -/
@[simp] theorem connectionMatrix_gauge [Fact (‖(q : ℂ)‖ < 1)] :
    (d.gauge B hB).connectionMatrix = d.connectionMatrix := by
  rw [eq_connectionMatrix_iff, map_comapQuotientZPowers_connectionMatrix, connectionMatrixUnits_def,
    connectionMatrixUnits_def, fundamentalSolutionZero_gauge, fundamentalSolutionInfty_gauge,
    mul_inv_rev, mul_assoc, inv_mul_cancel_left]

/-! ### Equal connection matrices give a rational gauge -/

variable [Fact (‖(q : ℂ)‖ < 1)]

/-- **Rational gauge equivalence from connection matrices.** Let `d` and `d'` be endpoint data
for `A` and `A'` whose fundamental solutions are related by `Y'₀ = G₀ Y₀ D₀` and
`Y'∞ = GInfty Y∞ DInfty`, where `G₀` is invertible over the meromorphic functions on `ℂ`, `GInfty`
over those on `ℙ¹ \ {0}`, and `D₀, DInfty` over the elliptic quotient. Then
`P' = DInfty⁻¹ P D₀` if and only if `G₀` and `GInfty` are the restrictions of a rational
horizontal gauge `B` from `A` to `A'`. -/
theorem connectionMatrix_eq_iff_exists_gauge (d' : BirkhoffEndpointData q A')
    {D₀ DInfty : GL n (𝓔 q)} {G₀ : GL n 𝓜₀} {GInfty : GL n 𝓜i}
    (h₀ : d'.fundamentalSolutionZero Fact.out =
      GeneralLinearGroup.map restrictPlaneToUnits.toRingHom G₀ *
        d.fundamentalSolutionZero Fact.out *
        GeneralLinearGroup.map (comapQuotientZPowers q : 𝓔 q →+* 𝓜) D₀)
    (hInfty : d'.fundamentalSolutionInfty Fact.out =
      GeneralLinearGroup.map restrictComplZeroToUnits.toRingHom GInfty *
        d.fundamentalSolutionInfty Fact.out *
        GeneralLinearGroup.map (comapQuotientZPowers q : 𝓔 q →+* 𝓜) DInfty) :
    d'.connectionMatrix = DInfty⁻¹ * d.connectionMatrix * D₀ ↔
      ∃ B : GL n (RatFunc ℂ),
        GeneralLinearGroup.map (RatFunc.rescale q).toRingEquiv.toRingHom B * A = A' * B ∧
        GeneralLinearGroup.map restrictRatFuncPlane.toRingHom B = G₀ ∧
        GeneralLinearGroup.map restrictRatFuncComplZero.toRingHom B = GInfty := by
  -- On `ℂˣ`, the identity `P' = DInfty⁻¹ P D₀` says exactly that `G₀` and `GInfty` agree.
  have hP : d'.connectionMatrix = DInfty⁻¹ * d.connectionMatrix * D₀ ↔
      GeneralLinearGroup.map restrictPlaneToUnits.toRingHom G₀ =
        GeneralLinearGroup.map restrictComplZeroToUnits.toRingHom GInfty := by
    rw [← (map_injective (n := n) (comapQuotientZPowers q).injective).eq_iff]
    simp only [AlgHom.toRingHom_eq_coe] at h₀ hInfty ⊢
    rw [map_mul, map_mul, map_inv, map_comapQuotientZPowers_connectionMatrix,
      map_comapQuotientZPowers_connectionMatrix, connectionMatrixUnits_def,
      connectionMatrixUnits_def, h₀, hInfty]
    simp only [mul_inv_rev, mul_assoc, mul_right_inj, inv_mul_eq_iff_eq_mul, mul_left_inj]
  refine hP.trans ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨B, ⟨hB₀, hBInfty⟩, -⟩ := existsUnique_GL_ratFunc_of_restrict_eq h
    refine ⟨B, map_injective restrictRatFunc.toRingHom.injective ?_, hB₀, hBInfty⟩
    -- On `ℂˣ` the matrix `B` is `Y'₀ (Y₀ D₀)⁻¹`, a ratio of solutions of `A'` and of `A`.
    have hG : GeneralLinearGroup.map restrictRatFunc.toRingHom B =
        GeneralLinearGroup.map restrictPlaneToUnits.toRingHom G₀ := by
      rw [← hB₀]
      simp only [AlgHom.toRingHom_eq_coe, map_restrictPlaneToUnits_map_restrictRatFuncPlane]
    have hD : GeneralLinearGroup.map (rescale q : 𝓜 →+* 𝓜)
        (GeneralLinearGroup.map (comapQuotientZPowers q : 𝓔 q →+* 𝓜) D₀) =
        GeneralLinearGroup.map (comapQuotientZPowers q : 𝓔 q →+* 𝓜) D₀ :=
      (mem_range_map_comapQuotientZPowers_iff q _).1 ⟨D₀, rfl⟩
    have hσ : GeneralLinearGroup.map restrictRatFunc.toRingHom
        (GeneralLinearGroup.map (RatFunc.rescale q).toRingEquiv.toRingHom B) =
        GeneralLinearGroup.map (rescale q : 𝓜 →+* 𝓜)
          (GeneralLinearGroup.map restrictRatFunc.toRingHom B) := by
      ext i j
      simp
    have hY' := d'.map_rescale_fundamentalSolutionZero Fact.out
    rw [h₀, map_mul, map_mul, d.map_rescale_fundamentalSolutionZero, hD, ← hG] at hY'
    rw [map_mul, map_mul, hσ]
    simpa only [← mul_assoc, mul_left_inj] using hY'
  · rintro ⟨B, -, rfl, rfl⟩
    simp only [AlgHom.toRingHom_eq_coe, map_restrictPlaneToUnits_map_restrictRatFuncPlane,
      map_restrictComplZeroToUnits_map_restrictRatFuncComplZero]

/-- With the same local constant matrices, two endpoint data have the same Birkhoff connection
matrix exactly when one is obtained from the other by a rational horizontal gauge. -/
theorem connectionMatrix_eq_iff_exists_eq_gauge (d' : BirkhoffEndpointData q A')
    (h₀ : d'.C₀ = d.C₀) (hInfty : d'.CInfty = d.CInfty) :
    d'.connectionMatrix = d.connectionMatrix ↔ ∃ B hB, d' = d.gauge B hB := by
  refine ⟨fun h ↦ ?_, fun ⟨B, hB, he⟩ ↦ he ▸ connectionMatrix_gauge d B hB⟩
  -- The endpoint ratios `F'ⱼ Fⱼ⁻¹` are meromorphic over the endpoints, with `Dⱼ = 1`.
  obtain ⟨B, hB, hB₀, hBInfty⟩ := (connectionMatrix_eq_iff_exists_gauge d d' (D₀ := 1)
    (DInfty := 1) (G₀ := d'.F₀ * d.F₀⁻¹) (GInfty := d'.FInfty * d.FInfty⁻¹)
    (by simp only [fundamentalSolutionZero_def, F₀Units_def, h₀, map_mul, map_inv, map_one,
      mul_one, mul_assoc, inv_mul_cancel_left])
    (by simp only [fundamentalSolutionInfty_def, FInftyUnits_def, hInfty, map_mul, map_inv,
      map_one, mul_one, mul_assoc, inv_mul_cancel_left])).1
    (by rw [h, inv_one, one_mul, mul_one])
  exact ⟨B, hB, ext_F (by rw [gauge_F₀, hB₀, inv_mul_cancel_right])
    (by rw [gauge_FInfty, hBInfty, inv_mul_cancel_right])⟩

end BirkhoffEndpointData

end TauCeti.RiemannSurface.MeromorphicFunction
