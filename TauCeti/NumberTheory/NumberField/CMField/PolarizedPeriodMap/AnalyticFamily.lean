/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.PolarizedPeriodMap.ThetaCoordinates
import TauCeti.Algebra.Module.ZLattice.Summable
import TauCeti.Analysis.Complex.AppellHumbert.PoincareSeries
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.UniformLimit

/-!
# Analytic families of polarized period maps

Let `D` be PEL data of rank `n` for a CM field `E` with CM type `Φ` (`TauCeti.PELData`), and let
`P` be a finite-dimensional complex normed space of parameters, such as `ℂⁿ⁻¹`. An *analytic
family* (`TauCeti.PolarizedPeriodMap.AnalyticFamily`) consists of a nonempty connected open
domain `U ⊆ P`, a frame `g ∈ GL_n(𝔸_f)` and, for every `b ∈ P`, a complex matrix `J_b` and a
polarized period map `Y_b = (β_Y, Q_b, B_b)` for `(g, J_b)` onto a fixed space `V`
(`TauCeti.PolarizedPeriodMap`), such that

* `b ↦ Q_b w` is analytic on `U` for every `w ∈ (E ⊗ ℝ)ⁿ`;
* at `b ∈ U`, the derivative of `b ↦ Q_b` in a direction `v ≠ 0`, read on `V` through `Q_b`, is
  never complex linear;
* the matrix `β_Y` and the complex linear forms `B_b (Q_b w, ·)` do not depend on `b`;
* `Re B_b (u, u) > 0` for `u ≠ 0`.

**Analytic theta coordinates.** Fix `b₀ ∈ U` and write `Q = Q_b ∘ Q_{b₀}⁻¹`, so that `Q` carries
the lattices `Λ_S` of `Y_{b₀}` onto those of `Y_b`. Since `B_b (Q u, ·) = B_{b₀} (u, ·)` and the
Riemann forms satisfy `E_b (Q u, Q v) = E_{b₀} (u, v)` (both are the trace form on `Eⁿ`), the
Appell–Humbert data `(B_b, χ_D)` of the members, moved to `Λ_Λ` of `Y_{b₀}` by `Q`, have factors
`χ (m) exp (B_{b₀} (m, z) + B_{b₀} (m, Q m) / 2)` that are analytic in `b`. For a fixed entire
function `h`, the series `ϑ_b (z) = ∑_{l ∈ Λ_Λ(b)} e_l (z)⁻¹ h (z + l)` is a theta function of
`Y_b` whenever it converges locally uniformly. Taking for `h` the function
`exp (B₁ (u, u) / 2 + ξ u)` of the Poincaré series of `Y_{b₀}`
(`TauCeti.AppellHumbertData.poincareSeries`), with `B₁` the complex bilinear part of `B_{b₀}`, the
terms are dominated by a Gaussian uniformly for `b` near `b₀`, so `(b, z) ↦ ϑ_b (z)` is analytic,
and `ϑ_{b₀}` is a Poincaré series of `Y_{b₀}`, which does not vanish for a suitable `ξ`
(`TauCeti.AppellHumbertData.IsPositive.exists_poincareSeries_hermitianPart_ne_zero`). The theta
coordinates `θ_t = N_{a_t} ϑ_b` (`TauCeti.PolarizedPeriodMap.thetaCoord`) are then analytic in
`(b, z)`. As the theta functions of `Y_b` for `Λ_Λ` form a line, `ϑ_b` is `c (b)` times any chosen
generator, with `c (b) ≠ 0` near `b₀`.

## Main definitions

* `TauCeti.PolarizedPeriodMap.AnalyticFamily D P V`: analytic families of polarized period maps
  for `D` onto `V`, with parameters in `P`.

## Main results

* `TauCeti.PolarizedPeriodMap.AnalyticFamily.exists_analyticAt_thetaCoord`: near `b₀ ∈ U` there
  are nonzero theta functions `ϑ_b` of `Y_b` for `Λ_Λ` whose theta coordinates `θ_t (b, z)` are
  analytic in `(b, z)` at every `(b₀, z)`.

## References

* Compare `New.Variety.AnalyticFamily` and `New.Variety.AnalyticFamily.exists_analytic_thetaCoord`
  in the folder `grh` of https://github.com/lsernau/grh-lean, file
  https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Shimura/Uniformisation/BallModel.lean
  (Apache 2.0, Copyright 2026 Anthropic, PBC). There the theta coordinates of a chosen generator
  are multiplied by a factor `c (b)`; here the theta function `ϑ_b` itself is chosen, which is the
  same up to that factor. The parameter space `ℂⁿ⁻¹` is replaced by any finite-dimensional complex
  normed space, and the convergence of the series is reduced to the Gaussian decay of the
  Poincaré series of `Y_{b₀}` rather than to a separate analytic theta series.
* G. Shimura, *On analytic families of polarized abelian varieties and automorphic functions*,
  Ann. of Math. 78 (1963), 149–192.
-/

public section

noncomputable section

open Complex Filter Metric Topology IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField
open TauCeti.GlobalNumberFields
open scoped NumberField.AdeleRing Real

namespace TauCeti.PolarizedPeriodMap

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} {φ₀ : Φ}
  {n : Type*} [Fintype n] [DecidableEq n]

/-- An **analytic family** of polarized period maps for PEL data `D`, with parameters in `P`: a
nonempty connected open domain `U ⊆ P`, a frame `g` and, for every `b ∈ P`, a matrix `J_b` and a
polarized period map `Y_b = (β_Y, Q_b, B_b)` for `(g, J_b)` onto the fixed space `V`. The periods
`b ↦ Q_b w` are analytic on `U`, their derivative in a direction `v ≠ 0` is never complex linear
for the structure of `Q_b`, `β_Y` and the forms `B_b (Q_b w, ·)` do not depend on `b`, and
`Re B_b (u, u) > 0` for `u ≠ 0`. -/
structure AnalyticFamily (D : PELData E Φ φ₀ n) (P V : Type*) [NormedAddCommGroup P]
    [NormedSpace ℂ P] [NormedAddCommGroup V] [NormedSpace ℂ V] where
  /-- The domain `U` of the family. -/
  domain : Set P
  /-- The domain is open. -/
  isOpen_domain : IsOpen domain
  /-- The domain is nonempty and connected. -/
  isConnected_domain : IsConnected domain
  /-- The frame `g`, the same for all members. -/
  frame : GL n 𝔸ᶠ[E]
  /-- The matrix `J_b` of the member at `b`. -/
  reflection : P → Matrix n n ℂ
  /-- The member `Y_b` at `b`, a polarized period map for `(g, J_b)` onto `V`. -/
  torus (b : P) : PolarizedPeriodMap D frame (reflection b) V
  /-- The periods `b ↦ Q_b w` are analytic on the domain. -/
  analyticAt_periodMap : ∀ b ∈ domain, ∀ w : Φ → n → ℂ,
    AnalyticAt ℂ (fun b' ↦ (torus b').periodMap w) b
  /-- At a point of the domain, the derivative of the periods in a direction `v`, read on `V`
  through `Q_b`, is complex linear only if `v = 0`. -/
  eq_zero_of_fderiv_I_smul : ∀ b ∈ domain, ∀ v : P,
    (∀ y : V, fderiv ℂ (fun b' ↦ (torus b').periodMap ((torus b).periodMap.symm (I • y))) b v =
      I • fderiv ℂ (fun b' ↦ (torus b').periodMap ((torus b).periodMap.symm y)) b v) → v = 0
  /-- The matrix `β_Y` does not depend on `b`. -/
  formMatrix_eq (b b' : P) : (torus b).formMatrix = (torus b').formMatrix
  /-- The complex linear forms `B_b (Q_b w, ·)` do not depend on `b`. -/
  form_periodMap_eq (b b' : P) (w : Φ → n → ℂ) :
    (torus b).form ((torus b).periodMap w) = (torus b').form ((torus b').periodMap w)
  /-- The real part of `B_b (u, u)` is positive for `u ≠ 0`. -/
  re_form_self_pos (b : P) (u : V) : u ≠ 0 → 0 < ((torus b).form u u).re

namespace AnalyticFamily

variable {D : PELData E Φ φ₀ n} {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
  [NormedAddCommGroup V] [NormedSpace ℂ V] (f : AnalyticFamily D P V) (b₀ b : P)

/-! ### Comparing the members of the family -/

/-- The comparison map `Q_b ∘ Q_{b₀}⁻¹` from the member at `b₀` to the member at `b`. -/
private def comparison : V ≃ₗ[ℝ] V :=
  (f.torus b₀).periodMap.symm.trans (f.torus b).periodMap

private theorem comparison_periodMap (w : Φ → n → ℂ) :
    f.comparison b₀ b ((f.torus b₀).periodMap w) = (f.torus b).periodMap w := by
  simp [comparison]

private theorem comparison_self (u : V) : f.comparison b₀ b₀ u = u := by
  simp [comparison]

private theorem comparison_periodPoint (y : n → E) :
    f.comparison b₀ b ((f.torus b₀).periodPoint y) = (f.torus b).periodPoint y := by
  rw [periodPoint_apply, periodPoint_apply, comparison_periodMap]

private theorem form_comparison (u : V) :
    (f.torus b).form (f.comparison b₀ b u) = (f.torus b₀).form u := by
  obtain ⟨w, rfl⟩ := (f.torus b₀).periodMap.surjective u
  rw [comparison_periodMap, f.form_periodMap_eq b b₀]

private theorem scalarAction_comparison (c : E) (u : V) :
    (f.torus b).scalarAction c (f.comparison b₀ b u) =
      f.comparison b₀ b ((f.torus b₀).scalarAction c u) := by
  obtain ⟨w, rfl⟩ := (f.torus b₀).periodMap.surjective u
  rw [comparison_periodMap, scalarAction_periodMap, scalarAction_periodMap, comparison_periodMap]

/-- The Riemann forms of the members agree through the periods: on `Eⁿ` both are the trace form of
`β_Y`, which spans. -/
private theorem riemannForm_periodMap (w w' : Φ → n → ℂ) :
    (f.torus b).form.riemannForm ((f.torus b).periodMap w) ((f.torus b).periodMap w') =
      (f.torus b₀).form.riemannForm ((f.torus b₀).periodMap w) ((f.torus b₀).periodMap w') := by
  let F (c : P) : LinearMap.BilinForm ℝ (Φ → n → ℂ) :=
    (f.torus c).form.riemannForm.compl₁₂ (f.torus c).periodMap.toLinearMap
      (f.torus c).periodMap.toLinearMap
  have h : F b = F b₀ := by
    refine LinearMap.ext_on (CMType.span_range_vecEmbedding Φ) ?_
    rintro _ ⟨y, rfl⟩
    refine LinearMap.ext_on (CMType.span_range_vecEmbedding Φ) ?_
    rintro _ ⟨z, rfl⟩
    simp only [F, LinearMap.compl₁₂_apply, LinearEquiv.coe_toLinearMap,
      riemannForm_periodMap_vecEmbedding, f.formMatrix_eq b b₀]
  exact LinearMap.congr_fun₂ h w w'

private theorem riemannForm_comparison (u v : V) :
    (f.torus b).form.riemannForm (f.comparison b₀ b u) (f.comparison b₀ b v) =
      (f.torus b₀).form.riemannForm u v := by
  obtain ⟨w, rfl⟩ := (f.torus b₀).periodMap.surjective u
  obtain ⟨w', rfl⟩ := (f.torus b₀).periodMap.surjective v
  rw [comparison_periodMap, comparison_periodMap, riemannForm_periodMap]

private theorem mem_latticeOver_iff {S : AddSubgroup (n → AdeleQuotient (𝓞 E) E)} (u : V) :
    u ∈ (f.torus b₀).latticeOver S ↔ f.comparison b₀ b u ∈ (f.torus b).latticeOver S := by
  simp only [mem_latticeOver]
  refine ⟨fun ⟨y, hy, hyu⟩ ↦ ⟨y, hy, by rw [← hyu, comparison_periodPoint]⟩,
    fun ⟨y, hy, hyu⟩ ↦ ⟨y, hy, (f.comparison b₀ b).injective ?_⟩⟩
  rw [comparison_periodPoint, hyu]

/-- The comparison map as a bijection between the lattices `Λ_Λ` of the two members. -/
private def latticeEquiv :
    (f.torus b₀).latticeOver D.lagrangian ≃ (f.torus b).latticeOver D.lagrangian :=
  (f.comparison b₀ b).toEquiv.subtypeEquiv (f.mem_latticeOver_iff b₀ b)

/-- The factor of automorphy of the member at `b`, at the image of `m ∈ Λ_Λ(b₀)`, written with
the data of the member at `b₀`. -/
private theorem factor_latticeEquiv (m : (f.torus b₀).latticeOver D.lagrangian) (z : V) :
    ((f.torus b).appellHumbertData _ le_rfl).factor (f.latticeEquiv b₀ b m) z =
      ((f.torus b₀).appellHumbertData _ le_rfl).semichar m *
        exp ((f.torus b₀).form m z + (f.torus b₀).form m (f.comparison b₀ b m) / 2) := by
  have hm : ((f.latticeEquiv b₀ b m : (f.torus b).latticeOver D.lagrangian) : V) =
      f.comparison b₀ b m := rfl
  rw [AppellHumbertData.factor_def, semichar_appellHumbertData_apply,
    semichar_appellHumbertData_apply, form_appellHumbertData, hm, form_comparison,
    scalarAction_comparison, riemannForm_comparison]

end AnalyticFamily

/-! ### Series of translates -/

/-- For an Appell–Humbert datum and any function `h`, the series `∑_l e_l (z)⁻¹ h (z + l)` has the
translation law of a theta function, whether or not it converges. -/
private theorem tsum_factor_inv_mul_add {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {L : Submodule ℤ V} (A : AppellHumbertData L) (h : V → ℂ) (z : V) (l : L) :
    ∑' m : L, (A.factor m (z + l))⁻¹ * h (z + l + m) =
      A.factor l z * ∑' m : L, (A.factor m z)⁻¹ * h (z + m) := by
  have key (m : L) : (A.factor m (z + l))⁻¹ * h (z + l + m) =
      A.factor l z * ((A.factor (m + l) z)⁻¹ * h (z + ↑(m + l))) := by
    rw [A.factor_cocycle m l z, Submodule.coe_add, add_comm (m : V) l, ← add_assoc]
    field_simp [A.factor_ne_zero]
  simp only [key, tsum_mul_left]
  congr 1
  exact (Equiv.addRight l).tsum_eq fun m ↦ (A.factor m z)⁻¹ * h (z + m)

/-- The exponent of a term of the deformed Poincaré series, split into the exponent of the
Poincaré series (`TauCeti.AppellHumbertData.factor_inv_mul_exp_eq`) and a correction that is
small when `Q` is close to the identity. -/
private theorem deformedExponent_eq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {L : Submodule ℤ V} (A : AppellHumbertData L) (ξ : V →L[ℂ] ℂ) (Q : V →L[ℝ] V) (y m : V) :
    -(A.form m y + A.form m (Q m) / 2) +
        (A.complexBilinearPart (y + Q m) (y + Q m) / 2 + ξ (y + Q m)) =
      A.complexBilinearPart y y / 2 + ξ y - A.hermitianPart m y - A.hermitianPart m m / 2 + ξ m +
        (-(A.form m ((Q - 1) m) / 2) + A.complexBilinearPart y ((Q - 1) m) +
          A.complexBilinearPart m ((Q - 1) m) +
          A.complexBilinearPart ((Q - 1) m) ((Q - 1) m) / 2 + ξ ((Q - 1) m)) := by
  have hQ : Q m = m + (Q - 1) m := by simp
  rw [hQ]
  simp only [map_add, _root_.add_apply, AppellHumbertData.hermitianPart_apply,
    A.complexBilinearPart_comm m y, A.complexBilinearPart_comm ((Q - 1) m) y,
    A.complexBilinearPart_comm ((Q - 1) m) m]
  ring

/-- The correction of `deformedExponent_eq` is bounded by `δ (M t² + A t)`, `t = ‖m‖`, when
`‖Q - 1‖ ≤ δ ≤ 1` and `‖y‖ ≤ R`. -/
private theorem norm_correction_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {L : Submodule ℤ V} (A : AppellHumbertData L) (ξ : V →L[ℂ] ℂ) {Q : V →L[ℝ] V} {δ R : ℝ}
    (hδ : δ ≤ 1) (hQ : ‖Q - 1‖ ≤ δ) {y : V} (hy : ‖y‖ ≤ R) (m : V) :
    ‖-(A.form m ((Q - 1) m) / 2) + A.complexBilinearPart y ((Q - 1) m) +
        A.complexBilinearPart m ((Q - 1) m) +
        A.complexBilinearPart ((Q - 1) m) ((Q - 1) m) / 2 + ξ ((Q - 1) m)‖ ≤
      δ * ((‖A.form‖ + 2 * ‖A.complexBilinearPart‖) * ‖m‖ ^ 2 +
        (‖A.complexBilinearPart‖ * R + ‖ξ‖) * ‖m‖) := by
  set d := (Q - 1) m
  have hd : ‖d‖ ≤ δ * ‖m‖ := (Q - 1).le_opNorm m |>.trans (by gcongr)
  have h0 : 0 ≤ δ := (norm_nonneg _).trans hQ
  have hB := norm_nonneg A.form
  have hB₁ := norm_nonneg A.complexBilinearPart
  have hξ := norm_nonneg ξ
  have hm := norm_nonneg m
  have hdd : ‖d‖ * ‖d‖ ≤ δ * ‖m‖ ^ 2 := calc
    ‖d‖ * ‖d‖ ≤ (δ * ‖m‖) * (δ * ‖m‖) := mul_le_mul hd hd (norm_nonneg _) (by positivity)
    _ = δ * δ * ‖m‖ ^ 2 := by ring
    _ ≤ 1 * δ * ‖m‖ ^ 2 := by gcongr
    _ = δ * ‖m‖ ^ 2 := by ring
  have e1 : ‖A.form m d‖ ≤ δ * ‖A.form‖ * ‖m‖ ^ 2 :=
    ((A.form m).le_opNorm d).trans <| (mul_le_mul_of_nonneg_right (A.form.le_opNorm m)
      (norm_nonneg _)).trans (by nlinarith [mul_le_mul_of_nonneg_left hd (mul_nonneg hB hm)])
  have e2 : ‖A.complexBilinearPart y d‖ ≤ δ * (‖A.complexBilinearPart‖ * R) * ‖m‖ :=
    (A.complexBilinearPart.le_opNorm₂ y d).trans (by
      nlinarith [mul_le_mul_of_nonneg_left hd (mul_nonneg hB₁ (norm_nonneg y)),
        mul_le_mul_of_nonneg_left hy (mul_nonneg hB₁ (mul_nonneg h0 hm))])
  have e3 : ‖A.complexBilinearPart m d‖ ≤ δ * ‖A.complexBilinearPart‖ * ‖m‖ ^ 2 :=
    (A.complexBilinearPart.le_opNorm₂ m d).trans
      (by nlinarith [mul_le_mul_of_nonneg_left hd (mul_nonneg hB₁ hm)])
  have e4 : ‖A.complexBilinearPart d d‖ ≤ δ * ‖A.complexBilinearPart‖ * ‖m‖ ^ 2 :=
    (A.complexBilinearPart.le_opNorm₂ d d).trans
      (by nlinarith [mul_le_mul_of_nonneg_left hdd hB₁])
  have e5 : ‖ξ d‖ ≤ δ * ‖ξ‖ * ‖m‖ :=
    (ξ.le_opNorm d).trans (by nlinarith [mul_le_mul_of_nonneg_left hd hξ])
  refine (norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le
    (le_refl _) le_rfl) le_rfl) le_rfl) le_rfl).trans ?_
  simp only [norm_neg, norm_div, RCLike.norm_ofNat]
  nlinarith [mul_nonneg (mul_nonneg h0 hB) (sq_nonneg ‖m‖),
    mul_nonneg (mul_nonneg h0 hB₁) (sq_nonneg ‖m‖)]

/-- For `c > 0` and `M ≥ 0` some `δ ∈ (0, 1]` has `δ M ≤ c`. -/
private theorem exists_le_one_mul_le {c M : ℝ} (hc : 0 < c) (hM : 0 ≤ M) :
    ∃ δ : ℝ, δ ≤ 1 ∧ 0 < δ ∧ δ * M ≤ c := by
  refine ⟨min 1 (c / (M + 1)), min_le_left _ _, lt_min one_pos (by positivity), ?_⟩
  have h0 := (lt_min one_pos (by positivity : 0 < c / (M + 1))).le
  have h := min_le_right 1 (c / (M + 1))
  rw [le_div_iff₀ (by positivity)] at h
  nlinarith

/-- **Gaussian bound for the deformed Poincaré series.** For a positive datum there are `c, δ > 0`
such that, for every `R`, the terms `χ (m)⁻¹ exp (-(B (m, y) + B (m, Q m) / 2) +
B₁ (y + Q m, y + Q m) / 2 + ξ (y + Q m))` are at most `K exp (-c ‖m‖²)` for all `Q` with
`‖Q - 1‖ ≤ δ` and all `‖y‖ ≤ R`. -/
private theorem exists_norm_deformedTerm_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {L : Submodule ℤ V} {A : AppellHumbertData L} (hA : A.IsPositive)
    (ξ : V →L[ℂ] ℂ) :
    ∃ c > 0, ∃ δ > 0, ∀ R : ℝ, ∃ K : ℝ, ∀ Q : V →L[ℝ] V, ‖Q - 1‖ ≤ δ → ∀ y : V, ‖y‖ ≤ R →
      ∀ m : L, ‖(A.semichar m : ℂ)⁻¹ * exp (-(A.form m y + A.form m (Q m) / 2) +
        (A.complexBilinearPart (y + Q m) (y + Q m) / 2 + ξ (y + Q m)))‖ ≤
          K * Real.exp (-c * ‖(m : V)‖ ^ 2) := by
  obtain ⟨c₀, hc₀, hle⟩ := hA.exists_pos_mul_sq_le
  obtain ⟨δ, hδ1, hδ, hδM⟩ := exists_le_one_mul_le (by positivity : 0 < π * c₀ / 4)
    (by positivity : 0 ≤ ‖A.form‖ + 2 * ‖A.complexBilinearPart‖)
  refine ⟨π * c₀ / 8, by positivity, δ, hδ, fun R ↦ ?_⟩
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = (‖A.hermitianPart‖ + ‖A.complexBilinearPart‖) * R + 2 * ‖ξ‖ :=
    ⟨_, rfl⟩
  refine ⟨Real.exp (‖A.complexBilinearPart‖ * R ^ 2 / 2 + ‖ξ‖ * R + 2 * a ^ 2 / (π * c₀)),
    fun Q hQ y hy m ↦ ?_⟩
  have hR : 0 ≤ R := (norm_nonneg y).trans hy
  have ht := norm_nonneg (m : V)
  rw [norm_mul, norm_inv, Circle.norm_coe, inv_one, one_mul, norm_exp, ← Real.exp_add,
    deformedExponent_eq]
  refine Real.exp_le_exp.mpr ?_
  have hcorr := (re_le_norm _).trans (norm_correction_le A ξ hδ1 hQ hy m)
  simp only [add_re, sub_re, neg_re, div_ofNat_re] at hcorr ⊢
  have h1 : (A.complexBilinearPart y y).re ≤ ‖A.complexBilinearPart‖ * R ^ 2 :=
    ((re_le_norm _).trans (A.complexBilinearPart.le_opNorm₂ y y)).trans (by
      nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul hy hy (norm_nonneg _) hR)
        (norm_nonneg A.complexBilinearPart)])
  have h2 : (ξ y).re ≤ ‖ξ‖ * R := ((re_le_norm _).trans (ξ.le_opNorm y)).trans
    (mul_le_mul_of_nonneg_left hy (norm_nonneg _))
  have h3 : -(A.hermitianPart m y).re ≤ ‖A.hermitianPart‖ * R * ‖(m : V)‖ := by
    have := (neg_le_abs _).trans ((abs_re_le_norm _).trans (((A.hermitianPart m).le_opNorm y).trans
      (mul_le_mul_of_nonneg_right (A.hermitianPart.le_opNorm m) (norm_nonneg _))))
    nlinarith [mul_le_mul_of_nonneg_left hy (mul_nonneg (norm_nonneg A.hermitianPart) ht)]
  have h4 : (ξ m).re ≤ ‖ξ‖ * ‖(m : V)‖ := (re_le_norm _).trans (ξ.le_opNorm _)
  have h5 : π * c₀ * ‖(m : V)‖ ^ 2 ≤ (A.hermitianPart m m).re := by
    rw [AppellHumbertData.re_hermitianPart_self]
    nlinarith [hle m, Real.pi_pos]
  have h6 : a * ‖(m : V)‖ ≤ π * c₀ / 8 * ‖(m : V)‖ ^ 2 + 2 * a ^ 2 / (π * c₀) := by
    have : 0 ≤ (π * c₀ / 8 * ‖(m : V)‖ - a / 2) ^ 2 / (π * c₀ / 8) := by positivity
    field_simp at this ⊢
    nlinarith [sq_nonneg (π * c₀ / 8 * ‖(m : V)‖ - a / 2)]
  have hc : δ * ((‖A.form‖ + 2 * ‖A.complexBilinearPart‖) * ‖(m : V)‖ ^ 2 +
      (‖A.complexBilinearPart‖ * R + ‖ξ‖) * ‖(m : V)‖) ≤
        π * c₀ / 4 * ‖(m : V)‖ ^ 2 + (‖A.complexBilinearPart‖ * R + ‖ξ‖) * ‖(m : V)‖ := by
    have e1 := mul_le_mul_of_nonneg_right hδM (sq_nonneg ‖(m : V)‖)
    have e2 := mul_le_of_le_one_left (by positivity :
      0 ≤ (‖A.complexBilinearPart‖ * R + ‖ξ‖) * ‖(m : V)‖) hδ1
    nlinarith
  have ha' : a * ‖(m : V)‖ =
      (‖A.hermitianPart‖ + ‖A.complexBilinearPart‖) * R * ‖(m : V)‖ + 2 * ‖ξ‖ * ‖(m : V)‖ := by
    rw [ha]; ring
  nlinarith

namespace AnalyticFamily

variable {D : PELData E Φ φ₀ n} {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
  [NormedAddCommGroup V] [NormedSpace ℂ V] (f : AnalyticFamily D P V) (b₀ : P)

/-! ### The deformed Poincaré series -/

/-- The term at `m ∈ Λ_Λ(b₀)` of the deformed Poincaré series of the member at `b`, written with
the data of the member at `b₀` and the comparison map. -/
private def deformedTerm (ξ : V →L[ℂ] ℂ) (b : P) (y : V)
    (m : (f.torus b₀).latticeOver D.lagrangian) : ℂ :=
  (((f.torus b₀).appellHumbertData _ le_rfl).semichar m : ℂ)⁻¹ *
    exp (-((f.torus b₀).form m y + (f.torus b₀).form m (f.comparison b₀ b m) / 2) +
      (((f.torus b₀).appellHumbertData _ le_rfl).complexBilinearPart
        (y + f.comparison b₀ b m) (y + f.comparison b₀ b m) / 2 + ξ (y + f.comparison b₀ b m)))

/-- The deformed Poincaré series `ϑ_b (y)`. -/
private def deformedSeries (ξ : V →L[ℂ] ℂ) (b : P) (y : V) : ℂ :=
  ∑' m, f.deformedTerm b₀ ξ b y m

/-- The deformed Poincaré series is the series `∑_l e_l (y)⁻¹ h (y + l)` over `Λ_Λ(b)` for the
datum of the member at `b`. -/
private theorem deformedSeries_eq_tsum (ξ : V →L[ℂ] ℂ) (b : P) (y : V) :
    f.deformedSeries b₀ ξ b y = ∑' l : (f.torus b).latticeOver D.lagrangian,
      (((f.torus b).appellHumbertData _ le_rfl).factor l y)⁻¹ *
        exp (((f.torus b₀).appellHumbertData _ le_rfl).complexBilinearPart (y + l) (y + l) / 2 +
          ξ (y + l)) := by
  rw [deformedSeries, ← (f.latticeEquiv b₀ b).tsum_eq]
  refine tsum_congr fun m ↦ ?_
  rw [factor_latticeEquiv, mul_inv, ← exp_neg, mul_assoc, ← exp_add, deformedTerm]
  rfl

/-- At `b₀` the deformed Poincaré series is the Poincaré series of the member at `b₀`. -/
private theorem deformedSeries_self (ξ : V →L[ℂ] ℂ) :
    f.deformedSeries b₀ ξ b₀ = ((f.torus b₀).appellHumbertData _ le_rfl).poincareSeries ξ := by
  funext y
  rw [deformedSeries, AppellHumbertData.poincareSeries_def]
  refine tsum_congr fun m ↦ ?_
  rw [deformedTerm, comparison_self, AppellHumbertData.factor_def, form_appellHumbertData,
    mul_inv, ← exp_neg, mul_assoc, ← exp_add]

/-- The comparison map as a continuous real linear map. -/
private def comparisonCLM (b : P) : V →L[ℝ] V :=
  have := (f.torus b₀).finiteDimensional
  LinearMap.toContinuousLinearMap (f.comparison b₀ b).toLinearMap

private theorem comparisonCLM_apply (b : P) (u : V) :
    f.comparisonCLM b₀ b u = f.comparison b₀ b u :=
  rfl

private theorem analyticAt_comparison {b : P} (hb : b ∈ f.domain) (u : V) :
    AnalyticAt ℂ (fun b' ↦ f.comparison b₀ b' u) b :=
  f.analyticAt_periodMap b hb _

private theorem differentiableAt_deformedTerm (ξ : V →L[ℂ] ℂ) {b : P} (hb : b ∈ f.domain) (y : V)
    (m : (f.torus b₀).latticeOver D.lagrangian) :
    DifferentiableAt ℂ (fun p : P × V ↦ f.deformedTerm b₀ ξ p.1 p.2 m) (b, y) := by
  have hQ : DifferentiableAt ℂ (fun p : P × V ↦ f.comparison b₀ p.1 m) (b, y) :=
    DifferentiableAt.comp (g := fun b' ↦ f.comparison b₀ b' m) (b, y)
      (f.analyticAt_comparison b₀ hb m).differentiableAt differentiableAt_fst
  unfold deformedTerm
  fun_prop

/-- **Analyticity of the deformed Poincaré series**: on a neighbourhood `U` of `b₀`, the series
`(b, y) ↦ ϑ_b (y)` is analytic at every `(b, y)`. -/
private theorem exists_analyticAt_deformedSeries [FiniteDimensional ℂ P] (hb₀ : b₀ ∈ f.domain)
    (ξ : V →L[ℂ] ℂ) : ∃ U ∈ 𝓝 b₀, ∀ b ∈ U, ∀ y : V,
      AnalyticAt ℂ (fun p : P × V ↦ f.deformedSeries b₀ ξ p.1 p.2) (b, y) := by
  have := (f.torus b₀).finiteDimensional
  have := (f.torus b₀).discreteTopology_latticeOver D.lagrangian_le_dualTorsion
  obtain ⟨c, hc, δ, hδ, hK⟩ :=
    exists_norm_deformedTerm_le ((f.torus b₀).isPositive_appellHumbertData le_rfl) ξ
  have hcont : ContinuousOn (f.comparisonCLM b₀) f.domain :=
    continuousOn_clm_apply.mpr fun u b hb ↦
      (f.analyticAt_comparison b₀ hb u).continuousAt.continuousWithinAt
  set U := f.domain ∩ f.comparisonCLM b₀ ⁻¹' ball 1 δ
  have hU : IsOpen U := hcont.isOpen_inter_preimage f.isOpen_domain isOpen_ball
  have hb₀U : b₀ ∈ U := ⟨hb₀, by
    have : f.comparisonCLM b₀ b₀ = 1 := by ext u; exact f.comparison_self b₀ u
    simp [this, hδ]⟩
  refine ⟨U, hU.mem_nhds hb₀U, fun b hb y ↦ ?_⟩
  obtain ⟨K, hK⟩ := hK (‖y‖ + 1)
  set W := U ×ˢ ball (0 : V) (‖y‖ + 1)
  have hW : IsOpen W := hU.prod isOpen_ball
  have hu : Summable fun m : (f.torus b₀).latticeOver D.lagrangian ↦
      K * Real.exp (-c * ‖(m : V)‖ ^ 2) := by
    have h := ZLattice.summable_exp_neg_mul_norm_add_sq
      ((f.torus b₀).latticeOver D.lagrangian) hc (0 : V)
    simp only [zero_add] at h
    exact h.mul_left K
  have htend := tendstoUniformlyOn_tsum hu (s := W)
    (f := fun m (p : P × V) ↦ f.deformedTerm b₀ ξ p.1 p.2 m) fun m p hp ↦ by
      rw [deformedTerm]
      simpa only [form_appellHumbertData, comparisonCLM_apply] using
        hK (f.comparisonCLM b₀ p.1) (mem_ball_iff_norm.mp hp.1.2).le p.2
          (mem_ball_zero_iff.mp hp.2).le m
  have hdiff : DifferentiableOn ℂ (fun p : P × V ↦ f.deformedSeries b₀ ξ p.1 p.2) W :=
    htend.differentiableOn (.of_forall fun s ↦ DifferentiableOn.fun_sum fun m _ p hp ↦
      (f.differentiableAt_deformedTerm b₀ ξ hp.1.1 p.2 m).differentiableWithinAt) hW
  exact hdiff.analyticAt_of_finiteDimensional (hW.mem_nhds ⟨hb, by simp⟩)

/-! ### Analytic theta coordinates -/

/-- The theta coordinate of the member at `b`, written with the data of the member at `b₀`: a
constant times `exp (-(B_{b₀} (a, z) + B_{b₀} (a, Q a) / 2)) ϑ (z + Q a)`, for `a` the point over
`t` of the member at `b₀`, if `ϑ` is a theta function of the member at `b` for `Λ_Λ`. -/
private theorem thetaCoord_eq {b : P} {ϑ : V → ℂ}
    (hϑ : ϑ ∈ ((f.torus b).appellHumbertData _ le_rfl).thetaSpace) (t : D.dualTorsion) (z : V) :
    (f.torus b).thetaCoord ϑ t z =
      (Circle.exp (π * (f.torus b₀).form.riemannForm ((f.torus b₀).liftPoint t)
        ((f.torus b₀).scalarAction (algebraMap (𝓞 E) E D.rescaledBeta)
          ((f.torus b₀).liftPoint t))) : ℂ)⁻¹ *
        (exp (-((f.torus b₀).form ((f.torus b₀).liftPoint t) z +
          (f.torus b₀).form ((f.torus b₀).liftPoint t)
            (f.comparison b₀ b ((f.torus b₀).liftPoint t)) / 2)) *
          ϑ (z + f.comparison b₀ b ((f.torus b₀).liftPoint t))) := by
  obtain ⟨y, hy, hya⟩ := (f.torus b₀).exists_periodPoint_eq_liftPoint t
  rw [thetaCoord_eq_normalizedTranslate (thetaSpace_appellHumbertData_le le_rfl
    ((f.torus b).latticeOver_mono bot_le) hϑ) hy, ← hya, ← comparison_periodPoint,
    AppellHumbertData.normalizedTranslate_apply, Pi.smul_apply, smul_eq_mul,
    AppellHumbertData.twistedTranslate_apply, riemannForm_appellHumbertData,
    form_appellHumbertData, form_comparison, scalarAction_comparison, riemannForm_comparison]

/-- If `(b, y) ↦ ϑ_b (y)` is analytic at every `(b₀, y)` and `ϑ_b` is a theta function of the
member at `b` for `Λ_Λ` for `b` near `b₀`, then the theta coordinates `(b, z) ↦ θ_t (b, z)` of the
`ϑ_b` are analytic at every `(b₀, z)`. -/
private theorem analyticAt_thetaCoord_of_analyticAt (hb₀ : b₀ ∈ f.domain) {ϑ : P → V → ℂ}
    (hϑ : ∀ y : V, AnalyticAt ℂ (fun p : P × V ↦ ϑ p.1 p.2) (b₀, y))
    (hmem : ∀ᶠ b in 𝓝 b₀, ϑ b ∈ ((f.torus b).appellHumbertData _ le_rfl).thetaSpace)
    (t : D.dualTorsion) (z : V) :
    AnalyticAt ℂ (fun p : P × V ↦ (f.torus p.1).thetaCoord (ϑ p.1) t p.2) (b₀, z) := by
  have ha := f.analyticAt_comparison b₀ hb₀ ((f.torus b₀).liftPoint t)
  have hg : AnalyticAt ℂ (fun p : P × V ↦
      (p.1, p.2 + f.comparison b₀ p.1 ((f.torus b₀).liftPoint t))) (b₀, z) :=
    analyticAt_fst.prod (analyticAt_snd.add (ha.comp_of_eq analyticAt_fst rfl))
  have hshift : AnalyticAt ℂ (fun p : P × V ↦ ϑ p.1
      (p.2 + f.comparison b₀ p.1 ((f.torus b₀).liftPoint t))) (b₀, z) :=
    (hϑ (z + (f.torus b₀).liftPoint t)).comp_of_eq hg (by simp [comparison_self])
  set a := (f.torus b₀).liftPoint t
  set C : ℂ := (Circle.exp (π * (f.torus b₀).form.riemannForm a
    ((f.torus b₀).scalarAction (algebraMap (𝓞 E) E D.rescaledBeta) a)) : ℂ)⁻¹
  have hexp : AnalyticAt ℂ (fun p : P × V ↦ exp (-((f.torus b₀).form a p.2 +
      (f.torus b₀).form a (f.comparison b₀ p.1 a) / 2))) (b₀, z) :=
    (((((f.torus b₀).form a).analyticAt _).comp analyticAt_snd).add
      ((((f.torus b₀).form a).analyticAt _).comp
        (ha.comp_of_eq analyticAt_fst rfl)).div_const).neg.cexp
  refine AnalyticAt.congr (f := fun p : P × V ↦ C * (exp (-((f.torus b₀).form a p.2 +
      (f.torus b₀).form a (f.comparison b₀ p.1 a) / 2)) * ϑ p.1 (p.2 + f.comparison b₀ p.1 a)))
    (analyticAt_const.mul (hexp.mul hshift)) ?_
  filter_upwards [(continuous_fst.tendsto (b₀, z)).eventually hmem] with p hp
  exact (f.thetaCoord_eq b₀ hp t p.2).symm

/-- **Analytic theta coordinates** (roadmap §5.5 (a)). For an analytic family and `b₀` in its
domain, there are theta functions `ϑ_b` of the members `Y_b` for `Λ_Λ`, nonzero for `b` near `b₀`,
whose theta coordinates `(b, z) ↦ θ_t (b, z)` are analytic at `(b₀, z)` for every `t ∈ T` and
every `z`. As the theta functions of `Y_b` for `Λ_Λ` form a line
(`TauCeti.PolarizedPeriodMap.finrank_thetaSpace_appellHumbertData_lagrangian`), `ϑ_b` is a
nonzero multiple `c (b)` of any chosen generator, so the projective point `(θ_t (b, z))_t` is that
of the generator. -/
theorem exists_analyticAt_thetaCoord [FiniteDimensional ℂ P] {b₀ : P} (hb₀ : b₀ ∈ f.domain) :
    ∃ ϑ : P → V → ℂ,
      (∀ᶠ b in 𝓝 b₀, ϑ b ∈ ((f.torus b).appellHumbertData _ le_rfl).thetaSpace ∧ ϑ b ≠ 0) ∧
      ∀ (t : D.dualTorsion) (z : V),
        AnalyticAt ℂ (fun p : P × V ↦ (f.torus p.1).thetaCoord (ϑ p.1) t p.2) (b₀, z) := by
  have := (f.torus b₀).finiteDimensional
  have := (f.torus b₀).discreteTopology_latticeOver D.lagrangian_le_dualTorsion
  have := (f.torus b₀).isZLattice_latticeOver D.lagrangian_le_dualTorsion
  set A := (f.torus b₀).appellHumbertData _ le_rfl
  obtain ⟨y₀, hy₀⟩ :=
    ((f.torus b₀).isPositive_appellHumbertData le_rfl).exists_poincareSeries_hermitianPart_ne_zero
  obtain ⟨U, hU, hϑ⟩ := f.exists_analyticAt_deformedSeries b₀ hb₀ (A.hermitianPart y₀)
  set ϑ := f.deformedSeries b₀ (A.hermitianPart y₀)
  have hslice {b : P} (hb : b ∈ U) (y : V) : AnalyticAt ℂ (ϑ b) y :=
    (hϑ b hb y).comp₂ analyticAt_const analyticAt_id
  have hne : ∀ᶠ b in 𝓝 b₀, ϑ b y₀ ≠ 0 := by
    refine ((hϑ b₀ (mem_of_mem_nhds hU) y₀).comp₂ analyticAt_id analyticAt_const).continuousAt
      |>.eventually_ne ?_
    simpa [ϑ, deformedSeries_self] using hy₀
  have hmem : ∀ᶠ b in 𝓝 b₀,
      ϑ b ∈ ((f.torus b).appellHumbertData _ le_rfl).thetaSpace ∧ ϑ b ≠ 0 := by
    filter_upwards [hU, hne] with b hb hb'
    refine ⟨(AppellHumbertData.mem_thetaSpace_iff _).mpr ⟨fun y ↦ (hslice hb y).differentiableAt,
      fun l y ↦ ?_⟩, fun h ↦ hb' (congrFun h y₀)⟩
    simp only [ϑ, deformedSeries_eq_tsum]
    exact tsum_factor_inv_mul_add _
      (fun u ↦ exp (A.complexBilinearPart u u / 2 + A.hermitianPart y₀ u)) y l
  exact ⟨ϑ, hmem, fun t z ↦ f.analyticAt_thetaCoord_of_analyticAt b₀ hb₀
    (hϑ b₀ (mem_of_mem_nhds hU)) (hmem.mono fun _ h ↦ h.1) t z⟩

end AnalyticFamily

end TauCeti.PolarizedPeriodMap
