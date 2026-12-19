/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.FlatBoundary
import TauCeti.Analysis.InnerProductSpace.HalfSpace
import TauCeti.Analysis.PDE.Ellipticity.Extension
import TauCeti.Analysis.PDE.Ellipticity.Regularity
import TauCeti.Analysis.PDE.EnergyForm.Restriction
import TauCeti.Analysis.PDE.EnergyForm.Sobolev
import TauCeti.Analysis.Sobolev.W1p.Localization
import TauCeti.Topology.Algebra.Support

/-!
# Quantitative second-order regularity at a flat boundary

This file proves the local `H²` estimate at a flat boundary
(`TauCeti.PDE.exists_lowerOrder_eq_restrictL_and_norm_le_of_mapsTo`, with the half-space case
`TauCeti.PDE.exists_lowerOrder_eq_restrictL_and_norm_le_of_halfSpace`). Let `Ω` agree inside an
open `U` with an open set `H` invariant under translations orthogonal to a vector `ν`, such as a
half-space, and let `V` be compactly contained in `U`. For fixed ellipticity constants and a
fixed Lipschitz bound, one constant `C` bounds the second-order norm of every weak solution of
`-div(a ∇u) = f` with zero trace on the flat part on `Ω ∩ V` by `C (‖f‖_{L²(Ω)} + ‖u‖_{H¹(Ω)})`,
uniformly over the coefficients, forcing and solution. Dividing the coefficient and the forcing
by `λ` normalizes the estimate: with `Λ ≤ ratio · λ` and `K ≤ M λ`, the bound is
`C (‖f‖_{L²(Ω)} / λ + ‖u‖_{H¹(Ω)})` with `C` independent of `λ`
(`TauCeti.PDE.exists_lowerOrder_eq_restrictL_and_norm_le_of_mapsTo_of_le_mul` and
`TauCeti.PDE.exists_lowerOrder_eq_restrictL_and_norm_le_of_halfSpace_of_le_mul`).

The input is the whole-domain bound
`TauCeti.PDE.UniformlyEllipticOn.exists_lowerOrder_eq_and_norm_le_of_mapsTo` from
`Regularity/HalfSpace/Basic.lean`. First extend the coefficients to `H` with a fixed cutoff, by
`TauCeti.PDE.exists_bounded_lipschitzWith_extension_of_cutoff`. A second fixed cutoff takes the
solution to `H`, with its forcing bounded by the norms of the original forcing and solution.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., §6.3.2, Theorem 4.
* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorem 8.12.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Set TopologicalSpace
open scoped ContDiff Gradient InnerProductSpace NNReal

namespace TauCeti.PDE

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {mu : Measure (EuclideanSpace ℝ ι)}
  [mu.IsAddHaarMeasure] {Omega H V : Opens (EuclideanSpace ℝ ι)}
  {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam c₀ : ℝ} {K : ℝ≥0}
  {ν : EuclideanSpace ℝ ι}

omit [DecidableEq ι] in
private theorem norm_le_localizedForcing_of_ae_eq_indicator {M N : ℝ} {L : ℝ≥0}
    (hΩH : Omega ≤ H) (hM : ∀ x, ‖matrixBilinearForm (a x)‖ ≤ M)
    (hK : LipschitzWith K (fun x => matrixBilinearForm (a x)))
    {ψ : EuclideanSpace ℝ ι → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψN : ∀ x, |ψ x| ≤ N)
    (hgradN : ∀ x, ‖∇ ψ x‖ ≤ N) (hL : LipschitzWith L (∇ ψ))
    {f : Lp ℝ 2 (mu.restrict Omega)} {u : W1p mu Omega 2} {g : Lp ℝ 2 (mu.restrict H)}
    (hg : ∀ᵐ x ∂mu.restrict H, g x = (Omega : Set (EuclideanSpace ℝ ι)).indicator
      (localizedForcing a ψ f u) x) :
    ‖g‖ ≤ N * ‖f‖ + (2 * (M * N) + Fintype.card ι * (K * N + M * L)) * ‖u‖ := by
  have hD := norm_divMatrixGradient_le hM hK hgradN fun x y => by
    simpa only [dist_eq_norm] using hL.dist_le_mul x y
  have hN₀ := (abs_nonneg _).trans (hψN 0)
  have hM₀ := (norm_nonneg (matrixBilinearForm (a 0))).trans (hM 0)
  refine (norm_le_of_ae_eq_indicator_localizedForcing hΩH hM hK.continuous hψ hψN hgradN hD
    hg).trans ?_
  -- Split the coefficient of `‖u‖` so that the two sides have the same shape for `gcongr`.
  rw [add_mul, ← add_assoc]
  gcongr
  · exact W1p.norm_gradient_le u
  · exact W1p.norm_value_le u

private theorem exists_norm_le_cutoff_restrictL_of_mapsTo (hν : ν ≠ 0)
    (hH : ∀ τ, ⟪τ, ν⟫_ℝ = 0 → ∀ t : ℝ, MapsTo (· + t • τ) H H) (hΩH : Omega ≤ H) (hVΩ : V ≤ Omega)
    {ψ : EuclideanSpace ℝ ι → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψV : EqOn ψ 1 V) (hψs : tsupport ψ ∩ H ⊆ (Omega : Set (EuclideanSpace ℝ ι)))
    {N : ℝ} (hN : 0 ≤ N) (hψN : ∀ x, |ψ x| ≤ N) (hgradN : ∀ x, ‖∇ ψ x‖ ≤ N)
    (lam Lam M : ℝ) (K : ℝ≥0) (hlam : 0 < lam) (hLam : lam ≤ Lam) (hM₀ : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ},
      UniformlyEllipticOn H a lam Lam →
      (∀ x, ‖matrixBilinearForm (a x)‖ ≤ M) →
      LipschitzWith K (fun x => matrixBilinearForm (a x)) →
      ∀ {f : Lp ℝ 2 (mu.restrict Omega)} {u : W1p mu Omega 2},
        (∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 u (v : W1p mu Omega 2) =
          ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu) →
        W1p.contDiffSMul ψ hψ hN (fun x _ => hψN x) (fun x _ => hgradN x) u ∈
          w1p0Submodule mu Omega 2 →
        ∃ W : Wkp mu V 2 2, Wkp.lowerOrder 1 W = W1p.restrictL hVΩ u ∧
          ‖W‖ ≤ C * (‖f‖ + ‖u‖) := by
  obtain ⟨L, hL⟩ := (hψ.gradient_right (m := 1) (by simp)).lipschitzWith_of_hasCompactSupport
    hψc.gradient (by simp)
  let A : ℝ := (Fintype.card ι : ℝ) ^ 2 * (Fintype.card ι + 2) ^ 2 * (1 + Lam / lam) / lam
  let B : ℝ := 2 * (M * N) + Fintype.card ι * (K * N + M * L)
  have hLam₀ : 0 ≤ Lam := hlam.le.trans hLam
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨2 * N + A * (N + B + K * (2 * N)), by positivity, ?_⟩
  intro a ha hM hK f u hu hmem
  -- The cutoff solution `ψ u`, extended by zero, is a weak solution `w` on `H` with forcing `g`.
  obtain ⟨w, g, hw, hg, hwv, -⟩ :=
    exists_isWeakSolutionDirichlet_extendByZeroL_contDiffSMul_of_mem hM hK hΩH hu hψ hψc
      hψs hN _ _ hmem
  have hwle : ‖w‖ ≤ 2 * N * ‖u‖ := norm_coe_le_of_value_ae_eq_indicator hΩH hψ hN _ _ hmem hwv
  have hgle : ‖g‖ ≤ N * ‖f‖ + B * ‖u‖ :=
    norm_le_localizedForcing_of_ae_eq_indicator hΩH hM hK hψ hψN hgradN hL hg
  -- The whole-domain estimate on `H` gives `U` with `‖U‖ ≤ ‖w‖ + A (‖g‖ + K ‖w‖)`.
  obtain ⟨U, hU, hUle⟩ := ha.exists_lowerOrder_eq_and_norm_le_of_mapsTo hν hH
    hK.lipschitzOnWith hw
  have hVH := hVΩ.trans hΩH
  -- Restrict `U` to `V`, where `ψ = 1`, so that its lower-order part is `u`.
  refine ⟨Wkp.restrictL hVH 2 U, ?_, (Wkp.norm_restrictL_le hVH 2 U).trans ?_⟩
  · rw [Wkp.lowerOrder_restrictL hVH 1 U, hU]
    rw [Wkp.restrictL_one]
    refine W1p.ext_value (Lp.ext ?_)
    filter_upwards [W1p.value_restrictL_ae hVH (w : W1p mu H 2),
      W1p.value_restrictL_ae hVΩ u,
      ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hVH) hwv,
      ae_restrict_mem V.isOpen.measurableSet] with x h₁ h₂ h₃ hx
    refine h₁.trans (h₃.trans ?_)
    rw [indicator_of_mem (hVΩ hx), hψV hx, Pi.one_apply, one_mul]
    exact h₂.symm
  · have hUle' : ‖U‖ ≤ ‖w‖ + A * (‖g‖ + K * ‖w‖) := by
      convert hUle using 1
      simp only [A]
      ring
    calc ‖U‖ ≤ ‖w‖ + A * (‖g‖ + K * ‖w‖) := hUle'
      _ ≤ 2 * N * ‖u‖ + A * ((N * ‖f‖ + B * ‖u‖) + K * (2 * N * ‖u‖)) := by gcongr
      _ = A * N * ‖f‖ + (2 * N + A * (B + K * (2 * N))) * ‖u‖ := by ring
      _ ≤ (2 * N + A * (N + B + K * (2 * N))) * (‖f‖ + ‖u‖) := by
        -- The constant dominates the coefficient `A N` of `‖f‖` and the coefficient of `‖u‖`.
        have h₁ : 0 ≤ (2 * N + A * (B + K * (2 * N))) * ‖f‖ :=
          mul_nonneg (add_nonneg (by positivity) (mul_nonneg hA (add_nonneg hB (by positivity))))
            (norm_nonneg f)
        have h₂ : 0 ≤ A * N * ‖u‖ := mul_nonneg (mul_nonneg hA hN) (norm_nonneg u)
        linarith

/-- **The local `H²` estimate near a tangentially invariant boundary.** Inside `U`, the
open set `Ω` agrees with an open set `H` invariant under translations orthogonal to `ν`. Fix
ellipticity constants `λ, Λ`, a Lipschitz bound `K` for the principal coefficient and a smaller
open set `V` compactly contained in `U`. One constant applies to all fields with these bounds
and all solutions of
`-div(a ∇u) = f` having zero trace on the flat part, expressed by compactly supported cutoffs
in `U`. The restriction to `Ω ∩ V` has second-order Sobolev norm bounded by
`C (‖f‖_{L²(Ω)} + ‖u‖_{H¹(Ω)})`. For a half-space, concentric balls of radii `r < R` give the
estimate on the smaller half-ball up to the flat boundary. -/
theorem exists_lowerOrder_eq_restrictL_and_norm_le_of_mapsTo {U : Opens (EuclideanSpace ℝ ι)}
    (hν : ν ≠ 0) (hH : ∀ τ, ⟪τ, ν⟫_ℝ = 0 → ∀ t : ℝ, MapsTo (· + t • τ) H H)
    (hΩU : (Omega : Set (EuclideanSpace ℝ ι)) ∩ U = (H : Set (EuclideanSpace ℝ ι)) ∩ U)
    (hV : IsCompact (closure (V : Set (EuclideanSpace ℝ ι))))
    (hVU : closure (V : Set (EuclideanSpace ℝ ι)) ⊆ U)
    (K : ℝ≥0) (hlam : 0 < lam) (hLam : lam ≤ Lam) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ},
      UniformlyEllipticOn ((Omega : Set (EuclideanSpace ℝ ι)) ∩ U) a lam Lam →
      LipschitzOnWith K (fun x => matrixBilinearForm (a x))
        ((Omega : Set (EuclideanSpace ℝ ι)) ∩ U) →
      ∀ {f : Lp ℝ 2 (mu.restrict Omega)} {u : W1p mu Omega 2},
        (∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 u (v : W1p mu Omega 2) =
          ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu) →
        (∀ ψ : EuclideanSpace ℝ ι → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
          tsupport ψ ⊆ U → ∃ v : W1p0 mu Omega 2,
            W1p.value (v : W1p mu Omega 2) =ᵐ[mu.restrict Omega] fun x => ψ x * W1p.value u x) →
        ∃ W : Wkp mu (Omega ⊓ V) 2 2,
          Wkp.lowerOrder 1 W = W1p.restrictL (inf_le_left : Omega ⊓ V ≤ Omega) u ∧
          ‖W‖ ≤ C * (‖f‖ + ‖u‖) := by
  obtain ⟨χ, hχ, hχI, hχ1, hχc, hχs⟩ := hV.exists_contDiff_cutoff U.isOpen hVU
  obtain ⟨L, hL⟩ := (hχ.of_le (m := 1) (by simp)).lipschitzWith_of_hasCompactSupport hχc (by simp)
  let W : Opens (EuclideanSpace ℝ ι) := ⟨interior (χ ⁻¹' {1}), isOpen_interior⟩
  have hWU : (W : Set (EuclideanSpace ℝ ι)) ⊆ U :=
    (interior_subset.trans (preimage_one_subset_tsupport χ)).trans hχs
  have hΩWH : Omega ⊓ W ≤ H := fun x hx => (hΩU.le ⟨hx.1, hWU hx.2⟩).1
  have hHW : (H : Set (EuclideanSpace ℝ ι)) ∩ W ⊆ (Omega ⊓ W : Opens (EuclideanSpace ℝ ι)) :=
    fun x hx => ⟨(hΩU.ge ⟨hx.1, hWU hx.2⟩).1, hx.2⟩
  have hΩV : Omega ⊓ V ≤ Omega ⊓ W := inf_le_inf_left _ (subset_closure.trans hχ1)
  obtain ⟨K', M, hM, hext⟩ := exists_bounded_lipschitzWith_extension_of_cutoff (ι := ι)
    (T := H) (K := K) (S := (Omega : Set (EuclideanSpace ℝ ι)) ∩ U)
    (fun x => hχI (mem_range_self x)) hL
    (fun x hx => by
      rw [hΩU]
      exact ⟨hx.2, hχs hx.1⟩) hlam hLam
  obtain ⟨ψ, N, hψ, -, hψ1, hψc, hψs, hN, hψN, hgradN⟩ :=
    hV.exists_contDiff_cutoff_with_bounds W.isOpen hχ1
  obtain ⟨C, hC, hest⟩ := exists_norm_le_cutoff_restrictL_of_mapsTo (mu := mu)
    hν hH hΩWH hΩV hψ hψc (fun _ hx => interior_subset (hψ1 (subset_closure hx.2)))
    (fun x hx => hHW ⟨hx.2, hψs hx.1⟩) hN hψN hgradN lam Lam M K' hlam hLam hM
  refine ⟨C, hC, ?_⟩
  intro a ha hK f u hu hu0
  obtain ⟨a', ha', hM', hK', haa'⟩ := hext ha hK
  have hΩW : Omega ⊓ W ≤ Omega := inf_le_left
  obtain ⟨f', -, hfle, hf'⟩ := exists_forcing_restrictL_and_norm_le_of_eqOn hΩW
    (fun _ hx => haa' ⟨⟨hx.1, hWU hx.2⟩, interior_subset hx.2⟩) hu
  have hmem := W1p.contDiffSMul_restrictL_mem_w1p0Submodule hWU hu0 hψ hψc hψs hN hψN hgradN
  obtain ⟨w, hlow, hle⟩ := hest ha' hM' hK' hf' hmem
  rw [W1p.restrictL_restrictL] at hlow
  exact ⟨w, hlow, hle.trans (mul_le_mul_of_nonneg_left
    (add_le_add hfle (W1p.norm_restrictL_le hΩW u)) hC)⟩

/-- The quantitative local `H²` estimate when the original domain agrees with a half-space
on the larger patch. The same constant applies to every coefficient field with the common
ellipticity and Lipschitz bounds. -/
theorem exists_lowerOrder_eq_restrictL_and_norm_le_of_halfSpace {U : Opens (EuclideanSpace ℝ ι)}
    (hν : ν ≠ 0) (hH : ∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ)
    (hΩU : (Omega : Set (EuclideanSpace ℝ ι)) ∩ U = (H : Set (EuclideanSpace ℝ ι)) ∩ U)
    (hV : IsCompact (closure (V : Set (EuclideanSpace ℝ ι))))
    (hVU : closure (V : Set (EuclideanSpace ℝ ι)) ⊆ U)
    (K : ℝ≥0) (hlam : 0 < lam) (hLam : lam ≤ Lam) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ},
      UniformlyEllipticOn ((Omega : Set (EuclideanSpace ℝ ι)) ∩ U) a lam Lam →
      LipschitzOnWith K (fun x => matrixBilinearForm (a x))
        ((Omega : Set (EuclideanSpace ℝ ι)) ∩ U) →
      ∀ {f : Lp ℝ 2 (mu.restrict Omega)} {u : W1p mu Omega 2},
        (∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 u (v : W1p mu Omega 2) =
          ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu) →
        (∀ ψ : EuclideanSpace ℝ ι → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
          tsupport ψ ⊆ U → ∃ v : W1p0 mu Omega 2,
            W1p.value (v : W1p mu Omega 2) =ᵐ[mu.restrict Omega] fun x => ψ x * W1p.value u x) →
        ∃ W : Wkp mu (Omega ⊓ V) 2 2,
          Wkp.lowerOrder 1 W = W1p.restrictL (inf_le_left : Omega ⊓ V ≤ Omega) u ∧
          ‖W‖ ≤ C * (‖f‖ + ‖u‖) :=
  exists_lowerOrder_eq_restrictL_and_norm_le_of_mapsTo hν
    (fun _ hτ => TauCeti.mapsTo_add_smul_of_halfSpace hH hτ) hΩU hV hVU K hlam hLam

/-! ### The estimates normalized by the ellipticity constant -/

/-- **The local `H²` estimate near a tangentially invariant boundary, normalized by the
ellipticity constant.** Inside `U`, the open set `Ω` agrees with an open set `H` invariant under
translations orthogonal to `ν`, and `V` is compactly contained in `U`. Fix `ratio` and `M`. There
is a constant `C`, depending only on these data, with the following property. Let `a` be uniformly
elliptic on `Ω ∩ U` with constants `λ ≤ Λ ≤ ratio · λ` and `K`-Lipschitz there in the operator norm
of its bilinear forms, with `K ≤ M λ`. Then every weak solution of `-div(a ∇u) = f` having zero
trace on the flat part, expressed by compactly supported cutoffs in `U`, restricts to `Ω ∩ V` with
second-order Sobolev norm at most `C (‖f‖_{L²(Ω)} / λ + ‖u‖_{H¹(Ω)})`.

The equation is invariant under dividing `(a, f)` by `λ`, which normalizes the ellipticity
constants to `1` and `Λ / λ`; so `λ` and `Λ` enter only through `Λ / λ`, while the Lipschitz
constant and the forcing are measured relative to `λ`. Compare
`TauCeti.PDE.exists_lowerOrder_eq_restrictL_and_norm_le_of_mapsTo`, whose constant depends on
`λ`, `Λ` and `K` separately. -/
theorem exists_lowerOrder_eq_restrictL_and_norm_le_of_mapsTo_of_le_mul
    {U : Opens (EuclideanSpace ℝ ι)} (hν : ν ≠ 0)
    (hH : ∀ τ, ⟪τ, ν⟫_ℝ = 0 → ∀ t : ℝ, MapsTo (· + t • τ) H H)
    (hΩU : (Omega : Set (EuclideanSpace ℝ ι)) ∩ U = (H : Set (EuclideanSpace ℝ ι)) ∩ U)
    (hV : IsCompact (closure (V : Set (EuclideanSpace ℝ ι))))
    (hVU : closure (V : Set (EuclideanSpace ℝ ι)) ⊆ U) (ratio M : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ} {K : ℝ≥0},
      UniformlyEllipticOn ((Omega : Set (EuclideanSpace ℝ ι)) ∩ U) a lam Lam →
      Lam ≤ ratio * lam →
      LipschitzOnWith K (fun x => matrixBilinearForm (a x))
        ((Omega : Set (EuclideanSpace ℝ ι)) ∩ U) → (K : ℝ) ≤ M * lam →
      ∀ {f : Lp ℝ 2 (mu.restrict Omega)} {u : W1p mu Omega 2},
        (∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 u (v : W1p mu Omega 2) =
          ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu) →
        (∀ ψ : EuclideanSpace ℝ ι → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
          tsupport ψ ⊆ U → ∃ v : W1p0 mu Omega 2,
            W1p.value (v : W1p mu Omega 2) =ᵐ[mu.restrict Omega] fun x => ψ x * W1p.value u x) →
        ∃ W : Wkp mu (Omega ⊓ V) 2 2,
          Wkp.lowerOrder 1 W = W1p.restrictL (inf_le_left : Omega ⊓ V ≤ Omega) u ∧
          ‖W‖ ≤ C * (‖f‖ / lam + ‖u‖) := by
  -- The base estimate needs its upper constant at least `1`, so it is taken at `max 1 ratio`.
  obtain ⟨C, hC, hest⟩ := exists_lowerOrder_eq_restrictL_and_norm_le_of_mapsTo (mu := mu) hν hH
    hΩU hV hVU M.toNNReal one_pos (le_max_left 1 ratio)
  refine ⟨C, hC, fun {a lam Lam K} ha hratio hK hKM {f u} hu hu0 => ?_⟩
  have hlam := ha.pos
  obtain ⟨W, hW, hle⟩ := hest (a := lam⁻¹ • a) (f := lam⁻¹ • f)
    ((ha.inv_smul_of_le_mul hratio).mono_constants one_pos le_rfl (le_max_right 1 ratio))
    (hK.matrixBilinearForm_inv_smul_of_le_mul hlam hKM)
    (fun v => by
      simpa only [smul_zero] using (energyFormH1_smul_coefficients a 0 0 lam⁻¹ u v).trans <| by
        rw [hu v, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul lam⁻¹ f] with x hx
        rw [hx, Pi.smul_apply, smul_eq_mul, mul_assoc]) hu0
  refine ⟨W, hW, hle.trans_eq ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hlam.le), inv_mul_eq_div]

/-- The local `H²` estimate normalized by the ellipticity constant when the original domain
agrees with a half-space on the larger patch: the constant depends on `λ` and `Λ` only through a
bound `ratio` for `Λ / λ`, the Lipschitz constant `K ≤ M λ` of the coefficient and the forcing
are measured relative to `λ`, and the bound is `C (‖f‖_{L²(Ω)} / λ + ‖u‖_{H¹(Ω)})`. -/
theorem exists_lowerOrder_eq_restrictL_and_norm_le_of_halfSpace_of_le_mul
    {U : Opens (EuclideanSpace ℝ ι)} (hν : ν ≠ 0) (hH : ∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ)
    (hΩU : (Omega : Set (EuclideanSpace ℝ ι)) ∩ U = (H : Set (EuclideanSpace ℝ ι)) ∩ U)
    (hV : IsCompact (closure (V : Set (EuclideanSpace ℝ ι))))
    (hVU : closure (V : Set (EuclideanSpace ℝ ι)) ⊆ U) (ratio M : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ} {K : ℝ≥0},
      UniformlyEllipticOn ((Omega : Set (EuclideanSpace ℝ ι)) ∩ U) a lam Lam →
      Lam ≤ ratio * lam →
      LipschitzOnWith K (fun x => matrixBilinearForm (a x))
        ((Omega : Set (EuclideanSpace ℝ ι)) ∩ U) → (K : ℝ) ≤ M * lam →
      ∀ {f : Lp ℝ 2 (mu.restrict Omega)} {u : W1p mu Omega 2},
        (∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 u (v : W1p mu Omega 2) =
          ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu) →
        (∀ ψ : EuclideanSpace ℝ ι → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
          tsupport ψ ⊆ U → ∃ v : W1p0 mu Omega 2,
            W1p.value (v : W1p mu Omega 2) =ᵐ[mu.restrict Omega] fun x => ψ x * W1p.value u x) →
        ∃ W : Wkp mu (Omega ⊓ V) 2 2,
          Wkp.lowerOrder 1 W = W1p.restrictL (inf_le_left : Omega ⊓ V ≤ Omega) u ∧
          ‖W‖ ≤ C * (‖f‖ / lam + ‖u‖) :=
  exists_lowerOrder_eq_restrictL_and_norm_le_of_mapsTo_of_le_mul hν
    (fun _ hτ => TauCeti.mapsTo_add_smul_of_halfSpace hH hτ) hΩU hV hVU ratio M

end TauCeti.PDE
