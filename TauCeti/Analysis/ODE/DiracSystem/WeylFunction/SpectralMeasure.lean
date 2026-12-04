/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.DiracSystem.WeylFunction.Holomorphic
public import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.PositiveHarmonic
import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.Uniqueness
import TauCeti.Analysis.ODE.DiracSystem.HermiteBiehler.Reflection
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

/-!
# The spectral measures of a Dirac system

A family `m t` of functions on the upper half-plane `ℂ₊` has the **spectral measure** `μ`
(`TauCeti.IsSpectralMeasureOf`) when `μ` is Poisson-finite and, for some `β`,
`Im (m t z) → β Im z + P[μ](z)` as `t → ∞` at every `z ∈ ℂ₊`, where `P[μ]` is the Poisson integral
`TauCeti.upperHalfPlanePoissonIntegral`. By the uniqueness of the pair `(β, μ)` representing a
nonnegative harmonic function (`TauCeti.eq_and_eq_of_mul_im_add_upperHalfPlanePoissonIntegral_eq`)
a family has at most one spectral measure (`TauCeti.IsSpectralMeasureOf.unique`). If `m t` tends
pointwise on `ℂ₊` to a holomorphic `F` with `Im F ≥ 0`, it has one
(`TauCeti.exists_isSpectralMeasureOf_of_tendsto`): `Im F` is a nonnegative harmonic function, so
`Im F = β Im + P[μ]` with `β ≥ 0` (`TauCeti.exists_eq_mul_im_add_upperHalfPlanePoissonIntegral`).

For a potential `q` locally integrable on `[0, ∞)`, the Weyl approximants
`-E~(t, ·) / E(t, ·)` tend to the Weyl function `m` (`TauCeti.tendsto_neg_div_diracWeylFunction`)
and `E(t, ·) / E~(t, ·)` to the Dirichlet Weyl function `-1 / m`
(`TauCeti.tendsto_div_neg_inv_diracWeylFunction`), both holomorphic on `ℂ₊` with positive
imaginary part. Their spectral measures are the **Neumann spectral measure** `μ_q`
(`TauCeti.diracSpectralMeasure`) and the **Dirichlet spectral measure** `μ~_q`
(`TauCeti.diracDirichletSpectralMeasure`), so that `Im m = β Im + P[μ_q]` and
`Im (-1 / m) = β~ Im + P[μ~_q]` on `ℂ₊` with `β, β~ ≥ 0`
(`TauCeti.exists_im_diracWeylFunction_eq`, `TauCeti.exists_im_neg_inv_diracWeylFunction_eq`).

Changing the sign of the potential exchanges the two: `E_{-q} = i E~_q` and `E~_{-q} = -i E_q`,
so the Weyl function of `-q` is `-1 / m_q` (`TauCeti.diracWeylFunction_neg_potential`) and
`μ_{-q} = μ~_q`, `μ~_{-q} = μ_q` (`TauCeti.diracSpectralMeasure_neg_potential`,
`TauCeti.diracDirichletSpectralMeasure_neg_potential`). For the zero potential `m = i`, and both
spectral measures are Lebesgue measure (`TauCeti.diracSpectralMeasure_zero_potential`,
`TauCeti.diracDirichletSpectralMeasure_zero_potential`).

## References

* A. Poltoratski, *Pointwise convergence of the non-linear Fourier transform*, Ann. of Math. (2)
  199 (2024), 741–793, §2.
* L. Mauth, *On pointwise convergence of the non-linear Fourier transform*, arXiv:2210.12286
  (2022).
* R. Romanov, *Canonical systems and de Branges spaces*, arXiv:1408.6022, §8.
-/

public section

open Complex Filter MeasureTheory Set Topology
open UpperHalfPlane (upperHalfPlaneSet)

namespace TauCeti

/-! ### Spectral measures of a family of functions on the upper half-plane -/

/-- A measure `μ` on `ℝ` is the **spectral measure** of a family `m t` of functions on the upper
half-plane when `μ` is Poisson-finite and, for some `β`, `Im (m t z) → β Im z + P[μ](z)` as
`t → ∞` at every `z` in the upper half-plane. -/
def IsSpectralMeasureOf (m : ℝ → ℂ → ℂ) (μ : Measure ℝ) : Prop :=
  IsPoissonFinite μ ∧ ∃ β : ℝ, ∀ z : ℂ, 0 < z.im →
    Tendsto (fun t ↦ (m t z).im) atTop (𝓝 (β * z.im + upperHalfPlanePoissonIntegral μ z))

/-- The defining property of `TauCeti.IsSpectralMeasureOf`. -/
theorem isSpectralMeasureOf_iff (m : ℝ → ℂ → ℂ) (μ : Measure ℝ) :
    IsSpectralMeasureOf m μ ↔ IsPoissonFinite μ ∧ ∃ β : ℝ, ∀ z : ℂ, 0 < z.im →
      Tendsto (fun t ↦ (m t z).im) atTop (𝓝 (β * z.im + upperHalfPlanePoissonIntegral μ z)) :=
  Iff.rfl

/-- A spectral measure is Poisson-finite. -/
theorem IsSpectralMeasureOf.isPoissonFinite {m : ℝ → ℂ → ℂ} {μ : Measure ℝ}
    (h : IsSpectralMeasureOf m μ) : IsPoissonFinite μ :=
  h.1

/-- **Uniqueness of the spectral measure.** A family of functions on the upper half-plane has at
most one spectral measure. -/
theorem IsSpectralMeasureOf.unique {m : ℝ → ℂ → ℂ} {μ ν : Measure ℝ}
    (hμ : IsSpectralMeasureOf m μ) (hν : IsSpectralMeasureOf m ν) : μ = ν := by
  obtain ⟨hμf, β, hβ⟩ := hμ
  obtain ⟨hνf, γ, hγ⟩ := hν
  exact (eq_and_eq_of_mul_im_add_upperHalfPlanePoissonIntegral_eq hμf hνf
    fun z hz ↦ tendsto_nhds_unique (hβ z hz) (hγ z hz)).2

/-- If `m t → F` pointwise on the upper half-plane with `Im F ≥ 0` there, and `μ` is the spectral
measure of `m`, then `Im F = β Im + P[μ]` there for some `β ≥ 0`. -/
theorem IsSpectralMeasureOf.exists_im_eq {m : ℝ → ℂ → ℂ} {μ : Measure ℝ} {F : ℂ → ℂ}
    (hμ : IsSpectralMeasureOf m μ)
    (hFim : ∀ z ∈ upperHalfPlaneSet, 0 ≤ (F z).im)
    (hm : ∀ z ∈ upperHalfPlaneSet, Tendsto (fun t ↦ m t z) atTop (𝓝 (F z))) :
    ∃ β : ℝ, 0 ≤ β ∧ ∀ z ∈ upperHalfPlaneSet,
      (F z).im = β * z.im + upperHalfPlanePoissonIntegral μ z := by
  obtain ⟨-, β, hβ⟩ := hμ
  have hrep : ∀ z ∈ upperHalfPlaneSet,
      (F z).im = β * z.im + upperHalfPlanePoissonIntegral μ z := fun z hz ↦
    tendsto_nhds_unique ((continuous_im.tendsto _).comp (hm z hz)) (hβ z hz)
  refine ⟨β, ?_, hrep⟩
  -- `β = lim Im F(iy) / y ≥ 0`.
  have hlim := tendsto_div_of_eq_mul_im_add_upperHalfPlanePoissonIntegral (u := fun z ↦ (F z).im)
    hrep
  refine ge_of_tendsto hlim ?_
  filter_upwards [eventually_gt_atTop 0] with y hy
  exact div_nonneg (hFim _ (by simpa using hy)) hy.le

/-- If `m t → F` pointwise on the upper half-plane and `Im F = β Im + P[μ]` there for a
Poisson-finite `μ`, then `μ` is the spectral measure of `m`. -/
theorem IsSpectralMeasureOf.of_tendsto_of_im_eq {m : ℝ → ℂ → ℂ} {μ : Measure ℝ} {F : ℂ → ℂ}
    {β : ℝ} (hμ : IsPoissonFinite μ)
    (hm : ∀ z ∈ upperHalfPlaneSet, Tendsto (fun t ↦ m t z) atTop (𝓝 (F z)))
    (hrep : ∀ z ∈ upperHalfPlaneSet, (F z).im = β * z.im + upperHalfPlanePoissonIntegral μ z) :
    IsSpectralMeasureOf m μ :=
  ⟨hμ, β, fun z hz ↦ hrep z hz ▸ (continuous_im.tendsto _).comp (hm z hz)⟩

/-- **Existence of the spectral measure.** If `m t` tends pointwise on the upper half-plane to a
holomorphic function `F` with `Im F ≥ 0`, then `m` has a spectral measure. -/
theorem exists_isSpectralMeasureOf_of_tendsto {m : ℝ → ℂ → ℂ} {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F upperHalfPlaneSet)
    (hFim : ∀ z ∈ upperHalfPlaneSet, 0 ≤ (F z).im)
    (hm : ∀ z ∈ upperHalfPlaneSet, Tendsto (fun t ↦ m t z) atTop (𝓝 (F z))) :
    ∃ μ, IsSpectralMeasureOf m μ := by
  have hharm : InnerProductSpace.HarmonicOnNhd (fun z ↦ (F z).im) upperHalfPlaneSet :=
    fun z hz ↦ (hF.analyticOnNhd UpperHalfPlane.isOpen_upperHalfPlaneSet z hz).harmonicAt_im
  obtain ⟨β, μ, -, hμ, hrep⟩ := exists_eq_mul_im_add_upperHalfPlanePoissonIntegral hharm hFim
  exact ⟨μ, .of_tendsto_of_im_eq hμ hm hrep⟩

/-! ### The Neumann and Dirichlet spectral measures of a Dirac system -/

variable {q : ℝ → ℂ}

/-- The **Neumann spectral measure** `μ_q` of the Dirac system with potential `q`: the spectral
measure of the Weyl approximants `-E~(t, ·) / E(t, ·)`. It is well defined for `q` locally
integrable on `[0, ∞)` (`TauCeti.isSpectralMeasureOf_diracSpectralMeasure`). -/
noncomputable def diracSpectralMeasure (q : ℝ → ℂ) : Measure ℝ :=
  Classical.epsilon (IsSpectralMeasureOf
    fun t z ↦ -diracHermiteBiehlerDirichlet q t z / diracHermiteBiehler q t z)

/-- The **Dirichlet spectral measure** `μ~_q` of the Dirac system with potential `q`: the spectral
measure of the approximants `E(t, ·) / E~(t, ·)` of the Dirichlet Weyl function `-1 / m`. It is
well defined for `q` locally integrable on `[0, ∞)`
(`TauCeti.isSpectralMeasureOf_diracDirichletSpectralMeasure`). -/
noncomputable def diracDirichletSpectralMeasure (q : ℝ → ℂ) : Measure ℝ :=
  Classical.epsilon (IsSpectralMeasureOf
    fun t z ↦ diracHermiteBiehler q t z / diracHermiteBiehlerDirichlet q t z)

/-- **The Neumann spectral measure exists**: `μ_q` is the spectral measure of the Weyl
approximants `-E~(t, ·) / E(t, ·)`. -/
theorem isSpectralMeasureOf_diracSpectralMeasure (hq : LocallyIntegrableOn q (Ici 0)) :
    IsSpectralMeasureOf (fun t z ↦ -diracHermiteBiehlerDirichlet q t z / diracHermiteBiehler q t z)
      (diracSpectralMeasure q) :=
  Classical.epsilon_spec (exists_isSpectralMeasureOf_of_tendsto
    (differentiableOn_diracWeylFunction hq) (fun _ hz ↦ (im_diracWeylFunction_pos hq hz).le)
    fun _ hz ↦ tendsto_neg_div_diracWeylFunction hq hz)

/-- **The Dirichlet spectral measure exists**: `μ~_q` is the spectral measure of the
approximants `E(t, ·) / E~(t, ·)`. -/
theorem isSpectralMeasureOf_diracDirichletSpectralMeasure (hq : LocallyIntegrableOn q (Ici 0)) :
    IsSpectralMeasureOf (fun t z ↦ diracHermiteBiehler q t z / diracHermiteBiehlerDirichlet q t z)
      (diracDirichletSpectralMeasure q) :=
  Classical.epsilon_spec (exists_isSpectralMeasureOf_of_tendsto
    (differentiableOn_neg_inv_diracWeylFunction hq)
    (fun _ hz ↦ (im_neg_inv_diracWeylFunction_pos hq hz).le)
    fun _ hz ↦ tendsto_div_neg_inv_diracWeylFunction hq hz)

/-- `μ_q` is the only spectral measure of the Weyl approximants `-E~(t, ·) / E(t, ·)`. -/
theorem isSpectralMeasureOf_iff_eq_diracSpectralMeasure
    (hq : LocallyIntegrableOn q (Ici 0)) {μ : Measure ℝ} :
    IsSpectralMeasureOf (fun t z ↦ -diracHermiteBiehlerDirichlet q t z / diracHermiteBiehler q t z)
      μ ↔ μ = diracSpectralMeasure q :=
  ⟨fun h ↦ h.unique (isSpectralMeasureOf_diracSpectralMeasure hq),
    fun h ↦ h ▸ isSpectralMeasureOf_diracSpectralMeasure hq⟩

/-- `μ~_q` is the only spectral measure of the approximants `E(t, ·) / E~(t, ·)`. -/
theorem isSpectralMeasureOf_iff_eq_diracDirichletSpectralMeasure
    (hq : LocallyIntegrableOn q (Ici 0)) {μ : Measure ℝ} :
    IsSpectralMeasureOf (fun t z ↦ diracHermiteBiehler q t z / diracHermiteBiehlerDirichlet q t z)
      μ ↔ μ = diracDirichletSpectralMeasure q :=
  ⟨fun h ↦ h.unique (isSpectralMeasureOf_diracDirichletSpectralMeasure hq),
    fun h ↦ h ▸ isSpectralMeasureOf_diracDirichletSpectralMeasure hq⟩

/-- The Neumann spectral measure is Poisson-finite. -/
theorem isPoissonFinite_diracSpectralMeasure (hq : LocallyIntegrableOn q (Ici 0)) :
    IsPoissonFinite (diracSpectralMeasure q) :=
  (isSpectralMeasureOf_diracSpectralMeasure hq).isPoissonFinite

/-- The Dirichlet spectral measure is Poisson-finite. -/
theorem isPoissonFinite_diracDirichletSpectralMeasure (hq : LocallyIntegrableOn q (Ici 0)) :
    IsPoissonFinite (diracDirichletSpectralMeasure q) :=
  (isSpectralMeasureOf_diracDirichletSpectralMeasure hq).isPoissonFinite

/-- **The Neumann spectral measure represents `Im m`.** On the upper half-plane,
`Im m(z) = β Im z + P[μ_q](z)` for some `β ≥ 0`. -/
theorem exists_im_diracWeylFunction_eq (hq : LocallyIntegrableOn q (Ici 0)) :
    ∃ β : ℝ, 0 ≤ β ∧ ∀ z ∈ upperHalfPlaneSet,
      (diracWeylFunction q z).im =
        β * z.im + upperHalfPlanePoissonIntegral (diracSpectralMeasure q) z :=
  (isSpectralMeasureOf_diracSpectralMeasure hq).exists_im_eq
    (fun _ hz ↦ (im_diracWeylFunction_pos hq hz).le)
    fun _ hz ↦ tendsto_neg_div_diracWeylFunction hq hz

/-- **The Dirichlet spectral measure represents `Im (-1 / m)`.** On the upper half-plane,
`Im (-1 / m(z)) = β Im z + P[μ~_q](z)` for some `β ≥ 0`. -/
theorem exists_im_neg_inv_diracWeylFunction_eq (hq : LocallyIntegrableOn q (Ici 0)) :
    ∃ β : ℝ, 0 ≤ β ∧ ∀ z ∈ upperHalfPlaneSet,
      (-(diracWeylFunction q z)⁻¹).im =
        β * z.im + upperHalfPlanePoissonIntegral (diracDirichletSpectralMeasure q) z :=
  (isSpectralMeasureOf_diracDirichletSpectralMeasure hq).exists_im_eq
    (fun _ hz ↦ (im_neg_inv_diracWeylFunction_pos hq hz).le)
    fun _ hz ↦ tendsto_div_neg_inv_diracWeylFunction hq hz

/-- A Poisson-finite measure `μ` with `Im m = β Im + P[μ]` on the upper half-plane is the
Neumann spectral measure. -/
theorem eq_diracSpectralMeasure_of_im_eq (hq : LocallyIntegrableOn q (Ici 0)) {μ : Measure ℝ}
    (hμ : IsPoissonFinite μ) {β : ℝ}
    (h : ∀ z ∈ upperHalfPlaneSet,
      (diracWeylFunction q z).im = β * z.im + upperHalfPlanePoissonIntegral μ z) :
    μ = diracSpectralMeasure q :=
  (isSpectralMeasureOf_iff_eq_diracSpectralMeasure hq).1 <|
    .of_tendsto_of_im_eq hμ (fun _ hz ↦ tendsto_neg_div_diracWeylFunction hq hz) h

/-- A Poisson-finite measure `μ` with `Im (-1 / m) = β Im + P[μ]` on the upper half-plane is the
Dirichlet spectral measure. -/
theorem eq_diracDirichletSpectralMeasure_of_im_eq (hq : LocallyIntegrableOn q (Ici 0))
    {μ : Measure ℝ} (hμ : IsPoissonFinite μ) {β : ℝ}
    (h : ∀ z ∈ upperHalfPlaneSet,
      (-(diracWeylFunction q z)⁻¹).im = β * z.im + upperHalfPlanePoissonIntegral μ z) :
    μ = diracDirichletSpectralMeasure q :=
  (isSpectralMeasureOf_iff_eq_diracDirichletSpectralMeasure hq).1 <|
    .of_tendsto_of_im_eq hμ (fun _ hz ↦ tendsto_div_neg_inv_diracWeylFunction hq hz) h

/-! ### The sign of the potential -/

/-- **The Weyl function of `-q`.** On the upper half-plane, `m_{-q} = -1 / m_q`, because the
Weyl approximants of `-q` are `-E~_{-q} / E_{-q} = E_q / E~_q`. -/
theorem diracWeylFunction_neg_potential (hq : LocallyIntegrableOn q (Ici 0)) {z : ℂ}
    (hz : 0 < z.im) : diracWeylFunction (-q) z = -(diracWeylFunction q z)⁻¹ := by
  have hq' : LocallyIntegrableOn (-q) (Ici 0) := hq.neg
  refine tendsto_nhds_unique (tendsto_neg_div_diracWeylFunction hq' hz) ?_
  refine (tendsto_div_neg_inv_diracWeylFunction hq hz).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [diracHermiteBiehler_neg_potential hq ht, diracHermiteBiehlerDirichlet_neg_potential hq ht,
    neg_mul, neg_neg, mul_div_mul_left _ _ I_ne_zero]

/-- **The sign of the potential exchanges the spectral measures**: `μ_{-q} = μ~_q`. -/
theorem diracSpectralMeasure_neg_potential (hq : LocallyIntegrableOn q (Ici 0)) :
    diracSpectralMeasure (-q) = diracDirichletSpectralMeasure q := by
  obtain ⟨β, -, hβ⟩ := exists_im_neg_inv_diracWeylFunction_eq hq
  refine (eq_diracSpectralMeasure_of_im_eq hq.neg
    (isPoissonFinite_diracDirichletSpectralMeasure hq) (β := β) fun z hz ↦ ?_).symm
  rw [diracWeylFunction_neg_potential hq hz, hβ z hz]

/-- **The sign of the potential exchanges the spectral measures**: `μ~_{-q} = μ_q`. -/
theorem diracDirichletSpectralMeasure_neg_potential (hq : LocallyIntegrableOn q (Ici 0)) :
    diracDirichletSpectralMeasure (-q) = diracSpectralMeasure q := by
  have h := diracSpectralMeasure_neg_potential hq.neg
  rwa [neg_neg, eq_comm] at h

/-! ### The free case -/

/-- **The free case, Neumann.** For the zero potential, `μ_0` is Lebesgue measure. -/
@[simp]
theorem diracSpectralMeasure_zero_potential : diracSpectralMeasure 0 = volume := by
  refine (eq_diracSpectralMeasure_of_im_eq (q := 0) locallyIntegrableOn_zero
    isPoissonFinite_volume (β := 0) fun z hz ↦ ?_).symm
  rw [diracWeylFunction_zero_potential hz, upperHalfPlanePoissonIntegral_volume hz]
  simp

/-- **The free case, Dirichlet.** For the zero potential, `μ~_0` is Lebesgue measure. -/
@[simp]
theorem diracDirichletSpectralMeasure_zero_potential :
    diracDirichletSpectralMeasure 0 = volume := by
  have h := diracSpectralMeasure_neg_potential (q := 0) locallyIntegrableOn_zero
  rwa [neg_zero, diracSpectralMeasure_zero_potential, eq_comm] at h

end TauCeti
