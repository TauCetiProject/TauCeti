/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.Fourier
public import TauCeti.Analysis.Sobolev.BesselPotential.Inclusion
public import TauCeti.MeasureTheory.Function.Lp.Operator.LpMultiplication

/-!
# The Leray projection on the Bessel-potential spaces `Hˢ`

Let `E` be a finite-dimensional real inner product space with Lebesgue measure, and let
`E_ℂ = WithLp 2 (Complexification E)` be the Hilbert-space complexification of `E`. On the Fourier
side the Leray projection `ℙ` acts at each frequency `ξ` as the orthogonal projection
`P(ξ) = 1 - ξ ⊗ ξ / ‖ξ‖²` of `E_ℂ` onto the complement of `ξ`
(`TauCeti.coeFn_fourier_lerayProjection`). This symbol is bounded by `1` and commutes with every
scalar multiplier, in particular with the Bessel-potential weights `⟨ξ⟩ ^ s`. So `ℙ` acts on the
Hilbert Bessel-potential space `Hˢ(E; E_ℂ)` of every real order `s`, including negative orders
where the elements are genuine tempered distributions, as an orthogonal projection of norm at most
`1`, and it commutes with the Bessel potentials `J^r`.

The construction has two steps.

* `TauCeti.complexLerayProjection E` is the Fourier multiplier on `L²(E; E_ℂ)` with the matrix
  symbol `P(ξ)` (`TauCeti.lerayProjectionSymbol`). It is an orthogonal projection, it fixes
  exactly the fields with `⟪ξ, û(ξ)⟫ = 0` almost everywhere and annihilates exactly those with
  `û(ξ) ∈ ℂ ξ`, and on the complexification of a real field it is the Leray projection
  `TauCeti.lerayProjection`
  (`TauCeti.complexLerayProjection_compLpₗᵢ_complexificationOfRealₗᵢ`).
* `BesselPotentialSpace.lerayProjection s` is its transport to `Hˢ(E; E_ℂ)` through the isometry
  `u ↦ J^s u` onto `L²`.

The operators of different orders are one operator: if `u ∈ Hˢ` and `v ∈ Hᵗ` are the same
tempered distribution, so are their projections
(`BesselPotentialSpace.toDistr_lerayProjection_eq_of_toDistr_eq`), and on a square integrable
field the projection is the one on `L²`
(`BesselPotentialSpace.toDistr_lerayProjection_eq_complexLerayProjection`). In particular the
projection of a real square integrable field, in any `Hˢ` containing it, is the real field
`ℙu` (`BesselPotentialSpace.toDistr_lerayProjection_eq_compLpₗᵢ_lerayProjection`).

## Main declarations

* `TauCeti.lerayProjectionSymbol`: the symbol `P(ξ)`, with `TauCeti.lerayProjectionSymbol_apply`.
* `TauCeti.complexLerayProjection`, characterized by
  `TauCeti.coeFn_fourier_complexLerayProjection` and `TauCeti.complexLerayProjection_eq_iff`;
  `TauCeti.isStarProjection_complexLerayProjection` and
  `TauCeti.norm_complexLerayProjection_le`.
* `BesselPotentialSpace.lerayProjection s : Hˢ(E; E_ℂ) →L[ℂ] Hˢ(E; E_ℂ)`, with
  `BesselPotentialSpace.norm_lerayProjection_le` (`‖ℙ‖ ≤ 1` for every real `s`) and
  `BesselPotentialSpace.isStarProjection_lerayProjection`.
* `BesselPotentialSpace.toDistr_lerayProjection_eq_besselPotential`: `ℙ` commutes with the
  Bessel potential `J^r : Hˢ → H^{s - r}` for every real `r`, and more generally
  `ℙ J^r u = J^r ℙ u` whenever `J^r u` lies in some `Hᵗ`.
* `BesselPotentialSpace.lerayProjection_inclusion`: `ℙ` commutes with the inclusions
  `Hˢ ⊆ Hʳ`, `r ≤ s`, and `BesselPotentialSpace.inclusionLp_lerayProjection`: for `s ≥ 0` it
  commutes with the inclusion `Hˢ ⊆ L²`.
* `BesselPotentialSpace.lerayProjection_eq_self_iff` and
  `BesselPotentialSpace.lerayProjection_eq_zero_iff`: the solenoidal fields and the gradients of
  `Hˢ` on the Fourier side.

## References

* T. Tao, *254A, Notes 1: Local well-posedness of the Navier–Stokes equations*, 2018 (the
  Leray projection as a Fourier multiplier, bounded on the Sobolev spaces).
* J. Bedrossian, V. Vicol, *The Mathematical Analysis of the Incompressible Euler and
  Navier–Stokes Equations: An Introduction*, AMS, 2022, (1.42)–(1.43) (the symbol of `ℙ`).
-/

public section

noncomputable section

open MeasureTheory WithLp
open FourierTransform
open scoped ENNReal InnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "E_ℂ" => WithLp 2 (Complexification E)

/-! ### The symbol -/

variable (E) in
/-- The **symbol of the Leray projection** at the frequency `ξ`: the orthogonal projection of the
complexification `E_ℂ` onto the orthogonal complement of `ξ`, which is `1 - ξ ⊗ ξ / ‖ξ‖²`
(`TauCeti.lerayProjectionSymbol_apply`). At `ξ = 0` it is the identity. -/
def lerayProjectionSymbol (ξ : E) : E_ℂ →L[ℂ] E_ℂ :=
  (ℂ ∙ toLp 2 (Complexification.ofReal ξ))ᗮ.starProjection

/-- The symbol of the Leray projection removes the component along the frequency:
`P(ξ) v = v - (⟪ξ, v⟫ / ‖ξ‖²) ξ`. -/
theorem lerayProjectionSymbol_apply (ξ : E) (v : E_ℂ) :
    lerayProjectionSymbol E ξ v =
      v - (⟪toLp 2 (Complexification.ofReal ξ), v⟫_ℂ / (‖ξ‖ : ℂ) ^ 2) •
        toLp 2 (Complexification.ofReal ξ) := by
  rw [lerayProjectionSymbol, Submodule.starProjection_orthogonal_val,
    Submodule.starProjection_singleton, complexification_norm_toLp_ofReal]
  norm_cast

/-- The symbol of the Leray projection as an operator: `P(ξ) = 1 - ‖ξ‖⁻² ⟪ξ, ·⟫ ξ`. -/
theorem lerayProjectionSymbol_eq_id_sub (ξ : E) :
    lerayProjectionSymbol E ξ = ContinuousLinearMap.id ℂ E_ℂ -
      ((‖ξ‖ : ℂ) ^ 2)⁻¹ • (innerSL ℂ (toLp 2 (Complexification.ofReal ξ))).smulRight
        (toLp 2 (Complexification.ofReal ξ)) := by
  ext v
  simp [lerayProjectionSymbol_apply, div_eq_inv_mul, mul_smul]

/-- The symbol of the Leray projection is a contraction at every frequency. -/
theorem norm_lerayProjectionSymbol_le (ξ : E) : ‖lerayProjectionSymbol E ξ‖ ≤ 1 :=
  Submodule.starProjection_norm_le _

variable [FiniteDimensional ℝ E] [MeasurableSpace E]

/-- The symbol of the Leray projection is almost everywhere strongly measurable for every
measure. It is continuous away from `ξ = 0`. -/
theorem aestronglyMeasurable_lerayProjectionSymbol [OpensMeasurableSpace E] (μ : Measure E) :
    AEStronglyMeasurable (lerayProjectionSymbol E) μ := by
  have he : Continuous fun ξ : E ↦ toLp 2 (Complexification.ofReal ξ) :=
    (complexificationOfRealₗᵢ E).continuous.congr complexificationOfRealₗᵢ_apply
  have hc : Continuous fun ξ : E ↦ (innerSL ℂ (toLp 2 (Complexification.ofReal ξ))).smulRight
      (toLp 2 (Complexification.ofReal ξ)) := by fun_prop
  have hm : Measurable fun ξ : E ↦ ((‖ξ‖ : ℂ) ^ 2)⁻¹ := by fun_prop
  simp_rw [funext lerayProjectionSymbol_eq_id_sub]
  exact aestronglyMeasurable_const.sub (hm.aestronglyMeasurable.smul hc.aestronglyMeasurable)

/-! ### The Leray projection of complex `L²` fields -/

variable [BorelSpace E]

/-- The symbol of the Leray projection as an element of `L^∞`. -/
private def lerayProjectionSymbolLinfty : Lp (E_ℂ →L[ℂ] E_ℂ) ∞ (volume : Measure E) :=
  MemLp.toLp (lerayProjectionSymbol E) (memLp_top_of_bound (f := lerayProjectionSymbol E)
    (aestronglyMeasurable_lerayProjectionSymbol volume) 1
    (.of_forall norm_lerayProjectionSymbol_le))

private theorem coeFn_lerayProjectionSymbolLinfty :
    (lerayProjectionSymbolLinfty : E → E_ℂ →L[ℂ] E_ℂ) =ᵐ[volume] lerayProjectionSymbol E :=
  MemLp.coeFn_toLp _

variable (E) in
/-- The **Leray projection of complex fields** `ℙ : L²(E; E_ℂ) → L²(E; E_ℂ)`: the Fourier
multiplier with the symbol `P(ξ) = 1 - ξ ⊗ ξ / ‖ξ‖²` (`TauCeti.lerayProjectionSymbol`), so that
`(ℙf)^(ξ) = P(ξ) f̂(ξ)` (`TauCeti.coeFn_fourier_complexLerayProjection`). On the complexification of
a real field it is the Leray projection `TauCeti.lerayProjection`
(`TauCeti.complexLerayProjection_compLpₗᵢ_complexificationOfRealₗᵢ`). -/
def complexLerayProjection : Lp E_ℂ 2 (volume : Measure E) →L[ℂ] Lp E_ℂ 2 (volume : Measure E) :=
  (Lp.fourierTransformₗᵢ E E_ℂ).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    Lp.operatorMultiplication 2 lerayProjectionSymbolLinfty ∘L
      (Lp.fourierTransformₗᵢ E E_ℂ).toContinuousLinearEquiv.toContinuousLinearMap

private theorem fourier_complexLerayProjection (f : Lp E_ℂ 2 (volume : Measure E)) :
    𝓕 (complexLerayProjection E f) =
      Lp.operatorMultiplication 2 lerayProjectionSymbolLinfty (𝓕 f) :=
  fourier_fourierInv_eq _

/-- **The symbol of the complex Leray projection**: `(ℙf)^(ξ) = P(ξ) f̂(ξ)` for almost every
`ξ`. -/
theorem coeFn_fourier_complexLerayProjection (f : Lp E_ℂ 2 (volume : Measure E)) :
    𝓕 (complexLerayProjection E f) =ᵐ[volume] fun ξ ↦ lerayProjectionSymbol E ξ (𝓕 f ξ) := by
  rw [fourier_complexLerayProjection]
  filter_upwards [Lp.operatorMultiplication_ae (p := 2) lerayProjectionSymbolLinfty (𝓕 f),
    coeFn_lerayProjectionSymbolLinfty] with ξ h₁ h₂
  rw [h₁, h₂]

/-- The complex Leray projection is characterized by its symbol: `ℙf = g` exactly when
`P(ξ) f̂(ξ) = ĝ(ξ)` for almost every `ξ`. -/
theorem complexLerayProjection_eq_iff {f g : Lp E_ℂ 2 (volume : Measure E)} :
    complexLerayProjection E f = g ↔
      ∀ᵐ ξ, lerayProjectionSymbol E ξ (𝓕 f ξ) = 𝓕 g ξ := by
  constructor
  · rintro rfl
    exact (coeFn_fourier_complexLerayProjection f).symm
  · intro h
    simpa only [fourierInv_fourier_eq] using congrArg 𝓕⁻ (Lp.ext
      ((coeFn_fourier_complexLerayProjection f).trans h) :
        (𝓕 (complexLerayProjection E f) : Lp E_ℂ 2 (volume : Measure E)) = 𝓕 g)

/-- **The complex Leray projection extends the real one**: on the complexification of a real field
`u ∈ L²(E; E)` it is the complexification of the Leray projection `ℙu`. In particular it maps
real fields to real fields. -/
theorem complexLerayProjection_compLpₗᵢ_complexificationOfRealₗᵢ
    (u : Lp E 2 (volume : Measure E)) :
    complexLerayProjection E ((complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume u) =
      (complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume (lerayProjection volume u) := by
  rw [complexLerayProjection_eq_iff]
  filter_upwards [coeFn_fourier_lerayProjection u] with ξ h
  rw [h, lerayProjectionSymbol_apply]

/-- The complex Leray projection does not increase `L²` norms. -/
theorem norm_complexLerayProjection_apply_le (f : Lp E_ℂ 2 (volume : Measure E)) :
    ‖complexLerayProjection E f‖ ≤ ‖f‖ := by
  rw [← Lp.norm_fourier_eq, ← Lp.norm_fourier_eq f]
  refine Lp.norm_le_norm_of_ae_le ((coeFn_fourier_complexLerayProjection f).mono fun ξ hξ ↦ ?_)
  rw [hξ]
  exact (lerayProjectionSymbol E ξ).le_of_opNorm_le (norm_lerayProjectionSymbol_le ξ) _ |>.trans
    (one_mul _).le

/-- The complex Leray projection has operator norm at most `1`. -/
theorem norm_complexLerayProjection_le : ‖complexLerayProjection E‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
    simpa only [one_mul] using norm_complexLerayProjection_apply_le f

/-- The complex Leray projection is idempotent. -/
@[simp]
theorem complexLerayProjection_complexLerayProjection (f : Lp E_ℂ 2 (volume : Measure E)) :
    complexLerayProjection E (complexLerayProjection E f) = complexLerayProjection E f := by
  rw [complexLerayProjection_eq_iff]
  filter_upwards [coeFn_fourier_complexLerayProjection f] with ξ h
  rw [h, lerayProjectionSymbol, Submodule.starProjection_eq_self_iff]
  exact Submodule.starProjection_apply_mem _ _

/-- The complex Leray projection is an orthogonal projection: idempotent and self-adjoint. -/
theorem isStarProjection_complexLerayProjection : IsStarProjection (complexLerayProjection E) where
  isIdempotentElem := ContinuousLinearMap.ext complexLerayProjection_complexLerayProjection
  isSelfAdjoint := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro f g
    simp only [ContinuousLinearMap.coe_coe]
    rw [← Lp.inner_fourier_eq, ← Lp.inner_fourier_eq f, L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_fourier_complexLerayProjection f,
      coeFn_fourier_complexLerayProjection g] with ξ hf hg
    rw [hf, hg]
    exact Submodule.inner_starProjection_left_eq_right _ _ _

/-- **Solenoidal fields on the Fourier side.** The complex Leray projection fixes exactly the
fields whose Fourier transform is orthogonal to the frequency almost everywhere. -/
theorem complexLerayProjection_eq_self_iff {f : Lp E_ℂ 2 (volume : Measure E)} :
    complexLerayProjection E f = f ↔
      ∀ᵐ ξ, ⟪toLp 2 (Complexification.ofReal ξ), 𝓕 f ξ⟫_ℂ = 0 := by
  rw [complexLerayProjection_eq_iff]
  refine Filter.eventually_congr (.of_forall fun ξ ↦ ?_)
  rw [lerayProjectionSymbol, Submodule.starProjection_eq_self_iff,
    Submodule.mem_orthogonal_singleton_iff_inner_right]

/-- **Gradients on the Fourier side.** The complex Leray projection annihilates exactly the fields
whose Fourier transform is a complex multiple of the frequency almost everywhere. -/
theorem complexLerayProjection_eq_zero_iff {f : Lp E_ℂ 2 (volume : Measure E)} :
    complexLerayProjection E f = 0 ↔ ∀ᵐ ξ, 𝓕 f ξ ∈ ℂ ∙ toLp 2 (Complexification.ofReal ξ) := by
  rw [complexLerayProjection_eq_iff, FourierTransform.fourier_zero]
  refine Filter.eventually_congr ?_
  filter_upwards [Lp.coeFn_zero E_ℂ 2 (volume : Measure E)] with ξ h
  rw [h, Pi.zero_apply, lerayProjectionSymbol, Submodule.starProjection_apply_eq_zero_iff,
    Submodule.orthogonal_orthogonal]

end TauCeti

namespace BesselPotentialSpace

open TauCeti TemperedDistribution
open scoped BesselPotentialSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {r s t : ℝ}

local notation "E_ℂ" => WithLp 2 (Complexification E)

variable (s) in
/-- The **Leray projection on the Bessel-potential space** `Hˢ(E; E_ℂ)`, for every real order `s`:
the complex Leray projection `TauCeti.complexLerayProjection` transported through the isometry
`u ↦ J^s u` of `Hˢ` onto `L²`. It is the Fourier multiplier with symbol `1 - ξ ⊗ ξ / ‖ξ‖²` on
tempered distributions in `Hˢ`, it has norm at most `1`
(`BesselPotentialSpace.norm_lerayProjection_le`) and it commutes with the Bessel potentials
(`BesselPotentialSpace.toDistr_lerayProjection_eq_besselPotential`). The projections of different
orders agree (`BesselPotentialSpace.toDistr_lerayProjection_eq_of_toDistr_eq`). -/
def lerayProjection : H^{s}(E, E_ℂ) →L[ℂ] H^{s}(E, E_ℂ) :=
  (toLpₗᵢ E E_ℂ s 2).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    complexLerayProjection E ∘L (toLpₗᵢ E E_ℂ s 2).toContinuousLinearEquiv.toContinuousLinearMap

/-- `J^s ℙ u = ℙ J^s u`: the `L²` part of `ℙu ∈ Hˢ` is the complex Leray projection of the `L²`
part of `u`. -/
@[simp]
theorem toLp_lerayProjection (u : H^{s}(E, E_ℂ)) :
    (lerayProjection s u).toLp = complexLerayProjection E u.toLp := by
  simp only [lerayProjection, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv]
  rw [← toLpₗᵢ_apply, LinearIsometryEquiv.apply_symm_apply, toLpₗᵢ_apply]

/-- `ℙu = v` in `Hˢ` exactly when the complex Leray projection maps the `L²` part of `u` to that
of `v`. -/
theorem lerayProjection_eq_iff {u v : H^{s}(E, E_ℂ)} :
    lerayProjection s u = v ↔ complexLerayProjection E u.toLp = v.toLp := by
  rw [← toLp_lerayProjection]
  exact (injective_toLp E E_ℂ s 2).eq_iff.symm

/-- **The symbol of the Leray projection on `Hˢ`.** The weighted Fourier transform
`⟨ξ⟩ ^ s (ℙu)^(ξ)` of `ℙu` is `P(ξ)` applied to that of `u`, for almost every `ξ`. -/
theorem coeFn_fourier_toLp_lerayProjection (u : H^{s}(E, E_ℂ)) :
    𝓕 (lerayProjection s u).toLp =ᵐ[volume] fun ξ ↦ lerayProjectionSymbol E ξ (𝓕 u.toLp ξ) := by
  rw [toLp_lerayProjection]
  exact coeFn_fourier_complexLerayProjection _

/-- The Leray projection does not increase `Hˢ` norms, for every real `s`. -/
theorem norm_lerayProjection_apply_le (u : H^{s}(E, E_ℂ)) : ‖lerayProjection s u‖ ≤ ‖u‖ := by
  rw [← norm_toLp_eq, ← norm_toLp_eq u, toLp_lerayProjection]
  exact norm_complexLerayProjection_apply_le _

/-- **The Leray projection on `Hˢ` has norm at most `1`**, for every real `s`. -/
theorem norm_lerayProjection_le : ‖lerayProjection s (E := E)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
    simpa only [one_mul] using norm_lerayProjection_apply_le u

/-- The Leray projection on `Hˢ` is idempotent. -/
@[simp]
theorem lerayProjection_lerayProjection (u : H^{s}(E, E_ℂ)) :
    lerayProjection s (lerayProjection s u) = lerayProjection s u := by
  rw [lerayProjection_eq_iff, toLp_lerayProjection, complexLerayProjection_complexLerayProjection]

/-- The Leray projection is an orthogonal projection of the Hilbert space `Hˢ(E; E_ℂ)`. -/
theorem isStarProjection_lerayProjection : IsStarProjection (lerayProjection s (E := E)) where
  isIdempotentElem := ContinuousLinearMap.ext lerayProjection_lerayProjection
  isSelfAdjoint := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro u v
    simp only [ContinuousLinearMap.coe_coe]
    rw [← (toLpₗᵢ E E_ℂ s 2).inner_map_map, ← (toLpₗᵢ E E_ℂ s 2).inner_map_map u]
    simp only [toLpₗᵢ_apply, toLp_lerayProjection]
    exact (isStarProjection_complexLerayProjection (E := E)).isSelfAdjoint.isSymmetric _ _

/-- **Solenoidal fields of `Hˢ` on the Fourier side.** The Leray projection fixes exactly the
`u ∈ Hˢ` whose Fourier transform is orthogonal to the frequency almost everywhere. -/
theorem lerayProjection_eq_self_iff {u : H^{s}(E, E_ℂ)} :
    lerayProjection s u = u ↔
      ∀ᵐ ξ, ⟪WithLp.toLp 2 (Complexification.ofReal ξ), 𝓕 u.toLp ξ⟫_ℂ = 0 := by
  rw [lerayProjection_eq_iff, complexLerayProjection_eq_self_iff]

/-- **Gradients of `Hˢ` on the Fourier side.** The Leray projection annihilates exactly the
`u ∈ Hˢ` whose Fourier transform is a complex multiple of the frequency almost everywhere. -/
theorem lerayProjection_eq_zero_iff {u : H^{s}(E, E_ℂ)} :
    lerayProjection s u = 0 ↔ ∀ᵐ ξ, 𝓕 u.toLp ξ ∈ ℂ ∙ WithLp.toLp 2 (Complexification.ofReal ξ) := by
  rw [lerayProjection_eq_iff, toLp_zero, complexLerayProjection_eq_zero_iff]

/-- **The Leray projection commutes with the inclusions** `Hˢ ⊆ Hʳ`, `r ≤ s`. -/
theorem lerayProjection_inclusion (h : r ≤ s) (u : H^{s}(E, E_ℂ)) :
    lerayProjection r (inclusion h u) = inclusion h (lerayProjection s u) := by
  rw [lerayProjection_eq_iff, complexLerayProjection_eq_iff]
  filter_upwards [coeFn_fourier_toLp_inclusion h u,
    coeFn_fourier_toLp_inclusion h (lerayProjection s u),
    coeFn_fourier_toLp_lerayProjection u] with ξ h₁ h₂ h₃
  rw [h₁, h₂, h₃, map_smul]

/-- **The Leray projections of all orders agree.** If `u ∈ Hˢ` and `v ∈ Hᵗ` are the same tempered
distribution, then so are `ℙu` and `ℙv`. -/
theorem toDistr_lerayProjection_eq_of_toDistr_eq {u : H^{s}(E, E_ℂ)} {v : H^{t}(E, E_ℂ)}
    (h : u.toDistr = v.toDistr) :
    (lerayProjection s u).toDistr = (lerayProjection t v).toDistr := by
  have huv : inclusion (min_le_left s t) u = inclusion (min_le_right s t) v :=
    ext (by rw [toDistr_inclusion, toDistr_inclusion, h])
  rw [← toDistr_inclusion (min_le_left s t), ← toDistr_inclusion (min_le_right s t),
    ← lerayProjection_inclusion, ← lerayProjection_inclusion, huv]

/-- On a square integrable field `f ∈ Hˢ`, the Leray projection of `Hˢ` is the complex Leray
projection of `L²`. -/
theorem toDistr_lerayProjection_eq_complexLerayProjection {u : H^{s}(E, E_ℂ)}
    {f : Lp E_ℂ 2 (volume : Measure E)} (h : u.toDistr = f) :
    (lerayProjection s u).toDistr = complexLerayProjection E f := by
  rw [toDistr_lerayProjection_eq_of_toDistr_eq (v := (toLpₗᵢ E E_ℂ 0 2).symm f)
      (by rw [h, toDistr_toLpₗᵢ_zero_symm_apply]),
    ← toDistr_toLpₗᵢ_zero_symm_apply]
  congr 1
  rw [lerayProjection_eq_iff, ← toLpₗᵢ_apply, ← toLpₗᵢ_apply, LinearIsometryEquiv.apply_symm_apply,
    LinearIsometryEquiv.apply_symm_apply]

/-- **The Leray projection on `Hˢ` extends the real one.** If `u ∈ Hˢ` is the complexification of
a real field `v ∈ L²(E; E)`, then `ℙu` is the complexification of the real Leray projection `ℙv`.
-/
theorem toDistr_lerayProjection_eq_compLpₗᵢ_lerayProjection {u : H^{s}(E, E_ℂ)}
    {v : Lp E 2 (volume : Measure E)}
    (h : u.toDistr = (complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume v) :
    (lerayProjection s u).toDistr =
      (complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume (TauCeti.lerayProjection volume v) := by
  rw [toDistr_lerayProjection_eq_complexLerayProjection h,
    complexLerayProjection_compLpₗᵢ_complexificationOfRealₗᵢ]

/-- For `s ≥ 0`, the Leray projection commutes with the inclusion `Hˢ ⊆ L²`. -/
theorem inclusionLp_lerayProjection (hs : 0 ≤ s) (u : H^{s}(E, E_ℂ)) :
    inclusionLp hs (lerayProjection s u) = complexLerayProjection E (inclusionLp hs u) := by
  rw [← toLp_inclusion, ← lerayProjection_inclusion, toLp_lerayProjection, toLp_inclusion]

/-- **The Leray projection commutes with the Bessel potentials.** If `v ∈ Hᵗ` is the Bessel
potential `J^r u` of `u ∈ Hˢ`, then `ℙv = J^r ℙu`. Every `J^r u` lies in `H^{s - r}`, and this holds
in each `Hᵗ` that contains it. -/
theorem toDistr_lerayProjection_eq_besselPotential {u : H^{s}(E, E_ℂ)} {v : H^{t}(E, E_ℂ)}
    (h : v.toDistr = besselPotential E E_ℂ r u.toDistr) :
    (lerayProjection t v).toDistr = besselPotential E E_ℂ r (lerayProjection s u).toDistr := by
  have hw : ((toLpₗᵢ E E_ℂ (s - r) 2).symm (toLpₗᵢ E E_ℂ s 2 u)).toDistr = v.toDistr := by
    rw [toDistr_toLpₗᵢ_symm_toLpₗᵢ, sub_sub_cancel, h]
  have hP : lerayProjection (s - r) ((toLpₗᵢ E E_ℂ (s - r) 2).symm (toLpₗᵢ E E_ℂ s 2 u)) =
      (toLpₗᵢ E E_ℂ (s - r) 2).symm (toLpₗᵢ E E_ℂ s 2 (lerayProjection s u)) := by
    rw [lerayProjection_eq_iff, ← toLpₗᵢ_apply, ← toLpₗᵢ_apply,
      LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply, toLpₗᵢ_apply,
      toLpₗᵢ_apply, toLp_lerayProjection]
  rw [← toDistr_lerayProjection_eq_of_toDistr_eq hw, hP, toDistr_toLpₗᵢ_symm_toLpₗᵢ,
    sub_sub_cancel]

end BesselPotentialSpace
