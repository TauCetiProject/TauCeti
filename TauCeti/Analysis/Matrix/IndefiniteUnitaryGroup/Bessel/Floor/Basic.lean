/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.BesselFunction

/-!
# Floor data, Bessel functions at one place, and the forms of the floors

Fix a group `G` with a measurable-space structure and a finite type `I`. A
`TauCeti.FloorDatum` over `G` and `I` packages, at a single complex place, the data that the
forms of the floors are built from: the shape parameters `k` and `rho`, the level `levelUnit`,
the compact box `boxSet`, the Bessel unipotent subgroup `besselU` with its superdiagonal sum
`simpleRootSum`, the floor measures `floorMeasure j`, the quotient measures
`quotientMeasureFrom j`, the partial group measures `partialGroupMeasure l i`, the group
measure `groupMeasure`, and the Weyl elements `weylElem j p` of a head `p`.

For a function `W : G → EuclideanSpace ℂ I` and two heads `p, q : ℕ → ℂˣ`, this file defines:

* `TauCeti.FloorDatum.IsBessel`: `W` is a Bessel function of a given frequency, transforming
  under `besselU` by the character `ψ = TauCeti.besselAddChar`;
* `TauCeti.FloorDatum.IsCut`: `W` is a cut Bessel function, of frequency `levelUnit⁻¹` and
  supported on the translates of the box by `besselU`;
* `TauCeti.FloorDatum.IsBessel.norm_map_unipotent_mul`: the norm of a Bessel function is
  invariant under `besselU`, and `TauCeti.FloorDatum.IsCut.eq_zero_of_forall_not_mem_box`:
  a cut Bessel function vanishes where no `besselU` translate lies in the box;
* `TauCeti.frameCorrelation`: the correlation `⟨W x, W (d y)⟩`;
* `TauCeti.FloorDatum.headDensity`: the head density `κ_j(p, q)`;
* `TauCeti.FloorDatum.pairingNormSq`: the squared pairing norm `‖k‖²` of the correlation;
* `TauCeti.FloorDatum.partialCorrelation`: the correlation from a floor on, and
  `TauCeti.FloorDatum.pivotL1Norm`, the integral over a floor of its modulus;
* `TauCeti.FloorDatum.partialCorrelationProduct`, `TauCeti.FloorDatum.formIntegrand`, the form
  `TauCeti.FloorDatum.floorForm` `𝓘_j(p, q; ω)` of floor `j`, its pointwise version
  `TauCeti.FloorDatum.formIntegrandL1Norm` `𝐅_j(x; ω)`, and
  `TauCeti.FloorDatum.formMajorant`, the majorant of the form.

The definitions are the complex-place forms of the corresponding definitions for a general
place, with the character `ψ` and the modulus of `ℂ` in place of the character and modulus of
the place.
-/

public section

open MeasureTheory
open scoped ComplexConjugate ENNReal InnerProductSpace

namespace TauCeti

variable {G : Type*} [Group G] [MeasurableSpace G] {I : Type*}

/-- The data of the floors at one complex place: the shape parameters `k` and `rho`, the level
`levelUnit`, the box `boxSet`, the Bessel unipotent subgroup `besselU` and its superdiagonal
sum `simpleRootSum`, the measures of the floors and of the group, and the Weyl elements of
heads. The measures are carried as data: `floorMeasure j` is the measure `θ_j` of floor `j`,
`quotientMeasureFrom j` is the measure representing the quotient by the floors from `j` on,
`partialGroupMeasure l i` is the convolution of the measures of the `i` floors from `l` on,
and `groupMeasure` is the measure `𝐌` of all floors. -/
structure FloorDatum (G : Type*) [Group G] [MeasurableSpace G] (I : Type*) where
  /-- The parameter `k` of the shape, entering the exponents of the head density. -/
  k : ℕ
  /-- The parameter `ϱ` of the shape: the number of hyperbolic pairs of the frame. -/
  rho : ℕ
  /-- The level `M`, a unit of `ℂ` by which frequencies are divided. -/
  levelUnit : ℂˣ
  /-- The compact set `K` of the group, the box. -/
  boxSet : Set G
  /-- The Bessel unipotent subgroup `𝐔` of `G`. -/
  besselU : Subgroup G
  /-- The superdiagonal sum `σ₀` on the frame block, evaluated on `besselU`. -/
  simpleRootSum : G → ℂ
  /-- The measure `θ_j` of floor `j`. -/
  floorMeasure : ℕ → Measure G
  /-- The measure representing the quotient by the floors from `j` on. -/
  quotientMeasureFrom : ℕ → Measure G
  /-- The convolution of the measures of the `i` floors from floor `l` on. -/
  partialGroupMeasure : ℕ → ℕ → Measure G
  /-- The measure `𝐌` of all floors. -/
  groupMeasure : Measure G
  /-- The Weyl element `w_p` of the first `j` hyperbolic pairs with entries `p a`. -/
  weylElem : ℕ → (ℕ → ℂˣ) → G

namespace FloorDatum

/-- The diagonal element `w_q⁻¹ w_p` of two heads `p` and `q` at floor `j`. -/
def weylRatio (F : FloorDatum G I) (j : ℕ) (p q : ℕ → ℂˣ) : G :=
  (F.weylElem j q)⁻¹ * F.weylElem j p

/-- The density `κ_j` of two heads `p`, `q`: the product over `a < j` of
`‖p a * q a‖ₑ ^ (d a)` with `d a = k + 1 + 2 * (ϱ - (a + 1))`. The source raises the modulus
of `p a * q a` to the power `d a / 2`; at the complex place the modulus is the squared norm,
so that power is the `d a`-th power of the ordinary norm. -/
noncomputable def headDensity (F : FloorDatum G I) (j : ℕ) (p q : ℕ → ℂˣ) : ℝ≥0∞ :=
  ∏ a ∈ Finset.range j,
    ‖((p a * q a : ℂˣ) : ℂ)‖ₑ ^ (F.k + 1 + 2 * (F.rho - (a + 1)))

/-- The head density of floor `0` is `1`: the product is empty. -/
theorem headDensity_zero (F : FloorDatum G I) (p q : ℕ → ℂˣ) :
    F.headDensity 0 p q = 1 := by
  simp [headDensity]

/-- The correlation from floor `j` on of a kernel `k`: the integral of `k (x g) (x y)` in `x`
for the quotient measure from `j`. -/
noncomputable def partialCorrelation (F : FloorDatum G I) (j : ℕ) (k : G → G → ℂ)
    (g y : G) : ℂ :=
  ∫ x : G, k (x * g) (x * y) ∂F.quotientMeasureFrom j

/-- The integral over floor `j` of the modulus of the correlation from floor `j + 1` on of a
kernel `k`, at the points `σ g` and `σ y`. -/
noncomputable def pivotL1Norm (F : FloorDatum G I) (j : ℕ) (k : G → G → ℂ) (g y : G) :
    ℝ≥0∞ :=
  ∫⁻ σ : G, ‖F.partialCorrelation (j + 1) k (σ * g) (σ * y)‖ₑ ∂F.floorMeasure j

end FloorDatum

/-- The correlation `⟨W x, W (d y)⟩` of two points, the second translated by `d`. -/
noncomputable def frameCorrelation {I : Type*} [Fintype I]
    (W : G → EuclideanSpace ℂ I) (d x y : G) : ℂ :=
  ⟪W x, W (d * y)⟫_ℂ

omit [MeasurableSpace G] in
/-- The correlation at translation `1` is the inner product `⟨W x, W y⟩`. -/
theorem frameCorrelation_one {I : Type*} [Fintype I] (W : G → EuclideanSpace ℂ I) (x y : G) :
    frameCorrelation W 1 x y = ⟪W x, W y⟫_ℂ := by
  change ⟪W x, W (1 * y)⟫_ℂ = ⟪W x, W y⟫_ℂ
  rw [one_mul]

namespace FloorDatum

variable [Fintype I]

/-- `W` is a Bessel function of frequency `η`: bounded and strongly measurable, with
`W (u x) = ψ (η σ₀(u)) W x` for `u` in the Bessel unipotent group `𝐔`, where `ψ` is
`TauCeti.besselAddChar` and `σ₀` is the superdiagonal sum of the datum. -/
structure IsBessel (F : FloorDatum G I) (W : G → EuclideanSpace ℂ I) (η : ℂˣ) : Prop where
  /-- A Bessel function is strongly measurable. -/
  stronglyMeasurable : StronglyMeasurable W
  /-- A Bessel function is bounded. -/
  exists_norm_le : ∃ C : ℝ, ∀ x : G, ‖W x‖ ≤ C
  /-- Left translation by `u ∈ 𝐔` multiplies `W` by `ψ (η σ₀(u))`. -/
  map_unipotent_mul : ∀ u ∈ F.besselU, ∀ x : G,
    W (u * x) = besselAddChar ((η : ℂ) * F.simpleRootSum u) • W x

/-- `W` is a cut Bessel function for the floor datum: a Bessel function of frequency
`levelUnit⁻¹`, vanishing at `x` unless `u x` lies in the box for some `u ∈ 𝐔`. -/
structure IsCut (F : FloorDatum G I) (W : G → EuclideanSpace ℂ I) : Prop
    extends F.IsBessel W F.levelUnit⁻¹ where
  /-- `W` vanishes off the translates of the box by the Bessel unipotent group. -/
  exists_mul_mem_box : ∀ {x : G}, W x ≠ 0 → ∃ u ∈ F.besselU, u * x ∈ F.boxSet

/-- A cut Bessel function is a Bessel function of frequency `levelUnit⁻¹`. -/
theorem IsCut.isBessel (F : FloorDatum G I) {W : G → EuclideanSpace ℂ I}
    (hW : F.IsCut W) : F.IsBessel W F.levelUnit⁻¹ :=
  hW.toIsBessel

/-- The norm of a Bessel function is invariant under the Bessel unipotent subgroup: left
translation by `u ∈ 𝐔` multiplies `W x` by the character value `ψ (η σ₀(u))`, of norm `1`. -/
theorem IsBessel.norm_map_unipotent_mul (F : FloorDatum G I) {W : G → EuclideanSpace ℂ I}
    {η : ℂˣ} (hW : F.IsBessel W η) {u : G} (hu : u ∈ F.besselU) (x : G) :
    ‖W (u * x)‖ = ‖W x‖ := by
  rw [hW.map_unipotent_mul u hu x, norm_smul, norm_besselAddChar, one_mul]

/-- A cut Bessel function vanishes at `x` when no translate of `x` by the Bessel unipotent
subgroup lies in the box. -/
theorem IsCut.eq_zero_of_forall_not_mem_box (F : FloorDatum G I)
    {W : G → EuclideanSpace ℂ I} (hW : F.IsCut W) {x : G}
    (hx : ∀ u ∈ F.besselU, u * x ∉ F.boxSet) : W x = 0 := by
  by_contra h
  obtain ⟨u, hu, hux⟩ := hW.exists_mul_mem_box h
  exact hx u hu hux

/-- The norm of a cut Bessel function is invariant under the Bessel unipotent subgroup. -/
theorem IsCut.norm_map_unipotent_mul (F : FloorDatum G I) {W : G → EuclideanSpace ℂ I}
    (hW : F.IsCut W) {u : G} (hu : u ∈ F.besselU) (x : G) :
    ‖W (u * x)‖ = ‖W x‖ :=
  IsBessel.norm_map_unipotent_mul F (IsCut.isBessel F hW) hu x

/-- The squared `L²` norm of the correlation `⟪W x, W y⟫` for the quotient measure from
floor `0` in both variables, which stands for integration over `𝐔 ∖ G`. -/
noncomputable def pairingNormSq (F : FloorDatum G I) (W : G → EuclideanSpace ℂ I) : ℝ≥0∞ :=
  ∫⁻ x : G, ∫⁻ y : G, ‖⟪W x, W y⟫_ℂ‖ₑ ^ 2 ∂F.quotientMeasureFrom 0
    ∂F.quotientMeasureFrom 0

/-- At the position `x`: the correlation from floor `j` on of the kernel `⟨W y, W y'⟩` at the
points `g`, `g x`, times the conjugate of that of the kernel `⟨W y, W (d y')⟩` at `w⁻¹ g`,
`w⁻¹ g x`. -/
noncomputable def partialCorrelationProduct (F : FloorDatum G I) (j : ℕ)
    (W : G → EuclideanSpace ℂ I) (x d w g : G) : ℂ :=
  F.partialCorrelation j (frameCorrelation W 1) g (g * x) *
    conj (F.partialCorrelation j (frameCorrelation W d) (w⁻¹ * g) (w⁻¹ * g * x))

/-- At the position `x` and the point `g`, the double integral
`∫∫ ω (σ τ⁻¹) k (σ g, σ g x) conj (k' (τ w_p⁻¹ g, τ w_p⁻¹ g x)) dθ_j (τ) dθ_j (σ)`, where
`w_p = F.weylElem j p` and `k`, `k'` are the partial correlation products from floor `j + 1`
on for the twist `F.weylRatio j p q`. -/
noncomputable def formIntegrand (F : FloorDatum G I) (j : ℕ) (p q : ℕ → ℂˣ)
    (W : G → EuclideanSpace ℂ I) (x : G) (ω : G → ℂ) (g : G) : ℂ :=
  ∫ σ : G, ∫ τ : G, ω (σ * τ⁻¹) *
    F.partialCorrelationProduct (j + 1) W x (F.weylRatio j p q)
      (σ * F.weylElem j p * τ⁻¹) (σ * g) ∂F.floorMeasure j ∂F.floorMeasure j

/-- The form `𝓘_j (p, q; ω)` of floor `j`: the head density `κ_j` times the integral of the
form integrand over the position against `𝐌` and over the point against the partial group
measure of the floors below `j`. -/
noncomputable def floorForm (F : FloorDatum G I) (j : ℕ) (p q : ℕ → ℂˣ)
    (W : G → EuclideanSpace ℂ I) (ω : G → ℂ) : ℂ :=
  (F.headDensity j p q).toReal *
    ∫ z : G × G, F.formIntegrand j p q W z.1 ω z.2
      ∂F.groupMeasure.prod (F.partialGroupMeasure 0 j)

/-- The number `𝐅_j (x; ω)`: at the position `x`, the integral against the partial group
measure of the floors below `j` of the modulus of the form integrand. -/
noncomputable def formIntegrandL1Norm (F : FloorDatum G I) (j : ℕ) (p q : ℕ → ℂˣ)
    (W : G → EuclideanSpace ℂ I) (x : G) (ω : G → ℂ) : ℝ≥0∞ :=
  ∫⁻ g : G, ‖F.formIntegrand j p q W x ω g‖ₑ ∂F.partialGroupMeasure 0 j

/-- The majorant of the form at the position `x`: the integral against the partial group
measure of the floors below `j` of the product of two pivot `L¹` norms, one for each kernel,
each the integral over floor `j` of the modulus of the partial correlation from floor `j + 1`
on. -/
noncomputable def formMajorant (F : FloorDatum G I) (j : ℕ) (p q : ℕ → ℂˣ)
    (W : G → EuclideanSpace ℂ I) (x : G) : ℝ≥0∞ :=
  ∫⁻ g : G, F.pivotL1Norm j (frameCorrelation W 1) g (g * x) *
    F.pivotL1Norm j (frameCorrelation W (F.weylRatio j p q)) ((F.weylElem j p)⁻¹ * g)
      ((F.weylElem j p)⁻¹ * g * x) ∂F.partialGroupMeasure 0 j

end FloorDatum

end TauCeti
