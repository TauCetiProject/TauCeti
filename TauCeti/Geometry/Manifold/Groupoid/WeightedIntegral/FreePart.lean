/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Measure.Integral
public import TauCeti.Geometry.Manifold.Groupoid.WeightedIntegral.Basic
import TauCeti.Geometry.Manifold.ChartedSpace
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Measure.LocalHomeomorph

/-!
# Weighted integrals and the free part of the coarse space

Let `C` be a groupoid whose objects form a manifold of dimension `k` and whose source map is a local
homeomorphism, such as a proper étale groupoid presenting an orbifold, and let `φ` be a top form on
the objects. The weighted integral of `φ` (`TauCeti.Quiver.weightedIntegral`) is the integral of
`c • φ` for a cutoff function `c`, whose values on each isomorphism class sum to the inverse of the
order of the isotropy group. If almost every object has isotropy group of the same order `m`, for
instance trivial isotropy, the weighted integral is `1 / m` times an integral over a manifold: the
free part of the coarse space.

Precisely, let `U` be an open set of objects whose automorphism groups all have `m ≠ 0` elements,
closed under isomorphism, whose complement is null for the measure `|φ|`, and let `q : U → X` be a
local homeomorphism to a manifold `X` whose fibres are the isomorphism classes. If `θ` is a top form
on `X` with `q^* θ = φ` on `U`, then `∫ c d|φ| = |θ| (q(U)) / m` for every measurable cutoff
function `c` (`TauCeti.Quiver.lintegral_ofReal_measure_eq_inv_mul_measure_range`). This is the
change of variables for the local homeomorphism `q`, which sums over its fibres
(`IsLocalHomeomorph.lintegral_measure_mpullback`), together with the normalization `∑ c = 1 / m` on
the isomorphism classes of these objects (`TauCeti.Quiver.IsCutoff.tsum_ofReal_eq_inv`). If
moreover `φ` is nonnegative for an orientation `o`, and a compact set of objects meets every
isomorphism class, the volume `|θ| (q(U))` is finite and the weighted integral of `φ` is
`|θ| (q(U)) / m` (`TauCeti.Quiver.measure_range_lt_top_and_weightedIntegral_eq`).

## Main results

* `TauCeti.Quiver.lintegral_ofReal_measure_eq_inv_mul_measure_range`: the integral of a cutoff
  function against `|φ|` is `1 / m` times the volume of the free part of the coarse space.
* `TauCeti.Quiver.measure_range_lt_top_and_weightedIntegral_eq`: that volume is finite, and the
  weighted integral of `φ` is `1 / m` times it.

## References

* A. Weinstein, *The volume of a differentiable stack*, Lett. Math. Phys. 90 (2009), 353–371.
* A. Adem, J. Leida and Y. Ruan, *Orbifolds and Stringy Topology*, Cambridge Tracts in
  Mathematics 171, Cambridge University Press, 2007, Section 2.1 (integration on orbifolds).
-/

public section

open CategoryTheory Function MeasureTheory Module Set TopologicalSpace Topology
open scoped ENNReal Manifold

namespace TauCeti.Quiver

variable {E E' H H' C X : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [CategoryTheory.Groupoid C] [TopologicalSpace C] [ChartedSpace H C] [IsManifold I 1 C]
  [LindelofSpace C] [MeasurableSpace C] [BorelSpace C] [TopologicalSpace (Quiver.Total C)]
  [TopologicalSpace X] [ChartedSpace H' X] [IsManifold J 1 X] [LindelofSpace X]
  [MeasurableSpace X] [BorelSpace X]
  {k : ℕ} [Fact (finrank ℝ E = k)] [Fact (finrank ℝ E' = k)]

/-- **The integral of a cutoff function computes the volume of the free part of the coarse
space.** Let the source map of a groupoid `C` be a local homeomorphism, let `U` be an open set of
objects whose automorphism groups all have `m ≠ 0` elements, closed under isomorphism, whose
complement is null for `|φ|`, and let `q : U → X` be a differentiable local homeomorphism whose
fibres are the isomorphism classes. If `θ` pulls back along `q` to the restriction of `φ`, then
the integral of every measurable cutoff function against `|φ|` is `1 / m` times the volume of the
image of `q` for `|θ|`. -/
theorem lintegral_ofReal_measure_eq_inv_mul_measure_range {φ : RoughForm I C ℝ k} {U : Opens C}
    (hs : IsLocalHomeomorph (Quiver.Total.left : Quiver.Total C → C))
    (hU : φ.measure (U : Set C)ᶜ = 0) {m : ℕ} (hm0 : m ≠ 0)
    (hm : ∀ x ∈ U, Nat.card (Aut x) = m) (hinv : ∀ ⦃x y : C⦄, x ∈ U → (x ⟶ y) → y ∈ U)
    {q : U → X} (hq : IsLocalHomeomorph q)
    (hqd : MDifferentiable I J q) (hqU : ∀ x y : U, q x = q y ↔ Nonempty ((x : C) ⟶ y))
    {θ : RoughForm J X ℝ k}
    (hθ : mpullback I J q θ = mpullback I I (Subtype.val : U → C) φ)
    {c : C → ℝ} (hc : IsCutoff c) (hcm : Measurable c) :
    ∫⁻ x, ENNReal.ofReal (c x) ∂φ.measure = (m : ℝ≥0∞)⁻¹ * θ.measure (range q) := by
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_lindelof H C
  have hg : Measurable fun x : U ↦ ENNReal.ofReal (c x) :=
    (hcm.comp measurable_subtypeVal).ennreal_ofReal
  have hval : MeasurableEmbedding (Subtype.val : U → C) := .subtypeVal U.isOpen.measurableSet
  have hvald : MDifferentiable I I (Subtype.val : U → C) :=
    (contMDiff_subtypeVal (n := 1)).mdifferentiable one_ne_zero
  -- Off the null set of points outside `U`, integrate along the fibres of `q`.
  have hae : ∀ᵐ x ∂φ.measure, x ∈ (U : Set C) := ae_iff.2 hU
  have hmap : (mpullback I I (Subtype.val : U → C) φ).measure.map Subtype.val =
      φ.measure.restrict U := by
    rw [hval.map_measure_mpullback hvald, Subtype.range_coe]
  rw [← Measure.restrict_eq_self_of_ae_mem hae, ← hmap, hval.lintegral_map, ← hθ,
    hq.lintegral_measure_mpullback hqd θ hg,
    ← lintegral_indicator_const hq.isOpenMap.isOpen_range.measurableSet]
  refine lintegral_congr fun y ↦ ?_
  by_cases hy : y ∈ range q
  · -- The fibre of `q` through `x` is the isomorphism class of `x`.
    obtain ⟨x, rfl⟩ := hy
    let e : q ⁻¹' {q x} ≃ {y : C | Nonempty ((x : C) ⟶ y)} :=
      { toFun z := ⟨z, (hqU x z).1 z.property.symm⟩
        invFun z := ⟨⟨z, z.property.elim fun a ↦ hinv x.property a⟩, ((hqU x _).2 z.property).symm⟩
        left_inv _ := rfl
        right_inv _ := rfl }
    have : Finite (Aut (x : C)) := Nat.finite_of_card_ne_zero ((hm x x.property).trans_ne hm0)
    rw [indicator_of_mem (mem_range_self x), ← hm x x.property, ← hc.tsum_ofReal_eq_inv hs]
    exact e.tsum_eq fun z ↦ ENNReal.ofReal (c z)
  · rw [indicator_of_notMem hy, preimage_singleton_eq_empty.2 hy]
    exact tsum_empty

/-- **The weighted integral computes the volume of the free part of the coarse space.** Let `C` be a
groupoid whose source map is a local homeomorphism, with a continuous cutoff function and a compact
set of objects meeting every isomorphism class, and let `φ` be a continuous top form, nonnegative
for the orientation `o`. Let `U` be an open set of objects whose automorphism groups all have
`m ≠ 0` elements, closed under isomorphism, whose complement is null for `|φ|`, and let
`q : U → X` be a differentiable local homeomorphism whose fibres are the isomorphism classes, with
`q^* θ` the restriction of `φ`. Then the volume of the image of `q` for `|θ|` is finite, and the
weighted integral of `φ` is `1 / m` times it. -/
theorem measure_range_lt_top_and_weightedIntegral_eq
    {o : Manifold.Orientation I C (Fin k)} {φ : RoughForm I C ℝ k} (hφ : IsSmoothForm I 0 φ)
    (hpos : ∀ x (v : Fin k → TangentSpace I x), 0 ≤ φ.toDensity o x v)
    (hcut : ∃ c : C → ℝ, IsCutoff c ∧ Continuous c)
    (hs : IsLocalHomeomorph (Quiver.Total.left : Quiver.Total C → C))
    (ht : Continuous (Quiver.Total.right : Quiver.Total C → C)) {K : Set C} (hK : IsCompact K)
    (hKC : ∀ y, ∃ x ∈ K, Nonempty (x ⟶ y)) {U : Opens C}
    (hU : φ.measure (U : Set C)ᶜ = 0) {m : ℕ} (hm0 : m ≠ 0) (hm : ∀ x ∈ U, Nat.card (Aut x) = m)
    (hinv : ∀ ⦃x y : C⦄, x ∈ U → (x ⟶ y) → y ∈ U) {q : U → X} (hq : IsLocalHomeomorph q)
    (hqd : MDifferentiable I J q) (hqU : ∀ x y : U, q x = q y ↔ Nonempty ((x : C) ⟶ y))
    {θ : RoughForm J X ℝ k}
    (hθ : mpullback I J q θ = mpullback I I (Subtype.val : U → C) φ) :
    θ.measure (range q) < ⊤ ∧
      weightedIntegral o φ = (m : ℝ)⁻¹ * θ.measure.real (range q) := by
  have hlin {c : C → ℝ} (hc : IsCutoff c) (hcc : Continuous c) :=
    lintegral_ofReal_measure_eq_inv_mul_measure_range hs hU hm0 hm hinv hq hqd hqU hθ hc
      hcc.measurable
  have hcs {c : C → ℝ} (hc : IsCutoff c) := hc.hasCompactSupport ht hK hKC
  refine ⟨?_, weightedIntegral_eq_of_forall_isCutoff o hcut fun c hc hcc ↦ ?_⟩
  · obtain ⟨c, hc, hcc⟩ := hcut
    have := φ.isLocallyFiniteMeasure_measure hφ
    refine ENNReal.lt_top_of_mul_ne_top_right ?_ (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top m))
    rw [← hlin hc hcc]
    exact (hcc.integrable_of_hasCompactSupport (hcs hc)).lintegral_lt_top.ne
  rw [RoughForm.integralTopForm_fun_smul_eq_integral_measure o hφ hpos hcc
    (hcs hc), integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall hc.nonneg) hcc.aestronglyMeasurable,
    hlin hc hcc, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    measureReal_def]

end TauCeti.Quiver
