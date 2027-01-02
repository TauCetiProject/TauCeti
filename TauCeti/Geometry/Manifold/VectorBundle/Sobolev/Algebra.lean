/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Bilinear.SmulRight
public import TauCeti.Geometry.Manifold.VectorBundle.Section.LocalSobolev.Product
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Lp.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.BundleDistribution.Surjective
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Density.BesselPotential.Smooth.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.BundleMap.Lp
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.LowerExponent
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.HomMultiplication.Basic
import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.LocalRep
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic

/-!
# The algebra property of Sobolev spaces of sections

Let `M` be a manifold without boundary modelled on a finite-dimensional real inner product space
`E` of dimension `n`, and let `Q : W × W' → W₂` be a smooth fibrewise bilinear map of vector
bundles over `M`, a smooth section of `Hom(W, Hom(W', W₂))`. On a compact manifold the Sobolev
spaces `H^s` and the Bessel-potential spaces `H^{s,p}` of distributional sections are those of
square chart partitions of the dual-density bundles
(`TauCeti.SquareChartPartition.MemSobolev`, `TauCeti.SquareChartPartition.MemBesselPotential`).
This file proves that `Q` maps these spaces into themselves above the critical order, for locally
integrable sections `u` of `W` and `v` of `W'`:

* if `n < 2 s` and the distributional sections of `u` and `v` are `H^s`, then so is the
  distributional section of `y ↦ Q y (u y) (v y)`
  (`TauCeti.SquareChartPartition.memSobolev_ofSection_bilin_of_finrank_lt_two_mul`);
* if `1 < p < ∞`, `s` is a real order with `s p > n` and the distributional sections of `u` and
  `v` are `H^{s,p}`, then so is that of `y ↦ Q y (u y) (v y)`
  (`TauCeti.SquareChartPartition.memBesselPotential_ofSection_bilin_of_finrank_lt_mul`).

Membership in these spaces with respect to a square chart partition is local regularity at every
point (`TauCeti.SquareChartPartition.memSobolev_iff_forall_isLocallySobolevAt`,
`TauCeti.SquareChartPartition.memBesselPotential_iff_forall_isLocallyMemSobolevAt`), and so the
two statements are the pointwise product rules
`TauCeti.BundleDistribution.isLocallyMemSobolevAt_ofSection_bilin_of_finrank_lt_two_mul` and
`TauCeti.BundleDistribution.isLocallyMemSobolevAt_ofSection_bilin_of_finrank_lt_mul`. They do not
depend on the partitions: the three bundles may carry different ones.

On a compact manifold the multiplication is moreover continuous in the `H^s` norms, in the form in
which coefficients act on sections: for `n < 2 s`, applying sections of the hom bundle
`Hom(V₁, V₂)` to sections of `V₁` pointwise is a continuous bilinear map
`H^s(Hom(V₁, V₂)) × H^s(V₁) → H^s(V₂)` between the Hilbert spaces of square chart partitions
(`TauCeti.SquareChartPartition.sobolevHomMulOfFinrankLtTwoMulL`), so that
`‖α ξ‖_{H^s} ≤ C ‖α‖_{H^s} ‖ξ‖_{H^s}`. It is characterized by its distributional sections
(`TauCeti.SquareChartPartition.toDistribution_sobolevHomMulOfFinrankLtTwoMulL`).

No norm estimate beyond the membership statement is needed: continuity in each variable follows
from the closed graph theorem. As `s ≥ 0`, the `H^s` spaces embed continuously and injectively in
the square-integrable sections `W^{0,2}` of a finite bundle atlas whose charts serve all three
bundles (`TauCeti.SobolevSection.toBesselPotentialSpaceEquiv`), and the product is the closed
graph construction `TauCeti.SectionChartData.bilinOfAeEqOfInjective` for these embeddings, which
uses that the chart data of a limit of products are the products of the chart data of the limits,
almost everywhere (`TauCeti.SectionChartData.chartValueL_ae_eq_of_tendsto`). A section
representing the product is recovered from its distributional section
(`TauCeti.SobolevSection.represents_of_toBundleDistribution_eq`), which needs the product of two
square-integrable sections to be locally integrable (Hölder's inequality).

In the same way, for `1 < p < ∞` and a real order `s` with `s p > n`, the multiplication is a
continuous bilinear map `H^{s,p}(Hom(V₁, V₂)) × H^{s,p}(V₁) → H^{s,p}(V₂)`
(`TauCeti.SquareChartPartition.besselPotentialHomMulOfFinrankLtL`), characterized by its
distributional sections
(`besselPotentialToDistribution_besselPotentialHomMulOfFinrankLtL`). Here the spaces
embed in the `Lᵖ` sections `W^{0,p}`. The product of two `Lᵖ` sections need not be locally
integrable when `p < 2`, but the factors are square-integrable by the Sobolev embedding
`H^{s,p} ⊆ H^{s - δ,q} ⊆ H^{0,2}` for an exponent `q ≥ 2`, `δ = n (1 / p - 1 / q) < s`, in
positive dimension (`TauCeti.SquareChartPartition.MemBesselPotential.of_add_of_inv_eq`), while in
dimension zero every section is locally integrable.

A smooth fibrewise bilinear map `Q : W × W' → W₂` is a smooth bundle map `W → Hom(W', W₂)`, which
acts continuously on `H^s` (`TauCeti.SquareChartPartition.sobolevMapCLM`). Followed by the
multiplication `H^s(Hom(W', W₂)) × H^s(W') → H^s(W₂)` it gives, for `n < 2 s`, the continuous
bilinear map `H^s(W) × H^s(W') → H^s(W₂)` induced by `Q`
(`TauCeti.SquareChartPartition.sobolevBilinOfFinrankLtTwoMulL`), so that
`‖Q(u, v)‖_{H^s} ≤ C ‖u‖_{H^s} ‖v‖_{H^s}`. It sends the elements given by locally integrable
sections `u` and `v` to that given by `y ↦ Q y (u y) (v y)`
(`TauCeti.SquareChartPartition.toDistribution_sobolevBilinOfFinrankLtTwoMulL`); this determines
it, since every element of `H^s`, `s ≥ 0`, is given by a locally integrable section
(`TauCeti.SquareChartPartition.exists_ofSection_eq_toDistribution`). In the same way `Q` induces,
for `1 < p < ∞` and `s p > n`, a continuous bilinear map `H^{s,p}(W) × H^{s,p}(W') → H^{s,p}(W₂)`
(`TauCeti.SquareChartPartition.besselPotentialBilinOfFinrankLtL`).

For the fibrewise scalar multiplication `TauCeti.smulSection` the bilinear map on `H^s` is the
product of an `H^s` function and an `H^s` section, `H^s × H^s(V) → H^s(V)`, `(f, χ) ↦ f χ`
(`TauCeti.SquareChartPartition.sobolevSMulL`); for `V` the trivial line it is the multiplication of
`H^s`. The bilinear map induced by any `Q` is `Q` pointwise on smooth sections, and hence, by
density of the smooth sections, linear over `H^s` functions. In particular `H^s(V)` is a module
over `H^s`.

## Main declarations

* `TauCeti.SquareChartPartition.memSobolev_ofSection_bilin_of_finrank_lt_two_mul` and
  `TauCeti.SquareChartPartition.memBesselPotential_ofSection_bilin_of_finrank_lt_mul`: the
  algebra properties.
* `TauCeti.SquareChartPartition.sobolevHomMulOfFinrankLtTwoMulL`: continuous multiplication of
  `H^s` sections for `n < 2 s`, with
  `TauCeti.SquareChartPartition.toDistribution_sobolevHomMulOfFinrankLtTwoMulL`.
* `TauCeti.SquareChartPartition.besselPotentialHomMulOfFinrankLtL`: continuous multiplication of
  `H^{s,p}` sections for `s p > n`, with
  `besselPotentialToDistribution_besselPotentialHomMulOfFinrankLtL`.
* `TauCeti.SquareChartPartition.sobolevBilinOfFinrankLtTwoMulL`: the continuous bilinear map of
  `H^s` sections induced by a smooth fibrewise bilinear map for `n < 2 s`, with
  `TauCeti.SquareChartPartition.toDistribution_sobolevBilinOfFinrankLtTwoMulL` and, on smooth
  sections, `TauCeti.SquareChartPartition.sobolevBilinOfFinrankLtTwoMulL_ofContMDiffSection`.
* `TauCeti.SquareChartPartition.sobolevBilinOfFinrankLtTwoMulL_swap`: interchanging the variables of
  the fibrewise bilinear map interchanges those of the induced one.
* `TauCeti.SquareChartPartition.sobolevBilinOfFinrankLtTwoMulL_ofContMDiffSection_of_forall_eq`: a
  smooth section acting as a scalar on the fibres acts as that scalar on `H^s`.
* `TauCeti.SquareChartPartition.sobolevBilinOfFinrankLtTwoMulL_assoc`: associativity identities
  between fibrewise bilinear maps hold on `H^s`.
* `TauCeti.SquareChartPartition.inclusion_sobolevBilinOfFinrankLtTwoMulL`: the induced bilinear
  maps commute with lowering the order.
* `TauCeti.SquareChartPartition.sobolevSMulL`: the product of an `H^s` function and an `H^s`
  section, with `TauCeti.SquareChartPartition.toDistribution_sobolevSMulL`.
* `TauCeti.SquareChartPartition.sobolevBilinOfFinrankLtTwoMulL_sobolevSMulL_left`: the bilinear map
  induced by `Q` is linear over `H^s` functions, `Q (f u, v) = f Q (u, v)`.
* `TauCeti.SquareChartPartition.sobolevSMulL_sobolevSMulL`,
  `TauCeti.SquareChartPartition.sobolevSMulL_ofContMDiffSection_of_forall_eq`: `H^s(V)` is a module
  over `H^s`, on which the constant functions act by scalar multiplication.
* `TauCeti.SquareChartPartition.besselPotentialBilinOfFinrankLtL`: the continuous bilinear map of
  `H^{s,p}` sections induced by a smooth fibrewise bilinear map for `s p > n`, with
  `besselPotentialToDistribution_besselPotentialBilinOfFinrankLtL`; the pointwise product is
  locally integrable
  (`TauCeti.SquareChartPartition.locallyIntegrableSection_bilin_of_finrank_lt_mul`).

## References

* M. E. Taylor, *Partial Differential Equations III: Nonlinear Equations*, 2nd ed., Applied
  Mathematical Sciences 117, Springer, 2011, Chapter 13, Proposition 3.7 (the algebra `H^s(ℝⁿ)`,
  `s > n / 2`).
* R. A. Adams and J. J. F. Fournier, *Sobolev Spaces*, 2nd ed., Pure and Applied Mathematics 140,
  Academic Press, 2003, Theorem 4.39 (products).
-/

public section

noncomputable section

open Bundle Module
open scoped ENNReal NNReal Manifold ContDiff

namespace TauCeti.SquareChartPartition

open BundleDistribution

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)]
  [∀ x, TopologicalSpace (W x)] [TopologicalSpace (TotalSpace G W)]
  [FiberBundle G W] [VectorBundle ℝ G W] [ContMDiffVectorBundle ∞ G W I]
  {G' : Type*} [NormedAddCommGroup G'] [NormedSpace ℝ G'] [FiniteDimensional ℝ G']
  {W' : M → Type*} [∀ x, AddCommGroup (W' x)] [∀ x, Module ℝ (W' x)]
  [∀ x, TopologicalSpace (W' x)] [TopologicalSpace (TotalSpace G' W')]
  [FiberBundle G' W'] [VectorBundle ℝ G' W'] [ContMDiffVectorBundle ∞ G' W' I]
  {G₂ : Type*} [NormedAddCommGroup G₂] [NormedSpace ℝ G₂] [FiniteDimensional ℝ G₂]
  {W₂ : M → Type*} [∀ x, AddCommGroup (W₂ x)] [∀ x, Module ℝ (W₂ x)]
  [∀ x, TopologicalSpace (W₂ x)] [TopologicalSpace (TotalSpace G₂ W₂)]
  [FiberBundle G₂ W₂] [VectorBundle ℝ G₂ W₂] [ContMDiffVectorBundle ∞ G₂ W₂ I]
  [∀ x, IsTopologicalAddGroup (W₂ x)] [∀ x, ContinuousSMul ℝ (W₂ x)]
  {κ κ' κ₂ : Type*} [Fintype κ] [Fintype κ'] [Fintype κ₂]
  {A : SquareChartPartition κ I (G →L[ℝ] ℝ) fun x ↦ W x →L[ℝ] DensityBundle I M x}
  {A' : SquareChartPartition κ' I (G' →L[ℝ] ℝ) fun x ↦ W' x →L[ℝ] DensityBundle I M x}
  (A₂ : SquareChartPartition κ₂ I (G₂ →L[ℝ] ℝ) fun x ↦ W₂ x →L[ℝ] DensityBundle I M x)
  (Q : Cₛ^∞⟮I; G →L[ℝ] G' →L[ℝ] G₂, fun x ↦ W x →L[ℝ] W' x →L[ℝ] W₂ x⟯)
  {u : (x : M) → W x} {v : (x : M) → W' x}

/-- **`H^s` sections form an algebra above half the dimension.** Let `Q : W × W' → W₂` be a smooth
fibrewise bilinear map and `n < 2 s`, where `n` is the dimension of `M`, for a real order `s`. If
the distributional sections of the locally integrable sections `u` of `W` and `v` of `W'` are
`H^s` with respect to square chart partitions `A` and `A'`, then the distributional section of
`y ↦ Q y (u y) (v y)` is `H^s` with respect to every square chart partition `A₂`. -/
theorem memSobolev_ofSection_bilin_of_finrank_lt_two_mul {s : ℝ} (hs : finrank ℝ E < 2 * s)
    (hu : LocallyIntegrableSection I G u) (hv : LocallyIntegrableSection I G' v)
    (huA : A.MemSobolev s (ofSection I G u)) (hvA : A'.MemSobolev s (ofSection I G' v)) :
    A₂.MemSobolev s (ofSection I G₂ fun y ↦ Q y (u y) (v y)) := by
  rw [A.memSobolev_iff_forall_isLocallySobolevAt] at huA
  rw [A'.memSobolev_iff_forall_isLocallySobolevAt] at hvA
  rw [A₂.memSobolev_iff_forall_isLocallySobolevAt]
  exact fun x ↦ BundleTest.isLocallyMemSobolevAt_two_iff.1 <|
    isLocallyMemSobolevAt_ofSection_bilin_of_finrank_lt_two_mul hs Q hu hv
      (BundleTest.isLocallyMemSobolevAt_two_iff.2 (huA x))
      (BundleTest.isLocallyMemSobolevAt_two_iff.2 (hvA x))

/-- **`H^{s,p}` sections of real order form an algebra above the critical exponent.** Let
`Q : W × W' → W₂` be a smooth fibrewise bilinear map, `1 < p < ∞` and `s` a real order with
`s p > n`, where `n` is the dimension of `M`. If the distributional sections of the locally
integrable sections `u` of `W` and `v` of `W'` are `H^{s,p}` with respect to square chart
partitions `A` and `A'`, then the distributional section of `y ↦ Q y (u y) (v y)` is `H^{s,p}`
with respect to every square chart partition `A₂`. -/
theorem memBesselPotential_ofSection_bilin_of_finrank_lt_mul {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
    (hp : 1 < p) {s : ℝ} (hsp : (finrank ℝ E : ℝ) < s * p)
    (hu : LocallyIntegrableSection I G u) (hv : LocallyIntegrableSection I G' v)
    (huA : A.MemBesselPotential s p (ofSection I G u))
    (hvA : A'.MemBesselPotential s p (ofSection I G' v)) :
    A₂.MemBesselPotential s p (ofSection I G₂ fun y ↦ Q y (u y) (v y)) := by
  have hp' : 1 < (p : ℝ≥0∞) := by exact_mod_cast hp
  rw [A.memBesselPotential_iff_forall_isLocallyMemSobolevAt hp' ENNReal.coe_ne_top] at huA
  rw [A'.memBesselPotential_iff_forall_isLocallyMemSobolevAt hp' ENNReal.coe_ne_top] at hvA
  rw [A₂.memBesselPotential_iff_forall_isLocallyMemSobolevAt hp' ENNReal.coe_ne_top]
  exact fun x ↦
    isLocallyMemSobolevAt_ofSection_bilin_of_finrank_lt_mul hp hsp Q hu hv (huA x) (hvA x)

end TauCeti.SquareChartPartition

/-! ### Continuous multiplication -/

open Filter MeasureTheory
open scoped Topology

namespace TauCeti.SquareChartPartition

open BundleDistribution FiniteBundleAtlas SobolevSection

section SquareIntegrable

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)]
  {κ : Type*} [Fintype κ]
  (P : SquareChartPartition κ 𝓘(ℝ, E) (F →L[ℝ] ℝ) fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x)
  (A : FiniteBundleAtlas E M F V) {s : ℝ} (hs : 0 ≤ s)

/-- The inclusion of `H^s(V)`, `s ≥ 0`, in the square-integrable sections `W^{0,2}(V)` of a finite
bundle atlas, preserving the distributional section. -/
private def sobolevToL2 : P.sobolevSpace s →L[ℝ] SobolevSection A volume 2 0 :=
  ((toBesselPotentialSpaceEquiv (A := A) (k := 0) P ENNReal.one_lt_two ENNReal.ofNat_ne_top).symm :
      P.besselPotentialSpace ((0 : ℕ) : ℝ) 2 →L[ℝ] SobolevSection A volume 2 0) ∘L
    ((P.besselPotentialSpaceTwoEquivSobolevSpace ((0 : ℕ) : ℝ)).symm :
      P.sobolevSpace ((0 : ℕ) : ℝ) →L[ℝ] P.besselPotentialSpace ((0 : ℕ) : ℝ) 2) ∘L
    P.inclusion (by simpa using hs)

private theorem toBundleDistribution_sobolevToL2 (u : P.sobolevSpace s) :
    toBundleDistribution A volume 2 0 (sobolevToL2 P A hs u) = P.toDistribution s u := by
  simp [sobolevToL2, toBundleDistribution_toBesselPotentialSpaceEquiv_symm,
    besselPotentialToDistribution_besselPotentialSpaceTwoEquivSobolevSpace_symm,
    toDistribution_inclusion]

variable {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 1 < p)

/-- The inclusion of `H^{s,p}(V)`, `s ≥ 0`, `1 < p < ∞`, in the `Lᵖ` sections `W^{0,p}(V)` of a
finite bundle atlas, preserving the distributional section. -/
private def besselPotentialToLp : P.besselPotentialSpace s p →L[ℝ] SobolevSection A volume p 0 :=
  ((toBesselPotentialSpaceEquiv (A := A) (k := 0) P (by exact_mod_cast hp)
      ENNReal.coe_ne_top).symm :
      P.besselPotentialSpace ((0 : ℕ) : ℝ) p →L[ℝ] SobolevSection A volume p 0) ∘L
    P.besselPotentialInclusion (by simpa using hs)

private theorem toBundleDistribution_besselPotentialToLp (u : P.besselPotentialSpace s p) :
    toBundleDistribution A volume p 0 (besselPotentialToLp P A hs hp u) =
      P.besselPotentialToDistribution s p u := by
  simp [besselPotentialToLp, toBundleDistribution_toBesselPotentialSpaceEquiv_symm]

include hp in
/-- In positive dimension `n`, a locally integrable section whose distributional section is
`H^{s,p}` with `1 < p` and `s p > n` is square-integrable: it is represented by an element of
`W^{0,2}(V)`. -/
private theorem exists_represents_of_memBesselPotential [SigmaCompactSpace M]
    (hn : 0 < finrank ℝ E) (hsp : (finrank ℝ E : ℝ) < s * p) {t : ∀ x, V x}
    (ht : LocallyIntegrableSection 𝓘(ℝ, E) F t)
    (htP : P.MemBesselPotential s p (ofSection 𝓘(ℝ, E) F t)) :
    ∃ w : SobolevSection A volume 2 0, w.Represents t := by
  -- The Sobolev embedding `H^{s,p} ⊆ H^{s - δ,q}` for an exponent `q > max p 2`, followed by
  -- `H^{s - δ,q} ⊆ H^{0,2}`, which needs `s - δ ≥ 0`.
  have hp0 : (0 : ℝ) < p := zero_lt_one.trans (by exact_mod_cast hp)
  have hn0 : (0 : ℝ) < finrank ℝ E := by exact_mod_cast hn
  set q : ℝ≥0 := max p 2 + 1
  have hpq : (p : ℝ) < q := by
    have : p < q := (le_max_left p 2).trans_lt (lt_add_one _)
    exact_mod_cast this
  have h2q : (2 : ℝ≥0∞) ≤ q := by
    have : (2 : ℝ≥0) ≤ q := (le_max_right p 2).trans (le_add_of_nonneg_right zero_le_one)
    exact_mod_cast this
  have : Fact (1 ≤ (q : ℝ≥0∞)) := ⟨one_le_two.trans h2q⟩
  set δ : ℝ := finrank ℝ E * ((p : ℝ)⁻¹ - (q : ℝ)⁻¹)
  have hδ : 0 < δ := mul_pos hn0 (sub_pos.2 (inv_strictAnti₀ hp0 hpq))
  have hpqδ : (q : ℝ)⁻¹ = (p : ℝ)⁻¹ - δ / finrank ℝ E := by
    rw [mul_div_cancel_left₀ _ hn0.ne']
    ring
  have hsδ : ((0 : ℕ) : ℝ) ≤ s - δ := by
    have hδs : δ < s := calc
      δ < finrank ℝ E * (p : ℝ)⁻¹ :=
        mul_lt_mul_of_pos_left (by linarith [inv_pos.2 (hp0.trans hpq)]) hn0
      _ < s := by rwa [← div_eq_mul_inv, div_lt_iff₀ hp0]
    push_cast
    linarith
  have ht2 : P.MemBesselPotential ((0 : ℕ) : ℝ) 2 (ofSection 𝓘(ℝ, E) F t) :=
    (((by rwa [sub_add_cancel] : P.MemBesselPotential (s - δ + δ) p _).of_add_of_inv_eq hδ hp
      hpqδ).mono_exponent ENNReal.one_lt_two ENNReal.coe_ne_top h2q).of_le hsδ
  refine ⟨(toBesselPotentialSpaceEquiv (A := A) (k := 0) P ENNReal.one_lt_two
    ENNReal.ofNat_ne_top).symm (P.ofMemBesselPotential ht2),
    represents_of_toBundleDistribution_eq ht ?_⟩
  rw [toBundleDistribution_toBesselPotentialSpaceEquiv_symm,
    besselPotentialToDistribution_ofMemBesselPotential]

end SquareIntegrable

section HomMul

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  {V₁ : M → Type*} [TopologicalSpace (TotalSpace F₁ V₁)] [∀ x, AddCommGroup (V₁ x)]
  [∀ x, Module ℝ (V₁ x)] [∀ x, TopologicalSpace (V₁ x)] [FiberBundle F₁ V₁]
  [VectorBundle ℝ F₁ V₁] [ContMDiffVectorBundle ∞ F₁ V₁ 𝓘(ℝ, E)]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]
  {V₂ : M → Type*} [TopologicalSpace (TotalSpace F₂ V₂)] [∀ x, AddCommGroup (V₂ x)]
  [∀ x, Module ℝ (V₂ x)] [∀ x, TopologicalSpace (V₂ x)] [FiberBundle F₂ V₂]
  [VectorBundle ℝ F₂ V₂] [∀ x, IsTopologicalAddGroup (V₂ x)] [∀ x, ContinuousSMul ℝ (V₂ x)]
  [ContMDiffVectorBundle ∞ F₂ V₂ 𝓘(ℝ, E)]
  {κ₁ κ₂ κ₃ : Type*} [Fintype κ₁] [Fintype κ₂] [Fintype κ₃]
  (P₁ : SquareChartPartition κ₁ 𝓘(ℝ, E) ((F₁ →L[ℝ] F₂) →L[ℝ] ℝ)
    fun x ↦ (V₁ x →L[ℝ] V₂ x) →L[ℝ] DensityBundle 𝓘(ℝ, E) M x)
  (P₂ : SquareChartPartition κ₂ 𝓘(ℝ, E) (F₁ →L[ℝ] ℝ)
    fun x ↦ V₁ x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x)
  (P₃ : SquareChartPartition κ₃ 𝓘(ℝ, E) (F₂ →L[ℝ] ℝ)
    fun x ↦ V₂ x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x)
  {s : ℝ}

section Atlas

variable (A : FiniteBundleAtlas E M F₁ V₁)
  (h : ∀ i, closure (A.dom i) ⊆ (trivializationAt F₂ V₂ (A.center i)).baseSet)

variable {A h}

omit [T2Space M] [ContMDiffVectorBundle ∞ F₁ V₁ 𝓘(ℝ, E)]
  [ContMDiffVectorBundle ∞ F₂ V₂ 𝓘(ℝ, E)] in
/-- The pointwise application of a square-integrable hom section to a square-integrable section is
locally integrable. -/
private theorem locallyIntegrableSection_apply {α₀ : SobolevSection (A.hom (𝕜 := ℝ) h) volume 2 0}
    {ξ₀ : SobolevSection A volume 2 0} {φ : ∀ x, V₁ x →L[ℝ] V₂ x} {σ : ∀ x, V₁ x}
    (hφ : α₀.Represents φ) (hσ : ξ₀.Represents σ) :
    LocallyIntegrableSection 𝓘(ℝ, E) F₂ fun x ↦ φ x (σ x) := by
  refine (locallyIntegrableSection_iff_of_iUnion_eq_univ 𝓘(ℝ, E) F₂ (A.ofBaseSet h).center
    (A.ofBaseSet h).dom (A.ofBaseSet h).isOpen_dom (A.ofBaseSet h).dom_subset_firstJetBaseSet
    (A.ofBaseSet h).iUnion_dom volume).2 fun i ↦ ?_
  rw [(A.ofBaseSet h).localRep_center, (A.ofBaseSet h).image_extChartAt_center]
  -- Hölder's inequality: the application of an `L²` hom section to an `L²` section is `L¹`.
  have hmem := (ContinuousLinearMap.id ℝ (F₁ →L[ℝ] F₂)).memLp_of_bilin (p := 2) (q := 2) 1
    ((Lp.memLp ((A.hom (𝕜 := ℝ) h).sectionChartData.chartValueL volume 2 0 i α₀)).mono_measure
      (Measure.restrict_mono (image_ofBaseSet_subset_image_hom A h i) le_rfl))
    ((Lp.memLp (A.sectionChartData.chartValueL volume 2 0 i ξ₀)).mono_measure
      (Measure.restrict_mono (image_ofBaseSet_subset A h i) le_rfl))
  have hint : IntegrableOn
      (fun t ↦ (A.hom (𝕜 := ℝ) h).sectionChartData.chartValueL volume 2 0 i α₀ t
        (A.sectionChartData.chartValueL volume 2 0 i ξ₀ t)) ((A.ofBaseSet h).image i) volume :=
    memLp_one_iff_integrable.1 hmem
  exact hint.locallyIntegrableOn.congr ((EventuallyEq.of_eq
    (funext (chartProduct_hom A h α₀ ξ₀ i)).symm).trans (chartProduct_hom_ae_eq_coord hφ hσ i))

variable (A h)

section Embedding

/-! The closed graph construction for any Banach spaces `X₁`, `X₂`, `X₃` embedded continuously
in the `Lᵠ` sections of `Hom(V₁, V₂)`, `V₁` and `V₂`, the last injectively through its
distributional sections `T₃`, in which products of factors lie. -/

variable {A h} [SigmaCompactSpace M] {q : ℝ≥0∞} [Fact (1 ≤ q)] {X₁ X₂ X₃ : Type*}
  [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂]
  [NormedAddCommGroup X₃] [NormedSpace ℝ X₃]
  {e₁ : X₁ →L[ℝ] SobolevSection (A.hom (𝕜 := ℝ) h) volume q 0}
  {e₂ : X₂ →L[ℝ] SobolevSection A volume q 0}
  {e₃ : X₃ →L[ℝ] SobolevSection (A.ofBaseSet h) volume q 0}
  {T₃ : X₃ → BundleDistribution 𝓘(ℝ, E) M F₂ V₂}
  (he₃ : ∀ z, toBundleDistribution (A.ofBaseSet h) volume q 0 (e₃ z) = T₃ z)
  (hm : ∀ (α : X₁) (ξ : X₂) {φ : ∀ x, V₁ x →L[ℝ] V₂ x} {σ : ∀ x, V₁ x},
    (e₁ α).Represents φ → (e₂ ξ).Represents σ →
      LocallyIntegrableSection 𝓘(ℝ, E) F₂ (fun x ↦ φ x (σ x)) ∧
        ∃ z, T₃ z = ofSection 𝓘(ℝ, E) F₂ fun x ↦ φ x (σ x))

omit [ContMDiffVectorBundle ∞ F₁ V₁ 𝓘(ℝ, E)]

include he₃ hm

/-- Products exist: for `α ∈ X₁` and `ξ ∈ X₂`, some `z ∈ X₃` has, under `e₃`, chart data the
pointwise application of those of `e₁ α` to those of `e₂ ξ`. It is the element whose
distributional section is that of the product of representatives (`hm`). -/
private theorem exists_homProduct (α : X₁) (ξ : X₂) :
    ∃ z, ∀ i, (A.ofBaseSet h).sectionChartData.chartValueL volume q 0 i (e₃ z)
      =ᵐ[volume.restrict ((A.ofBaseSet h).sectionChartData.image i)]
        (A.ofBaseSet h).sectionChartData.chartProduct (A.hom (𝕜 := ℝ) h).sectionChartData
          A.sectionChartData (ContinuousLinearMap.id ℝ (F₁ →L[ℝ] F₂)) (fun i ↦ i) (fun i ↦ i)
          (e₁ α) (e₂ ξ) i := by
  have hφ := (e₁ α).represents_representative
  have hσ := (e₂ ξ).represents_representative
  obtain ⟨hl, z, hz⟩ := hm α ξ hφ hσ
  have hw := represents_of_toBundleDistribution_eq hl ((he₃ z).trans hz)
  exact ⟨z, fun i ↦ (hw i).trans (chartProduct_hom_ae_eq_coord hφ hσ i).symm⟩

variable [CompleteSpace X₁] [CompleteSpace X₂] [CompleteSpace X₃]

/-- The product as a continuous bilinear map: the closed graph construction
`TauCeti.SectionChartData.bilinOfAeEqOfInjective` for the embeddings `e₁`, `e₂`, `e₃`, of which
`e₃` is injective since `T₃` is. -/
private def homMulOfEmbedding (hT₃ : Function.Injective T₃) : X₁ →L[ℝ] X₂ →L[ℝ] X₃ :=
  SectionChartData.bilinOfAeEqOfInjective (image_ofBaseSet_subset_image_hom A h)
    (image_ofBaseSet_subset A h) (fun u v huv ↦ hT₃ (by rw [← he₃, huv, he₃]))
    (exists_homProduct he₃ hm)

/-- The distributional section of the product of elements whose images represent sections `φ`
and `σ` is that of `x ↦ φ x (σ x)`. -/
private theorem distribution_homMulOfEmbedding (hT₃ : Function.Injective T₃) {α : X₁} {ξ : X₂}
    {φ : ∀ x, V₁ x →L[ℝ] V₂ x} {σ : ∀ x, V₁ x} (hφ : (e₁ α).Represents φ)
    (hσ : (e₂ ξ).Represents σ) :
    T₃ (homMulOfEmbedding he₃ hm hT₃ α ξ) = ofSection 𝓘(ℝ, E) F₂ fun x ↦ φ x (σ x) := by
  have hprod := SectionChartData.chartValueL_bilinOfAeEqOfInjective_ae
    (image_ofBaseSet_subset_image_hom A h) (image_ofBaseSet_subset A h)
    (fun u v huv ↦ hT₃ (by rw [← he₃, huv, he₃])) (exists_homProduct he₃ hm) α ξ
  rw [← he₃, homMulOfEmbedding, toBundleDistribution_eq_ofSection fun i ↦
    (hprod i).trans (chartProduct_hom_ae_eq_coord hφ hσ i)]

end Embedding

/-- Products of `H^s` sections for `n < 2 s` are `H^s`, and the product of two square-integrable
sections is locally integrable: the hypothesis of the closed graph construction for the
embeddings of the `H^s` spaces in the square-integrable sections. -/
private theorem homProduct_sobolevToL2 [SigmaCompactSpace M] (hs : finrank ℝ E < 2 * s)
    (α : P₁.sobolevSpace s) (ξ : P₂.sobolevSpace s) {φ : ∀ x, V₁ x →L[ℝ] V₂ x} {σ : ∀ x, V₁ x}
    (hφ : (sobolevToL2 P₁ (A.hom (𝕜 := ℝ) h) (nonneg_of_finrank_lt_two_mul hs) α).Represents φ)
    (hσ : (sobolevToL2 P₂ A (nonneg_of_finrank_lt_two_mul hs) ξ).Represents σ) :
    LocallyIntegrableSection 𝓘(ℝ, E) F₂ (fun x ↦ φ x (σ x)) ∧
      ∃ z, P₃.toDistribution s z = ofSection 𝓘(ℝ, E) F₂ fun x ↦ φ x (σ x) := by
  -- `φ` and `σ` have the distributional sections of `α` and `ξ`, which are `H^s`.
  have hα : P₁.MemSobolev s (ofSection 𝓘(ℝ, E) (F₁ →L[ℝ] F₂) φ) := by
    rw [← toBundleDistribution_eq_ofSection hφ, toBundleDistribution_sobolevToL2]
    exact P₁.memSobolev_toDistribution s α
  have hξ : P₂.MemSobolev s (ofSection 𝓘(ℝ, E) F₁ σ) := by
    rw [← toBundleDistribution_eq_ofSection hσ, toBundleDistribution_sobolevToL2]
    exact P₂.memSobolev_toDistribution s ξ
  have hmem := memSobolev_ofSection_bilin_of_finrank_lt_two_mul P₃
    (ContMDiffSection.clmId 𝓘(ℝ, E) (F₁ →L[ℝ] F₂) ∞ (fun x ↦ V₁ x →L[ℝ] V₂ x)) hs
    (SobolevSection.locallyIntegrableSection hφ) (SobolevSection.locallyIntegrableSection hσ) hα hξ
  exact ⟨locallyIntegrableSection_apply hφ hσ, P₃.ofMemSobolev s hmem, by
    simp only [toDistribution_ofMemSobolev, ContMDiffSection.clmId_apply,
      ContinuousLinearMap.id_apply]⟩

variable (hs : finrank ℝ E < 2 * s)

/-- The product as a continuous bilinear map: the closed graph construction
`TauCeti.SectionChartData.bilinOfAeEqOfInjective` for the embeddings of the `H^s` spaces in the
square-integrable sections. -/
private def homMulL [SigmaCompactSpace M] :
    P₁.sobolevSpace s →L[ℝ] P₂.sobolevSpace s →L[ℝ] P₃.sobolevSpace s :=
  homMulOfEmbedding
    (toBundleDistribution_sobolevToL2 P₃ (A.ofBaseSet h) (nonneg_of_finrank_lt_two_mul hs))
    (homProduct_sobolevToL2 P₁ P₂ P₃ A h hs) (P₃.toDistribution_injective s)

/-- The distributional section of the product is that of the pointwise product of any locally
integrable representatives. -/
private theorem toDistribution_homMulL [SigmaCompactSpace M] {α : P₁.sobolevSpace s}
    {ξ : P₂.sobolevSpace s} {φ : ∀ x, V₁ x →L[ℝ] V₂ x} {σ : ∀ x, V₁ x}
    (hφ : LocallyIntegrableSection 𝓘(ℝ, E) (F₁ →L[ℝ] F₂) φ)
    (hσ : LocallyIntegrableSection 𝓘(ℝ, E) F₁ σ)
    (hα : P₁.toDistribution s α = ofSection 𝓘(ℝ, E) (F₁ →L[ℝ] F₂) φ)
    (hξ : P₂.toDistribution s ξ = ofSection 𝓘(ℝ, E) F₁ σ) :
    P₃.toDistribution s (homMulL P₁ P₂ P₃ A h hs α ξ) =
      ofSection 𝓘(ℝ, E) F₂ fun x ↦ φ x (σ x) :=
  distribution_homMulOfEmbedding
    (toBundleDistribution_sobolevToL2 P₃ (A.ofBaseSet h) (nonneg_of_finrank_lt_two_mul hs))
    (homProduct_sobolevToL2 P₁ P₂ P₃ A h hs) (P₃.toDistribution_injective s)
    (represents_of_toBundleDistribution_eq hφ (by rw [toBundleDistribution_sobolevToL2, hα]))
    (represents_of_toBundleDistribution_eq hσ (by rw [toBundleDistribution_sobolevToL2, hξ]))

section BesselPotential

variable {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]

/-- The pointwise application of a locally integrable hom section to a locally integrable section,
whose distributional sections are `H^{s,p}` with `1 < p` and `s p > n`, is locally integrable. -/
private theorem locallyIntegrableSection_apply_of_memBesselPotential [CompactSpace M] (hp : 1 < p)
    (hsp : (finrank ℝ E : ℝ) < s * p) {φ : ∀ x, V₁ x →L[ℝ] V₂ x} {σ : ∀ x, V₁ x}
    (hφ : LocallyIntegrableSection 𝓘(ℝ, E) (F₁ →L[ℝ] F₂) φ)
    (hσ : LocallyIntegrableSection 𝓘(ℝ, E) F₁ σ)
    (hφP : P₁.MemBesselPotential s p (ofSection 𝓘(ℝ, E) (F₁ →L[ℝ] F₂) φ))
    (hσP : P₂.MemBesselPotential s p (ofSection 𝓘(ℝ, E) F₁ σ)) :
    LocallyIntegrableSection 𝓘(ℝ, E) F₂ fun x ↦ φ x (σ x) := by
  rcases (finrank ℝ E).eq_zero_or_pos with hn | hn
  · -- In dimension zero the model space is a point, so every reading is constant.
    have : Subsingleton E := Module.finrank_zero_iff.1 hn
    refine locallyIntegrableSection_def.2 fun x ↦ ?_
    rw [show FirstJetBundle.localRep 𝓘(ℝ, E) F₂ (fun x ↦ φ x (σ x)) x =
        fun _ ↦ FirstJetBundle.localRep 𝓘(ℝ, E) F₂ (fun x ↦ φ x (σ x)) x 0 from
      funext fun t ↦ congrArg _ (Subsingleton.elim t 0)]
    exact locallyIntegrableOn_const _
  -- Otherwise `φ` and `σ` are square-integrable, and Hölder's inequality applies.
  obtain ⟨B, hB⟩ : ∃ B : FiniteBundleAtlas E M F₁ V₁,
      ∀ i, closure (B.dom i) ⊆ (trivializationAt F₂ V₂ (B.center i)).baseSet :=
    exists_closure_dom_subset_baseSet F₂ V₂
  obtain ⟨α₀, hα₀⟩ :=
    exists_represents_of_memBesselPotential P₁ (B.hom (𝕜 := ℝ) hB) hp hn hsp hφ hφP
  obtain ⟨ξ₀, hξ₀⟩ := exists_represents_of_memBesselPotential P₂ B hp hn hsp hσ hσP
  exact locallyIntegrableSection_apply hα₀ hξ₀

variable (hp : 1 < p) (hsp : (finrank ℝ E : ℝ) < s * p)

/-- Products of `H^{s,p}` sections for `1 < p` and `s p > n` are `H^{s,p}`, and locally
integrable: the hypothesis of the closed graph construction for the embeddings of the `H^{s,p}`
spaces in the `Lᵖ` sections. -/
private theorem homProduct_besselPotentialToLp [SigmaCompactSpace M]
    (α : P₁.besselPotentialSpace s p) (ξ : P₂.besselPotentialSpace s p)
    {φ : ∀ x, V₁ x →L[ℝ] V₂ x} {σ : ∀ x, V₁ x}
    (hφ : (besselPotentialToLp P₁ (A.hom (𝕜 := ℝ) h) (pos_of_finrank_lt_mul p.coe_nonneg hsp).le hp
      α).Represents φ)
    (hσ : (besselPotentialToLp P₂ A (pos_of_finrank_lt_mul p.coe_nonneg hsp).le hp
      ξ).Represents σ) :
    LocallyIntegrableSection 𝓘(ℝ, E) F₂ (fun x ↦ φ x (σ x)) ∧
      ∃ z, P₃.besselPotentialToDistribution s p z = ofSection 𝓘(ℝ, E) F₂ fun x ↦ φ x (σ x) := by
  have := A.compactSpace
  have hφl := SobolevSection.locallyIntegrableSection hφ
  have hσl := SobolevSection.locallyIntegrableSection hσ
  -- `φ` and `σ` have the distributional sections of `α` and `ξ`, which are `H^{s,p}`.
  have hα : P₁.MemBesselPotential s p (ofSection 𝓘(ℝ, E) (F₁ →L[ℝ] F₂) φ) := by
    rw [← toBundleDistribution_eq_ofSection hφ, toBundleDistribution_besselPotentialToLp]
    exact P₁.memBesselPotential_besselPotentialToDistribution α
  have hξ : P₂.MemBesselPotential s p (ofSection 𝓘(ℝ, E) F₁ σ) := by
    rw [← toBundleDistribution_eq_ofSection hσ, toBundleDistribution_besselPotentialToLp]
    exact P₂.memBesselPotential_besselPotentialToDistribution ξ
  have hmem := memBesselPotential_ofSection_bilin_of_finrank_lt_mul P₃
    (ContMDiffSection.clmId 𝓘(ℝ, E) (F₁ →L[ℝ] F₂) ∞ (fun x ↦ V₁ x →L[ℝ] V₂ x))
    hp hsp hφl hσl hα hξ
  exact ⟨locallyIntegrableSection_apply_of_memBesselPotential P₁ P₂ hp hsp hφl hσl hα hξ,
    P₃.ofMemBesselPotential hmem, by
      simp only [besselPotentialToDistribution_ofMemBesselPotential, ContMDiffSection.clmId_apply,
      ContinuousLinearMap.id_apply]⟩

/-- The product as a continuous bilinear map: the closed graph construction
`TauCeti.SectionChartData.bilinOfAeEqOfInjective` for the embeddings of the `H^{s,p}` spaces in
the `Lᵖ` sections. -/
private def besselPotentialHomMulL [SigmaCompactSpace M] :
    P₁.besselPotentialSpace s p →L[ℝ] P₂.besselPotentialSpace s p →L[ℝ]
      P₃.besselPotentialSpace s p :=
  homMulOfEmbedding
    (toBundleDistribution_besselPotentialToLp P₃ (A.ofBaseSet h)
      (pos_of_finrank_lt_mul p.coe_nonneg hsp).le hp)
    (homProduct_besselPotentialToLp P₁ P₂ P₃ A h hp hsp)
    P₃.besselPotentialToDistribution_injective

/-- The distributional section of the product is that of the pointwise product of any locally
integrable representatives. -/
private theorem besselPotentialToDistribution_besselPotentialHomMulL [SigmaCompactSpace M]
    {α : P₁.besselPotentialSpace s p} {ξ : P₂.besselPotentialSpace s p}
    {φ : ∀ x, V₁ x →L[ℝ] V₂ x} {σ : ∀ x, V₁ x}
    (hφ : LocallyIntegrableSection 𝓘(ℝ, E) (F₁ →L[ℝ] F₂) φ)
    (hσ : LocallyIntegrableSection 𝓘(ℝ, E) F₁ σ)
    (hα : P₁.besselPotentialToDistribution s p α = ofSection 𝓘(ℝ, E) (F₁ →L[ℝ] F₂) φ)
    (hξ : P₂.besselPotentialToDistribution s p ξ = ofSection 𝓘(ℝ, E) F₁ σ) :
    P₃.besselPotentialToDistribution s p (besselPotentialHomMulL P₁ P₂ P₃ A h hp hsp α ξ) =
      ofSection 𝓘(ℝ, E) F₂ fun x ↦ φ x (σ x) :=
  distribution_homMulOfEmbedding
    (toBundleDistribution_besselPotentialToLp P₃ (A.ofBaseSet h)
      (pos_of_finrank_lt_mul p.coe_nonneg hsp).le hp)
    (homProduct_besselPotentialToLp P₁ P₂ P₃ A h hp hsp)
    P₃.besselPotentialToDistribution_injective
    (represents_of_toBundleDistribution_eq hφ (by
      rw [toBundleDistribution_besselPotentialToLp, hα]))
    (represents_of_toBundleDistribution_eq hσ (by
      rw [toBundleDistribution_besselPotentialToLp, hξ]))

end BesselPotential

end Atlas

variable [CompactSpace M]

/-- **Continuous multiplication of `H^s` sections above half the dimension.** On a compact
manifold of dimension `n`, let `n < 2 s`. Applying sections of the hom bundle `Hom(V₁, V₂)` to
sections of `V₁` pointwise is a continuous bilinear map `H^s(Hom(V₁, V₂)) × H^s(V₁) → H^s(V₂)`,
for any square chart partitions `P₁`, `P₂`, `P₃` of the three dual-density bundles defining the
Sobolev spaces. It is characterized by its distributional sections
(`TauCeti.SquareChartPartition.toDistribution_sobolevHomMulOfFinrankLtTwoMulL`): the product of
elements given by locally integrable sections `φ` and `σ` is given by `x ↦ φ x (σ x)`. -/
def sobolevHomMulOfFinrankLtTwoMulL (hs : finrank ℝ E < 2 * s) :
    P₁.sobolevSpace s →L[ℝ] P₂.sobolevSpace s →L[ℝ] P₃.sobolevSpace s :=
  homMulL P₁ P₂ P₃ (exists_closure_dom_subset_baseSet F₂ V₂).choose
    (exists_closure_dom_subset_baseSet F₂ V₂).choose_spec hs

/-- The product `TauCeti.SquareChartPartition.sobolevHomMulOfFinrankLtTwoMulL` of elements of
`H^s(Hom(V₁, V₂))` and `H^s(V₁)` whose distributional sections are those of locally integrable
sections `φ` and `σ` has the distributional section of `x ↦ φ x (σ x)`. -/
theorem toDistribution_sobolevHomMulOfFinrankLtTwoMulL (hs : finrank ℝ E < 2 * s)
    {α : P₁.sobolevSpace s} {ξ : P₂.sobolevSpace s} {φ : ∀ x, V₁ x →L[ℝ] V₂ x}
    {σ : ∀ x, V₁ x} (hφ : LocallyIntegrableSection 𝓘(ℝ, E) (F₁ →L[ℝ] F₂) φ)
    (hσ : LocallyIntegrableSection 𝓘(ℝ, E) F₁ σ)
    (hα : P₁.toDistribution s α = ofSection 𝓘(ℝ, E) (F₁ →L[ℝ] F₂) φ)
    (hξ : P₂.toDistribution s ξ = ofSection 𝓘(ℝ, E) F₁ σ) :
    P₃.toDistribution s (P₁.sobolevHomMulOfFinrankLtTwoMulL P₂ P₃ hs α ξ) =
      ofSection 𝓘(ℝ, E) F₂ fun x ↦ φ x (σ x) :=
  toDistribution_homMulL P₁ P₂ P₃ _ _ hs hφ hσ hα hξ

variable {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]

/-- **Continuous multiplication of `H^{s,p}` sections of real order above the critical
exponent.** On a compact manifold of dimension `n`, let `1 < p < ∞` and let `s` be a real order
with `s p > n`. Applying sections of the hom bundle `Hom(V₁, V₂)` to sections of `V₁` pointwise is
a continuous bilinear map `H^{s,p}(Hom(V₁, V₂)) × H^{s,p}(V₁) → H^{s,p}(V₂)`, for any square chart
partitions `P₁`, `P₂`, `P₃` of the three dual-density bundles defining the Bessel-potential spaces.
So `‖α ξ‖_{H^{s,p}} ≤ C ‖α‖_{H^{s,p}} ‖ξ‖_{H^{s,p}}`. It is characterized by its distributional
sections (`besselPotentialToDistribution_besselPotentialHomMulOfFinrankLtL`): the product of
elements given by locally integrable sections `φ` and `σ` is given by `x ↦ φ x (σ x)`. -/
def besselPotentialHomMulOfFinrankLtL (hp : 1 < p) (hsp : (finrank ℝ E : ℝ) < s * p) :
    P₁.besselPotentialSpace s p →L[ℝ] P₂.besselPotentialSpace s p →L[ℝ]
      P₃.besselPotentialSpace s p :=
  besselPotentialHomMulL P₁ P₂ P₃ (exists_closure_dom_subset_baseSet F₂ V₂).choose
    (exists_closure_dom_subset_baseSet F₂ V₂).choose_spec hp hsp

/-- The product `TauCeti.SquareChartPartition.besselPotentialHomMulOfFinrankLtL` of elements
of `H^{s,p}(Hom(V₁, V₂))` and `H^{s,p}(V₁)` whose distributional sections are those of locally
integrable sections `φ` and `σ` has the distributional section of `x ↦ φ x (σ x)`. -/
theorem besselPotentialToDistribution_besselPotentialHomMulOfFinrankLtL (hp : 1 < p)
    (hsp : (finrank ℝ E : ℝ) < s * p) {α : P₁.besselPotentialSpace s p}
    {ξ : P₂.besselPotentialSpace s p} {φ : ∀ x, V₁ x →L[ℝ] V₂ x} {σ : ∀ x, V₁ x}
    (hφ : LocallyIntegrableSection 𝓘(ℝ, E) (F₁ →L[ℝ] F₂) φ)
    (hσ : LocallyIntegrableSection 𝓘(ℝ, E) F₁ σ)
    (hα : P₁.besselPotentialToDistribution s p α = ofSection 𝓘(ℝ, E) (F₁ →L[ℝ] F₂) φ)
    (hξ : P₂.besselPotentialToDistribution s p ξ = ofSection 𝓘(ℝ, E) F₁ σ) :
    P₃.besselPotentialToDistribution s p
        (P₁.besselPotentialHomMulOfFinrankLtL P₂ P₃ hp hsp α ξ) =
      ofSection 𝓘(ℝ, E) F₂ fun x ↦ φ x (σ x) :=
  besselPotentialToDistribution_besselPotentialHomMulL P₁ P₂ P₃ _ _ hp hsp hφ hσ hα hξ

end HomMul

/-! ### Fibrewise bilinear maps on `H^s` sections -/

section Bilinear

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [CompactSpace M]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)]
  [∀ x, TopologicalSpace (W x)] [TopologicalSpace (TotalSpace G W)]
  [FiberBundle G W] [VectorBundle ℝ G W] [ContMDiffVectorBundle ∞ G W 𝓘(ℝ, E)]
  {G' : Type*} [NormedAddCommGroup G'] [NormedSpace ℝ G'] [FiniteDimensional ℝ G']
  {W' : M → Type*} [∀ x, AddCommGroup (W' x)] [∀ x, Module ℝ (W' x)]
  [∀ x, TopologicalSpace (W' x)] [TopologicalSpace (TotalSpace G' W')]
  [FiberBundle G' W'] [VectorBundle ℝ G' W'] [ContMDiffVectorBundle ∞ G' W' 𝓘(ℝ, E)]
  {G₂ : Type*} [NormedAddCommGroup G₂] [NormedSpace ℝ G₂] [FiniteDimensional ℝ G₂]
  {W₂ : M → Type*} [∀ x, AddCommGroup (W₂ x)] [∀ x, Module ℝ (W₂ x)]
  [∀ x, TopologicalSpace (W₂ x)] [TopologicalSpace (TotalSpace G₂ W₂)]
  [FiberBundle G₂ W₂] [VectorBundle ℝ G₂ W₂] [ContMDiffVectorBundle ∞ G₂ W₂ 𝓘(ℝ, E)]
  [∀ x, IsTopologicalAddGroup (W₂ x)] [∀ x, ContinuousSMul ℝ (W₂ x)]
  {κ κ' κ₂ : Type*} [Fintype κ] [Fintype κ'] [Fintype κ₂]
  (A : SquareChartPartition κ 𝓘(ℝ, E) (G →L[ℝ] ℝ)
    fun x ↦ W x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x)
  (A' : SquareChartPartition κ' 𝓘(ℝ, E) (G' →L[ℝ] ℝ)
    fun x ↦ W' x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x)
  (A₂ : SquareChartPartition κ₂ 𝓘(ℝ, E) (G₂ →L[ℝ] ℝ)
    fun x ↦ W₂ x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x)
  (Q : Cₛ^∞⟮𝓘(ℝ, E); G →L[ℝ] G' →L[ℝ] G₂, fun x ↦ W x →L[ℝ] W' x →L[ℝ] W₂ x⟯) {s : ℝ}

/-- **Smooth fibrewise bilinear maps on `H^s` sections above half the dimension.** On a compact
manifold of dimension `n`, let `n < 2 s`. A smooth fibrewise bilinear map `Q : W × W' → W₂` induces
a continuous bilinear map `H^s(W) × H^s(W') → H^s(W₂)`, for any square chart partitions `A`, `A'`,
`A₂` of the three dual-density bundles defining the Sobolev spaces. It is characterized by its
distributional sections
(`TauCeti.SquareChartPartition.toDistribution_sobolevBilinOfFinrankLtTwoMulL`): elements given by
locally integrable sections `u` and `v` go to the element given by `y ↦ Q y (u y) (v y)`. -/
def sobolevBilinOfFinrankLtTwoMulL (hs : finrank ℝ E < 2 * s) :
    A.sobolevSpace s →L[ℝ] A'.sobolevSpace s →L[ℝ] A₂.sobolevSpace s :=
  -- An auxiliary partition of the dual-density bundle of `Hom(W', W₂)`.
  let P := (exists_squareChartPartition (I := 𝓘(ℝ, E)) (F := (G' →L[ℝ] G₂) →L[ℝ] ℝ)
    (V := fun x ↦ (W' x →L[ℝ] W₂ x) →L[ℝ] DensityBundle 𝓘(ℝ, E) M x)).choose_spec.some
  P.sobolevHomMulOfFinrankLtTwoMulL A' A₂ hs ∘L A.sobolevMapCLM P Q.contMDiff s

/-- The bilinear map `TauCeti.SquareChartPartition.sobolevBilinOfFinrankLtTwoMulL` induced by `Q`
sends elements of `H^s(W)` and `H^s(W')` whose distributional sections are those of locally
integrable sections `u` and `v` to the element with the distributional section of
`y ↦ Q y (u y) (v y)`. -/
theorem toDistribution_sobolevBilinOfFinrankLtTwoMulL (hs : finrank ℝ E < 2 * s)
    {α : A.sobolevSpace s} {β : A'.sobolevSpace s} {u : ∀ x, W x} {v : ∀ x, W' x}
    (hu : LocallyIntegrableSection 𝓘(ℝ, E) G u) (hv : LocallyIntegrableSection 𝓘(ℝ, E) G' v)
    (hα : A.toDistribution s α = ofSection 𝓘(ℝ, E) G u)
    (hβ : A'.toDistribution s β = ofSection 𝓘(ℝ, E) G' v) :
    A₂.toDistribution s (A.sobolevBilinOfFinrankLtTwoMulL A' A₂ Q hs α β) =
      ofSection 𝓘(ℝ, E) G₂ fun y ↦ Q y (u y) (v y) :=
  toDistribution_sobolevHomMulOfFinrankLtTwoMulL _ A' A₂ hs
    (hu.clm_bundle_apply Q.contMDiff.continuous) hv
    ((A.toDistribution_sobolevMapCLM _ Q.contMDiff α).trans
      (by rw [hα, mapCLM_ofSection _ hu])) hβ

/-- The bilinear map `TauCeti.SquareChartPartition.sobolevBilinOfFinrankLtTwoMulL` induced by `Q`
extends the pointwise application of `Q` to smooth sections. -/
@[simp]
theorem sobolevBilinOfFinrankLtTwoMulL_ofContMDiffSection (hs : finrank ℝ E < 2 * s)
    (a : Cₛ^∞⟮𝓘(ℝ, E); G, W⟯) (σ : Cₛ^∞⟮𝓘(ℝ, E); G', W'⟯) :
    A.sobolevBilinOfFinrankLtTwoMulL A' A₂ Q hs (A.ofContMDiffSection s a)
      (A'.ofContMDiffSection s σ) = A₂.ofContMDiffSection s ((Q.clmApply a).clmApply σ) := by
  refine A₂.toDistribution_injective s ?_
  rw [toDistribution_sobolevBilinOfFinrankLtTwoMulL A A' A₂ Q hs
    (a.contMDiff.continuous.locallyIntegrableSection 𝓘(ℝ, E))
    (σ.contMDiff.continuous.locallyIntegrableSection 𝓘(ℝ, E))
    (A.toDistribution_ofContMDiffSection s a) (A'.toDistribution_ofContMDiffSection s σ),
    toDistribution_ofContMDiffSection]
  congr 1
  ext x
  simp

/-- If the fibrewise bilinear maps `Q : W × W' → W₂` and `Q' : W' × W → W₂` agree after
interchanging the variables, so do the bilinear maps they induce on `H^s` sections. -/
theorem sobolevBilinOfFinrankLtTwoMulL_swap
    {Q : Cₛ^∞⟮𝓘(ℝ, E); G →L[ℝ] G' →L[ℝ] G₂, fun x ↦ W x →L[ℝ] W' x →L[ℝ] W₂ x⟯}
    {Q' : Cₛ^∞⟮𝓘(ℝ, E); G' →L[ℝ] G →L[ℝ] G₂, fun x ↦ W' x →L[ℝ] W x →L[ℝ] W₂ x⟯}
    (hQ : ∀ x v w, Q' x w v = Q x v w) (hs : finrank ℝ E < 2 * s) (α : A.sobolevSpace s)
    (β : A'.sobolevSpace s) :
    A'.sobolevBilinOfFinrankLtTwoMulL A A₂ Q' hs β α =
      A.sobolevBilinOfFinrankLtTwoMulL A' A₂ Q hs α β := by
  have hs0 := nonneg_of_finrank_lt_two_mul hs
  obtain ⟨u, hu, hα⟩ := A.exists_ofSection_eq_toDistribution hs0 α
  obtain ⟨v, hv, hβ⟩ := A'.exists_ofSection_eq_toDistribution hs0 β
  apply A₂.toDistribution_injective s
  rw [A'.toDistribution_sobolevBilinOfFinrankLtTwoMulL A A₂ Q' hs hv hu hβ.symm hα.symm,
    A.toDistribution_sobolevBilinOfFinrankLtTwoMulL A' A₂ Q hs hu hv hα.symm hβ.symm]
  simp only [hQ _ (u _) (v _)]

/-- If the fibrewise bilinear map `Q : W × W → W₂` is symmetric, so is the bilinear map it induces
on `H^s` sections. -/
theorem sobolevBilinOfFinrankLtTwoMulL_comm
    {Q : Cₛ^∞⟮𝓘(ℝ, E); G →L[ℝ] G →L[ℝ] G₂, fun x ↦ W x →L[ℝ] W x →L[ℝ] W₂ x⟯}
    (hQ : ∀ x v w, Q x v w = Q x w v) (hs : finrank ℝ E < 2 * s) (α β : A.sobolevSpace s) :
    A.sobolevBilinOfFinrankLtTwoMulL A A₂ Q hs α β =
      A.sobolevBilinOfFinrankLtTwoMulL A A₂ Q hs β α :=
  A.sobolevBilinOfFinrankLtTwoMulL_swap A A₂ (fun x v w ↦ hQ x w v) hs β α

/-- **The scalar law for fibrewise bilinear maps on `H^s` sections.** If, for the fibrewise bilinear
map `Q : W × W' → W'`, the smooth section `a` acts as multiplication by the constant `c` on the
fibres, then it acts as multiplication by `c` on `H^s(W')`. For `c = 1` this is the unit law. -/
theorem sobolevBilinOfFinrankLtTwoMulL_ofContMDiffSection_of_forall_eq
    [∀ x, IsTopologicalAddGroup (W' x)] [∀ x, ContinuousSMul ℝ (W' x)]
    {Q : Cₛ^∞⟮𝓘(ℝ, E); G →L[ℝ] G' →L[ℝ] G', fun x ↦ W x →L[ℝ] W' x →L[ℝ] W' x⟯}
    {a : Cₛ^∞⟮𝓘(ℝ, E); G, W⟯} {c : ℝ} (h : ∀ x w, Q x (a x) w = c • w)
    (hs : finrank ℝ E < 2 * s) (β : A'.sobolevSpace s) :
    A.sobolevBilinOfFinrankLtTwoMulL A' A' Q hs (A.ofContMDiffSection s a) β = c • β := by
  refine (A'.denseRange_ofContMDiffSection s).induction_on
    (p := fun β ↦ A.sobolevBilinOfFinrankLtTwoMulL A' A' Q hs (A.ofContMDiffSection s a) β =
      c • β) β
    (isClosed_eq (A.sobolevBilinOfFinrankLtTwoMulL A' A' Q hs _).continuous
      (continuous_const_smul c)) fun σ ↦ ?_
  rw [sobolevBilinOfFinrankLtTwoMulL_ofContMDiffSection, ← map_smul]
  congr 1
  ext x
  simp [h]

/-- Lowering the order commutes with the bilinear map of Sobolev spaces induced by `Q`. -/
theorem inclusion_sobolevBilinOfFinrankLtTwoMulL {r : ℝ} (hr : finrank ℝ E < 2 * r)
    (hs : finrank ℝ E < 2 * s) (hrs : r ≤ s) (α : A.sobolevSpace s) (β : A'.sobolevSpace s) :
    A₂.inclusion hrs (A.sobolevBilinOfFinrankLtTwoMulL A' A₂ Q hs α β) =
      A.sobolevBilinOfFinrankLtTwoMulL A' A₂ Q hr (A.inclusion hrs α) (A'.inclusion hrs β) := by
  have hs0 := nonneg_of_finrank_lt_two_mul hs
  obtain ⟨u, hu, hα⟩ := A.exists_ofSection_eq_toDistribution hs0 α
  obtain ⟨v, hv, hβ⟩ := A'.exists_ofSection_eq_toDistribution hs0 β
  apply A₂.toDistribution_injective r
  rw [toDistribution_inclusion,
    A.toDistribution_sobolevBilinOfFinrankLtTwoMulL A' A₂ Q hs hu hv hα.symm hβ.symm,
    A.toDistribution_sobolevBilinOfFinrankLtTwoMulL A' A₂ Q hr hu hv
      ((A.toDistribution_inclusion hrs α).trans hα.symm)
      ((A'.toDistribution_inclusion hrs β).trans hβ.symm)]

/-! ### Fibrewise bilinear maps on `H^{s,p}` sections -/

variable {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]

variable {A A'} in
/-- The image of locally integrable sections `u` and `v`, whose distributional sections are
`H^{s,p}` with `1 < p` and `s p > n`, under a smooth fibrewise bilinear map `Q : W × W' → W₂` is
locally integrable. -/
theorem locallyIntegrableSection_bilin_of_finrank_lt_mul (hp : 1 < p)
    (hsp : (finrank ℝ E : ℝ) < s * p) {u : ∀ x, W x} {v : ∀ x, W' x}
    (hu : LocallyIntegrableSection 𝓘(ℝ, E) G u) (hv : LocallyIntegrableSection 𝓘(ℝ, E) G' v)
    (huA : A.MemBesselPotential s p (ofSection 𝓘(ℝ, E) G u))
    (hvA : A'.MemBesselPotential s p (ofSection 𝓘(ℝ, E) G' v)) :
    LocallyIntegrableSection 𝓘(ℝ, E) G₂ fun y ↦ Q y (u y) (v y) := by
  obtain ⟨_, ⟨P⟩⟩ := exists_squareChartPartition (I := 𝓘(ℝ, E)) (F := (G' →L[ℝ] G₂) →L[ℝ] ℝ)
    (V := fun x ↦ (W' x →L[ℝ] W₂ x) →L[ℝ] DensityBundle 𝓘(ℝ, E) M x)
  refine locallyIntegrableSection_apply_of_memBesselPotential P A' hp hsp
    (hu.clm_bundle_apply Q.contMDiff.continuous) hv ?_ hvA
  rw [← mapCLM_ofSection Q.contMDiff hu]
  exact huA.mapCLM P Q.contMDiff (by exact_mod_cast hp) ENNReal.coe_ne_top

/-- **Smooth fibrewise bilinear maps on `H^{s,p}` sections above the critical exponent.** On a
compact manifold of dimension `n`, let `1 < p < ∞` and let `s` be a real order with `s p > n`. A
smooth fibrewise bilinear map `Q : W × W' → W₂` induces a continuous bilinear map
`H^{s,p}(W) × H^{s,p}(W') → H^{s,p}(W₂)`, for any square chart partitions `A`, `A'`, `A₂` of the
three dual-density bundles defining the Bessel-potential spaces. It is characterized by its
distributional sections (`besselPotentialToDistribution_besselPotentialBilinOfFinrankLtL`):
elements given by locally integrable sections `u` and `v` go to the element given by
`y ↦ Q y (u y) (v y)`. -/
def besselPotentialBilinOfFinrankLtL (hp : 1 < p) (hsp : (finrank ℝ E : ℝ) < s * p) :
    A.besselPotentialSpace s p →L[ℝ] A'.besselPotentialSpace s p →L[ℝ]
      A₂.besselPotentialSpace s p :=
  -- An auxiliary partition of the dual-density bundle of `Hom(W', W₂)`.
  let P := (exists_squareChartPartition (I := 𝓘(ℝ, E)) (F := (G' →L[ℝ] G₂) →L[ℝ] ℝ)
    (V := fun x ↦ (W' x →L[ℝ] W₂ x) →L[ℝ] DensityBundle 𝓘(ℝ, E) M x)).choose_spec.some
  P.besselPotentialHomMulOfFinrankLtL A' A₂ hp hsp ∘L
    A.besselPotentialMapCLM P Q.contMDiff s (by exact_mod_cast hp) ENNReal.coe_ne_top

/-- The bilinear map `TauCeti.SquareChartPartition.besselPotentialBilinOfFinrankLtL` induced by `Q`
sends elements of `H^{s,p}(W)` and `H^{s,p}(W')` whose distributional sections are those of locally
integrable sections `u` and `v` to the element with the distributional section of
`y ↦ Q y (u y) (v y)`. -/
theorem besselPotentialToDistribution_besselPotentialBilinOfFinrankLtL (hp : 1 < p)
    (hsp : (finrank ℝ E : ℝ) < s * p) {α : A.besselPotentialSpace s p}
    {β : A'.besselPotentialSpace s p} {u : ∀ x, W x} {v : ∀ x, W' x}
    (hu : LocallyIntegrableSection 𝓘(ℝ, E) G u) (hv : LocallyIntegrableSection 𝓘(ℝ, E) G' v)
    (hα : A.besselPotentialToDistribution s p α = ofSection 𝓘(ℝ, E) G u)
    (hβ : A'.besselPotentialToDistribution s p β = ofSection 𝓘(ℝ, E) G' v) :
    A₂.besselPotentialToDistribution s p
        (A.besselPotentialBilinOfFinrankLtL A' A₂ Q hp hsp α β) =
      ofSection 𝓘(ℝ, E) G₂ fun y ↦ Q y (u y) (v y) :=
  besselPotentialToDistribution_besselPotentialHomMulOfFinrankLtL _ A' A₂ hp hsp
    (hu.clm_bundle_apply Q.contMDiff.continuous) hv
    ((A.besselPotentialToDistribution_besselPotentialMapCLM _ Q.contMDiff _ _ α).trans
      (by rw [hα, mapCLM_ofSection _ hu])) hβ

/-- If the fibrewise bilinear map `Q : W × W → W₂` is symmetric, so is the bilinear map it induces
on `H^{s,p}` sections. -/
theorem besselPotentialBilinOfFinrankLtL_comm
    {Q : Cₛ^∞⟮𝓘(ℝ, E); G →L[ℝ] G →L[ℝ] G₂, fun x ↦ W x →L[ℝ] W x →L[ℝ] W₂ x⟯}
    (hQ : ∀ x v w, Q x v w = Q x w v) (hp : 1 < p) (hsp : (finrank ℝ E : ℝ) < s * p)
    (α β : A.besselPotentialSpace s p) :
    A.besselPotentialBilinOfFinrankLtL A A₂ Q hp hsp α β =
      A.besselPotentialBilinOfFinrankLtL A A₂ Q hp hsp β α := by
  have hs0 := (pos_of_finrank_lt_mul p.coe_nonneg hsp).le
  have hp' : 1 < (p : ℝ≥0∞) := by exact_mod_cast hp
  obtain ⟨u, hu, hα⟩ :=
    A.exists_ofSection_eq_besselPotentialToDistribution hs0 hp' ENNReal.coe_ne_top α
  obtain ⟨v, hv, hβ⟩ :=
    A.exists_ofSection_eq_besselPotentialToDistribution hs0 hp' ENNReal.coe_ne_top β
  apply A₂.besselPotentialToDistribution_injective
  rw [A.besselPotentialToDistribution_besselPotentialBilinOfFinrankLtL A A₂ Q hp hsp hu hv
      hα.symm hβ.symm,
    A.besselPotentialToDistribution_besselPotentialBilinOfFinrankLtL A A₂ Q hp hsp hv hu
      hβ.symm hα.symm]
  simp only [hQ _ (u _) (v _)]

end Bilinear

/-! ### Associativity -/

section Assoc

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [CompactSpace M]
  {G₁ : Type*} [NormedAddCommGroup G₁] [NormedSpace ℝ G₁] [FiniteDimensional ℝ G₁]
  {W₁ : M → Type*} [∀ x, AddCommGroup (W₁ x)] [∀ x, Module ℝ (W₁ x)]
  [∀ x, TopologicalSpace (W₁ x)] [TopologicalSpace (TotalSpace G₁ W₁)]
  [FiberBundle G₁ W₁] [VectorBundle ℝ G₁ W₁] [ContMDiffVectorBundle ∞ G₁ W₁ 𝓘(ℝ, E)]
  {G₂ : Type*} [NormedAddCommGroup G₂] [NormedSpace ℝ G₂] [FiniteDimensional ℝ G₂]
  {W₂ : M → Type*} [∀ x, AddCommGroup (W₂ x)] [∀ x, Module ℝ (W₂ x)]
  [∀ x, TopologicalSpace (W₂ x)] [TopologicalSpace (TotalSpace G₂ W₂)]
  [FiberBundle G₂ W₂] [VectorBundle ℝ G₂ W₂] [ContMDiffVectorBundle ∞ G₂ W₂ 𝓘(ℝ, E)]
  {G₃ : Type*} [NormedAddCommGroup G₃] [NormedSpace ℝ G₃] [FiniteDimensional ℝ G₃]
  {W₃ : M → Type*} [∀ x, AddCommGroup (W₃ x)] [∀ x, Module ℝ (W₃ x)]
  [∀ x, TopologicalSpace (W₃ x)] [TopologicalSpace (TotalSpace G₃ W₃)]
  [FiberBundle G₃ W₃] [VectorBundle ℝ G₃ W₃] [ContMDiffVectorBundle ∞ G₃ W₃ 𝓘(ℝ, E)]
  {G₁₂ : Type*} [NormedAddCommGroup G₁₂] [NormedSpace ℝ G₁₂] [FiniteDimensional ℝ G₁₂]
  {W₁₂ : M → Type*} [∀ x, AddCommGroup (W₁₂ x)] [∀ x, Module ℝ (W₁₂ x)]
  [∀ x, TopologicalSpace (W₁₂ x)] [TopologicalSpace (TotalSpace G₁₂ W₁₂)]
  [FiberBundle G₁₂ W₁₂] [VectorBundle ℝ G₁₂ W₁₂] [ContMDiffVectorBundle ∞ G₁₂ W₁₂ 𝓘(ℝ, E)]
  [∀ x, IsTopologicalAddGroup (W₁₂ x)] [∀ x, ContinuousSMul ℝ (W₁₂ x)]
  {G₂₃ : Type*} [NormedAddCommGroup G₂₃] [NormedSpace ℝ G₂₃] [FiniteDimensional ℝ G₂₃]
  {W₂₃ : M → Type*} [∀ x, AddCommGroup (W₂₃ x)] [∀ x, Module ℝ (W₂₃ x)]
  [∀ x, TopologicalSpace (W₂₃ x)] [TopologicalSpace (TotalSpace G₂₃ W₂₃)]
  [FiberBundle G₂₃ W₂₃] [VectorBundle ℝ G₂₃ W₂₃] [ContMDiffVectorBundle ∞ G₂₃ W₂₃ 𝓘(ℝ, E)]
  [∀ x, IsTopologicalAddGroup (W₂₃ x)] [∀ x, ContinuousSMul ℝ (W₂₃ x)]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)]
  [∀ x, TopologicalSpace (W x)] [TopologicalSpace (TotalSpace G W)]
  [FiberBundle G W] [VectorBundle ℝ G W] [ContMDiffVectorBundle ∞ G W 𝓘(ℝ, E)]
  [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)]
  {κ₁ κ₂ κ₃ κ₁₂ κ₂₃ κ : Type*} [Fintype κ₁] [Fintype κ₂] [Fintype κ₃] [Fintype κ₁₂]
  [Fintype κ₂₃] [Fintype κ]
  {A₁ : SquareChartPartition κ₁ 𝓘(ℝ, E) (G₁ →L[ℝ] ℝ)
    fun x ↦ W₁ x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x}
  {A₂ : SquareChartPartition κ₂ 𝓘(ℝ, E) (G₂ →L[ℝ] ℝ)
    fun x ↦ W₂ x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x}
  {A₃ : SquareChartPartition κ₃ 𝓘(ℝ, E) (G₃ →L[ℝ] ℝ)
    fun x ↦ W₃ x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x}
  {A₁₂ : SquareChartPartition κ₁₂ 𝓘(ℝ, E) (G₁₂ →L[ℝ] ℝ)
    fun x ↦ W₁₂ x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x}
  {A₂₃ : SquareChartPartition κ₂₃ 𝓘(ℝ, E) (G₂₃ →L[ℝ] ℝ)
    fun x ↦ W₂₃ x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x}
  {A : SquareChartPartition κ 𝓘(ℝ, E) (G →L[ℝ] ℝ)
    fun x ↦ W x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x}
  {s : ℝ}

/-- **Associativity of fibrewise bilinear maps on `H^s` sections.** If smooth fibrewise bilinear
maps satisfy `Q (P (u, v), w) = Q' (u, P' (v, w))`, then so do the bilinear maps they induce on
`H^s` sections, for `dim M < 2 s`. -/
theorem sobolevBilinOfFinrankLtTwoMulL_assoc
    {P : Cₛ^∞⟮𝓘(ℝ, E); G₁ →L[ℝ] G₂ →L[ℝ] G₁₂, fun x ↦ W₁ x →L[ℝ] W₂ x →L[ℝ] W₁₂ x⟯}
    {Q : Cₛ^∞⟮𝓘(ℝ, E); G₁₂ →L[ℝ] G₃ →L[ℝ] G, fun x ↦ W₁₂ x →L[ℝ] W₃ x →L[ℝ] W x⟯}
    {P' : Cₛ^∞⟮𝓘(ℝ, E); G₂ →L[ℝ] G₃ →L[ℝ] G₂₃, fun x ↦ W₂ x →L[ℝ] W₃ x →L[ℝ] W₂₃ x⟯}
    {Q' : Cₛ^∞⟮𝓘(ℝ, E); G₁ →L[ℝ] G₂₃ →L[ℝ] G, fun x ↦ W₁ x →L[ℝ] W₂₃ x →L[ℝ] W x⟯}
    (h : ∀ x u v w, Q x (P x u v) w = Q' x u (P' x v w)) (hs : finrank ℝ E < 2 * s)
    (u : A₁.sobolevSpace s) (v : A₂.sobolevSpace s) (w : A₃.sobolevSpace s) :
    A₁₂.sobolevBilinOfFinrankLtTwoMulL A₃ A Q hs
        (A₁.sobolevBilinOfFinrankLtTwoMulL A₂ A₁₂ P hs u v) w =
      A₁.sobolevBilinOfFinrankLtTwoMulL A₂₃ A Q' hs u
        (A₂.sobolevBilinOfFinrankLtTwoMulL A₃ A₂₃ P' hs v w) := by
  -- Both sides are continuous in each of the three variables, and agree on smooth sections.
  set p := A₁.sobolevBilinOfFinrankLtTwoMulL A₂ A₁₂ P hs
  set q := A₁₂.sobolevBilinOfFinrankLtTwoMulL A₃ A Q hs
  set p' := A₂.sobolevBilinOfFinrankLtTwoMulL A₃ A₂₃ P' hs
  set q' := A₁.sobolevBilinOfFinrankLtTwoMulL A₂₃ A Q' hs
  refine (A₃.denseRange_ofContMDiffSection s).induction_on
    (p := fun w ↦ q (p u v) w = q' u (p' v w)) w
    (isClosed_eq (q (p u v)).continuous (q' u ∘L p' v).continuous) fun τ ↦ ?_
  refine (A₂.denseRange_ofContMDiffSection s).induction_on
    (p := fun v ↦ q (p u v) (A₃.ofContMDiffSection s τ) =
      q' u (p' v (A₃.ofContMDiffSection s τ))) v
    (isClosed_eq (q.flip _ ∘L p u).continuous (q' u ∘L p'.flip _).continuous) fun σ ↦ ?_
  refine (A₁.denseRange_ofContMDiffSection s).induction_on
    (p := fun u ↦ q (p u (A₂.ofContMDiffSection s σ)) (A₃.ofContMDiffSection s τ) =
      q' u (p' (A₂.ofContMDiffSection s σ) (A₃.ofContMDiffSection s τ))) u
    (isClosed_eq (q.flip _ ∘L p.flip _).continuous (q'.flip _).continuous) fun ρ ↦ ?_
  simp only [p, q, p', q', sobolevBilinOfFinrankLtTwoMulL_ofContMDiffSection]
  congr 1
  ext x
  simp [h]

end Assoc

section Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [CompactSpace M] {ι κ : Type*} [Fintype ι] [Fintype κ]
  (A : SquareChartPartition ι 𝓘(ℝ, E) (ℝ →L[ℝ] ℝ)
    fun x : M ↦ Trivial M ℝ x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x) {s : ℝ}

/-! ### Multiplication by functions -/

section Smul

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)]
  (B : SquareChartPartition κ 𝓘(ℝ, E) (F →L[ℝ] ℝ)
    fun x : M ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x)

/-- **The product of a Sobolev function and a Sobolev section.** On a compact manifold of dimension
`n` and for `n < 2 s`, the continuous bilinear map `H^s × H^s(V) → H^s(V)`, `(f, χ) ↦ f χ`. -/
def sobolevSMulL (hs : finrank ℝ E < 2 * s) :
    A.sobolevSpace s →L[ℝ] B.sobolevSpace s →L[ℝ] B.sobolevSpace s :=
  A.sobolevBilinOfFinrankLtTwoMulL B B (smulSection 𝓘(ℝ, E) F V ∞) hs

variable {A B}

/-- If `f` and `χ` are given by a locally integrable function `u` and a locally integrable section
`v`, then `f χ` is given by the section `x ↦ u(x) v(x)`. -/
theorem toDistribution_sobolevSMulL (hs : finrank ℝ E < 2 * s) {f : A.sobolevSpace s}
    {χ : B.sobolevSpace s} {u : M → ℝ} {v : ∀ x, V x}
    (hu : LocallyIntegrableSection 𝓘(ℝ, E) ℝ (W := Trivial M ℝ) u)
    (hv : LocallyIntegrableSection 𝓘(ℝ, E) F v)
    (hf : A.toDistribution s f = ofSection 𝓘(ℝ, E) ℝ (W := Trivial M ℝ) u)
    (hχ : B.toDistribution s χ = ofSection 𝓘(ℝ, E) F v) :
    B.toDistribution s (A.sobolevSMulL B hs f χ) = ofSection 𝓘(ℝ, E) F fun x ↦ u x • v x := by
  rw [sobolevSMulL, A.toDistribution_sobolevBilinOfFinrankLtTwoMulL B B _ hs hu hv hf hχ]
  simp only [smulSection_apply]

/-- On smooth functions and sections, `TauCeti.SquareChartPartition.sobolevSMulL` is the pointwise
product. -/
@[simp]
theorem sobolevSMulL_ofContMDiffSection (hs : finrank ℝ E < 2 * s)
    (f : Cₛ^∞⟮𝓘(ℝ, E); ℝ, Trivial M ℝ⟯) (σ : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯) :
    A.sobolevSMulL B hs (A.ofContMDiffSection s f) (B.ofContMDiffSection s σ) =
      B.ofContMDiffSection s (((smulSection 𝓘(ℝ, E) F V ∞).clmApply f).clmApply σ) :=
  A.sobolevBilinOfFinrankLtTwoMulL_ofContMDiffSection B B _ hs f σ

/-- The multiplication of `H^s` functions is commutative. -/
theorem sobolevSMulL_comm (hs : finrank ℝ E < 2 * s) (f g : A.sobolevSpace s) :
    A.sobolevSMulL A hs f g = A.sobolevSMulL A hs g f :=
  A.sobolevBilinOfFinrankLtTwoMulL_comm A (fun x v w ↦ by simp [mul_comm]) hs f g

/-- **Constant functions** act by scalar multiplication: if the smooth function `v` takes the
constant value `c`, then `v χ = c χ`. For `c = 1` this is the unit law. -/
theorem sobolevSMulL_ofContMDiffSection_of_forall_eq (hs : finrank ℝ E < 2 * s)
    {v : Cₛ^∞⟮𝓘(ℝ, E); ℝ, Trivial M ℝ⟯} {c : ℝ} (hv : ∀ x, v x = c) (χ : B.sobolevSpace s) :
    A.sobolevSMulL B hs (A.ofContMDiffSection s v) χ = c • χ :=
  A.sobolevBilinOfFinrankLtTwoMulL_ofContMDiffSection_of_forall_eq B
    (fun x w ↦ by simp [hv]) hs χ

end Smul

/-! ### Linearity over functions -/

section Linear

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)]
  {G' : Type*} [NormedAddCommGroup G'] [NormedSpace ℝ G'] [FiniteDimensional ℝ G']
  {W' : M → Type*} [∀ x, AddCommGroup (W' x)] [∀ x, Module ℝ (W' x)]
  [∀ x, TopologicalSpace (W' x)] [TopologicalSpace (TotalSpace G' W')]
  [FiberBundle G' W'] [VectorBundle ℝ G' W'] [ContMDiffVectorBundle ∞ G' W' 𝓘(ℝ, E)]
  {G₂ : Type*} [NormedAddCommGroup G₂] [NormedSpace ℝ G₂] [FiniteDimensional ℝ G₂]
  {W₂ : M → Type*} [∀ x, AddCommGroup (W₂ x)] [∀ x, Module ℝ (W₂ x)]
  [∀ x, TopologicalSpace (W₂ x)] [TopologicalSpace (TotalSpace G₂ W₂)]
  [FiberBundle G₂ W₂] [VectorBundle ℝ G₂ W₂] [ContMDiffVectorBundle ∞ G₂ W₂ 𝓘(ℝ, E)]
  [∀ x, IsTopologicalAddGroup (W₂ x)] [∀ x, ContinuousSMul ℝ (W₂ x)]
  {κ' κ₂ : Type*} [Fintype κ'] [Fintype κ₂]
  {A} {B : SquareChartPartition κ 𝓘(ℝ, E) (F →L[ℝ] ℝ)
    fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x}
  {B' : SquareChartPartition κ' 𝓘(ℝ, E) (G' →L[ℝ] ℝ)
    fun x ↦ W' x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x}
  {B₂ : SquareChartPartition κ₂ 𝓘(ℝ, E) (G₂ →L[ℝ] ℝ)
    fun x ↦ W₂ x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x}

/-- **Linearity over functions.** The bilinear map of `H^s` sections induced by a smooth fibrewise
bilinear map `Q` is linear over `H^s` functions in its first argument: `Q (f u, v) = f Q (u, v)` for
`f ∈ H^s`, `u ∈ H^s(V)` and `v ∈ H^s(W')`. -/
theorem sobolevBilinOfFinrankLtTwoMulL_sobolevSMulL_left
    (Q : Cₛ^∞⟮𝓘(ℝ, E); F →L[ℝ] G' →L[ℝ] G₂, fun x ↦ V x →L[ℝ] W' x →L[ℝ] W₂ x⟯)
    (hs : finrank ℝ E < 2 * s) (f : A.sobolevSpace s) (u : B.sobolevSpace s)
    (v : B'.sobolevSpace s) :
    B.sobolevBilinOfFinrankLtTwoMulL B' B₂ Q hs (A.sobolevSMulL B hs f u) v =
      A.sobolevSMulL B₂ hs f (B.sobolevBilinOfFinrankLtTwoMulL B' B₂ Q hs u v) :=
  sobolevBilinOfFinrankLtTwoMulL_assoc (fun x c u v ↦ by simp) hs f u v

/-- **Associativity**: `f (g χ) = (f g) χ` for `f, g ∈ H^s` and `χ ∈ H^s(V)`. -/
theorem sobolevSMulL_sobolevSMulL (hs : finrank ℝ E < 2 * s) (f g : A.sobolevSpace s)
    (χ : B.sobolevSpace s) :
    A.sobolevSMulL B hs f (A.sobolevSMulL B hs g χ) =
      A.sobolevSMulL B hs (A.sobolevSMulL A hs f g) χ :=
  (sobolevBilinOfFinrankLtTwoMulL_sobolevSMulL_left _ hs f g χ).symm

end Linear

end Module

end TauCeti.SquareChartPartition
