/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.LocalSobolev.Product
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Lp
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.BundleDistribution.Surjective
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
* if `1 < p < ∞`, `k` is an integer with `k p > n` and the distributional sections of `u` and
  `v` are `H^{k,p}`, then so is that of `y ↦ Q y (u y) (v y)`
  (`TauCeti.SquareChartPartition.memBesselPotential_ofSection_bilin`);
* the same holds for a real order `s ≥ 1` with `s p > n`
  (`TauCeti.SquareChartPartition.memBesselPotential_ofSection_bilin_of_one_le`). When `p ≤ n`
  this covers every order `s > n / p`; the orders `0 < s < 1`, which satisfy `s p > n` only for
  `p > n`, are not treated.

Membership in these spaces with respect to a square chart partition is local regularity at every
point (`TauCeti.SquareChartPartition.memSobolev_iff_forall_isLocallySobolevAt`,
`TauCeti.SquareChartPartition.memBesselPotential_iff_forall_isLocallyMemSobolevAt`), and so the
two statements are the pointwise product rules
`TauCeti.BundleDistribution.isLocallyMemSobolevAt_ofSection_bilin_of_finrank_lt_two_mul`,
`TauCeti.BundleDistribution.isLocallyMemSobolevAt_ofSection_bilin` and
`TauCeti.BundleDistribution.isLocallyMemSobolevAt_ofSection_bilin_of_one_le`. They do not depend
on the partitions: the three bundles may carry different ones.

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

In the same way, for `1 < p < ∞` and a real order `s ≥ 1` with `s p > n`, the multiplication is a
continuous bilinear map `H^{s,p}(Hom(V₁, V₂)) × H^{s,p}(V₁) → H^{s,p}(V₂)`
(`TauCeti.SquareChartPartition.besselPotentialHomMulOfOneLeOfFinrankLtL`), characterized by its
distributional sections
(`besselPotentialToDistribution_besselPotentialHomMulOfOneLeOfFinrankLtL`). Here the spaces
embed in the `Lᵖ` sections `W^{0,p}`. The product of two `Lᵖ` sections need not be locally
integrable when `p < 2`, but the factors are square-integrable by the Sobolev embedding
`H^{s,p} ⊆ H^{s - δ,q} ⊆ H^{0,2}` for an exponent `q ≥ 2`, `δ = n (1 / p - 1 / q) < s`, in
positive dimension (`TauCeti.SquareChartPartition.MemBesselPotential.of_add_of_inv_eq`), while in
dimension zero every section is locally integrable.

## Main declarations

* `TauCeti.SquareChartPartition.memSobolev_ofSection_bilin_of_finrank_lt_two_mul`,
  `TauCeti.SquareChartPartition.memBesselPotential_ofSection_bilin` and
  `TauCeti.SquareChartPartition.memBesselPotential_ofSection_bilin_of_one_le`: the algebra
  properties.
* `TauCeti.SquareChartPartition.sobolevHomMulOfFinrankLtTwoMulL`: continuous multiplication of
  `H^s` sections for `n < 2 s`, with
  `TauCeti.SquareChartPartition.toDistribution_sobolevHomMulOfFinrankLtTwoMulL`.
* `TauCeti.SquareChartPartition.besselPotentialHomMulOfOneLeOfFinrankLtL`: continuous
  multiplication of `H^{s,p}` sections for `s ≥ 1` and `s p > n`, with
  `besselPotentialToDistribution_besselPotentialHomMulOfOneLeOfFinrankLtL`.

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
`Q : W × W' → W₂` be a smooth fibrewise bilinear map, `1 < p < ∞` and `s ≥ 1` a real order with
`s p > n`, where `n` is the dimension of `M`. If the distributional sections of the locally
integrable sections `u` of `W` and `v` of `W'` are `H^{s,p}` with respect to square chart
partitions `A` and `A'`, then the distributional section of `y ↦ Q y (u y) (v y)` is `H^{s,p}`
with respect to every square chart partition `A₂`. When `p ≤ n` every order `s > n / p`
satisfies `s ≥ 1`. -/
theorem memBesselPotential_ofSection_bilin_of_one_le {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
    (hp : 1 < p) {s : ℝ} (hs : 1 ≤ s) (hsp : (finrank ℝ E : ℝ) < s * p)
    (hu : LocallyIntegrableSection I G u) (hv : LocallyIntegrableSection I G' v)
    (huA : A.MemBesselPotential s p (ofSection I G u))
    (hvA : A'.MemBesselPotential s p (ofSection I G' v)) :
    A₂.MemBesselPotential s p (ofSection I G₂ fun y ↦ Q y (u y) (v y)) := by
  have hp' : 1 < (p : ℝ≥0∞) := by exact_mod_cast hp
  rw [A.memBesselPotential_iff_forall_isLocallyMemSobolevAt hp' ENNReal.coe_ne_top] at huA
  rw [A'.memBesselPotential_iff_forall_isLocallyMemSobolevAt hp' ENNReal.coe_ne_top] at hvA
  rw [A₂.memBesselPotential_iff_forall_isLocallyMemSobolevAt hp' ENNReal.coe_ne_top]
  exact fun x ↦
    isLocallyMemSobolevAt_ofSection_bilin_of_one_le hp hs hsp Q hu hv (huA x) (hvA x)

/-- **`H^{k,p}` sections form an algebra above the critical exponent.** Let `Q : W × W' → W₂` be a
smooth fibrewise bilinear map, `1 < p < ∞` and `k` an integer with `k p > n`, where `n` is the
dimension of `M`. If the distributional sections of the locally integrable sections `u` of `W`
and `v` of `W'` are `H^{k,p}` with respect to square chart partitions `A` and `A'`, then the
distributional section of `y ↦ Q y (u y) (v y)` is `H^{k,p}` with respect to every square chart
partition `A₂`. -/
theorem memBesselPotential_ofSection_bilin {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 1 < p)
    {k : ℕ} (hkp : (finrank ℝ E : ℝ) < k * p)
    (hu : LocallyIntegrableSection I G u) (hv : LocallyIntegrableSection I G' v)
    (huA : A.MemBesselPotential k p (ofSection I G u))
    (hvA : A'.MemBesselPotential k p (ofSection I G' v)) :
    A₂.MemBesselPotential k p (ofSection I G₂ fun y ↦ Q y (u y) (v y)) :=
  memBesselPotential_ofSection_bilin_of_one_le A₂ Q hp
    (Nat.one_le_cast.2 <| Nat.pos_of_ne_zero <| by
      rintro rfl
      simp only [Nat.cast_zero, zero_mul] at hkp
      linarith [(finrank ℝ E).cast_nonneg (α := ℝ)]) hkp hu hv huA hvA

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

private theorem sobolevToL2_injective : Function.Injective (sobolevToL2 P A hs) := fun u v huv ↦
  P.toDistribution_injective s (by
    rw [← toBundleDistribution_sobolevToL2 P A hs, huv, toBundleDistribution_sobolevToL2])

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

private theorem besselPotentialToLp_injective :
    Function.Injective (besselPotentialToLp P A hs hp) := fun u v huv ↦
  P.besselPotentialToDistribution_injective (by
    rw [← toBundleDistribution_besselPotentialToLp P A hs hp, huv,
      toBundleDistribution_besselPotentialToLp])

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

/-- The identity of the hom bundle, as the smooth fibrewise bilinear map `(φ, v) ↦ φ v`. -/
private def homApply : Cₛ^∞⟮𝓘(ℝ, E); (F₁ →L[ℝ] F₂) →L[ℝ] F₁ →L[ℝ] F₂,
    fun x ↦ (V₁ x →L[ℝ] V₂ x) →L[ℝ] V₁ x →L[ℝ] V₂ x⟯ :=
  ⟨fun x ↦ ContinuousLinearMap.id ℝ (V₁ x →L[ℝ] V₂ x), contMDiff_id_endomorphism⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [FiniteDimensional ℝ F₁] [ContMDiffVectorBundle ∞ F₁ V₁ 𝓘(ℝ, E)]
  [FiniteDimensional ℝ F₂] [ContMDiffVectorBundle ∞ F₂ V₂ 𝓘(ℝ, E)] in
private theorem homApply_apply (x : M) (φ : V₁ x →L[ℝ] V₂ x) (v : V₁ x) :
    homApply (E := E) (F₁ := F₁) (V₁ := V₁) (F₂ := F₂) (V₂ := V₂) x φ v = φ v :=
  rfl

/-- Products exist: for `α ∈ H^s(Hom(V₁, V₂))` and `ξ ∈ H^s(V₁)` with `n < 2 s`, some element of
`H^s(V₂)` has, as a square-integrable section, chart data the pointwise application of those of
`α` to those of `ξ`. -/
private theorem exists_homProduct (hs : finrank ℝ E < 2 * s) (α : P₁.sobolevSpace s)
    (ξ : P₂.sobolevSpace s) :
    ∃ z : P₃.sobolevSpace s, ∀ i, (A.ofBaseSet h).sectionChartData.chartValueL volume 2 0 i
      (sobolevToL2 P₃ (A.ofBaseSet h) (nonneg_of_finrank_lt_two_mul hs) z)
      =ᵐ[volume.restrict ((A.ofBaseSet h).sectionChartData.image i)]
        (A.ofBaseSet h).sectionChartData.chartProduct (A.hom (𝕜 := ℝ) h).sectionChartData
          A.sectionChartData (ContinuousLinearMap.id ℝ (F₁ →L[ℝ] F₂)) (fun i ↦ i) (fun i ↦ i)
          (sobolevToL2 P₁ (A.hom (𝕜 := ℝ) h) (nonneg_of_finrank_lt_two_mul hs) α)
          (sobolevToL2 P₂ A (nonneg_of_finrank_lt_two_mul hs) ξ) i := by
  have := A.compactSpace
  have hs0 := nonneg_of_finrank_lt_two_mul hs
  set α₀ := sobolevToL2 P₁ (A.hom (𝕜 := ℝ) h) hs0 α
  set ξ₀ := sobolevToL2 P₂ A hs0 ξ
  have hφ := α₀.represents_representative
  have hσ := ξ₀.represents_representative
  have hφl := SobolevSection.locallyIntegrableSection hφ
  have hσl := SobolevSection.locallyIntegrableSection hσ
  -- The representatives have the distributional sections of `α` and `ξ`, which are `H^s`.
  have hα : P₁.MemSobolev s (ofSection 𝓘(ℝ, E) (F₁ →L[ℝ] F₂) α₀.representative) := by
    rw [← toBundleDistribution_eq_ofSection hφ, toBundleDistribution_sobolevToL2]
    exact P₁.memSobolev_toDistribution s α
  have hξ : P₂.MemSobolev s (ofSection 𝓘(ℝ, E) F₁ ξ₀.representative) := by
    rw [← toBundleDistribution_eq_ofSection hσ, toBundleDistribution_sobolevToL2]
    exact P₂.memSobolev_toDistribution s ξ
  have hmem := memSobolev_ofSection_bilin_of_finrank_lt_two_mul P₃ (homApply (V₁ := V₁) (V₂ := V₂))
    hs hφl hσl hα hξ
  have hw : (sobolevToL2 P₃ (A.ofBaseSet h) hs0 (P₃.ofMemSobolev s hmem)).Represents
      fun x ↦ α₀.representative x (ξ₀.representative x) :=
    represents_of_toBundleDistribution_eq (locallyIntegrableSection_apply hφ hσ) (by
      simp only [toBundleDistribution_sobolevToL2, toDistribution_ofMemSobolev, homApply_apply])
  exact ⟨P₃.ofMemSobolev s hmem, fun i ↦ (hw i).trans (chartProduct_hom_ae_eq_coord hφ hσ i).symm⟩

variable (hs : finrank ℝ E < 2 * s)

/-- The product as a continuous bilinear map: the closed graph construction
`TauCeti.SectionChartData.bilinOfAeEqOfInjective` for the embeddings of the `H^s` spaces in the
square-integrable sections. -/
private def homMulL : P₁.sobolevSpace s →L[ℝ] P₂.sobolevSpace s →L[ℝ] P₃.sobolevSpace s :=
  SectionChartData.bilinOfAeEqOfInjective (image_ofBaseSet_subset_image_hom A h)
    (image_ofBaseSet_subset A h)
    (sobolevToL2_injective P₃ (A.ofBaseSet h) (nonneg_of_finrank_lt_two_mul hs))
    (exists_homProduct P₁ P₂ P₃ A h hs)

/-- The distributional section of the product is that of the pointwise product of any locally
integrable representatives. -/
private theorem toDistribution_homMulL [SigmaCompactSpace M] {α : P₁.sobolevSpace s}
    {ξ : P₂.sobolevSpace s} {φ : ∀ x, V₁ x →L[ℝ] V₂ x} {σ : ∀ x, V₁ x}
    (hφ : LocallyIntegrableSection 𝓘(ℝ, E) (F₁ →L[ℝ] F₂) φ)
    (hσ : LocallyIntegrableSection 𝓘(ℝ, E) F₁ σ)
    (hα : P₁.toDistribution s α = ofSection 𝓘(ℝ, E) (F₁ →L[ℝ] F₂) φ)
    (hξ : P₂.toDistribution s ξ = ofSection 𝓘(ℝ, E) F₁ σ) :
    P₃.toDistribution s (homMulL P₁ P₂ P₃ A h hs α ξ) =
      ofSection 𝓘(ℝ, E) F₂ fun x ↦ φ x (σ x) := by
  have hs0 := nonneg_of_finrank_lt_two_mul hs
  have hφ' : (sobolevToL2 P₁ (A.hom (𝕜 := ℝ) h) hs0 α).Represents φ :=
    represents_of_toBundleDistribution_eq hφ (by rw [toBundleDistribution_sobolevToL2, hα])
  have hσ' : (sobolevToL2 P₂ A hs0 ξ).Represents σ :=
    represents_of_toBundleDistribution_eq hσ (by rw [toBundleDistribution_sobolevToL2, hξ])
  have hprod := SectionChartData.chartValueL_bilinOfAeEqOfInjective_ae
    (image_ofBaseSet_subset_image_hom A h) (image_ofBaseSet_subset A h)
    (sobolevToL2_injective P₃ (A.ofBaseSet h) hs0) (exists_homProduct P₁ P₂ P₃ A h hs) α ξ
  rw [← toBundleDistribution_sobolevToL2 P₃ (A.ofBaseSet h) hs0, homMulL,
    toBundleDistribution_eq_ofSection fun i ↦
      (hprod i).trans (chartProduct_hom_ae_eq_coord hφ' hσ' i)]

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

variable (hp : 1 < p) (hs : 1 ≤ s) (hsp : (finrank ℝ E : ℝ) < s * p)

include hsp in
/-- Products exist: for `α ∈ H^{s,p}(Hom(V₁, V₂))` and `ξ ∈ H^{s,p}(V₁)` with `1 < p`, `s ≥ 1`
and `s p > n`, some element of `H^{s,p}(V₂)` has, as an `Lᵖ` section, chart data the pointwise
application of those of `α` to those of `ξ`. -/
private theorem exists_besselPotentialHomProduct (α : P₁.besselPotentialSpace s p)
    (ξ : P₂.besselPotentialSpace s p) :
    ∃ z : P₃.besselPotentialSpace s p, ∀ i,
      (A.ofBaseSet h).sectionChartData.chartValueL volume p 0 i
        (besselPotentialToLp P₃ (A.ofBaseSet h) (zero_le_one.trans hs) hp z)
      =ᵐ[volume.restrict ((A.ofBaseSet h).sectionChartData.image i)]
        (A.ofBaseSet h).sectionChartData.chartProduct (A.hom (𝕜 := ℝ) h).sectionChartData
          A.sectionChartData (ContinuousLinearMap.id ℝ (F₁ →L[ℝ] F₂)) (fun i ↦ i) (fun i ↦ i)
          (besselPotentialToLp P₁ (A.hom (𝕜 := ℝ) h) (zero_le_one.trans hs) hp α)
          (besselPotentialToLp P₂ A (zero_le_one.trans hs) hp ξ) i := by
  have := A.compactSpace
  have hs0 := zero_le_one.trans hs
  set α₀ := besselPotentialToLp P₁ (A.hom (𝕜 := ℝ) h) hs0 hp α
  set ξ₀ := besselPotentialToLp P₂ A hs0 hp ξ
  have hφ := α₀.represents_representative
  have hσ := ξ₀.represents_representative
  have hφl := SobolevSection.locallyIntegrableSection hφ
  have hσl := SobolevSection.locallyIntegrableSection hσ
  -- The representatives have the distributional sections of `α` and `ξ`, which are `H^{s,p}`.
  have hα : P₁.MemBesselPotential s p (ofSection 𝓘(ℝ, E) (F₁ →L[ℝ] F₂) α₀.representative) := by
    rw [← toBundleDistribution_eq_ofSection hφ, toBundleDistribution_besselPotentialToLp]
    exact P₁.memBesselPotential_besselPotentialToDistribution α
  have hξ : P₂.MemBesselPotential s p (ofSection 𝓘(ℝ, E) F₁ ξ₀.representative) := by
    rw [← toBundleDistribution_eq_ofSection hσ, toBundleDistribution_besselPotentialToLp]
    exact P₂.memBesselPotential_besselPotentialToDistribution ξ
  have hmem := memBesselPotential_ofSection_bilin_of_one_le P₃
    (homApply (V₁ := V₁) (V₂ := V₂)) hp hs hsp hφl hσl hα hξ
  have hw : (besselPotentialToLp P₃ (A.ofBaseSet h) hs0 hp
      (P₃.ofMemBesselPotential hmem)).Represents
      fun x ↦ α₀.representative x (ξ₀.representative x) :=
    represents_of_toBundleDistribution_eq
      (locallyIntegrableSection_apply_of_memBesselPotential P₁ P₂ hp hsp hφl hσl hα hξ) (by
        simp only [toBundleDistribution_besselPotentialToLp,
          besselPotentialToDistribution_ofMemBesselPotential, homApply_apply])
  exact ⟨P₃.ofMemBesselPotential hmem,
    fun i ↦ (hw i).trans (chartProduct_hom_ae_eq_coord hφ hσ i).symm⟩

/-- The product as a continuous bilinear map: the closed graph construction
`TauCeti.SectionChartData.bilinOfAeEqOfInjective` for the embeddings of the `H^{s,p}` spaces in
the `Lᵖ` sections. -/
private def besselPotentialHomMulL :
    P₁.besselPotentialSpace s p →L[ℝ] P₂.besselPotentialSpace s p →L[ℝ]
      P₃.besselPotentialSpace s p :=
  SectionChartData.bilinOfAeEqOfInjective (image_ofBaseSet_subset_image_hom A h)
    (image_ofBaseSet_subset A h)
    (besselPotentialToLp_injective P₃ (A.ofBaseSet h) (zero_le_one.trans hs) hp)
    (exists_besselPotentialHomProduct P₁ P₂ P₃ A h hp hs hsp)

/-- The distributional section of the product is that of the pointwise product of any locally
integrable representatives. -/
private theorem besselPotentialToDistribution_besselPotentialHomMulL [SigmaCompactSpace M]
    {α : P₁.besselPotentialSpace s p} {ξ : P₂.besselPotentialSpace s p}
    {φ : ∀ x, V₁ x →L[ℝ] V₂ x} {σ : ∀ x, V₁ x}
    (hφ : LocallyIntegrableSection 𝓘(ℝ, E) (F₁ →L[ℝ] F₂) φ)
    (hσ : LocallyIntegrableSection 𝓘(ℝ, E) F₁ σ)
    (hα : P₁.besselPotentialToDistribution s p α = ofSection 𝓘(ℝ, E) (F₁ →L[ℝ] F₂) φ)
    (hξ : P₂.besselPotentialToDistribution s p ξ = ofSection 𝓘(ℝ, E) F₁ σ) :
    P₃.besselPotentialToDistribution s p (besselPotentialHomMulL P₁ P₂ P₃ A h hp hs hsp α ξ) =
      ofSection 𝓘(ℝ, E) F₂ fun x ↦ φ x (σ x) := by
  have hs0 := zero_le_one.trans hs
  have hφ' : (besselPotentialToLp P₁ (A.hom (𝕜 := ℝ) h) hs0 hp α).Represents φ :=
    represents_of_toBundleDistribution_eq hφ (by
      rw [toBundleDistribution_besselPotentialToLp, hα])
  have hσ' : (besselPotentialToLp P₂ A hs0 hp ξ).Represents σ :=
    represents_of_toBundleDistribution_eq hσ (by
      rw [toBundleDistribution_besselPotentialToLp, hξ])
  have hprod := SectionChartData.chartValueL_bilinOfAeEqOfInjective_ae
    (image_ofBaseSet_subset_image_hom A h) (image_ofBaseSet_subset A h)
    (besselPotentialToLp_injective P₃ (A.ofBaseSet h) hs0 hp)
    (exists_besselPotentialHomProduct P₁ P₂ P₃ A h hp hs hsp) α ξ
  rw [← toBundleDistribution_besselPotentialToLp P₃ (A.ofBaseSet h) hs0 hp,
    besselPotentialHomMulL, toBundleDistribution_eq_ofSection fun i ↦
      (hprod i).trans (chartProduct_hom_ae_eq_coord hφ' hσ' i)]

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
exponent.** On a compact manifold of dimension `n`, let `1 < p < ∞` and let `s ≥ 1` be a real order
with `s p > n`. Applying sections of the hom bundle `Hom(V₁, V₂)` to sections of `V₁` pointwise is
a continuous bilinear map `H^{s,p}(Hom(V₁, V₂)) × H^{s,p}(V₁) → H^{s,p}(V₂)`, for any square chart
partitions `P₁`, `P₂`, `P₃` of the three dual-density bundles defining the Bessel-potential spaces.
So `‖α ξ‖_{H^{s,p}} ≤ C ‖α‖_{H^{s,p}} ‖ξ‖_{H^{s,p}}`. It is characterized by its distributional
sections (`besselPotentialToDistribution_besselPotentialHomMulOfOneLeOfFinrankLtL`): the
product of elements given by locally integrable sections `φ` and `σ` is given by `x ↦ φ x (σ x)`.
When `p ≤ n` every order `s > n / p` satisfies `s ≥ 1`. -/
def besselPotentialHomMulOfOneLeOfFinrankLtL (hp : 1 < p) (hs : 1 ≤ s)
    (hsp : (finrank ℝ E : ℝ) < s * p) :
    P₁.besselPotentialSpace s p →L[ℝ] P₂.besselPotentialSpace s p →L[ℝ]
      P₃.besselPotentialSpace s p :=
  besselPotentialHomMulL P₁ P₂ P₃ (exists_closure_dom_subset_baseSet F₂ V₂).choose
    (exists_closure_dom_subset_baseSet F₂ V₂).choose_spec hp hs hsp

/-- The product `TauCeti.SquareChartPartition.besselPotentialHomMulOfOneLeOfFinrankLtL` of elements
of `H^{s,p}(Hom(V₁, V₂))` and `H^{s,p}(V₁)` whose distributional sections are those of locally
integrable sections `φ` and `σ` has the distributional section of `x ↦ φ x (σ x)`. -/
theorem besselPotentialToDistribution_besselPotentialHomMulOfOneLeOfFinrankLtL (hp : 1 < p)
    (hs : 1 ≤ s) (hsp : (finrank ℝ E : ℝ) < s * p) {α : P₁.besselPotentialSpace s p}
    {ξ : P₂.besselPotentialSpace s p} {φ : ∀ x, V₁ x →L[ℝ] V₂ x} {σ : ∀ x, V₁ x}
    (hφ : LocallyIntegrableSection 𝓘(ℝ, E) (F₁ →L[ℝ] F₂) φ)
    (hσ : LocallyIntegrableSection 𝓘(ℝ, E) F₁ σ)
    (hα : P₁.besselPotentialToDistribution s p α = ofSection 𝓘(ℝ, E) (F₁ →L[ℝ] F₂) φ)
    (hξ : P₂.besselPotentialToDistribution s p ξ = ofSection 𝓘(ℝ, E) F₁ σ) :
    P₃.besselPotentialToDistribution s p
        (P₁.besselPotentialHomMulOfOneLeOfFinrankLtL P₂ P₃ hp hs hsp α ξ) =
      ofSection 𝓘(ℝ, E) F₂ fun x ↦ φ x (σ x) :=
  besselPotentialToDistribution_besselPotentialHomMulL P₁ P₂ P₃ _ _ hp hs hsp hφ hσ hα hξ

end HomMul

end TauCeti.SquareChartPartition
