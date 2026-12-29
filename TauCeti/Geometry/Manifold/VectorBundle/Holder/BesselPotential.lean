/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Holder.Inclusion
public import TauCeti.Geometry.Manifold.VectorBundle.Holder.Little.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Holder.Zygmund
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.BundleDistribution.BesselPotential
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Density.Besov.Smooth
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Lp.ContMDiffSection
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Morrey
import TauCeti.Geometry.Manifold.VectorBundle.Holder.Little.Zygmund

/-!
# The Hölder embeddings of the spaces `H^{s,p}` and `B^s_{p,q}` of sections

Let `V → M` be a smooth real vector bundle with finite-dimensional model fibre over a compact
manifold without boundary of dimension `n`. Let `B` be a square chart partition of the dual-density
bundle `V →L |Λ|`, which defines the Besov spaces `B^s_{p,q}(V)`
(`TauCeti.SquareChartPartition.besovSpace`) and the Bessel-potential spaces `H^{s,p}(V)`
(`TauCeti.SquareChartPartition.besselPotentialSpace`) of distributional sections of `V`, and let `A`
be a finite bundle atlas of `V`, which defines the Hölder spaces `C^{k,α}(V)` of sections
(`TauCeti.HolderSection`). For every real order `s`, all `1 ≤ p, q ≤ ∞` and `0 < α < 1` with

`k + α ≤ s - n / p`,

the elements of `B^s_{p,q}(V)` and of `H^{s,p}(V)` are sections of class `C^{k,α}`, and sending an
element to its section is a bounded operator
(`TauCeti.SquareChartPartition.besovToHolderSection`,
`TauCeti.SquareChartPartition.besselPotentialToHolderSection`). For `p = ∞`, `n / p` is read as `0`.

* **Characterization.** The section of an element is the only continuous section with the
  represented distributional section
  (`TauCeti.SquareChartPartition.toSection_besselPotentialToHolderSection_eq_of_ofSection_eq`). So
  it does not depend on `k`, `α`, `A` or `B`, and it is unchanged by the inclusions between the
  spaces. On the integer-order Sobolev spaces `W^{m,p}(V)` with `1 < p < ∞` it is the continuous
  representative of Morrey's embedding
  (`TauCeti.SobolevSection.toSection_besselPotentialToHolderSection_toBesselPotentialSpace`).
* **Compactness.** Into a Hölder space with a smaller exponent `β < α` the embeddings are compact.
  This includes `β = 0`, the space of `C^k` sections. So the embeddings themselves are compact on
  the strict margin `k + α < s - n / p`
  (`TauCeti.SquareChartPartition.isCompactOperator_besselPotentialToHolderSection`).
* **Little Hölder spaces.** The embedding of `B^s_{p,q}(V)` for `q < ∞`, and that of `H^{s,p}(V)`
  for `p < ∞`, take values in the little Hölder space `h^{k,α}(V)`, the closure of the smooth
  sections in `C^{k,α}(V)`
  (`TauCeti.SquareChartPartition.besovToHolderSection_mem_littleHolder`,
  `TauCeti.SquareChartPartition.besselPotentialToHolderSection_mem_littleHolder`).

The embedding of `B^s_{p,q}(V)` is the composition of the Bernstein embedding
`B^s_{p,q}(V) ⊆ B^{s - n/p}_{∞,q}(V)`
(`TauCeti.SquareChartPartition.besovInclusionOfExponentLE`), the inclusion
`B^{s - n/p}_{∞,q}(V) ⊆ B^{k+α}_{∞,∞}(V)` and the identification `B^{k+α}_{∞,∞}(V) = C^{k,α}(V)`
(`TauCeti.FiniteBundleAtlas.holderSectionEquivBesovSpace`). The embedding of `H^{s,p}(V)` follows
from `H^{s,p}(V) ⊆ B^s_{p,∞}(V)`. Compactness is that of the inclusions between the Hölder spaces
(`TauCeti.HolderSection.isCompactOperator_inclusionL_of_le_one`). For the little Hölder spaces, the
represented distributional section lies in the little Hölder–Zygmund space `b^{k+α}_{∞,∞}`, which
corresponds to `h^{k,α}(V)`
(`TauCeti.HolderSection.memLittleBesov_ofSection_toSection_iff_mem_littleHolder`).

## References

* J. Bergh and J. Löfström, *Interpolation Spaces: An Introduction*, Springer, 1976, Theorem 6.5.1
  (the embeddings of Besov and Bessel-potential spaces on `ℝⁿ`).
* H. Triebel, *Theory of Function Spaces II*, Birkhäuser, 1992, Chapter 7 (function spaces on
  manifolds, defined through localization in charts).
* R. A. Adams and J. J. F. Fournier, *Sobolev Spaces*, 2nd ed., Academic Press, 2003, Theorem 4.12,
  Part II, and Theorem 6.3, Part IV (the embeddings into Hölder spaces and their compactness on
  strict exponent margins).
-/

public section

noncomputable section

open Bundle MeasureTheory Module
open scoped Manifold ContDiff ENNReal NNReal

universe u

namespace TauCeti

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)] {κ : Type*} [Fintype κ]

namespace SquareChartPartition

variable (B : SquareChartPartition κ 𝓘(ℝ, E) (F →L[ℝ] ℝ)
    (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x))
  (φ : ContDiffBump (0 : E)) (A : FiniteBundleAtlas E M F V)
  {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {k : ℕ} {α β : ℝ≥0}

section SigmaCompactSpace

variable [SigmaCompactSpace M]

/-! ### The embedding of `B^s_{p,q}(V)` -/

variable (q k) in
/-- **The Hölder embedding `B^s_{p,q}(V) ⊆ C^{k,α}(V)`.** For `0 < α < 1` and `k + α ≤ s - n / p`,
where `n` is the dimension of `M`, the bounded operator sending an element of the Besov space
`B^s_{p,q}(V)` to the `C^{k,α}` section with the same distributional section
(`TauCeti.SquareChartPartition.toBundleDistribution_besovToHolderSection`). -/
def besovToHolderSection (hα0 : 0 < α) (hα1 : α < 1) (h : k + α ≤ s - finrank ℝ E / p.toReal) :
    B.besovSpace φ s p q →L[ℝ] HolderSection A k α :=
  (A.holderSectionEquivBesovSpace B φ hα0 hα1).symm.toContinuousLinearMap ∘L
    B.besovInclusion φ ∞ (h.trans_eq (by simp [div_eq_mul_inv])) le_top ∘L
      B.besovInclusionOfExponentLE φ q le_top

section

variable {hα0 : 0 < α} {hα1 : α < 1} {h : k + α ≤ s - finrank ℝ E / p.toReal}

/-- The Hölder embedding of `B^s_{p,q}(V)` does not change the represented distributional
section. -/
@[simp]
theorem toBundleDistribution_besovToHolderSection (u : B.besovSpace φ s p q) :
    HolderSection.toBundleDistribution A k α (B.besovToHolderSection φ A q k hα0 hα1 h u) =
      B.besovToDistribution φ s p q u := by
  rw [besovToHolderSection, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe,
    FiniteBundleAtlas.toBundleDistribution_holderSectionEquivBesovSpace_symm_apply,
    besovToDistribution_besovInclusion, besovToDistribution_besovInclusionOfExponentLE]

/-- The `C^{k,α}` section of an element of `B^s_{p,q}(V)` has the represented distributional
section. -/
@[simp]
theorem ofSection_toSection_besovToHolderSection (u : B.besovSpace φ s p q) :
    BundleDistribution.ofSection 𝓘(ℝ, E) F
        (HolderSection.toSection (B.besovToHolderSection φ A q k hα0 hα1 h u)) =
      B.besovToDistribution φ s p q u := by
  rw [← HolderSection.toBundleDistribution_apply, toBundleDistribution_besovToHolderSection]

/-- `besovToHolderSection` sends `u` to `w` exactly when `w` has the distributional
section represented by `u`. -/
theorem besovToHolderSection_eq_iff {u : B.besovSpace φ s p q} {w : HolderSection A k α} :
    B.besovToHolderSection φ A q k hα0 hα1 h u = w ↔
      HolderSection.toBundleDistribution A k α w = B.besovToDistribution φ s p q u := by
  rw [← toBundleDistribution_besovToHolderSection (hα0 := hα0) (hα1 := hα1) (h := h),
    HolderSection.toBundleDistribution_injective.eq_iff, eq_comm]

/-- The section of `u ∈ B^s_{p,q}(V)` is the only continuous section with the distributional section
represented by `u`. -/
theorem toSection_besovToHolderSection_eq_of_ofSection_eq {u : B.besovSpace φ s p q}
    {v : ∀ x, V x} (hv : Continuous fun x ↦ TotalSpace.mk' F x (v x))
    (huv : BundleDistribution.ofSection 𝓘(ℝ, E) F v = B.besovToDistribution φ s p q u) :
    HolderSection.toSection (B.besovToHolderSection φ A q k hα0 hα1 h u) = v :=
  BundleDistribution.ofSection_injective_of_continuous (HolderSection.continuous_toSection _) hv
    ((B.ofSection_toSection_besovToHolderSection φ A u).trans huv.symm)

/-- The Hölder embedding of `B^s_{p,q}(V)` is injective. -/
theorem besovToHolderSection_injective :
    Function.Injective (B.besovToHolderSection φ A q k hα0 hα1 h) := fun u v huv ↦
  B.besovToDistribution_injective φ <| by
    rw [← toBundleDistribution_besovToHolderSection (hα0 := hα0) (hα1 := hα1) (h := h),
      huv, toBundleDistribution_besovToHolderSection]

/-- The Hölder embeddings are compatible with the inclusions `B^s_{p,q}(V) ⊆ B^{s'}_{p,q'}(V)`. -/
@[simp]
theorem besovToHolderSection_besovInclusion {s' : ℝ} {q' : ℝ≥0∞} [Fact (1 ≤ q')] (hs : s' ≤ s)
    (hq : q ≤ q') {h' : k + α ≤ s' - finrank ℝ E / p.toReal} (u : B.besovSpace φ s p q) :
    B.besovToHolderSection φ A q' k hα0 hα1 h' (B.besovInclusion φ p hs hq u) =
      B.besovToHolderSection φ A q k hα0 hα1 (h'.trans (sub_le_sub_right hs _)) u :=
  HolderSection.toBundleDistribution_injective (by simp)

/-- The Hölder embeddings are compatible with the inclusions `B^s_{p,q}(V) ⊆ B^{s'}_{p,q'}(V)` for
`s' < s` and arbitrary `q`, `q'`. -/
@[simp]
theorem besovToHolderSection_besovInclusionOfLT {s' : ℝ} {q' : ℝ≥0∞} [Fact (1 ≤ q')] (hs : s' < s)
    {h' : k + α ≤ s' - finrank ℝ E / p.toReal} (u : B.besovSpace φ s p q) :
    B.besovToHolderSection φ A q' k hα0 hα1 h' (B.besovInclusionOfLT φ p q q' hs u) =
      B.besovToHolderSection φ A q k hα0 hα1 (h'.trans (sub_le_sub_right hs.le _)) u :=
  HolderSection.toBundleDistribution_injective (by simp)

/-- The Hölder embeddings are compatible with the Bernstein embeddings
`B^s_{p,q}(V) ⊆ B^{s - n (1/p - 1/r)}_{r,q}(V)`, `p ≤ r`. -/
@[simp]
theorem besovToHolderSection_besovInclusionOfExponentLE {r : ℝ≥0∞} [Fact (1 ≤ r)] (hpr : p ≤ r)
    {h' : k + α ≤ s - finrank ℝ E * (p.toReal⁻¹ - r.toReal⁻¹) - finrank ℝ E / r.toReal}
    (u : B.besovSpace φ s p q) :
    B.besovToHolderSection φ A q k hα0 hα1 h' (B.besovInclusionOfExponentLE φ q hpr u) =
      B.besovToHolderSection φ A q k hα0 hα1 (h'.trans_eq (by ring)) u :=
  HolderSection.toBundleDistribution_injective (by simp)

/-- The Hölder embeddings do not depend on the square chart partition: they are compatible with the
identification of the Besov spaces of two partitions. -/
@[simp]
theorem besovToHolderSection_besovSpaceCongr {ν : Type*} [Fintype ν]
    (B' : SquareChartPartition ν 𝓘(ℝ, E) (F →L[ℝ] ℝ)
      (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x)) (u : B.besovSpace φ s p q) :
    B'.besovToHolderSection φ A q k hα0 hα1 h (B.besovSpaceCongr φ s p q B' u) =
      B.besovToHolderSection φ A q k hα0 hα1 h u :=
  HolderSection.toBundleDistribution_injective (by simp)

/-- The Hölder embeddings do not depend on the bump function of the Littlewood–Paley partition. -/
@[simp]
theorem besovToHolderSection_besovBumpEquiv (φ' : ContDiffBump (0 : E))
    (u : B.besovSpace φ s p q) :
    B.besovToHolderSection φ' A q k hα0 hα1 h (B.besovBumpEquiv φ s p q φ' u) =
      B.besovToHolderSection φ A q k hα0 hα1 h u :=
  HolderSection.toBundleDistribution_injective (by simp)

/-- The section of an element of `B^s_{p,q}(V)` does not depend on the order `k` and the exponent
`α` of the Hölder space, nor on the finite bundle atlas. -/
theorem toSection_besovToHolderSection_congr {A' : FiniteBundleAtlas E M F V} {k' : ℕ}
    {α' : ℝ≥0} {hα0' : 0 < α'} {hα1' : α' < 1} {h' : k' + α' ≤ s - finrank ℝ E / p.toReal}
    (u : B.besovSpace φ s p q) :
    HolderSection.toSection (B.besovToHolderSection φ A q k hα0 hα1 h u) =
      HolderSection.toSection (B.besovToHolderSection φ A' q k' hα0' hα1' h' u) :=
  HolderSection.toBundleDistribution_eq_iff_toSection_eq.1 (by simp)

/-- Lowering the Hölder exponent after the embedding of `B^s_{p,q}(V)` gives the embedding for the
lower exponent. -/
@[simp]
theorem inclusionL_besovToHolderSection (hβ0 : 0 < β) (hβα : β ≤ α)
    (u : B.besovSpace φ s p q) :
    HolderSection.inclusionL A hβα (B.besovToHolderSection φ A q k hα0 hα1 h u) =
      B.besovToHolderSection φ A q k hβ0 (hβα.trans_lt hα1)
        ((add_le_add_right (NNReal.coe_le_coe.2 hβα) _).trans h) u :=
  HolderSection.ext <| by
    rw [HolderSection.toSection_inclusionL]
    exact B.toSection_besovToHolderSection_congr φ A u

end

variable {B φ} in
/-- **Distributional sections in `B^s_{p,q}(V)` are `C^{k,α}` sections.** For `0 < α < 1` and
`k + α ≤ s - n / p`, a distributional section of `V` which lies in `B^s_{p,q}(V)` is the
distributional section of a section of class `C^{k,α}`. -/
theorem MemBesov.exists_memHolderSection_ofSection_eq
    {T : BundleDistribution 𝓘(ℝ, E) M F V} (hT : B.MemBesov φ s p q T) (k : ℕ)
    (hα0 : 0 < α) (hα1 : α < 1)
    (h : k + α ≤ s - finrank ℝ E / p.toReal) :
    ∃ v : ∀ x, V x, A.MemHolderSection k α v ∧ BundleDistribution.ofSection 𝓘(ℝ, E) F v = T :=
  ⟨HolderSection.toSection (B.besovToHolderSection φ A q k hα0 hα1 h (B.ofMemBesov φ hT)),
    FiniteBundleAtlas.memHolderSection_toSection _, by
      rw [ofSection_toSection_besovToHolderSection, besovToDistribution_ofMemBesov]⟩

/-- **Compactness into smaller Hölder exponents.** For `0 < α < 1`, `k + α ≤ s - n / p` and
`β < α`, the Hölder embedding `B^s_{p,q}(V) ⊆ C^{k,α}(V)` followed by the inclusion
`C^{k,α}(V) ⊆ C^{k,β}(V)` is a compact operator. The case `β = 0` is allowed. -/
theorem isCompactOperator_inclusionL_comp_besovToHolderSection (hα0 : 0 < α) (hα1 : α < 1)
    (h : k + α ≤ s - finrank ℝ E / p.toReal) (hβα : β < α) :
    IsCompactOperator (HolderSection.inclusionL A hβα.le ∘L
      B.besovToHolderSection φ A q k hα0 hα1 h) :=
  (HolderSection.isCompactOperator_inclusionL_of_le_one (n := ∞) hα1.le (by simp) hβα).comp_clm _

/-- **Compactness on strict margins.** For `0 < α < 1` and `k + α < s - n / p`, the Hölder embedding
`B^s_{p,q}(V) ⊆ C^{k,α}(V)` is a compact operator. -/
theorem isCompactOperator_besovToHolderSection (hα0 : 0 < α) (hα1 : α < 1)
    (h : k + α < s - finrank ℝ E / p.toReal) :
    IsCompactOperator (B.besovToHolderSection φ A q k hα0 hα1 h.le) := by
  -- Factor through `C^{k,α'}(V)` for some `α' > α` which still satisfies the hypotheses.
  obtain ⟨α', hαα', hα'⟩ :=
    exists_between (lt_min (NNReal.coe_lt_one.2 hα1) (lt_sub_iff_add_lt'.2 h))
  lift α' to ℝ≥0 using α.coe_nonneg.trans hαα'.le
  rw [NNReal.coe_lt_coe] at hαα'
  have hα'1 : α' < 1 := NNReal.coe_lt_one.1 (hα'.trans_le (min_le_left _ _))
  convert B.isCompactOperator_inclusionL_comp_besovToHolderSection φ A (q := q)
    (hα0.trans hαα') hα'1 (lt_sub_iff_add_lt'.1 (hα'.trans_le (min_le_right _ _))).le hαα' using 1
  ext1 u
  simp [hα0]

/-! ### The embedding of `H^{s,p}(V)` -/

variable (k) in
/-- **The Hölder embedding `H^{s,p}(V) ⊆ C^{k,α}(V)`.** For every real `s`, `1 ≤ p ≤ ∞`,
`0 < α < 1` and `k + α ≤ s - n / p`, where `n` is the dimension of `M`, the bounded operator sending
an element of the Bessel-potential space `H^{s,p}(V)` to the `C^{k,α}` section with the same
distributional section
(`TauCeti.SquareChartPartition.toBundleDistribution_besselPotentialToHolderSection`). -/
def besselPotentialToHolderSection (hα0 : 0 < α) (hα1 : α < 1)
    (h : k + α ≤ s - finrank ℝ E / p.toReal) :
    B.besselPotentialSpace s p →L[ℝ] HolderSection A k α :=
  B.besovToHolderSection default A ∞ k hα0 hα1 h ∘L B.besselPotentialSpaceToBesovSpace default s p

section

variable {hα0 : 0 < α} {hα1 : α < 1} {h : k + α ≤ s - finrank ℝ E / p.toReal}

/-- The Hölder embedding of `H^{s,p}(V)` does not change the represented distributional section. -/
@[simp]
theorem toBundleDistribution_besselPotentialToHolderSection (u : B.besselPotentialSpace s p) :
    HolderSection.toBundleDistribution A k α (B.besselPotentialToHolderSection A k hα0 hα1 h u) =
      B.besselPotentialToDistribution s p u := by
  simp [besselPotentialToHolderSection]

/-- The Hölder embedding of `H^{s,p}(V)` factors through that of `B^s_{p,∞}(V)`, for every bump
function. -/
@[simp]
theorem besovToHolderSection_besselPotentialSpaceToBesovSpace (u : B.besselPotentialSpace s p) :
    B.besovToHolderSection φ A ∞ k hα0 hα1 h (B.besselPotentialSpaceToBesovSpace φ s p u) =
      B.besselPotentialToHolderSection A k hα0 hα1 h u :=
  HolderSection.toBundleDistribution_injective (by simp)

/-- The Hölder embeddings are compatible with the inclusion `B^s_{p,1}(V) ⊆ H^{s,p}(V)`. -/
@[simp]
theorem besselPotentialToHolderSection_besovSpaceToBesselPotentialSpace
    (u : B.besovSpace φ s p 1) :
    B.besselPotentialToHolderSection A k hα0 hα1 h (B.besovSpaceToBesselPotentialSpace φ s p u) =
      B.besovToHolderSection φ A 1 k hα0 hα1 h u :=
  HolderSection.toBundleDistribution_injective (by simp)

/-- The `C^{k,α}` section of an element of `H^{s,p}(V)` has the represented distributional
section. -/
@[simp]
theorem ofSection_toSection_besselPotentialToHolderSection (u : B.besselPotentialSpace s p) :
    BundleDistribution.ofSection 𝓘(ℝ, E) F
        (HolderSection.toSection (B.besselPotentialToHolderSection A k hα0 hα1 h u)) =
      B.besselPotentialToDistribution s p u := by
  rw [← HolderSection.toBundleDistribution_apply,
    toBundleDistribution_besselPotentialToHolderSection]

/-- `besselPotentialToHolderSection` sends `u` to `w` exactly when `w` has the distributional
section represented by `u`. -/
theorem besselPotentialToHolderSection_eq_iff {u : B.besselPotentialSpace s p}
    {w : HolderSection A k α} :
    B.besselPotentialToHolderSection A k hα0 hα1 h u = w ↔
      HolderSection.toBundleDistribution A k α w = B.besselPotentialToDistribution s p u := by
  rw [← toBundleDistribution_besselPotentialToHolderSection (hα0 := hα0) (hα1 := hα1) (h := h),
    HolderSection.toBundleDistribution_injective.eq_iff, eq_comm]

/-- The section of `u ∈ H^{s,p}(V)` is the only continuous section with the distributional section
represented by `u`. -/
theorem toSection_besselPotentialToHolderSection_eq_of_ofSection_eq {u : B.besselPotentialSpace s p}
    {v : ∀ x, V x} (hv : Continuous fun x ↦ TotalSpace.mk' F x (v x))
    (huv : BundleDistribution.ofSection 𝓘(ℝ, E) F v = B.besselPotentialToDistribution s p u) :
    HolderSection.toSection (B.besselPotentialToHolderSection A k hα0 hα1 h u) = v :=
  BundleDistribution.ofSection_injective_of_continuous (HolderSection.continuous_toSection _) hv
    ((B.ofSection_toSection_besselPotentialToHolderSection A u).trans huv.symm)

/-- The Hölder embedding of `H^{s,p}(V)` is injective. -/
theorem besselPotentialToHolderSection_injective :
    Function.Injective (B.besselPotentialToHolderSection A k hα0 hα1 h) := fun u v huv ↦
  B.besselPotentialToDistribution_injective <| by
    rw [← toBundleDistribution_besselPotentialToHolderSection (hα0 := hα0) (hα1 := hα1) (h := h),
      huv, toBundleDistribution_besselPotentialToHolderSection]

/-- The Hölder embeddings are compatible with the inclusions `H^{s,p}(V) ⊆ H^{r,p}(V)`, `r ≤ s`. -/
@[simp]
theorem besselPotentialToHolderSection_besselPotentialInclusion {r : ℝ} (hr : r ≤ s)
    {h' : k + α ≤ r - finrank ℝ E / p.toReal} (u : B.besselPotentialSpace s p) :
    B.besselPotentialToHolderSection A k hα0 hα1 h' (B.besselPotentialInclusion hr u) =
      B.besselPotentialToHolderSection A k hα0 hα1 (h'.trans (sub_le_sub_right hr _)) u :=
  HolderSection.toBundleDistribution_injective (by simp)

/-- The Hölder embeddings are compatible with the Sobolev embeddings
`H^{r+δ,p₁}(V) ⊆ H^{r,p₂}(V)`, `1 / p₂ = 1 / p₁ - δ / n`, for `δ > 0` and `1 < p₁`. -/
@[simp]
theorem besselPotentialToHolderSection_besselPotentialSobolevEmbedding {r δ : ℝ} {p₁ p₂ : ℝ≥0}
    [Fact (1 ≤ (p₁ : ℝ≥0∞))] [Fact (1 ≤ (p₂ : ℝ≥0∞))] (hδ : 0 < δ) (hp₁ : 1 < p₁)
    (hp : (p₂ : ℝ)⁻¹ = (p₁ : ℝ)⁻¹ - δ / finrank ℝ E)
    {h' : k + α ≤ r - finrank ℝ E / (p₂ : ℝ≥0∞).toReal} (u : B.besselPotentialSpace (r + δ) p₁) :
    B.besselPotentialToHolderSection A k hα0 hα1 h'
        (B.besselPotentialSobolevEmbedding r hδ hp₁ hp u) =
      B.besselPotentialToHolderSection A k hα0 hα1 (h'.trans <| by
        rcases eq_or_ne (finrank ℝ E : ℝ) 0 with hn | hn
        · simp [hn, hδ.le]
        · rw [ENNReal.coe_toReal, ENNReal.coe_toReal, div_eq_mul_inv, hp, mul_sub,
            mul_div_cancel₀ _ hn, div_eq_mul_inv]
          linarith) u :=
  HolderSection.toBundleDistribution_injective (by simp)

/-- Let `1 < p < ∞`. The Hölder embeddings do not depend on the square chart partition: they are
compatible with the identification of the Bessel-potential spaces of two partitions. -/
@[simp]
theorem besselPotentialToHolderSection_besselPotentialSpaceCongr {ν : Type*} [Fintype ν]
    (B' : SquareChartPartition ν 𝓘(ℝ, E) (F →L[ℝ] ℝ)
      (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x)) (hp : 1 < p) (hp_top : p ≠ ⊤)
    (u : B.besselPotentialSpace s p) :
    B'.besselPotentialToHolderSection A k hα0 hα1 h
        (B.besselPotentialSpaceCongr B' s hp hp_top u) =
      B.besselPotentialToHolderSection A k hα0 hα1 h u :=
  HolderSection.toBundleDistribution_injective (by simp)

/-- The section of an element of `H^{s,p}(V)` does not depend on the order `k` and the exponent
`α` of the Hölder space, nor on the finite bundle atlas. -/
theorem toSection_besselPotentialToHolderSection_congr {A' : FiniteBundleAtlas E M F V} {k' : ℕ}
    {α' : ℝ≥0} {hα0' : 0 < α'} {hα1' : α' < 1} {h' : k' + α' ≤ s - finrank ℝ E / p.toReal}
    (u : B.besselPotentialSpace s p) :
    HolderSection.toSection (B.besselPotentialToHolderSection A k hα0 hα1 h u) =
      HolderSection.toSection (B.besselPotentialToHolderSection A' k' hα0' hα1' h' u) :=
  HolderSection.toBundleDistribution_eq_iff_toSection_eq.1 (by simp)

/-- Lowering the Hölder exponent after the embedding of `H^{s,p}(V)` gives the embedding for the
lower exponent. -/
@[simp]
theorem inclusionL_besselPotentialToHolderSection (hβ0 : 0 < β) (hβα : β ≤ α)
    (u : B.besselPotentialSpace s p) :
    HolderSection.inclusionL A hβα (B.besselPotentialToHolderSection A k hα0 hα1 h u) =
      B.besselPotentialToHolderSection A k hβ0 (hβα.trans_lt hα1)
        ((add_le_add_right (NNReal.coe_le_coe.2 hβα) _).trans h) u :=
  HolderSection.ext <| by
    rw [HolderSection.toSection_inclusionL]
    exact B.toSection_besselPotentialToHolderSection_congr A u

end

variable {B} in
/-- **Distributional sections in `H^{s,p}(V)` are `C^{k,α}` sections.** For `0 < α < 1` and
`k + α ≤ s - n / p`, a distributional section of `V` which lies in `H^{s,p}(V)` is the
distributional section of a section of class `C^{k,α}`. -/
theorem MemBesselPotential.exists_memHolderSection_ofSection_eq
    {T : BundleDistribution 𝓘(ℝ, E) M F V}
    (hT : B.MemBesselPotential s p T) (k : ℕ) (hα0 : 0 < α) (hα1 : α < 1)
    (h : k + α ≤ s - finrank ℝ E / p.toReal) :
    ∃ v : ∀ x, V x, A.MemHolderSection k α v ∧ BundleDistribution.ofSection 𝓘(ℝ, E) F v = T :=
  ⟨HolderSection.toSection
      (B.besselPotentialToHolderSection A k hα0 hα1 h (B.ofMemBesselPotential hT)),
    FiniteBundleAtlas.memHolderSection_toSection _, by
      rw [ofSection_toSection_besselPotentialToHolderSection,
        besselPotentialToDistribution_ofMemBesselPotential]⟩

/-- **Compactness into smaller Hölder exponents.** For `0 < α < 1`, `k + α ≤ s - n / p` and
`β < α`, the Hölder embedding `H^{s,p}(V) ⊆ C^{k,α}(V)` followed by the inclusion
`C^{k,α}(V) ⊆ C^{k,β}(V)` is a compact operator. The case `β = 0` is allowed. -/
theorem isCompactOperator_inclusionL_comp_besselPotentialToHolderSection (hα0 : 0 < α) (hα1 : α < 1)
    (h : k + α ≤ s - finrank ℝ E / p.toReal) (hβα : β < α) :
    IsCompactOperator (HolderSection.inclusionL A hβα.le ∘L
      B.besselPotentialToHolderSection A k hα0 hα1 h) :=
  (HolderSection.isCompactOperator_inclusionL_of_le_one (n := ∞) hα1.le (by simp) hβα).comp_clm _

/-- **Compactness on strict margins.** For `0 < α < 1` and `k + α < s - n / p`, the Hölder embedding
`H^{s,p}(V) ⊆ C^{k,α}(V)` is a compact operator. -/
theorem isCompactOperator_besselPotentialToHolderSection (hα0 : 0 < α) (hα1 : α < 1)
    (h : k + α < s - finrank ℝ E / p.toReal) :
    IsCompactOperator (B.besselPotentialToHolderSection A k hα0 hα1 h.le) :=
  (B.isCompactOperator_besovToHolderSection default A hα0 hα1 h).comp_clm
    (B.besselPotentialSpaceToBesovSpace default s p)

/-! ### Values in the little Hölder space -/

section LittleHolder

variable {hα0 : 0 < α} {hα1 : α < 1} {h : k + α ≤ s - finrank ℝ E / p.toReal}

/-- **The Hölder embedding takes values in the little Hölder space.** For `1 ≤ p ≤ ∞` and `q < ∞`
the sections in `B^s_{p,q}(V)` lie in the closure `h^{k,α}(V)` of the smooth sections in
`C^{k,α}(V)`, also for `k + α = s - n / p`. -/
theorem besovToHolderSection_mem_littleHolder (hq : q ≠ ⊤) (u : B.besovSpace φ s p q) :
    B.besovToHolderSection φ A q k hα0 hα1 h u ∈ HolderSection.littleHolder A k α := by
  rw [← HolderSection.memLittleBesov_ofSection_toSection_iff_mem_littleHolder B φ hα0 hα1,
    ofSection_toSection_besovToHolderSection]
  exact (((B.memBesov_besovToDistribution φ u).memLittleBesov_of_ne_top hq).mono_exponent
    le_top).mono (h.trans_eq (by simp [div_eq_mul_inv]))

/-- **The Hölder embedding takes values in the little Hölder space.** For `1 ≤ p < ∞` the sections
in `H^{s,p}(V)` lie in the closure `h^{k,α}(V)` of the smooth sections in `C^{k,α}(V)`, also for
`k + α = s - n / p`. -/
theorem besselPotentialToHolderSection_mem_littleHolder (hp : p ≠ ⊤)
    (u : B.besselPotentialSpace s p) :
    B.besselPotentialToHolderSection A k hα0 hα1 h u ∈ HolderSection.littleHolder A k α := by
  rw [← HolderSection.memLittleBesov_ofSection_toSection_iff_mem_littleHolder B default hα0 hα1,
    ofSection_toSection_besselPotentialToHolderSection]
  exact (((B.memBesselPotential_besselPotentialToDistribution u).memLittleBesov hp
    default).mono_exponent le_top).mono (h.trans_eq (by simp [div_eq_mul_inv]))

end LittleHolder

end SigmaCompactSpace

/-! ### Smooth sections -/

section CompactSpace

variable [CompactSpace M] {hα0 : 0 < α} {hα1 : α < 1} {h : k + α ≤ s - finrank ℝ E / p.toReal}

/-- The Hölder embedding of `B^s_{p,q}(V)` does not change a smooth section. -/
@[simp]
theorem besovToHolderSection_besovOfContMDiffSection (v : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯) :
    B.besovToHolderSection φ A q k hα0 hα1 h (B.besovOfContMDiffSection φ s p q v) =
      HolderSection.ofContMDiffSection A (by simp) hα1.le v :=
  (B.besovToHolderSection_eq_iff φ A).2 <| by
    rw [HolderSection.toBundleDistribution_apply, HolderSection.toSection_ofContMDiffSection,
      besovToDistribution_besovOfContMDiffSection]

/-- Let `1 < p < ∞`. The Hölder embedding of `H^{s,p}(V)` does not change a smooth section. -/
@[simp]
theorem besselPotentialToHolderSection_besselPotentialOfContMDiffSection (hp : 1 < p)
    (hp_top : p ≠ ⊤) (v : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯) :
    B.besselPotentialToHolderSection A k hα0 hα1 h
        (B.besselPotentialOfContMDiffSection s hp hp_top v) =
      HolderSection.ofContMDiffSection A (by simp) hα1.le v :=
  (B.besselPotentialToHolderSection_eq_iff A).2 <| by
    rw [HolderSection.toBundleDistribution_apply, HolderSection.toSection_ofContMDiffSection,
      besselPotentialToDistribution_besselPotentialOfContMDiffSection]

end CompactSpace

/-- **Check.** In dimension `3` the space `H^{2,2}(V)` embeds in `C^{0,1/2}(V)`, with the endpoint
exponent `2 - 3/2 = 1/2`, and compactly in `C^{0,β}(V)` for every `β < 1/2`. -/
example [SigmaCompactSpace M] (hE : finrank ℝ E = 3) :
    ∃ T : B.besselPotentialSpace 2 2 →L[ℝ] HolderSection A 0 (1 / 2),
      (∀ u, HolderSection.toBundleDistribution A 0 (1 / 2) (T u) =
        B.besselPotentialToDistribution 2 2 u) ∧
      ∀ β (hβ : β < 1 / 2), IsCompactOperator (HolderSection.inclusionL A hβ.le ∘L T) := by
  have h : ((0 : ℕ) : ℝ) + (1 / 2 : ℝ≥0) ≤ 2 - finrank ℝ E / (2 : ℝ≥0∞).toReal := by
    rw [hE]; norm_num
  exact ⟨B.besselPotentialToHolderSection A 0 (by norm_num) (NNReal.half_lt_self one_ne_zero) h,
    B.toBundleDistribution_besselPotentialToHolderSection A, fun _ hβ ↦
      B.isCompactOperator_inclusionL_comp_besselPotentialToHolderSection A _ _ h hβ⟩

end SquareChartPartition

namespace SobolevSection

/-- **Integer orders.** Let `1 < p < ∞`. The Hölder embedding of `H^{m,p}(V)` sends the image of
`w ∈ W^{m,p}(V)` to the continuous representative of `w`. -/
@[simp]
theorem toSection_besselPotentialToHolderSection_toBesselPotentialSpace [SigmaCompactSpace M]
    {A A' : FiniteBundleAtlas E M F V} (B : SquareChartPartition κ 𝓘(ℝ, E) (F →L[ℝ] ℝ)
      (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {m k : ℕ} {α : ℝ≥0} (hp : 1 < p) (hp_top : p ≠ ⊤)
    {hα0 : 0 < α} {hα1 : α < 1}
    {h : k + α ≤ (m : ℝ) - finrank ℝ E / p.toReal} (w : SobolevSection A volume p m) :
    HolderSection.toSection (B.besselPotentialToHolderSection A' k hα0 hα1 h
      (toBesselPotentialSpace B hp hp_top w)) = toSection w :=
  have hs := HolderSection.continuous_toSection (B.besselPotentialToHolderSection A' k hα0 hα1 h
    (toBesselPotentialSpace B hp hp_top w))
  eq_toSection hs <| represents_of_toBundleDistribution_eq (hs.locallyIntegrableSection _) <| by
    rw [B.ofSection_toSection_besselPotentialToHolderSection,
      besselPotentialToDistribution_toBesselPotentialSpace]

end SobolevSection

end TauCeti
