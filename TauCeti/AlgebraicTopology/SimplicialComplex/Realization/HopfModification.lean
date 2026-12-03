/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.SimplicialApproximation
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Restriction

/-!
# Hopf's modification of a self-map of a polyhedron

Let `K` be an abstract simplicial complex whose faces have fewer than `1 / ε` vertices, for some
`ε > 0`; a complex of dimension `d` admits every `0 < ε < 1 / (d + 1)`. Lowering every
barycentric coordinate of a point `x` of `|K|` by `ε`, cutting off at `0` and renormalizing gives
a point `R x` of the closed simplex carrying `x`:

`(R x) v = (x v - ε)⁺ / ∑_w (x w - ε)⁺`

(`AbstractSimplicialComplex.hopfCompression`). Some coordinate of `x` is at least the reciprocal
of the number of vertices of its carrier, hence larger than `ε`, so the denominator is positive.
The map `R` is continuous for the weak topology, homotopic to the identity by the straight-line
homotopy inside each closed simplex, and it compresses: near any point `x`, all coordinates
outside the support of `x` are smaller than `ε`, so `R` maps a neighbourhood of `x` into the closed
simplex carrying `x` (`AbstractSimplicialComplex.eventually_support_hopfCompression_subset`). In
particular `R` maps a neighbourhood of every skeleton `|K⁽ⁿ⁾|` into `|K⁽ⁿ⁾|`.

For a continuous self-map `g` of `|K|`, its **Hopf modification** is `ψ = R ∘ g`
(`AbstractSimplicialComplex.hopfModification`). It is homotopic to `g` through maps whose values
stay in the closed simplex carrying the value of `g`
(`AbstractSimplicialComplex.hopfModificationHomotopy`). When `g` preserves the skeleta, as the
realization of a simplicial approximation does, so do `ψ` and the homotopy, and moreover `ψ` maps
an open neighbourhood of each skeleton `|K⁽ⁿ⁾|` into `|K⁽ⁿ⁾|`
(`AbstractSimplicialComplex.exists_isOpen_subset_mapsTo_hopfModification`). Consequently a fixed
point of `ψ` in that neighbourhood lies in `|K⁽ⁿ⁾|`, and the fixed points of `ψ` in the open
simplex of a face `σ`, the points with support exactly `σ`, form a compact set: they are the fixed
points `x` with support in `σ` at which every coordinate `(g x) v`, `v ∈ σ`, is at least `ε`
(`AbstractSimplicialComplex.isCompact_setOf_hopfModification_apply_eq_and_support_eq`). They stay
away from the boundary of the simplex.

Hopf's modification of a simplicial approximation deforms it so that its fixed points can be
counted simplex by simplex, which is the geometric half of the simplicial proof of the
Lefschetz–Hopf fixed point theorem. The version here does this by compressing neighbourhoods of the
skeleta rather than by placing isolated fixed points: if a skeleton-preserving `ψ` maps an open
neighbourhood `V` of `|K⁽ⁿ⁻¹⁾|` into `|K⁽ⁿ⁻¹⁾|`, then the fixed points of `ψ` on `|K⁽ⁿ⁾|` lying in
`V` are fixed points of the restriction of `ψ` to `|K⁽ⁿ⁻¹⁾|`, and the others lie in the open
`n`-simplices, in compact sets away from their boundaries, where no transverse direction remains.
The index of these interior fixed sets and the resulting trace formula are not treated here.

## Main definitions

* `AbstractSimplicialComplex.hopfCompression`: the map `R`, lowering the barycentric coordinates
  by `ε` and renormalizing.
* `AbstractSimplicialComplex.hopfModification`: the Hopf modification `R ∘ g` of a self-map `g`.
* `AbstractSimplicialComplex.hopfModificationHomotopy`: the straight-line homotopy from `g` to its
  Hopf modification.

## Main results

* `AbstractSimplicialComplex.support_hopfCompression`: the support of `R x` consists of the
  vertices at which the coordinate of `x` exceeds `ε`.
* `AbstractSimplicialComplex.eventually_support_hopfCompression_subset`: `R` maps a neighbourhood
  of `x` into the closed simplex carrying `x`.
* `AbstractSimplicialComplex.exists_isOpen_subset_mapsTo_hopfModification`: the Hopf
  modification of a skeleton-preserving map compresses a neighbourhood of each skeleton into it.
* `AbstractSimplicialComplex.isCompact_setOf_hopfModification_apply_eq_and_support_eq`: its fixed
  points in each open simplex form a compact set.

## References

* H. Hopf, *Über die algebraische Anzahl von Fixpunkten*, Math. Z. 29 (1929), 493–524.
* A. Dold, *Lectures on Algebraic Topology*, Springer, 1972, Chapter VII, §6 (the Lefschetz–Hopf
  fixed point theorem).
-/

public section

noncomputable section

open Set Topology Filter

namespace AbstractSimplicialComplex

variable {ι : Type*} {K : AbstractSimplicialComplex ι} {ε : ℝ}

/-- The barycentric coordinates lowered by `ε ≥ 0` and cut off at `0`. -/
private def truncate (hε₀ : 0 ≤ ε) (x : ι →₀ ℝ) : ι →₀ ℝ :=
  Finsupp.mapRange (fun t ↦ max (t - ε) 0) (max_eq_right (by linarith)) x

private theorem truncate_apply (hε₀ : 0 ≤ ε) (x : ι →₀ ℝ) (v : ι) :
    truncate hε₀ x v = max (x v - ε) 0 :=
  Finsupp.mapRange_apply

private theorem support_truncate_subset (hε₀ : 0 ≤ ε) (x : ι →₀ ℝ) :
    (truncate hε₀ x).support ⊆ x.support :=
  Finsupp.support_mapRange

/-- The sum of the truncated coordinates `(x w - ε)⁺`. -/
private def truncSum (ε : ℝ) (x : ι →₀ ℝ) : ℝ :=
  ∑ w ∈ x.support, max (x w - ε) 0

/-- The sum of the truncated coordinates may be taken over any finite set containing the
support. -/
private theorem truncSum_eq_sum_of_support_subset (hε₀ : 0 ≤ ε) {x : ι →₀ ℝ} {s : Finset ι}
    (hs : x.support ⊆ s) : truncSum ε x = ∑ w ∈ s, max (x w - ε) 0 := by
  refine Finset.sum_subset hs fun w _ hw ↦ ?_
  rw [Finsupp.notMem_support_iff.mp hw]
  exact max_eq_right (by linarith)

/-- The truncated coordinates of a point of `|K|` have positive sum: some coordinate exceeds `ε`,
since the coordinates sum to `1` over the support, which has fewer than `1 / ε` elements. -/
private theorem truncSum_pos (hε : ∀ σ ∈ K, ε * σ.card < 1) (x : Realization K) :
    0 < truncSum ε x.val := by
  obtain ⟨v, hv, hlt⟩ : ∃ v ∈ x.val.support, ε < x.val v := by
    refine Finset.exists_lt_of_sum_lt ?_
    rw [Finset.sum_const, nsmul_eq_mul,
      Realization.sum_eq_one_of_support_subset K x (Finset.Subset.refl _), mul_comm]
    exact hε _ (support_mem K x)
  exact Finset.sum_pos' (fun _ _ ↦ le_max_right _ _) ⟨v, hv, lt_max_of_lt_left (by linarith)⟩

/-- The renormalized truncated coordinates form a point of `|K|`, in the closed simplex
carrying `x`. -/
private theorem smul_truncate_mem (hε₀ : 0 < ε) (hε : ∀ σ ∈ K, ε * σ.card < 1)
    (x : Realization K) :
    (truncSum ε x.val)⁻¹ • truncate hε₀.le x.val ∈ (standardGeometricComplex K).space := by
  classical
  have hpos := truncSum_pos hε x
  refine mem_realization_iff.2 ⟨x.val.support, support_mem K x, ?_⟩
  rw [Finset.coe_image]
  refine mem_standardSimplex_iff.2 ⟨fun v ↦ ?_, ?_, ?_⟩
  · rw [Finsupp.smul_apply, smul_eq_mul, truncate_apply]
    exact mul_nonneg (inv_nonneg.mpr hpos.le) (le_max_right _ _)
  · rw [Finsupp.sum_smul_index (fun _ ↦ rfl),
      Finsupp.sum_of_support_subset _ (support_truncate_subset hε₀.le x.val) _ (fun _ _ ↦ by
        simp), ← Finset.mul_sum]
    simp_rw [truncate_apply]
    exact inv_mul_cancel₀ hpos.ne'
  · exact (Finsupp.support_smul).trans (support_truncate_subset hε₀.le x.val)

/-- The underlying function of `AbstractSimplicialComplex.hopfCompression`. -/
private def compress (hε₀ : 0 < ε) (hε : ∀ σ ∈ K, ε * σ.card < 1) (x : Realization K) :
    Realization K :=
  ⟨(truncSum ε x.val)⁻¹ • truncate hε₀.le x.val, smul_truncate_mem hε₀ hε x⟩

private theorem compress_apply (hε₀ : 0 < ε) (hε : ∀ σ ∈ K, ε * σ.card < 1) (x : Realization K)
    (v : ι) : (compress hε₀ hε x).val v = max (x.val v - ε) 0 / truncSum ε x.val := by
  simp only [compress, Finsupp.smul_apply, smul_eq_mul, truncate_apply]
  exact inv_mul_eq_div _ _

private theorem support_compress_subset (hε₀ : 0 < ε) (hε : ∀ σ ∈ K, ε * σ.card < 1)
    (x : Realization K) : (compress hε₀ hε x).val.support ⊆ x.val.support :=
  (Finsupp.support_smul).trans (support_truncate_subset hε₀.le x.val)

private theorem continuous_compress (hε₀ : 0 < ε) (hε : ∀ σ ∈ K, ε * σ.card < 1) :
    Continuous (compress hε₀ hε) := by
  -- Test continuity on each closed simplex. Over the simplex of `σ` the map only uses the
  -- vertices of `σ`, where the weak topology of `|K|` is the coordinate topology.
  refine continuous_iff_faceInclusion.mpr fun σ ↦ ?_
  have hs := isCompact_setOf_support_subset K (σ.val : Set ι) σ.val.finite_toSet
  have hsupp (z : StandardSimplex σ.val) : (faceInclusion K σ z).val.support ⊆ σ.val := by
    rw [faceInclusion_val]
    exact StandardSimplex.support_subset z
  let F : StandardSimplex σ.val → {y : Realization K | (y.val.support : Set ι) ⊆ σ.val} :=
    fun z ↦ ⟨compress hε₀ hε (faceInclusion K σ z), by
      exact_mod_cast (support_compress_subset hε₀ hε _).trans (hsupp z)⟩
  have hc (w : ι) : Continuous fun z : StandardSimplex σ.val ↦ (faceInclusion K σ z).val w :=
    (continuous_apply w).comp ((continuous_realization_coe K).comp (continuous_faceInclusion K σ))
  have hF : Continuous F := by
    refine (isClosedEmbedding_realization_coe_restrict K hs).isEmbedding.continuous_iff.mpr ?_
    refine continuous_pi fun v ↦ ?_
    have hden : Continuous fun z : StandardSimplex σ.val ↦
        ∑ w ∈ σ.val, max ((faceInclusion K σ z).val w - ε) 0 :=
      continuous_finsetSum _ fun w _ ↦ ((hc w).sub continuous_const).max continuous_const
    have hnum : Continuous fun z : StandardSimplex σ.val ↦
        max ((faceInclusion K σ z).val v - ε) 0 :=
      ((hc v).sub continuous_const).max continuous_const
    refine (hnum.div hden fun z ↦ ?_).congr fun z ↦ ?_
    · rw [← truncSum_eq_sum_of_support_subset hε₀.le (hsupp z)]
      exact (truncSum_pos hε _).ne'
    · simp only [Function.comp_apply, F]
      rw [compress_apply, truncSum_eq_sum_of_support_subset hε₀.le (hsupp z)]
      rfl
  exact continuous_subtypeVal.comp hF

/-- **Hopf's compression** of `|K|`: lower every barycentric coordinate by `ε`, cut off at `0`
and renormalize, `(R x) v = (x v - ε)⁺ / ∑_w (x w - ε)⁺`. Every face of `K` is required to have
fewer than `1 / ε` vertices, so that some coordinate of each point exceeds `ε`. The point `R x`
lies in the closed simplex carrying `x` (`AbstractSimplicialComplex.support_hopfCompression`),
and `R` maps a neighbourhood of `x` into that simplex
(`AbstractSimplicialComplex.eventually_support_hopfCompression_subset`). -/
def hopfCompression (K : AbstractSimplicialComplex ι) (hε₀ : 0 < ε)
    (hε : ∀ σ ∈ K, ε * σ.card < 1) : C(Realization K, Realization K) where
  toFun := compress hε₀ hε
  continuous_toFun := continuous_compress hε₀ hε

variable (hε₀ : 0 < ε) (hε : ∀ σ ∈ K, ε * σ.card < 1)

/-- The barycentric coordinates of Hopf's compression. -/
theorem hopfCompression_apply (x : Realization K) (v : ι) :
    (hopfCompression K hε₀ hε x).val v =
      max (x.val v - ε) 0 / ∑ w ∈ x.val.support, max (x.val w - ε) 0 :=
  compress_apply hε₀ hε x v

/-- The support of `R x` consists of the vertices at which the coordinate of `x` exceeds `ε`. -/
theorem support_hopfCompression (x : Realization K) :
    (hopfCompression K hε₀ hε x).val.support = {v ∈ x.val.support | ε < x.val v} := by
  ext v
  have hpos := truncSum_pos hε x
  rw [Finsupp.mem_support_iff, Finset.mem_filter, Finsupp.mem_support_iff]
  change (compress hε₀ hε x).val v ≠ 0 ↔ _
  rw [compress_apply, div_ne_zero_iff, and_iff_left hpos.ne']
  constructor
  · intro h
    have hlt : ε < x.val v := by
      by_contra! hle
      exact h (max_eq_right (by linarith))
    exact ⟨(hε₀.trans hlt).ne', hlt⟩
  · rintro ⟨-, hlt⟩
    exact (lt_max_of_lt_left (by linarith)).ne'

/-- Hopf's compression keeps every point in the closed simplex carrying it. -/
theorem support_hopfCompression_subset (x : Realization K) :
    (hopfCompression K hε₀ hε x).val.support ⊆ x.val.support :=
  support_compress_subset hε₀ hε x

/-- The points all of whose coordinates outside a finite set `s` are smaller than `ε` form an
open subset of `|K|`. -/
private theorem isOpen_setOf_forall_notMem_lt (hε₀ : 0 < ε) (s : Finset ι) :
    IsOpen {y : Realization K | ∀ v ∉ s, y.val v < ε} := by
  classical
  rw [← isClosed_compl_iff, isClosed_iff_faceInclusion]
  intro σ
  -- Over the closed simplex of `σ`, only the finitely many vertices of `σ` outside `s` matter.
  have hc (w : ι) : Continuous fun z : StandardSimplex σ.val ↦ (faceInclusion K σ z).val w :=
    (continuous_apply w).comp ((continuous_realization_coe K).comp (continuous_faceInclusion K σ))
  have heq : faceInclusion K σ ⁻¹' {y : Realization K | ∀ v ∉ s, y.val v < ε}ᶜ =
      ⋃ w ∈ σ.val \ s, {z | ε ≤ (faceInclusion K σ z).val w} := by
    ext z
    simp only [mem_preimage, mem_compl_iff, mem_ofPred_eq, not_forall, not_lt, mem_iUnion,
      exists_prop, Finset.mem_sdiff]
    constructor
    · rintro ⟨w, hw, hle⟩
      refine ⟨w, ⟨?_, hw⟩, hle⟩
      by_contra hwσ
      have hz : (faceInclusion K σ z).val w = 0 := by
        rw [faceInclusion_val]
        exact Finsupp.notMem_support_iff.mp fun h ↦ hwσ (StandardSimplex.support_subset z h)
      linarith
    · rintro ⟨w, ⟨-, hw⟩, hle⟩
      exact ⟨w, hw, hle⟩
  rw [heq]
  exact isClosed_biUnion_finset fun w _ ↦ isClosed_le continuous_const (hc w)

/-- **Hopf's compression maps a neighbourhood of a point into the closed simplex carrying it.**
Near `x`, every coordinate outside the support of `x` is smaller than `ε`, and is therefore
cut off. -/
theorem eventually_support_hopfCompression_subset (x : Realization K) :
    ∀ᶠ y in 𝓝 x, (hopfCompression K hε₀ hε y).val.support ⊆ x.val.support := by
  have hx : x ∈ {y : Realization K | ∀ v ∉ x.val.support, y.val v < ε} := fun v hv ↦ by
    rw [Finsupp.notMem_support_iff.mp hv]
    exact hε₀
  filter_upwards [(isOpen_setOf_forall_notMem_lt hε₀ x.val.support).mem_nhds hx] with y hy v hv
  rw [support_hopfCompression, Finset.mem_filter] at hv
  by_contra h
  exact (hy v h).not_gt hv.2

variable (g : C(Realization K, Realization K))

/-- The **Hopf modification** `R ∘ g` of a continuous self-map `g` of `|K|`, where `R` is Hopf's
compression (`AbstractSimplicialComplex.hopfCompression`). It is homotopic to `g`
(`AbstractSimplicialComplex.hopfModificationHomotopy`), and when `g` preserves the skeleta it maps
a neighbourhood of each skeleton into that skeleton
(`AbstractSimplicialComplex.exists_isOpen_subset_mapsTo_hopfModification`). -/
def hopfModification : C(Realization K, Realization K) :=
  (hopfCompression K hε₀ hε).comp g

@[simp]
theorem hopfModification_apply (x : Realization K) :
    hopfModification hε₀ hε g x = hopfCompression K hε₀ hε (g x) :=
  (rfl)

/-- The Hopf modification of `g` takes values in the closed simplices carrying the values of
`g`. -/
theorem support_hopfModification_subset (x : Realization K) :
    (hopfModification hε₀ hε g x).val.support ⊆ (g x).val.support :=
  support_hopfCompression_subset hε₀ hε (g x)

/-- The **straight-line homotopy from `g` to its Hopf modification**, inside the closed simplex
carrying each value of `g` (`AbstractSimplicialComplex.affineHomotopy`). -/
def hopfModificationHomotopy [DecidableEq ι] : g.Homotopy (hopfModification hε₀ hε g) :=
  affineHomotopy g (hopfModification hε₀ hε g) fun x ↦ by
    rw [Finset.union_eq_left.mpr (support_hopfModification_subset hε₀ hε g x)]
    exact support_mem K (g x)

/-- The homotopy from `g` to its Hopf modification stays in the closed simplex carrying the value
of `g`. -/
theorem support_hopfModificationHomotopy_subset [DecidableEq ι] (t : unitInterval)
    (x : Realization K) :
    (hopfModificationHomotopy hε₀ hε g (t, x)).val.support ⊆ (g x).val.support := by
  rw [hopfModificationHomotopy, coe_affineHomotopy_apply, AffineMap.lineMap_apply_module]
  refine Finsupp.support_add.trans (Finset.union_subset Finsupp.support_smul ?_)
  exact Finsupp.support_smul.trans (support_hopfModification_subset hε₀ hε g x)

/-- Near a point `x`, the Hopf modification of `g` takes values in the closed simplex carrying
`g x`. -/
theorem eventually_support_hopfModification_subset (x : Realization K) :
    ∀ᶠ y in 𝓝 x, (hopfModification hε₀ hε g y).val.support ⊆ (g x).val.support :=
  g.continuous.continuousAt.eventually (eventually_support_hopfCompression_subset hε₀ hε (g x))

variable {g}

/-- The Hopf modification of a skeleton-preserving map preserves the skeleta. -/
theorem card_support_hopfModification_le
    (hg : ∀ x, (g x).val.support.card ≤ x.val.support.card) (x : Realization K) :
    (hopfModification hε₀ hε g x).val.support.card ≤ x.val.support.card :=
  (Finset.card_le_card (support_hopfModification_subset hε₀ hε g x)).trans (hg x)

/-- The homotopy from a skeleton-preserving map to its Hopf modification preserves the
skeleta. -/
theorem card_support_hopfModificationHomotopy_le [DecidableEq ι]
    (hg : ∀ x, (g x).val.support.card ≤ x.val.support.card) (t : unitInterval)
    (x : Realization K) :
    (hopfModificationHomotopy hε₀ hε g (t, x)).val.support.card ≤ x.val.support.card :=
  (Finset.card_le_card (support_hopfModificationHomotopy_subset hε₀ hε g t x)).trans (hg x)

/-- Near a point `x`, the Hopf modification of a skeleton-preserving map takes values in the
skeleton containing `x`. -/
theorem eventually_card_support_hopfModification_le
    (hg : ∀ x, (g x).val.support.card ≤ x.val.support.card) (x : Realization K) :
    ∀ᶠ y in 𝓝 x, (hopfModification hε₀ hε g y).val.support.card ≤ x.val.support.card := by
  filter_upwards [eventually_support_hopfModification_subset hε₀ hε g x] with y hy
  exact (Finset.card_le_card hy).trans (hg x)

/-- **The Hopf modification of a skeleton-preserving map compresses a neighbourhood of each
skeleton into it**: there is an open set `U` containing the `n`-skeleton `|K⁽ⁿ⁾|`, the points
with at most `n + 1` nonzero coordinates, which the Hopf modification maps into `|K⁽ⁿ⁾|`. -/
theorem exists_isOpen_subset_mapsTo_hopfModification
    (hg : ∀ x, (g x).val.support.card ≤ x.val.support.card) (n : ℕ) :
    ∃ U : Set (Realization K), IsOpen U ∧ {x | x.val.support.card ≤ n + 1} ⊆ U ∧
      MapsTo (hopfModification hε₀ hε g) U {x | x.val.support.card ≤ n + 1} := by
  refine ⟨interior {y | (hopfModification hε₀ hε g y).val.support.card ≤ n + 1},
    isOpen_interior, fun x hx ↦ mem_interior_iff_mem_nhds.mpr ?_,
    fun y hy ↦ by have h := interior_subset hy; exact h⟩
  filter_upwards [eventually_card_support_hopfModification_le hε₀ hε hg x] with y hy
  exact hy.trans hx

/-- A fixed point of the Hopf modification of a skeleton-preserving map `g` has support `σ`
exactly when its support lies in `σ` and every coordinate `(g x) v`, `v ∈ σ`, is at least `ε`. -/
theorem support_eq_iff_of_hopfModification_apply_eq
    (hg : ∀ x, (g x).val.support.card ≤ x.val.support.card) {x : Realization K}
    (hx : hopfModification hε₀ hε g x = x) (σ : Finset ι) :
    x.val.support = σ ↔ x.val.support ⊆ σ ∧ ∀ v ∈ σ, ε ≤ (g x).val v := by
  have hsupp : x.val.support = {v ∈ (g x).val.support | ε < (g x).val v} := by
    conv_lhs => rw [← hx]
    exact support_hopfCompression hε₀ hε (g x)
  constructor
  · rintro rfl
    refine ⟨Finset.Subset.refl _, fun v hv ↦ ?_⟩
    rw [hsupp, Finset.mem_filter] at hv
    exact hv.2.le
  · rintro ⟨hsub, hle⟩
    -- The vertices of `σ` lie in the support of `g x`, which has at most as many vertices as
    -- the support of `x`.
    have hσ : σ ⊆ (g x).val.support := fun v hv ↦
      Finsupp.mem_support_iff.mpr (hε₀.trans_le (hle v hv)).ne'
    exact Finset.eq_of_subset_of_card_le hsub ((Finset.card_le_card hσ).trans (hg x))

/-- **The fixed points of the Hopf modification in an open simplex form a compact set.** For a
skeleton-preserving `g`, the fixed points of its Hopf modification with support exactly `σ`, the
fixed points in the open simplex of `σ`, are the fixed points with support in `σ` at which every
coordinate `(g x) v`, `v ∈ σ`, is at least `ε`; this set is closed in the compact closed simplex of
`σ`. -/
theorem isCompact_setOf_hopfModification_apply_eq_and_support_eq
    (hg : ∀ x, (g x).val.support.card ≤ x.val.support.card) (σ : Finset ι) :
    IsCompact {x : Realization K | hopfModification hε₀ hε g x = x ∧ x.val.support = σ} := by
  have hc (v : ι) : Continuous fun x : Realization K ↦ (g x).val v :=
    (continuous_apply v).comp ((continuous_realization_coe K).comp g.continuous)
  have hclosed : IsClosed ({x : Realization K | hopfModification hε₀ hε g x = x} ∩
      ⋂ v ∈ σ, {x : Realization K | ε ≤ (g x).val v}) :=
    (isClosed_eq (hopfModification hε₀ hε g).continuous continuous_id).inter
      (isClosed_biInter fun v _ ↦ isClosed_le continuous_const (hc v))
  convert (isCompact_setOf_support_subset K (σ : Set ι) σ.finite_toSet).inter_right hclosed
    using 1
  ext x
  simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, Finset.coe_subset]
  constructor
  · rintro ⟨hx, hσ⟩
    exact ⟨((support_eq_iff_of_hopfModification_apply_eq hε₀ hε hg hx σ).mp hσ).1, hx,
      ((support_eq_iff_of_hopfModification_apply_eq hε₀ hε hg hx σ).mp hσ).2⟩
  · rintro ⟨hsub, hx, hle⟩
    exact ⟨hx, (support_eq_iff_of_hopfModification_apply_eq hε₀ hε hg hx σ).mpr ⟨hsub, hle⟩⟩

end AbstractSimplicialComplex
