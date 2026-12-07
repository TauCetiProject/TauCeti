/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FixedPointIndex.Retract
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.SimplicialApproximation
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.EuclideanNeighborhoodRetract
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Restriction
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Skeleton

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

**The fixed-point index.** For a skeleton-preserving `g`, the fixed points of `ψ` in the open
simplex of a face `σ` are isolated from its other fixed points by an open set
(`AbstractSimplicialComplex.hopfSimplexNeighborhood`), on which `ψ` has a fixed-point index
`i_σ(ψ)` (`AbstractSimplicialComplex.hopfSimplexIndex`), Dold's index
`ContinuousMap.retractFixedPointIndex` of `|K|`. Any open set whose fixed points are exactly
those with support `σ` gives the same index
(`AbstractSimplicialComplex.retractFixedPointIndex_eq_hopfSimplexIndex`). For a complex on a
finite vertex type, `|K|` is a compact Euclidean neighbourhood retract, and by additivity the
fixed-point index of `ψ` is the sum of these interior indices,

`i(ψ) = ∑_σ i_σ(ψ)`

(`AbstractSimplicialComplex.globalFixedPointIndex_hopfModification_eq_sum_hopfSimplexIndex`).
The interior index of a set `σ` that is not a face of `K` is `0`
(`AbstractSimplicialComplex.hopfSimplexIndex_eq_zero_of_notMem`). The same holds on each
skeleton: `ψ` maps `|K⁽ⁿ⁾|` into itself, and the index of this restriction is the sum of the
`i_σ(ψ)` over the faces of dimension at most `n`
(`AbstractSimplicialComplex.globalFixedPointIndex_eq_sum_hopfSimplexIndex_skeleton`), because
`ψ` maps a neighbourhood of `|K⁽ⁿ⁾|` into `|K⁽ⁿ⁾|` and the index of a map into a subspace is
that of its restriction (`ContinuousMap.retractFixedPointIndex_eq_of_mapsTo`). The computation
of each `i_σ(ψ)` from the action of `g` on the oriented simplex `σ`, and the resulting
Lefschetz–Hopf trace formula, are not treated here.

## Main definitions

* `AbstractSimplicialComplex.hopfCompression`: the map `R`, lowering the barycentric coordinates
  by `ε` and renormalizing.
* `AbstractSimplicialComplex.hopfModification`: the Hopf modification `R ∘ g` of a self-map `g`.
* `AbstractSimplicialComplex.hopfModificationHomotopy`: the straight-line homotopy from `g` to its
  Hopf modification.
* `AbstractSimplicialComplex.hopfSimplexNeighborhood`: an open set isolating the fixed points of
  the Hopf modification in the open simplex of `σ`.
* `AbstractSimplicialComplex.hopfSimplexIndex`: the fixed-point index of the Hopf modification on
  the open simplex of `σ`.

## Main results

* `AbstractSimplicialComplex.support_hopfCompression`: the support of `R x` consists of the
  vertices at which the coordinate of `x` exceeds `ε`.
* `AbstractSimplicialComplex.eventually_support_hopfCompression_subset`: `R` maps a neighbourhood
  of `x` into the closed simplex carrying `x`.
* `AbstractSimplicialComplex.exists_isOpen_subset_mapsTo_hopfModification`: the Hopf
  modification of a skeleton-preserving map compresses a neighbourhood of each skeleton into it.
* `AbstractSimplicialComplex.isCompact_setOf_hopfModification_apply_eq_and_support_eq`: its fixed
  points in each open simplex form a compact set.
* `AbstractSimplicialComplex.retractFixedPointIndex_eq_hopfSimplexIndex`: the interior index of
  `σ` is the index on any open set isolating the fixed points with support `σ`.
* `AbstractSimplicialComplex.globalFixedPointIndex_hopfModification_eq_sum_hopfSimplexIndex`:
  the fixed-point index of the Hopf modification is the sum of its interior indices.
* `AbstractSimplicialComplex.globalFixedPointIndex_eq_sum_hopfSimplexIndex_skeleton`: the same
  on each skeleton.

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
@[simp]
theorem hopfCompression_apply (x : Realization K) (v : ι) :
    (hopfCompression K hε₀ hε x).val v =
      max (x.val v - ε) 0 / ∑ w ∈ x.val.support, max (x.val w - ε) 0 :=
  compress_apply hε₀ hε x v

/-- The support of `R x` consists of the vertices at which the coordinate of `x` exceeds `ε`. -/
theorem support_hopfCompression (x : Realization K) :
    (hopfCompression K hε₀ hε x).val.support = {v ∈ x.val.support | ε < x.val v} := by
  ext v
  have hpos := truncSum_pos hε x
  unfold truncSum at hpos
  rw [Finsupp.mem_support_iff, Finset.mem_filter, Finsupp.mem_support_iff, hopfCompression_apply,
    div_ne_zero_iff, and_iff_left hpos.ne']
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

/-- **Hopf's compression maps a neighbourhood of a point into the closed simplex carrying it.**
Near `x`, every coordinate outside the support of `x` is smaller than `ε`, and is therefore
cut off. -/
theorem eventually_support_hopfCompression_subset (x : Realization K) :
    ∀ᶠ y in 𝓝 x, (hopfCompression K hε₀ hε y).val.support ⊆ x.val.support := by
  have hx : x ∈ {y : Realization K | ∀ v ∉ x.val.support, y.val v < ε} := fun v hv ↦ by
    rw [Finsupp.notMem_support_iff.mp hv]
    exact hε₀
  filter_upwards [(K.isOpen_setOf_forall_notMem_lt x.val.support ε).mem_nhds hx] with y hy v hv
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

/-- The values of the homotopy from `g` to its Hopf modification: the point at parameter `t` on the
segment from `g x` to its Hopf modification. -/
@[simp]
theorem coe_hopfModificationHomotopy_apply [DecidableEq ι] (t : unitInterval) (x : Realization K) :
    (hopfModificationHomotopy hε₀ hε g (t, x)).val =
      AffineMap.lineMap (g x).val (hopfModification hε₀ hε g x).val (t : ℝ) :=
  coe_affineHomotopy_apply _ _ _ t x

/-- The homotopy from `g` to its Hopf modification stays in the closed simplex carrying the value
of `g`. -/
theorem support_hopfModificationHomotopy_subset [DecidableEq ι] (t : unitInterval)
    (x : Realization K) :
    (hopfModificationHomotopy hε₀ hε g (t, x)).val.support ⊆ (g x).val.support := by
  rw [coe_hopfModificationHomotopy_apply, AffineMap.lineMap_apply_module]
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
  refine ⟨interior (hopfModification hε₀ hε g ⁻¹' {x | x.val.support.card ≤ n + 1}),
    isOpen_interior, fun x hx ↦ mem_interior_iff_mem_nhds.mpr ?_,
    (mapsTo_preimage _ _).mono_left interior_subset⟩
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

/-! ### The fixed-point index of the Hopf modification -/

section FixedPointIndex

open ContinuousMap TopologicalSpace

variable (g)

/-- The **neighbourhood of the open simplex of `σ`** for the Hopf modification `ψ` of `g`: the
points at which every coordinate on `σ` is positive and near which `ψ` takes values in the
skeleton of the dimension of `σ`, the points with at most `#σ` nonzero coordinates. When `g`
preserves the skeleta, the fixed points of `ψ` in it are exactly its fixed points in the open
simplex of `σ` (`AbstractSimplicialComplex.mem_hopfSimplexNeighborhood_iff_support_eq`). -/
def hopfSimplexNeighborhood (σ : Finset ι) : Opens (Realization K) :=
  ⟨interior (hopfModification hε₀ hε g ⁻¹' {y | y.val.support.card ≤ σ.card}) ∩
      {x | ∀ v ∈ σ, 0 < x.val v}, isOpen_interior.inter <| by
    convert K.isOpen_biInter_openStarRealization σ using 1
    ext
    simp⟩

/-- Membership in the neighbourhood of the open simplex of `σ`. -/
@[simp]
theorem mem_hopfSimplexNeighborhood {σ : Finset ι} {x : Realization K} :
    x ∈ hopfSimplexNeighborhood hε₀ hε g σ ↔
      x ∈ interior (hopfModification hε₀ hε g ⁻¹' {y | y.val.support.card ≤ σ.card}) ∧
        ∀ v ∈ σ, 0 < x.val v :=
  Iff.rfl

/-- The **fixed-point index of the Hopf modification on the open simplex of `σ`**: the index of
the Hopf modification `ψ` of `g` on `AbstractSimplicialComplex.hopfSimplexNeighborhood`. When `g`
preserves the skeleta, it is the index of `ψ` on any open set whose fixed points are exactly the
fixed points of `ψ` in the open simplex of `σ`
(`AbstractSimplicialComplex.retractFixedPointIndex_eq_hopfSimplexIndex`), and these indices add up
to the fixed-point index of `ψ`
(`AbstractSimplicialComplex.globalFixedPointIndex_hopfModification_eq_sum_hopfSimplexIndex`).
It is `0` when `σ` is not a face of `K`
(`AbstractSimplicialComplex.hopfSimplexIndex_eq_zero_of_notMem`). -/
def hopfSimplexIndex (σ : Finset ι) : ℤ :=
  ((hopfModification hε₀ hε g).comp ⟨((↑) : hopfSimplexNeighborhood hε₀ hε g σ → Realization K),
    continuous_subtypeVal⟩).retractFixedPointIndex

variable {g}

/-- The fixed-point index of the Hopf modification on the open simplex of `σ` is `0` when `σ` is
not a face of `K`: the neighbourhood of that open simplex is then empty, because the support of
each of its points contains `σ`, and the support of the value of the Hopf modification at it has
at most `#σ` elements. -/
theorem hopfSimplexIndex_eq_zero_of_notMem {σ : Finset ι} (hσ : σ ∉ K) :
    hopfSimplexIndex hε₀ hε g σ = 0 := by
  refine retractFixedPointIndex_eq_zero_of_forall_ne _ fun x _ ↦ ?_
  obtain ⟨hxi, hpos⟩ := (mem_hopfSimplexNeighborhood hε₀ hε g).mp x.property
  have hsub : σ ⊆ (x : Realization K).val.support :=
    fun v hv ↦ Finsupp.mem_support_iff.mpr (hpos v hv).ne'
  rcases σ.eq_empty_or_nonempty with rfl | hne
  · -- For `σ = ∅`, the value of the Hopf modification would have empty support.
    have hcard : (hopfModification hε₀ hε g x).val.support.card ≤ 0 := interior_subset hxi
    exact (Finset.card_pos.mpr
      (K.isRelLowerSet_faces (support_mem K (hopfModification hε₀ hε g x))).1).not_ge hcard
  · exact hσ ((K.isRelLowerSet_faces (support_mem K _)).2 hsub hne)

/-- When `g` preserves the skeleta, a fixed point of its Hopf modification lies in the neighbourhood
of the open simplex of `σ` exactly when its support is `σ`. -/
theorem mem_hopfSimplexNeighborhood_iff_support_eq
    (hg : ∀ x, (g x).val.support.card ≤ x.val.support.card) {x : Realization K}
    (hx : hopfModification hε₀ hε g x = x) (σ : Finset ι) :
    x ∈ hopfSimplexNeighborhood hε₀ hε g σ ↔ x.val.support = σ := by
  rw [mem_hopfSimplexNeighborhood]
  constructor
  · rintro ⟨hxi, hpos⟩
    have hcard : x.val.support.card ≤ σ.card := by
      simpa only [mem_preimage, hx, mem_ofPred_eq] using interior_subset hxi
    exact (Finset.eq_of_subset_of_card_le
      (fun v hv ↦ Finsupp.mem_support_iff.mpr (hpos v hv).ne') hcard).symm
  · rintro rfl
    exact ⟨mem_interior_iff_mem_nhds.mpr (eventually_card_support_hopfModification_le hε₀ hε hg x),
      fun v hv ↦ Realization.pos_of_mem_support K x hv⟩

/-- **The interior index of a simplex is the index on any isolating open set.** When `g` preserves
the skeleta, the fixed-point index of the Hopf modification `ψ` of `g` on an open set `U`, whose
fixed points of `ψ` are exactly the fixed points of `ψ` with support `σ`, is
`AbstractSimplicialComplex.hopfSimplexIndex`. -/
theorem retractFixedPointIndex_eq_hopfSimplexIndex
    (hg : ∀ x, (g x).val.support.card ≤ x.val.support.card) {σ : Finset ι}
    {U : Opens (Realization K)}
    (hU : ∀ x ∈ U, hopfModification hε₀ hε g x = x → x.val.support = σ)
    (hU' : ∀ x, hopfModification hε₀ hε g x = x → x.val.support = σ → x ∈ U) :
    ((hopfModification hε₀ hε g).comp ⟨((↑) : U → Realization K),
      continuous_subtypeVal⟩).retractFixedPointIndex = hopfSimplexIndex hε₀ hε g σ := by
  set N := hopfSimplexNeighborhood hε₀ hε g σ
  -- Both indices are the index on `U ∩ N`, which contains all the fixed points in `U` and in `N`.
  rw [hopfSimplexIndex, ← retractFixedPointIndex_comp_inclusion (V := U ⊓ N) inf_le_left
      ((hopfModification hε₀ hε g).comp ⟨((↑) : U → Realization K), continuous_subtypeVal⟩)
      fun x hx ↦ ⟨x.property, (mem_hopfSimplexNeighborhood_iff_support_eq hε₀ hε hg hx σ).mpr
        (hU x x.property hx)⟩,
    ← retractFixedPointIndex_comp_inclusion (V := U ⊓ N) inf_le_right
      ((hopfModification hε₀ hε g).comp ⟨((↑) : N → Realization K), continuous_subtypeVal⟩)
      fun x hx ↦ ⟨hU' x hx ((mem_hopfSimplexNeighborhood_iff_support_eq hε₀ hε hg hx σ).mp
        x.property), x.property⟩]
  -- Both restrictions to `U ⊓ N` send a point `x` to `ψ x`.
  exact congrArg _ (ContinuousMap.ext fun _ ↦ rfl)

/-- **The fixed-point index of the Hopf modification is the sum of its interior indices.** For a
complex on a finite vertex type and a skeleton-preserving self-map `g` of `|K|`, the fixed-point
index of the Hopf modification `ψ` of `g` is the sum over the simplices `σ` of the indices of `ψ`
on their open simplices. -/
theorem globalFixedPointIndex_hopfModification_eq_sum_hopfSimplexIndex [Fintype ι]
    (hg : ∀ x, (g x).val.support.card ≤ x.val.support.card) :
    (hopfModification hε₀ hε g).globalFixedPointIndex =
      ∑ σ : Finset ι, hopfSimplexIndex hε₀ hε g σ := by
  have : CompactSpace (⊤ : Opens (Realization K)) :=
    isCompact_iff_compactSpace.mp (by simpa using isCompact_univ)
  have hmem {x : Realization K} (hx : hopfModification hε₀ hε g x = x) (σ : Finset ι) :=
    mem_hopfSimplexNeighborhood_iff_support_eq hε₀ hε hg hx σ
  -- Each fixed point lies in the neighbourhood of the open simplex of its support, and only there.
  rw [globalFixedPointIndex_def]
  exact retractFixedPointIndex_eq_sum Finset.univ (fun _ ↦ le_top)
    ((hopfModification hε₀ hε g).comp ⟨_, continuous_subtypeVal⟩)
    (isClosed_eq (map_continuous _) continuous_subtypeVal).isCompact
    (fun x hx ↦ ⟨_, Finset.mem_univ _, (hmem hx _).mpr rfl⟩)
    fun x hx σ _ τ _ hσ hτ ↦ ((hmem hx σ).mp hσ).symm.trans ((hmem hx τ).mp hτ)

/-- **The fixed-point index of the Hopf modification on a skeleton.** For a complex on a finite
vertex type and a skeleton-preserving self-map `g` of `|K|`, the Hopf modification `ψ` of `g` maps
the `n`-skeleton, the points with at most `n + 1` nonzero coordinates, into itself. The fixed-point
index of this restriction is the sum of the indices of `ψ` on the open simplices of dimension at
most `n`. -/
theorem globalFixedPointIndex_eq_sum_hopfSimplexIndex_skeleton [Fintype ι]
    (hg : ∀ x, (g x).val.support.card ≤ x.val.support.card) (n : ℕ)
    {ψ : C({x : Realization K | x.val.support.card ≤ n + 1},
      {x : Realization K | x.val.support.card ≤ n + 1})}
    (hψ : ∀ x, (ψ x : Realization K) = hopfModification hε₀ hε g x) :
    ψ.globalFixedPointIndex = ∑ σ : Finset ι with σ.card ≤ n + 1, hopfSimplexIndex hε₀ hε g σ := by
  classical
  have := isEuclideanNeighborhoodRetract_setOf_card_support_le K n
  -- `ψ` is the restriction of the Hopf modification to the skeleton `S`, which it maps the open
  -- neighbourhood `V` of `S` into.
  obtain ⟨U, hUo, hSV, hVS⟩ := exists_isOpen_subset_mapsTo_hopfModification hε₀ hε hg n
  let V : Opens (Realization K) := ⟨U, hUo⟩
  have hfixS (x : V) (hx : hopfModification hε₀ hε g x = x) :
      (x : Realization K).val.support.card ≤ n + 1 := by
    have h := hVS x.property
    rwa [hx] at h
  have hmem {x : Realization K} (hx : hopfModification hε₀ hε g x = x) (σ : Finset ι) :=
    mem_hopfSimplexNeighborhood_iff_support_eq hε₀ hε hg hx σ
  rw [globalFixedPointIndex_def, retractFixedPointIndex_eq_of_mapsTo (U := V)
      (A := {x : Realization K | x.val.support.card ≤ n + 1})
      (f := (hopfModification hε₀ hε g).comp ⟨((↑) : V → Realization K), continuous_subtypeVal⟩)
      (fun _ ↦ rfl) le_rfl (fun x _ ↦ x.property) hVS
      (by ext a; simpa [V] using hSV a.property) fun a ↦ hψ a,
    retractFixedPointIndex_eq_sum {σ : Finset ι | σ.card ≤ n + 1}
      (W := fun σ ↦ hopfSimplexNeighborhood hε₀ hε g σ ⊓ V)
      (fun _ ↦ inf_le_right) _ ?_ (fun x hx ↦ ?_) fun x hx σ _ τ _ hσ hτ ↦
        ((hmem hx σ).mp hσ.1).symm.trans ((hmem hx τ).mp hτ.1)]
  · -- On the neighbourhood of a simplex of dimension at most `n`, cut down to `V`, the fixed
    -- points are those with support `σ`.
    refine Finset.sum_congr rfl fun σ hσ ↦ ?_
    refine retractFixedPointIndex_eq_hopfSimplexIndex hε₀ hε hg
      (fun x hx hfx ↦ (hmem hfx σ).mp hx.1) fun x hfx hxσ ↦ ⟨(hmem hfx σ).mpr hxσ, hSV ?_⟩
    rw [mem_ofPred_eq, hxσ]
    exact (Finset.mem_filter.mp hσ).2
  · -- The fixed points in `V` are those in the skeleton, a closed subset of the compact space
    -- `|K|`.
    have : CompactSpace (⊤ : Opens (Realization K)) :=
      isCompact_iff_compactSpace.mp (by simpa using isCompact_univ)
    exact isCompact_setOf_comp_inclusion_apply_eq (le_top : V ≤ ⊤)
      ((hopfModification hε₀ hε g).comp ⟨_, continuous_subtypeVal⟩)
      (isClosed_eq (map_continuous _) continuous_subtypeVal).isCompact
      (isClosed_setOf_card_support_le K n) fun x hx ↦
        ⟨fun hxV ↦ hfixS ⟨x, hxV⟩ hx, fun hxS ↦ hSV hxS⟩
  · exact ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfixS x hx⟩, (hmem hx _).mpr rfl,
      x.property⟩

end FixedPointIndex

end AbstractSimplicialComplex
